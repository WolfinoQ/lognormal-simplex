import LognormalSimplex.Refinement

/-! Tri riešenia sústredené na disjunktných množinách a násobenie funkciou 1/(1+x).
Linearitu momentov potrebujeme iba na priestore generovanom šiestimi funkciami.
Pri c = r^6 má n-tý moment hodnotu r^(3*n^2). -/
namespace LognormalSimplex.Refinement
noncomputable section
set_option autoImplicit false

def sum3 (f : Fin 3 → ℝ) : ℝ := f 0 + f 1 + f 2

def combo {X : Type} (w v : Fin 3 → X → ℝ) (a d : Fin 3 → ℝ) : X → ℝ :=
  fun x => sum3 (fun i => a i * w i x + d i * v i x)

structure Family (X : Type) (r : ℝ) where
  m : ℕ → (X → ℝ) → ℝ
  w : Fin 3 → X → ℝ
  v : Fin 3 → X → ℝ
  t : Fin 3 → ℝ
  b : Fin 3 → ℝ
  pos : ∀ i, 0 < t i
  bounds : ∀ i x, 0 ≤ v i x ∧ v i x ≤ w i x
  disjoint : ∀ i j, i ≠ j → ∀ x, w i x = 0 ∨ w j x = 0
  mom : ∀ n i, m n (w i) = r^(3*n^2)*t i
  mass : ∀ i, m 0 (v i) = b i
  recurrence : ∀ n i, m (n+1) (v i) = m n (w i) - m n (v i)
  linear : ∀ (a d : Fin 3 → ℝ) n,
    m n (combo w v a d) = sum3 (fun i => a i * m n (w i) + d i * m n (v i))

namespace Family
variable {X : Type} {r : ℝ}

def triple (u v w : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then u else if j = 1 then v else w

/-- Ak je minor prvých dvoch stĺpcov nulový, stačia tieto stĺpce.
V opačnom prípade použijeme tri minory so striedavými znamienkami. -/
theorem coefficients (F : Family X r) :
    ∃ (d : Fin 3 → ℝ) (i : Fin 3), d i ≠ 0 ∧
      sum3 (fun j => d j * F.t j) = 0 ∧ sum3 (fun j => d j * F.b j) = 0 := by
  by_cases h : F.t 0*F.b 1 - F.t 1*F.b 0 = 0
  · refine ⟨triple (-F.t 1) (F.t 0) 0,1,(F.pos 0).ne',?_,?_⟩
    · change -F.t 1*F.t 0 + F.t 0*F.t 1 + 0*F.t 2 = 0
      ring
    · change -F.t 1*F.b 0 + F.t 0*F.b 1 + 0*F.b 2 = 0
      linarith only [h]
  · let d := triple (F.t 1*F.b 2 - F.t 2*F.b 1)
      (F.t 2*F.b 0 - F.t 0*F.b 2) (F.t 0*F.b 1 - F.t 1*F.b 0)
    refine ⟨d,2,h,?_,?_⟩
    · change (F.t 1*F.b 2 - F.t 2*F.b 1)*F.t 0 +
          (F.t 2*F.b 0 - F.t 0*F.b 2)*F.t 1 +
          (F.t 0*F.b 1 - F.t 1*F.b 0)*F.t 2 = 0
      ring
    · change (F.t 1*F.b 2 - F.t 2*F.b 1)*F.b 0 +
          (F.t 2*F.b 0 - F.t 0*F.b 2)*F.b 1 +
          (F.t 0*F.b 1 - F.t 1*F.b 0)*F.b 2 = 0
      ring

def NullMoments (F : Family X r) (d : Fin 3 → ℝ) : Prop :=
  ∀ n, sum3 (fun i => d i * F.m n (F.v i)) = 0

theorem annihilates (F : Family X r) {d : Fin 3 → ℝ}
    (ht : sum3 (fun i => d i * F.t i) = 0) (hb : sum3 (fun i => d i * F.b i) = 0) :
    F.NullMoments d := by
  intro n
  induction n with
  | zero => simpa only [F.mass] using hb
  | succ n ih =>
    calc
      _ = r^(3*n^2) * sum3 (fun i => d i * F.t i) -
          sum3 (fun i => d i * F.m n (F.v i)) := by
        simp only [sum3,F.recurrence,F.mom]
        ring
      _ = 0 := by rw [ht, ih, mul_zero, sub_zero]

theorem NullMoments.neg {F : Family X r} {d : Fin 3 → ℝ} (hd : F.NullMoments d) :
    F.NullMoments (-d) := by
  intro n
  calc
    _ = -sum3 (fun i => d i * F.m n (F.v i)) := by simp only [sum3,Pi.neg_apply]; ring
    _ = 0 := by rw [hd n,neg_zero]

theorem zero_null (F : Family X r) : F.NullMoments 0 := by
  intro n
  simp [sum3]

theorem combo_add (F : Family X r) (a d a' d' : Fin 3 → ℝ) :
    combo F.w F.v a d + combo F.w F.v a' d' = combo F.w F.v (a+a') (d+d') := by
  funext x
  simp only [combo,sum3,Pi.add_apply]
  ring

theorem positive (F : Family X r) {a d : Fin 3 → ℝ} (ha : ∀ i, |d i| ≤ a i) :
    ∀ x, 0 ≤ combo F.w F.v a d x := by
  intro x
  have hi (i : Fin 3) : 0 ≤ a i * F.w i x + d i * F.v i x := by
    obtain ⟨hl,hu⟩ := F.bounds i x
    have h₁ := mul_le_mul_of_nonneg_right ((neg_le_abs (d i)).trans (ha i)) hl
    have h₂ := mul_le_mul_of_nonneg_left hu ((abs_nonneg _).trans (ha i))
    linarith only [h₁,h₂]
  exact add_nonneg (add_nonneg (hi 0) (hi 1)) (hi 2)

theorem evaluation (F : Family X r) (a : Fin 3 → ℝ) {d : Fin 3 → ℝ}
    (hd : F.NullMoments d) (n : ℕ) :
    F.m n (combo F.w F.v a d) = r^(3*n^2) * sum3 (fun i => a i * F.t i) := by
  rw [F.linear]
  calc
    _ = r^(3*n^2) * sum3 (fun i => a i * F.t i) +
        sum3 (fun i => d i * F.m n (F.v i)) := by
      simp only [sum3,F.mom]
      ring
    _ = _ := by rw [hd n,add_zero]

def Admissible (F : Family X r) (P : (X → ℝ) → Prop) (u : X → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∀ n, F.m n u = r^(3*n^2)*F.m 0 u) ∧ P u

theorem valid (F : Family X r) {P : (X → ℝ) → Prop}
    (hP : ∀ a d, P (combo F.w F.v a d)) {a d : Fin 3 → ℝ}
    (ha : ∀ i, |d i| ≤ a i) (hd : F.NullMoments d) :
    F.Admissible P (combo F.w F.v a d) := by
  refine ⟨F.positive ha,fun n => ?_,hP a d⟩
  rw [F.evaluation a hd n,F.evaluation a hd 0]
  simp

def keep (i : Fin 3) (a : Fin 3 → ℝ) (j : Fin 3) : ℝ := if j=i then a j else 0
def rest (i : Fin 3) (a : Fin 3 → ℝ) (j : Fin 3) : ℝ := if j=i then 0 else a j

theorem partition (i : Fin 3) (a : Fin 3 → ℝ) : keep i a + rest i a = a := by
  funext j
  by_cases hj : j=i <;> simp [keep,rest,hj]

theorem keep_neg (i : Fin 3) (d : Fin 3 → ℝ) : keep i (-d) = -(keep i d) := by
  funext j
  by_cases hj : j=i <;> simp [keep,hj]

theorem rest_neg (i : Fin 3) (d : Fin 3 → ℝ) : rest i (-d) = -(rest i d) := by
  funext j
  by_cases hj : j=i <;> simp [rest,hj]

theorem single_sum (i : Fin 3) (f : Fin 3 → ℝ) (h : ∀ j, j ≠ i → f j=0) :
    sum3 f=f i := by
  have three : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide
  rcases three i with rfl|rfl|rfl
  · rw [sum3,h 1 (by decide),h 2 (by decide),add_zero,add_zero]
  · rw [sum3,h 0 (by decide),h 2 (by decide),zero_add,add_zero]
  · rw [sum3,h 0 (by decide),h 1 (by decide),zero_add,zero_add]

theorem selected (i : Fin 3) (a d u z : Fin 3 → ℝ) :
    sum3 (fun j => keep i a j * u j + keep i d j * z j) = a i * u i + d i * z i := by
  rw [single_sum i]
  · simp [keep]
  · intro j hj
    simp [keep,hj]

theorem selected_moment (F : Family X r) (i : Fin 3) (a d : Fin 3 → ℝ) (n : ℕ) :
    F.m n (combo F.w F.v (keep i a) (keep i d)) =
      a i * F.m n (F.w i) + d i * F.m n (F.v i) := by
  rw [F.linear]
  exact selected i a d (fun j => F.m n (F.w j)) (fun j => F.m n (F.v j))

theorem vanishes (F : Family X r) {i : Fin 3} {x : X} (h : F.w i x=0) :
    F.v i x=0 := le_antisymm ((F.bounds i x).2.trans_eq h) (F.bounds i x).1

theorem separate (F : Family X r) (i : Fin 3) (a d a' d' : Fin 3 → ℝ) (x : X) :
    combo F.w F.v (keep i a) (keep i d) x = 0 ∨
    combo F.w F.v (rest i a') (rest i d') x = 0 := by
  by_cases hi : F.w i x=0
  · left
    exact (selected i a d (fun j => F.w j x) (fun j => F.v j x)).trans
      (by rw [hi,F.vanishes hi,mul_zero,mul_zero,add_zero])
  · right
    have H (j : Fin 3) : rest i a' j * F.w j x + rest i d' j * F.v j x = 0 := by
      by_cases hj : j=i
      · simp [rest,hj]
      · have hz := (F.disjoint j i hj x).resolve_right hi
        rw [hz,F.vanishes hz,mul_zero,mul_zero,add_zero]
    rw [combo,sum3,H 0,H 1,H 2,zero_add,zero_add]

/-- Ak by po vynásobení miery funkciou 1/(1+x) ostali oba momenty úmerné pôvodným,
rozptyl pôvodného rozdelenia by bol nulový. -/
theorem two_tests (F : Family X r) (hr : 1 < r) (i : Fin 3)
    (h₁ : F.m 1 (F.v i) = r^3 * F.m 0 (F.v i))
    (h₂ : F.m 2 (F.v i) = r^12 * F.m 0 (F.v i)) : False := by
  have ht : F.t i = (1+r^3)*F.m 0 (F.v i) := by
    have he := F.recurrence 0 i
    rw [F.mom] at he
    norm_num at he
    linarith only [h₁,he]
  have hn : F.m 0 (F.v i) ≠ 0 := by
    intro h
    rw [h,mul_zero] at ht
    exact (F.pos i).ne' ht
  have he := F.recurrence 1 i
  rw [F.mom,ht,h₁] at he
  norm_num at he
  have hu : r^12 * F.m 0 (F.v i) = r^6 * F.m 0 (F.v i) := by
    linarith only [he,h₂]
  exact (pow_lt_pow_right₀ hr (show 6 < 12 by decide)).ne' (mul_right_cancel₀ hn hu)

theorem bad_cell (F : Family X r) (hr : 1 < r) {P : (X → ℝ) → Prop}
    (i : Fin 3) (a d : Fin 3 → ℝ) (hi : d i ≠ 0) :
    ¬F.Admissible P (combo F.w F.v (keep i a) (keep i d)) := by
  intro h
  have H (n : ℕ) : F.m n (F.v i) = r^(3*n^2) * F.m 0 (F.v i) := by
    have he := h.2.1 n
    rw [F.selected_moment i a d n,F.selected_moment i a d 0,F.mom,F.mom] at he
    norm_num at he
    apply mul_left_cancel₀ hi
    linarith only [he]
  exact F.two_tests hr i (H 1) (H 2)

theorem row (F : Family X r) {P : (X → ℝ) → Prop}
    (hP : ∀ a d, P (combo F.w F.v a d)) (a d : Fin 3 → ℝ) (ha : ∀ j, 0 ≤ a j) :
    F.Admissible P (combo F.w F.v a d + combo F.w F.v a (-d)) := by
  rw [F.combo_add, add_neg_cancel]
  apply F.valid hP _ F.zero_null
  intro j
  rw [Pi.zero_apply,abs_zero,Pi.add_apply]
  exact add_nonneg (ha j) (ha j)

/-- Pri spoločnom zjemnení by políčko na mriežke i v stĺpci so znamienkom plus
muselo spĺňať rovnaké momentové rovnice ako riadkové a stĺpcové súčty. -/
theorem obstruction (F : Family X r) (hr : 1 < r) {P : (X → ℝ) → Prop}
    (hP : ∀ a d, P (combo F.w F.v a d)) (a d : Fin 3 → ℝ)
    (ha : ∀ j, |d j| ≤ a j) (hd : F.NullMoments d) (i : Fin 3) (hi : d i ≠ 0) :
    ¬Refines (F.Admissible P) := by
  have hn (j : Fin 3) : 0 ≤ a j := (abs_nonneg _).trans (ha j)
  have ht : Tests (F.Admissible P)
      (combo F.w F.v (keep i a) (keep i d)) (combo F.w F.v (keep i a) (keep i (-d)))
      (combo F.w F.v (rest i a) (rest i (-d))) (combo F.w F.v (rest i a) (rest i d))
      (fun x => x) :=
    pointwise (fun _ hx => hx.1) (F.separate i a d a (-d)) (F.separate i a (-d) a d)
  apply ht.obstruction
  · rw [keep_neg]
    apply F.row hP
    intro j
    unfold keep
    split
    · exact hn j
    · exact le_rfl
  · rw [add_comm,rest_neg]
    apply F.row hP
    intro j
    unfold rest
    split
    · exact le_rfl
    · exact hn j
  · rw [F.combo_add,partition,partition]
    exact F.valid hP ha hd
  · rw [add_comm,F.combo_add,partition,partition]
    apply F.valid hP _ hd.neg
    intro j
    rw [Pi.neg_apply,abs_neg]
    exact ha j
  · exact F.bad_cell hr i a d hi

/-- Podmienkou P možno vyjadriť napríklad existenciu všetkých momentov váh
s oboma znamienkami. Stačí ju overiť na lineárnom obale. -/
theorem no_refines (F : Family X r) (hr : 1 < r) (P : (X → ℝ) → Prop)
    (hP : ∀ a d, P (combo F.w F.v a d)) :
    ¬ Refines (fun u => (∀ x, 0 ≤ u x) ∧ (∀ n, F.m n u = r^(3*n^2)*F.m 0 u) ∧ P u) := by
  obtain ⟨d,i,hi,ht,hb⟩ := F.coefficients
  exact F.obstruction hr hP (fun j => |d j|+1) d
    (fun _ => le_add_of_nonneg_right zero_le_one) (F.annihilates ht hb) i hi

end Family
end
end LognormalSimplex.Refinement
