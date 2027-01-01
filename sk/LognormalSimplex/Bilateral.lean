import Mathlib.Data.Real.Archimedean

/-! Obojstranné rady s nezávislými koncami intervalov. Diskrétna primitívna funkcia H
vyjadruje súčet na [a,b) ako H b − H a. Všetky dostatočne veľké intervaly okolo
nuly musia dávať súčet blízky tej istej hodnote. -/
namespace LognormalSimplex.Refinement
noncomputable section
set_option autoImplicit false

def ZSum (f : ℤ → ℝ) (s : ℝ) : Prop :=
  ∃ H : ℤ → ℝ, (∀ k, H (k+1) = H k + f k) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℤ, ∀ a b : ℤ, a ≤ -N → N ≤ b →
      |H b - H a - s| < ε

namespace ZSum
variable {f g : ℤ → ℝ} {s t q : ℝ}

theorem zero : ZSum (fun _ => 0) 0 :=
  ⟨fun _ => 0, by simp, fun _ h => ⟨0, fun _ _ _ _ => by simpa using h⟩⟩

theorem add (hf : ZSum f s) (hg : ZSum g t) : ZSum (fun k => f k + g k) (s+t) := by
  obtain ⟨H,dH,cH⟩ := hf
  obtain ⟨G,dG,cG⟩ := hg
  refine ⟨fun k => H k + G k, fun k => ?_, fun ε he => ?_⟩
  · dsimp only
    rw [dH,dG]
    ring
  obtain ⟨M,hM⟩ := cH (ε/2) (half_pos he)
  obtain ⟨N,hN⟩ := cG (ε/2) (half_pos he)
  refine ⟨max M N, fun a b ha hb => ?_⟩
  have p := abs_lt.mp (hM a b (by omega) (by omega))
  have r := abs_lt.mp (hN a b (by omega) (by omega))
  apply abs_lt.mpr
  constructor <;> linarith only [p,r]

theorem scale (hf : ZSum f s) (u : ℝ) : ZSum (fun k => u * f k) (u*s) := by
  by_cases hu : u = 0
  · subst u
    simpa only [zero_mul] using (show ZSum (fun _ => (0:ℝ)) 0 from zero)
  obtain ⟨H,dH,cH⟩ := hf
  refine ⟨fun k => u * H k, fun k => ?_, fun ε he => ?_⟩
  · dsimp only
    rw [dH,mul_add]
  obtain ⟨N,hN⟩ := cH (ε/|u|) (div_pos he (abs_pos.mpr hu))
  refine ⟨N, fun a b ha hb => ?_⟩
  rw [← mul_sub, ← mul_sub, abs_mul]
  exact (lt_div_iff₀' (abs_pos.mpr hu)).mp (hN a b ha hb)

theorem sub (hf : ZSum f s) (hg : ZSum g t) : ZSum (fun k => f k - g k) (s-t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem shift (hf : ZSum f s) (n : ℤ) : ZSum (fun k => f (k-n)) s := by
  obtain ⟨H,dH,cH⟩ := hf
  refine ⟨fun k => H (k-n), fun k => ?_, fun ε he => ?_⟩
  · dsimp only
    rw [show k+1-n = k-n+1 by omega, dH]
  obtain ⟨N,hN⟩ := cH ε he
  exact ⟨max (N-n) (N+n), fun a b ha hb => hN (a-n) (b-n) (by omega) (by omega)⟩

theorem reflect (hf : ZSum f s) : ZSum (fun k => f (-k)) s := by
  obtain ⟨H,dH,cH⟩ := hf
  refine ⟨fun k => -H (-k+1), fun k => ?_, fun ε he => ?_⟩
  · dsimp only
    rw [show -(k+1)+1 = -k by omega, dH]
    ring
  obtain ⟨N,hN⟩ := cH ε he
  refine ⟨N+1, fun a b ha hb => ?_⟩
  rw [neg_sub_neg]
  exact hN (-b+1) (-a+1) (by omega) (by omega)

theorem mono_primitive {H : ℤ → ℝ} (dH : ∀ k, H (k+1) = H k + f k)
    (h : ∀ k, 0 ≤ f k) : Monotone H := by
  apply monotone_int_of_le_succ
  intro k
  rw [dH]
  exact le_add_of_nonneg_right (h k)

theorem bound {H : ℤ → ℝ} (mH : Monotone H)
    (cH : ∀ ε : ℝ, 0 < ε → ∃ N : ℤ, ∀ a b : ℤ, a ≤ -N → N ≤ b →
      |H b - H a - s| < ε) (a b : ℤ) : H b - H a ≤ s := by
  apply le_of_forall_pos_lt_add
  intro ε he
  obtain ⟨N,hN⟩ := cH ε he
  have p := (abs_lt.mp (hN (min a (-N)) (max b N) (min_le_right _ _) (le_max_right _ _))).2
  have u := mH (min_le_left a (-N))
  have v := mH (le_max_left b N)
  linarith only [p,u,v]

theorem term_le (hf : ZSum f s) (h : ∀ k, 0 ≤ f k) (k : ℤ) : f k ≤ s := by
  obtain ⟨H,dH,cH⟩ := hf
  have p := bound (mono_primitive dH h) cH k (k+1)
  rwa [dH,add_sub_cancel_left] at p

theorem nonneg (hf : ZSum f s) (h : ∀ k, 0 ≤ f k) : 0 ≤ s :=
  (h 0).trans (hf.term_le h 0)

theorem mono (hf : ZSum f s) (hg : ZSum g t) (h : ∀ k, f k ≤ g k) : s ≤ t :=
  sub_nonneg.mp ((hg.sub hf).nonneg (fun k => sub_nonneg.mpr (h k)))

theorem unique (hf : ZSum f s) (hg : ZSum f t) : s = t :=
  le_antisymm (hf.mono hg (fun _ => le_rfl)) (hg.mono hf (fun _ => le_rfl))

theorem primitive (g : ℤ → ℝ) : ∃ G : ℤ → ℝ, ∀ k, G (k+1) = G k + g k := by
  let G := fun z : ℤ => Int.inductionOn' (motive := fun _ => ℝ) z 0 0
    (fun k _ h => h + g k) (fun k _ h => h - g (k-1))
  refine ⟨G, fun k => ?_⟩
  by_cases hk : 0 ≤ k
  · unfold G
    rw [Int.inductionOn'_add_one hk]
  have pred (i : ℤ) (hi : i ≤ 0) : G (i-1) = G i - g (i-1) := by
    unfold G
    rw [Int.inductionOn'_sub_one hi]
  have p := pred (k+1) (by omega)
  rw [add_sub_cancel_right] at p
  rw [p,sub_add_cancel]

/-- Ohraničené neklesajúce intervalové súčty konvergujú k svojmu suprému. -/
theorem of_bound {G : ℤ → ℝ} (dG : ∀ k, G (k+1) = G k + g k)
    (hg : ∀ k, 0 ≤ g k) (u : ℝ) (hu : ∀ a b, a ≤ b → G b - G a ≤ u) :
    ∃ t, ZSum g t := by
  have mG := mono_primitive dG hg
  let F : ℤ × ℤ → ℝ := fun p => G p.2 - G p.1
  have bd : BddAbove (Set.range F) := by
    refine ⟨u, ?_⟩
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact (sub_le_sub (mG (le_max_left b a)) (le_refl (G a))).trans
      (hu a (max b a) (le_max_right _ _))
  refine ⟨sSup (Set.range F), G, dG, fun ε he => ?_⟩
  obtain ⟨_,⟨⟨i,j⟩,rfl⟩,lo⟩ := exists_lt_of_lt_csSup (Set.range_nonempty F)
    (sub_lt_self _ he)
  change sSup (Set.range F) - ε < G j - G i at lo
  refine ⟨max (-i) j, fun a b ha hb => ?_⟩
  have hi := mG (show a ≤ i by omega)
  have hj := mG (show j ≤ b by omega)
  have up : G b - G a ≤ sSup (Set.range F) := le_csSup bd ⟨(a,b),rfl⟩
  apply abs_lt.mpr
  constructor <;> linarith only [lo,hi,hj,up,he]

/-- Porovnávacie kritérium pre menšiu nezápornú postupnosť. -/
theorem of_le (hf : ZSum f s) (hg : ∀ k, 0 ≤ g k) (hle : ∀ k, g k ≤ f k) :
    ∃ t, ZSum g t := by
  obtain ⟨H,dH,cH⟩ := hf
  obtain ⟨G,dG⟩ := primitive g
  have mH := mono_primitive dH (fun k => (hg k).trans (hle k))
  have m : Monotone (fun k => H k - G k) := by
    apply monotone_int_of_le_succ
    intro k
    dsimp only
    rw [dH,dG]
    linarith only [hle k]
  refine of_bound dG hg s (fun a b hab => ?_)
  have p : H a - G a ≤ H b - G b := m hab
  linarith only [p, bound mH cH a b]

/-- Po vynásobení faktorom 1 − q majú oba geometrické chvosty ohraničenú diskrétnu
primitívnu funkciu. Oba predpisy sa v nule zhodujú. -/
private theorem geometric_primitive (hq : 0 < q) (h1 : q < 1) :
    ∃ P : ℤ → ℝ, (∀ k, P (k+1) = P k + q^k.natAbs * (1-q)) ∧
      ∀ k, -q ≤ P k ∧ P k ≤ 1 := by
  let P := fun k : ℤ => if 0 ≤ k then 1 - q^k.natAbs else q^(k.natAbs+1) - q
  have pos (k : ℤ) (hk : 0 ≤ k) : P k = 1 - q^k.natAbs := if_pos hk
  have neg (k : ℤ) (hk : k ≤ 0) : P k = q^(k.natAbs+1) - q := by
    by_cases hz : k = 0
    · subst k
      simp [P]
    exact if_neg (by omega)
  have dP (k : ℤ) : P (k+1) = P k + q^k.natAbs * (1-q) := by
    by_cases hk : 0 ≤ k
    · rw [pos k hk, pos (k+1) (by omega), show (k+1).natAbs = k.natAbs+1 by omega,
        pow_succ]
      ring
    · rw [neg k (by omega), neg (k+1) (by omega),
        show (k+1).natAbs+1 = k.natAbs by omega, pow_succ]
      ring
  have mP : Monotone P := mono_primitive (f := fun k => q^k.natAbs * (1-q)) dP
    (fun k => mul_nonneg (pow_nonneg hq.le _) (sub_nonneg.mpr h1.le))
  have hz : P 0 = 0 := by simp [P]
  refine ⟨P,dP,fun k => ?_⟩
  rcases le_total 0 k with hk | hk
  · have h := mP hk
    rw [hz] at h
    exact ⟨(neg_nonpos.mpr hq.le).trans h, by
      rw [pos k hk]
      exact sub_le_self _ (pow_nonneg hq.le _)⟩
  · have h := mP hk
    rw [hz] at h
    refine ⟨?_,h.trans zero_le_one⟩
    rw [neg k hk]
    exact neg_le_sub_iff_le_add.mpr (by simpa using pow_nonneg hq.le (k.natAbs+1))

/-- Geometrický pokles zaručuje obojstrannú konvergenciu. Stredný člen je dolnou hranicou súčtu. -/
theorem geometric (hq : 0 < q) (h1 : q < 1) (hf : ∀ k, 0 ≤ f k)
    (hle : ∀ k, f k ≤ q^k.natAbs) : ∃ s, ZSum f s ∧ f 0 ≤ s := by
  obtain ⟨P,dP,hP⟩ := geometric_primitive hq h1
  obtain ⟨H,dH⟩ := primitive f
  have hd : 0 < 1-q := sub_pos.mpr h1
  have m : Monotone (fun k => P k - H k * (1-q)) := by
    apply monotone_int_of_le_succ
    intro k
    dsimp only
    rw [dP,dH,add_mul]
    linarith only [mul_le_mul_of_nonneg_right (hle k) hd.le]
  have bd (a b : ℤ) (hab : a ≤ b) : H b - H a ≤ (1+q)/(1-q) := by
    apply (le_div_iff₀ hd).mpr
    have p : P a - H a * (1-q) ≤ P b - H b * (1-q) := m hab
    linarith only [p,(hP a).1,(hP b).2]
  obtain ⟨s,hs⟩ := of_bound dH hf _ bd
  exact ⟨s,hs,hs.term_le hf 0⟩

end ZSum
end
end LognormalSimplex.Refinement
