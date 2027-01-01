import LognormalSimplex.MomentSpace

/-! Nezápornosť na osi alebo polosi pomocou delenia v bode minima. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

abbrev shift (t : ℝ) : ℝ[X] := X - C t

theorem shift_eval (t x : ℝ) : (shift t).eval x = x - t := by simp [shift]

theorem quotient_eq (t : ℝ) (p : ℝ[X]) :
    shift t * (p /ₘ shift t) = p - C (p.eval t) := by
  have h := modByMonic_add_div p (monic_X_sub_C t)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

def slopeAt (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := p /ₘ shift t
  map_add' := by
    intro p q
    apply mul_left_cancel₀ (X_sub_C_ne_zero t)
    change shift t * _ = shift t * _
    rw [mul_add, quotient_eq, quotient_eq, quotient_eq, eval_add, map_add]
    ring
  map_smul' := by
    intro a p
    apply mul_left_cancel₀ (X_sub_C_ne_zero t)
    change shift t * _ = shift t * (a • _)
    rw [quotient_eq, mul_smul_comm, quotient_eq, eval_smul, smul_eq_mul, map_mul]
    simp only [smul_eq_C_mul]
    ring

theorem shift_slope (t : ℝ) (p : ℝ[X]) :
    shift t * slopeAt t p = p - C (p.eval t) := quotient_eq t p

theorem slope_shift (t : ℝ) (p : ℝ[X]) : slopeAt t (shift t * p) = p :=
  mul_divByMonic_cancel_left p (monic_X_sub_C t)

theorem slope_C (t a : ℝ) : slopeAt t (C a) = 0 := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero t)
  rw [← show shift t = X - C t by rfl, shift_slope, eval_C, sub_self, mul_zero]

theorem slope_degree (t : ℝ) (p : ℝ[X]) :
    (slopeAt t p).natDegree = p.natDegree - 1 := by
  change (p /ₘ (X - C t)).natDegree = _
  rw [natDegree_divByMonic _ (monic_X_sub_C t), natDegree_X_sub_C]

theorem poly_min {D : Set ℝ} (hd : D = univ ∨ D = Ici 0)
    (p : ℝ[X]) (h : ∀ x ∈ D, 0 ≤ p.eval x) :
    ∃ a ∈ D, ∀ x ∈ D, p.eval a ≤ p.eval x := by
  have hz : (0 : ℝ) ∈ D := by rcases hd with rfl|rfl <;> simp
  have hcl : IsClosed D := by
    rcases hd with rfl|rfl
    · exact isClosed_univ
    · exact isClosed_Ici
  by_cases hp : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp]
    exact ⟨0, hz, fun x _ => by simp⟩
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp))
    (z := fun x => x) tendsto_norm_cocompact_atTop
  obtain ⟨s, hs, hs'⟩ := mem_cocompact.mp (ht.eventually (eventually_gt_atTop (p.eval 0)))
  have hc : IsCompact (D ∩ {x | p.eval x ≤ p.eval 0}) := by
    refine hs.of_isClosed_subset (hcl.inter (isClosed_le p.continuous continuous_const)) ?_
    rintro x ⟨hx, hp'⟩
    by_contra hn
    have hh : p.eval 0 < ‖p.eval x‖ := hs' hn
    rw [Real.norm_eq_abs, abs_of_nonneg (h x hx)] at hh
    exact hh.not_ge hp'
  obtain ⟨a, ha, hh⟩ := hc.exists_isMinOn ⟨0, hz, show p.eval 0 ≤ p.eval 0 from le_rfl⟩ p.continuous.continuousOn
  refine ⟨a, ha.1, fun x hx => ?_⟩
  by_cases hx' : p.eval x ≤ p.eval 0
  · exact hh ⟨hx, hx'⟩
  · exact le_trans ha.2 (le_of_not_ge hx')

theorem factor_min {D : Set ℝ} (hd : D = univ ∨ D = Ici 0)
    (p : ℝ[X]) (hp : 0 < p.natDegree) (a : ℝ) (ha : a ∈ D)
    (hh : ∀ x ∈ D, p.eval a ≤ p.eval x) :
    ∃ r q : ℝ[X], q.natDegree < p.natDegree ∧ (∀ x ∈ D, 0 ≤ q.eval x) ∧
      (r = shift a ^ 2 ∨ (r = X ∧ D = Ici 0)) ∧ p = C (p.eval a) + r * q := by
  let v := slopeAt a p
  have he (x : ℝ) : (x - a) * v.eval x = p.eval x - p.eval a := by
    have := congrArg (eval x) (shift_slope a p)
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using this
  have hr (x : ℝ) (hx : a < x) : 0 ≤ v.eval x := by
    have hx' : x ∈ D := by
      rcases hd with rfl|rfl
      · exact mem_univ x
      · exact (show 0 ≤ a from ha).trans hx.le
    exact nonneg_of_mul_nonneg_right ((he x).symm ▸ sub_nonneg.mpr (hh x hx') :
      0 ≤ (x - a) * v.eval x) (sub_pos.mpr hx)
  have hr' : 0 ≤ v.eval a :=
    ge_of_tendsto (v.continuous.continuousWithinAt (s := Ioi a) (x := a))
      (eventually_mem_nhdsWithin.mono hr)
  by_cases hb : a = 0 ∧ D = Ici 0
  · rcases hb with ⟨rfl, rfl⟩
    refine ⟨X, v, ?_, ?_, Or.inr ⟨rfl, rfl⟩, ?_⟩
    · simp only [v, slope_degree]
      omega
    · intro x hx
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl|h'
      · exact hr'
      · exact hr x h'
    · have h := shift_slope 0 p
      simp only [shift, map_zero, sub_zero] at h
      rw [show X * v = p - C (p.eval 0) from h, add_sub_cancel]
  have hl : ∀ᶠ x in 𝓝[<] a, x ∈ D := by
    rcases hd with rfl|rfl
    · exact Eventually.of_forall fun _ => mem_univ _
    · have ha' : 0 < a := lt_of_le_of_ne ha (fun h => hb ⟨h.symm, rfl⟩)
      exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ha')
  have hv : v.eval a = 0 := by
    refine le_antisymm (le_of_tendsto
      (v.continuous.continuousWithinAt (s := Iio a) (x := a)) ?_) hr'
    filter_upwards [hl, self_mem_nhdsWithin] with x hx hxa
    have h' : (0 : ℝ) ≤ (x - a) * v.eval x := by rw [he]; exact sub_nonneg.mpr (hh x hx)
    by_contra! hneg
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr (show x < a from hxa)) hneg).not_ge h'
  let q := slopeAt a v
  have hq : shift a ^ 2 * q = p - C (p.eval a) := by
    rw [sq, mul_assoc, show shift a * q = _ from shift_slope a v, hv, map_zero, sub_zero]
    exact shift_slope a p
  have hqn (x : ℝ) (hx : x ∈ D) (hne : a ≠ x) : 0 ≤ q.eval x := by
    have hx' := congrArg (eval x) hq
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hx'
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
    rw [hx']
    exact sub_nonneg.mpr (hh x hx)
  refine ⟨shift a^2, q, ?_, ?_, Or.inl rfl, by rw [hq, add_sub_cancel]⟩
  · simp only [q, v, slope_degree]
    omega
  · intro x hx
    by_cases hax : a = x
    · subst x
      apply ge_of_tendsto (q.continuous.continuousWithinAt (s := Ioi a) (x := a))
      filter_upwards [self_mem_nhdsWithin] with y hy
      apply hqn y _ (show a < y from hy).ne
      rcases hd with rfl|rfl
      · exact mem_univ y
      · exact (show 0 ≤ a from ha).trans (show a < y from hy).le
    · exact hqn x hx hax

theorem form_C (L : Form) (a : ℝ) : L (C a) = a * L 1 := by
  have he : C a = a • (1 : ℝ[X]) := by rw [smul_eq_C_mul, mul_one]
  rw [he, map_smul, smul_eq_mul]

theorem quadratic_positive {D : Set ℝ} (hd : D = univ ∨ D = Ici 0)
    (L : Form) (hL : ∀ p : ℝ[X], 0 ≤ L (p^2))
    (hX : D = Ici 0 → ∀ p : ℝ[X], 0 ≤ L (X * p^2))
    (p : ℝ[X]) (h : ∀ x ∈ D, 0 ≤ p.eval x) : 0 ≤ L p := by
  have h1 : 0 ≤ L 1 := by simpa using hL 1
  obtain ⟨a, ha, hm⟩ := poly_min hd p h
  have hc : 0 ≤ L (C (p.eval a)) := by rw [form_C]; exact mul_nonneg (h a ha) h1
  by_cases hp : p.natDegree = 0
  · obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hp
    simpa using hc
  obtain ⟨r, q, hq, hn, hr, he⟩ := factor_min hd p (Nat.pos_of_ne_zero hp) a ha hm
  let G := L.comp (LinearMap.mulLeft ℝ r)
  have hg (b : ℝ[X]) : 0 ≤ G (b^2) := by
    change 0 ≤ L (r * b^2)
    rcases hr with rfl | ⟨rfl, he'⟩
    · rw [← mul_pow]
      exact hL _
    · exact hX he' _
  have hx (he' : D = Ici 0) (b : ℝ[X]) : 0 ≤ G (X * b^2) := by
    change 0 ≤ L (r * (X * b^2))
    rcases hr with rfl|⟨rfl, _⟩
    · rw [mul_left_comm, ← mul_pow]
      exact hX he' _
    · rw [← mul_assoc, ← sq, ← mul_pow]
      exact hL _
  have hrq : 0 ≤ L (r * q) := quadratic_positive hd G hg hx q hn
  calc
    0 ≤ L (C (p.eval a)) + L (r * q) := add_nonneg hc hrq
    _ = L p := by rw [← map_add, ← he]
termination_by p.natDegree

theorem quadratic_measure {D : Set ℝ} (hd : D = univ ∨ D = Ici 0)
    (L : Form) (hL : ∀ p : ℝ[X], 0 ≤ L (p^2))
    (hX : D = Ici 0 → ∀ p : ℝ[X], 0 ≤ L (X * p^2)) :
    ∃ μ : Law, IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ D) ∧ Represents μ L := by
  obtain ⟨G, hG⟩ := extendPoly L (quadratic_positive hd L hL hX)
  obtain ⟨μ, hi, hp, _, hs⟩ := realize hG
  refine ⟨μ, hi, ?_, hp⟩
  rcases hd with rfl|rfl
  · exact Eventually.of_forall fun _ => mem_univ _
  · exact hs rfl

end
end LognormalSimplex.Moment
