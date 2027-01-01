import LognormalSimplex.Extension

/-! Najmenší prípustný druhý inverzný moment a súčasná polynomiálna aproximácia. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def score (L : Form) (t b : ℝ) (p : ℝ[X]) : ℝ := 2 * raise L t b p - L (p^2)

def height (L : Form) (t b : ℝ) := sSup (range (score L t b))

variable {D : Set ℝ} {L : Form} {t b c : ℝ}

theorem score_bound {a : ℝ} (h : ∀ p : ℝ[X], 0 ≤ liftAt L t b a (p^2)) (p : ℝ[X]) :
    score L t b p ≤ a := by
  have he := h (shift t * p + C (-1))
  rw [lift_square] at he
  unfold score
  linarith

theorem Admissible.bound (h : Admissible D L t b) (p : ℝ[X]) :
    score L t b p ≤ height L t b := by
  obtain ⟨a, ha, _⟩ := h
  exact le_csSup ⟨a, by rintro _ ⟨q, rfl⟩; exact score_bound ha q⟩ (mem_range_self p)

theorem score_near (L : Form) (t b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p, height L t b - score L t b p < ε := by
  have hh : height L t b - ε < height L t b := sub_lt_self _ he
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_lt_csSup (range_nonempty _) hh
  exact ⟨p, by linarith⟩

/-- Hmotnosť znížime na supremum hodnôt funkcie score tak, aby sa zachovala kladnosť na danej
oblasti. -/
theorem saturation (hd : D = univ ∨ D = Ici 0) (ht : D = Ici 0 → t ≤ 0)
    (h : Admissible D L t b) :
    ∃ ν : Law, IsFiniteMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ D) ∧ Represents ν (liftAt L t b (height L t b)) := by
  obtain ⟨a, ha, ha'⟩ := h
  have hle : height L t b ≤ a := csSup_le (range_nonempty _) (by
    rintro _ ⟨q, rfl⟩
    exact score_bound ha q)
  apply quadratic_measure hd
  · intro p
    have e : shift t * slopeAt t p + C (p.eval t) = p := by
      rw [shift_slope, sub_add_cancel]
    let q := slopeAt t p
    let u := p.eval t
    suffices 0 ≤ liftAt L t b (height L t b) ((shift t * q + C u)^2) by
      rwa [show shift t * q + C u = p from e] at this
    rw [lift_square]
    by_cases hz : u = 0
    · simp only [hz, mul_zero, zero_mul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
      rw [← lift_shift_sq L t b a]
      rw [← mul_pow]
      exact ha _
    · have hq := Admissible.bound (D := D) (L := L) (t := t) (b := b) ⟨a, ha, ha'⟩
        ((-u⁻¹) • q)
      unfold score at hq
      rw [map_smul, smul_eq_mul, smul_pow, map_smul, smul_eq_mul, neg_sq, inv_pow] at hq
      have hh := mul_le_mul_of_nonneg_left hq (sq_nonneg u)
      rw [mul_sub] at hh
      have he : u^2 * (2 * (-u⁻¹ * raise L t b q)) = -2 * u * raise L t b q := by
        field_simp
      rw [he, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz)] at hh
      linarith only [hh]
  · intro he p
    have hq := ha' he p
    simp only [lift_apply, eval_mul, eval_X, eval_pow] at hq ⊢
    nlinarith only [hq, mul_nonneg (sub_nonneg.mpr hle)
      (mul_nonneg (neg_nonneg.mpr (ht he)) (sq_nonneg (p.eval t)))]

def average (p q : ℝ[X]) := (1 / 2 : ℝ) • (p + q)

theorem twice_average (p q : ℝ[X]) : average p q + average p q = p + q := by
  rw [average, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

theorem score_delta (L : Form) (t b : ℝ) (p d : ℝ[X]) :
    score L t b (p + d) - score L t b p = 2 * raise L t b d - L (C 2 * p * d) - L (d^2) := by
  have he : (p + d)^2 = p^2 + C 2 * p * d + d^2 := by rw [map_ofNat]; ring
  simp only [score, he, map_add]
  ring

theorem score_average (L : Form) (t b c : ℝ) (p q d : ℝ[X]) :
    2 * (score L t ((b + c) / 2) (average p q + d) - score L t ((b + c) / 2) (average p q)) =
    (score L t b (p + d) - score L t b p) + (score L t c (q + d) - score L t c q) := by
  have he : 2 * L (C 2 * average p q * d) =
      L (C 2 * p * d) + L (C 2 * q * d) := by
    rw [two_mul, ← map_add, ← add_mul, ← mul_add, twice_average, mul_add, add_mul, map_add]
  simp only [score_delta, raise_apply]
  linarith only [he]

/-- Rovnaký prírastok oboch polynómov umožní porovnanie s ľubovoľným polynómom v strednom bode. -/
theorem near_average (h : Admissible D L t b) (k : Admissible D L t c)
    {p q : ℝ[X]} {ε : ℝ}
    (hp : height L t b - score L t b p < ε)
    (hq : height L t c - score L t c q < ε) :
    height L t ((b + c) / 2) - score L t ((b + c) / 2) (average p q) ≤ ε := by
  rw [sub_le_iff_le_add]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨r, rfl⟩
  let d := r - average p q
  have he := score_average L t b c p q d
  rw [show average p q + d = r from add_sub_cancel _ _] at he
  linarith only [he, h.bound (p + d), k.bound (q + d), hp, hq]

def defect (t : ℝ) (p : ℝ[X]) := shift t * p - 1

theorem defect_eval (t x : ℝ) (p : ℝ[X]) :
    eval x (defect t p) = (x - t) * p.eval x - 1 := by
  rw [defect, eval_sub, eval_mul, shift_eval, eval_one]

theorem defect_cost (L : Form) (t b : ℝ) (p : ℝ[X]) :
    liftAt L t b (height L t b) ((defect t p)^2) = height L t b - score L t b p := by
  have h := lift_square L t b (height L t b) (-1) p
  rw [map_neg, map_one, ← sub_eq_add_neg] at h
  rw [defect, h, score]
  ring

end
end LognormalSimplex.Moment
