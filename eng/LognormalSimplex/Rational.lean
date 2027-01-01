import LognormalSimplex.Perturbation

/-! Two scalar constraints for a bounded rational perturbation. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def denominator (t e : ℝ) : ℝ[X] := shift t ^ 2 + C (e^2)

theorem denominator_eval (t e x : ℝ) :
    eval x (denominator t e) = (x - t)^2 + e^2 := by
  rw [denominator, eval_add, eval_C, eval_pow, shift_eval]

theorem vanish_on_multiples (G : Form) (t e : ℝ) (h0 : G 1 = 0)
    (h1 : G (shift t) = 0) (h : ∀ r, G (denominator t e * r) = 0) (p : ℝ[X]) : G p = 0 := by
  by_cases hp : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp, form_C, h0, mul_zero]
  let r := slopeAt t (slopeAt t p)
  have hr : r.natDegree < p.natDegree := by simp only [r, slope_degree]; omega
  have hi := vanish_on_multiples G t e h0 h1 h r
  have hd : G (shift t ^ 2 * r) = 0 := by
    have hg := h r
    rw [denominator, add_mul, map_add, C_mul', map_smul, smul_eq_mul, hi, mul_zero, add_zero] at hg
    exact hg
  have he : shift t ^ 2 * r = p - C (p.eval t) - C ((slopeAt t p).eval t) * shift t := by
    unfold r
    rw [sq, mul_assoc, shift_slope, mul_sub, shift_slope, mul_comm (shift t) (C _)]
  rw [he, map_sub, map_sub, form_C, h0, C_mul', map_smul, smul_eq_mul, h1, mul_zero, mul_zero,
    sub_zero, sub_zero] at hd
  exact hd
termination_by p.natDegree

variable {e : ℝ}

theorem cutoff_estimate (he : 0 < e) (y : ℝ) :
    |e^2 * (y / (y^2 + e^2))| ≤ e := by
  rw [← mul_div_assoc, abs_div, abs_of_pos (by positivity : 0 < y^2 + e^2),
    div_le_iff₀ (by positivity : 0 < y^2 + e^2)]
  rw [abs_mul, abs_of_pos (pow_pos he 2)]
  have hh : e * |y| ≤ y^2 + e^2 := by nlinarith [sq_abs y, sq_nonneg (|y|-e)]
  nlinarith only [mul_le_mul_of_nonneg_left hh he.le]

def pole (t : ℝ) (he : 0 < e) : Test :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (x - t) / ((x - t)^2 + e^2), by
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro x; positivity⟩ (e⁻¹ + e⁻¹) (by
        intro x y
        have h (z : ℝ) : ‖(z - t) / ((z - t)^2 + e^2)‖ ≤ e⁻¹ := by
          apply le_of_mul_le_mul_left _ (pow_pos he 2)
          have hh := cutoff_estimate he (z - t)
          rw [abs_mul, abs_of_pos (pow_pos he 2)] at hh
          rw [Real.norm_eq_abs, show e^2 * e⁻¹ = e by field_simp]
          exact hh
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (h x) (h y)))

def bell (t : ℝ) (he : 0 < e) : Test :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => ((x - t)^2 + e^2)⁻¹, by
      apply Continuous.inv₀
      · fun_prop
      · intro x; positivity⟩ ((e^2)⁻¹ + (e^2)⁻¹) (by
        intro x y
        have h (z : ℝ) : ‖((z - t)^2 + e^2)⁻¹‖ ≤ (e^2)⁻¹ := by
          rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((z - t)^2 + e^2)⁻¹)]
          exact inv_anti₀ (pow_pos he 2) (le_add_of_nonneg_left (sq_nonneg _))
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (h x) (h y)))

theorem pole_apply (t : ℝ) (he : 0 < e) (x : ℝ) :
    pole t he x = (x - t) / ((x - t)^2 + e^2) := rfl

theorem bell_apply (t : ℝ) (he : 0 < e) (x : ℝ) :
    bell t he x = ((x - t)^2 + e^2)⁻¹ := rfl

variable {D : Set ℝ} {L : Form} {t b c m : ℝ} (he : 0 < e)

namespace InverseLaw

variable (A : InverseLaw D L t b)

theorem pole_multiple (r : ℝ[X]) :
    A.twist (pole t he) (denominator t e * r) = L (shift t * r) := by
  rw [A.twist_apply, ← (A.represented _).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [pole_apply, eval_mul, denominator_eval, eval_mul, shift_eval]
  field_simp

theorem bell_multiple (r : ℝ[X]) :
    A.twist (bell t he) (denominator t e * r) = L r := by
  rw [A.twist_apply, ← (A.represented _).2]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [bell_apply, eval_mul, denominator_eval]
  field_simp

theorem pole_shift :
    A.twist (pole t he) (shift t) = 1 - e^2 * A.twist (bell t he) 1 := by
  rw [A.twist_apply, A.twist_apply, ← integral_const_mul]
  have hi := (A.weighted_integrable (bell t he) 1).const_mul (e^2)
  have heq : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂A.law := by simp
  conv_rhs => lhs; rw [heq]
  rw [← integral_sub (integrable_const _) hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [eval_one, pole_apply, shift_eval, bell_apply]
  field_simp
  ring

theorem bell_shift :
    A.twist (bell t he) (shift t) = A.twist (pole t he) 1 := by
  rw [A.twist_apply, A.twist_apply]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [eval_one, pole_apply, shift_eval, bell_apply, div_eq_mul_inv, mul_one, mul_comm]

end InverseLaw

theorem solve_two {u v : ℝ} (h : u ≠ 0) (x y : ℝ) :
    ∃ a d : ℝ, a * u + d * v = x ∧ a * (-(e^2) * v) + d * u = y := by
  have hn : 0 < u^2 + e^2 * v^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
  refine ⟨(x * u - y * v) / (u^2 + e^2 * v^2), (y * u + x * e^2 * v) / (u^2 + e^2 * v^2), ?_, ?_⟩ <;>
    field_simp <;> ring

/-- Cancel the constant and linear terms. Multiples of the common denominator cancel automatically.
-/
theorem rational_balance (M : InverseLaw D L t m)
    (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (hne : A.twist (pole t he) 1 ≠ B.twist (pole t he) 1) :
    ∃ g h : Test, Balanced M A B (pole t he) g h := by
  let f := pole t he
  let j := bell t he
  obtain ⟨a, d, hu, hv⟩ := solve_two (e := e) (v := A.twist j 1 - B.twist j 1)
    (sub_ne_zero.mpr hne) (B.twist f 1 - M.twist f 1)
    (B.twist f (shift t) - M.twist f (shift t))
  let g := a • f + d • j
  let h := (-1 - a) • f + (-d) • j
  let G := M.twist f + A.twist g + B.twist h
  have eq (r : ℝ[X]) : G r = M.twist f r +
      (a * A.twist f r + d * A.twist j r) +
      ((-1 - a) * B.twist f r + -d * B.twist j r) := by
    simp only [G, g, h, LinearMap.add_apply, A.twist_linear, B.twist_linear]
  have h0 : G 1 = 0 := by
    rw [eq]
    unfold f j at *
    linarith only [hu]
  have h1 : G (shift t) = 0 := by
    rw [eq]
    unfold f j at *
    rw [B.pole_shift, M.pole_shift] at hv
    rw [M.pole_shift, A.pole_shift, A.bell_shift, B.pole_shift, B.bell_shift]
    linarith only [hv]
  have hQ (r : ℝ[X]) : G (denominator t e * r) = 0 := by
    rw [eq]
    unfold f j
    rw [M.pole_multiple, A.pole_multiple, B.pole_multiple, A.bell_multiple, B.bell_multiple]
    ring
  exact ⟨g, h, vanish_on_multiples G t e h0 h1 hQ⟩

end
end LognormalSimplex.Moment
