import LognormalSimplex.InverseLaws

/-! Consequences of approximation at the least inverse second moment. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def stepSize (n : ℕ) := 1 / (n + 1 : ℝ)

theorem step_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

theorem step_le (n : ℕ) : stepSize n ≤ 1 := by
  rw [stepSize, one_div]
  exact inv_le_one_of_one_le₀ (by simp)

theorem step_limit : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def Approximates (L : Form) (t b : ℝ) (p : ℕ → ℝ[X]) : Prop :=
  ∀ n : ℕ, height L t b - score L t b (p n) ≤ stepSize n ^ 2

variable {D : Set ℝ} {L : Form} {t b c : ℝ} {p q : ℕ → ℝ[X]}

theorem simultaneous (h : Admissible D L t b) (k : Admissible D L t c) :
    ∃ p q, Approximates L t b p ∧ Approximates L t c q ∧
      Approximates L t ((b + c) / 2) (fun n => average (p n) (q n)) := by
  choose p hp using fun n => score_near L t b (pow_pos (step_pos n) 2)
  choose q hq using fun n => score_near L t c (pow_pos (step_pos n) 2)
  exact ⟨p, q, fun n => (hp n).le, fun n => (hq n).le,
    fun n => near_average h k (hp n) (hq n)⟩

namespace InverseLaw

variable (A : InverseLaw D L t b)

theorem small_error (hp : Approximates L t b p) (r : ℝ[X]) :
    Tendsto (fun n => ∫ x, |r.eval x * (defect t (p n)).eval x| ∂A.pre) atTop (𝓝 0) := by
  let c := ∫ x, (r.eval x)^2 ∂A.pre
  have ht : Tendsto (fun n => stepSize n * (c + 1)) atTop (𝓝 0) := by
    simpa using step_limit.mul_const (c + 1)
  refine squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) ht
  let e := defect t (p n)
  let d := stepSize n
  have hd : 0 < d := step_pos n
  have hi : Integrable (fun x => |r.eval x * e.eval x|) A.pre := by
    have := (A.data (r * e)).1.abs
    simp only [eval_mul] at this
    exact this
  have h₁ := (A.data.int_sq r).1.const_mul (d^2)
  have h₂ := (A.data.int_sq e).1
  have he : (∫ x, e.eval x ^ 2 ∂A.pre) ≤ d^2 := (A.cost (p n)).le.trans (hp n)
  have hh : (∫ x, 2 * d * |r.eval x * e.eval x| ∂A.pre) ≤
      ∫ x, d^2 * r.eval x ^ 2 + e.eval x ^ 2 ∂A.pre := by
    refine integral_mono (hi.const_mul _) (h₁.add h₂) ?_
    intro x
    change 2 * d * |r.eval x * e.eval x| ≤ d^2 * r.eval x ^ 2 + e.eval x ^ 2
    rw [abs_mul]
    nlinarith only [sq_nonneg (d*|r.eval x| - |e.eval x|), sq_abs (e.eval x),
      congrArg (fun y : ℝ => d^2 * y) (sq_abs (r.eval x))]
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul] at hh
  have hc : 0 ≤ c := integral_nonneg (fun x => sq_nonneg _)
  change 2 * d * _ ≤ d^2 * c + _ at hh
  change _ ≤ d * (c + 1)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * d by positivity)
  nlinarith only [hh, he, mul_nonneg (sq_nonneg d) (show 0 ≤ c + 1 by positivity)]

theorem defect_small (hp : Approximates L t b p) :
    Tendsto (fun n => ∫ x, |(defect t (p n)).eval x| ∂A.law) atTop (𝓝 0) := by
  refine (A.small_error hp (shift t ^ 2)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [A.change]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [eval_pow, shift_eval, abs_mul, abs_of_nonneg (sq_nonneg _)]

include A in
theorem mean_limit (hp : Approximates L t b p) :
    Tendsto (fun n => L (p n)) atTop (𝓝 b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (A.small_error hp (shift t))
  rw [Real.norm_eq_abs]
  have h := (A.data (shift t * defect t (p n))).2
  have he : shift t * defect t (p n) = shift t ^ 2 * p n - shift t := by unfold defect; ring
  rw [he, map_sub, lift_shift_sq, lift_shift] at h
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
  rw [← h]
  refine abs_integral_le_integral_abs.trans ?_
  apply le_of_eq
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [shift_eval, defect_eval]
  ring_nf

include A in
theorem shifted_mean_limit (hp : Approximates L t b p) :
    Tendsto (fun n => L (shift t * p n)) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (A.defect_small hp)
  have he := (A.represented (defect t (p n))).2
  rw [show L (defect t (p n)) = L (shift t * p n) - 1 by rw [defect, map_sub, A.unit]] at he
  rw [Real.norm_eq_abs, ← he]
  exact abs_integral_le_integral_abs

include A in
theorem second_bound (hp : Approximates L t b p) (n : ℕ) :
    L ((p n)^2) ≤ 2 * (1 + height L t b) := by
  let e := defect t (p n)
  have hi : Integrable (fun x => ((x - t) * eval x (p n))^2) A.pre := by
    have := (A.data.int_sq (shift t * p n)).1
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    exact this
  have he := (A.data.int_sq e).1.const_mul (2 : ℝ)
  have hh : (∫ x, ((x - t) * eval x (p n))^2 ∂A.pre) ≤
      ∫ x, 2 * (eval x e)^2 + 2 ∂A.pre := by
    refine integral_mono hi (he.add (integrable_const _)) ?_
    intro x
    change ((x - t) * eval x (p n))^2 ≤ 2 * (eval x e)^2 + 2
    rw [show eval x e = _ from defect_eval t x (p n)]
    nlinarith only [sq_nonneg ((x - t) * eval x (p n) - 2)]
  rw [A.preMoment, integral_add he (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, A.mass] at hh
  have hs : (∫ x, eval x e ^ 2 ∂A.pre) ≤ 1 :=
    (A.cost _).le.trans ((hp n).trans (pow_le_one₀ (step_pos n).le (step_le n)))
  linarith only [hs, hh]

end InverseLaw

end
end LognormalSimplex.Moment
