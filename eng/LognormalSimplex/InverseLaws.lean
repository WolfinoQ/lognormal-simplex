import LognormalSimplex.Saturation
import LognormalSimplex.MomentRefinement

/-! Passing from the extension to probability solutions of the original problem. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def tilt (μ : Law) (g : ℝ → ℝ) : Law := μ.withDensity fun x => ENNReal.ofReal (g x)

variable {D : Set ℝ} {μ : Law} {L : Form} {t b c : ℝ}

theorem tilt_integral (μ : Law) {g : ℝ → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (f : ℝ → ℝ) : (∫ x, f x ∂tilt μ g) = ∫ x, g x * f x ∂μ := by
  unfold tilt
  rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hn x), smul_eq_mul]

theorem tilt_integrable {g : ℝ → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (f : ℝ → ℝ) : Integrable f (tilt μ g) ↔ Integrable (fun x => g x * f x) μ := by
  unfold tilt
  rw [integrable_withDensity_iff_integrable_smul' hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun x => ENNReal.toReal_ofReal (hn x), smul_eq_mul]

theorem tilt_pair (μ : Law) {K : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ K) :
    tilt μ (fun x => K + g x) + tilt μ (fun x => K - g x) = ENNReal.ofReal (2 * K) • μ := by
  unfold tilt
  rw [← withDensity_add_right _ (measurable_const.sub hg).ennreal_ofReal,
    ← withDensity_const]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  rw [Pi.add_apply, ← ENNReal.ofReal_add (by linarith [(abs_le.mp (hb x)).1] : 0 ≤ K + g x)
    (sub_nonneg.mpr (abs_le.mp (hb x)).2), show K + g x + (K - g x) = 2 * K by ring]

/-- The finite measure `pre` represents the extension. Its weight (x − t)² yields a probability. -/
structure InverseLaw (D : Set ℝ) (L : Form) (t b : ℝ) where
  pre : Law
  finite : IsFiniteMeasure pre
  carrier : ∀ᵐ x ∂pre, x ∈ D
  data : Represents pre (liftAt L t b (height L t b))
  unit : L 1 = 1

namespace InverseLaw
variable (A : InverseLaw D L t b)

instance : IsFiniteMeasure A.pre := A.finite

def law : Law := tilt A.pre fun x => (x - t)^2

theorem onDomain : ∀ᵐ x ∂A.law, x ∈ D :=
  A.carrier.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem change (f : ℝ → ℝ) : (∫ x, f x ∂A.law) = ∫ x, (x - t)^2 * f x ∂A.pre :=
  tilt_integral _ (by fun_prop) (fun _ => sq_nonneg _) _

theorem represented : Represents A.law L := by
  intro p
  have hp := A.data (shift t ^ 2 * p)
  rw [lift_shift_sq] at hp
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hp
  rw [A.change, law, tilt_integrable (by fun_prop) (fun _ => sq_nonneg _)]
  exact hp

instance : IsProbabilityMeasure A.law := by
  have hi := A.represented 1
  simp only [eval_one, integral_const, smul_eq_mul, mul_one, measureReal_def, A.unit] at hi
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hi.2⟩

theorem valid : Valid D L A.law :=
  ⟨inferInstance, A.onDomain, fun p => by rw [measureReal_univ_eq_one, one_mul]; exact A.represented p⟩

theorem mass : A.pre.real univ = height L t b := by
  have h := (A.data 1).2
  simpa only [eval_one, integral_const, smul_eq_mul, mul_one, liftAt, raise_one] using h

theorem first : (∫ x, (x - t) ∂A.pre) = b := by
  have h := (A.data (shift t)).2
  rwa [lift_shift, show (fun x => eval x (shift t)) = (fun x => x - t) from funext (shift_eval t)] at h

theorem preMoment (p : ℝ[X]) : (∫ x, ((x - t) * p.eval x)^2 ∂A.pre) = L (p^2) := by
  have h := (A.represented.int_sq p).2
  rw [A.change] at h
  simp_rw [mul_pow]
  exact h

theorem cost (p : ℝ[X]) : (∫ x, (eval x (defect t p))^2 ∂A.pre) =
    height L t b - score L t b p :=
  (A.data.int_sq _).2.trans (defect_cost L t b p)

theorem int_y (n : ℕ) : Integrable (fun x => (x - t)^n) A.pre := by
  have h := (A.data (shift t ^ n)).1
  simpa only [eval_pow, eval_sub, eval_C, eval_X] using h

end InverseLaw

end
end LognormalSimplex.Moment
