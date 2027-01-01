import LognormalSimplex.ConeOrder
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The full solution set of the Stieltjes moment problem and its cone of finite measures. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

abbrev Law := Measure ℝ≥0
def power (n : ℕ) (x : ℝ≥0) : ℝ := (x : ℝ)^n
def target (c : ℝ) (n : ℕ) := Real.sqrt (c^(n^2))

/-- Condition (58) of Arratia, Goldstein and Kochman. An atom at zero is allowed. -/
def V (c : ℝ) : Set (ProbabilityMeasure ℝ≥0) :=
  {μ | ∀ n : ℕ, Integrable (power n) (μ : Law) ∧
    (∫ x, power n x ∂(μ : Law)) = target c n}

def cone (S : Set (ProbabilityMeasure ℝ≥0)) (μ : Law) : Prop :=
  μ = 0 ∨ ∃ ν ∈ S, ∃ t : ℝ≥0∞, t ≠ ⊤ ∧ μ = t • (ν : Law)

/-- The lattice definition of a simplex due to Choquet and Meyer.
It suffices to show that some pair has no meet. -/
def ConeLattice (S : Set (ProbabilityMeasure ℝ≥0)) : Prop :=
  HasConeMeets (cone S) ∧
  ∀ a b, cone S a → cone S b → ∃ m, cone S m ∧ Below (cone S) a m ∧
    Below (cone S) b m ∧ ∀ z, cone S z → Below (cone S) a z → Below (cone S) b z →
      Below (cone S) m z

def integralN (μ : Law) (n : ℕ) := ∫⁻ x, ENNReal.ofReal (power n x) ∂μ
def C (c : ℝ) (μ : Law) : Prop :=
  IsFiniteMeasure μ ∧ ∀ n : ℕ, integralN μ n = μ Set.univ * ENNReal.ofReal (target c n)

theorem power_nonneg (μ : Law) (n : ℕ) : 0 ≤ᶠ[ae μ] power n :=
  Filter.Eventually.of_forall fun x => pow_nonneg x.property _

theorem mem_V (c : ℝ) (μ : ProbabilityMeasure ℝ≥0) :
    μ ∈ V c ↔ ∀ n, integralN (μ : Law) n = ENNReal.ofReal (target c n) := by
  constructor
  · intro h n
    obtain ⟨hi,he⟩ := h n
    exact (ofReal_integral_eq_lintegral_ofReal hi (power_nonneg _ n)).symm.trans
      (congrArg ENNReal.ofReal he)
  · intro h n
    have hm : Continuous (power n) := by unfold power; fun_prop
    have ha := hm.aestronglyMeasurable (μ := (μ : Law))
    have hn := power_nonneg (μ : Law) n
    refine ⟨⟨ha,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩,?_⟩
    · change integralN _ _ < ⊤
      rw [h]; exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hn ha]
      change (integralN _ _).toReal = _
      rw [h, target, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

theorem cone_eq (c : ℝ) : cone (V c) = C c := by
  funext μ
  apply propext
  constructor
  · rintro (rfl | ⟨ν,hν,t,ht,rfl⟩)
    · exact ⟨inferInstance, by simp [integralN]⟩
    · have hmass : (t • (ν : Law)) Set.univ = t := by simp
      refine ⟨⟨by rw [hmass]; exact lt_top_iff_ne_top.mpr ht⟩,fun n => ?_⟩
      rw [hmass]
      unfold integralN
      rw [lintegral_smul_measure, smul_eq_mul]
      exact congrArg (t * ·) ((mem_V c ν).mp hν n)
  · rintro ⟨hfin,h⟩
    by_cases hz : μ = 0
    · exact Or.inl hz
    have ht := measure_ne_top μ Set.univ
    have hn := Measure.measure_univ_ne_zero.mpr hz
    let t := μ Set.univ
    let ν : ProbabilityMeasure ℝ≥0 :=
      ⟨t⁻¹ • μ, ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel hn ht⟩⟩
    refine Or.inr ⟨ν,(mem_V c ν).mpr ?_, t, ht, ?_⟩
    · intro n
      change integralN (t⁻¹ • μ) n = _
      unfold integralN
      rw [lintegral_smul_measure, smul_eq_mul]
      change t⁻¹ * integralN μ n = _
      rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hn ht, one_mul]
    · change μ = t • (t⁻¹ • μ)
      rw [smul_smul, ENNReal.mul_inv_cancel hn ht, one_smul]

theorem C_add {c : ℝ} (a b : Law) (ha : C c a) (hb : C c b) : C c (a+b) := by
  haveI := ha.1
  haveI := hb.1
  refine ⟨inferInstance, fun n => ?_⟩
  rw [Measure.add_apply, add_mul, ← ha.2, ← hb.2]
  exact lintegral_add_measure _ _ _

theorem C_cancel {c : ℝ} {a b d : Law} (ha : C c a) (h : a+b = a+d) : b=d := by
  haveI := ha.1
  ext s
  apply (ENNReal.add_right_inj (measure_ne_top a s)).mp
  rw [← Measure.add_apply, ← Measure.add_apply, h]

end
end LognormalSimplex.Refinement.Three
