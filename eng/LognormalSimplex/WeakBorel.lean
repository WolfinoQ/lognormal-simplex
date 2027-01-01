import LognormalSimplex.Representation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! On the extreme boundary we explicitly use the Borel σ-algebra of the subspace
for the weak topology. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

open scoped Topology

theorem boundary_measurable (S : Set Prob) :
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    Measurable (fun a : Boundary S => (a.val : Law)) := by
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  haveI : BorelSpace (Boundary S) := ⟨rfl⟩
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun a : Boundary S => (a.val : Law)) BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro a
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (μs := fun b : Boundary S => b.val) (L := 𝓝 a) continuous_subtype_val.continuousAt hs

/-- Both measurability of the family and equality of mixtures are tested on Borel sets. -/
theorem no_unique_evaluation {α : Type*} [MeasurableSpace α] (c : ℝ) (hc : 1 < c)
    (k : α → Prob) (hV : ∀ a, k a ∈ V c)
    (hm : ∀ s : Set ℝ≥0, MeasurableSet s → Measurable (fun a => (k a : Law) s)) :
    ¬ ∀ ν ∈ V c, ∃! ρ : ProbabilityMeasure α,
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (k a : Law) s ∂(ρ : Measure α)) = (ν : Law) s := by
  have hk : Measurable k :=
    (Measure.measurable_of_measurable_coe (fun a => (k a : Law)) hm).subtype_mk
  intro H
  apply no_unique_family hk hc hV
  intro ν hν
  apply (existsUnique_congr _).mpr (H ν hν)
  intro ρ
  constructor
  · intro he s hs
    exact (mix_apply hk ρ hs).symm.trans (congrArg (fun m : Law => m s) he)
  · intro h
    ext s hs
    exact (mix_apply hk ρ hs).trans (h s hs)

/-- Mixing on the extreme boundary. Equality is tested on all Borel subsets of the
half-line. No existence theorem for representations is assumed. -/
theorem AGK_weakBorel (c : ℝ) (hc : 1 < c) :
    letI : MeasurableSpace (Boundary (V c)) := borel (Boundary (V c))
    ¬ ∀ ν ∈ V c, ∃! ρ : ProbabilityMeasure (Boundary (V c)),
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (a.val : Measure ℝ≥0) s ∂(ρ : Measure (Boundary (V c)))) =
          (ν : Measure ℝ≥0) s := by
  letI : MeasurableSpace (Boundary (V c)) := borel (Boundary (V c))
  exact no_unique_evaluation c hc (fun a : Boundary (V c) => a.val)
    (fun a => a.property.1) (Measure.measurable_measure.mp (boundary_measurable (V c)))

/-- The moment condition with the real exponent exactly as in equation (58). -/
def AGK58 (c : ℝ) : Set (ProbabilityMeasure ℝ≥0) :=
  {μ | ∀ n : ℕ, Integrable (fun x : ℝ≥0 => (x : ℝ)^n) (μ : Measure ℝ≥0) ∧
    (∫ x, (x : ℝ)^n ∂(μ : Measure ℝ≥0)) = c ^ ((n : ℝ)^2 / 2)}

theorem AGK58_eq (c : ℝ) (hc : 1 < c) : AGK58 c = V c := by
  have ht (n : ℕ) : c ^ ((n : ℝ)^2 / 2) = target c n := by
    have e : (n : ℝ)^2 / 2 = ((n^2 : ℕ) : ℝ) * (1/2) := by push_cast; ring
    rw [e, Real.rpow_mul (le_trans zero_le_one hc.le), Real.rpow_natCast,
      target, Real.sqrt_eq_rpow]
  unfold AGK58 V
  simp_rw [ht]
  rfl

/-- The stronger assertion for an arbitrary measurable parameter space. -/
theorem AGK_family {α : Type*} [MeasurableSpace α] (c : ℝ) (hc : 1 < c)
    (k : α → ProbabilityMeasure ℝ≥0) (hV : ∀ a, k a ∈ AGK58 c)
    (hm : ∀ s : Set ℝ≥0, MeasurableSet s → Measurable (fun a => (k a : Measure ℝ≥0) s)) :
    ¬ ∀ ν ∈ AGK58 c, ∃! ρ : ProbabilityMeasure α,
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (k a : Measure ℝ≥0) s ∂(ρ : Measure α)) = (ν : Measure ℝ≥0) s := by
  rw [AGK58_eq c hc] at hV ⊢
  exact no_unique_evaluation c hc k hV hm

/-- Arratia, Goldstein and Kochman, Probability Surveys 16 (2019), equation (58) and question on p. 46. -/
theorem AGK_original (c : ℝ) (hc : 1 < c) :
    let S := AGK58 c
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ¬ ∀ ν ∈ S, ∃! ρ : ProbabilityMeasure (Boundary S),
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (a.val : Measure ℝ≥0) s ∂(ρ : Measure (Boundary S))) =
          (ν : Measure ℝ≥0) s := by
  rw [AGK58_eq c hc]
  exact AGK_weakBorel c hc

end
end LognormalSimplex.Refinement.Three
