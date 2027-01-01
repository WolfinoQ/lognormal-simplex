import LognormalSimplex.WeakBorel

/-! Equivalent formulation of the barycentre condition using bounded continuous real functions.
We check integrability for both the inner and outer integrals. -/
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

variable {α : Type*} [MeasurableSpace α] {k : α → Prob} (hk : Measurable k)
    (ρ : ProbabilityMeasure α)

include hk in
theorem mix_probability : IsProbabilityMeasure (mix k ρ) :=
  ⟨by rw [mix_mass hk, measure_univ]⟩

private def posMean (k : α → Prob) (f : ℝ≥0 →ᵇ ℝ) (a : α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂(k a : Law)

include hk in
private theorem posMean_integral (f : ℝ≥0 →ᵇ ℝ) :
    Integrable (fun a => (posMean k f a).toReal) (ρ : Measure α) ∧
    (∫ a, (posMean k f a).toReal ∂(ρ : Measure α)) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂mix k ρ).toReal := by
  haveI := mix_probability hk ρ
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) := f.continuous.measurable.ennreal_ofReal
  have hk' : Measurable (fun a => (k a : Law)) := measurable_subtype_coe.comp hk
  have h : Measurable (posMean k f) := (Measure.measurable_lintegral hm).comp hk'
  have e : (∫⁻ x, ENNReal.ofReal (f x) ∂mix k ρ) = ∫⁻ a, posMean k f a ∂(ρ : Measure α) :=
    Measure.lintegral_bind hk'.aemeasurable hm.aemeasurable
  refine ⟨integrable_toReal_of_lintegral_ne_top h.aemeasurable ?_,?_⟩
  · rw [← e]
    exact (f.integrable (mix k ρ)).lintegral_lt_top.ne
  · rw [e]
    exact integral_toReal h.aemeasurable
      (Filter.Eventually.of_forall fun a => (f.integrable (k a : Law)).lintegral_lt_top)

include hk in
theorem barycentre_integral (f : ℝ≥0 →ᵇ ℝ) :
    Integrable (fun a => ∫ x, f x ∂(k a : Law)) (ρ : Measure α) ∧
    (∫ a, ∫ x, f x ∂(k a : Law) ∂(ρ : Measure α)) = ∫ x, f x ∂mix k ρ := by
  haveI := mix_probability hk ρ
  obtain ⟨hp,ep⟩ := posMean_integral hk ρ f
  obtain ⟨hn,en⟩ := posMean_integral hk ρ (-f)
  have he (a : α) : (∫ x, f x ∂(k a : Law)) =
      (posMean k f a).toReal - (posMean k (-f) a).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)
  simp_rw [he]
  refine ⟨hp.sub hn,?_⟩
  rw [integral_sub hp hn, ep, en]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)).symm

include hk in
theorem barycentre_iff (ν : Prob) :
    mix k ρ = (ν : Law) ↔
      ∀ f : ℝ≥0 →ᵇ ℝ, (∫ a, ∫ x, f x ∂(k a : Law) ∂(ρ : Measure α)) = ∫ x, f x ∂(ν : Law) := by
  haveI := mix_probability hk ρ
  constructor
  · intro h f
    rw [(barycentre_integral hk ρ f).2, h]
  · intro h
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [← (barycentre_integral hk ρ f).2, h f]

/-- Negative answer expressed using the test functions that determine the weak topology. -/
theorem AGK_barycentre (c : ℝ) (hc : 1 < c) :
    let S := AGK58 c
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ¬ ∀ ν ∈ S, ∃! π : ProbabilityMeasure (Boundary S),
      ∀ f : ℝ≥0 →ᵇ ℝ, (∫ a, ∫ x, f x ∂(a.val : Law) ∂(π : Measure (Boundary S))) =
        ∫ x, f x ∂(ν : Law) := by
  rw [AGK58_eq c hc]
  letI : MeasurableSpace (Boundary (V c)) := borel (Boundary (V c))
  let k : Boundary (V c) → Prob := Subtype.val
  have hk : Measurable k := (boundary_measurable (V c)).subtype_mk
  dsimp only
  intro H
  apply no_unique_family hk hc (fun a => a.property.1)
  intro ν hν
  exact (existsUnique_congr (fun π => barycentre_iff hk π ν)).mpr (H ν hν)

end
end LognormalSimplex.Refinement.Three
