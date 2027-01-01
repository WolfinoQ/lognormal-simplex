import LognormalSimplex.HalfLine
import LognormalSimplex.Barycentre

/-! Geometry of the solution set and two ways to specify a representing probability. -/
open Set MeasureTheory Topology TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]

def coordinates (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) : ℝ :=
  ∫ x, f x ∂(μ : Measure X)

/-- Convex combinations in the product of real lines agree with mixtures of measures. -/
theorem coordinates_mix (μ ν η : ProbabilityMeasure X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coordinates η = a • coordinates μ + b • coordinates ν ↔
      (η : Measure X) = ENNReal.ofReal a • (μ : Measure X) +
        ENNReal.ofReal b • (ν : Measure X) := by
  let m := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
  haveI : IsFiniteMeasure m := ⟨by
    simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  have he (f : X →ᵇ ℝ) : (∫ x, f x ∂m) = (a • coordinates μ + b • coordinates ν) f := by
    unfold m
    rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
      ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rfl
  change _ ↔ (η : Measure X) = m
  constructor
  · intro h
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [he]
    exact congrFun h f
  · intro h
    funext f
    rw [coordinates, h, he]

/-- Integration against bounded continuous functions embeds the compact solution set as a convex
set. -/
theorem geometry (g : ℕ → X → ℝ) (s : ℕ → ℝ) :
    let S : Set (ProbabilityMeasure X) :=
      {μ | ∀ n : ℕ, Integrable (g n) (μ : Measure X) ∧ (∫ x, g n x ∂(μ : Measure X)) = s n}
    let J := fun μ : S => coordinates μ.val
    IsCompact S → IsEmbedding J ∧ Convex ℝ (range J) := by
  intro S J hc
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  constructor
  · have hj : Continuous J := continuous_pi fun f =>
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        continuous_subtype_val
    apply IsClosedEmbedding.isEmbedding (hj.isClosedEmbedding ?_)
    intro μ ν h
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => congrFun h f)
  · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
    let m := ENNReal.ofReal a • (μ.val : Measure X) + ENNReal.ofReal b • (ν.val : Measure X)
    have hm : IsProbabilityMeasure m := ⟨by
      simp only [m, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
    let η : ProbabilityMeasure X := ⟨m, hm⟩
    have hη : η ∈ S := by
      intro n
      have h := (μ.property n).1.smul_measure (ENNReal.ofReal_ne_top (r := a))
      have k := (ν.property n).1.smul_measure (ENNReal.ofReal_ne_top (r := b))
      refine ⟨h.add_measure k, ?_⟩
      change ∫ x, g n x ∂m = s n
      unfold m
      rw [integral_add_measure h k, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, (μ.property n).2,
        (ν.property n).2, ← add_smul, hab, one_smul]
    exact ⟨⟨η, hη⟩, (coordinates_mix μ.val ν.val η ha hb).mpr rfl⟩

theorem compact_solutions (D : Set ℝ) (hd : D = univ ∨ D = Ici 0) (s : ℕ → ℝ)
    (h : (solutions D s).Nonempty) : IsCompact (solutions D s) := by
  obtain ⟨L, hL, he⟩ := toForm _ _ h
  rw [he]
  exact compact_fiber hd hL

theorem HalfLine.compact (s : ℕ → ℝ) (h : (HalfLine.laws s).Nonempty) :
    IsCompact (HalfLine.laws s) := by
  obtain ⟨ν, hν⟩ := h
  have hc := compact_solutions (Ici 0) (Or.inr rfl) s
    ⟨HalfLine.up ν, (HalfLine.up_mem ν).mpr hν⟩
  have he : HalfLine.laws s = HalfLine.down '' HalfLine.supported s := by
    ext μ
    exact ⟨fun hm => ⟨HalfLine.up μ, (HalfLine.up_mem _).mpr hm, HalfLine.down_up μ⟩,
      by rintro ⟨η, hη, rfl⟩; exact HalfLine.down_mem hη⟩
  rw [he]
  exact hc.image (ProbabilityMeasure.continuous_map continuous_real_toNNReal)

/-- A probability represents a point exactly when every coordinate has the prescribed mean. -/
theorem coordinates_repr (S : Set Prob) (ν : Prob) :
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ∀ ρ : ProbabilityMeasure (Boundary S), Repr S ν ρ ↔
      ∀ f : ℝ →ᵇ ℝ, (∫ a, coordinates a.val f ∂(ρ : Measure (Boundary S))) = coordinates ν f := by
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  haveI : BorelSpace (Boundary S) := ⟨rfl⟩
  let k : Boundary S → Prob := Subtype.val
  have hk : Measurable (fun a => (k a : Law)) := measurable_family continuous_subtype_val
  intro ρ
  haveI : IsProbabilityMeasure (blend k ρ) := ⟨by rw [blend_mass hk, measure_univ]⟩
  have he : Repr S ν ρ ↔ blend k ρ = (ν : Law) := by
    constructor
    · intro h
      ext B hB
      exact (blend_apply hk ρ hB).trans (h B hB)
    · intro h B hB
      exact (blend_apply hk ρ hB).symm.trans (congrArg (fun m : Law => m B) h)
  rw [he]
  have hi (f : ℝ →ᵇ ℝ) :
      (∫ x, f x ∂blend k ρ) = ∫ a, coordinates a.val f ∂(ρ : Measure (Boundary S)) :=
    blend_integral hk ρ f.continuous.measurable (f.integrable _) (fun a => f.integrable _)
  constructor
  · intro h f
    rw [← hi, h]
    rfl
  · intro h
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => (hi f).trans (h f))

open LognormalSimplex.Refinement
namespace HalfLine

theorem coordinates_repr (S : Set PosProb) (ν : PosProb) :
    letI : MeasurableSpace (Three.Boundary S) := borel (Three.Boundary S)
    ∀ ρ : ProbabilityMeasure (Three.Boundary S),
      (∀ B : Set ℝ≥0, MeasurableSet B →
        (∫⁻ a, (a.val : PosLaw) B ∂(ρ : Measure (Three.Boundary S))) = (ν : PosLaw) B) ↔
      ∀ f : ℝ≥0 →ᵇ ℝ, (∫ a, coordinates a.val f ∂(ρ : Measure (Three.Boundary S))) =
        coordinates ν f := by
  letI : MeasurableSpace (Three.Boundary S) := borel (Three.Boundary S)
  let k : Three.Boundary S → PosProb := Subtype.val
  have hk : Measurable k := (Three.boundary_measurable S).subtype_mk
  intro ρ
  refine Iff.trans ?_ (Three.barycentre_iff hk ρ ν)
  constructor
  · intro h
    ext B hB
    exact (Three.mix_apply hk ρ hB).trans (h B hB)
  · intro h B hB
    exact (Three.mix_apply hk ρ hB).symm.trans (congrArg (fun m : PosLaw => m B) h)

end HalfLine

end
end LognormalSimplex.Moment
