import LognormalSimplex.WeakBorel

/-! Multiplicity of representations assuming existence. The negative answer in WeakBorel
is independent of this extra hypothesis. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

abbrev UnitWeight := Set.Icc (0 : ℝ) 1

private theorem complementary (t : UnitWeight) :
    ENNReal.ofReal t.val + ENNReal.ofReal (1 - t.val) = 1 := by
  rw [← ENNReal.ofReal_add t.property.1 (sub_nonneg.mpr t.property.2)]
  simp

variable {α : Type*} [MeasurableSpace α]

def segment (ρ σ : ProbabilityMeasure α) (t : UnitWeight) : ProbabilityMeasure α :=
  ⟨ENNReal.ofReal t.val • (ρ : Measure α) +
    ENNReal.ofReal (1 - t.val) • (σ : Measure α), ⟨by
    simp [Measure.add_apply, complementary t]⟩⟩

private theorem segment_real (ρ σ : ProbabilityMeasure α) (t : UnitWeight) (s : Set α) :
    ((segment ρ σ t : Measure α) s).toReal =
      t.val * ((ρ : Measure α) s).toReal + (1 - t.val) * ((σ : Measure α) s).toReal := by
  change ((_ + _ : Measure α) s).toReal = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal t.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2)]

theorem segment_injective {ρ σ : ProbabilityMeasure α} (h : ρ ≠ σ) :
    Function.Injective (segment ρ σ) := by
  intro t u he
  by_contra ht
  apply h
  apply Subtype.ext
  ext s hs
  have e := congrArg (fun p : ProbabilityMeasure α => ((p : Measure α) s).toReal) he
  change ((segment ρ σ t : Measure α) s).toReal =
    ((segment ρ σ u : Measure α) s).toReal at e
  rw [segment_real, segment_real] at e
  have hz : (t.val - u.val) * (((ρ : Measure α) s).toReal - ((σ : Measure α) s).toReal) = 0 := by
    linarith only [e]
  have hw := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun x => ht (Subtype.ext x)))
  exact (ENNReal.toReal_eq_toReal (measure_ne_top (ρ : Measure α) s)
    (measure_ne_top (σ : Measure α) s)).mp (sub_eq_zero.mp hw)

theorem segment_mix {k : α → Prob} (hk : Measurable k)
    {ρ σ : ProbabilityMeasure α} {ν : Law}
    (hρ : mix k ρ = ν) (hσ : mix k σ = ν) (t : UnitWeight) :
    mix k (segment ρ σ t) = ν := by
  change mix k (ENNReal.ofReal t.val • (ρ : Measure α) +
    ENNReal.ofReal (1 - t.val) • (σ : Measure α)) = ν
  rw [mix_add hk, mix_scale hk, mix_scale hk, hρ, hσ, ← add_smul, complementary, one_smul]

/-- If a family represents every solution, at least one solution has at least continuum many representations. -/
theorem continuum_family {c : ℝ} (hc : 1 < c) {k : α → Prob}
    (hk : Measurable k) (hV : ∀ a, k a ∈ V c)
    (onto : ∀ ν ∈ V c, ∃ ρ : ProbabilityMeasure α, mix k ρ = (ν : Law)) :
    ∃ ν ∈ V c, ∃ f : UnitWeight → ProbabilityMeasure α,
      Function.Injective f ∧ ∀ t, mix k (f t) = (ν : Law) := by
  by_contra h
  apply no_unique_family hk hc hV
  intro ν hν
  obtain ⟨ρ,hρ⟩ := onto ν hν
  refine ⟨ρ,hρ,fun σ hσ => ?_⟩
  by_contra hn
  exact h ⟨ν,hν,segment σ ρ,segment_injective hn,segment_mix hk hσ hρ⟩

/-- The written proof supplies the existence hypothesis using a classical theorem.
We state this hypothesis explicitly as the premise of the implication. -/
theorem AGK_continuum (c : ℝ) (hc : 1 < c) :
    let S := AGK58 c
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    let R := fun (ν : Prob) (ρ : ProbabilityMeasure (Boundary S)) =>
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (a.val : Measure ℝ≥0) s ∂(ρ : Measure (Boundary S))) = (ν : Measure ℝ≥0) s
    (∀ ν ∈ S, ∃ ρ, R ν ρ) →
    ∃ ν ∈ S, ∃ f : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure (Boundary S),
      Function.Injective f ∧ ∀ t, R ν (f t) := by
  rw [AGK58_eq c hc]
  letI : MeasurableSpace (Boundary (V c)) := borel (Boundary (V c))
  let k : Boundary (V c) → Prob := Subtype.val
  have hk : Measurable k := (boundary_measurable (V c)).subtype_mk
  dsimp only
  intro hex
  have onto : ∀ ν ∈ V c, ∃ ρ : ProbabilityMeasure (Boundary (V c)), mix k ρ = (ν : Law) := by
    intro ν hν
    obtain ⟨ρ,hρ⟩ := hex ν hν
    refine ⟨ρ,?_⟩
    ext s hs
    exact (mix_apply hk ρ hs).trans (hρ s hs)
  obtain ⟨ν,hν,f,hf,he⟩ := continuum_family hc hk (fun a => a.property.1) onto
  refine ⟨ν,hν,f,hf,fun t s hs => ?_⟩
  exact (mix_apply hk (f t) hs).symm.trans (congrArg (fun m : Law => m s) (he t))

end
end LognormalSimplex.Refinement.Three
