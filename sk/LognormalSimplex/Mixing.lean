import LognormalSimplex.MaximalLaw
import LognormalSimplex.Continuum

/-! Reálne momenty a borelovské zmesi na množine krajných bodov. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def Extreme (S : Set Prob) (ν : Prob) : Prop :=
  ν ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ t u : ℝ≥0∞, 0 < t → 0 < u → t + u = 1 →
    t • (a : Law) + u • (b : Law) = (ν : Law) → a = b

abbrev Boundary (S : Set Prob) := {ν : Prob // Extreme S ν}

def Repr (S : Set Prob) (ν : Prob) :
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ProbabilityMeasure (Boundary S) → Prop :=
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  fun ρ => ∀ s : Set ℝ, MeasurableSet s →
    (∫⁻ a, (a.val : Law) s ∂(ρ : Measure (Boundary S))) = (ν : Law) s

def Simplex (S : Set Prob) : Prop :=
  ∀ ν ∈ S, ∃! ρ, Repr S ν ρ

def Many (S : Set Prob) : Prop :=
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  ∃ ν ∈ S, ∃ f : Weight → ProbabilityMeasure (Boundary S),
    Function.Injective f ∧ ∀ t, Repr S ν (f t)

variable {α : Type*} [MeasurableSpace α] {k : α → Prob}

def blend (k : α → Prob) (ρ : Measure α) : Law := ρ.bind fun a => (k a : Law)

theorem measurable_family [TopologicalSpace α] [BorelSpace α] (h : Continuous k) :
    Measurable (fun a => (k a : Law)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun a => (k a : Law)) BorelSpace.measurable_eq isPiSystem_isOpen
  intro s hs
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro a
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (μs := k) (L := 𝓝 a) h.continuousAt hs

section Blends
variable (hk : Measurable (fun a => (k a : Law)))

include hk in
theorem blend_apply (ρ : Measure α) {s : Set ℝ} (hs : MeasurableSet s) :
    blend k ρ s = ∫⁻ a, (k a : Law) s ∂ρ :=
  Measure.bind_apply hs hk.aemeasurable

include hk in
theorem blend_mass (ρ : Measure α) : blend k ρ univ = ρ univ := by
  rw [blend_apply hk ρ MeasurableSet.univ]
  simp

include hk in
theorem blend_add (ρ σ : Measure α) :
    blend k (ρ + σ) = blend k ρ + blend k σ := by
  ext s hs
  rw [Measure.add_apply, blend_apply hk _ hs, blend_apply hk _ hs, blend_apply hk _ hs,
      lintegral_add_measure]

include hk in
theorem blend_smul (t : ℝ≥0∞) (ρ : Measure α) :
    blend k (t • ρ) = t • blend k ρ := by
  ext s hs
  rw [Measure.smul_apply, blend_apply hk _ hs, blend_apply hk _ hs, lintegral_smul_measure]

include hk in
theorem blend_integral (ρ : Measure α) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable g (blend k ρ)) (hb : ∀ a, Integrable g (k a : Law)) :
    (∫ x, g x ∂blend k ρ) = ∫ a, ∫ x, g x ∂(k a : Law) ∂ρ := by
  have pos (f : ℝ → ℝ) (hf : Measurable f) (hi' : Integrable f (blend k ρ))
      (hb' : ∀ a, Integrable f (k a : Law)) :
      let N := fun a => ∫⁻ x, ENNReal.ofReal (f x) ∂(k a : Law)
      Integrable (fun a => (N a).toReal) ρ ∧
        (∫ a, (N a).toReal ∂ρ) = (∫⁻ x, ENNReal.ofReal (f x) ∂blend k ρ).toReal := by
    intro N
    have hm : Measurable N := (Measure.measurable_lintegral hf.ennreal_ofReal).comp hk
    have he : (∫⁻ x, ENNReal.ofReal (f x) ∂blend k ρ) = ∫⁻ a, N a ∂ρ :=
      Measure.lintegral_bind hk.aemeasurable hf.ennreal_ofReal.aemeasurable
    refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_, ?_⟩
    · rw [← he]
      exact hi'.lintegral_lt_top.ne
    · rw [he]
      exact integral_toReal hm.aemeasurable (Eventually.of_forall fun a => (hb' a).lintegral_lt_top)
  obtain ⟨ip, ep⟩ := pos _ hg hi hb
  obtain ⟨in', en⟩ := pos (fun x => -g x) hg.neg hi.neg (fun a => (hb a).neg)
  simp_rw [fun a => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hb a)]
  rw [integral_sub ip in', ep, en]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

end Blends

theorem intoBoundary {S : Set Prob} [MeasurableSpace S] [BorelSpace S]
    (π : ProbabilityMeasure S) (he : ∀ᵐ y ∂(π : Measure S), Extreme S y.val) :
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ∃ r : S → Boundary S, AEMeasurable r (π : Measure S) ∧
      ∀ᵐ y ∂(π : Measure S), (r y).val = y.val := by
  classical
  obtain ⟨z, hz⟩ := he.exists
  let r (y : S) : Boundary S := if h : Extreme S y.val then ⟨y.val, h⟩ else ⟨z.val, hz⟩
  have hr : ∀ᵐ y ∂(π : Measure S), (r y).val = y.val :=
    he.mono (fun y h => by simp [r, h])
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  refine ⟨r, ?_, hr⟩
  letI : MeasurableSpace Prob := borel Prob
  haveI : BorelSpace Prob := ⟨rfl⟩
  have hm : AEMeasurable (fun y => (r y).val) (π : Measure S) :=
    (continuous_subtype_val.measurable.aemeasurable).congr (hr.mono fun _ h => h.symm)
  have h : borel (Boundary S) = MeasurableSpace.comap Subtype.val (borel Prob) :=
    borel_comap
  change @AEMeasurable S (Boundary S) (borel (Boundary S)) _ r _
  rw [h]
  exact hm.subtype_mk (s := {ν | Extreme S ν}) (hfs := fun y => (r y).property)

/-- Maximálnu mieru prenesieme na krajné body a zmes overíme na borelovských množinách. -/
theorem hasRepr (S : Set Prob) (hc : IsCompact S) (ν : Prob) (hν : ν ∈ S) :
    ∃ ρ, Repr S ν ρ := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  letI : MeasurableSpace S := borel S
  haveI : BorelSpace S := ⟨rfl⟩
  let φ (f : Test) : BoundedContinuousFunction S ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun y => ∫ x, f x ∂(y.val : Law),
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
          continuous_subtype_val⟩
  obtain ⟨π, hπ, hex⟩ := supportedOnExtreme φ ⟨ν, hν⟩
  have hE : ∀ᵐ y ∂(π : Measure S), Extreme S y.val := by
    filter_upwards [hex] with y hy
    refine ⟨y.property, ?_⟩
    intro a ha b hb t u ht hu htu he
    have ht' : t ≠ ⊤ := by intro h; simp [h] at htu
    have hu' : u ≠ ⊤ := by intro h; simp [h] at htu
    have ht₀ := ENNReal.toReal_pos ht.ne' ht'
    have hu₀ := ENNReal.toReal_pos hu.ne' hu'
    have hh := congrArg ENNReal.toReal htu
    rw [ENNReal.toReal_add ht' hu', ENNReal.toReal_one] at hh
    let w : Weight := ⟨t.toReal, ht₀.le, by linarith⟩
    have hs : Split φ y ⟨a, ha⟩ ⟨b, hb⟩ w := by
      intro f
      change (∫ x, f x ∂(y.val : Law)) = t.toReal * (∫ x, f x ∂(a : Law)) +
        (1 - t.toReal) * (∫ x, f x ∂(b : Law))
      rw [← he, integral_add_measure ((f.integrable _).smul_measure ht')
        ((f.integrable _).smul_measure hu'), integral_smul_measure, integral_smul_measure,
        smul_eq_mul, smul_eq_mul, show 1 - t.toReal = u.toReal by linarith]
    exact ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure
        (hy _ _ w hs ht₀ (show t.toReal < 1 by linarith)))
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  haveI : BorelSpace (Boundary S) := ⟨rfl⟩
  obtain ⟨r, hr, he⟩ := intoBoundary π hE
  let ρ : ProbabilityMeasure (Boundary S) :=
    ⟨(π : Measure S).map r, Measure.isProbabilityMeasure_map hr⟩
  let j : Boundary S → Prob := Subtype.val
  have hj : Measurable fun a => (j a : Law) := measurable_family continuous_subtype_val
  haveI : IsProbabilityMeasure (blend j ρ) := ⟨by rw [blend_mass hj, measure_univ]⟩
  have hb : blend j ρ = (ν : Law) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [blend_integral hj _ f.continuous.measurable (f.integrable _) (fun a => f.integrable _)]
    have hm : Continuous fun a => ∫ x, f x ∂(j a : Law) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        continuous_subtype_val
    change (∫ a, ∫ x, f x ∂(j a : Law) ∂((π : Measure S).map r)) = _
    rw [integral_map hr hm.aestronglyMeasurable]
    apply Eq.trans _ (hπ f)
    apply integral_congr_ae
    filter_upwards [he] with y hy
    change (∫ x, f x ∂((r y).val : Law)) = ∫ x, f x ∂(y.val : Law)
    rw [hy]
  refine ⟨ρ, fun s hs => ?_⟩
  exact (blend_apply hj ρ hs).symm.trans (congrArg (fun m : Law => m s) hb)

end
end LognormalSimplex.Moment
