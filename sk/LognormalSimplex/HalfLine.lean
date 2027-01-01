import LognormalSimplex.General

/-! Prenos z mier na reálnej osi sústredených na nezápornej polosi na miery priamo na polosi. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open LognormalSimplex.Refinement
namespace HalfLine

abbrev PosLaw := Measure ℝ≥0
abbrev PosProb := ProbabilityMeasure ℝ≥0

def laws (s : ℕ → ℝ) : Set PosProb :=
  {μ | ∀ n : ℕ, Integrable (fun x : ℝ≥0 => (x : ℝ)^n) (μ : PosLaw) ∧
    (∫ x, (x : ℝ)^n ∂(μ : PosLaw)) = s n}

abbrev supported (s : ℕ → ℝ) := solutions (Ici 0) s

def up (μ : PosProb) : Prob := μ.map NNReal.continuous_coe.measurable.aemeasurable

def down (μ : Prob) : PosProb := μ.map continuous_real_toNNReal.measurable.aemeasurable

theorem down_up (μ : PosProb) : down (up μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [down, up, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map continuous_real_toNNReal.measurable NNReal.continuous_coe.measurable,
    show Real.toNNReal ∘ NNReal.toReal = id from funext (fun _ => Real.toNNReal_coe), Measure.map_id]

variable {s : ℕ → ℝ}

theorem up_down {μ : Prob} (h : μ ∈ supported s) : up (down μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [up, down, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable]
  have he : NNReal.toReal ∘ Real.toNNReal =ᵐ[(μ : Law)] id :=
    h.1.mono fun x hx => Real.coe_toNNReal x hx
  rw [Measure.map_congr he, Measure.map_id]

theorem up_mem (μ : PosProb) : up μ ∈ supported s ↔ μ ∈ laws s := by
  have hc : ∀ᵐ x ∂(up μ : Law), x ∈ Ici (0 : ℝ) := by
    rw [up, ProbabilityMeasure.toMeasure_map, ae_map_iff NNReal.continuous_coe.measurable.aemeasurable
      (show MeasurableSet {x : ℝ | x ∈ Ici 0} from measurableSet_Ici)]
    exact Eventually.of_forall fun x => x.property
  have he (n : ℕ) :
      (Integrable (fun x => x^n) (up μ : Law) ∧ (∫ x, x^n ∂(up μ : Law)) = s n) ↔
      (Integrable (fun x : ℝ≥0 => (x : ℝ)^n) (μ : PosLaw) ∧ (∫ x, (x : ℝ)^n ∂(μ : PosLaw)) = s n) := by
    have hh := NNReal.continuous_coe.measurable.aemeasurable (μ := (μ : PosLaw))
    have hm : Continuous fun x : ℝ => x^n := by fun_prop
    rw [up, ProbabilityMeasure.toMeasure_map, integrable_map_measure hm.aestronglyMeasurable hh,
      integral_map hh hm.aestronglyMeasurable]
    rfl
  exact ⟨fun h n => (he n).mp (h.2 n), fun h => ⟨hc, fun n => (he n).mpr (h n)⟩⟩

theorem down_mem {μ : Prob} (h : μ ∈ supported s) : down μ ∈ laws s :=
  (up_mem _).mp ((up_down h).symm ▸ h)

def descend (z : Boundary (supported s)) : Three.Boundary (laws s) :=
  ⟨down z.val, down_mem z.property.1, by
    intro x hx y hy a b ha hb he h
    have eq := congrArg (Measure.map NNReal.toReal) h
    rw [Measure.map_add _ _ NNReal.continuous_coe.measurable,
      Measure.map_smul, Measure.map_smul] at eq
    change a • (up x : Law) + b • (up y : Law) = (up (down z.val) : Law) at eq
    rw [up_down z.property.1] at eq
    have hh := z.property.2 _ ((up_mem _).mpr hx) _ ((up_mem _).mpr hy) a b ha hb he eq
    simpa only [down_up] using congrArg down hh⟩

def ascend (z : Three.Boundary (laws s)) : Boundary (supported s) :=
  ⟨up z.val, (up_mem _).mpr z.property.1, by
    intro x hx y hy a b ha hb he h
    have eq := congrArg (Measure.map Real.toNNReal) h
    rw [Measure.map_add _ _ continuous_real_toNNReal.measurable,
      Measure.map_smul, Measure.map_smul] at eq
    change a • (down x : PosLaw) + b • (down y : PosLaw) = (down (up z.val) : PosLaw) at eq
    rw [down_up] at eq
    have hh := z.property.2 _ (down_mem hx) _ (down_mem hy) a b ha hb he eq
    simpa only [up_down hx, up_down hy] using congrArg up hh⟩

theorem continuous_descend : Continuous (descend (s := s)) :=
  ((ProbabilityMeasure.continuous_map continuous_real_toNNReal).comp
    continuous_subtype_val).subtype_mk _

theorem continuous_ascend : Continuous (ascend (s := s)) :=
  ((ProbabilityMeasure.continuous_map NNReal.continuous_coe).comp
    continuous_subtype_val).subtype_mk _

def ReprPos (s : ℕ → ℝ) (ν : PosProb) :
    letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
    ProbabilityMeasure (Three.Boundary (laws s)) → Prop :=
  letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
  fun ρ => ∀ B : Set ℝ≥0, MeasurableSet B →
    (∫⁻ a, (a.val : PosLaw) B ∂(ρ : Measure (Three.Boundary (laws s)))) = (ν : PosLaw) B

def UniquePos (s : ℕ → ℝ) : Prop := ∀ ν ∈ laws s, ∃! ρ, ReprPos s ν ρ

def ManyPos (s : ℕ → ℝ) : Prop :=
  letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
  ∃ ν ∈ laws s, ∃ f : Weight → ProbabilityMeasure (Three.Boundary (laws s)),
    Function.Injective f ∧ ∀ t, ReprPos s ν (f t)

/-- Zobrazenie pravdepodobností na krajných bodoch má ľavú inverziu, takže rôzne reprezentácie
ostanú rôzne. -/
theorem transfer (s : ℕ → ℝ) :
    letI : MeasurableSpace (Boundary (supported s)) := borel (Boundary (supported s))
    letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
    ∃ T : ProbabilityMeasure (Boundary (supported s)) →
        ProbabilityMeasure (Three.Boundary (laws s)),
      Function.Injective T ∧ ∀ ν ρ, Repr (supported s) ν ρ → ReprPos s (down ν) (T ρ) := by
  letI : MeasurableSpace (Boundary (supported s)) := borel (Boundary (supported s))
  letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
  haveI : BorelSpace (Boundary (supported s)) := ⟨rfl⟩
  haveI : BorelSpace (Three.Boundary (laws s)) := ⟨rfl⟩
  have hd := (continuous_descend (s := s)).measurable
  have ha := (continuous_ascend (s := s)).measurable
  let T (ρ : ProbabilityMeasure (Boundary (supported s))) :=
    ρ.map hd.aemeasurable
  refine ⟨T, ?_, ?_⟩
  · have inv (ρ : ProbabilityMeasure (Boundary (supported s))) :
        (T ρ).map ha.aemeasurable = ρ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [T, ProbabilityMeasure.toMeasure_map]
      have he : ascend ∘ (descend (s := s)) = id :=
        funext fun a => Subtype.ext (up_down a.property.1)
      rw [Measure.map_map ha hd, he, Measure.map_id]
    intro ρ σ he
    rw [← inv ρ, ← inv σ, he]
  · intro ν ρ he B hB
    have hm := Measure.measurable_measure.mp (Three.boundary_measurable (laws s)) B hB
    change (∫⁻ a, (a.val : PosLaw) B ∂((ρ : Measure (Boundary (supported s))).map descend)) =
      (ν : Law).map Real.toNNReal B
    rw [lintegral_map hm hd, Measure.map_apply continuous_real_toNNReal.measurable hB]
    refine Eq.trans ?_ (he _ (continuous_real_toNNReal.measurable hB))
    apply lintegral_congr
    intro a
    exact Measure.map_apply continuous_real_toNNReal.measurable hB

theorem hasReprPos (s : ℕ → ℝ) (ν : PosProb) (hν : ν ∈ laws s) :
    ∃ ρ, ReprPos s ν ρ := by
  have hu := (up_mem _).mpr hν
  have hc : IsCompact (supported s) := by
    obtain ⟨F, hF, he⟩ := toForm _ _ ⟨_, hu⟩
    rw [supported, he]
    exact compact_fiber (Or.inr rfl) hF
  obtain ⟨ρ, hρ⟩ := hasRepr _ hc _ hu
  obtain ⟨T, _, ht⟩ := transfer s
  exact ⟨T ρ, by simpa only [down_up] using ht _ _ hρ⟩

theorem many (h : ¬ (laws s).Subsingleton) : ManyPos s := by
  have hu : ¬ (supported s).Subsingleton := by
    intro hs
    apply h
    intro x hx y hy
    simpa only [down_up] using congrArg down (hs ((up_mem x).mpr hx) ((up_mem y).mpr hy))
  have hne : (supported s).Nonempty := by
    obtain ⟨x, hx, _⟩ := not_subsingleton_iff.mp hu
    exact ⟨x, hx⟩
  obtain ⟨ν, hν, f, hf, hr⟩ := (classification _ (Or.inr rfl) _ hne).2 hu
  obtain ⟨T, hi, ht⟩ := transfer s
  exact ⟨down ν, down_mem hν, T ∘ f, hi.comp hf, fun t => ht _ _ (hr t)⟩

theorem simplex_iff (s : ℕ → ℝ) : UniquePos s ↔ (laws s).Subsingleton := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ν, hν, f, hf, hr⟩ := many hn
    let x : Weight := ⟨0, le_rfl, zero_le_one⟩
    let y : Weight := ⟨1, zero_le_one, le_rfl⟩
    exact zero_ne_one (α := ℝ) (congrArg Subtype.val (hf ((h ν hν).unique (hr x) (hr y))))
  · intro h ν hν
    letI : MeasurableSpace (Three.Boundary (laws s)) := borel (Three.Boundary (laws s))
    obtain ⟨ρ, hρ⟩ := hasReprPos s ν hν
    refine ⟨ρ, hρ, fun σ _ => ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    ext B _
    rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hB : B = univ := eq_univ_of_forall (fun b => by
        have he : b = a := Subtype.ext (h b.property.1 a.property.1)
        exact he.symm ▸ ha)
      simp [hB]

end HalfLine

end
end LognormalSimplex.Moment
