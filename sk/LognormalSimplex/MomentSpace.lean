import LognormalSimplex.Positive
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Pravdepodobnostné miery na reálnej osi s predpísanými momentmi a nosičom. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

abbrev Form := ℝ[X] →ₗ[ℝ] ℝ

def Represents (μ : Law) (L : Form) : Prop :=
  ∀ p : ℝ[X], Integrable (fun x => p.eval x) μ ∧ ∫ x, p.eval x ∂μ = L p

def fiber (D : Set ℝ) (L : Form) : Set Prob :=
  {μ | (∀ᵐ x ∂(μ : Law), x ∈ D) ∧ Represents (μ : Law) L}

def solutions (D : Set ℝ) (m : ℕ → ℝ) : Set Prob :=
  {μ | (∀ᵐ x ∂(μ : Law), x ∈ D) ∧ ∀ n : ℕ,
    Integrable (fun x => x^n) (μ : Law) ∧ (∫ x, x^n ∂(μ : Law)) = m n}

theorem toForm (D : Set ℝ) (m : ℕ → ℝ) (h : (solutions D m).Nonempty) :
    ∃ L : Form, L 1 = 1 ∧ solutions D m = fiber D L := by
  obtain ⟨ν, _, hν⟩ := h
  have int (μ : Prob) (hμ : ∀ n : ℕ,
      Integrable (fun x => x^n) (μ : Law) ∧ (∫ x, x^n ∂(μ : Law)) = m n) (p : ℝ[X]) :
      Integrable (fun x => p.eval x) (μ : Law) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp_rw [eval_add]; exact hp.add hq
    | monomial n a => simp_rw [eval_monomial]; exact (hμ n).1.const_mul a
  let L : Form :=
    { toFun := fun p => ∫ x, p.eval x ∂(ν : Law)
      map_add' := by
        intro p q
        simp_rw [eval_add]
        exact integral_add (int ν hν p) (int ν hν q)
      map_smul' := by
        intro c p
        simp_rw [eval_smul]
        exact integral_smul _ _ }
  refine ⟨L, by simp [L], ?_⟩
  ext μ
  constructor
  · rintro ⟨hd, hμ⟩
    refine ⟨hd, fun p => ⟨int μ hμ p, ?_⟩⟩
    change ∫ x, p.eval x ∂(μ : Law) = ∫ x, p.eval x ∂(ν : Law)
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [eval_add]
      rw [integral_add (int μ hμ p) (int μ hμ q), integral_add (int ν hν p) (int ν hν q), hp, hq]
    | monomial n a =>
      simp_rw [eval_monomial]
      rw [integral_const_mul, integral_const_mul, (hμ n).2, (hν n).2]
  · rintro ⟨hd, hμ⟩
    refine ⟨hd, fun n => ?_⟩
    have hu := hμ (X^n)
    change _ ∧ _ = ∫ x, eval x (X^n : ℝ[X]) ∂(ν : Law) at hu
    simpa only [eval_pow, eval_X, (hν n).2] using hu

open BoundedContinuousFunction

theorem limitForm {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (u : Ultrafilter (ProbabilityMeasure α)) :
    ∃ G : (α →ᵇ ℝ) →ₗ[ℝ] ℝ, ∀ f : α →ᵇ ℝ,
      Tendsto (fun μ : ProbabilityMeasure α => ∫ x, f x ∂(μ : Measure α)) u (𝓝 (G f)) := by
  let A (f : α →ᵇ ℝ) (μ : ProbabilityMeasure α) := ∫ x, f x ∂(μ : Measure α)
  have he (f : α →ᵇ ℝ) : ∃ t, Tendsto (A f) u (𝓝 t) := by
    obtain ⟨t, _, ht⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Icc (-‖f‖) ‖f‖) (u.map (A f)) (by
        apply le_principal_iff.mpr
        change {μ | A f μ ∈ Icc (-‖f‖) ‖f‖} ∈ (u : Filter (ProbabilityMeasure α))
        apply mem_of_superset univ_mem
        intro μ _
        have hh := norm_integral_le_of_norm_le_const (μ := (μ : Measure α))
          (Eventually.of_forall f.norm_coe_le_norm)
        rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at hh
        exact abs_le.mp hh)
    exact ⟨t, ht⟩
  choose g hg using he
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, hg⟩
  · intro f k
    refine tendsto_nhds_unique (hg _) (((hg f).add (hg k)).congr' (Eventually.of_forall ?_))
    intro μ
    exact (integral_add (f.integrable _) (k.integrable _)).symm
  · intro c f
    refine tendsto_nhds_unique (hg _) (((hg f).const_mul c).congr' (Eventually.of_forall ?_))
    intro μ
    exact (integral_const_mul _ _).symm

/-- Najprv prejdeme k limite na ohraničených spojitých funkciách, potom obnovíme všetky momenty. -/
theorem compact_fiber {D : Set ℝ} (hd : D = univ ∨ D = Ici 0)
    {L : Form} (hL : L 1 = 1) : IsCompact (fiber D L) := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr ?_
  intro u hu
  obtain ⟨G, hG⟩ := limitForm u
  have hc : Compatible D L G := by
    intro p f h
    refine ge_of_tendsto ((hG f).const_add (L p)) ?_
    filter_upwards [le_principal_iff.mp hu] with μ hμ
    rw [← (hμ.2 p).2, ← integral_add (hμ.2 p).1 (f.integrable _)]
    exact integral_nonneg_of_ae (hμ.1.mono h)
  obtain ⟨μ, _, hm, hf, hs⟩ := realize hc
  have h1 := (hm 1).2
  rw [hL] at h1
  haveI : IsProbabilityMeasure μ := ⟨by
    simp only [eval_one, integral_const, smul_eq_mul, mul_one, measureReal_def] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1⟩
  let ν : Prob := ⟨μ, inferInstance⟩
  refine ⟨ν, ⟨?_, hm⟩, ?_⟩
  · rcases hd with rfl|rfl
    · exact Eventually.of_forall fun _ => mem_univ _
    · exact hs rfl
  · change Tendsto id (u : Filter Prob) (𝓝 ν)
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto _ _ (𝓝 (∫ x, f x ∂μ))
    rw [hf]
    exact hG f

open CompactlySupported

section Compact
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

theorem realizeCompact (G : (K →ᵇ ℝ) →ₗ[ℝ] ℝ) (hG : ∀ f, 0 ≤ f → 0 ≤ G f)
    (h1 : G 1 = 1) :
    ∃ μ : ProbabilityMeasure K, ∀ f : K →ᵇ ℝ, (∫ x, f x ∂(μ : Measure K)) = G f := by
  let j : C_c(K, ℝ) →ₗ[ℝ] (K →ᵇ ℝ) :=
    { toFun := fun f => mkOfCompact f.toContinuousMap
      map_add' := by intro f g; ext; rfl
      map_smul' := by intro a f; ext; rfl }
  let Λ := PositiveLinearMap.mk₀ (G.comp j) (by
    intro f hf
    apply hG
    intro x
    exact hf x)
  let μ := RealRMK.rieszMeasure Λ
  haveI : μ.Regular := by unfold μ RealRMK.rieszMeasure; infer_instance
  have he (f : K →ᵇ ℝ) : (∫ x, f x ∂μ) = G f :=
    RealRMK.integral_rieszMeasure Λ ⟨f.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  have h := (he 1).trans h1
  change (∫ _ : K, (1 : ℝ) ∂μ) = 1 at h
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact ⟨⟨μ, ⟨h⟩⟩, he⟩

theorem compact_laws : CompactSpace (ProbabilityMeasure K) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr ?_⟩
  intro u _
  obtain ⟨G, hG⟩ := limitForm u
  have hn : ∀ f, 0 ≤ f → 0 ≤ G f := fun f hf =>
    ge_of_tendsto (hG f) (Eventually.of_forall fun _ => integral_nonneg (fun x => hf x))
  have h1 : G 1 = 1 := by
    refine tendsto_nhds_unique (hG 1) (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
    intro μ
    change 1 = ∫ _ : K, (1 : ℝ) ∂(μ : Measure K)
    simp
  obtain ⟨μ, hμ⟩ := realizeCompact G hn h1
  refine ⟨μ, mem_univ _, ?_⟩
  change Tendsto id _ (𝓝 μ)
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => hμ f ▸ hG f
end Compact

end
end LognormalSimplex.Moment
