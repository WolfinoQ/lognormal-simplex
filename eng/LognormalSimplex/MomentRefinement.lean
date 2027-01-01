import LognormalSimplex.Mixing

/-! What uniqueness would imply for the cone of measures with the given moments. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open LognormalSimplex.Refinement
variable {D : Set ℝ} {L : Form} {μ ν : Law}

def Valid (D : Set ℝ) (L : Form) (μ : Law) : Prop :=
  IsFiniteMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ D) ∧ ∀ p : ℝ[X], Integrable (fun x => p.eval x) μ ∧
    (∫ x, p.eval x ∂μ) = μ.real univ * L p

theorem Valid.prob {π : Prob} (h : π ∈ fiber D L) : Valid D L (π : Law) := by
  refine ⟨inferInstance, h.1, fun p => ?_⟩
  rw [measureReal_univ_eq_one, one_mul]
  exact h.2 p

theorem Valid.add (h : Valid D L μ) (k : Valid D L ν) : Valid D L (μ + ν) := by
  haveI := h.1
  haveI := k.1
  refine ⟨inferInstance, ae_add_measure_iff.mpr ⟨h.2.1, k.2.1⟩, fun p =>
    ⟨(h.2.2 p).1.add_measure (k.2.2 p).1, ?_⟩⟩
  rw [integral_add_measure (h.2.2 p).1 (k.2.2 p).1, (h.2.2 p).2, (k.2.2 p).2,
    measureReal_def (μ + ν), Measure.add_apply, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
  simp [measureReal_def, add_mul]

theorem Valid.normalize (h : Valid D L μ) (hz : μ univ ≠ 0) :
    ∃ π ∈ fiber D L, (π : Law) = (μ univ)⁻¹ • μ := by
  haveI := h.1
  have ht := measure_ne_top μ univ
  let π : Prob := ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz ht]⟩⟩
  refine ⟨π, ⟨?_, fun p => ?_⟩, rfl⟩
  · rw [ae_iff]
    change ((μ univ)⁻¹ • μ) _ = 0
    rw [Measure.smul_apply, smul_eq_mul, ae_iff.mp h.2.1, mul_zero]
  · refine ⟨(h.2.2 p).1.smul_measure (ENNReal.inv_ne_top.mpr hz), ?_⟩
    change (∫ x, p.eval x ∂((μ univ)⁻¹ • μ)) = _
    rw [integral_smul_measure, (h.2.2 p).2, ENNReal.toReal_inv, smul_eq_mul, measureReal_def,
      inv_mul_cancel_left₀ (ENNReal.toReal_pos hz ht).ne']

variable {α : Type*} [MeasurableSpace α] {k : α → Prob}
    (hk : Measurable (fun a => (k a : Law)))

include hk in
theorem blend_valid (hd : MeasurableSet D) (hf : ∀ a, k a ∈ fiber D L)
    (ρ : Measure α) [IsFiniteMeasure ρ] : Valid D L (blend k ρ) := by
  haveI : IsFiniteMeasure (blend k ρ) := ⟨by rw [blend_mass hk]; exact measure_lt_top _ _⟩
  refine ⟨inferInstance, ?_, fun p => ?_⟩
  · rw [ae_iff]
    change blend k ρ Dᶜ = 0
    rw [blend_apply hk _ hd.compl]
    have hs (a : α) : (k a : Law) Dᶜ = 0 := ae_iff.mp (hf a).1
    simp [hs]
  · let q := (1 : ℝ[X]) + p^2
    have hq : Integrable (fun x => q.eval x) (blend k ρ) := by
      have hn (x : ℝ) : 0 ≤ q.eval x := by simp [q]; positivity
      have he (a : α) : (∫⁻ x, ENNReal.ofReal (q.eval x) ∂(k a : Law)) = ENNReal.ofReal (L q) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hf a).2 q).1 (Eventually.of_forall hn),
          ((hf a).2 q).2]
      refine ⟨q.continuous.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
      unfold blend
      rw [Measure.lintegral_bind hk.aemeasurable
        q.continuous.measurable.ennreal_ofReal.aemeasurable]
      simp_rw [he, lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hi : Integrable (fun x => p.eval x) (blend k ρ) := by
      apply hq.mono' p.continuous.aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      simp only [q, Real.norm_eq_abs, eval_add, eval_one, eval_pow]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p.eval x + 1), sq_nonneg (p.eval x - 1)]
    refine ⟨hi, ?_⟩
    rw [blend_integral hk ρ p.continuous.measurable hi (fun a => ((hf a).2 p).1)]
    simp_rw [fun a => ((hf a).2 p).2]
    rw [integral_const, smul_eq_mul, measureReal_def, measureReal_def, blend_mass hk]

include hk in
/-- Extend uniqueness by scaling, refine the finite representing measures, then mix back. -/
theorem refine_from_unique (hd : MeasurableSet D) (hf : ∀ a, k a ∈ fiber D L)
    (hu : ∀ π ∈ fiber D L, ∃! ρ : ProbabilityMeasure α, blend k ρ = (π : Law)) :
    Refines (Valid D L) := by
  have inv (μ : Law) (hm : Valid D L μ) :
      ∃! ρ : Measure α, IsFiniteMeasure ρ ∧ blend k ρ = μ := by
    haveI := hm.1
    by_cases hz : μ univ = 0
    · have hμ : μ = 0 := by_contra fun h => Measure.measure_univ_ne_zero.mpr h hz
      subst μ
      refine ⟨0, ⟨inferInstance, ?_⟩, ?_⟩
      · ext s hs
        rw [blend_apply hk _ hs]
        simp
      · rintro σ ⟨_, hσ⟩
        by_contra h
        apply Measure.measure_univ_ne_zero.mpr h
        rw [← blend_mass hk, hσ, hz]
    obtain ⟨π, hπ, he⟩ := hm.normalize hz
    obtain ⟨ρ, hρ, hunique⟩ := hu π hπ
    have ht := measure_ne_top μ univ
    refine ⟨μ univ • (ρ : Measure α), ⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp
    · rw [blend_smul hk, hρ, he, smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]
    · rintro σ ⟨_, hσ⟩
      have hmass : σ univ = μ univ := by rw [← blend_mass hk, hσ]
      let τ : ProbabilityMeasure α := ⟨(μ univ)⁻¹ • σ, ⟨by
        rw [Measure.smul_apply, smul_eq_mul, hmass, ENNReal.inv_mul_cancel hz ht]⟩⟩
      have heq : τ = ρ := hunique τ (by
        change blend k ((μ univ)⁻¹ • σ) = _
        rw [blend_smul hk, hσ, he])
      rw [← heq]
      change σ = μ univ • ((μ univ)⁻¹ • σ)
      rw [smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]
  intro p q u v hp hq hu' hv he
  obtain ⟨P, ⟨hP, hp'⟩, _⟩ := inv p hp
  obtain ⟨Q, ⟨hQ, hq'⟩, _⟩ := inv q hq
  obtain ⟨U, ⟨hU, hu''⟩, _⟩ := inv u hu'
  obtain ⟨V, ⟨hV, hv'⟩, _⟩ := inv v hv
  have he' : P + Q = U + V := by
    refine (inv _ (hp.add hq)).unique ⟨inferInstance, ?_⟩ ⟨inferInstance, ?_⟩
    · rw [blend_add hk, hp', hq']
    · rw [blend_add hk, hu'', hv', he]
  obtain ⟨a, b, c, d, ha, hb, hc, hd', e₁, e₂, e₃, e₄⟩ :=
    Three.finite_refines P Q U V hP hQ hU hV he'
  refine ⟨blend k a, blend k b, blend k c, blend k d, blend_valid hk hd hf a,
    blend_valid hk hd hf b, blend_valid hk hd hf c, blend_valid hk hd hf d, ?_, ?_, ?_, ?_⟩
  · rw [← blend_add hk, e₁, hp']
  · rw [← blend_add hk, e₂, hq']
  · rw [← blend_add hk, e₃, hu'']
  · rw [← blend_add hk, e₄, hv']

theorem refine_from_simplex (hd : MeasurableSet D) (h : Simplex (fiber D L)) :
    Refines (Valid D L) := by
  let S := fiber D L
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  haveI : BorelSpace (Boundary S) := ⟨rfl⟩
  let j : Boundary S → Prob := Subtype.val
  have hj : Measurable fun a => (j a : Law) := measurable_family continuous_subtype_val
  apply refine_from_unique hj hd (fun a => a.property.1)
  intro π hπ
  apply (existsUnique_congr _).mpr (h π hπ)
  intro ρ
  constructor
  · intro he s hs
    exact (blend_apply hj ρ hs).symm.trans (congrArg (fun m : Law => m s) he)
  · intro he
    ext s hs
    exact (blend_apply hj ρ hs).trans (he s hs)

theorem simplex_of_subsingleton {S : Set Prob} (h : S.Subsingleton) : Simplex S := by
  intro ν hν
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  obtain ⟨ρ, hρ⟩ := hasRepr S h.isCompact ν hν
  refine ⟨ρ, hρ, fun σ _ => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hs : s = univ := eq_univ_of_forall (fun b => by
      have he : b = a := Subtype.ext (h b.property.1 a.property.1)
      exact he.symm ▸ ha)
    simp [hs]

theorem many_of_not_simplex {S : Set Prob} (hc : IsCompact S) (h : ¬Simplex S) : Many S := by
  letI : MeasurableSpace (Boundary S) := borel (Boundary S)
  haveI : BorelSpace (Boundary S) := ⟨rfl⟩
  let j : Boundary S → Prob := Subtype.val
  have hj : Measurable fun a => (j a : Law) := measurable_family continuous_subtype_val
  have eq (π : Prob) (ρ : ProbabilityMeasure (Boundary S)) :
      Repr S π ρ ↔ blend j ρ = (π : Law) := by
    constructor
    · intro he
      ext s hs
      exact (blend_apply hj ρ hs).trans (he s hs)
    · intro he s hs
      exact (blend_apply hj ρ hs).symm.trans (congrArg (fun m : Law => m s) he)
  by_contra hn
  apply h
  intro π hπ
  obtain ⟨ρ, hρ⟩ := hasRepr S hc π hπ
  refine ⟨ρ, hρ, fun σ hσ => ?_⟩
  by_contra he
  refine hn ⟨π, hπ, Three.segment σ ρ, Three.segment_injective he, fun t => (eq _ _).mpr ?_⟩
  have ht : ENNReal.ofReal t.val + ENNReal.ofReal (1 - t.val) = 1 := by
    rw [← ENNReal.ofReal_add t.property.1 (sub_nonneg.mpr t.property.2)]
    simp
  change blend j (ENNReal.ofReal t.val • (σ : Measure (Boundary S)) +
    ENNReal.ofReal (1 - t.val) • (ρ : Measure (Boundary S))) = _
  rw [blend_add hj, blend_smul hj, blend_smul hj, (eq _ _).mp hσ, (eq _ _).mp hρ, ← add_smul,
    ht, one_smul]

end
end LognormalSimplex.Moment
