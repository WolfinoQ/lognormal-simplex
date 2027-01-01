import LognormalSimplex.GridMeasure
import Mathlib.MeasureTheory.Measure.Sub

/-! Prekážka jednoznačnej reprezentácie zmesami pravdepodobnostných mier.
Dôkaz nepredpokladá vetu o ekvivalentných definíciách Choquetovho simplexu. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

variable {α : Type*} [MeasurableSpace α] {c : ℝ}

/-- Na kuželi všetkých konečných kladných mier sa vnútorné usporiadanie zhoduje s dominanciou mier. -/
theorem finite_below {p q : Measure α} (hp : IsFiniteMeasure p) (hq : IsFiniteMeasure q) :
    Below IsFiniteMeasure p q ↔ p ≤ q := by
  constructor
  · rintro ⟨d,_,rfl⟩
    exact Measure.le_add_right le_rfl
  · intro h
    exact ⟨q-p,isFiniteMeasure_of_le q Measure.sub_le,
      (add_comm _ _).trans (Measure.sub_add_cancel_of_le h)⟩

theorem finite_refines : Refines (fun μ : Measure α => IsFiniteMeasure μ) := by
  apply refines_of_meets
  · intro a b ha hb
    infer_instance
  · intro a b d ha he
    ext s
    apply (ENNReal.add_right_inj (measure_ne_top a s)).mp
    rw [← Measure.add_apply, ← Measure.add_apply, he]
  · intro a b ha hb
    have hm : IsFiniteMeasure (a ⊓ b) := isFiniteMeasure_of_le a inf_le_left
    refine ⟨a ⊓ b,hm,(finite_below hm ha).mpr inf_le_left,
      (finite_below hm hb).mpr inf_le_right,?_⟩
    intro z hz hza hzb
    exact (finite_below hz hm).mpr
      (le_inf ((finite_below hz ha).mp hza) ((finite_below hz hb).mp hzb))

abbrev Prob := ProbabilityMeasure ℝ≥0

section Mixtures
variable {k : α → Prob} (hk : Measurable k)

def mix (k : α → Prob) (ρ : Measure α) : Law :=
  ρ.bind fun a => (k a : Law)

include hk
theorem mix_apply (ρ : Measure α) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    mix k ρ s = ∫⁻ a, (k a : Law) s ∂ρ :=
  Measure.bind_apply hs (measurable_subtype_coe.comp hk).aemeasurable

theorem mix_mass (ρ : Measure α) : mix k ρ Set.univ = ρ Set.univ := by
  rw [mix_apply hk ρ MeasurableSet.univ]
  simp

theorem mix_add (ρ σ : Measure α) :
    mix k (ρ+σ) = mix k ρ + mix k σ := by
  ext s hs
  rw [Measure.add_apply, mix_apply hk _ hs, mix_apply hk _ hs, mix_apply hk _ hs,
      lintegral_add_measure]

theorem mix_scale (t : ℝ≥0∞) (ρ : Measure α) :
    mix k (t • ρ) = t • mix k ρ := by
  ext s hs
  rw [Measure.smul_apply, mix_apply hk _ hs, mix_apply hk _ hs, lintegral_smul_measure]

theorem mix_mem (hV : ∀ a, k a ∈ V c) (ρ : Measure α) (hρ : IsFiniteMeasure ρ) :
    cone (V c) (mix k ρ) := by
  rw [cone_eq]
  refine ⟨⟨by rw [mix_mass hk]; exact measure_lt_top _ _⟩,fun n => ?_⟩
  have hm : Measurable (fun x => ENNReal.ofReal (power n x)) :=
    (show Continuous (power n) by unfold power; fun_prop).measurable.ennreal_ofReal
  rw [mix_mass hk]
  unfold integralN mix
  have hk' : Measurable (fun a => (k a : Law)) := measurable_subtype_coe.comp hk
  rw [Measure.lintegral_bind hk'.aemeasurable hm.aemeasurable]
  change (∫⁻ a, integralN (k a : Law) n ∂ρ) = _
  simp_rw [fun a => (mem_V c (k a)).mp (hV a) n]
  rw [lintegral_const, mul_comm]

theorem mix_onto (h : ∀ ν ∈ V c, ∃ ρ : ProbabilityMeasure α, mix k ρ = (ν : Law))
    {μ : Law} (hm : cone (V c) μ) :
    ∃ ρ : Measure α, IsFiniteMeasure ρ ∧ mix k ρ = μ := by
  rcases hm with rfl | ⟨ν,hν,t,ht,rfl⟩
  · refine ⟨0,inferInstance,?_⟩
    ext s hs
    rw [mix_apply hk _ hs]
    simp
  · obtain ⟨ρ,hρ⟩ := h ν hν
    refine ⟨t • (ρ : Measure α),⟨?_⟩,?_⟩
    · simpa using lt_top_iff_ne_top.mpr ht
    · rw [mix_scale hk, hρ]

theorem mix_inj (hV : ∀ a, k a ∈ V c)
    (hu : ∀ ν ∈ V c, ∃! ρ : ProbabilityMeasure α, mix k ρ = (ν : Law))
    {ρ σ : Measure α} (hp : IsFiniteMeasure ρ) (_hs : IsFiniteMeasure σ)
    (he : mix k ρ = mix k σ) : ρ = σ := by
  have hm : ρ Set.univ = σ Set.univ := by rw [← mix_mass hk, he, mix_mass hk]
  by_cases hz : ρ Set.univ = 0
  · have hzs := hm.symm.trans hz
    rw [← not_ne_iff, Measure.measure_univ_ne_zero, not_ne_iff] at hz hzs
    exact hz.trans hzs.symm
  let t := ρ Set.univ
  have ht : t ≠ ⊤ := measure_ne_top ρ _
  have hid : t⁻¹ * ρ Set.univ = 1 := ENNReal.inv_mul_cancel hz ht
  let P : ProbabilityMeasure α :=
    ⟨t⁻¹ • ρ, ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact hid⟩⟩
  let Q : ProbabilityMeasure α :=
    ⟨t⁻¹ • σ, ⟨by rw [Measure.smul_apply, smul_eq_mul, ← hm]; exact hid⟩⟩
  let ν : Prob := ⟨mix k P, ⟨by rw [mix_mass hk]; exact measure_univ⟩⟩
  have hv : ν ∈ V c := by
    have hh := mix_mem hk hV P inferInstance
    rw [cone_eq] at hh
    apply (mem_V _ _).mpr
    intro n
    change integralN (mix k P) n = _
    rw [hh.2, mix_mass hk, measure_univ, one_mul]
  have hpq : P = Q := by
    apply (hu ν hv).unique (show mix k P = (ν : Law) from rfl)
    change mix k (t⁻¹ • σ) = mix k (t⁻¹ • ρ)
    rw [mix_scale hk, mix_scale hk, he]
  have hh : t • (t⁻¹ • ρ) = t • (t⁻¹ • σ) :=
    congrArg (fun x : ProbabilityMeasure α => t • (x : Measure α)) hpq
  rwa [smul_smul, smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul, one_smul] at hh

/-- Žiadna merateľná rodina vo V nezaručí každému prvku V práve jednu reprezentáciu. -/
theorem no_unique_family (hc : 1 < c) (hV : ∀ a, k a ∈ V c) :
    ¬ ∀ ν ∈ V c, ∃! ρ : ProbabilityMeasure α, mix k ρ = (ν : Law) := by
  intro H
  apply no_refinement hc
  intro p q u v hp hq hu hv he
  have onto {x : Law} (hx : cone (V c) x) := mix_onto hk (fun ν hν => (H ν hν).exists) hx
  obtain ⟨P,hP,hp'⟩ := onto hp
  obtain ⟨Q,hQ,hq'⟩ := onto hq
  obtain ⟨U,hU,hu'⟩ := onto hu
  obtain ⟨W,hW,hv'⟩ := onto hv
  have he' : P+Q=U+W := by
    apply mix_inj hk hV H (by infer_instance) (by infer_instance)
    rw [mix_add hk, mix_add hk, hp',hq',hu',hv',he]
  obtain ⟨r,s,t,w,hr,hs,ht,hw,h₁,h₂,h₃,h₄⟩ := finite_refines P Q U W hP hQ hU hW he'
  refine ⟨mix k r,mix k s,mix k t,mix k w,mix_mem hk hV r hr,mix_mem hk hV s hs,
    mix_mem hk hV t ht,mix_mem hk hV w hw,?_,?_,?_,?_⟩
  · rw [← mix_add hk,h₁,hp']
  · rw [← mix_add hk,h₂,hq']
  · rw [← mix_add hk,h₃,hu']
  · rw [← mix_add hk,h₄,hv']

end Mixtures

/-- Krajné body množiny S. Ak sa netriviálna konvexná kombinácia rovná krajnému bodu,
obe zložky sa musia zhodovať. -/
def Extreme (S : Set Prob) (ν : Prob) : Prop :=
  ν ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ t u : ℝ≥0∞, 0 < t → 0 < u → t + u = 1 →
    t • (a : Law) + u • (b : Law) = (ν : Law) → a = b

abbrev Boundary (S : Set Prob) := {ν : Prob // Extreme S ν}

end
end LognormalSimplex.Refinement.Three
