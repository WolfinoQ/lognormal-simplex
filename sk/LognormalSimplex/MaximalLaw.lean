import LognormalSimplex.MomentSpace

/-! Maximálna pravdepodobnostná miera v Jensenovom usporiadaní. Dôkaz obchádza merateľný výber. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open BoundedContinuousFunction

theorem maximalImage {Y J : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (F : Y → J → ℝ) (hc : ∀ j, Continuous fun y => F y j) (x : Y) :
    ∃ y, F x ≤ F y ∧ ∀ z, F y ≤ F z → F z ≤ F y := by
  have hh : ∀ c ⊆ range F, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ b ∈ range F, ∀ z ∈ c, z ≤ b := by
    intro c hs h y hy
    let T (u : c) := {z : Y | u.val ≤ F z}
    haveI : Nonempty c := ⟨⟨y, hy⟩⟩
    have hcl (u : c) : IsClosed (T u) := isClosed_Ici.preimage (continuous_pi hc)
    have hne (u : c) : (T u).Nonempty := by
      obtain ⟨z, hz⟩ := hs u.property
      exact ⟨z, le_of_eq hz.symm⟩
    have hdir : Directed (· ⊇ ·) T := by
      intro u v
      obtain ⟨w, hw, hi, hj⟩ := h.directedOn u.val u.property v.val v.property
      exact ⟨⟨w, hw⟩, fun _ h' => hi.trans h', fun _ h' => hj.trans h'⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
      hdir hne (fun u => (hcl u).isCompact) hcl
    exact ⟨_, mem_range_self z, fun u hu => mem_iInter.mp hz ⟨u, hu⟩⟩
  obtain ⟨b, hb, hb'⟩ := zorn_le_nonempty₀ (range F) hh _ (mem_range_self x)
  obtain ⟨y, rfl⟩ := hb'.1
  exact ⟨y, hb, fun z => hb'.le_of_ge (mem_range_self z)⟩

abbrev Weight := Icc (0 : ℝ) 1

variable {K ι : Type*} [TopologicalSpace K] (φ : ι → K →ᵇ ℝ)

def Split (x a b : K) (t : Weight) : Prop :=
  ∀ i, φ i x = t.val * φ i a + (1 - t.val) * φ i b

def JensenTest (f : K →ᵇ ℝ) : Prop :=
  ∀ x a b t, Split φ x a b t → f x ≤ t.val * f a + (1 - t.val) * f b

theorem square_test (i : ι) : JensenTest φ (φ i * φ i) := by
  intro x a b t h
  change φ i x * φ i x ≤ t.val * (φ i a * φ i a) + (1 - t.val) * (φ i b * φ i b)
  rw [h i]
  nlinarith only [mul_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
    (sq_nonneg (φ i a - φ i b))]

variable [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def Dominates (π ρ : ProbabilityMeasure K) : Prop :=
  ∀ f, JensenTest φ f → (∫ x, f x ∂(π : Measure K)) ≤ ∫ x, f x ∂(ρ : Measure K)

theorem maximalLaw (x : K) :
    ∃ π : ProbabilityMeasure K,
      (∀ i, (∫ a, φ i a ∂(π : Measure K)) = φ i x) ∧
      ∀ ρ, Dominates φ π ρ → Dominates φ ρ π := by
  letI : CompactSpace (ProbabilityMeasure K) := compact_laws
  let F (π : ProbabilityMeasure K) (f : {f // JensenTest φ f}) :=
    ∫ a, f.val a ∂(π : Measure K)
  let δ : ProbabilityMeasure K := ⟨Measure.dirac x, inferInstance⟩
  obtain ⟨π, hπ, hm⟩ := maximalImage F
    (fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.val) δ
  refine ⟨π, fun i => ?_, fun ρ h f hf => hm ρ (fun g => h g.val g.property) ⟨f, hf⟩⟩
  have hp := hπ ⟨φ i, fun a b c t h => (h i).le⟩
  have hn := hπ ⟨-φ i, by
    intro a b c t h
    change -(φ i a) ≤ t.val * -(φ i b) + (1 - t.val) * -(φ i c)
    linarith only [h i]⟩
  change (∫ a, φ i a ∂(Measure.dirac x)) ≤ ∫ a, φ i a ∂(π : Measure K) at hp
  change (∫ a, -(φ i a) ∂(Measure.dirac x)) ≤ ∫ a, -(φ i a) ∂(π : Measure K) at hn
  rw [integral_dirac] at hp
  rw [integral_dirac, integral_neg] at hn
  exact le_antisymm (neg_le_neg_iff.mp hn) hp

/-- Kladné rozšírenie integrálu na ohraničené funkcie obíde potrebu merateľného výberu rozkladov. -/
theorem forbidGain (π : ProbabilityMeasure K) (hm : ∀ ρ, Dominates φ π ρ → Dominates φ ρ π)
    (s : Set K) (hs : MeasurableSet s) (f : K →ᵇ ℝ) (hf : JensenTest φ f)
    (ε : ℝ) (he : 0 < ε) (B : K → (K →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ x g, 0 ≤ g → 0 ≤ B x g) (ho : ∀ x, B x 1 = 1)
    (hu : ∀ g, JensenTest φ g → ∀ x, g x ≤ B x g)
    (hi : ∀ x ∈ s, f x + ε ≤ B x f) :
    (π : Measure K) s = 0 := by
  let v : K → ℝ := s.indicator 1
  let μ : Measure K := π
  let A (x : K) : ((K →ᵇ ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.1 x + p.2 * v x
      map_add' := by
        intro p q
        change p.1 x + q.1 x + (p.2 + q.2) * v x = _
        ring
      map_smul' := by
        intro c p
        change c * p.1 x + c * p.2 * v x = c * (p.1 x + p.2 * v x)
        ring }
  let L : ((K →ᵇ ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => (∫ x, p.1 x ∂μ) + p.2 * μ.real s
      map_add' := by
        rintro ⟨p, c⟩ ⟨q, d⟩
        change (∫ x, p x + q x ∂μ) + (c + d) * μ.real s =
          ((∫ x, p x ∂μ) + c * μ.real s) + ((∫ x, q x ∂μ) + d * μ.real s)
        rw [integral_add (p.integrable _) (q.integrable _)]
        ring
      map_smul' := by
        rintro c ⟨p, d⟩
        change (∫ x, c * p x ∂μ) + c * d * μ.real s = c * ((∫ x, p x ∂μ) + d * μ.real s)
        rw [integral_const_mul]
        ring }
  have hL : ∀ p, (∀ x, 0 ≤ A x p) → 0 ≤ L p := by
    rintro ⟨g, c⟩ h
    have hh : 0 ≤ ∫ x, g x + c * v x ∂μ := integral_nonneg h
    have hv : Integrable v μ := (integrable_const (1 : ℝ)).indicator hs
    rw [integral_add (g.integrable _) (hv.const_mul c), integral_const_mul,
      show (∫ x, v x ∂μ) = μ.real s from integral_indicator_one hs] at hh
    exact hh
  have hd : ∀ g, ∃ p, ∀ x, 0 ≤ A x p + B x g := by
    intro g
    refine ⟨(‖g‖ • (1 : K →ᵇ ℝ), 0), fun x => ?_⟩
    have h := hb x (‖g‖ • (1 : K →ᵇ ℝ) + g) (by
      intro y
      change 0 ≤ ‖g‖ * 1 + g y
      have := g.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (g y)])
    rw [map_add, map_smul, ho, smul_eq_mul] at h
    change 0 ≤ ‖g‖ * 1 + 0 * v x + B x g
    simpa using h
  obtain ⟨G, hG⟩ := extendPositive A B L hL hd
  have nonneg : ∀ g, 0 ≤ g → 0 ≤ G g := by
    intro g hg
    simpa using hG 0 g (by intro x; simpa using hb x g hg)
  have lower (g : K →ᵇ ℝ) (c : ℝ) (h : ∀ x, g x + c * v x ≤ B x g) :
      (∫ x, g x ∂μ) + c * μ.real s ≤ G g := by
    have hh := hG (-g, -c) g (by
      intro x
      change 0 ≤ (-g x + -c * v x) + B x g
      linarith only [h x])
    change 0 ≤ (∫ x, -g x ∂μ) + -c * μ.real s + G g at hh
    rw [integral_neg] at hh
    linarith
  have h1 : G 1 = 1 := by
    have hp := lower 1 0 (by intro x; simp [ho])
    have hn := lower (-1) 0 (by intro x; simp [ho])
    simp at hp hn
    linarith
  obtain ⟨ρ, hρ⟩ := realizeCompact G nonneg h1
  have hdom : Dominates φ π ρ := by
    intro g hg
    rw [hρ]
    simpa [μ] using lower g 0 (by intro x; simpa using hu g hg x)
  have hle := hm ρ hdom f hf
  rw [hρ] at hle
  have hge := lower f ε (by
    intro x
    by_cases hx : x ∈ s
    · simpa [v, hx] using hi x hx
    · simpa [v, hx] using hu f hf x)
  have hz : ε * μ.real s ≤ 0 := by
    change G f ≤ ∫ x, f x ∂μ at hle
    linarith
  apply (measureReal_eq_zero_iff (μ := μ) (s := s)).mp
  exact le_antisymm (nonpos_of_mul_nonpos_right hz he) measureReal_nonneg

def gap (f : K →ᵇ ℝ) (ε : ℝ) : Set K :=
  {x | ∃ a b t, Split φ x a b t ∧ f x + ε ≤ t.val * f a + (1 - t.val) * f b}

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] in
theorem gap_closed (f : K →ᵇ ℝ) (ε : ℝ) : IsClosed (gap φ f ε) := by
  let T : Set (K × K × K × Weight) :=
    {u | Split φ u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      f u.1 + ε ≤ u.2.2.2.val * f u.2.1 + (1 - u.2.2.2.val) * f u.2.2.1}
  have eq : gap φ f ε = Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨a, b, t, h⟩
      exact ⟨⟨x, a, b, t⟩, h, rfl⟩
    · rintro ⟨⟨x, a, b, t⟩, h, rfl⟩
      exact ⟨a, b, t, h⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [setOf_and]
  apply IsClosed.inter
  · unfold Split
    rw [setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_eq <;> fun_prop
  · apply isClosed_le <;> fun_prop

theorem gap_null (π : ProbabilityMeasure K) (hm : ∀ ρ, Dominates φ π ρ → Dominates φ ρ π)
    (f : K →ᵇ ℝ) (hf : JensenTest φ f) (ε : ℝ) (he : 0 < ε) :
    (π : Measure K) (gap φ f ε) = 0 := by
  have hex (x : K) : ∃ a b t, Split φ x a b t ∧
      (x ∈ gap φ f ε → f x + ε ≤ t.val * f a + (1 - t.val) * f b) := by
    by_cases h : x ∈ gap φ f ε
    · obtain ⟨a, b, t, hs, hh⟩ := h
      exact ⟨a, b, t, hs, fun _ => hh⟩
    · exact ⟨x, x, ⟨1, zero_le_one, le_rfl⟩, by intro i; simp, fun hx => (h hx).elim⟩
  choose a b t ht using hex
  let B (x : K) : (K →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => (t x).val * g (a x) + (1 - (t x).val) * g (b x)
      map_add' := by
        intro g k
        simp only [add_apply]
        ring
      map_smul' := by
        intro c g
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  refine forbidGain φ π hm _ (gap_closed φ f ε).measurableSet f hf ε he B ?_ ?_
    (fun g hg x => hg _ _ _ _ (ht x).1) (fun x => (ht x).2)
  · intro x g hg
    exact add_nonneg (mul_nonneg (t x).property.1 (hg _))
      (mul_nonneg (sub_nonneg.mpr (t x).property.2) (hg _))
  · intro x
    change (t x).val * 1 + (1 - (t x).val) * 1 = 1
    ring

/-- Druhé mocniny spočítateľnej oddeľujúcej rodiny odhalia netriviálne rozklady až na nulovú
množinu. -/
theorem supportedOnExtreme [SecondCountableTopology K] (x : K) :
    ∃ π : ProbabilityMeasure K,
      (∀ i, (∫ a, φ i a ∂(π : Measure K)) = φ i x) ∧
      ∀ᵐ y ∂(π : Measure K), ∀ a b t, Split φ y a b t → 0 < t.val → t.val < 1 →
        ∀ i, φ i a = φ i b := by
  obtain ⟨π, hπ, hm⟩ := maximalLaw φ x
  let U (i : ι) := {p : K × K | φ i p.1 ≠ φ i p.2}
  obtain ⟨T, ht, hu⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun i => isOpen_ne_fun ((φ i).continuous.comp continuous_fst)
      ((φ i).continuous.comp continuous_snd))
  have hnull : ∀ᵐ y ∂(π : Measure K), ∀ i ∈ T, ∀ n : ℕ,
      y ∉ gap φ (φ i * φ i) (1 / (n + 1 : ℝ)) := by
    refine (ae_ball_iff ht).mpr (fun i _ => ae_all_iff.mpr (fun n => ?_))
    rw [ae_iff]
    simpa using gap_null φ π hm _ (square_test φ i) (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨π, hπ, ?_⟩
  filter_upwards [hnull] with y hy
  intro a b t h ht₀ ht₁ i
  by_contra hn
  have hm' : (a, b) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hn⟩
  rw [← hu] at hm'
  obtain ⟨j, hj, hne⟩ := mem_iUnion₂.mp hm'
  change φ j a ≠ φ j b at hne
  have hlt : 0 < t.val * (φ j a * φ j a) + (1 - t.val) * (φ j b * φ j b)
      - φ j y * φ j y := by
    rw [h j]
    nlinarith only [mul_pos (mul_pos ht₀ (sub_pos.mpr ht₁))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hlt
  apply hy j hj n
  exact ⟨a, b, t, h, by
    simp only [mul_apply]
    linarith only [hn']⟩

end
end LognormalSimplex.Moment
