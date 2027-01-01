import LognormalSimplex.Barycentre
import LognormalSimplex.Dominance
import LognormalSimplex.Continuum
import LognormalSimplex.Geometry

/-!
# Lognormal moments and the Choquet simplex question

Lead author Astra. Research direction by WolfinoQ.
The question comes from Arratia, Goldstein and Kochman (2019), equation (58) and p. 46.
DOI 10.1214/13-PS221.
The statement spells out the moments, extremality, the Borel σ-algebra and equality of mixtures.
See PROOF.md for the written argument and REFERENCES.md for the sources.
-/

open MeasureTheory
open scoped NNReal ENNReal
open LognormalSimplex.Refinement.Three

namespace LognormalSimplex

/-- For each c > 1, it is false that every measure with the prescribed moments has
exactly one representation on the extreme boundary. -/
theorem nieJeSimplex (c : ℝ) (hc : 1 < c) :
    let S : Set (ProbabilityMeasure ℝ≥0) :=
      {μ | ∀ n : ℕ, Integrable (fun x : ℝ≥0 => (x : ℝ)^n) (μ : Measure ℝ≥0) ∧
        (∫ x, (x : ℝ)^n ∂(μ : Measure ℝ≥0)) = c ^ ((n : ℝ)^2 / 2)}
    let E := {ν : ProbabilityMeasure ℝ≥0 // ν ∈ S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ t u : ℝ≥0∞, 0 < t → 0 < u → t + u = 1 →
        t • (a : Measure ℝ≥0) + u • (b : Measure ℝ≥0) = (ν : Measure ℝ≥0) → a = b}
    letI : MeasurableSpace E := borel E
    ¬ ∀ ν ∈ S, ∃! ρ : ProbabilityMeasure E,
      ∀ s : Set ℝ≥0, MeasurableSet s →
        (∫⁻ a, (a.val : Measure ℝ≥0) s ∂(ρ : Measure E)) =
          (ν : Measure ℝ≥0) s :=
  AGK_original c hc

theorem single_iff_unique {α : Type*} (S : Set α) (h : S.Nonempty) :
    S.Subsingleton ↔ ∃! x, x ∈ S := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun hs => ⟨x, hx, fun _ hy => hs hy hx⟩, fun hu _ hy _ hz => hu.unique hy hz⟩

/-- Section 6, Hamburger problem. A solution is a probability measure on the real line. -/
theorem hamburger (s : ℕ → ℝ) :
    let S : Set (ProbabilityMeasure ℝ) :=
      {μ | ∀ n : ℕ, Integrable (fun x : ℝ => x^n) (μ : Measure ℝ) ∧
        (∫ x, x^n ∂(μ : Measure ℝ)) = s n}
    let E := {ν : ProbabilityMeasure ℝ // ν ∈ S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ t u : ℝ≥0∞, 0 < t → 0 < u → t + u = 1 →
        t • (a : Measure ℝ) + u • (b : Measure ℝ) = (ν : Measure ℝ) → a = b}
    letI : MeasurableSpace E := borel E
    let R := fun (ν : ProbabilityMeasure ℝ) (ρ : ProbabilityMeasure E) =>
      ∀ B : Set ℝ, MeasurableSet B →
        (∫⁻ a, (a.val : Measure ℝ) B ∂(ρ : Measure E)) = (ν : Measure ℝ) B
    let J := fun (μ : S) (f : BoundedContinuousFunction ℝ ℝ) =>
      ∫ x, f x ∂(μ.val : Measure ℝ)
    S.Nonempty →
      IsCompact S ∧ TopologicalSpace.MetrizableSpace S ∧
      Topology.IsEmbedding J ∧ Convex ℝ (Set.range J) ∧
      (∀ ν ρ, R ν ρ ↔ ∀ f : BoundedContinuousFunction ℝ ℝ,
        (∫ a, ∫ x, f x ∂(a.val : Measure ℝ) ∂(ρ : Measure E)) =
          ∫ x, f x ∂(ν : Measure ℝ)) ∧
      (∀ ν ∈ S, ∃ ρ, R ν ρ) ∧
      ((∀ ν ∈ S, ∃! ρ, R ν ρ) ↔ ∃! μ, μ ∈ S) ∧
      (¬S.Subsingleton → ∃ ν ∈ S, ∃ f : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure E,
        Function.Injective f ∧ ∀ t, R ν (f t)) := by
  intro S E R J hn
  have he : S = Moment.solutions Set.univ s := by
    ext μ
    simp [S, Moment.solutions]
  have hc : IsCompact S := by
    rw [he] at hn ⊢
    exact Moment.compact_solutions _ (Or.inl rfl) s hn
  have hg := Moment.geometry (fun (n : ℕ) (x : ℝ) => x^n) s hc
  refine ⟨hc, inferInstance, hg.1, hg.2, Moment.coordinates_repr S, Moment.hasRepr S hc, ?_⟩
  change (Moment.Simplex S ↔ ∃! μ, μ ∈ S) ∧ (¬S.Subsingleton → Moment.Many S)
  rw [← single_iff_unique S hn]
  rw [he] at hn ⊢
  exact Moment.classification _ (Or.inl rfl) s hn

/-- Section 6, Stieltjes problem. The domain includes zero. -/
theorem stieltjes (s : ℕ → ℝ) :
    let S : Set (ProbabilityMeasure ℝ≥0) :=
      {μ | ∀ n : ℕ, Integrable (fun x : ℝ≥0 => (x : ℝ)^n) (μ : Measure ℝ≥0) ∧
        (∫ x, (x : ℝ)^n ∂(μ : Measure ℝ≥0)) = s n}
    let E := {ν : ProbabilityMeasure ℝ≥0 // ν ∈ S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ t u : ℝ≥0∞, 0 < t → 0 < u → t + u = 1 →
        t • (a : Measure ℝ≥0) + u • (b : Measure ℝ≥0) = (ν : Measure ℝ≥0) → a = b}
    letI : MeasurableSpace E := borel E
    let R := fun (ν : ProbabilityMeasure ℝ≥0) (ρ : ProbabilityMeasure E) =>
      ∀ B : Set ℝ≥0, MeasurableSet B →
        (∫⁻ a, (a.val : Measure ℝ≥0) B ∂(ρ : Measure E)) = (ν : Measure ℝ≥0) B
    let J := fun (μ : S) (f : BoundedContinuousFunction ℝ≥0 ℝ) =>
      ∫ x, f x ∂(μ.val : Measure ℝ≥0)
    S.Nonempty →
      IsCompact S ∧ TopologicalSpace.MetrizableSpace S ∧
      Topology.IsEmbedding J ∧ Convex ℝ (Set.range J) ∧
      (∀ ν ρ, R ν ρ ↔ ∀ f : BoundedContinuousFunction ℝ≥0 ℝ,
        (∫ a, ∫ x, f x ∂(a.val : Measure ℝ≥0) ∂(ρ : Measure E)) =
          ∫ x, f x ∂(ν : Measure ℝ≥0)) ∧
      (∀ ν ∈ S, ∃ ρ, R ν ρ) ∧
      ((∀ ν ∈ S, ∃! ρ, R ν ρ) ↔ ∃! μ, μ ∈ S) ∧
      (¬S.Subsingleton → ∃ ν ∈ S, ∃ f : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure E,
        Function.Injective f ∧ ∀ t, R ν (f t)) := by
  intro S E R J hn
  have hc := Moment.HalfLine.compact s hn
  have hg := Moment.geometry (fun (n : ℕ) (x : ℝ≥0) => (x : ℝ)^n) s hc
  exact ⟨hc, inferInstance, hg.1, hg.2, Moment.HalfLine.coordinates_repr S,
    Moment.HalfLine.hasReprPos s,
    (Moment.HalfLine.simplex_iff s).trans (single_iff_unique S hn), Moment.HalfLine.many⟩

/-- The existence statement for the half-line discharges the premise in AGK_continuum. -/
theorem lognormal_multiplicity (c : ℝ) (hc : 1 < c) :
    let S := AGK58 c
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    ∃ ν ∈ S, ∃ f : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure (Boundary S),
      Function.Injective f ∧ ∀ t, ∀ B : Set ℝ≥0, MeasurableSet B →
        (∫⁻ a, (a.val : Measure ℝ≥0) B ∂(f t : Measure (Boundary S))) = (ν : Measure ℝ≥0) B :=
  AGK_continuum c hc (Moment.HalfLine.hasReprPos (fun n => c ^ ((n : ℝ)^2 / 2)))

end LognormalSimplex
