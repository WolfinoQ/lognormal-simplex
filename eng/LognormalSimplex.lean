import LognormalSimplex.Barycentre
import LognormalSimplex.Dominance
import LognormalSimplex.Continuum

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

end LognormalSimplex
