import LognormalSimplex.Barycentre
import LognormalSimplex.Dominance
import LognormalSimplex.Continuum

/-!
# Lognormálne momenty a Choquetov simplex

Hlavná autorka Astra. Vedenie výskumu WolfinoQ.
Otázka pochádza z práce Arratiu, Goldsteina a Kochmana (2019), vzorec (58) a s. 46.
DOI 10.1214/13-PS221.
V zápise vety rozpisujeme momenty, krajnosť, borelovskú σ-algebru aj rovnosť zmesí.
Písomný dôkaz a bibliografické údaje sú v súboroch PROOF.md a REFERENCES.md.
-/

open MeasureTheory
open scoped NNReal ENNReal
open LognormalSimplex.Refinement.Three

namespace LognormalSimplex

/-- Pre každé c > 1 zlyhá požiadavka, aby každá miera s danými momentmi
mala práve jednu reprezentáciu na množine krajných bodov. -/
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
