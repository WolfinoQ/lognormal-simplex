import LognormalSimplex

/-!
Očakávané znenia viet pre program `Verify.lean`. Každá definícia typu `Prop` má rovnaké
krátke meno ako príslušná veta. Prvých osem záverov zapisujeme len pomocou pojmov
z Mathlib a miestnych definícií. V ďalších 22 tvrdeniach používame aj definície projektu.
-/

namespace Expected
noncomputable section
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
universe u v

abbrev P := ProbabilityMeasure ℝ≥0
abbrev M := Measure ℝ≥0

def solutions (b : ℝ) : Set P :=
  {p | ∀ j : ℕ, Integrable (fun t : ℝ≥0 => (t : ℝ) ^ j) (p : M) ∧
    (∫ t, (t : ℝ) ^ j ∂(p : M)) = b ^ ((j : ℝ) ^ 2 / 2)}

abbrev extremes (b : ℝ) :=
  {p : P // p ∈ solutions b ∧
    ∀ x ∈ solutions b, ∀ y ∈ solutions b, ∀ l r : ℝ≥0∞, 0 < l → 0 < r → l + r = 1 →
      l • (x : M) + r • (y : M) = (p : M) → x = y}

def represents {A : Type*} [MeasurableSpace A] (g : A → P) (p : P)
    (w : ProbabilityMeasure A) : Prop :=
  ∀ B : Set ℝ≥0, MeasurableSet B →
    (∫⁻ t, (g t : M) B ∂(w : Measure A)) = (p : M) B

def nieJeSimplex : Prop :=
  ∀ b : ℝ, 1 < b →
    letI : MeasurableSpace (extremes b) := borel (extremes b)
    ¬ ∀ p ∈ solutions b, ∃! w : ProbabilityMeasure (extremes b),
      represents (fun q => q.val) p w

def AGK_family : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] (b : ℝ), 1 < b →
    ∀ g : A → P, (∀ a, g a ∈ solutions b) →
      (∀ B : Set ℝ≥0, MeasurableSet B → Measurable (fun t => (g t : M) B)) →
      ¬ ∀ p ∈ solutions b, ∃! w : ProbabilityMeasure A, represents g p w

def AGK_barycentre : Prop :=
  ∀ b : ℝ, 1 < b →
    letI : MeasurableSpace (extremes b) := borel (extremes b)
    ¬ ∀ p ∈ solutions b, ∃! w : ProbabilityMeasure (extremes b),
      ∀ f : ℝ≥0 →ᵇ ℝ,
        (∫ t, ∫ s, f s ∂(t.val : M) ∂(w : Measure (extremes b))) = ∫ s, f s ∂(p : M)

def inMomentCone (b : ℝ) (x : M) : Prop :=
  x = 0 ∨ ∃ p : P, (∀ j : ℕ, Integrable (fun t : ℝ≥0 => (t : ℝ) ^ j) (p : M) ∧
    (∫ t, (t : ℝ) ^ j ∂(p : M)) = Real.sqrt (b ^ (j ^ 2))) ∧
    ∃ r : ℝ≥0∞, r ≠ ⊤ ∧ x = r • (p : M)

def no_common_maximum : Prop :=
  ∀ b : ℝ, 1 < b →
    ∃ x y : M, inMomentCone b x ∧ inMomentCone b y ∧
      ¬ ∃ m : M, inMomentCone b m ∧ m ≤ x ∧ m ≤ y ∧
        ∀ w : M, inMomentCone b w → w ≤ x → w ≤ y → w ≤ m

def AGK_continuum : Prop :=
  ∀ b : ℝ, 1 < b →
    letI : MeasurableSpace (extremes b) := borel (extremes b)
    (∀ p ∈ solutions b, ∃ w : ProbabilityMeasure (extremes b), represents (fun t => t.val) p w) →
    ∃ p ∈ solutions b, ∃ g : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure (extremes b),
      Function.Injective g ∧ ∀ s, represents (fun t => t.val) p (g s)

abbrev realSolutions (s : ℕ → ℝ) :=
  {p : ProbabilityMeasure ℝ | ∀ k : ℕ,
    Integrable (fun x : ℝ => x ^ k) (p : Measure ℝ) ∧ (∫ x, x ^ k ∂(p : Measure ℝ)) = s k}

abbrev positiveSolutions (s : ℕ → ℝ) :=
  {p : ProbabilityMeasure ℝ≥0 | ∀ k : ℕ,
    Integrable (fun x : ℝ≥0 => (x : ℝ) ^ k) (p : Measure ℝ≥0) ∧
    (∫ x, (x : ℝ) ^ k ∂(p : Measure ℝ≥0)) = s k}

def sectionSix {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (K : Set (ProbabilityMeasure X)) : Prop :=
  let A := {p : ProbabilityMeasure X // p ∈ K ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ l r : ℝ≥0∞, 0 < l → 0 < r → l + r = 1 →
      l • (x : Measure X) + r • (y : Measure X) = (p : Measure X) → x = y}
  letI : MeasurableSpace A := borel A
  let representsPoint := fun (x : ProbabilityMeasure X) (w : ProbabilityMeasure A) =>
    ∀ U : Set X, MeasurableSet U →
      (∫⁻ y, (y.val : Measure X) U ∂(w : Measure A)) = (x : Measure X) U
  let j := fun (x : K) (f : X →ᵇ ℝ) => ∫ y, f y ∂(x.val : Measure X)
  K.Nonempty →
    IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧
    Topology.IsEmbedding j ∧ Convex ℝ (Set.range j) ∧
    (∀ x w, representsPoint x w ↔ ∀ f : X →ᵇ ℝ,
      (∫ u, ∫ y, f y ∂(u.val : Measure X) ∂(w : Measure A)) = ∫ y, f y ∂(x : Measure X)) ∧
    (∀ x ∈ K, ∃ w, representsPoint x w) ∧
    ((∀ x ∈ K, ∃! w, representsPoint x w) ↔ ∃! p, p ∈ K) ∧
    (¬K.Subsingleton →
      ∃ x ∈ K, ∃ g : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure A,
        Function.Injective g ∧ ∀ t, representsPoint x (g t))

def hamburger : Prop := ∀ s : ℕ → ℝ, sectionSix (realSolutions s)

def stieltjes : Prop := ∀ s : ℕ → ℝ, sectionSix (positiveSolutions s)

def lognormal_multiplicity : Prop :=
  ∀ b : ℝ, 1 < b →
    letI : MeasurableSpace (extremes b) := borel (extremes b)
    ∃ p ∈ solutions b, ∃ g : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure (extremes b),
      Function.Injective g ∧ ∀ t, represents (fun q => q.val) p (g t)

/- Pomocné tvrdenia v označení projektu. -/
open LognormalSimplex.Refinement LognormalSimplex.Refinement.Three

def obstruction : Prop :=
  ∀ {E : Type u} {I : Type v} [AddCommMonoid E] {K : E → Prop} {A B C D : E} {f : E → I → ℝ},
    Tests K A B C D f → K (A + B) → K (C + D) → K (A + D) → K (C + B) → ¬ K A → ¬ Refines K

def no_refines : Prop :=
  ∀ {X : Type} {r : ℝ} (F : Family X r), 1 < r → ∀ P : (X → ℝ) → Prop,
    (∀ a d, P (combo F.w F.v a d)) →
    ¬ Refines (fun w => (∀ x, 0 ≤ w x) ∧ (∀ n, F.m n w = r ^ (3 * n ^ 2) * F.m 0 w) ∧ P w)

def iff_tsum : Prop :=
  ∀ {f : ℤ → ℝ} {s : ℝ}, (∀ i, 0 ≤ f i) → 0 ≤ s →
    (ZSum f s ↔ (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal s)

def refines_of_meets : Prop :=
  ∀ {E : Type u} [AddCommMonoid E] {K : E → Prop},
    (∀ a b, K a → K b → K (a + b)) →
    (∀ {a b d : E}, K a → a + b = a + d → b = d) → HasConeMeets K → Refines K

def site_injective : Prop :=
  ∀ {r : ℝ}, 1 < r → Function.Injective (site r)

def shift_identity : Prop :=
  ∀ {r : ℝ}, 1 < r → ∀ (i : Fin 3) (n : ℕ) (k : ℤ),
    site r (i, k) ^ n * raw r i k = r ^ (3 * n ^ 2) * raw r i (k - n)

def recurrence : Prop :=
  ∀ {r : ℝ}, 1 < r → ∀ (n : ℕ) (i : Fin 3),
    mom r (n + 1) (divided r i) = mom r n (weights r i) - mom r n (divided r i)

def atomic_failure : Prop :=
  ∀ {r : ℝ}, 1 < r → ¬ Refines (AtomicCone r)

def cone_eq : Prop :=
  ∀ c : ℝ, cone (V c) = Three.C c

def pack_iff : Prop :=
  ∀ {r c : ℝ} (hr : 1 < r), (∀ n : ℕ, target c n = r ^ (3 * n ^ 2)) →
    ∀ {w : Weights}, (∀ i, 0 ≤ w i) → (Three.C c (pack hr w) ↔ AtomicCone r w)

def transfer : Prop :=
  ∀ {r c : ℝ}, 1 < r → (∀ n : ℕ, target c n = r ^ (3 * n ^ 2)) →
    Refines (Three.C c) → Refines (AtomicCone r)

def no_refinement : Prop :=
  ∀ {c : ℝ}, 1 < c → ¬ Refines (cone (V c))

def no_meets : Prop :=
  ∀ {c : ℝ}, 1 < c → ¬ HasConeMeets (cone (V c))

def AGK : Prop :=
  ∀ c : ℝ, 1 < c → ¬ ConeLattice (V c)

def no_unique_family : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] {c : ℝ} {k : A → Prob}, Measurable k → 1 < c →
    (∀ a, k a ∈ V c) → ¬ ∀ p ∈ V c, ∃! w : ProbabilityMeasure A, mix k w = (p : Law)

def boundary_measurable : Prop :=
  ∀ S : Set Prob,
    letI : MeasurableSpace (Boundary S) := borel (Boundary S)
    Measurable (fun a : Boundary S => (a.val : Law))

def AGK_weakBorel : Prop :=
  ∀ c : ℝ, 1 < c →
    letI : MeasurableSpace (Boundary (V c)) := borel (Boundary (V c))
    ¬ ∀ p ∈ V c, ∃! w : ProbabilityMeasure (Boundary (V c)), represents (fun q => q.val) p w

def AGK58_eq : Prop :=
  ∀ c : ℝ, 1 < c → AGK58 c = V c

def AGK_original : Prop := Expected.nieJeSimplex

def barycentre_iff : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] {k : A → Prob}, Measurable k →
    ∀ (w : ProbabilityMeasure A) (p : Prob), mix k w = (p : Law) ↔
      ∀ f : ℝ≥0 →ᵇ ℝ, (∫ t, ∫ s, f s ∂(k t : Law) ∂(w : Measure A)) = ∫ s, f s ∂(p : Law)

def segment_injective : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] {w v : ProbabilityMeasure A},
    w ≠ v → Function.Injective (segment w v)

def continuum_family : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] {c : ℝ}, 1 < c →
    ∀ {k : A → Prob}, Measurable k → (∀ a, k a ∈ V c) →
      (∀ p ∈ V c, ∃ w : ProbabilityMeasure A, mix k w = (p : Law)) →
      ∃ p ∈ V c, ∃ f : UnitWeight → ProbabilityMeasure A,
        Function.Injective f ∧ ∀ t, mix k (f t) = (p : Law)

end
end Expected
