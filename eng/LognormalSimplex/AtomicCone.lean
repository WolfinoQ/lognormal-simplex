import LognormalSimplex.Atoms
import LognormalSimplex.Bilateral
import LognormalSimplex.Triple

/-! The moment cone on a countable set. For every nonnegative integer order, the bilateral
series must converge to the prescribed moment multiplied by the total mass. -/
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

def row (r : ℝ) (n : ℕ) (u : Weights) (k : ℤ) : ℝ :=
  sum3 fun i => site r (i,k)^n * u (i,k)

def val (f : ℤ → ℝ) : ℝ := by
  classical
  exact if h : ∃ s, ZSum f s then Classical.choose h else 0

def mom (r : ℝ) (n : ℕ) (u : Weights) : ℝ := val (row r n u)

def AllMoments (r : ℝ) (u : Weights) : Prop :=
  ∀ n : ℕ, ∃ s : ℝ, ZSum (row r n u) s

/-- A formulation in terms of convergence without a predefined value for the series. -/
def AtomicCone (r : ℝ) (u : Weights) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∃ t : ℝ, ∀ n : ℕ, ZSum (row r n u) (r^(3*n^2)*t)

theorem val_eq {f : ℤ → ℝ} {a : ℝ} (h : ZSum f a) : val f = a := by
  classical
  have he : ∃ s, ZSum f s := ⟨_,h⟩
  unfold val
  rw [dif_pos he]
  exact (Classical.choose_spec he).unique h

theorem at_val {f : ℤ → ℝ} {a : ℝ} (h : ZSum f a) : ZSum f (val f) := by
  rw [val_eq h]
  exact h

theorem intrinsic (r : ℝ) (u : Weights) :
    AtomicCone r u ↔ (∀ x, 0 ≤ u x) ∧
      (∀ n, mom r n u = r^(3*n^2)*mom r 0 u) ∧ AllMoments r u := by
  constructor
  · rintro ⟨hp,t,ht⟩
    have h0 : mom r 0 u = t := by
      unfold mom
      rw [val_eq (ht 0)]
      simp
    refine ⟨hp,?_,fun n => ⟨_,ht n⟩⟩
    intro n
    rw [h0]
    exact val_eq (ht n)
  · rintro ⟨hp,h,hA⟩
    refine ⟨hp,mom r 0 u,?_⟩
    intro n
    obtain ⟨_,hs⟩ := hA n
    rw [← h n]
    exact at_val hs

variable {r : ℝ}

theorem lone (r : ℝ) (n : ℕ) (i : Fin 3) (k : ℤ) :
    row r n (weights r i) k = site r (i,k)^n * raw r i k := by
  have ht : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ht with h|h|h <;> subst i <;> simp [row, sum3, weights]

theorem raw_summable (hr : 1 < r) (i : Fin 3) :
    ZSum (raw r i) (val (raw r i)) ∧ 0 < val (raw r i) := by
  obtain ⟨s,h,hle⟩ := ZSum.geometric (inv_pos.mpr (lt_trans zero_lt_one hr))
    (inv_lt_one_of_one_lt₀ hr) (fun k => (raw_pos hr i k).le) (raw_bound hr i)
  rw [val_eq h]
  exact ⟨h,lt_of_lt_of_le (raw_pos hr i 0) hle⟩

theorem has_raw (hr : 1 < r) (n : ℕ) (i : Fin 3) :
    ZSum (row r n (weights r i)) (r^(3*n^2) * val (raw r i)) := by
  have he : row r n (weights r i) =
      fun k : ℤ => r^(3*n^2)*raw r i (k-n) := by
    funext k
    rw [lone, shift_identity hr]
  rw [he]
  exact ((raw_summable hr i).1.shift (n:ℤ)).scale _

theorem weights_sum (hr : 1 < r) (n : ℕ) (i : Fin 3) :
    ZSum (row r n (weights r i)) (mom r n (weights r i)) :=
  at_val (has_raw hr n i)

theorem divided_sum (hr : 1 < r) (n : ℕ) (i : Fin 3) :
    ZSum (row r n (divided r i)) (mom r n (divided r i)) := by
  have hh (k : ℤ) (j : Fin 3) : 0 ≤ site r (j,k)^n*divided r i (j,k) ∧
       site r (j,k)^n*divided r i (j,k) ≤ site r (j,k)^n*weights r i (j,k) :=
    ⟨mul_nonneg (pow_pos (site_pos hr _) n).le (divided_bounds hr i _).1,
      mul_le_mul_of_nonneg_left (divided_bounds hr i _).2 (pow_pos (site_pos hr _) n).le⟩
  have h1 (k : ℤ) : 0 ≤ row r n (divided r i) k :=
    add_nonneg (add_nonneg (hh k 0).1 (hh k 1).1) (hh k 2).1
  have h2 (k : ℤ) : row r n (divided r i) k ≤ row r n (weights r i) k :=
    add_le_add (add_le_add (hh k 0).2 (hh k 1).2) (hh k 2).2
  obtain ⟨_,hs⟩ := (has_raw hr n i).of_le h1 h2
  exact at_val hs

theorem recurrence (hr : 1 < r) (n : ℕ) (i : Fin 3) :
    mom r (n+1) (divided r i) = mom r n (weights r i) - mom r n (divided r i) := by
  have h : row r (n+1) (divided r i) =
      fun k => row r n (weights r i) k - row r n (divided r i) k := by
    funext k
    simp only [row, sum3, next_divided hr]
    ring
  apply val_eq
  rw [h]
  exact (weights_sum hr n i).sub (divided_sum hr n i)

theorem row_combo (r : ℝ) (n : ℕ) (a d : Fin 3 → ℝ) :
    row r n (combo (weights r) (divided r) a d) =
    fun k => sum3 (fun i => a i*row r n (weights r i) k +
      d i*row r n (divided r i) k) := by
  funext k
  unfold row combo sum3
  ring

theorem has_combo (hr : 1 < r) (a d : Fin 3 → ℝ) (n : ℕ) :
    ZSum (row r n (combo (weights r) (divided r) a d))
      (sum3 fun i => a i*mom r n (weights r i) + d i*mom r n (divided r i)) := by
  have h (i : Fin 3) :=
    ((weights_sum hr n i).scale (a i)).add ((divided_sum hr n i).scale (d i))
  rw [row_combo]
  exact ((h 0).add (h 1)).add (h 2)

def family (hr : 1 < r) : Family Index r where
  m := mom r
  w := weights r
  v := divided r
  t := fun i => val (raw r i)
  b := fun i => mom r 0 (divided r i)
  pos := fun i => (raw_summable hr i).2
  bounds := divided_bounds hr
  disjoint := separated r
  mom := fun n i => val_eq (has_raw hr n i)
  mass := fun _ => rfl
  recurrence := recurrence hr
  linear := fun a d n => val_eq (has_combo hr a d n)

/-- For every real r > 1, Riesz refinement fails under the full sequence of
moment constraints of nonnegative integer order. -/
theorem atomic_failure (hr : 1 < r) : ¬ Refines (AtomicCone r) := by
  have he : AtomicCone r = fun u => (∀ x, 0 ≤ u x) ∧
      (∀ n, mom r n u = r^(3*n^2)*mom r 0 u) ∧ AllMoments r u :=
    funext fun u => propext (intrinsic r u)
  rw [he]
  exact (family hr).no_refines hr (AllMoments r)
    (fun a d n => ⟨_,has_combo hr a d n⟩)

/-- Each atom lies at a positive point and different indices give distinct points. -/
theorem atomic_solution (hr : 1 < r) :
    (∀ x, 0 < site r x) ∧ Function.Injective (site r) ∧ ¬ Refines (AtomicCone r) :=
  ⟨site_pos hr,site_injective hr,atomic_failure hr⟩

end
end LognormalSimplex.Refinement.Three
