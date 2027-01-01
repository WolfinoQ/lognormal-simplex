import LognormalSimplex.Parameters
import LognormalSimplex.ZBridge
import LognormalSimplex.MomentCone

/-! Embedding the cone of grid weights into measures and recovering the weights of positive summands. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

variable {r c : ℝ} (hr : 1 < r)

def node (hr : 1 < r) (i : Index) : ℝ≥0 := ⟨site r i, (site_pos hr i).le⟩

theorem node_injective : Function.Injective (node hr) :=
  fun _ _ he => site_injective hr (congrArg (fun x : ℝ≥0 => (x : ℝ)) he)

def pack (hr : 1 < r) (u : Weights) : Law :=
  Measure.sum fun i => ENNReal.ofReal (u i) • Measure.dirac (node hr i)

def read (hr : 1 < r) (μ : Law) : Weights :=
  fun i => (μ {node hr i}).toReal

theorem read_pack {u : Weights} (hu : ∀ i, 0 ≤ u i) :
    read hr (pack hr u) = u := by
  funext i
  unfold read pack
  rw [Measure.sum_apply_of_countable,tsum_eq_single i]
  · simp [Measure.smul_apply,ENNReal.toReal_ofReal (hu i)]
  · intro j hj
    have hij := (node_injective hr).ne hj
    simp [Measure.smul_apply, hij]

theorem pack_add {u v : Weights} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    pack hr (u+v) = pack hr u + pack hr v := by
  unfold pack
  rw [Measure.sum_add_sum]
  exact congrArg Measure.sum (funext fun i => by
    rw [Pi.add_apply, ENNReal.ofReal_add (hu i) (hv i), add_smul])

theorem read_add {μ ν : Law} (hm : C c μ) (hn : C c ν) :
    read hr (μ+ν) = read hr μ + read hr ν := by
  haveI := hm.1
  haveI := hn.1
  funext i
  exact ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)

theorem pack_read {μ : Law} [IsFiniteMeasure μ] {u : Weights} (hle : μ ≤ pack hr u) :
    pack hr (read hr μ) = μ := by
  let S : Index → Set ℝ≥0 := fun i => {node hr i}
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr ((node_injective hr).ne hij)
  have hc : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i := by
    rw [ae_iff]
    apply Measure.absolutelyContinuous_of_le hle
    rw [pack, Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    have hm : node hr i ∈ ⋃ j, S j := Set.mem_iUnion.mpr ⟨i,rfl⟩
    simp only [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    rw [Set.indicator_of_notMem (by exact fun h => h hm), mul_zero]
  have he := Measure.restrict_iUnion (μ := μ) hd (fun i => measurableSet_singleton _)
  rw [Measure.restrict_eq_self_of_ae_mem hc] at he
  refine Eq.trans ?_ he.symm
  unfold pack
  apply congrArg Measure.sum
  funext i
  simp only [S, Measure.restrict_singleton, read, ENNReal.ofReal_toReal (measure_ne_top μ _)]

include hr in
theorem row_nonneg {u : Weights} (hu : ∀ i, 0 ≤ u i) (n : ℕ) (k : ℤ) :
    0 ≤ row r n u k := by
  have h (i : Fin 3) := mul_nonneg (pow_nonneg (site_pos hr (i,k)).le n) (hu (i,k))
  exact add_nonneg (add_nonneg (h 0) (h 1)) (h 2)

theorem pack_integral {u : Weights} (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    integralN (pack hr u) n = ∑' k, ENNReal.ofReal (row r n u k) := by
  unfold integralN pack
  rw [lintegral_sum_measure, ENNReal.tsum_prod', ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  have h (i : Fin 3) := mul_nonneg (pow_nonneg (site_pos hr (i,k)).le n) (hu (i,k))
  have he : row r n u k = ∑ i : Fin 3, site r (i,k)^n * u (i,k) := by
    simp [Fin.sum_univ_succ, row, sum3, add_assoc]
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun i _ => h i), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm,
    ENNReal.ofReal_mul (pow_nonneg (site_pos hr (i,k)).le n)]
  rfl

theorem pack_iff (e : ∀ n : ℕ, target c n = r^(3*n^2))
    {u : Weights} (hu : ∀ i, 0 ≤ u i) :
    C c (pack hr u) ↔ AtomicCone r u := by
  constructor
  · rintro ⟨hf,hm⟩
    refine ⟨hu, ((pack hr u) Set.univ).toReal, fun n => ?_⟩
    apply (ZSum.iff_tsum (row_nonneg hr hu n)
      (mul_nonneg (pow_nonneg (le_trans zero_le_one hr.le) _) ENNReal.toReal_nonneg)).mpr
    rw [← pack_integral hr hu, hm, e, mul_comm (r ^ _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top (pack hr u) _)]
  · rintro ⟨_,t,h⟩
    have ht : 0 ≤ t := by simpa using (h 0).nonneg (row_nonneg hr hu 0)
    have H (n : ℕ) : integralN (pack hr u) n = ENNReal.ofReal (r^(3*n^2)*t) := by
      rw [pack_integral hr hu]
      exact (ZSum.iff_tsum (row_nonneg hr hu n)
        (mul_nonneg (pow_nonneg (le_trans zero_le_one hr.le) _) ht)).mp (h n)
    have mass : (pack hr u) Set.univ = ENNReal.ofReal t := by
      simpa [integralN, power] using H 0
    refine ⟨⟨by rw [mass]; exact ENNReal.ofReal_lt_top⟩, fun n => ?_⟩
    rw [H, mass, e, mul_comm (r ^ _), ENNReal.ofReal_mul ht]

include hr in
/-- No support restriction is imposed on the refinement. Each cell is dominated by
its row, so it is concentrated on the grids even though zero is an accumulation point. -/
theorem transfer (e : ∀ n : ℕ, target c n = r^(3*n^2))
    (h : Refines (C c)) : Refines (AtomicCone r) := by
  intro p q u v hp hq hu hv he
  have lift {x : Weights} (hx : AtomicCone r x) : C c (pack hr x) :=
    (pack_iff hr e hx.1).mpr hx
  have eq : pack hr p + pack hr q = pack hr u + pack hr v := by
    rw [← pack_add hr hp.1 hq.1, ← pack_add hr hu.1 hv.1, he]
  obtain ⟨a,b,d,f,ha,hb,hd,hf,h₁,h₂,h₃,h₄⟩ :=
    h _ _ _ _ (lift hp) (lift hq) (lift hu) (lift hv) eq
  have back {x : Law} {z : Weights} (hx : C c x) (le : x ≤ pack hr z) :
      AtomicCone r (read hr x) := by
    haveI := hx.1
    apply (pack_iff hr e (u := read hr x) (fun _ => ENNReal.toReal_nonneg)).mp
    rwa [pack_read hr le]
  refine ⟨read hr a,read hr b,read hr d,read hr f,
    back ha (h₁ ▸ Measure.le_add_right le_rfl : a ≤ pack hr p),
    back hb (h₁ ▸ Measure.le_add_left le_rfl : b ≤ pack hr p),
    back hd (h₂ ▸ Measure.le_add_right le_rfl : d ≤ pack hr q),
    back hf (h₂ ▸ Measure.le_add_left le_rfl : f ≤ pack hr q), ?_,?_,?_,?_⟩
  · rw [← read_add hr ha hb,h₁,read_pack hr hp.1]
  · rw [← read_add hr hd hf,h₂,read_pack hr hq.1]
  · rw [← read_add hr ha hd,h₃,read_pack hr hu.1]
  · rw [← read_add hr hb hf,h₄,read_pack hr hv.1]

/-- Riesz refinement fails in the full moment cone for every c > 1. -/
theorem no_refinement (hc : 1 < c) : ¬ Refines (cone (V c)) := by
  rw [cone_eq]
  obtain ⟨s,hs,he⟩ := sixth_root hc
  have e (n : ℕ) : target c n = s^(3*n^2) := by
    have eq : (s^(3*n^2))^2 = c^(n^2) := by
      rw [← he, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [target, ← eq, Real.sqrt_sq (pow_pos (lt_trans zero_lt_one hs) _).le]
  exact fun h => atomic_failure hs (transfer hs e h)

theorem no_meets (hc : 1 < c) : ¬ HasConeMeets (cone (V c)) := by
  intro h
  apply no_refinement hc
  rw [cone_eq] at h ⊢
  exact refines_of_meets C_add C_cancel h

/-- Negative answer for the entire set (58) under the lattice definition of a simplex. -/
theorem AGK (c : ℝ) (hc : 1 < c) : ¬ ConeLattice (V c) :=
  fun h => no_meets hc h.1

end
end LognormalSimplex.Refinement.Three
