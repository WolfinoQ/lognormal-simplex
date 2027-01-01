import LognormalSimplex.Bilateral
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.SuccPred
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Súvislosť medzi obojstrannými radmi s nezávislými koncami a súčtom nezáporných
hmotností bez pevného poradia. V spätnom smere je dôležitý odhad všetkých intervalových súčtov. -/

namespace LognormalSimplex.Refinement.ZSum
set_option autoImplicit false

private theorem interval_sum {f H : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (dH : ∀ i, H (i+1) = H i + f i) {a b : ℤ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, ENNReal.ofReal (f i)) = ENNReal.ofReal (H b - H a) := by
  have tel (n : ℕ) : ∑ i ∈ Finset.Ico a (a + n), f i = H (a + n) - H a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (show a ≤ a + (n : ℤ) by omega),
        Finset.sum_insert (by simp), ih, dH]
      ring
  have h := tel (b-a).toNat
  rw [show a + ((b-a).toNat : ℤ) = b by omega] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i), h]

private theorem tsum_of_zsum {f : ℤ → ℝ} {s : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hz : ZSum f s) : (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal s := by
  obtain ⟨H,dH,cH⟩ := hz
  have upper : (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal s := by
    have cover (t : Finset ℤ) : ∃ n : ℕ, t ⊆ Finset.Ico (-(n : ℤ)) (n+1 : ℤ) := by
      refine ⟨∑ k ∈ t, k.natAbs, fun k hk => Finset.mem_Ico.mpr ?_⟩
      have h : k.natAbs ≤ ∑ j ∈ t, j.natAbs :=
        Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hk
      omega
    rw [ENNReal.tsum_eq_iSup_sum' (fun n : ℕ => Finset.Ico (-(n : ℤ)) (n+1 : ℤ)) cover]
    refine iSup_le (fun n => ?_)
    rw [interval_sum hf dH (by omega)]
    exact ENNReal.ofReal_le_ofReal (bound (mono_primitive dH hf) cH _ _)
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  refine le_antisymm upper ((ENNReal.ofReal_le_iff_le_toReal fin).mpr ?_)
  apply le_of_forall_pos_lt_add
  intro ε he
  obtain ⟨N,hN⟩ := cH ε he
  let n := max N 0
  have lo := (abs_lt.mp (hN (-n) n (by omega) (by omega))).1
  have hi := ENNReal.sum_le_tsum (f := fun i => ENNReal.ofReal (f i)) (Finset.Ico (-n) n)
  rw [interval_sum hf dH (by omega), ENNReal.ofReal_le_iff_le_toReal fin] at hi
  linarith only [lo,hi]

/-- Pri nezáporných členoch a nezápornej konečnej cieľovej hodnote sú obe formulácie ekvivalentné. -/
theorem iff_tsum {f : ℤ → ℝ} {s : ℝ} (hf : ∀ i, 0 ≤ f i) (hs : 0 ≤ s) :
    ZSum f s ↔ (∑' i, ENNReal.ofReal (f i)) = ENNReal.ofReal s := by
  refine ⟨tsum_of_zsum hf, fun he => ?_⟩
  obtain ⟨H,dH⟩ := primitive f
  have bd (a b : ℤ) (hab : a ≤ b) : H b - H a ≤ s := by
    rw [← ENNReal.ofReal_le_ofReal_iff hs, ← he, ← interval_sum hf dH hab]
    exact ENNReal.sum_le_tsum _
  obtain ⟨t,ht⟩ := of_bound dH hf s bd
  have hts := (ENNReal.ofReal_eq_ofReal_iff (ht.nonneg hf) hs).mp
    ((tsum_of_zsum hf ht).symm.trans he)
  exact hts ▸ ht

end LognormalSimplex.Refinement.ZSum
