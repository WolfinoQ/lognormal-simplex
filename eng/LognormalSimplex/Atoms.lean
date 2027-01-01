import Mathlib.Data.Real.Archimedean

/-! Three disjoint geometric grids for r > 1 and c = r^6. We use Chihara–Leipnik
weights in the parametrization of Arratia, Goldstein and Kochman (2019),
equation (72) and Theorem 9.1. Integer exponents suffice. -/
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

abbrev Index := Fin 3 × ℤ
abbrev Weights := Index → ℝ

def site (r : ℝ) (x : Index) : ℝ := r ^ (6*x.2 + (x.1.val:ℤ))
def raw (r : ℝ) (i : Fin 3) (k : ℤ) : ℝ := r ^ (-3*k^2 - (i.val:ℤ)*k)
def weights (r : ℝ) (i : Fin 3) : Weights :=
  fun x => if x.1 = i then raw r i x.2 else 0
def divided (r : ℝ) (i : Fin 3) : Weights :=
  fun x => weights r i x / (1 + site r x)

variable {r : ℝ}

theorem site_pos (hr : 1 < r) (x : Index) : 0 < site r x :=
  zpow_pos (lt_trans zero_lt_one hr) _

theorem site_injective (hr : 1 < r) : Function.Injective (site r) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  change r ^ (6*k + (i.val:ℤ)) = r ^ (6*l + (j.val:ℤ)) at he
  have hh : 6*k + (i.val:ℤ) = 6*l + (j.val:ℤ) := by
    rcases lt_trichotomy (6*k+(i.val:ℤ)) (6*l+(j.val:ℤ)) with h|h|h
    · exact False.elim ((zpow_lt_zpow_right₀ hr h).ne he)
    · exact h
    · exact False.elim ((zpow_lt_zpow_right₀ hr h).ne he.symm)
  have ij : i = j := Fin.ext (by omega)
  have kl : k = l := by omega
  rw [ij,kl]

theorem raw_pos (hr : 1 < r) (i : Fin 3) (k : ℤ) : 0 < raw r i k :=
  zpow_pos (lt_trans zero_lt_one hr) _

theorem raw_bound (hr : 1 < r) (i : Fin 3) (k : ℤ) :
    raw r i k ≤ (r⁻¹)^k.natAbs := by
  unfold raw
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.natCast_natAbs]
  apply zpow_le_zpow_right₀ hr.le
  have hi : (i.val:ℤ) ≤ 2 := by omega
  have hi' : (0:ℤ) ≤ i.val := by omega
  by_cases hk : 0 ≤ k
  · rw [abs_of_nonneg hk]
    have h : 0 ≤ k*(k-1) := by
      by_cases hk0 : k = 0
      · rw [hk0,zero_mul]
      · exact mul_nonneg hk (by omega)
    nlinarith [mul_nonneg hi' hk]
  · rw [abs_of_neg (not_le.mp hk)]
    have hk' : k ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -k by omega) (show 0 ≤ -k-1 by omega),
      mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ -k by omega)]

theorem weights_nonneg (hr : 1 < r) (i : Fin 3) (x : Index) :
    0 ≤ weights r i x := by
  unfold weights
  split
  · exact (raw_pos hr i _).le
  · exact le_rfl

theorem divided_bounds (hr : 1 < r) (i : Fin 3) (x : Index) :
    0 ≤ divided r i x ∧ divided r i x ≤ weights r i x := by
  have h : 1 ≤ 1 + site r x := le_add_of_nonneg_right (site_pos hr x).le
  exact ⟨div_nonneg (weights_nonneg hr i x) (le_trans zero_le_one h),
    div_le_self (weights_nonneg hr i x) h⟩

theorem separated (r : ℝ) (i j : Fin 3) (hne : i ≠ j) (x : Index) :
    weights r i x = 0 ∨ weights r j x = 0 := by
  by_cases hx : x.1 = i
  · right
    exact if_neg (show x.1 ≠ j from hx ▸ hne)
  · left
    exact if_neg hx

theorem shift_identity (hr : 1 < r) (i : Fin 3) (n : ℕ) (k : ℤ) :
    (site r (i,k))^n * raw r i k = r^(3*n^2) * raw r i (k-n) := by
  have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
  change (r ^ (6*k + (i.val:ℤ)))^n * r ^ (-3*k^2 - (i.val:ℤ)*k) =
    r^(3*n^2) * r ^ (-3*(k-n)^2 - (i.val:ℤ)*(k-n))
  rw [← zpow_natCast _ n, ← zpow_mul, ← zpow_add₀ hr0,
    ← zpow_natCast r (3*n^2), ← zpow_add₀ hr0]
  congr 1
  push_cast
  ring

theorem next_divided (hr : 1 < r) (i : Fin 3) (n : ℕ) (x : Index) :
    site r x^(n+1)*divided r i x =
    site r x^n*weights r i x - site r x^n*divided r i x := by
  have h : 1 + site r x ≠ 0 := (add_pos zero_lt_one (site_pos hr x)).ne'
  have he : (1 + site r x)*divided r i x = weights r i x :=
    mul_div_cancel₀ _ h
  rw [pow_succ,← he]
  ring

end
end LognormalSimplex.Refinement.Three
