import LognormalSimplex.AtomicCone

namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

/-- A Lipschitz bound obtained by telescoping the difference of two powers. -/
theorem power_bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    y^(n+1)-x^(n+1) ≤ (y-x)*(n+1:ℝ)*y^n := by
  have hy : 0 ≤ y := le_trans hx hxy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_left ih hy
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (n+1))
      (sub_nonneg.mpr hxy)
    rw [pow_succ y (n+1),pow_succ x (n+1)]
    calc
      _ = y * (y^(n+1)-x^(n+1)) + (y-x)*x^(n+1) := by ring
      _ ≤ y*((y-x)*(n+1:ℝ)*y^n)+(y-x)*y^(n+1) := add_le_add h₁ h₂
      _ = _ := by ring

/-- For every c > 1 there is a grid parameter r > 1 with r^6 = c. -/
theorem sixth_root {c : ℝ} (hc : 1 < c) : ∃ r : ℝ, 1 < r ∧ r^6 = c := by
  let S : Set ℝ := {x : ℝ | 1 ≤ x ∧ x^6 ≤ c}
  have one : (1:ℝ) ∈ S := ⟨le_rfl,by simpa using hc.le⟩
  have hb : BddAbove S := by
    refine ⟨c,fun x hx => ?_⟩
    have h := pow_le_pow_right₀ hx.1 (show 1 ≤ 6 by decide)
    rw [pow_one] at h
    exact le_trans h hx.2
  obtain ⟨r,hup,hmin⟩ := Real.exists_isLUB (s := S) ⟨1,one⟩ hb
  have hr : 1 ≤ r := hup one
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hM : 0 < 6*(r+1)^5 := mul_pos (by norm_num) (pow_pos (add_pos hr0 zero_lt_one) _)
  have he : r^6 = c := by
    apply le_antisymm
    · by_contra hh
      have hh' : c < r^6 := not_le.mp hh
      let d := (r^6-c)/(6*(r+1)^5)
      have hd : 0 < d := div_pos (sub_pos.mpr hh') hM
      have hu : r ≤ r-d := by
        apply hmin
        intro x hx
        have hx0 : 0 ≤ x := le_trans zero_le_one hx.1
        have hx' := hup hx
        have hh₁ := power_bound hx0 hx' 5
        norm_num at hh₁
        have hh₂ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr0.le (show r ≤ r+1 by linarith) 5)
          (mul_nonneg (sub_nonneg.mpr hx') (show (0:ℝ) ≤ 6 by norm_num))
        have hdc : d ≤ r-x := by
          apply (div_le_iff₀ hM).mpr
          linarith only [hh₁,hh₂,hx.2]
        linarith only [hdc]
      linarith only [hu,hd]
    · by_contra hh
      have hh' : r^6 < c := not_le.mp hh
      let d := min 1 ((c-r^6)/(6*(r+1)^5))
      have hd : 0 < d := lt_min zero_lt_one (div_pos (sub_pos.mpr hh') hM)
      have hd1 : d ≤ 1 := min_le_left _ _
      have hdc : d * (6*(r+1)^5) ≤ c-r^6 :=
        (le_div_iff₀ hM).mp (min_le_right _ _)
      have hh₁ := power_bound hr0.le (show r ≤ r+d by linarith) 5
      norm_num at hh₁
      have hh₂ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_pos hr0 hd).le (show r+d ≤ r+1 by linarith) 5)
        (mul_nonneg hd.le (show (0:ℝ) ≤ 6 by norm_num))
      have hh₃ : (r+d)^6 ≤ c := by linarith only [hh₁,hh₂,hdc]
      have hbad : r+d ≤ r := hup (show r+d ∈ S from ⟨by linarith,hh₃⟩)
      linarith only [hbad,hd]
  refine ⟨r,lt_of_le_of_ne hr ?_,he⟩
  intro h
  rw [← h,one_pow] at he
  exact hc.ne he

end
end LognormalSimplex.Refinement.Three
