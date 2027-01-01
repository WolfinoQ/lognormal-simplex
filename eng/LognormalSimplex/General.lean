import LognormalSimplex.Rational

/-! The one-variable corollary without an external representation or parametrization hypothesis. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open LognormalSimplex.Refinement
variable {D : Set ℝ} {L : Form} {t b c e : ℝ} {p q : ℕ → ℝ[X]}

theorem cutoff_identity (he : 0 < e) (x t : ℝ) :
    (x - t) - (x - t)^2 * pole t he x = e^2 * pole t he x := by
  rw [pole_apply]
  field_simp
  ring

namespace InverseLaw

variable (A : InverseLaw D L t b)

include A in
theorem nonneg_height : 0 ≤ height L t b := by
  rw [← A.mass]
  exact measureReal_nonneg

theorem pole_error (he : 0 < e) :
    |b - A.twist (pole t he) 1| ≤ e * height L t b := by
  have hi : Integrable (fun x => x - t) A.pre := by simpa using A.int_y 1
  have hj := A.weighted_integrable (pole t he) 1
  simp only [eval_one, mul_one] at hj
  rw [law, tilt_integrable (by fun_prop) (fun _ => sq_nonneg _)] at hj
  rw [A.twist_apply]
  simp only [eval_one, mul_one]
  rw [A.change]
  nth_rw 1 [← A.first]
  rw [← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  have hb : (∫ x, |x - t - (x - t)^2 * pole t he x| ∂A.pre) ≤
      ∫ _ : ℝ, e ∂A.pre := by
    refine integral_mono (hi.sub' hj).abs (integrable_const _) ?_
    intro x
    change |x - t - (x - t)^2 * pole t he x| ≤ e
    rw [cutoff_identity he, pole_apply]
    exact cutoff_estimate he _
  rw [integral_const, smul_eq_mul, A.mass, mul_comm] at hb
  exact hb

theorem contrast_error (he : 0 < e) (r : ℝ[X]) :
    |L r - A.twist (pole t he) (shift t * r)| ≤ e * (height L t b + L (r^2)) := by
  have hi := (A.represented r).1
  have hj := A.weighted_integrable (pole t he) (shift t * r)
  rw [law, tilt_integrable (by fun_prop) (fun _ => sq_nonneg _)] at hi hj
  rw [← (A.represented r).2, A.twist_apply, A.change, A.change, ← integral_sub hi hj]
  have hk : Integrable (fun x => ((x - t) * r.eval x)^2) A.pre := by
    have := (A.data.int_sq (shift t * r)).1
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    exact this
  have hk' : Integrable (fun x => 1 + ((x - t) * r.eval x)^2) A.pre :=
    (integrable_const _).add hk
  have hv : e * (height L t b + L (r^2)) =
      ∫ x, e * (1 + ((x - t) * r.eval x)^2) ∂A.pre := by
    rw [integral_const_mul, integral_add (integrable_const _) hk, integral_const,
      smul_eq_mul, mul_one, A.mass, A.preMoment]
  rw [hv]
  refine abs_integral_le_integral_abs.trans (integral_mono (hi.sub' hj).abs
    (hk'.const_mul e) ?_)
  intro x
  change |(x - t)^2 * r.eval x - (x - t)^2 * (pole t he x * eval x (shift t * r))| ≤ _
  rw [eval_mul, shift_eval]
  have heq : (x - t)^2 * r.eval x - (x - t)^2 * (pole t he x * ((x - t) * r.eval x)) =
      (e^2 * pole t he x) * ((x - t) * r.eval x) := by
    rw [← cutoff_identity he]
    ring
  rw [heq, abs_mul, pole_apply]
  apply mul_le_mul (cutoff_estimate he _) _ (abs_nonneg _) he.le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((x - t) * r.eval x + 1), sq_nonneg ((x - t) * r.eval x - 1)]

end InverseLaw

/-- Fix the pole width before taking limits. Its uniform error is strictly smaller than the
parameter gap. -/
theorem incompatible (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (M : InverseLaw D L t ((b + c) / 2)) (hne : b ≠ c)
    (hp : Approximates L t b p) (hq : Approximates L t c q)
    (hm : Approximates L t ((b + c) / 2) (fun n => average (p n) (q n))) :
    ¬Refines (Valid D L) := by
  intro hr
  let R := height L t ((b + c) / 2) + 4 * (2 + height L t b + height L t c)
  have ha := A.nonneg_height
  have hb := B.nonneg_height
  have hc := M.nonneg_height
  have hR : 0 < R := by unfold R; positivity
  have hbc : 0 < |b - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |b - c| / (2 * R)
  have he : 0 < ε := div_pos hbc (by positivity)
  have hsmall : ε * R < |b - c| := by
    have hh : ε * R = |b - c| / 2 := by unfold ε; field_simp
    rw [hh]
    exact half_lt_self hbc
  have hd : A.twist (pole t he) 1 ≠ B.twist (pole t he) 1 := by
    intro heq
    have hh := A.pole_error he
    rw [heq] at hh
    have hh' := B.pole_error he
    have le : |b - c| ≤ ε * (height L t b + height L t c) := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, (abs_le.mp hh').1,
        (abs_le.mp hh').2]
    exact hsmall.not_ge (le.trans (mul_le_mul_of_nonneg_left (by unfold R; linarith) he.le))
  obtain ⟨f, g, hbal⟩ := rational_balance he M A B hd
  have hl := forced_limit A B M hr hbal hp hq hm
  have ht := ((difference_limit A B hp hq).1.sub hl).abs
  rw [sub_zero] at ht
  apply hsmall.not_ge
  apply le_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  exact (M.contrast_error he (p n - q n)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (difference_bound A B hp hq n) _) he.le)

theorem no_refinement_of_indeterminate (hd : D = univ ∨ D = Ici 0) (h1 : L 1 = 1)
    (h : ¬ (fiber D L).Subsingleton) : ¬Refines (Valid D L) := by
  obtain ⟨t, b, c, hne, ht, hb, hc⟩ := two_parameters hd h1 h
  obtain ⟨μ, hμ, hμ', hμ''⟩ := saturation hd ht hb
  obtain ⟨ν, hν, hν', hν''⟩ := saturation hd ht hc
  obtain ⟨η, hη, hη', hη''⟩ := saturation hd ht (hb.mid hc)
  obtain ⟨p, q, hp, hq, hm⟩ := simultaneous hb hc
  exact incompatible ⟨μ, hμ, hμ', hμ'', h1⟩ ⟨ν, hν, hν', hν'', h1⟩ ⟨η, hη, hη', hη'', h1⟩ hne hp hq hm

theorem classification (D : Set ℝ) (hd : D = univ ∨ D = Ici 0)
    (s : ℕ → ℝ) (hn : (solutions D s).Nonempty) :
    (Simplex (solutions D s) ↔ (solutions D s).Subsingleton) ∧
    (¬ (solutions D s).Subsingleton → Many (solutions D s)) := by
  obtain ⟨F, hF, he⟩ := toForm D s hn
  rw [he]
  have hmeas : MeasurableSet D := by
    rcases hd with rfl|rfl
    · exact MeasurableSet.univ
    · exact measurableSet_Ici
  have hh (h : ¬ (fiber D F).Subsingleton) : ¬ Simplex (fiber D F) :=
    fun hu => no_refinement_of_indeterminate hd hF h (refine_from_simplex hmeas hu)
  exact ⟨⟨fun h => by_contra fun hn' => hh hn' h, simplex_of_subsingleton⟩,
    fun h => many_of_not_simplex (compact_fiber hd hF) (hh h)⟩

end
end LognormalSimplex.Moment
