import LognormalSimplex.MomentSpace
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-! Oddelenie pomocou rezolvent a vety z Mathlib o jednoznačnosti mier pre hviezdičkové podalgebry.
-/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open BoundedContinuousFunction

abbrev CTest := ℝ →ᵇ ℂ

def resolvent (z : ℂ) (x : ℝ) : ℂ := ((x : ℂ) - z)⁻¹

def transform (μ : Law) (f : CTest) (z : ℂ) : ℂ := ∫ x, f x * resolvent z x ∂μ

def Away (μ : Law) (z : ℂ) : Prop := ∀ᵐ x ∂μ, 1 ≤ ‖Complex.ofReal x - z‖

theorem meas_resolvent (z : ℂ) : Measurable (resolvent z) :=
  (Complex.measurable_ofReal.sub measurable_const).inv

theorem resolvent_bound {x : ℝ} {z : ℂ} (h : 1 ≤ ‖(x : ℂ) - z‖) :
    ‖resolvent z x‖ ≤ 1 := by
  rw [resolvent, norm_inv]
  exact inv_le_one_of_one_le₀ h

theorem resolvent_int {μ : Law} [IsFiniteMeasure μ] {z : ℂ} (h : Away μ z) (f : CTest) :
    Integrable (fun x => f x * resolvent z x) μ := by
  refine (f.integrable μ).norm.mono' (f.continuous.measurable.mul
    (meas_resolvent z)).aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (resolvent_bound hx)

theorem transform_tendsto {μ : Law} [IsFiniteMeasure μ] (f : CTest) {z : ℂ} {w : ℕ → ℂ}
    (h : Away μ z) (hu : ∀ n, Away μ (w n)) (ht : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => transform μ f (w n)) atTop (𝓝 (transform μ f z)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (resolvent_int (hu n) f).aestronglyMeasurable) (f.integrable μ).norm
    (fun n => ?_) ?_
  · filter_upwards [hu n] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (resolvent_bound hx)
  · filter_upwards [h] with x hx
    have hz : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx)
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub ht).inv₀ hz)

theorem transform_identity {μ : Law} [IsFiniteMeasure μ] {z w : ℂ} (h : Away μ z)
    (hw : Away μ w) (hne : z ≠ w) (f g : CTest)
    (hg : ∀ᵐ x ∂μ, g x = resolvent z x) :
    transform μ (f * g) w = (transform μ f z - transform μ f w) / (z - w) := by
  unfold transform
  rw [← integral_sub (resolvent_int h f) (resolvent_int hw f), ← integral_div]
  apply integral_congr_ae
  filter_upwards [h, hw, hg] with x hx hx' he
  have hz : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx)
  have hw' : (x : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx')
  rw [mul_apply, he]
  unfold resolvent
  have hzw := sub_ne_zero.mpr hne
  field_simp
  ring

variable {μ ν : Law} {O : Set ℂ}

def Matches (μ ν : Law) (O : Set ℂ) (f : CTest) : Prop :=
  (∫ x, f x ∂μ) = (∫ x, f x ∂ν) ∧ ∀ z ∈ O, transform μ f z = transform ν f z

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : ∀ z ∈ O, Away μ z ∧ Away ν z) (hs : ∀ z ∈ O, ∀ r : ℝ, 0 < r → z - r ∈ O)

include ha hs in
theorem Matches.step {f g : CTest} (hf : Matches μ ν O f) {z : ℂ} (hz : z ∈ O)
    (hg : ∀ᵐ x ∂μ, g x = resolvent z x) (hg' : ∀ᵐ x ∂ν, g x = resolvent z x) :
    Matches μ ν O (f * g) := by
  constructor
  · have eq (m : Law) (h : ∀ᵐ x ∂m, g x = resolvent z x) :
        (∫ x, (f * g) x ∂m) = transform m f z :=
      integral_congr_ae (h.mono fun x hx => by rw [mul_apply, hx])
    rw [eq μ hg, eq ν hg', hf.2 z hz]
  · intro w hw
    have hh (t : ℂ) (ht : t ∈ O) (hne : z ≠ t) :
        transform μ (f * g) t = transform ν (f * g) t := by
      rw [transform_identity (ha z hz).1 (ha t ht).1 hne _ _ hg,
        transform_identity (ha z hz).2 (ha t ht).2 hne _ _ hg', hf.2 z hz, hf.2 t ht]
    by_cases hne : z = w
    · subst w
      let r (n : ℕ) := 1 / (n + 1 : ℝ)
      have hr (n : ℕ) : 0 < r n := by unfold r; positivity
      let W (n : ℕ) := z - (r n : ℂ)
      have hw' (n : ℕ) : W n ∈ O := hs z hz _ (hr n)
      have ht : Tendsto W atTop (𝓝 z) := by
        have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [Complex.ofReal_zero, sub_zero] using (tendsto_const_nhds (x := z)).sub h
      exact tendsto_nhds_unique_of_eventuallyEq
        (transform_tendsto _ (ha z hz).1 (fun n => (ha _ (hw' n)).1) ht)
        (transform_tendsto _ (ha z hz).2 (fun n => (ha _ (hw' n)).2) ht)
        (Eventually.of_forall fun n => hh _ (hw' n) (by
          intro h
          have he : z - (r n : ℂ) = z := h.symm
          exact (hr n).ne' (Complex.ofReal_eq_zero.mp (sub_eq_self.mp he))))
    · exact hh w hw hne

include ha in
theorem Matches.plus {f g : CTest} (hf : Matches μ ν O f) (hg : Matches μ ν O g) :
    Matches μ ν O (f + g) := by
  constructor
  · simp only [add_apply, integral_add (f.integrable μ) (g.integrable μ),
      integral_add (f.integrable ν) (g.integrable ν), hf.1, hg.1]
  · intro z hz
    have hh (m : Law) [IsProbabilityMeasure m] (h : Away m z) :
        transform m (f + g) z = transform m f z + transform m g z := by
      simp only [transform, add_apply, add_mul]
      exact integral_add (resolvent_int h f) (resolvent_int h g)
    rw [hh μ (ha z hz).1, hh ν (ha z hz).2, hf.2 z hz, hg.2 z hz]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Matches.scale {f : CTest} (hf : Matches μ ν O f) (c : ℂ) :
    Matches μ ν O (f * algebraMap ℂ CTest c) := by
  constructor
  · simp only [mul_apply, BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one, integral_mul_const, hf.1]
  · intro z hz
    have hh (m : Law) : transform m (f * algebraMap ℂ CTest c) z = transform m f z * c := by
      unfold transform
      simp only [mul_apply, BoundedContinuousFunction.algebraMap_apply, smul_eq_mul, mul_one]
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_right_comm _ _ _
    rw [hh, hh, hf.2 z hz]

def preserving (ha : ∀ z ∈ O, Away μ z ∧ Away ν z) : StarSubalgebra ℂ CTest where
  carrier := {g | ∀ f, Matches μ ν O f → Matches μ ν O (f * g) ∧ Matches μ ν O (f * star g)}
  mul_mem' := by
    intro g k hg hk f hf
    rw [← mul_assoc, star_mul, ← mul_assoc]
    exact ⟨(hk _ (hg f hf).1).1, (hg _ (hk f hf).2).2⟩
  add_mem' := by
    intro g k hg hk f hf
    rw [mul_add, star_add, mul_add]
    exact ⟨Matches.plus ha (hg f hf).1 (hk f hf).1, Matches.plus ha (hg f hf).2 (hk f hf).2⟩
  algebraMap_mem' := by
    intro c f hf
    rw [← algebraMap_star_comm]
    exact ⟨hf.scale _, hf.scale _⟩
  star_mem' := by
    intro g hg f hf
    rw [star_star]
    exact ⟨(hg f hf).2, (hg f hf).1⟩

include ha hs in
theorem separates (z : ℂ) (hz : z ∈ O) (hz' : star z ∈ O)
    (g : CTest) (hi : Function.Injective g)
    (hg : ∀ᵐ x ∂μ, g x = resolvent z x) (hg' : ∀ᵐ x ∂ν, g x = resolvent z x)
    (hne : μ ≠ ν) : ∃ w ∈ O, transform μ 1 w ≠ transform ν 1 w := by
  by_contra! h
  have hh : Matches μ ν O 1 := ⟨by simp, h⟩
  have conj (m : Law) (hm : ∀ᵐ x ∂m, g x = resolvent z x) :
      ∀ᵐ x ∂m, (star g) x = resolvent (star z) x := by
    filter_upwards [hm] with x hx
    rw [star_apply, hx]
    simp [resolvent]
  have hmem : g ∈ preserving ha := by
    intro f hf
    exact ⟨Matches.step ha hs hf hz hg hg',
      Matches.step ha hs hf hz' (conj μ hg) (conj ν hg')⟩
  apply hne
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (A := preserving ha)
  · intro x y hxy
    exact ⟨g, ⟨toContinuousMapStarₐ ℂ g, ⟨g, hmem, rfl⟩, rfl⟩, fun e => hxy (hi e)⟩
  · intro f hf
    have hh' : Matches μ ν O (1 * f) := (hf _ hh).1
    rw [one_mul] at hh'
    exact hh'.1

def boundedInv (d : ℝ → ℂ) (hd : Continuous d) (hb : ∀ x, 1 ≤ 2 * ‖d x‖) : CTest :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => (d x)⁻¹, hd.inv₀ (fun x =>
    norm_pos_iff.mp (by linarith [hb x]))⟩ 4 (by
      intro x y
      have hh (t : ℝ) : ‖(d t)⁻¹‖ ≤ 2 := by
        rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith [hb t])]
        linarith [hb t]
      change dist (d x)⁻¹ (d y)⁻¹ ≤ 4
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hh x, hh y]))

theorem line_separates (hne : μ ≠ ν) :
    ∃ z : ℂ, |z.im| = 1 ∧ transform μ 1 z ≠ transform ν 1 z := by
  let O := {z : ℂ | |z.im| = 1}
  have hh (z : ℂ) (hz : z ∈ O) (x : ℝ) : 1 ≤ ‖(x : ℂ) - z‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) - z)
    simpa [show |z.im| = 1 from hz] using h
  have ha' (z : ℂ) (hz : z ∈ O) : Away μ z ∧ Away ν z :=
    ⟨Eventually.of_forall (hh z hz), Eventually.of_forall (hh z hz)⟩
  have hs' (z : ℂ) (hz : z ∈ O) (r : ℝ) (_ : 0 < r) : z - r ∈ O := by
    change |(z - r).im| = 1
    simpa using (show |z.im| = 1 from hz)
  have hz : Complex.I ∈ O := by simp [O]
  let g := boundedInv (fun x => (x : ℂ) - Complex.I) (by fun_prop)
    (fun x => by linarith [hh _ hz x])
  have hg (x : ℝ) : g x = resolvent Complex.I x := rfl
  have hzc : star Complex.I ∈ O := by simp [O]
  refine separates ha' hs' _ hz hzc g ?_
    (Eventually.of_forall hg) (Eventually.of_forall hg) hne
  intro x y h
  rw [hg, hg, resolvent, resolvent, inv_inj, sub_left_inj] at h
  exact Complex.ofReal_injective h

theorem half_separates (hsμ : ∀ᵐ x ∂μ, 0 ≤ x) (hsν : ∀ᵐ x ∂ν, 0 ≤ x) (hne : μ ≠ ν) :
    ∃ t : ℝ, t ≤ -1 ∧ (∫ x, (x - t)⁻¹ ∂μ) ≠ ∫ x, (x - t)⁻¹ ∂ν := by
  let O := {z : ℂ | z.re ≤ -1 ∧ z.im = 0}
  have hh (z : ℂ) (hz : z ∈ O) (x : ℝ) (hx : 0 ≤ x) : 1 ≤ ‖(x : ℂ) - z‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    apply le_trans _ (le_abs_self _)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith [hz.1]
  have ha' (z : ℂ) (hz : z ∈ O) : Away μ z ∧ Away ν z :=
    ⟨hsμ.mono (hh z hz), hsν.mono (hh z hz)⟩
  have hs' (z : ℂ) (hz : z ∈ O) (r : ℝ) (hr : 0 < r) : z - r ∈ O := by
    simp only [O, mem_setOf, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    exact ⟨by linarith [hz.1], hz.2⟩
  let d (x : ℝ) : ℂ := (x : ℂ) + 1 + (min x 0 : ℝ) * Complex.I
  have hd (x : ℝ) : 1 ≤ 2 * ‖d x‖ := by
    have hr := Complex.abs_re_le_norm (d x)
    have hi := Complex.abs_im_le_norm (d x)
    simp [d] at hr hi
    linarith [min_le_left x 0, neg_le_abs (min x 0), le_abs_self (x + 1)]
  let g := boundedInv d (by unfold d; fun_prop) hd
  have hg (x : ℝ) (hx : 0 ≤ x) : g x = resolvent (-1) x := by
    change (d x)⁻¹ = _
    simp [d, resolvent, min_eq_right hx]
  have hinj : Function.Injective g := by
    intro x y he
    change (d x)⁻¹ = (d y)⁻¹ at he
    have h := congrArg Complex.re (inv_inj.mp he)
    simpa [d] using h
  have hz : (-1 : ℂ) ∈ O := by simp [O]
  have hzc : star (-1 : ℂ) ∈ O := by simp [O]
  obtain ⟨z, hz', hne'⟩ := separates ha' hs' _ hz hzc g hinj (hsμ.mono hg) (hsν.mono hg) hne
  refine ⟨z.re, hz'.1, fun e => hne' ?_⟩
  have hreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz'.2]
  have ht (m : Law) : transform m 1 z = ((∫ x, (x - z.re)⁻¹ ∂m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [transform, resolvent, hreal]
  rw [ht, ht, e]

end
end LognormalSimplex.Moment
