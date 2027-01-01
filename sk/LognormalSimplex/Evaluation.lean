import LognormalSimplex.Resolvent
import LognormalSimplex.Quadratic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Ohraničenosť bodového vyhodnotenia z dvoch rôznych riešení na reálnej osi. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

theorem reflectRoot (z w : ℂ) :
    ∃ v : ℂ, (∀ x : ℝ, ‖(x : ℂ) - v‖ = ‖(x : ℂ) - w‖) ∧
      ‖(z.re : ℂ) - w‖ ≤ ‖z - v‖ := by
  let c := starRingEnd ℂ
  have hc (x : ℝ) : ‖(x : ℂ) - c w‖ = ‖(x : ℂ) - w‖ := by
    simpa [c] using Complex.norm_conj ((x : ℂ) - w)
  by_cases h : ‖(z.re : ℂ) - w‖ ≤ ‖z - w‖
  · exact ⟨w, fun _ => rfl, h⟩
  refine ⟨c w, hc, ?_⟩
  have hh : ‖z - w‖^2 < ‖(z.re : ℂ) - w‖^2 := by
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (not_le.mp h)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [c, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hh ⊢
  nlinarith [sq_nonneg z.im]

theorem reflectPoly (p : ℂ[X]) (z : ℂ) :
    ∃ q : ℂ[X], (∀ x : ℝ, ‖q.eval (x : ℂ)‖ = ‖p.eval (x : ℂ)‖) ∧
      ‖p.eval (z.re : ℂ)‖ ≤ ‖q.eval z‖ := by
  by_cases hp : p.natDegree = 0
  · refine ⟨p, fun _ => rfl, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hp, eval_C, eval_C]
  obtain ⟨w, hw⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp))
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hw
  have hr' : r ≠ 0 := by intro h; simp [h] at hr; simp [hr] at hp
  have hlt : r.natDegree < p.natDegree := by
    rw [hr, natDegree_mul (X_sub_C_ne_zero w) hr', natDegree_X_sub_C]
    omega
  obtain ⟨q, hq, hq'⟩ := reflectPoly r z
  obtain ⟨v, hv, hv'⟩ := reflectRoot z w
  refine ⟨(X - C v) * q, ?_, ?_⟩
  · intro x
    simp only [hr, eval_mul, eval_sub, eval_X, eval_C, norm_mul, hv, hq]
  · simp only [hr, eval_mul, eval_sub, eval_X, eval_C, norm_mul]
    exact mul_le_mul hv' hq' (norm_nonneg _) (norm_nonneg _)
termination_by p.natDegree

theorem upperPoly (p : ℝ[X]) (z : ℂ) :
    ∃ q : ℂ[X], (∀ x : ℝ, ‖q.eval (x : ℂ)‖ = |p.eval x|) ∧
      |p.eval z.re| ≤ ‖q.eval z‖ := by
  obtain ⟨q, hq, ht⟩ := reflectPoly (p.map Complex.ofRealHom) z
  have he (x : ℝ) : ‖eval (x : ℂ) (p.map Complex.ofRealHom)‖ = |p.eval x| := by
    change ‖eval (Complex.ofRealHom x) (p.map Complex.ofRealHom)‖ = _
    rw [eval_map, eval₂_at_apply]
    exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  exact ⟨q, fun x => (hq x).trans (he x), (he z.re).symm.le.trans ht⟩

variable {μ ν : Law} {L : Form}

theorem Represents.complex_eq (h : Represents μ L) (k : Represents ν L) (q : ℂ[X]) :
    Integrable (fun x : ℝ => q.eval (x : ℂ)) μ ∧
    Integrable (fun x : ℝ => q.eval (x : ℂ)) ν ∧
    (∫ x : ℝ, q.eval (x : ℂ) ∂μ) = ∫ x : ℝ, q.eval (x : ℂ) ∂ν := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    refine ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, ?_⟩
    rw [integral_add hp.1 hq.1, integral_add hp.2.1 hq.2.1, hp.2.2, hq.2.2]
  | monomial n a =>
    have h₁ := h (X^n)
    have h₂ := k (X^n)
    simp only [eval_pow, eval_X] at h₁ h₂
    simp_rw [eval_monomial, ← Complex.ofReal_pow]
    refine ⟨(h₁.1.ofReal (𝕜 := ℂ)).const_mul a, (h₂.1.ofReal (𝕜 := ℂ)).const_mul a, ?_⟩
    rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, h₁.2, h₂.2]

theorem Represents.int_sq (h : Represents μ L) (p : ℝ[X]) :
    Integrable (fun x => p.eval x ^ 2) μ ∧ (∫ x, p.eval x ^ 2 ∂μ) = L (p^2) := by
  have he := h (p^2)
  simp only [eval_pow] at he
  exact he

theorem Represents.nonneg_square (h : Represents μ L) (p : ℝ[X]) : 0 ≤ L (p^2) := by
  rw [← (h.int_sq p).2]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem Represents.abs_bound [IsProbabilityMeasure μ] (h : Represents μ L) (p : ℝ[X]) :
    (∫ x, |p.eval x| ∂μ) ≤ Real.sqrt (L (p^2)) := by
  apply Real.le_sqrt_of_sq_le
  let c := ∫ x, |p.eval x| ∂μ
  have hn : 0 ≤ ∫ x, p.eval x ^ 2 - (2 * c) * |p.eval x| + c^2 ∂μ :=
    integral_nonneg (fun x => by
      change 0 ≤ p.eval x ^ 2 - 2 * c * |p.eval x| + c^2
      nlinarith [sq_nonneg (|p.eval x| - c), sq_abs (p.eval x)])
  have hi := ((h p).1.abs).const_mul (2 * c)
  rw [integral_add ((h.int_sq p).1.sub' hi) (integrable_const _),
    integral_sub (h.int_sq p).1 hi, integral_const_mul, (h.int_sq p).2, integral_const,
    measureReal_univ_eq_one, one_smul] at hn
  change 0 ≤ L (p^2) - 2 * c * c + c^2 at hn
  change c^2 ≤ L (p^2)
  nlinarith

theorem transform_bound [IsProbabilityMeasure μ] (h : Represents μ L) (p : ℝ[X])
    (q : ℂ[X]) (hq : ∀ x : ℝ, ‖q.eval (x : ℂ)‖ = |p.eval x|) (z : ℂ) (hz : Away μ z) :
    ‖q.eval z * transform μ 1 z + ∫ x : ℝ, eval (x : ℂ) (q /ₘ (X - C z)) ∂μ‖ ≤
      Real.sqrt (L (p^2)) := by
  let r := q /ₘ (X - C z)
  have hi : Integrable (fun x => q.eval z * ((1 : CTest) x * resolvent z x)) μ :=
    (resolvent_int hz 1).const_mul _
  have hr := (h.complex_eq h r).1
  unfold transform
  rw [← integral_const_mul, ← integral_add hi hr]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi.add hr).norm (h p).1.abs ?_).trans (h.abs_bound p))
  filter_upwards [hz] with x hx
  have hne : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx)
  have he := modByMonic_add_div q (monic_X_sub_C z)
  rw [modByMonic_X_sub_C_eq_C_eval] at he
  have he' := congrArg (eval (x : ℂ)) he
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at he'
  have heq : q.eval z * (1 * resolvent z x) + r.eval (x : ℂ) =
      q.eval (x : ℂ) * resolvent z x := by
    rw [← he']
    change _ + r.eval (x : ℂ) = (_ + _ * r.eval (x : ℂ)) * _
    unfold resolvent
    field_simp
  change ‖q.eval z * (1 * resolvent z x) + r.eval (x : ℂ)‖ ≤ |p.eval x|
  rw [heq, norm_mul, hq]
  exact mul_le_of_le_one_right (abs_nonneg _) (resolvent_bound hx)

theorem real_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Represents μ L) (k : Represents ν L) (hne : μ ≠ ν) :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ U, ∀ p : ℝ[X], p.eval t ^ 2 ≤ C * L (p^2) := by
  obtain ⟨z, hz, hz'⟩ := line_separates hne
  let w (t : ℝ) : ℂ := z + ↑(t - z.re)
  have he : w z.re = z := by simp [w]
  have hw (m : Law) (t : ℝ) : Away m (w t) := by
    refine Eventually.of_forall (fun x => le_trans ?_ (Complex.abs_im_le_norm _))
    simp [w, hz]
  have hc (m : Law) [IsProbabilityMeasure m] :
      Continuous (fun t => transform m 1 (w t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact transform_tendsto 1 (hw m t) (fun n => hw m (u n))
      ((show Continuous w by unfold w; fun_prop).continuousAt.tendsto.comp hu)
  let d (t : ℝ) := ‖transform μ 1 (w t) - transform ν 1 (w t)‖
  have hd : Continuous d := (hc μ |>.sub (hc ν)).norm
  let δ := d z.re / 2
  have hpos : 0 < d z.re := by
    unfold d
    rw [he]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hz')
  have hδ : 0 < δ := half_pos hpos
  refine ⟨{t | δ < d t}, isOpen_lt continuous_const hd, ⟨z.re, half_lt_self hpos⟩,
    (2 / δ)^2, by positivity, ?_⟩
  intro t ht p
  obtain ⟨q, hq, hq'⟩ := upperPoly p (w t)
  have hr : (w t).re = t := by simp [w]
  rw [hr] at hq'
  have eq := (h.complex_eq k (q /ₘ (X - C (w t)))).2.2
  have hb : ‖q.eval (w t)‖ * d t ≤ 2 * Real.sqrt (L (p^2)) := by
    unfold d
    rw [← norm_mul, mul_sub, two_mul]
    have hu := transform_bound h p q hq (w t) (hw μ t)
    have hv := transform_bound k p q hq (w t) (hw ν t)
    rw [eq] at hu
    have hh := (norm_sub_le _ _).trans (add_le_add hu hv)
    rw [add_sub_add_right_eq_sub] at hh
    exact hh
  have hl : |p.eval t| ≤ 2 / δ * Real.sqrt (L (p^2)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact (mul_le_mul hq' (show δ < d t from ht).le hδ.le (norm_nonneg _)).trans hb
  have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (h.nonneg_square p)] at hh

/-- V bode bez atómu v intervale ohraničených vyhodnotení je násobenie výrazom X − t zdola
ohraničené. -/
theorem pivot [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Represents μ L) (k : Represents ν L) (hne : μ ≠ ν) :
    ∃ t C B : ℝ, 0 < C ∧ 0 < B ∧
      (∀ p : ℝ[X], p.eval t ^ 2 ≤ C * L (p^2)) ∧
      (∀ p : ℝ[X], L (p^2) ≤ B * L ((shift t * p)^2)) := by
  obtain ⟨U, hu, hne', A, ha, hA⟩ := real_bound h k hne
  have hc : {x : ℝ | 0 < μ {x}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ U, μ {t} = 0 := by
    by_contra! h'
    have hsub : U ⊆ {x : ℝ | 0 < μ {x}} := fun x hx => pos_iff_ne_zero.mpr (h' x hx)
    exact (hu.measure_pos volume hne').ne' (measure_mono_null hsub (hc.measure_zero volume))
  obtain ⟨V, hV, hv, hv'⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {t} (ENNReal.ofReal (1 / (2 * A)))
    (by rw [ht']; positivity)
  have hvA : μ.real V * (2 * A) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * A)).mp (ENNReal.toReal_lt_of_lt_ofReal hv')
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp
    ((hu.inter hv).mem_nhds (show t ∈ U ∩ V from ⟨ht, hV (mem_singleton _)⟩))
  refine ⟨t, A, 2 / d^2, ha, by positivity, hA t ht, fun p => ?_⟩
  let c := d^2 * A * L (p^2)
  have hn := h.nonneg_square p
  have hi : Integrable (V.indicator (fun _ => c)) μ := (integrable_const c).indicator hv.measurableSet
  have hb : (∫ x, d^2 * (p.eval x)^2 ∂μ) ≤
      ∫ x, V.indicator (fun _ => c) x + (eval x (shift t * p))^2 ∂μ := by
    refine integral_mono ((h.int_sq p).1.const_mul _) (hi.add (h.int_sq _).1) ?_
    intro x
    change d^2 * (p.eval x)^2 ≤ V.indicator (fun _ => c) x + (eval x (shift t * p))^2
    rw [eval_mul, shift_eval, mul_pow]
    by_cases hx : x ∈ Metric.ball t d
    · obtain ⟨hu', hv''⟩ := hball hx
      rw [indicator_of_mem hv'']
      exact le_add_of_le_of_nonneg (by
        unfold c
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hA x hu' p) (sq_nonneg _)) (by positivity)
    · rw [Metric.mem_ball, Real.dist_eq, not_lt] at hx
      have hh := pow_le_pow_left₀ hd.le hx 2
      rw [sq_abs] at hh
      exact le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => by unfold c; positivity) _)
        (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  rw [integral_const_mul, integral_add hi (h.int_sq _).1, (h.int_sq p).2,
    (h.int_sq _).2, integral_indicator_const c hv.measurableSet, smul_eq_mul] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < d^2)]
  unfold c at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_right hvA.le (show 0 ≤ d^2 * L (p^2) by positivity)]

end
end LognormalSimplex.Moment
