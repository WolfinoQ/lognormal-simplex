import LognormalSimplex.Separation

/-! Bounded perturbations and the limit that a common refinement would force. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open LognormalSimplex.Refinement
variable {D : Set ℝ} {L : Form} {t b c m : ℝ} {p q : ℕ → ℝ[X]}

namespace InverseLaw

variable (A : InverseLaw D L t b)

theorem weighted_integrable (f : Test) (p : ℝ[X]) :
    Integrable (fun x => f x * p.eval x) A.law :=
  (A.represented p).1.bdd_mul f.continuous.aestronglyMeasurable ⟨_, f.norm_coe_le_norm⟩

def twist (f : Test) : Form where
  toFun p := ∫ x, f x * p.eval x ∂A.law
  map_add' := by
    intro p q
    simp only [eval_add, mul_add]
    exact integral_add (A.weighted_integrable f p) (A.weighted_integrable f q)
  map_smul' := by
    intro c p
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem twist_apply (f : Test) (p : ℝ[X]) :
    A.twist f p = ∫ x, f x * p.eval x ∂A.law := rfl

theorem twist_linear (f g : Test) (a d : ℝ) (p : ℝ[X]) :
    A.twist (a • f + d • g) p = a * A.twist f p + d * A.twist g p := by
  simp only [twist_apply, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
    smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((A.weighted_integrable f p).const_mul a)
    ((A.weighted_integrable g p).const_mul d), integral_const_mul, integral_const_mul]

theorem twist_neg (f : Test) (p : ℝ[X]) : A.twist (-f) p = -(A.twist f p) := by
  simp only [twist_apply, BoundedContinuousFunction.neg_apply, neg_mul, integral_neg]

def perturbed (K : ℝ) (f : Test) : Law := tilt A.law (fun x => K + f x)

theorem split {K : ℝ} {f : Test} (h : ‖f‖ ≤ K) :
    A.perturbed K f + A.perturbed K (-f) = ENNReal.ofReal (2 * K) • A.law := by
  have hb (x : ℝ) : |f x| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm x).trans h
  simpa only [perturbed, BoundedContinuousFunction.neg_apply, sub_eq_add_neg] using
    tilt_pair A.law f.continuous.measurable hb

theorem perturbed_on (K : ℝ) (f : Test) : ∀ᵐ x ∂A.perturbed K f, x ∈ D :=
  A.onDomain.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem perturbed_le {K : ℝ} {f : Test} (h : ‖f‖ ≤ K) :
    A.perturbed K f ≤ ENNReal.ofReal (2 * K) • A.law := by
  rw [← A.split h]
  exact Measure.le_add_right le_rfl

theorem perturbed_int {K : ℝ} {f : Test} (h : ‖f‖ ≤ K) (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (A.perturbed K f) :=
  ((A.represented p).1.smul_measure ENNReal.ofReal_ne_top).mono_measure (A.perturbed_le h)

theorem perturbed_eval {K : ℝ} {f : Test} (h : ‖f‖ ≤ K) (p : ℝ[X]) :
    (∫ x, p.eval x ∂A.perturbed K f) = K * L p + A.twist f p := by
  have hn (x : ℝ) : 0 ≤ K + f x := by
    have := (f.norm_coe_le_norm x).trans h
    rw [Real.norm_eq_abs] at this
    linarith [neg_le_abs (f x)]
  rw [perturbed, tilt_integral _ (measurable_const.add f.continuous.measurable) hn]
  simp_rw [add_mul]
  rw [integral_add ((A.represented p).1.const_mul K) (A.weighted_integrable f p),
    integral_const_mul, (A.represented p).2]
  rfl

end InverseLaw

theorem Valid.scale {μ : Law} (h : Valid D L μ) (r : ℝ) :
    Valid D L (ENNReal.ofReal r • μ) := by
  haveI := h.1
  have hi : IsFiniteMeasure (ENNReal.ofReal r • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨hi, ?_, fun p => ⟨(h.2.2 p).1.smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
  · rw [ae_iff, Measure.smul_apply, smul_eq_mul, ae_iff.mp h.2.1, mul_zero]
  · rw [integral_smul_measure, (h.2.2 p).2, smul_eq_mul, measureReal_def (_ • μ), Measure.smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, measureReal_def, mul_assoc]

variable (M : InverseLaw D L t m) (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    {f g h : Test}

def Balanced (M : InverseLaw D L t m) (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (f g h : Test) : Prop :=
  ∀ r : ℝ[X], M.twist f r + A.twist g r + B.twist h r = 0

theorem Balanced.valid {K : ℝ} (hb : Balanced M A B f g h)
    (hf : ‖f‖ ≤ K) (hg : ‖g‖ ≤ K) (hh : ‖h‖ ≤ K) :
    Valid D L (M.perturbed K f + (A.perturbed K g + B.perturbed K h)) := by
  let μ := M.perturbed K f + (A.perturbed K g + B.perturbed K h)
  have he (r : ℝ[X]) : Integrable (fun x => r.eval x) μ ∧ (∫ x, r.eval x ∂μ) = (3 * K) * L r := by
    have i := M.perturbed_int hf r
    have j := A.perturbed_int hg r
    have k := B.perturbed_int hh r
    refine ⟨i.add_measure (j.add_measure k), ?_⟩
    unfold μ
    rw [integral_add_measure i (j.add_measure k), integral_add_measure j k,
      M.perturbed_eval hf, A.perturbed_eval hg, B.perturbed_eval hh]
    linarith only [hb r]
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by simpa using (he 1).1
  have hμ : μ.real univ = 3 * K := by
    simpa only [eval_one, integral_const, smul_eq_mul, mul_one, M.unit] using (he 1).2
  exact ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi,
    ae_add_measure_iff.mpr ⟨M.perturbed_on _ _, ae_add_measure_iff.mpr
      ⟨A.perturbed_on _ _, B.perturbed_on _ _⟩⟩, fun r =>
        ⟨(he r).1, (he r).2.trans (congrArg (· * L r) hμ.symm)⟩⟩

theorem Balanced.neg (hb : Balanced M A B f g h) : Balanced M A B (-f) (-g) (-h) := by
  intro r
  rw [M.twist_neg, A.twist_neg, B.twist_neg]
  linarith only [hb r]

/-- A common refinement would force the central perturbation to vanish on the test sequence in the
limit. -/
theorem forced_limit (T : InverseLaw D L t ((b + c) / 2))
    (hr : Refines (Valid D L)) (hb : Balanced T A B f g h)
    (hp : Approximates L t b p) (hq : Approximates L t c q)
    (hm : Approximates L t ((b + c) / 2) (fun n => average (p n) (q n))) :
    Tendsto (fun n => T.twist f (contrast t p q n)) atTop (𝓝 0) := by
  let K := ‖f‖ + ‖g‖ + ‖h‖
  have hf : ‖f‖ ≤ K := by unfold K; linarith [norm_nonneg g, norm_nonneg h]
  have hg : ‖g‖ ≤ K := by unfold K; linarith [norm_nonneg f, norm_nonneg h]
  have hh : ‖h‖ ≤ K := by unfold K; linarith [norm_nonneg f, norm_nonneg g]
  let r := ENNReal.ofReal (2 * K)
  let a := T.perturbed K f
  let d := A.perturbed K g + B.perturbed K h
  let u := a + d
  let v := T.perturbed K (-f) + (A.perturbed K (-g) + B.perturbed K (-h))
  have hu : Valid D L u := Balanced.valid T A B hb hf hg hh
  have hv : Valid D L v := Balanced.valid T A B (Balanced.neg T A B hb)
    (by simpa) (by simpa) (by simpa)
  have he : r • T.law + r • (A.law + B.law) = u + v := by
    unfold u v a d r
    rw [smul_add, ← T.split hf, ← A.split hg, ← B.split hh,
      add_add_add_comm (A.perturbed K g), add_add_add_comm (T.perturbed K f)]
  have hd : d ≤ r • (A.law + B.law) := by
    rw [smul_add]
    exact add_le_add (A.perturbed_le hg) (B.perturbed_le hh)
  obtain ⟨F, hF, hG⟩ := local_tests A B T hp hq hm
  have ht := (difference_limit A B hp hq).2
  have hl := refinement_limit hr (T.valid.scale (2 * K)) ((A.valid.add B.valid).scale (2 * K))
    hu hv he (T.perturbed_le hf) hd rfl ht (hF.scale _) (hG.scale _)
  have hx := hl.sub (ht.const_mul K)
  rw [mul_zero, sub_zero] at hx
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [T.perturbed_eval hf, add_sub_cancel_left]

end
end LognormalSimplex.Moment
