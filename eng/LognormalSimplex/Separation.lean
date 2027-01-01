import LognormalSimplex.Approximation

/-! A continuous test function isolates the polynomial difference on the central measure. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open LognormalSimplex.Refinement

def Vanishes (μ : Law) (F : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, Integrable (F n) μ) ∧ Tendsto (fun n => ∫ x, |F n x| ∂μ) atTop (𝓝 0)

variable {D : Set ℝ} {μ ν : Law} {L : Form} {t b c : ℝ} {p q : ℕ → ℝ[X]}
  {F G : ℕ → ℝ → ℝ}

theorem Vanishes.mono (h : Vanishes μ F) (hle : ν ≤ μ) : Vanishes ν F := by
  refine ⟨fun n => (h.1 n).mono_measure hle, squeeze_zero
    (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => ?_) h.2⟩
  exact integral_mono_measure hle (Eventually.of_forall fun _ => abs_nonneg _) (h.1 n).abs

theorem Vanishes.add (h : Vanishes μ F) (k : Vanishes ν F) : Vanishes (μ + ν) F := by
  refine ⟨fun n => (h.1 n).add_measure (k.1 n), ?_⟩
  simp_rw [fun n => integral_add_measure (h.1 n).abs (k.1 n).abs]
  simpa only [add_zero] using h.2.add k.2

theorem Vanishes.scale (h : Vanishes μ F) (r : ℝ) :
    Vanishes (ENNReal.ofReal r • μ) F := by
  refine ⟨fun n => (h.1 n).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  simp_rw [integral_smul_measure, smul_eq_mul]
  simpa only [mul_zero] using h.2.const_mul (ENNReal.ofReal r).toReal

theorem Vanishes.tendsto (h : Vanishes μ F) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero, Real.norm_eq_abs] using
    (squeeze_zero (fun n => abs_nonneg (∫ x, F n x ∂μ))
      (fun _ => abs_integral_le_integral_abs) h.2)

theorem Vanishes.bound (h : Vanishes μ F) (hc : ∀ n, Continuous (G n))
    (hb : ∀ n x, |G n x| ≤ 2 * |F n x|) : Vanishes μ G := by
  have hi (n) : Integrable (G n) μ := ((h.1 n).abs.const_mul 2).mono'
    (hc n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hb n x)
  refine ⟨hi, squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (g := fun n => 2 * ∫ x, |F n x| ∂μ) (fun n => ?_) ?_⟩
  · dsimp only
    rw [← integral_const_mul]
    exact integral_mono (hi n).abs ((h.1 n).abs.const_mul _) (hb n)
  · simpa using h.2.const_mul 2

theorem Vanishes.localize (h : Vanishes μ (fun n x => G n x - F n x)) (k : Vanishes ν F)
    (hi : ∀ n, Integrable (G n) μ) :
    Tendsto (fun n => (∫ x, G n x ∂μ) - ∫ x, F n x ∂(μ + ν)) atTop (𝓝 0) := by
  have ht := h.tendsto.sub k.tendsto
  rw [sub_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have hi' : Integrable (F n) μ := by
    have hh := (hi n).sub (h.1 n)
    convert hh using 1
    ext x
    simp
  dsimp only
  rw [integral_sub (hi n) hi', integral_add_measure hi' (k.1 n)]
  ring

theorem refinement_limit {M N u v a d : Law} (hr : Refines (Valid D L))
    (hM : Valid D L M) (hN : Valid D L N) (hu : Valid D L u) (hv : Valid D L v)
    (he : M + N = u + v) (ha : a ≤ M) (hd : d ≤ N) (had : a + d = u)
    (hp : Tendsto (fun n => L (p n)) atTop (𝓝 0))
    (h : Vanishes M (fun n x => (p n).eval x - F n x)) (k : Vanishes N F) :
    Tendsto (fun n => ∫ x, (p n).eval x ∂a) atTop (𝓝 0) := by
  obtain ⟨r, s, f, g, hr', _, _, _, hrs, hfg, hrf, _⟩ := hr M N u v hM hN hu hv he
  have h₁ : r ≤ M := hrs ▸ Measure.le_add_right (le_refl r)
  have h₂ : f ≤ N := hfg ▸ Measure.le_add_right (le_refl f)
  have ha' := (h.mono ha).localize (G := fun n x => eval x (p n)) (k.mono hd)
    (fun n => (hM.2.2 _).1.mono_measure ha)
  have hr'' := (h.mono h₁).localize (G := fun n x => eval x (p n)) (k.mono h₂)
    (fun n => (hr'.2.2 _).1)
  rw [had] at ha'
  rw [hrf] at hr''
  have ht := (ha'.sub hr'').add (hp.const_mul (r.real univ))
  rw [mul_zero, sub_zero, add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [(hr'.2.2 _).2]
  ring

def soft (x y : ℝ) : ℝ := max (x - 2*|y|) 0 - max (-x - 2*|y|) 0

theorem soft_bounds (x y : ℝ) :
    |x - soft x y| ≤ 2*|y| ∧ |soft x y| ≤ |x + 2 * y| ∧ |soft x y| ≤ |x - 2 * y| := by
  have hh : |x - soft x y| ≤ 2*|y| ∧ |soft x y| ≤ max (|x|-2*|y|) 0 := by
    unfold soft
    by_cases h : 0 ≤ x
    · rw [max_eq_right (by linarith [abs_nonneg y] : -x - 2*|y| ≤ 0), sub_zero,
        abs_of_nonneg h, abs_of_nonneg (le_max_right _ (0 : ℝ))]
      exact ⟨abs_le.mpr ⟨by
          rw [max_def]
          split <;> linarith [abs_nonneg y], by linarith [le_max_left (x - 2*|y|) 0]⟩, le_rfl⟩
    · rw [max_eq_right (by linarith [abs_nonneg y] : x - 2*|y| ≤ 0), zero_sub,
        abs_neg, abs_of_nonpos (not_le.mp h).le, abs_of_nonneg (le_max_right _ (0 : ℝ))]
      exact ⟨abs_le.mpr ⟨by linarith [le_max_left (-x - 2*|y|) 0], by
          rw [max_def]
          split <;> linarith [abs_nonneg y]⟩, le_rfl⟩
  have h₁ := abs_sub (x + 2 * y) (2 * y)
  have h₂ := abs_add_le (x - 2 * y) (2 * y)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₁
  rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
  exact ⟨hh.1, hh.2.trans (max_le (by linarith) (abs_nonneg _)),
    hh.2.trans (max_le (by linarith) (abs_nonneg _))⟩

def contrast (t : ℝ) (p q : ℕ → ℝ[X]) (n : ℕ) := shift t * (p n - q n)

/-- Keep the polynomial difference on the middle law and suppress it on the other two in L¹. -/
theorem local_tests (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (M : InverseLaw D L t ((b + c) / 2))
    (hp : Approximates L t b p) (hq : Approximates L t c q)
    (hm : Approximates L t ((b + c) / 2) (fun n => average (p n) (q n))) :
    ∃ F : ℕ → ℝ → ℝ,
      Vanishes M.law (fun n x => eval x (contrast t p q n) - F n x) ∧
      Vanishes (A.law + B.law) F := by
  let v (p : ℕ → ℝ[X]) (n : ℕ) (x : ℝ) := eval x (defect t (p n))
  let r (n : ℕ) := average (p n) (q n)
  let H (n : ℕ) (x : ℝ) := eval x (contrast t p q n)
  let F (n : ℕ) (x : ℝ) := soft (H n x) (v r n x)
  have hc (n : ℕ) : Continuous (F n) := by
    have hh : Continuous (H n) := (contrast t p q n).continuous
    have hv : Continuous (v r n) := (defect t (r n)).continuous
    unfold F soft
    fun_prop
  have small {u : ℝ} (a : InverseLaw D L t u) {k : ℕ → ℝ[X]} (h : Approximates L t u k) :
      Vanishes a.law (v k) := ⟨fun n => (a.represented _).1, a.defect_small h⟩
  refine ⟨F, (small M hm).bound (fun n => (contrast t p q n).continuous.sub (hc n)) ?_,
    Vanishes.add ((small A hp).bound hc ?_) ((small B hq).bound hc ?_)⟩
  · intro n x
    exact (soft_bounds (H n x) (v r n x)).1
  · intro n x
    have he : H n x + 2 * v r n x = 2 * v p n x := by
      simp only [H, v, contrast, r, defect_eval, average, eval_mul, eval_sub, eval_X, eval_C,
        eval_add, eval_smul, smul_eq_mul]
      ring
    refine (soft_bounds (H n x) (v r n x)).2.1.trans ?_
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · intro n x
    have he : H n x - 2 * v r n x = -2 * v q n x := by
      simp only [H, v, contrast, r, defect_eval, average, eval_mul, eval_sub, eval_X, eval_C,
        eval_add, eval_smul, smul_eq_mul]
      ring
    refine (soft_bounds (H n x) (v r n x)).2.2.trans ?_
    rw [he, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem difference_limit (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (hp : Approximates L t b p) (hq : Approximates L t c q) :
    Tendsto (fun n => L (p n - q n)) atTop (𝓝 (b - c)) ∧
    Tendsto (fun n => L (contrast t p q n)) atTop (𝓝 0) := by
  constructor
  · simp_rw [map_sub]
    exact (A.mean_limit hp).sub (B.mean_limit hq)
  · simp_rw [contrast, mul_sub, map_sub]
    simpa only [sub_self] using (A.shifted_mean_limit hp).sub (B.shifted_mean_limit hq)

theorem difference_bound (A : InverseLaw D L t b) (B : InverseLaw D L t c)
    (hp : Approximates L t b p) (hq : Approximates L t c q) (n : ℕ) :
    L ((p n - q n)^2) ≤ 4 * (2 + height L t b + height L t c) := by
  have he : (p n - q n)^2 + (p n + q n)^2 = C 2 * (p n ^ 2 + q n ^ 2) := by
    rw [map_ofNat]
    ring
  have hh := congrArg L he
  rw [map_add, C_mul', map_smul, smul_eq_mul, map_add] at hh
  linarith only [hh, A.second_bound hp n, B.second_bound hq n,
    A.represented.nonneg_square (p n + q n)]

end
end LognormalSimplex.Moment
