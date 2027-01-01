import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Pozitívne rozšírenie funkcionálu a existencia miery s predpísanými momentmi. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

open CompactlySupported BoundedContinuousFunction

theorem extendPositive {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : ι → E →ₗ[ℝ] ℝ) (B : ι → F →ₗ[ℝ] ℝ)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ p, (∀ x, 0 ≤ A x p) → 0 ≤ L p)
    (hd : ∀ f, ∃ p, ∀ x, 0 ≤ A x p + B x f) :
    ∃ G : F →ₗ[ℝ] ℝ, ∀ p f, (∀ x, 0 ≤ A x p + B x f) → 0 ≤ L p + G f := by
  let S : ConvexCone ℝ (E × F) :=
    { carrier := {u | ∀ x, 0 ≤ A x u.1 + B x u.2}
      smul_mem' := by
        intro c hc u hu x
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, ← mul_add]
        exact mul_nonneg hc.le (hu x)
      add_mem' := by
        intro u hu v hv x
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        linarith only [hu x, hv x] }
  let P := (L.comp (LinearMap.fst ℝ E F)).toPMap (LinearMap.ker (LinearMap.snd ℝ E F))
  have hP : ∀ y : P.domain, (y : E × F) ∈ S → 0 ≤ P y := by
    rintro ⟨⟨p, f⟩, hf⟩ h
    change f = 0 at hf
    subst f
    apply hL p
    intro x
    simpa using h x
  have hd' : ∀ u : E × F, ∃ y : P.domain, (y : E × F) + u ∈ S := by
    rintro ⟨q, f⟩
    obtain ⟨p, hp⟩ := hd f
    refine ⟨⟨(p - q, 0), rfl⟩, ?_⟩
    intro x
    simpa using hp x
  obtain ⟨g, hg, hp⟩ := riesz_extension S P hP hd'
  refine ⟨g.comp (LinearMap.inr ℝ E F), fun p f h => ?_⟩
  have he : g (p, 0) = L p := hg ⟨(p, 0), rfl⟩
  change 0 ≤ L p + g (0, f)
  rw [← he, ← map_add]
  simpa using hp (p, f) h

abbrev Test := ℝ →ᵇ ℝ
abbrev Law := Measure ℝ
abbrev Prob := ProbabilityMeasure ℝ

def point (x : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := eval x
  map_add' _ _ := eval_add
  map_smul' c p := eval_smul c p x

def sample (x : ℝ) : Test →ₗ[ℝ] ℝ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Compatible (D : Set ℝ) (L : ℝ[X] →ₗ[ℝ] ℝ) (G : Test →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : ℝ[X], ∀ f : Test, (∀ x ∈ D, 0 ≤ p.eval x + f x) → 0 ≤ L p + G f

theorem extendPoly {D : Set ℝ} (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ p : ℝ[X], (∀ x ∈ D, 0 ≤ p.eval x) → 0 ≤ L p) :
    ∃ G, Compatible D L G := by
  obtain ⟨G, hG⟩ := extendPositive (fun x : D => point x) (fun x : D => sample x) L
    (fun p h => hL p fun x hx => h ⟨x, hx⟩) (by
      intro f
      refine ⟨C ‖f‖, fun x => ?_⟩
      change 0 ≤ eval x.val (C ‖f‖) + f x
      rw [eval_C]
      linarith [neg_le_abs (f x), show |f x| ≤ ‖f‖ by simpa using f.norm_coe_le_norm x])
  exact ⟨G, fun p f h => hG p f (fun x => h x x.property)⟩

def bounded : C_c(ℝ, ℝ) →ₗ[ℝ] Test where
  toFun f := (BoundedContinuousFunction.mkOfBound f.toContinuousMap
    (2 * (f.hasCompactSupport.exists_bound_of_continuous f.1.continuous).choose) (by
      intro x y
      have h := (f.hasCompactSupport.exists_bound_of_continuous f.1.continuous).choose_spec
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (h x) (h y))))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Integrál funkcie v získame pomocou funkcií max (v − εw) 0 s kompaktným nosičom. -/
theorem realizeNonneg (μ : Law) [IsFiniteMeasureOnCompacts μ] (v w : ℝ → ℝ)
    (hv : Continuous v) (hw : Continuous w) (h : ∀ x, 0 ≤ v x)
    (hb : ∀ x, (1 + x^2) * v x ≤ w x) (a b : ℝ)
    (upper : ∀ f : C_c(ℝ, ℝ), (∀ x, f x ≤ v x) → (∫ x, f x ∂μ) ≤ a)
    (lower : ∀ (f : C_c(ℝ, ℝ)) (ε : ℝ), (∀ x, v x - ε * w x ≤ f x) →
      a - ε * b ≤ ∫ x, f x ∂μ) :
    Integrable v μ ∧ ∫ x, v x ∂μ = a := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g (n : ℕ) : C_c(ℝ, ℝ) :=
    ⟨⟨fun x => max (v x - e n * w x) 0, (hv.sub (continuous_const.mul hw)).max continuous_const⟩,
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) (by
          intro x hx
          by_contra hn
          have hsq : (n : ℝ) + 1 ≤ 1 + x^2 := by
            simp only [mem_Icc, not_and] at hn
            by_cases h₁ : -((n : ℝ) + 1) ≤ x
            · nlinarith [hn h₁, sq_nonneg (x - 1)]
            · nlinarith [sq_nonneg (x + 1)]
          apply hx
          change max (v x - e n * w x) 0 = 0
          apply max_eq_right
          rw [sub_nonpos, show e n = 1 / ((n : ℝ) + 1) from rfl, one_div, inv_mul_eq_div]
          apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hsq (h x)).trans (hb x))⟩
  have hi (n : ℕ) : Integrable (fun x => g n x) μ :=
    (g n).1.continuous.integrable_of_hasCompactSupport (g n).hasCompactSupport
  have hg (n : ℕ) (x : ℝ) : g n x ≤ v x := by
    have hw' : 0 ≤ w x := le_trans (mul_nonneg (by positivity) (h x)) (hb x)
    exact max_le (sub_le_self _ (mul_nonneg (he n).le hw')) (h x)
  have ht (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 (v x)) := by
    have ht' := (tendsto_const_nhds (x := v x) |>.sub (he'.mul_const (w x))).max
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa only [zero_mul, sub_zero, max_eq_left (h x)] using ht'
  have hv' : Integrable v μ := by
    refine ⟨hv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall h)).mpr ?_⟩
    let F (n : ℕ) (x : ℝ) := ENNReal.ofReal (g n x)
    have hlim (x : ℝ) : liminf (fun n => F n x) atTop = ENNReal.ofReal (v x) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x)).liminf_eq
    simp_rw [← hlim]
    refine lt_of_le_of_lt (lintegral_liminf_le (f := F)
      (fun n => (g n).1.continuous.measurable.ennreal_ofReal)) ?_
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := a))
    refine liminf_le_of_frequently_le ?_
    apply Frequently.of_forall
    intro n
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun x => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (upper _ (hg n))
  refine ⟨hv', le_antisymm ?_ ?_⟩
  · have t := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => g n x) v (fun n => (hi n).aestronglyMeasurable) hv'
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g n x from le_max_right _ _)]
        exact hg n x) (Eventually.of_forall ht)
    exact le_of_tendsto t (Eventually.of_forall fun n => upper _ (hg n))
  · have t := (tendsto_const_nhds (x := a)).sub (he'.mul_const b)
    rw [zero_mul, sub_zero] at t
    exact le_of_tendsto t (Eventually.of_forall fun n =>
      (lower (g n) (e n) (fun _ => le_max_left _ _)).trans (integral_mono (hi n) hv' (hg n)))

theorem realize {D : Set ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ} {G : Test →ₗ[ℝ] ℝ}
    (h : Compatible D L G) :
    ∃ μ : Law, IsFiniteMeasure μ ∧
      (∀ p : ℝ[X], Integrable (fun x => p.eval x) μ ∧ (∫ x, p.eval x ∂μ) = L p) ∧
      (∀ f : Test, (∫ x, f x ∂μ) = G f) ∧
      (D = Ici 0 → ∀ᵐ x ∂μ, 0 ≤ x) := by
  let Λ := PositiveLinearMap.mk₀ (G.comp bounded) (by
    intro f hf
    have e := h 0 (bounded f) (by
      intro x _
      rw [eval_zero, zero_add]
      exact hf x)
    simpa using e)
  let μ := RealRMK.rieszMeasure Λ
  haveI : μ.Regular := by unfold μ RealRMK.rieszMeasure; infer_instance
  have he (f : C_c(ℝ, ℝ)) : (∫ x, f x ∂μ) = G (bounded f) := RealRMK.integral_rieszMeasure Λ f
  have hp (p : ℝ[X]) (f : Test) (hn : ∀ x, 0 ≤ p.eval x + f x) :
      Integrable (fun x => p.eval x + f x) μ ∧
      (∫ x, p.eval x + f x ∂μ) = L p + G f := by
    let q : ℝ[X] := (1 + X^2) * (1 + p^2 + Polynomial.C ‖f‖)
    refine realizeNonneg μ _ (fun x => q.eval x) (p.continuous.add f.continuous)
      q.continuous hn ?_ _ (L q) ?_ ?_
    · intro x
      simp only [q, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_C]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at this
      nlinarith [le_abs_self (f x), sq_nonneg (p.eval x - 1)]
    · intro g hg
      rw [he]
      have hh := h p (f - bounded g) (fun x _ => by
        change 0 ≤ p.eval x + (f x - g x)
        linarith only [hg x])
      rw [map_sub] at hh
      linarith
    · intro g ε hg
      rw [he]
      have hh := h (ε • q - p) (bounded g - f) (fun x _ => by
        change 0 ≤ eval x (ε • q - p) + (g x - f x)
        rw [eval_sub, eval_smul, smul_eq_mul]
        linarith only [hg x])
      rw [map_sub, map_smul, smul_eq_mul, map_sub] at hh
      linarith
  have hp' (p : ℝ[X]) (f : Test) :
      Integrable (fun x => p.eval x + f x) μ ∧
      (∫ x, p.eval x + f x ∂μ) = L p + G f := by
    let q : ℝ[X] := 1 + p^2 + Polynomial.C ‖f‖
    obtain ⟨i₀, h₀⟩ := hp q 0 (by intro x; simp [q]; positivity)
    obtain ⟨i₁, h₁⟩ := hp (p + q) f (by
      intro x
      simp only [q, eval_add, eval_one, eval_pow, eval_C]
      have := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at this
      nlinarith [neg_le_abs (f x), sq_nonneg (p.eval x + 1)])
    have ce : (fun x => p.eval x + f x) =
        fun x => (eval x (p + q) + f x) - (q.eval x + (0 : Test) x) := by
      ext x
      simp [eval_add]
      ring
    rw [ce]
    refine ⟨i₁.sub i₀, ?_⟩
    rw [integral_sub i₁ i₀, h₀, h₁, map_add, map_zero]
    ring
  have hP (p : ℝ[X]) : Integrable (fun x => p.eval x) μ ∧ (∫ x, p.eval x ∂μ) = L p := by
    simpa using hp' p 0
  have hG (f : Test) : (∫ x, f x ∂μ) = G f := by simpa using (hp' 0 f).2
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by simpa using (hP 1).1
  haveI : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hi
  refine ⟨μ, inferInstance, hP, hG, ?_⟩
  intro hd
  subst D
  let f : Test := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (-x)), by fun_prop⟩ 1 (by
      intro x y
      change dist (min (1 : ℝ) (max 0 (-x))) (min 1 (max 0 (-y))) ≤ 1
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [min_le_left (1 : ℝ) (max 0 (-x)), min_le_left (1 : ℝ) (max 0 (-y)),
        le_min zero_le_one (le_max_left 0 (-x)), le_min zero_le_one (le_max_left 0 (-y))])
  have hnn : 0 ≤ᵐ[μ] (fun x => f x) :=
    Eventually.of_forall fun x => le_min zero_le_one (le_max_left 0 (-x))
  have hz : (∫ x, f x ∂μ) = 0 := by
    have hh := h 0 (-f) (by
      intro x hx
      change 0 ≤ eval x 0 + -(min 1 (max 0 (-x)))
      simp [max_eq_left (neg_nonpos.mpr (show 0 ≤ x from hx))])
    rw [map_zero, map_neg] at hh
    exact le_antisymm (by rw [hG]; linarith) (integral_nonneg_of_ae hnn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn (f.integrable μ)).mp hz] with x hx
  change min 1 (max 0 (-x)) = (0 : ℝ) at hx
  by_contra! hneg
  exact (ne_of_gt (lt_min zero_lt_one (lt_max_of_lt_right (neg_pos.mpr hneg)))) hx

end
end LognormalSimplex.Moment
