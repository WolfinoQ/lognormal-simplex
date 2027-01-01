import LognormalSimplex.Evaluation

/-! Two distinct parameters for the inverse moment extension. -/
open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal NNReal
namespace LognormalSimplex.Moment
noncomputable section
set_option autoImplicit false

def raise (L : Form) (t b : ℝ) : Form := L.comp (slopeAt t) + b • point t

theorem raise_apply (L : Form) (t b : ℝ) (p : ℝ[X]) :
    raise L t b p = L (slopeAt t p) + b * p.eval t := rfl

theorem raise_shift (L : Form) (t b : ℝ) (p : ℝ[X]) :
    raise L t b (shift t * p) = L p := by
  rw [raise_apply, slope_shift, eval_mul, shift_eval]
  ring

theorem raise_one (L : Form) (t b : ℝ) : raise L t b 1 = b := by
  have he : slopeAt t 1 = 0 := by simpa using slope_C t 1
  rw [raise_apply, he, eval_one, map_zero, zero_add, mul_one]

def liftAt (L : Form) (t b a : ℝ) := raise (raise L t b) t a

theorem lift_apply (L : Form) (t b a : ℝ) (p : ℝ[X]) :
    liftAt L t b a p = L (slopeAt t (slopeAt t p)) + b * (slopeAt t p).eval t + a * p.eval t :=
  rfl

theorem lift_shift_sq (L : Form) (t b a : ℝ) (p : ℝ[X]) :
    liftAt L t b a (shift t ^ 2 * p) = L p := by
  rw [liftAt, sq, mul_assoc, raise_shift, raise_shift]

theorem lift_shift (L : Form) (t b a : ℝ) :
    liftAt L t b a (shift t) = b := by
  simpa only [liftAt, mul_one, raise_one] using raise_shift (raise L t b) t a 1

theorem lift_square (L : Form) (t b a u : ℝ) (p : ℝ[X]) :
    liftAt L t b a ((shift t * p + C u)^2) =
      L (p^2) + 2 * u * raise L t b p + u^2 * a := by
  have e : (shift t * p + C u)^2 =
      shift t ^ 2 * p^2 + C (2 * u) * (shift t * p) + C (u^2) := by
    rw [map_mul, map_ofNat, map_pow]
    ring
  rw [e, map_add, map_add, lift_shift_sq, C_mul', map_smul, smul_eq_mul, form_C, liftAt, raise_one,
    raise_shift]

def Admissible (D : Set ℝ) (L : Form) (t b : ℝ) : Prop :=
  ∃ a : ℝ, (∀ p : ℝ[X], 0 ≤ liftAt L t b a (p^2)) ∧
    (D = Ici 0 → ∀ p : ℝ[X], 0 ≤ liftAt L t b a (X * p^2))

variable {μ ν : Law} {D : Set ℝ} {L : Form} {t b c : ℝ}

theorem Admissible.mid (h : Admissible D L t b) (k : Admissible D L t c) :
    Admissible D L t ((b + c) / 2) := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨d, hd, hd'⟩ := k
  have he (p : ℝ[X]) : liftAt L t ((b + c) / 2) ((a + d) / 2) p =
      (liftAt L t b a p + liftAt L t c d p) / 2 := by simp only [lift_apply]; ring
  refine ⟨(a + d) / 2, fun p => ?_, fun hg p => ?_⟩
  · rw [he]; exact div_nonneg (add_nonneg (ha p) (hd p)) zero_le_two
  · rw [he]; exact div_nonneg (add_nonneg (ha' hg p) (hd' hg p)) zero_le_two

theorem Represents.mean_sq (h : Represents μ L) (h1 : L 1 = 1) (p : ℝ[X]) :
    (L p)^2 ≤ L (p^2) := by
  have hh := h.nonneg_square (p - C (L p))
  have he : (p - C (L p))^2 = p^2 - C (2 * L p) * p + C ((L p)^2) := by
    rw [map_mul, map_ofNat, map_pow]
    ring
  rw [he, map_add, map_sub, C_mul', map_smul, smul_eq_mul, form_C, h1] at hh
  nlinarith

theorem line_parameters [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Represents μ L) (k : Represents ν L) (h1 : L 1 = 1) (hne : μ ≠ ν) :
    ∃ t, ∀ b, Admissible univ L t b := by
  obtain ⟨t, A, B, hA, hB, hp, hq⟩ := pivot h k hne
  refine ⟨t, fun b => ?_⟩
  let M := 2 * B * (2 + 2 * A) + 2 * b^2 * A
  have hm : 0 < M := by unfold M; positivity
  have hb (p : ℝ[X]) : (raise L t b p)^2 ≤ M * L (p^2) := by
    have hu := hq (slopeAt t p)
    rw [shift_slope] at hu
    have hh := h.nonneg_square (p + C (p.eval t))
    have he : (p - C (p.eval t))^2 + (p + C (p.eval t))^2 =
        C 2 * p^2 + C (2 * p.eval t ^ 2) := by
      rw [map_mul, map_ofNat, map_pow]
      ring
    have he' := congrArg L he
    rw [map_add, map_add, C_mul', map_smul, smul_eq_mul, form_C, h1] at he'
    have hbound : L ((p - C (p.eval t))^2) ≤ (2 + 2 * A) * L (p^2) := by
      linarith only [hh, he', hp p]
    have hs := (h.mean_sq h1 (slopeAt t p)).trans
      (hu.trans (mul_le_mul_of_nonneg_left hbound hB.le))
    rw [raise_apply]
    unfold M
    nlinarith only [hs, mul_le_mul_of_nonneg_left (hp p) (sq_nonneg b),
      sq_nonneg (L (slopeAt t p) - b * p.eval t)]
  refine ⟨M, fun p => ?_, fun hd => ?_⟩
  · have he : shift t * slopeAt t p + C (p.eval t) = p := by
      rw [shift_slope, sub_add_cancel]
    have hg : 0 ≤ liftAt L t b M ((shift t * slopeAt t p + C (p.eval t))^2) := by
      rw [lift_square]
      apply nonneg_of_mul_nonneg_right _ hm
      nlinarith only [hb (slopeAt t p), sq_nonneg (raise L t b (slopeAt t p) + M * p.eval t)]
    rwa [he] at hg
  · have hx : (-1 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
    rw [hd, mem_Ici] at hx
    norm_num at hx

theorem half_parameter [IsProbabilityMeasure μ] (h : Represents μ L)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) (ht : t ≤ -1) :
    Admissible (Ici 0) L t (∫ x, (x - t)⁻¹ ∂μ) := by
  let f (x : ℝ) := (x - t)⁻¹
  have hf : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop) ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    have hh : 1 ≤ x - t := by linarith
    have hpos : 0 < x - t := by linarith
    rw [show f x = (x - t)⁻¹ from rfl, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ hh
  have hf' : Integrable (fun x => f x ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop) ?_
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh : 1 ≤ x - t := by linarith
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith : 0 ≤ x - t)) (inv_le_one_of_one_le₀ hh)
  let a := ∫ x, f x ^ 2 ∂μ
  let b := ∫ x, f x ∂μ
  have he (p : ℝ[X]) : liftAt L t b a p = ∫ x, p.eval x * f x ^ 2 ∂μ := by
    let q := slopeAt t p
    have hi := (h (slopeAt t q)).1
    have hi' := hf.const_mul (q.eval t)
    rw [lift_apply, ← (h (slopeAt t q)).2]
    change (∫ x, eval x (slopeAt t q) ∂μ) + (∫ x, f x ∂μ) * q.eval t +
      (∫ x, f x ^ 2 ∂μ) * p.eval t = _
    rw [mul_comm _ (q.eval t), mul_comm _ (p.eval t), ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi hi', ← integral_add (f := fun x => eval x (slopeAt t q) + q.eval t * f x)
        (hi.add hi') (hf'.const_mul _)]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    have ep := congrArg (eval x) (shift_slope t p)
    have eq := congrArg (eval x) (shift_slope t q)
    simp only [eval_mul, eval_sub, eval_X, eval_C] at ep eq
    change (x - t) * q.eval x = p.eval x - p.eval t at ep
    have hne : x - t ≠ 0 := by linarith
    unfold f
    field_simp
    nlinarith only [ep, congrArg (fun y : ℝ => y * (x - t)) eq]
  refine ⟨a, fun p => ?_, fun _ p => ?_⟩
  · rw [he]
    exact integral_nonneg (fun x => by simp only [eval_pow, Pi.zero_apply]; positivity)
  · rw [he]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    simp only [eval_mul, eval_X, eval_pow, Pi.zero_apply]
    positivity

/-- On the line every parameter works at one pivot. On the half-line a negative pole separates two
laws. -/
theorem two_parameters {D : Set ℝ} (hd : D = univ ∨ D = Ici 0) (h1 : L 1 = 1)
    (h : ¬ (fiber D L).Subsingleton) :
    ∃ t b c, b ≠ c ∧ (D = Ici 0 → t ≤ 0) ∧ Admissible D L t b ∧ Admissible D L t c := by
  obtain ⟨μ, hμ, ν, hν, hne⟩ := not_subsingleton_iff.mp h
  have hne' : (μ : Law) ≠ (ν : Law) := fun he => hne (Subtype.ext he)
  rcases hd with rfl|rfl
  · obtain ⟨t, ht⟩ := line_parameters hμ.2 hν.2 h1 hne'
    refine ⟨t, 0, 1, zero_ne_one, ?_, ht _, ht _⟩
    intro he
    have hx : (-1 : ℝ) ∈ (univ : Set ℝ) := mem_univ _
    rw [he, mem_Ici] at hx
    norm_num at hx
  · obtain ⟨t, ht, he⟩ := half_separates hμ.1 hν.1 hne'
    exact ⟨t, _, _, he, by intro; linarith, half_parameter hμ.2 hμ.1 ht, half_parameter hν.2 hν.1 ht⟩

end
end LognormalSimplex.Moment
