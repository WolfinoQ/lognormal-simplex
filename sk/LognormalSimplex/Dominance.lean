import LognormalSimplex.Representation

/-! Na tomto kuželi sa dominancia mier zhoduje s vnútorným usporiadaním.
Z toho ešte nevyplýva uzavretosť na infimá v priestore všetkých mier. -/
open MeasureTheory
open scoped NNReal ENNReal
namespace LognormalSimplex.Refinement.Three
noncomputable section
set_option autoImplicit false

variable {c : ℝ} {μ ν : Law}

theorem dominated_difference (hp : C c μ) (hq : C c ν) (h : μ ≤ ν) : C c (ν - μ) := by
  haveI := hp.1
  haveI := hq.1
  have e : μ + (ν - μ) = ν :=
    (add_comm _ _).trans (Measure.sub_add_cancel_of_le h)
  refine ⟨isFiniteMeasure_of_le ν Measure.sub_le, fun n => ?_⟩
  have fin : integralN μ n ≠ ⊤ := by
    rw [hp.2]
    exact ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  apply (ENNReal.add_right_inj fin).mp
  have sum : integralN μ n + integralN (ν - μ) n = integralN ν n := by
    exact (lintegral_add_measure (fun x => ENNReal.ofReal (power n x)) μ (ν - μ)).symm.trans
      (congrArg (fun m => integralN m n) e)
  rw [sum, hq.2, hp.2, ← add_mul, ← Measure.add_apply, e]

theorem below_iff_domination (hp : cone (V c) μ) (hq : cone (V c) ν) :
    Below (cone (V c)) μ ν ↔ μ ≤ ν := by
  rw [cone_eq] at hp hq ⊢
  constructor
  · rintro ⟨d,_,rfl⟩
    exact Measure.le_add_right le_rfl
  · intro h
    haveI := hp.1
    exact ⟨ν - μ, dominated_difference hp hq h,
      (add_comm _ _).trans (Measure.sub_add_cancel_of_le h)⟩

/-- Pre istú dvojicu mier v kuželi neexistuje najväčšia spoločná dolná hranica v tomto kuželi. -/
theorem no_common_maximum (c : ℝ) (hc : 1 < c) :
    ∃ p q, cone (V c) p ∧ cone (V c) q ∧
      ¬ ∃ m, cone (V c) m ∧ m ≤ p ∧ m ≤ q ∧
        ∀ z, cone (V c) z → z ≤ p → z ≤ q → z ≤ m := by
  by_contra hn
  apply no_meets hc
  intro p q hp hq
  have ex : ∃ m, cone (V c) m ∧ m ≤ p ∧ m ≤ q ∧
      ∀ z, cone (V c) z → z ≤ p → z ≤ q → z ≤ m := by
    by_contra hh
    exact hn ⟨p,q,hp,hq,hh⟩
  obtain ⟨m,hm,mp,mq,mx⟩ := ex
  refine ⟨m,hm,(below_iff_domination hm hp).mpr mp,
    (below_iff_domination hm hq).mpr mq,?_⟩
  intro z hz zp zq
  exact (below_iff_domination hz hm).mpr
    (mx z hz ((below_iff_domination hz hp).mp zp) ((below_iff_domination hz hq).mp zq))

end
end LognormalSimplex.Refinement.Three
