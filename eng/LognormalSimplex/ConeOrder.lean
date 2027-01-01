import LognormalSimplex.Refinement

/-! The intrinsic order on a cone. To obtain a refinement, it suffices to take the
meet of a pair after adding q to both elements. -/
namespace LognormalSimplex.Refinement
variable {E : Type*} [AddCommMonoid E]

def Below (K : E → Prop) (a b : E) : Prop := ∃ d, K d ∧ a + d = b

def HasConeMeets (K : E → Prop) : Prop :=
  ∀ a b, K a → K b → ∃ m, K m ∧ Below K m a ∧ Below K m b ∧
    ∀ z, K z → Below K z a → Below K z b → Below K z m

theorem refines_of_meets {K : E → Prop}
    (add : ∀ a b, K a → K b → K (a+b))
    (cancel : ∀ {a b d : E}, K a → a+b=a+d → b=d)
    (meet : HasConeMeets K) : Refines K := by
  intro p q u v hp hq hu hv h
  obtain ⟨m,_,⟨s,hs,hms⟩,⟨t,ht,hmt⟩,greatest⟩ :=
    meet (p+q) (u+q) (add p q hp hq) (add u q hu hq)
  obtain ⟨r,hr,hqr⟩ := greatest q hq ⟨p,hp,add_comm _ _⟩ ⟨u,hu,add_comm _ _⟩
  obtain ⟨w,hw,huw⟩ := greatest u hu ⟨v,hv,h.symm⟩ ⟨q,hq,rfl⟩
  have hrs : r+s=p := cancel hq (by rw [← add_assoc, hqr, hms, add_comm p])
  have hrt : r+t=u := cancel hq (by rw [← add_assoc, hqr, hmt, add_comm u])
  have htw : t+w=q := cancel hr (by rw [← add_assoc, hrt, huw, ← hqr, add_comm q])
  refine ⟨r,s,t,w,hr,hs,ht,hw,hrs,htw,hrt,cancel hu ?_⟩
  calc
    u+(s+w) = (r+t)+(s+w) := by rw [hrt]
    _ = (r+s)+(t+w) := add_add_add_comm _ _ _ _
    _ = u+v := by rw [hrs,htw,h]

end LognormalSimplex.Refinement
