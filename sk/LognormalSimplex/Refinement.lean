import Mathlib.Data.Real.Archimedean

/-! Spoločné zjemnenie dvoch rozkladov. V aditívnom monoide konečných kladných mier
stačí pracovať so súčtami, bez odčítania mier. -/
namespace LognormalSimplex.Refinement
noncomputable section
set_option autoImplicit false

section Rectangle
variable {E I : Type*} [AddCommMonoid E]

/-- Riadkové súčty p, q a stĺpcové súčty u, v. -/
def Matrix (K : E → Prop) (p q u v r s t w : E) : Prop :=
  K r ∧ K s ∧ K t ∧ K w ∧ r+s=p ∧ t+w=q ∧ r+t=u ∧ s+w=v

def Refines (K : E → Prop) : Prop :=
  ∀ p q u v, K p → K q → K u → K v → p+q=u+v →
    ∃ r s t w, Matrix K p q u v r s t w

theorem balance (A B C D : E) : (A+B)+(C+D)=(A+D)+(C+B) := by
  rw [add_add_add_comm A B, add_comm B D, add_add_add_comm A C]

/-- Disjunktnosť stačí požadovať pri protiľahlých dvojiciach. -/
theorem scalar_corner {a b c d r s t w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hac : a=0 ∨ c=0) (hbd : b=0 ∨ d=0)
    (h₁ : r+s=a+b) (h₂ : t+w=c+d) (h₃ : r+t=a+d) :
    r=a := by
  apply le_antisymm
  · rcases hbd with hb|hd
    · linarith only [hs,h₁,hb]
    · linarith only [ht,h₃,hd]
  · rcases hac with ha|hc
    · exact ha.symm ▸ hr
    · linarith only [hw,h₂,h₃,hc]

/-- Nezáporné aditívne testy majú odlíšiť A od prvkov K. Pri mierach sa dajú použiť
hodnoty na merateľných podmnožinách jednotlivých častí spoločného rozkladu. -/
structure Tests (K : E → Prop) (A B C D : E) (f : E → I → ℝ) : Prop where
  plus : ∀ x y i, f (x+y) i = f x i + f y i
  positive : ∀ x, K x → ∀ i, 0 ≤ f x i
  ac : ∀ i, f A i=0 ∨ f C i=0
  bd : ∀ i, f B i=0 ∨ f D i=0
  detects : ∀ x, K x → (∀ i, f x i=f A i) → x=A

variable {K : E → Prop} {A B C D : E} {f : E → I → ℝ}

theorem Tests.corner (T : Tests K A B C D f) {r s t w : E}
    (H : Matrix K (A+B) (C+D) (A+D) (C+B) r s t w) : r=A := by
  obtain ⟨hr,hs,ht,hw,h₁,h₂,h₃,_⟩ := H
  apply T.detects r hr
  intro i
  apply scalar_corner (T.positive r hr i) (T.positive s hs i) (T.positive t ht i)
    (T.positive w hw i) (T.ac i) (T.bd i)
  · rw [← T.plus, ← T.plus, h₁]
  · rw [← T.plus, ← T.plus, h₂]
  · rw [← T.plus, ← T.plus, h₃]

theorem Tests.obstruction (T : Tests K A B C D f)
    (hab : K (A+B)) (hcd : K (C+D)) (had : K (A+D)) (hcb : K (C+B))
    (ha : ¬K A) : ¬Refines K := by
  intro h
  obtain ⟨r,s,t,w,H⟩ := h _ _ _ _ hab hcd had hcb (balance A B C D)
  exact ha (T.corner H ▸ H.1)

theorem pointwise {X : Type*} {L : (X → ℝ) → Prop} {a b c d : X → ℝ}
    (hn : ∀ x, L x → ∀ i, 0 ≤ x i) (hac : ∀ i, a i=0 ∨ c i=0)
    (hbd : ∀ i, b i=0 ∨ d i=0) :
    Tests L a b c d (fun x => x) :=
  ⟨fun _ _ _ => rfl,hn,hac,hbd,fun _ _ h => funext h⟩

end Rectangle

end
end LognormalSimplex.Refinement
