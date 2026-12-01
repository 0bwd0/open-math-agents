import Mathlib

/-! # Dual composition of binary relations

https://mathoverflow.net/questions/187535
-/
namespace OMA.S_mo_187535

universe u
variable {X : Type u}

def comp (R S : X → X → Prop) (a b : X) : Prop :=
  ∃ c, R a c ∧ S c b

def star (R S : X → X → Prop) (a b : X) : Prop :=
  ∀ c, R a c ∨ S c b

theorem main : ∀ (X : Type u) (R S T : X → X → Prop),
    (comp R (star S T) ≤ star (comp R S) T) ∧
    (comp (star R S) T ≤ star R (comp S T)) := by sorry

end OMA.S_mo_187535
