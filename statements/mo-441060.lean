import Mathlib

/-! # Niceness properties of quotient spaces by continuous equivalence relations
https://mathoverflow.net/questions/441060 -/

namespace OMA.S_mo_441060

open Set

/-- The inverse image under the class-valued relation, in the hit-set sense. -/
def hit {X : Type*} (r : Setoid X) (V : Set X) : Set X :=
  {x | ({y | r.r x y} ∩ V).Nonempty}

theorem main : ∀ {X : Type*} [TopologicalSpace X] (r : Setoid X),
    ((∀ V : Set X, IsOpen V → IsOpen (hit r V)) ↔ IsOpenMap (Quotient.mk r)) ∧
    ((∀ V : Set X, IsClosed V → IsClosed (hit r V)) ↔ IsClosedMap (Quotient.mk r)) := by sorry

end OMA.S_mo_441060
