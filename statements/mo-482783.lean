import Mathlib

/-! # What are the algebras of the powerset intersection (oplax) monad?
https://mathoverflow.net/questions/482783

Classification for the special class of total functional relations. On graphs of
functions the lax and oplax inclusions between singleton outputs are equalities.
-/
namespace OMA.S_mo_482783

def Algebra {X : Type*} (r : Set X → X) : Prop :=
  (∀ x, r {x} = x) ∧ (∀ F : Set (Set X), r (⋂₀ F) = r (r '' F))

theorem main : ∀ X : Type*, (∃ r : Set X → X, Algebra r) ↔ ∃ c : X, ∀ x, x = c := by sorry

end OMA.S_mo_482783
