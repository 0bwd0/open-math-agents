import Mathlib

/-! # How to define 0-sphere in a category with zero object?

https://mathoverflow.net/questions/312804

The internal pushout collapses. With a presentation as pointed objects
of an ambient category, instead freely adjoin a basepoint to the ambient
terminal object. The other summand is the universal free point.
-/

namespace OMA.S_mo_312804
open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable def pointedSphere {D : Type u} [Category.{v} D] (T : D)
    [HasBinaryCoproduct T T] : Under T := Under.mk (coprod.inl : T ⟶ T ⨿ T)

theorem main :
    (∀ (C : Type u) [Category.{v} C] [HasZeroObject C]
      (A T : C) (_ : IsInitial A) (_ : IsTerminal T) (f : A ⟶ T)
      (s : PushoutCocone f f), Nonempty (IsColimit s) ↔ IsZero s.pt) ∧
    (∀ (D : Type u) [Category.{v} D] (T : D) (_ : IsTerminal T) [HasBinaryCoproduct T T],
      IsZero (Under.mk (𝟙 T)) ∧ ∀ (X : Under T) (x : T ⟶ X.right),
        ∃! f : pointedSphere T ⟶ X, coprod.inr ≫ f.right = x) := by sorry

end OMA.S_mo_312804
