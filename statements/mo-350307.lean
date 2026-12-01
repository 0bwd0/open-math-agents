import Mathlib
/-! # Factoring compact morphisms through reflexive objects
https://mathoverflow.net/questions/350307
-/
namespace OMA.S_mo_350307
open CategoryTheory CategoryTheory.Limits
theorem main : ∀ (C : Type 1) [Category.{0} C] [HasLimits C] [HasColimits C]
    (T : CategoryTheory.Monad C), (∀ X, Mono (T.η.app X)) →
    T.toFunctor.PreservesMonomorphisms → T.toFunctor.ReflectsMonomorphisms →
    ∀ (A B : C) (f : A ⟶ B), (∃ g : T.obj A ⟶ B, T.map f = g ≫ T.η.app B) →
    ∃ (D : C) (i : A ⟶ D) (p : D ⟶ B), IsIso (T.η.app D) ∧ f = i ≫ p := by sorry
end OMA.S_mo_350307
