import Mathlib

/-! # When is the map from a coproduct of disjoint subobjects monic?
https://mathoverflow.net/questions/426901

A sufficient condition, including vector spaces, is preadditivity with a zero object and binary biproducts. The biproduct supplies the binary coproduct.
-/
namespace OMA.S_mo_426901
open CategoryTheory CategoryTheory.Limits
universe v u
theorem main : ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] {A B X : C} (i : A ⟶ X) (j : B ⟶ X)
    [Mono i] [Mono j] [HasPullback i j], IsInitial (pullback i j) →
    Mono (biprod.desc i j) := by sorry
end OMA.S_mo_426901
