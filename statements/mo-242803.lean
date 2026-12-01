import Mathlib
/-! # When do pushouts along epis preserve products?
https://mathoverflow.net/questions/242803

In any category with zero morphisms and binary biproducts, the product of two pushout squares is a pushout. Thus this gives a standard class of categories answering the question, and is stronger than the epi-restricted assertion.
-/
namespace OMA.S_mo_242803
open CategoryTheory CategoryTheory.Limits
universe v u
theorem main : ∀ {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {S X Y P S' X' Y' P' : C} (f : S ⟶ X) (g : S ⟶ Y) (i : X ⟶ P) (j : Y ⟶ P)
    (f' : S' ⟶ X') (g' : S' ⟶ Y') (i' : X' ⟶ P') (j' : Y' ⟶ P'),
    IsPushout f g i j → IsPushout f' g' i' j' →
    IsPushout (biprod.map f f') (biprod.map g g') (biprod.map i i') (biprod.map j j') := by sorry
end OMA.S_mo_242803
