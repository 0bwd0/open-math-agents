import Mathlib

/-! # Which commutative diagrams are reflected by adjunctions?
https://mathoverflow.net/questions/408345

Compare parallel paths that cross once from the C part to the D part.
The arrows before and after each crossing may themselves be path composites.
-/
namespace OMA.S_mo_408345
open CategoryTheory
universe v₁ v₂ u₁ u₂

theorem main : ∀ {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {A X X' : C} {Y Y' B : D}
    (i : A ⟶ X) (j : A ⟶ X') (p : X ⟶ G.obj Y) (q : X' ⟶ G.obj Y')
    (h : Y ⟶ B) (k : Y' ⟶ B),
    (i ≫ p ≫ G.map h = j ≫ q ≫ G.map k) ↔
      (F.map i ≫ (adj.homEquiv X Y).symm p ≫ h =
        F.map j ≫ (adj.homEquiv X' Y').symm q ≫ k) := by sorry

end OMA.S_mo_408345
