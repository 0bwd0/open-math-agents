import Mathlib

/-! # About quotient of categories and free categories
https://mathoverflow.net/questions/281351
-/
namespace OMA.S_mo_281351
open CategoryTheory CategoryTheory.Limits
universe u v w z

def Admissible {D : Type u} {C : Type v} [Category.{w} D] [Category.{z} C]
    (G : C ⥤ D) {B : C} {I : D} (q : G.obj B ⟶ I) {X : C} (h : B ⟶ X) : Prop :=
  ∃ k : I ⟶ G.obj X, q ≫ k = G.map h

/-- The pushout of the counit along the free image of q suffices for a universal admissible arrow. -/
theorem main : ∀ {D : Type u} {C : Type v} [Category.{w} D] [Category.{z} C]
    (F : D ⥤ C) (G : C ⥤ D) [G.Faithful] (a : F ⊣ G) (B : C) (I : D)
    (q : G.obj B ⟶ I) [Epi q] [HasPushout (a.counit.app B) (F.map q)],
    ∃ (R : C) (Q : B ⟶ R), Admissible G q Q ∧
      ∀ (X : C) (h : B ⟶ X), Admissible G q h → ∃! t : R ⟶ X, Q ≫ t = h := by sorry
end OMA.S_mo_281351
