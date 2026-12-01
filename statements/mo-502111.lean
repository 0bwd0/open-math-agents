import Mathlib
/-! # Faithful localization functors
https://mathoverflow.net/questions/502111
-/
namespace OMA.S_mo_502111
open CategoryTheory
universe u v u' v'
/-- Orthogonality to the denominators: precomposition is bijective. -/
def Local {C : Type u} [Category.{v} C] (W : MorphismProperty C) (T : C) : Prop :=
  ∀ ⦃A B : C⦄ (w : A ⟶ B), W w → Function.Bijective (fun k : B ⟶ T => w ≫ k)

theorem main :
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D) (G : D ⥤ C),
      Nonempty (F ⊣ G) ∧ F.Faithful ∧ G.Full ∧ G.Faithful ∧ ¬ F.Full) ∧
    (∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
      (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] (R : D ⥤ C) (_ : L ⊣ R),
      L.Faithful ↔ ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f ≠ g →
        ∃ (T : C) (k : Y ⟶ T), Local W T ∧ f ≫ k ≠ g ≫ k) := by sorry
end OMA.S_mo_502111
