import Mathlib
/-! # When do zigzags of weak equivalences detect isomorphisms in the localization?
https://mathoverflow.net/questions/337098

A sufficient condition: saturation and a left calculus of fractions.
-/
namespace OMA.S_mo_337098
open CategoryTheory
universe v u v' u'
theorem main : ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions],
    (∀ {A B : C} (f : A ⟶ B), IsIso (L.map f) → W f) →
    ∀ X Y : C, Nonempty (L.obj X ≅ L.obj Y) ↔
      Relation.EqvGen (fun A B : C => ∃ f : A ⟶ B, W f) X Y := by sorry
end OMA.S_mo_337098
