import Mathlib
/-! # Objects whose representable presheaf is a fibration
https://mathoverflow.net/questions/415363

A general sufficient criterion and a strict existence example. The example
uses a presentation of the opposite of Set with a distinguished singleton.
-/
namespace OMA.S_mo_415363
open CategoryTheory
universe u v

def RepFibration {C : Type v} [Category.{u} C] (X : C) : Prop :=
  ∀ (A : C) (S : Type u) (p : S → (A ⟶ X)),
    ∃ (Y : C) (e : S = (Y ⟶ X)) (f : A ⟶ Y), (∀ s, f ≫ cast e s = p s) ∧
      ∀ (Z : C) (g : A ⟶ Z) (q : (Z ⟶ X) → (Y ⟶ X)),
        (∀ t, f ≫ q t = g ≫ t) →
        ∃! w : Y ⟶ Z, f ≫ w = g ∧ ∀ t, w ≫ t = q t

theorem main : (∀ (C : Type v) [Category.{u} C] (X : C),
    (∀ S : Type u, ∃ Y : C, S = (Y ⟶ X)) →
    (∀ A B : C, Function.Bijective (fun (f : A ⟶ B) (t : B ⟶ X) => f ≫ t)) → RepFibration X) ∧
    (∃ (C : Type (u+1)) (c : Category.{u} C) (X : C), @RepFibration C c X) := by sorry
end OMA.S_mo_415363
