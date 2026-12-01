import Mathlib

/-! # Base change of the category fibred in groupoids
Source: https://mathoverflow.net/questions/486421
-/
namespace OMA.S_mo_486421

open CategoryTheory AlgebraicGeometry

universe u v w t

def FibredInGroupoids {E : Type u} {B : Type v} [Category.{w} E] [Category.{t} B]
    (P : E ⥤ B) : Prop :=
  (∀ (y : E) (b : B) (f : b ⟶ P.obj y), ∃ (x : E) (h : P.obj x = b) (g : x ⟶ y),
    P.map g = eqToHom h ≫ f) ∧
  (∀ {x y z : E} (g : x ⟶ y) (k : z ⟶ y) (a : P.obj z ⟶ P.obj x),
    a ≫ P.map g = P.map k → ∃! l : z ⟶ x, P.map l = a ∧ l ≫ g = k)

theorem main : ∀ (S : Scheme.{u}) {X X' : Over S} (f : X' ⟶ X)
    (Z : Type v) [Category.{w} Z] (F : Z ⥤ Over X),
    FibredInGroupoids (F ⋙ Over.forget X) →
    FibredInGroupoids (CostructuredArrow.proj F (Over.mk f)) := by sorry

end OMA.S_mo_486421
