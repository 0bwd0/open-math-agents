import Mathlib
/-! # The Isom sheaf as base change of the diagonal
https://mathoverflow.net/questions/379473

Fiberwise formulation, natural for all change-of-base functors. At a test
arrow f : V ⟶ U take G = X(V), a = f*x, b = f*y. Cone is the iso-comma
fiber of the pair and the diagonal. Its morphisms are the changes of middle
object commuting with both legs. We identify its classes with Isom(a,b),
including full faithfulness (the fiber groupoid is equivalent to a set,
not merely in bijection on components). The last law allows arbitrary
comparison isos for the endpoints of a restriction. For a stack the Hom
presheaf is already a sheaf by descent for arrows.
-/
namespace OMA.S_mo_379473
open CategoryTheory
universe u v w t
structure Cone {G : Type u} [Groupoid.{v} G] (a b : G) where
  mid : G
  left : a ≅ mid
  right : b ≅ mid

variable {G : Type u} [Groupoid.{v} G] {a b : G}

def Arrow (P Q : Cone a b) := { h : P.mid ⟶ Q.mid // P.left.hom ≫ h = Q.left.hom ∧ P.right.hom ≫ h = Q.right.hom }

abbrev Classes (a b : G) := Quot (fun P Q : Cone a b => Nonempty (Arrow P Q))

def restrictCone {H : Type w} [Groupoid.{t} H] (F : G ⥤ H) {c d : H}
    (i : c ≅ F.obj a) (j : d ≅ F.obj b) (P : Cone a b) : Cone c d :=
  ⟨F.obj P.mid, i ≪≫ F.mapIso P.left, j ≪≫ F.mapIso P.right⟩

theorem main : ∃ e : ∀ (G : Type u) [Groupoid.{v} G] (a b : G), Classes a b ≃ (a ≅ b),
    (∀ (G : Type u) [Groupoid.{v} G] (a b : G) (P : Cone a b),
      e G a b (Quot.mk _ P) = P.left ≪≫ P.right.symm) ∧
    (∀ (G : Type u) [Groupoid.{v} G] (a b : G) (P Q : Cone a b),
      Subsingleton (Arrow P Q) ∧ (Nonempty (Arrow P Q) ↔ e G a b (Quot.mk _ P) = e G a b (Quot.mk _ Q))) ∧
    (∀ (G H : Type u) [Groupoid.{v} G] [Groupoid.{v} H] (F : G ⥤ H) (a b : G) (c d : H)
      (i : c ≅ F.obj a) (j : d ≅ F.obj b) (P : Cone a b),
      e H c d (Quot.mk _ (restrictCone F i j P)) = i ≪≫ F.mapIso (e G a b (Quot.mk _ P)) ≪≫ j.symm) := by sorry
end OMA.S_mo_379473
