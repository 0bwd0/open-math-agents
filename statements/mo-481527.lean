import Mathlib
/-! # Commutativity of pairs of reflective localizations
https://mathoverflow.net/questions/481527
-/
namespace OMA.S_mo_481527
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C]
def Orth {A B : C} (f : A ⟶ B) (Z : C) := Function.Bijective (fun g : B ⟶ Z => f ≫ g)
def Local (W : MorphismProperty C) (Z : C) := ∀ ⦃A B : C⦄ (f : A ⟶ B), W f → Orth f Z
structure Reflection (W : MorphismProperty C) where
  R : C ⥤ C
  η : 𝟭 C ⟶ R
  localObj : ∀ X, Local W (R.obj X)
  universal : ∀ X Z, Local W Z → Orth (η.app X) Z
/-- Saturation, computed by double orthogonality from the generators. -/
def Sat (W : MorphismProperty C) : MorphismProperty C := fun _ _ g => ∀ Z, Local W Z → Orth g Z
/-- The covariant representable of E inverts g. -/
def CoOrth (E : C) {X Y : C} (g : X ⟶ Y) := Function.Bijective (fun a : E ⟶ X => a ≫ g)
/-- Each generator's endpoints are left orthogonal to the other saturated class.
This is a sufficient test on arrows, not a necessary condition. -/
def Independent (V W : MorphismProperty C) := ∀ ⦃A B : C⦄ (f : A ⟶ B), V f →
  ∀ ⦃X Y : C⦄ (g : X ⟶ Y), Sat W g → CoOrth A g ∧ CoOrth B g
theorem main : ∀ (C : Type u) [Category.{v} C] (V W : MorphismProperty C) (P : Reflection V) (Q : Reflection W),
  Independent V W → Independent W V → Nonempty (P.R ⋙ Q.R ≅ Q.R ⋙ P.R) := by sorry
end OMA.S_mo_481527
