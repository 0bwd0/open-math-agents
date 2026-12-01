import Mathlib
/-! # A right adjoint preserves Phi-colimits if and only if the left adjoint does what?
https://mathoverflow.net/questions/426532 -/
namespace OMA.S_mo_426532
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w a b d

def CompactFor {C : Type u} [Category.{v} C] {I : Type a} (J : I → Type b)
    [∀ i, Category.{d} (J i)] (X : C) : Prop :=
  ∀ i, PreservesColimitsOfShape (J i) (coyoneda.obj (op X))

theorem main : ∀ {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    {I : Type a} (J : I → Type b) [∀ i, Category.{d} (J i)]
    [∀ i, HasColimitsOfShape (J i) C] (L : C ⥤ D) (R : D ⥤ C), (L ⊣ R) →
    (∀ {X Y : C} (f : X ⟶ Y), (∀ A : C, CompactFor J A →
      IsIso ((coyoneda.obj (op A)).map f)) → IsIso f) →
    ((∀ i, PreservesColimitsOfShape (J i) R) ↔
      ∀ A : C, CompactFor J A → CompactFor J (L.obj A)) := by sorry
end OMA.S_mo_426532
