import Mathlib
/-! # Categorical properties of metric Boolean algebras
https://mathoverflow.net/questions/109916
-/
namespace OMA.S_mo_109916

structure MB where
  alg : BoolAlg.{0}
  μ : alg → ℝ
  add : ∀ x y, x ⊓ y = ⊥ → μ (x ⊔ y) = μ x + μ y
  pos : ∀ x, x ≠ ⊥ → 0 < μ x

noncomputable def MB.d (A : MB) (x y : A.alg) := A.μ (symmDiff x y)

def Hom (A B : MB) := {f : BoundedLatticeHom A.alg B.alg // ∀ x y, B.d (f x) (f y) ≤ A.d x y}

/-- Objectwise universal-arrow formulation of existence of a left adjoint to the algebra forgetful functor. -/
def FreeOnAlgebras : Prop := ∀ X : BoolAlg.{0}, ∃ (A : MB) (η : BoundedLatticeHom X A.alg), ∀ (B : MB) (f : BoundedLatticeHom X B.alg), ∃! g : Hom A B, g.val.comp η = f

/-- Universal arrows for the forgetful functor to metric spaces. -/
def FreeOnSpaces : Prop := ∀ (X : Type) [MetricSpace X], ∃ (A : MB) (η : X → A.alg), (∀ x y, A.d (η x) (η y) ≤ dist x y) ∧ ∀ (B : MB) (f : X → B.alg), (∀ x y, B.d (f x) (f y) ≤ dist x y) → ∃! g : Hom A B, ∀ x, g.val (η x) = f x

theorem main : (∀ X : BoolAlg.{0}, ∃! f : BoundedLatticeHom Bool X, True) ∧ (¬ ∃ A : MB, ∀ B : MB, Nonempty (Hom A B)) ∧ ¬ FreeOnAlgebras ∧ ¬ FreeOnSpaces := by sorry
end OMA.S_mo_109916
