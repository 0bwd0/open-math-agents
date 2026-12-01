import Mathlib
/-! # About normal states in abstract von Neumann algebras
https://mathoverflow.net/questions/466573
-/
namespace OMA.S_mo_466573
variable {A : Type*} [CStarAlgebra A]
/-- The positive cone of a C*-algebra. -/
def Pos (x : A) : Prop := ∃ y : A, x = star y * y
/-- Canonical order (on positive elements this is the usual positive-cone order). -/
def Below (x y : A) := Pos (y - x)
/-- A positive normalized functional preserving suprema of nonempty upward directed
bounded families of positive elements. Families are represented by their ranges. -/
def NormalState (w : A →ₗ[ℂ] ℂ) : Prop :=
  w 1 = 1 ∧ (∀ x, Pos x → ∃ t : ℝ, 0 ≤ t ∧ w x = (t : ℂ)) ∧
  ∀ (s : Set A) (a : A), s.Nonempty → (∀ x ∈ s, Pos x) → DirectedOn Below s →
    (∀ x ∈ s, Below x a) → (∀ b, (∀ x ∈ s, Below x b) → Below a b) →
    IsLUB ((fun x => (w x).re) '' s) (w a).re

theorem main : ∀ {N M : Type*} [CStarAlgebra N] [CStarAlgebra M] [WStarAlgebra N] [WStarAlgebra M]
    (e : N ≃⋆ₐ[ℂ] M) (w : M →ₗ[ℂ] ℂ), NormalState w →
    NormalState (w.comp e.toStarAlgHom.toAlgHom.toLinearMap) := by sorry
end OMA.S_mo_466573
