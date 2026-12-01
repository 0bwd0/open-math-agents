import Mathlib
/-! # Whether a projection can overlap certain projections yet not commute with them
https://mathoverflow.net/questions/263449

Separating-vector construction, using only the consequence of type II/III that
no nonzero projection has its range contained in a line. Ranges of projections
are represented by their fixed vectors.
-/
namespace OMA.S_mo_263449
open Submodule

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Nontrivial H] (_ : ¬ FiniteDimensional ℂ H) (R : VonNeumannAlgebra H) (η : H),
    (∀ a : H →L[ℂ] H, a ∈ R → a η = 0 → a = 0) →
    (∀ q : H →L[ℂ] H, q ∈ R → IsStarProjection q → q ≠ 0 →
      ∀ u : H, ∃ v : H, q v = v ∧ v ∉ ℂ ∙ u) →
    let p := (ℂ ∙ η)ᗮ.starProjection
    IsStarProjection p ∧ p ∉ R ∧
    (∀ q : H →L[ℂ] H, q ∈ R → IsStarProjection q → (∀ x, p x = x → q x = x) → q = 1) ∧
    (∀ q : H →L[ℂ] H, q ∈ R → IsStarProjection q → q ≠ 0 →
      (∃ x : H, x ≠ 0 ∧ p x = x ∧ q x = x) ∧ (q ≠ 1 → ¬ Commute p q)) := by sorry
end OMA.S_mo_263449
