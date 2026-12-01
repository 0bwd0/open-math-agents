import Mathlib
/-!
# Common vertices of nested convex sets
If B ⊆ A, every extreme point of A that belongs to B is also extreme
in B. Consequently the common-vertex hull in the question equals the
hull of the vertices of the outer polytope that lie in the inner one.
The statement holds for arbitrary subsets of ℝⁿ, not just polytopes,
and also verifies the question's emptiness assertion.
Source: https://mathoverflow.net/questions/332406
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_332406
abbrev V (n : ℕ) := Fin n → ℝ

theorem main : ∀ (n : ℕ) (A B : Set (V n)), B ⊆ A →
  B.extremePoints ℝ ∩ A.extremePoints ℝ = B ∩ A.extremePoints ℝ ∧
  convexHull ℝ (B.extremePoints ℝ ∩ A.extremePoints ℝ) =
    convexHull ℝ (B ∩ A.extremePoints ℝ) ∧
  (convexHull ℝ (B.extremePoints ℝ ∩ A.extremePoints ℝ) = ∅ ↔
    B.extremePoints ℝ ∩ A.extremePoints ℝ = ∅) := by sorry
end OMA.S_mo_332406