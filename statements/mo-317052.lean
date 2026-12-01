import Mathlib

/-! # Optimal placement of points on sphere to minimize size of projections
https://mathoverflow.net/questions/317052

A uniform upper bound for the worst placement, expressed by giving a projection
axis for each configuration. -/
namespace OMA.S_mo_317052

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem main : ∀ (N : ℕ), 0 < N → ∀ p : Fin N → Space, (∀ i, ‖p i‖ = 1) →
    ∃ n : Space, ‖n‖ = 1 ∧ ∀ i,
      Real.sqrt (1 - (inner ℝ (p i) n)^2) ≤ Real.sqrt (1 - (1 / (N : ℝ))^2) := by sorry

end OMA.S_mo_317052
