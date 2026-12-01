import Mathlib

/-!
Source: https://mathoverflow.net/questions/416846
Formalization: AI-generated with Codex, submitted by @Genbox.

At a null eigenvector, the pinching inequality directly gives the two eigenvalue comparisons asked about. Without the null-eigenvector equality, the pinching inequality alone does not imply the desired comparison.
-/
namespace OMA.S_mo_416846

theorem main :
    (∀ ε l μ ν : ℝ, ε * (l + μ + ν) = l →
      ε * (l + μ + ν) ≤ μ → ε * (l + μ + ν) ≤ ν →
      l ≤ μ ∧ l ≤ ν ∧ 2 * l ≤ μ + ν) ∧
    (∃ ε l μ ν : ℝ, 0 < ε ∧ 0 < l ∧ 0 < μ ∧ 0 < ν ∧
      ε * (l + μ + ν) ≤ l ∧ ε * (l + μ + ν) ≤ μ ∧
      ε * (l + μ + ν) ≤ ν ∧ μ + ν < 2 * l) := by sorry

end OMA.S_mo_416846