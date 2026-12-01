import Mathlib

/-! For the complete bipartite graph K_{3,n-3} mentioned in the question, edges are represented by pairs from its two parts. The number of edges is 3(n-3), giving average degree 6-18/n. The absence of 8-cycles and extremality are not formalized.
Source: https://mathoverflow.net/questions/103442
Formalization: AI-generated with Codex, submitted by @Genbox. -/
namespace OMA.S_mo_103442
theorem main : ∀ (n : ℕ), 3 ≤ n →
  Fintype.card (Fin 3 × Fin (n - 3)) = 3 * (n - 3) ∧
  (2 * (Fintype.card (Fin 3 × Fin (n - 3)) : ℝ)) / n = 6 - 18 / n := by sorry
end OMA.S_mo_103442