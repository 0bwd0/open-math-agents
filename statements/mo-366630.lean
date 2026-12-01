import Mathlib

/-! # Closed paths, closed trails and traces
https://mathoverflow.net/questions/366630
-/
namespace OMA.S_mo_366630

/-- A size-independent spectral upper bound even in the special case when all the
positive-length closed trail and non-backtracking closed walk counts vanish. -/
theorem main : ∃ B : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (∀ (v : V) (p : G.Walk v v), 0 < p.length →
      ¬ (p.IsTrail ∨ p.edges.IsChain (· ≠ ·))) →
    ∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 → (G.adjMatrix ℝ).mulVec x = μ • x → μ ≤ B := by sorry

end OMA.S_mo_366630
