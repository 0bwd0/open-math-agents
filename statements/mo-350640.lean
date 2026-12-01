import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_350640

/-- https://mathoverflow.net/questions/350640
For an orthonormal family in a real Hilbert space, finite partial sums have
squared norm equal to the sum of squared coefficients; convergence of the
series forces the coefficients to tend to zero. This is a deterministic
obstruction, not an almost-sure Gaussian or distributional construction.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℕ → H) (a : ℕ → ℝ), Orthonormal ℝ ψ →
    (∀ n, ‖∑ i ∈ Finset.range n, a i • ψ i‖ ^ 2 =
      ∑ i ∈ Finset.range n, (a i) ^ 2) ∧
    (Summable (fun i => a i • ψ i) → Tendsto a atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_350640