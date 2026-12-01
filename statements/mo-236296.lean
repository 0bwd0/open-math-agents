import Mathlib

/-!
The second-moment recursion displayed in the question implies a uniform
bound on the time average of the absolute first moment. Writing xₙ for the
second moment, yₙ for the absolute first moment and C = α²+σ², telescoping
gives x_N + 2α∑_{n<N} yₙ = NC; since x_N ≥ 0, the sum is at most NC/(2α)
when α > 0. The result is a time-average bound, not a pointwise bound.

Source: https://mathoverflow.net/questions/236296
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236296

theorem main : ∀ (x y : ℕ → ℝ) (α C : ℝ),
    x 0 = 0 → (∀ n, 0 ≤ x n) →
    (∀ n, x (n + 1) = x n + C - 2 * α * y n) →
    ∀ N : ℕ, x N + 2 * α * (∑ n ∈ Finset.range N, y n) = (N : ℝ) * C ∧
      2 * α * (∑ n ∈ Finset.range N, y n) ≤ (N : ℝ) * C := by sorry

end OMA.S_mo_236296