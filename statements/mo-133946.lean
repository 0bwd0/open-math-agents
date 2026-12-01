import Mathlib

namespace OMA.S_mo_133946

/-- The arithmetic part of the question: every natural number is a sum of at
    most four nonnegative integer squares, each no larger than the total.
    This does not assert that squares of these side lengths tile periodically.
    Source: https://mathoverflow.net/questions/133946
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ), ∃ a b c d : ℕ,
    a^2 + b^2 + c^2 + d^2 = n ∧
    a^2 ≤ n ∧ b^2 ≤ n ∧ c^2 ≤ n ∧ d^2 ≤ n := by
  sorry

end OMA.S_mo_133946
