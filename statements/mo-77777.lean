import Mathlib

/-!
# Iterating the Kumaraswamy distribution with b = 1

For the parameter b = 1 and a positive integer parameter a, the nth iterate
of the Kumaraswamy cdf is x raised to the power a^n. This gives a closed
formula for the iterates asked about in the question.

Source: https://mathoverflow.net/questions/77777
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_77777

theorem main : ∀ (a n : ℕ) (x : ℝ), 0 < a →
    ((fun t : ℝ => 1 - (1 - t ^ a) ^ (1 : ℕ))^[n]) x = x ^ (a ^ n) := by sorry

end OMA.S_mo_77777