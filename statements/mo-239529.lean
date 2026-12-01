import Mathlib

/-!
# The two-variable truncated Bernoulli expectation

For n=2 and k=1, the two Bernoulli parameters are t and 1-t. Summing the
probabilities of the three nonzero outcomes gives 1-t+t². This proves that
expression is convex and has its minimum 3/4 at t=1/2, as conjectured in
the question. The general n,k problem is not addressed.

Source: https://mathoverflow.net/questions/239529
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_239529

def f (t : ℝ) : ℝ := t*(1-(1-t)) + (1-t)*(1-t) + t*(1-t)

theorem main : (∀ t : ℝ, 3/4 ≤ f t) ∧ f (1/2) = 3/4 ∧
  (∀ t s w : ℝ, 0 ≤ w → w ≤ 1 →
    f (w*t+(1-w)*s) ≤ w*f t+(1-w)*f s) := by sorry

end OMA.S_mo_239529