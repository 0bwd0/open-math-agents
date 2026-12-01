import Mathlib

/-!
# First generalized Laguerre values at 1

Using the standard finite binomial formula for generalized Laguerre
polynomials, this computes the values for n=0,1,2 and the quotient for n=2,
for every positive integer parameter α. The general closed form asked for in
the question is not addressed.

Source: https://mathoverflow.net/questions/254941
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_254941

noncomputable def laguerre (a n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k * ((n+a).choose (n-k):ℝ) * x^k / (k.factorial:ℝ)

theorem main : ∀ a : ℕ, 0 < a →
  laguerre a 0 1 = 1 ∧ laguerre a 1 1 = a ∧
  laguerre a 2 1 = ((a:ℝ)^2+a-1)/2 ∧
  laguerre a 2 1 / laguerre a 1 1 = ((a:ℝ)^2+a-1)/(2*a) := by sorry

end OMA.S_mo_254941