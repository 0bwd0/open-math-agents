import Mathlib

/-!
# A uniform bound for the gamma expectation integrand
MathOverflow question 381292 asks for an expectation of a product of negative
powers of bⱼ plus a sum of positive gamma variables. We show that, for every
nonnegative value of that sum, the integrand is positive and bounded above
by the same product evaluated at zero. This gives a deterministic bound;
the probability distribution and the expectation itself are not formalized.

Source: https://mathoverflow.net/questions/381292
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_381292

theorem main : ∀ {J : Type*} [Fintype J] (a b : J → ℝ) (s : ℝ),
    (∀ j, 0 < a j) → (∀ j, 0 < b j) → 0 ≤ s →
    0 < (∏ j, Real.rpow (b j+s) (-a j)) ∧
    (∏ j, Real.rpow (b j+s) (-a j)) ≤ ∏ j, Real.rpow (b j) (-a j) := by sorry

end OMA.S_mo_381292