import Mathlib

/-!
# Energy balance for the Van der Pol example
MathOverflow question 307496 discusses the Van der Pol system
x'=y-(x³-x), y'=-x. For the energy (x²+y²)/2 we verify the Lie derivative
x²(1-x²): it is nonnegative when |x|≤1 and nonpositive when |x|≥1. This is
an energy calculation, not a classification of algebraic limit cycles.

Source: https://mathoverflow.net/questions/307496
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_307496

theorem main : ∀ x y : ℝ,
    x*(y-(x^3-x))+y*(-x) = x^2*(1-x^2) ∧
    (|x| ≤ 1 → 0 ≤ x^2*(1-x^2)) ∧
    (1 ≤ |x| → x^2*(1-x^2) ≤ 0) := by sorry

end OMA.S_mo_307496