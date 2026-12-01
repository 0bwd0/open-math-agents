import Mathlib
/-! # Absolute coefficients of a geometric series
For the rational function 1/(1-rz) with |r|=1, its Taylor coefficients are
r^n and have absolute value 1. Their series is the rational function 1/(1-z)
on the open unit disk. This treats a concrete radius-one family in the question.
Source: https://mathoverflow.net/questions/350888
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_350888
theorem main : ∀ r z : ℂ, ‖r‖ = 1 → ‖z‖ < 1 →
  (∑' n : ℕ, (r^n)*(z^n)) = (1-r*z)⁻¹ ∧
  (∑' n : ℕ, (‖r^n‖ : ℂ)*(z^n)) = (1-z)⁻¹ := by sorry
end OMA.S_mo_350888