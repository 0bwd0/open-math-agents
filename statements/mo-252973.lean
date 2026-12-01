import Mathlib

/-!
# Exact two-coordinate approximation modulo a prime

For n = 2 in the question, if x₁ is nonzero, both congruences can be
satisfied with zero errors exactly when y₁x₂ = y₂x₁. This gives a precise
sufficient condition for the question's approximation problem, as zero
errors satisfy every positive error bound.

Source: https://mathoverflow.net/questions/252973
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_252973

theorem main : ∀ p : ℕ, Nat.Prime p → ∀ x₁ x₂ y₁ y₂ : ZMod p, x₁ ≠ 0 →
    ((∃ r : ZMod p, r*x₁ = y₁ ∧ r*x₂ = y₂) ↔ y₁*x₂ = y₂*x₁) := by sorry

end OMA.S_mo_252973