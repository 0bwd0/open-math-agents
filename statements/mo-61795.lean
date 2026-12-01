import Mathlib

/-!
# Symmetric functions factor through the first two elementary invariants

In two variables, equal sums and products imply that the pairs agree up to
permutation. Thus any symmetric function has the same value on both pairs,
the well-definedness step for F in the question when n=2. This does not
address regularity of F.

Source: https://mathoverflow.net/questions/61795
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_61795

theorem main : ∀ (f : ℝ → ℝ → ℝ), (∀ a b, f a b = f b a) →
  ∀ x₁ x₂ y₁ y₂, x₁+x₂=y₁+y₂ → x₁*x₂=y₁*y₂ →
  f x₁ x₂ = f y₁ y₂ := by sorry

end OMA.S_mo_61795