import Mathlib

/-!
# Scalar case of the star-algebra question

In the scalar algebra ℂ with its usual involution and positive cone,
`x* x` is the squared norm. This shows that the proposed bound for every
natural number forces x to vanish. The general Banach star-algebra question
is not addressed.

Source: https://mathoverflow.net/questions/363828
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_363828

theorem main : ∀ x : ℂ, (∀ n : ℕ, (n : ℝ) * Complex.normSq x ≤ 1) → x = 0 := by sorry

end OMA.S_mo_363828