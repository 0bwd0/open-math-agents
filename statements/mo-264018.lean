import Mathlib
/-! # Minkowski determinant inequality for 2×2 diagonal matrices
For two nonnegative diagonal matrices diag(a,b) and diag(c,d), the square root
of the determinant of their sum is at least the sum of the square roots of
their determinants. This is a finite-dimensional special case of the result
cited in the question.
Source: https://mathoverflow.net/questions/264018
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_264018
theorem main : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
  Real.sqrt (a*b)+Real.sqrt (c*d) ≤ Real.sqrt ((a+c)*(b+d)) := by sorry
end OMA.S_mo_264018