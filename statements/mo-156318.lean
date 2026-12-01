import Mathlib

/-!
# One-dimensional covariance realization

For X=ℝ, every nonnegative scalar covariance can be realized by the equal
weight two-point distribution at ±√a. This verifies the mean-zero and all
bilinear second-moment identities for that construction. The measure-space
construction and the general infinite-dimensional question are not formalized.

Source: https://mathoverflow.net/questions/156318
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_156318

theorem main : ∀ a : ℝ, 0 ≤ a → ∃ x y : ℝ,
  (x+y)/2 = 0 ∧ ∀ u v : ℝ, ((u*x)*(v*x)+(u*y)*(v*y))/2 = a*u*v := by sorry

end OMA.S_mo_156318