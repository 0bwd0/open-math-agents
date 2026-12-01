import Mathlib

/-!
# The mean-zero projection on two points

For |X| = 2, the projection in the question is a contraction for every
real normed space Y, without a Hilbert-space assumption. It is sharp on
vectors of the form (x,-x); in a nontrivial space its operator norm is 1.
The characterization for larger X is not addressed.

Source: https://mathoverflow.net/questions/243941
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_243941

theorem main : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y],
  (∀ x y : Y, ‖(1/2:ℝ) • (x-y)‖^2 + ‖(1/2:ℝ) • (y-x)‖^2 ≤ ‖x‖^2 + ‖y‖^2) ∧
  (∀ x : Y, ‖(1/2:ℝ) • (x-(-x))‖^2 + ‖(1/2:ℝ) • (-x-x)‖^2 = ‖x‖^2 + ‖-x‖^2) := by sorry

end OMA.S_mo_243941