import Mathlib

/-!
# The optimal constant majorant

For degree N = 0 in the question, the best trigonometric polynomial is the
constant 1/2. It majorizes |{x}-1/2| on the interval, and every constant
majorant is at least 1/2. Thus its integral over [0,1] is also minimal.
Higher degrees are not addressed.

Source: https://mathoverflow.net/questions/417353
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_417353

theorem main : (∀ x : ℝ, |Int.fract x - 1/2| ≤ 1/2) ∧
  (∀ c : ℝ, (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Int.fract x - 1/2| ≤ c) → 1/2 ≤ c) := by sorry

end OMA.S_mo_417353