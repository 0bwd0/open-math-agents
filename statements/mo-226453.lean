import Mathlib

/-!
# Square-summability of moments of a point mass
MathOverflow question 226453 asks when the moments of a finite measure on
[-1,1] are square-summable. We settle the case of a unit point mass at t:
its moments are t^n, and their squares sum exactly when |t|<1. General
measures are not covered.

Source: https://mathoverflow.net/questions/226453
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_226453

theorem main : ∀ (t : ℝ), Summable (fun n : ℕ => |t^n|^2) ↔ |t| < 1 := by sorry

end OMA.S_mo_226453
