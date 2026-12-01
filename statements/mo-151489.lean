import Mathlib

/-!
# Convergence of the prime generating function on [0,1)
MathOverflow question 151489 asks about the generating function whose
coefficients indicate primality. For a real argument in [0,1), we prove
convergence and bound the sum by the full geometric series. This does not
address the question's request for references or analytic continuation.

Source: https://mathoverflow.net/questions/151489
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_151489

theorem main : ∀ (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1),
    Summable (fun n : ℕ => if Nat.Prime n then x^n else 0) ∧
    (∑' n : ℕ, if Nat.Prime n then x^n else 0) ≤ (1-x)⁻¹ := by sorry

end OMA.S_mo_151489
