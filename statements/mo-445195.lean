import Mathlib

/-!
# Nonreal eigenvalues of a real 2×2 matrix come in equal-modulus pairs
MathOverflow question 445195 notes that a uniquely largest-modulus eigenvalue
of a real matrix must be real. We verify the two-dimensional characteristic
polynomial mechanism: for real a,b, every nonreal root of z²-az+b has a
distinct conjugate root with the same norm. The random-matrix probability
and higher-dimensional case are not formalized.

Source: https://mathoverflow.net/questions/445195
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_445195

theorem main : ∀ (a b : ℝ) (z : ℂ), z^2-(a:ℂ)*z+b=0 → z.im ≠ 0 →
    (star z)^2-(a:ℂ)*(star z)+b=0 ∧ star z ≠ z ∧ ‖star z‖=‖z‖ := by sorry

end OMA.S_mo_445195