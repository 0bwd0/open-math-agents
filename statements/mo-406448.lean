import Mathlib
/-! # Upper bound for the complex Beta function
Source: https://mathoverflow.net/questions/406448

An explicit bound involving only the imaginary parts, uniform in the two real parts.
-/
namespace OMA.S_mo_406448
theorem main : ∀ s z : ℂ, 0 < s.re → s.re < 1 → 0 < z.re → z.re < 1 → 10 < s.im → 10 < z.im →
    ‖Complex.Gamma s * Complex.Gamma z / Complex.Gamma (s+z)‖ ≤ (s.im + z.im + 3)^2 / (s.im * z.im) := by sorry
end OMA.S_mo_406448
