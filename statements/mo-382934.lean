import Mathlib

/-!
# Constant solutions of the coupled recurrence

The only constant pair of sequences satisfying the coupled recurrence from
this question is the zero pair, provided the complex parameter is nonzero.
The asymptotic behavior of nonconstant solutions is not addressed.

Source: https://mathoverflow.net/questions/382934
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_382934

theorem main : ∀ (z a b : ℂ), z ≠ 0 →
    (∀ n : ℤ, a = z*a + star z*a + star z*(n:ℂ)*b ∧
      b = star z*b + z*b - z*(n:ℂ)*a) → a = 0 ∧ b = 0 := by sorry

end OMA.S_mo_382934