import Mathlib

/-!
Within quadratic polynomials, the displayed boundary conditions in the
question force the solution to be affine. Conversely every affine polynomial
satisfies those boundary conditions.

Source: https://mathoverflow.net/questions/231626
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231626

def H (a b c d e f x y : ℝ) : ℝ := a+b*x+c*y+d*x^2+e*x*y+f*y^2

theorem main : ∀ (a b c d e f u v : ℝ),
    ((deriv (deriv (fun y => H a b c d e f u y)) 0 = 0 ∧
      deriv (fun x => deriv (fun y => H a b c d e f x y) 0) u = 0 ∧
      deriv (deriv (fun x => H a b c d e f x v)) 0 = 0) ↔
      d = 0 ∧ e = 0 ∧ f = 0) := by sorry

end OMA.S_mo_231626