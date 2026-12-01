import Mathlib
/-! # Is there a nice way to invert this expression?
https://mathoverflow.net/questions/217725
-/
namespace OMA.S_mo_217725
open Polynomial
/-- Euler numerators, by the recurrence obtained by applying `q d/dq` to the defining quotient. -/
noncomputable def P : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => (1 + C (k : ℂ) * X) * P k + X * (1-X) * derivative (P k)

/-- The product of the half-root differences recovers x up to its unavoidable sign (equivalently its square is explicit). -/
theorem main : ∀ (n : ℕ) (x : ℂ) (z μ : Fin (n+1) → ℂ), (∀ j, z j ≠ 0) → (∀ j, μ j ^ 2 = z j + (z j)⁻¹ - 2) →
 (1-X)^(2*n+2) - C (x^2) * X * P (2*n+1) = ∏ j, ((1-C (z j)*X)*(1-C ((z j)⁻¹)*X)) →
 x^2 = (-1 : ℂ)^n * (∏ j, μ j)^2 / ((2*n+1).factorial : ℂ) := by sorry
end OMA.S_mo_217725
