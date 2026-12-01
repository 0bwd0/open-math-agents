import Mathlib

/-!
# Lower asymptotic bounds for the derivative of Laguerre polynomials
[Source](https://mathoverflow.net/questions/109906)
-/

namespace OMA.S_mo_109906

open Polynomial

/-- The generalized Laguerre polynomial `L_d^{(1)}(x)` of degree `d` and order `α = 1`. -/
noncomputable def laguerre1 (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    C (((-1 : ℝ) ^ k * ((d + 1).choose (d - k) : ℝ)) / (k.factorial : ℝ)) * X ^ k

theorem main : ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ,
    (laguerre1 d).eval r = 0 →
    |(laguerre1 d).derivative.eval r| ≥ Real.sqrt ((Real.sqrt 6 - 2) * (d + 1)) := by
  sorry

end OMA.S_mo_109906
