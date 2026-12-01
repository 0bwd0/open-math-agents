import Mathlib

namespace OMA.S_mo_371552

/-- For the smooth Lagrangian `L(x,y,v)=(v-1)^2-(2π)^2(y-x)^2`, whose
velocity dependence is strictly convex and coercive, both `y=x` and
`y=x+sin(2πx)/(4π)` satisfy the Euler–Lagrange equation and the same endpoint
conditions. The second has positive derivative. This formalizes multiple
stationary monotone paths for MathOverflow 371552; minimizer existence and the
inverse-map regularity are not included.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let y : ℝ → ℝ := fun x => x + Real.sin (2*Real.pi*x)/(4*Real.pi)
    let dy : ℝ → ℝ := fun x => 1 + (1/2:ℝ)*Real.cos (2*Real.pi*x)
    y 0 = 0 ∧ y 1 = 1 ∧ y (1/4) ≠ 1/4 ∧
    (∀ x, HasDerivAt y (dy x) x ∧ (1/2:ℝ) ≤ dy x ∧
      HasDerivAt dy (-(Real.pi)*Real.sin (2*Real.pi*x)) x ∧
      -(Real.pi)*Real.sin (2*Real.pi*x) + (2*Real.pi)^2*(y x-x) = 0) := by
  sorry

end OMA.S_mo_371552