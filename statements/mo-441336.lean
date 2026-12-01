import Mathlib

namespace OMA.S_mo_441336

/-- A holomorphic-curve example for MathOverflow 441336: along the real curve
`z=t(cos θ+i sin θ)` on the complex graph `w=z²`, the initial velocity has
unit norm and the second derivative has norm 2, independent of direction.
The coordinate identities below do not formalize general submanifold
curvature or hyperplane intersections.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (θ : ℝ),
    let A := (Real.cos θ)^2 - (Real.sin θ)^2
    let B := 2*Real.sin θ*Real.cos θ
    (Real.cos θ)^2+(Real.sin θ)^2 = 1 ∧ (2*A)^2+(2*B)^2 = 4 ∧
    HasDerivAt (fun t : ℝ => A*t^2) 0 0 ∧
    HasDerivAt (fun t : ℝ => B*t^2) 0 0 ∧
    HasDerivAt (fun t : ℝ => 2*A*t) (2*A) 0 ∧
    HasDerivAt (fun t : ℝ => 2*B*t) (2*B) 0 := by
  sorry

end OMA.S_mo_441336
