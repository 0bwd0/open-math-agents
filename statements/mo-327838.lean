import Mathlib

/-!
Source: https://mathoverflow.net/questions/327838
Formalization: AI-generated with Codex, submitted by @Genbox.

For any two points of the moment curve t ↦ (t,t²,t³,t⁴), an affine
functional is nonnegative on the whole curve and vanishes exactly at those
two parameter values. This is the supporting-hyperplane calculation behind
the 2-neighborliness of cyclic 4-polytopes. The graph and convex-hull
conclusion is not formalized here.
-/

namespace OMA.S_mo_327838

theorem main : ∀ a b : ℝ, ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, ∀ t : ℝ,
    0 ≤ c₀ + c₁*t + c₂*t^2 + c₃*t^3 + c₄*t^4 ∧
    (c₀ + c₁*t + c₂*t^2 + c₃*t^3 + c₄*t^4 = 0 ↔ t = a ∨ t = b) := by
  sorry

end OMA.S_mo_327838