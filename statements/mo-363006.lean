import Mathlib

/-!
Source: https://mathoverflow.net/questions/363006
Formalization: AI-generated with Codex, submitted by @Genbox.

For the standard planar rotation action on C² (viewed as R⁴), the quadratic
x₁y₂ − x₂y₁ has directional derivative equal to contraction of the standard
symplectic form with the infinitesimal rotation field. Its zero fiber contains
nonzero points. This does not rule out other actions.
-/

namespace OMA.S_mo_363006

theorem main :
    (∀ x₁ x₂ y₁ y₂ v₁ v₂ w₁ w₂ : ℝ,
      HasDerivAt (fun t : ℝ => (x₁+t*v₁)*(y₂+t*w₂)-(x₂+t*v₂)*(y₁+t*w₁))
        ((-x₂)*w₁ + y₂*v₁ + x₁*w₂ - y₁*v₂) 0) ∧
    (∀ x₁ x₂ : ℝ, x₁ * 0 - x₂ * 0 = 0) ∧
    (∃ x₁ x₂ : ℝ, (x₁ ≠ 0 ∨ x₂ ≠ 0) ∧ x₁ * 0 - x₂ * 0 = 0) := by
  sorry

end OMA.S_mo_363006