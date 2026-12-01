import Mathlib
/-!
Source: https://mathoverflow.net/questions/233094
Formalization: AI-generated with Codex, submitted by @Genbox.
The two families of mixed curvature coefficients are transposes of one
another. This is a necessary algebraic condition, not a classification.
The hypotheses express the two standard skew symmetries and unit lengths.
-/
open scoped RealInnerProductSpace
namespace OMA.S_mo_233094
theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V → V → V → V) (x y : V) (f g : ℝ),
    ⟪x, x⟫ = 1 → ⟪y, y⟫ = 1 →
    R y x x = f • y → R x y y = g • x →
    R y x y = - R x y y →
    ⟪R y x x, y⟫ = -⟪x, R y x y⟫ → f = g := by
  sorry
end OMA.S_mo_233094