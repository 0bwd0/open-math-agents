import Mathlib
/-! # Algebraic approach to showing trigonometric equations have no solution
https://mathoverflow.net/questions/181283

For the displayed four-dimensional span the complement of the determinant hypersurface is a nonempty algebraically open set of regular parameters. The two derivative equations are written out in coordinates.
-/
namespace OMA.S_mo_181283
theorem main : (∃ a b c d : ℝ, a*d-b*c ≠ 0) ∧ ∀ a b c d : ℝ, a*d-b*c ≠ 0 → ¬ ∃ x y : ℝ,
  Real.cos x*(a*Real.cos y+b*Real.sin y)+Real.sin x*(c*Real.cos y+d*Real.sin y)=0 ∧
  -Real.sin x*(a*Real.cos y+b*Real.sin y)+Real.cos x*(c*Real.cos y+d*Real.sin y)=0 ∧
  Real.cos x*(-a*Real.sin y+b*Real.cos y)+Real.sin x*(-c*Real.sin y+d*Real.cos y)=0 := by sorry
end OMA.S_mo_181283
