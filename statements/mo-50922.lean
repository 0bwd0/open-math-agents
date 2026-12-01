import Mathlib

/-! # The surface x²y² + 1 = (x² + y²)z²
https://mathoverflow.net/questions/50922

Parametrize the conic fiber by t = D - b² C. For each parameter the
lift requires only rational square roots (including both signs).
-/
namespace OMA.S_mo_50922

def C (b t : ℚ) : ℚ := ((1-b^4)/t - t)/(2*b^2)
def D (b t : ℚ) : ℚ := ((1-b^4)/t + t)/2

theorem main : ∀ x y b : ℚ, x^2*y^2 + 1 = (x^2+y^2)*b^2 ↔
    (b^2 = 1 ∧ (x^2 = 1 ∨ y^2 = 1)) ∨
    (b ≠ 0 ∧ b^2 ≠ 1 ∧ ∃ t : ℚ, t ≠ 0 ∧ C b t ≠ 1 ∧
      D b t ^ 2 - b^4 * C b t ^ 2 = 1-b^4 ∧
      x^2 = (1+D b t)/(b^2*(1-C b t)) ∧
      y^2 = (1-D b t)/(b^2*(1-C b t))) := by sorry

end OMA.S_mo_50922
