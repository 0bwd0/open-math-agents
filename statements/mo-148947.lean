import Mathlib

/-! # Continuity of minimizer of a function with respect to another variable
Source: https://mathoverflow.net/questions/148947
-/
namespace OMA.S_mo_148947

/-- A sufficient condition is attainment with uniform quadratic growth away from the minimizer, and a Lipschitz coefficient of the parameter. -/
theorem main : ∀ (m : ℕ) (_ : 0 < m) (g h : EuclideanSpace ℝ (Fin m) → ℝ),
    Differentiable ℝ g → Differentiable ℝ h →
    ∀ (L c : ℝ), 0 ≤ L → 0 < c →
    (∀ x y, |g x - g y| ≤ L * dist x y) →
    (∀ w : ℝ, ∃ a, ∀ x, w * g a + h a + c * (dist a x)^2 ≤ w * g x + h x) →
    ∃ s : ℝ → EuclideanSpace ℝ (Fin m), Continuous s ∧
      ∀ w, ∀ x, (∀ y, w * g x + h x ≤ w * g y + h y) ↔ x = s w := by sorry

end OMA.S_mo_148947
