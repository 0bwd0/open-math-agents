import Mathlib

namespace OMA.S_mo_134083

/-- For an ellipse with semiaxes a≥b≥0, the standard linear map from
the unit circle has squared distance distortion between b² and a². Thus
for b>0 it gives the requested bi-Lipschitz constants in the ellipse
example. This does not settle the question for general convex curves.

Source: https://mathoverflow.net/questions/134083
Formalization: The linear map's two-sided squared-distance estimate. -/
theorem main : ∀ a b dx dy : ℝ, 0 ≤ b → b ≤ a →
    b^2*(dx^2+dy^2) ≤ (a*dx)^2+(b*dy)^2 ∧
    (a*dx)^2+(b*dy)^2 ≤ a^2*(dx^2+dy^2) := by
  sorry

end OMA.S_mo_134083