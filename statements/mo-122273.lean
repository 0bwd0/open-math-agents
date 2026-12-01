import Mathlib

/-! # Moment of Inertia of a Polygon
https://mathoverflow.net/questions/122273

Use orthonormal coordinates with the first edge on the positive horizontal axis.
The vertices of a counterclockwise fan triangle are then (0,0), (a,0), (b,c).
Its horizontal slice at height y runs between the two nonhorizontal edges.
-/
namespace OMA.S_mo_122273

theorem main : ∀ a b c : ℝ, 0 < a → 0 < c →
    (∫ y in (0:ℝ)..c, ∫ x in (b/c*y)..(a + (b-a)/c*y), x^2 + y^2) =
      (a*c) * (a^2 + (b^2 + c^2) + a*b) / 12 := by sorry

end OMA.S_mo_122273
