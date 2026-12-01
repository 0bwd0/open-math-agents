import Mathlib

/-!
# The rectangle case of the polygonal isoperimetric observation

The question recalls that a regular polygon optimizes the planar
isoperimetric ratio among polygons with the same number of sides. For a
rectangle with side lengths a,b>0, the square is the unique optimizer:
its perimeter squared is at least sixteen times its area, with equality
exactly when a=b.

Source: https://mathoverflow.net/questions/435255
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_435255

theorem main : ∀ a b : ℝ, 0 < a → 0 < b →
    16*a*b ≤ (2*(a+b))^2 ∧ ((2*(a+b))^2 = 16*a*b ↔ a=b) := by sorry

end OMA.S_mo_435255