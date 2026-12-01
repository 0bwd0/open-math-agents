import Mathlib
/-! # Variations on a problem of S. Mazur
https://mathoverflow.net/questions/147322
-/
namespace OMA.S_mo_147322
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def plane (x : E) := (Submodule.span ℝ ({x} : Set E))ᗮ
noncomputable def area (K : Set E) (x : E) : ℝ := (MeasureTheory.volume {v : plane x | (v : E) ∈ K}).toReal
def body (K : Set E) : Set E := {x | x = 0 ∨ ‖x‖ ≤ area K x}
theorem main : ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K → Convex ℝ (body K) := by sorry
end OMA.S_mo_147322
