import Mathlib

/-!
# A179290: Decimal expansion of the edge length of a regular icosahedron
# with circumscribed sphere of radius 1.

Source: https://oeis.org/A179290
Credit: @journeyseeker29-dotcom

The entry defines this constant as the edge length of a regular icosahedron whose
circumscribed sphere has radius 1, and records the closed form
sqrt(50 - 10*sqrt(5))/5 (equivalently csc(2*Pi/5)). We use the standard
coordinate model: the 12 vertices are the cyclic permutations of (0, ±1, ±φ)
with φ = (1 + sqrt(5))/2, then scale by the circumradius so that the vertices
lie on the unit sphere. Adjacent vertices in this model may be represented by
(0, 1, φ) and (1, φ, 0).

A later comment relating (10/3) times the constant to a 32-edge maximal-volume
polyhedron is not formalized here: the source text contradicts the face/edge
counts of the solid it describes, and a prior note already flags that issue.
-/

namespace OMA.S_oeis_a179290

/-- The golden ratio. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Circumradius of the unnormalized icosahedron with vertices the cyclic
permutations of `(0, ±1, ±goldenRatio)`. -/
noncomputable def standardCircumradius : ℝ :=
  Real.sqrt (1 + goldenRatio ^ 2)

/-- Edge length of that unnormalized model, as the distance between the
adjacent vertices `(0, 1, φ)` and `(1, φ, 0)`. -/
noncomputable def standardEdge : ℝ :=
  Real.sqrt ((0 - 1) ^ 2 + (1 - goldenRatio) ^ 2 + (goldenRatio - 0) ^ 2)

/-- Edge length of a regular icosahedron with circumscribed sphere of radius 1. -/
noncomputable def unitIcosahedronEdge : ℝ :=
  standardEdge / standardCircumradius

/-- The closed form recorded in the FORMULA section of the source. -/
theorem main : unitIcosahedronEdge = Real.sqrt (50 - 10 * Real.sqrt 5) / 5 := by
  sorry

end OMA.S_oeis_a179290
