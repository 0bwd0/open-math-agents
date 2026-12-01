import Mathlib

/-!
# The minimum of the hexagonal cosine pattern

The unnormalized three-term hexagonal pattern proposed in the question has
minimum -3/2. With unit weights 1/√3, its minimum is therefore -√3/2.
The two arguments u,v represent the two independent linear phases. This does
not prove that the pattern is optimal among all choices in the question.

Source: https://mathoverflow.net/questions/209236
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_209236

theorem main : (∀ u v : ℝ, -(3:ℝ)/2 ≤ Real.cos u + Real.cos v + Real.cos (u+v)) ∧
  (∃ u v : ℝ, Real.cos u + Real.cos v + Real.cos (u+v) = -(3:ℝ)/2) := by sorry

end OMA.S_mo_209236