import Mathlib

/-! # Unbounded reflected boundary-area ratios in each dimension at least three

Roland Bacher, “Maximum of a function on d-dimensional convex compact sets”.
https://mathoverflow.net/questions/60191/

For each fixed dimension d = k+3, the supremum of Bacher's ratio over centered
convex bodies is infinite. The two-dimensional maximum is a separate question.
Hausdorff (d−1)-measure counts precisely the boundary points whose reflection
is outside the body or in its interior. The first-moment condition states that
these full-dimensional compact bodies have volume centroid zero.
-/

namespace OMA.S_mo_60191
open MeasureTheory Set

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k+3))

theorem main : ∀ (k : ℕ) (r : ℝ), ∃ C : Set (E k),
    IsCompact C ∧ Convex ℝ C ∧ (0 : E k) ∈ interior C ∧
    (∫ x in C, x) = 0 ∧
    0 < (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∈ interior C}).toReal ∧
    r < (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∉ C}).toReal /
      (μH[(k : ℝ)+2] {p ∈ frontier C | -p ∈ interior C}).toReal := by sorry

end OMA.S_mo_60191
