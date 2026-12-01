import Mathlib

/-!
# Distance orderings for three points on a line

For the n = 3 case of the question, suppose the points are labeled in
increasing order. The outer distance is always largest, and the two inner
distances can occur in either order. Thus exactly two strict distance
orderings occur for this labeling.

Source: https://mathoverflow.net/questions/352785
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_352785

theorem main :
    (∀ a b c : ℝ, a < b → b < c → b - a ≠ c - b →
      b - a < c - a ∧ c - b < c - a ∧ (b - a < c - b ∨ c - b < b - a)) ∧
    (∃ a b c : ℝ, a < b ∧ b < c ∧ b - a < c - b) ∧
    (∃ a b c : ℝ, a < b ∧ b < c ∧ c - b < b - a) := by sorry

end OMA.S_mo_352785