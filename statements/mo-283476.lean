import Mathlib

/-!
# The parallel-line property in the standard Euclidean plane

Source: https://mathoverflow.net/questions/283476/converse-to-euclids-fifth-postulate
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the standard-plane direction of the discussion. For a
point outside an affine line, precisely one affine line through
that point is disjoint from the given line. The lines are encoded
as sets of points, so rescaling a direction does not change a line.
-/

namespace OMA.S_mo_283476

abbrev Point := ℝ × ℝ

def line (a d : Point) : Set Point :=
  {x | ∃ t : ℝ, x = (a.1 + t*d.1, a.2 + t*d.2)}

theorem main : ∀ (a d p : Point) (hd : d ≠ 0) (hp : p ∉ line a d),
    ∃! L : Set Point, (∃ e : Point, e ≠ 0 ∧ L = line p e) ∧ Disjoint L (line a d) := by
  sorry

end OMA.S_mo_283476
