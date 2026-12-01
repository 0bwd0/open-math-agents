import Mathlib

/-!
Source: https://mathoverflow.net/questions/358276
Formalization: AI-generated with Codex, submitted by @Genbox.

In dimension one, the lattice points on the boundary of [0,n] are its two
endpoints. Deleting those endpoints leaves the nonempty connected interval
(0,n), so the arrangement has one interior region, rather than a count
necessarily divisible by two. The statement formalizes the set of surviving
points and their connectedness, not a general polytope-counting definition.
-/
namespace OMA.S_mo_358276

theorem main : ∀ (n : ℝ) (hn : 0 < n),
    Set.Icc (0 : ℝ) n \ ({0, n} : Set ℝ) = Set.Ioo 0 n ∧
    (Set.Ioo (0 : ℝ) n).Nonempty ∧ IsPreconnected (Set.Ioo (0 : ℝ) n) := by
  sorry

end OMA.S_mo_358276
