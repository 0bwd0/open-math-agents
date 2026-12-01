import Mathlib

/-! # Forcing zero subset sums in zero characteristic
https://mathoverflow.net/questions/371218

A bounded lattice walk criterion: if the prefix sums of a list of real
vectors have integral coordinates in a box with fewer lattice points than
there are prefixes (including the empty prefix), some nonempty sublist sums
to zero. The subset can even be chosen as an interval of indices.
-/
namespace OMA.S_mo_371218

open Finset

theorem main : ∀ (d k M : ℕ), 0 < d → 0 < M → M ^ d ≤ k →
    ∀ b : ℕ → (Fin d → ℝ),
    (∀ t ≤ k, ∀ j : Fin d, ∃ z : ℕ, z < M ∧
      (∑ i ∈ range t, b i) j = (z : ℝ)) →
    ∃ l r : ℕ, l < r ∧ r ≤ k ∧ (∑ i ∈ Ico l r, b i) = 0 := by sorry

end OMA.S_mo_371218
