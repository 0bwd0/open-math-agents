import Mathlib

/-! # When a null uncountable set can be image of some increasing function with discontinuities on a dense countable set
https://mathoverflow.net/questions/477117

Obstruction for B: no closed null uncountable set (in particular not the Cantor set) is even the range of a strictly increasing map on an interval. -/
namespace OMA.S_mo_477117
open Set MeasureTheory

theorem main : ∀ S : Set ℝ, IsClosed S → volume S = 0 → ¬ S.Countable →
    ¬ ∃ (D : Set ℝ) (_ : D.OrdConnected) (_ : BddBelow D) (_ : BddAbove D)
      (f : D → ℝ), StrictMono f ∧ range f = S := by sorry
end OMA.S_mo_477117
