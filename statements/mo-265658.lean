import Mathlib

/-!
A star with k ≥ 2 leaves has k two-vertex blocks, each containing exactly one cut vertex, and n = k + 1 vertices. This proves the strict inequality asked in MO 265658 for this infinite family of connected graphs.
Source: https://mathoverflow.net/questions/265658
-/
namespace OMA.S_mo_265658

theorem main : ∀ (k : ℕ) (hk : 2 ≤ k),
    2 * (k : ℝ) < ((k : ℝ) + 1) ^ ((281 : ℝ) / 100) := by
  sorry
end OMA.S_mo_265658
