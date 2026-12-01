import Mathlib
/-! # Example showing that area is discontinuous in the 2-variation seminorm
https://mathoverflow.net/questions/89446 -/
namespace OMA.S_mo_89446
open Filter
open scoped ContDiff Topology
/-- For a closed smooth path the signed area is the line integral of x dy.
The partition bounds express convergence to zero in 2-variation. -/
theorem main : ∃ x y : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (x n) ∧ ContDiff ℝ ∞ (y n) ∧
    x n 0 = x n 1 ∧ y n 0 = y n 1 ∧ 1 ≤ ∫ t in (0:ℝ)..1, x n t * deriv (y n) t) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (m : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = 0 → t m = 1 →
      ∑ i ∈ Finset.range m, ((x n (t (i+1)) - x n (t i))^2 + (y n (t (i+1)) - y n (t i))^2) ≤ ε^2 := by sorry
end OMA.S_mo_89446
