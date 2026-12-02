import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Manhattan earth mover distance for heatmaps

Source: https://mathoverflow.net/questions/453086

On a 2×2 heatmap, split its cells into the two diagonals. The unit-grid
Manhattan earth mover distance is the larger of the two sums of absolute
mass discrepancies on these diagonals. The result applies to nonnegative
heatmaps of equal total mass, including probability heatmaps.

On a general rectangular unit grid, a potential is 1-Lipschitz for Manhattan
distance exactly when the potential difference across each adjacent pair is
at most one in absolute value. In the finite Kantorovich dual this reduces
a quadratic family of constraints to the grid edges. For the broader
sparse differential approach to earth mover distance, see
https://doi.org/10.1145/2601097.2601175.
-/

namespace OMA.S_mo_453086

open scoped BigOperators

/-- First index gives the diagonal, second index chooses a cell on it. -/
abbrev Cell := Bool × Bool

def coordinate (x : Cell) : ℝ × ℝ :=
  (if x.2 then 1 else 0, if x.1 = x.2 then 0 else 1)

def cost (x y : Cell) : ℝ :=
  if x = y then 0 else if x.1 = y.1 then 2 else 1

def Coupling (a b : Cell → ℝ) (plan : Cell → Cell → ℝ) : Prop :=
  (∀ x y, 0 ≤ plan x y) ∧ (∀ x, ∑ y, plan x y = a x) ∧ (∀ y, ∑ x, plan x y = b y)

def transportCost (plan : Cell → Cell → ℝ) : ℝ :=
  ∑ x, ∑ y, plan x y * cost x y

def discrepancy (a b : Cell → ℝ) (p : Bool) : ℝ :=
  ∑ i : Bool, |a (p, i) - b (p, i)|

def gridDist {m n : ℕ} (x y : Fin m × Fin n) : ℝ :=
  |(x.1.val : ℝ) - (y.1.val : ℝ)| + |(x.2.val : ℝ) - (y.2.val : ℝ)|

theorem main :
    (∀ x y : Cell, cost x y =
      |(coordinate x).1 - (coordinate y).1| + |(coordinate x).2 - (coordinate y).2|) ∧
    (∀ a b : Cell → ℝ, (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → (∑ x, a x) = (∑ x, b x) →
      IsLeast {c : ℝ | ∃ plan : Cell → Cell → ℝ, Coupling a b plan ∧ transportCost plan = c}
        (max (discrepancy a b false) (discrepancy a b true))) ∧
    (∀ (m n : ℕ) (f : Fin m × Fin n → ℝ),
      (∀ x y, gridDist x y = 1 → |f x - f y| ≤ 1) ↔
      (∀ x y, |f x - f y| ≤ gridDist x y)) := by
  sorry

end OMA.S_mo_453086
