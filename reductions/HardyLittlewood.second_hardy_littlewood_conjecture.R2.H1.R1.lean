import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1 of step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1
-- Credit: @Oceanswave

/-!
# 210-Wheel Discrepancy Sieve & Range `69 ≤ y ≤ 123` Discharge for the Second Hardy-Littlewood Conjecture

Reduces `OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H1` (the medium-interval
regime `69 ≤ y ≤ x ≤ 2 * y` with `x + y` prime, left open after the mod-30 wheel of `R2`
discharged `y ≤ 68`) by upgrading to the mod-210 wheel (`2 * 3 * 5 * 7`):

* `H1`: **210-Wheel Linear Upper Bound & Prime-Counting Discharge (`69 ≤ y ≤ 123`)** —
  1. For all `x ≥ 7` and `y : ℕ`, the exact discrepancy bound `35 * F(n) - 8 * n ∈ [-53, 45]`
     on the 210-coprime counting function `F` yields `π (x + y) ≤ π x + (8 * y + 98) / 35`.
  2. For every `y` with `69 ≤ y ≤ 123`, `(8 * y + 98) / 35 ≤ π y`, unconditionally closing all
     pairs `(x, y)` in `69 ≤ y ≤ 123`.
* `H2`: **Remaining Open Medium-Interval Core (`124 ≤ y`)** — pushes the lower threshold of the
  open medium-interval regime from `69` up to `124`.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1

open scoped Nat.Prime

/-- Global 210-wheel discrepancy bound `π (x + y) ≤ π x + (8 * y + 98) / 35` for `7 ≤ x`,
together with its discharge `(8 * y + 98) / 35 ≤ π y` on the full interval `69 ≤ y ≤ 123`. -/
def H1 : Prop :=
  (∀ x y : ℕ, 7 ≤ x → π (x + y) ≤ π x + (8 * y + 98) / 35) ∧
  (∀ y : ℕ, 69 ≤ y → y ≤ 123 → (8 * y + 98) / 35 ≤ π y)

/-- Remaining open medium-interval regime `124 ≤ y ≤ x ≤ 2 * y` with `(x + y).Prime`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 124 ≤ y → y ≤ x → x ≤ 2 * y → (x + y).Prime →
    π (x + y) ≤ π x + π y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H1 := by
  intro h1 h2 x y hy hle h2y hp
  by_cases h123 : y ≤ 123
  · exact (h1.1 x y (by omega)).trans (Nat.add_le_add_left (h1.2 y hy h123) (π x))
  · exact h2 x y (by omega) hle h2y hp

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1
