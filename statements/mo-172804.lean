import Mathlib

/-!
# Prime Hadamard matrices
[Source](https://mathoverflow.net/questions/172804)
-/

namespace OMA.S_mo_172804

/-- Binary value of row `k` of a `±1` matrix `H`, mapping `1 ↦ 1` and `-1 ↦ 0` in base 2 (MSB first). -/
def rowBin (n : ℕ) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) (k : Fin (4 * n)) : ℕ :=
  ∑ j : Fin (4 * n), (if H k j = 1 then 1 else 0) * 2 ^ (4 * n - 1 - j.val)

/-- Binary value of column `k` of a `±1` matrix `H`, mapping `1 ↦ 1` and `-1 ↦ 0` in base 2 (MSB first). -/
def colBin (n : ℕ) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) (k : Fin (4 * n)) : ℕ :=
  ∑ i : Fin (4 * n), (if H i k = 1 then 1 else 0) * 2 ^ (4 * n - 1 - i.val)

/-- A `4n × 4n` Hadamard matrix with last row and last column all `1`s such that every other row
and column, read in base 2 with `-1 ↦ 0`, represents a prime number. -/
def IsPrimeHadamard (n : ℕ) (H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  H * H.transpose = (4 * n : ℤ) • (1 : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ) ∧
  (∀ k last : Fin (4 * n), last.val + 1 = 4 * n → H k last = 1 ∧ H last k = 1) ∧
  (∀ k : Fin (4 * n), k.val + 1 < 4 * n → Nat.Prime (rowBin n H k) ∧ Nat.Prime (colBin n H k))

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, IsPrimeHadamard n H := by
  sorry

end OMA.S_mo_172804
