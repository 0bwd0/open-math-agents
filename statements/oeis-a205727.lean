import Mathlib

/-! # A205727: Number of odd semiprimes <= n^2
Source: https://oeis.org/A205727

The Goldbach implication, with the range made precise: for positive j the odd-prime version starts at j = 3 (4 = 2 + 2 does not qualify). For signed integers the criterion is symmetric.
-/
namespace OMA.S_oeis_a205727

def Goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

def OddSemiprime (m : ℤ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd (p * q) ∧ m = (p : ℤ) * q

theorem main : Goldbach → ∀ j : ℤ,
    (∃ k : ℤ, OddSemiprime (j ^ 2 - k ^ 2)) ↔ 3 ≤ j.natAbs := by sorry

end OMA.S_oeis_a205727
