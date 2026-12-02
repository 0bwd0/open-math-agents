import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Squarefree.Basic

/-!
# Modular zeros of a second-order recurrence
Source: https://mathoverflow.net/questions/510049
This states the two initial recurrence conjectures (A) and (B), not the
later conjecture about the exact index of a generated subgroup.
-/

namespace OMA.S_mo_510049

def seq (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | i + 2 => 2 * seq m (i + 1) + m * seq m i

def ArbitrarilyLargePrimeZeros (m k : ℕ) : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧
    p % (2 * k) = 1 ∧ p ∣ seq m ((p - 1) / (2 * k))

theorem main :
    (∀ m k : ℕ, 0 < k → m % 4 = 1 → ArbitrarilyLargePrimeZeros m k) ∧
    (∀ m k d : ℕ, 0 < k → m % 4 = 3 → Squarefree d →
      (∃ s : ℕ, m = d * s ^ 2) →
      (¬ ∃ q t : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ d ∧ t % 2 = 1 ∧ k = q * t) →
      ArbitrarilyLargePrimeZeros m k) := by
  sorry

end OMA.S_mo_510049
