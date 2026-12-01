import Mathlib
/-! # A386425: odd composites with the same powerful part as their divisor sum
https://oeis.org/A386425
-/
namespace OMA.S_oeis_a386425

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

/-- Prime exponents of the powerful part (singleton prime factors are removed). -/
def powerfulExponents (n p : ℕ) := if 2 ≤ n.factorization p then n.factorization p else 0

def member (n : ℕ) : Prop := Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ powerfulExponents (sigma n) = powerfulExponents n

theorem main : (∀ n, Odd n → Nat.Perfect n → member n) ∧
    (∀ n p, Odd n → p.Prime → ¬ p ∣ n → sigma n = p * n → member n) ∧
    ((∀ n, member n → ¬ IsSquare n) →
      (∀ n p, Odd n → p.Prime → Odd p → ¬ p ∣ n → sigma n ≠ p * n) ∧
      (∀ n, member n → Odd n ∧ sigma n % 4 = 2)) := by sorry
end OMA.S_oeis_a386425
