import Mathlib

/-! # Bounds for the sum of the binomial coefficients over primes
https://mathoverflow.net/questions/311533 -/
namespace OMA.S_mo_311533

def primeSum (n : ℕ) : ℕ := ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, n.choose p

theorem main : ∀ n : ℕ, 3 ≤ n → n.choose (n / 3) ≤ primeSum n ∧
    primeSum n ≤ 2 ^ (n-1) + n.choose 2 := by sorry

end OMA.S_mo_311533
