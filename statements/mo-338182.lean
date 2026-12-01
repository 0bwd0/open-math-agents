import Mathlib
/-! # Bounds for a divisor sum below the greatest prime factor of an odd perfect number
https://mathoverflow.net/questions/338182 -/
namespace OMA.S_mo_338182
open Finset

def gpf (n : ℕ) := n.primeFactors.sup id

def g (n : ℕ) := ∑ d ∈ n.divisors.filter (· < gpf n), d

theorem main : ∀ n : ℕ, 1 < n → Odd n → n.Perfect →
    (1 + ∑ q ∈ n.primeFactors.erase (gpf n), q) ≤ g n ∧
    g n * (∑ i ∈ range (n.factorization (gpf n) + 1), gpf n ^ i) ≤ 2 * n := by sorry
end OMA.S_mo_338182
