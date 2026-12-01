import Mathlib
/-! # A289193: Number of ways to represent prime(n)^3 as a sum of 3 distinct primes
https://oeis.org/A289193 -/
namespace OMA.S_oeis_a289193
open Finset
/-- Unordered representations, recorded in strictly increasing order. -/
def reps (m : ℕ) := (((range (m+1)) ×ˢ ((range (m+1)) ×ˢ (range (m+1)))).filter fun t => t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1+t.2.1+t.2.2=m)
/-- Quadratic-time pair search, using sharp upper bounds from the ordering. -/
def countPairs (m : ℕ) := (((range ((m+2)/3)) ×ˢ (range (m+1))).filter fun t => t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2 ∧ t.1 + 2*t.2 < m ∧ (m-t.1-t.2).Prime).card
theorem main : ∀ n : ℕ, let m := (Nat.nth Nat.Prime n)^3; (reps m).card = countPairs m := by sorry
end OMA.S_oeis_a289193
