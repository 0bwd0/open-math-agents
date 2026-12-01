import Mathlib
/-! # A225518: Number of ways to express 2n+1 as p + 8*q, with p and q primes.
https://oeis.org/A225518 -/
namespace OMA.S_oeis_a225518

def reps (n : ℕ) := {z : ℕ × ℕ // z.1.Prime ∧ z.2.Prime ∧ z.1 + 8*z.2 = 2*n+1}

/-- Compute the representation count by a bounded single-prime search. -/
theorem main : ∀ n : ℕ, Nat.card (reps n) = ((Finset.range ((2*n+1)/8+1)).filter (fun q => q.Prime ∧ (2*n+1-8*q).Prime)).card := by sorry
end OMA.S_oeis_a225518
