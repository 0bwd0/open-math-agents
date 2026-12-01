import Mathlib

/-!
# OEIS A291437: the least positive even coefficient at base three

Source: https://oeis.org/A291437
Author of the OEIS entry: Martin Renner, 2017-08-23.
OEIS text attribution: OEIS Foundation, CC BY-SA 4.0.
Project problem: https://lefttosolve.com/p/oeis-a291437

The source conjectures that 125050976086 is the smallest positive even k
for which k * 3^m + 1 is composite for every exponent m >= 0.
The source sequence has offset n = 1 and uses k = 2*n.  Natural-number
exponents below include zero.  Since k is positive and even, every
value k * 3^m + 1 is greater than one, so non-primality expresses
compositeness without introducing a separate convention at zero or one.

This file states the conjecture; the proof of main is intentionally omitted.
-/

namespace OMA.S_oeis_a291437

def proposedMinimum : ℕ := 125050976086

def IsCandidate (k : ℕ) : Prop :=
  0 < k ∧ Even k ∧ ∀ m : ℕ, ¬ Nat.Prime (k * 3 ^ m + 1)

theorem main :
    IsCandidate proposedMinimum ∧
      ∀ k : ℕ, IsCandidate k → proposedMinimum ≤ k := by
  sorry

end OMA.S_oeis_a291437
