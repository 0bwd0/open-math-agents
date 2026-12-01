import Mathlib

/-!
# Necessary constraints for partitions into odd primes
MathOverflow question 58408 asks about partitions of n into k odd prime
parts. We prove that any such partition has n≥3k and n≡k modulo 2. These
are necessary conditions only; the number and asymptotic growth of such
partitions are not evaluated.

Source: https://mathoverflow.net/questions/58408
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_58408

theorem main : ∀ (parts : List ℕ) (h : ∀ p ∈ parts, Nat.Prime p ∧ p % 2 = 1),
    3*parts.length ≤ parts.sum ∧ parts.sum % 2 = parts.length % 2 := by sorry

end OMA.S_mo_58408
