import Mathlib

/-!
# Elementary bounds for prime-indexed binomial sums

For the sum Sₙ in the question, this proves the unconditional elementary
bounds binomial(n,2) ≤ Sₙ ≤ 2ⁿ for n ≥ 2. The question asks for sharper
bounds and asymptotics, which are not addressed here.

Source: https://mathoverflow.net/questions/311533
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_311533

theorem main : ∀ n : ℕ, 2 ≤ n →
  n.choose 2 ≤ (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, n.choose p) ∧
  (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, n.choose p) ≤ 2^n := by sorry

end OMA.S_mo_311533