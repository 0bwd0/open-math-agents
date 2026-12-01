import Mathlib

/-!
# Cardinality of the sample space for coprime draws

The question states that, for N ≥ 3, the sample space of coprime integers
strictly between 1 and N inclusive has cardinality φ(N) − 1. We represent it
as the coprime integers below N with 1 removed; N itself is not coprime to N.
The equality is written without truncated subtraction.

Source: https://mathoverflow.net/questions/419943
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_419943

def omegaSet (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun a => n.Coprime a ∧ a ≠ 1

theorem main : ∀ n : ℕ, 3 ≤ n → (omegaSet n).card + 1 = Nat.totient n := by sorry

end OMA.S_mo_419943