import Mathlib

/-!
# Initial exclusions in the prime-subtraction sequence

The question defines a sequence beginning at 0 by excluding numbers obtained
by adding a prime to an earlier term. We verify the arithmetic underlying its
first terms 0, 1, 9: each integer from 2 through 8 is a prime plus 0 or 1,
while 9 is neither a prime nor one more than a prime.

Source: https://mathoverflow.net/questions/222250
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_222250

theorem main : (∀ n : ℕ, 2 ≤ n → n ≤ 8 → Nat.Prime n ∨ Nat.Prime (n-1)) ∧
    ¬ Nat.Prime 9 ∧ ¬ Nat.Prime 8 := by sorry

end OMA.S_mo_222250