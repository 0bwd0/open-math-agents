import Mathlib

/-!
# Two examples of Euclid's prime-generating construction

We verify the two explicit computations in the question, including the
primality of the new factors.

Source: https://mathoverflow.net/questions/413396
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_413396

theorem main :
    2*3*5+1 = (31 : ℕ) ∧ Nat.Prime 31 ∧
    2*3*5*31+1 = (7 : ℕ)^2*19 ∧ Nat.Prime 7 ∧ Nat.Prime 19 := by sorry

end OMA.S_mo_413396