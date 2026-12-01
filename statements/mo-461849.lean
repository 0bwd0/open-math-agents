import Mathlib

/-!
# The arithmetic in the n = 680 example

The question gives a composite value F(680) = 3423 and notes that the
intermediate number 5101 - 1620 is 59². This checks those numerical
claims, including the totient calculation, using the two displayed inputs
5101 and 1620 from the question.

Source: https://mathoverflow.net/questions/461849
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_461849

theorem main : (5101 : ℕ) - 1620 = 59^2 ∧ Nat.Prime 59 ∧
    Nat.totient (5101 - 1620) + 1 = 3423 ∧ ¬ Nat.Prime 3423 := by sorry

end OMA.S_mo_461849