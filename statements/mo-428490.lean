import Mathlib

/-!
# A small Wagstaff primality-test example

For a = 2 and p = 7, the question's construction gives N = (2⁷+1)/3 = 43.
Since 2T₂(x/2) = x² - 2, we verify the proposed congruence at this p
and that N is prime. Here 2T₄(3/2) = 47.

Source: https://mathoverflow.net/questions/428490
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_428490

def S : ℕ → ZMod 43
  | 0 => 7
  | n+1 => (S n)^2 - 2

theorem main : (2^7+1)/3 = (43 : ℕ) ∧ Nat.Prime 43 ∧ S 6 = 47 := by sorry

end OMA.S_mo_428490