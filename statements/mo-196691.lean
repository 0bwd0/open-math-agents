import Mathlib

/-!
# A primitive matrix for x³ - x - 1

The question asks for primitive nonnegative integer matrices with prescribed
characteristic polynomials, including (x³-x-1)(x-1)^k. This gives an
explicit example for k = 0, and verifies that its fifth power is positive.

Source: https://mathoverflow.net/questions/196691
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_196691

def M : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0; 0,0,1; 1,1,0]

theorem main : (∀ i j, 0 ≤ M i j ∧ 0 < (M^5) i j) ∧
    M.charpoly = Polynomial.X^3 - Polynomial.X - 1 := by sorry

end OMA.S_mo_196691