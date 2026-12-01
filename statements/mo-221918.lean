import Mathlib

/-!
For the p = 2 case of the quadratic-form estimate in the question, take a
real symmetric 2 × 2 matrix [[a,b],[b,c]] and independent uniform
Rademacher entries. The centered quadratic form has second moment 4b²,
which is at most twice the squared Frobenius norm of the matrix.

Source: https://mathoverflow.net/questions/221918
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_221918

def sign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

theorem main : ∀ a b c : ℝ,
    (∑ i : Fin 2, ∑ j : Fin 2,
      (a * sign i ^ 2 + 2 * b * sign i * sign j + c * sign j ^ 2 - (a + c)) ^ 2) / 4 = 4 * b ^ 2 ∧
    4 * b ^ 2 ≤ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2) := by sorry

end OMA.S_mo_221918