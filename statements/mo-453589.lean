import Mathlib

/-!
# Characteristic polynomials of the stated matrix maps

The question gives similarity and transpose-similarity as maps preserving
Hurwitz stability. For the special case α = 1, this verifies the underlying
spectral fact: both maps preserve the characteristic polynomial, in every
finite dimension. It does not attempt the classification requested.

Source: https://mathoverflow.net/questions/453589
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_453589

theorem main : ∀ (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (B : Matrix (Fin n) (Fin n) ℝ),
    (A.val⁻¹ * B * A.val).charpoly = B.charpoly ∧
    (A.val⁻¹ * B.transpose * A.val).charpoly = B.charpoly := by sorry

end OMA.S_mo_453589