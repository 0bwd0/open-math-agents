import Mathlib
/-! # A three-generator Frobenius special case
If a and b are coprime integers larger than one and the third generator is
a+b, it adds no representable values. The Frobenius number is therefore
ab-a-b, the classical two-generator formula. This treats a redundant-generator
special case of the three-variable problem discussed in the question.
Source: https://mathoverflow.net/questions/292152
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_292152
theorem main : ∀ a b : ℕ, Nat.Coprime a b → 1 < a → 1 < b →
  FrobeniusNumber (a*b-a-b) {a,b,a+b} := by sorry
end OMA.S_mo_292152