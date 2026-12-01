import Mathlib

/-!
# A discriminant bound for the modular-root question

If z is a square root of rt modulo T and M+2z is divisible by T, then T
must divide M²-4rt. When that discriminant is nonzero, the absolute value
of T cannot exceed its absolute value. This is an unconditional necessary
condition for the first modular relation in the question; the separate
size and algorithmic questions are not addressed.

Source: https://mathoverflow.net/questions/339085
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_339085

theorem main : ∀ r t M T z : ℤ, T ∣ z^2-r*t → T ∣ M+2*z →
  T ∣ M^2-4*r*t ∧
  (M^2-4*r*t ≠ 0 → T.natAbs ≤ (M^2-4*r*t).natAbs) := by sorry

end OMA.S_mo_339085