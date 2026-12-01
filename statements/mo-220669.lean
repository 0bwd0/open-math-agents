import Mathlib

/-!
# Computing a divisor modulus from one known residue

In the special case of the question where the target modulus M divides one
of the known prime powers q, N mod M can be obtained directly as
(N mod q) mod M. Equal residues modulo q therefore imply equal residues
modulo M. The general case and its algorithmic complexity are not addressed.

Source: https://mathoverflow.net/questions/220669
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_220669

theorem main : ∀ N N' q M : ℕ, M ∣ q →
  (N % q) % M = N % M ∧ (N' % q = N % q → N' % M = N % M) := by sorry

end OMA.S_mo_220669