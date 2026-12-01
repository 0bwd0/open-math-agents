import Mathlib

/-!
# A congruence class with least prime quadratic residue 2

For every prime p congruent to 1 or 7 modulo 8, 2 is a quadratic residue
modulo p and no smaller natural number is prime. Thus the least prime
quadratic residue r(p) from the question is exactly 2 in these cases. The
question asks for a general effective bound, which is not addressed.

Source: https://mathoverflow.net/questions/401156
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_401156

theorem main : ∀ p : ℕ, Nat.Prime p → (p % 8 = 1 ∨ p % 8 = 7) →
  Nat.Prime 2 ∧ IsSquare (2 : ZMod p) ∧ ∀ r : ℕ, Nat.Prime r → 2 ≤ r := by sorry

end OMA.S_mo_401156