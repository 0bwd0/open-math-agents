import Mathlib

/-!
# A congruence obstruction for x² + 25y²

The number of representations considered in the question is zero whenever
n is 2 or 3 modulo 5. Indeed x²+25y² can only be 0, 1, or 4 modulo 5.
No general representation-count formula is claimed.

Source: https://mathoverflow.net/questions/322231
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_322231

theorem main : ∀ x y : ℤ,
  (x^2 + 25*y^2) % 5 = 0 ∨ (x^2 + 25*y^2) % 5 = 1 ∨
  (x^2 + 25*y^2) % 5 = 4 := by sorry

end OMA.S_mo_322231