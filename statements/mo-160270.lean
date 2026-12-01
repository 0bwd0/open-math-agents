import Mathlib

namespace OMA.S_mo_160270

/-- https://mathoverflow.net/questions/160270
In characteristic p, when the degree parameter d equals p, the sum of the
p-th powers of binary forms vanishes exactly when the sum of the forms
vanishes. This simplifies the defining equation in that special case; it
does not count coprime tuples or evaluate the requested ratio.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
    (f : Fin n → MvPolynomial (Fin 2) (ZMod p)),
    (∑ i, (f i) ^ p = 0) ↔ (∑ i, f i = 0) := by
  sorry

end OMA.S_mo_160270