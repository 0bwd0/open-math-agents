import Mathlib

/-!
# The exact-additivity case over F₂

In the bijective setting of the question, if the additive relation holds
for every pair x,y (the probability-one case), the map is an invertible
F₂-linear map. This does not address the quantitative positive-probability
case of the conjecture.

Source: https://mathoverflow.net/questions/123940
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_123940

theorem main : ∀ (n : ℕ) (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)),
  Function.Bijective f → (∀ x y, f (x+y) = f x + f y) →
  ∃ L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), ∀ x, L x = f x := by sorry

end OMA.S_mo_123940