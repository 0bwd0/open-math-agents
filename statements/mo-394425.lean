import Mathlib

/-!
# Equations preserved by two maps to an elliptic curve
The question displays maps (x,y) ↦ (xⁿ,y) from y² = x³ⁿ + b and
(x,y) ↦ (x,yⁿ) from x³ = y²ⁿ − b to y² = x³ + b. We verify that
the maps preserve the defining equations over any field. This does not assert
that the maps are covers.

Source: https://mathoverflow.net/questions/394425
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_394425

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (x y b : K),
    (y^2 = x^(3*n) + b → y^2 = (x^n)^3 + b) ∧
    (x^3 = y^(2*n) - b → (y^n)^2 = x^3 + b) := by sorry

end OMA.S_mo_394425