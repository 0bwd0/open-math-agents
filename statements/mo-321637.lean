import Mathlib

/-!
# Eliminating the binary variables in a feasibility constraint

For fixed xᵢ and other parameters in the question, write pᵢ for the
parenthesized real expression in the first constraint. The binary variables
πᵢ can be chosen to make that constraint hold exactly when Σ max(0,pᵢ) ≥ t:
select precisely the nonnegative contributions. This eliminates the binary
variables from feasibility, although the remaining optimization may still
be nonconvex.

Source: https://mathoverflow.net/questions/321637
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_321637

theorem main : ∀ (n : ℕ) (p : Fin n → ℝ) (t : ℝ),
    (∃ π : Fin n → Bool, t ≤ ∑ i : Fin n, if π i then p i else 0) ↔
    t ≤ ∑ i : Fin n, max 0 (p i) := by sorry

end OMA.S_mo_321637