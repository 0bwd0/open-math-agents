import Mathlib

/-!
Source: https://mathoverflow.net/questions/240195
Formalization: AI-generated with Codex, submitted by @Genbox.

The tensor product of two finite-dimensional complex unitary operators is unitary. This verifies the finite-dimensional operator identity behind the question; decomposition of representations of noncompact groups is not formalized.
-/
namespace OMA.S_mo_240195

open Matrix
open scoped Kronecker

theorem main : ∀ (n m : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 → Vᴴ * V = 1 → V * Vᴴ = 1 →
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 ∧ (U ⊗ₖ V) * (U ⊗ₖ V)ᴴ = 1 := by sorry

end OMA.S_mo_240195