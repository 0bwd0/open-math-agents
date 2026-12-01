import Mathlib
/-! # Constructing equivalent algebraic expressions for matrix equations
https://mathoverflow.net/questions/109569
-/
namespace OMA.S_mo_109569
open Matrix Polynomial
noncomputable def shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℝ) := A + k • (1 : Matrix (Fin n) (Fin n) ℝ)
noncomputable def value {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (k : ℝ) : ℝ := x ⬝ᵥ (((shift A k)⁻¹ * A) *ᵥ x)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∀ k : ℝ, 0 < k → (shift A k).det ≠ 0) → MonotoneOn (value A x) (Set.Ioi 0) →
    ∃ p q : ℝ[X], ∀ k : ℝ, 0 < k → q.eval k = (shift A k).det ∧ q.eval k ≠ 0 ∧ value A x k = p.eval k / q.eval k := by sorry
end OMA.S_mo_109569
