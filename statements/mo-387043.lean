import Mathlib
/-! # Eigenvalues of splitting scheme
Source: https://mathoverflow.net/questions/387043

A sufficient structural criterion is commutation of the two generators.
-/
namespace OMA.S_mo_387043
open scoped Matrix.Norms.L2Operator
open NormedSpace

theorem main : ∀ (n : ℕ) (_ : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ),
    A.IsHermitian → B.IsHermitian →
    (∀ t : ℝ, 0 ≤ t → ‖exp (t • (A + B))‖ ≤ 1) → Commute A B →
    ∀ t : ℝ, 0 ≤ t → ‖exp ((t / 2) • B) * exp (t • A) * exp ((t / 2) • B)‖ ≤ 1 := by sorry
end OMA.S_mo_387043
