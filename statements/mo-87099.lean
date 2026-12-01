import Mathlib

/-! # Singular vectors of ABᵀ versus BᵀA (final refined extraction question)
https://mathoverflow.net/questions/87099
-/
namespace OMA.S_mo_87099
open Matrix

abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

/-- The observed diagonalization in the last formulation of the question. -/
def Fits {d n : ℕ} (A : Mat d n) (U : Mat d d) (Q : Mat n n)
    (lam : Fin n → ℝ) (sig : Fin d → ℝ) : Prop :=
  (U.transpose * A) * (Q * diagonal lam * Q.transpose) * (A.transpose * U) = diagonal sig

/-- Even on orthonormal frames the target is not identifiable: keeping U itself fixed,
there is a second frame for exactly the same data. Thus a common invertible change
of coordinates depending only on U cannot remove the distinction. -/
theorem main : ∀ (d n : ℕ), 0 < n → n < d → ∀ (A : Mat d n) (U : Mat d d)
    (Q : Mat n n) (lam : Fin n → ℝ) (sig : Fin d → ℝ),
    U * U.transpose = 1 → Q.transpose * Q = 1 →
    (∀ i, 0 ≤ lam i) → (∀ i, 0 ≤ sig i) → A.transpose * A = 1 →
    Fits A U Q lam sig → ∃ A' : Mat d n, A'.transpose * A' = 1 ∧
      Fits A' U Q lam sig ∧ ∀ T : Mat d n →ₗ[ℝ] Mat d n, Function.Injective T →
        T (U.transpose * A') ≠ T (U.transpose * A) := by sorry
end OMA.S_mo_87099
