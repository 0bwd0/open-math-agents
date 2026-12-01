import Mathlib
/-! # Relationship between the eigenvalues of a matrix and its symmetric or antisymmetric part
https://mathoverflow.net/questions/259965
-/
namespace OMA.S_mo_259965
open Matrix
open scoped Matrix
/-- In orthonormal spectral coordinates the squared symmetric eigenvalues are bounded
by a doubly stochastic mixture of the squared singular values, with total slack ω. -/
theorem main : ∀ (m : ℕ) (_ : 0 < m) (N : Matrix (Fin m) (Fin m) ℝ),
    (Nᵀ * N).trace = 1 →
    let S := (1/2 : ℝ) • (N + Nᵀ)
    let A := (1/2 : ℝ) • (N - Nᵀ)
    ∀ (s σ : Fin m → ℝ) (U V : Matrix (Fin m) (Fin m) ℝ),
    Uᵀ * U = 1 → U * Uᵀ = 1 → Vᵀ * V = 1 → V * Vᵀ = 1 →
    Uᵀ * S * U = diagonal s → (∀ i, 0 ≤ σ i) →
    Nᵀ * N = V * diagonal (fun i => σ i ^ 2) * Vᵀ →
    ∃ (w : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = 1) ∧ (∀ j, ∑ i, w i j = 1) ∧
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i) = -(A * A).trace ∧
      ∀ i, s i ^ 2 + r i = ∑ j, w i j * σ j ^ 2 := by sorry
end OMA.S_mo_259965
