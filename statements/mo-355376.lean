import Mathlib
/-! # Estimates on norm Hessian Matrix
https://mathoverflow.net/questions/355376 -/
namespace OMA.S_mo_355376
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def hess (n : ℕ) (u : E n → ℝ) (x : E n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem main : ∀ (n : ℕ), 0 < n → ∀ (Ω : Set (E n)), IsOpen Ω → ∀ (u : E n → ℝ),
    (∀ x ∈ Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x) →
    ∀ (K ε : ℝ), 0 < ε →
    (∀ x ∈ Ω, ∀ v : E n, -(Real.sqrt (1 + K^2) / ε) * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ u) x v v) →
    ∀ x ∈ Ω, 1 ≤ ε * Real.sqrt (∑ i, ∑ j, (hess n u x i j)^2) := by sorry
end OMA.S_mo_355376
