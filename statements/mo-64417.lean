import Mathlib
/-! # Field of Values and Eigenvalues
https://mathoverflow.net/questions/64417
-/
namespace OMA.S_mo_64417
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
noncomputable def field {n : ℕ} (A : E n →L[ℂ] E n) : Set ℂ :=
  {z | ∃ x : E n, ‖x‖ = 1 ∧ inner ℂ x (A x) = z}
/-- The largest singular value, in its induced Euclidean norm characterization. -/
noncomputable def sigmaMax {n : ℕ} (A : E n →L[ℂ] E n) : ℝ := ‖A‖
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : E n →L[ℂ] E n) (μ : ℂ),
    (∃ v : E n, v ≠ 0 ∧ A v = μ • v) →
    Metric.infDist μ (frontier (field A)) ≤ sigmaMax A - ‖μ‖ := by sorry
end OMA.S_mo_64417
