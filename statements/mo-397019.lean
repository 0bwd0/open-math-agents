import Mathlib
/-! # Distribution of unbiased estimator of covariance matrix with missing values
https://mathoverflow.net/questions/397019 -/
namespace OMA.S_mo_397019
open MeasureTheory
abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Mask (m : ℕ) := Fin m → Bool
abbrev Row (m : ℕ) := Mask m × Vec m
noncomputable def y {m : ℕ} (r : Row m) (j : Fin m) : ℝ := if r.1 j then r.2 j else 0
noncomputable def empirical {n m : ℕ} (r : Fin n → Row m) (j k : Fin m) : ℝ := (∑ i, y (r i) j * y (r i) k) / n
noncomputable def est {n m : ℕ} (p : ℝ) (r : Fin n → Row m) (j k : Fin m) : ℝ := (if j = k then p⁻¹ - (p^2)⁻¹ else 0) * empirical r j k + (p^2)⁻¹ * empirical r j k
noncomputable def phase (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
noncomputable def kernel {n m : ℕ} (p : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (s : Mask m) (x : Vec m) : ℂ := phase (∑ j, ∑ k, if s j && s k then (T j k / (n : ℝ)) * (if j = k then p⁻¹ else (p^2)⁻¹) * x j * x k else 0)
theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (p : ℝ), 0 < p → p < 1 → ∀ (b : Measure Bool) [IsProbabilityMeasure b], b.real {true} = p → b.real {false} = 1-p → ∀ (μ : Measure (Vec m)) [IsProbabilityMeasure μ], (∀ j, ∫ x, x j ∂μ = 0) → (∀ j, Integrable (fun x : Vec m => (x j)^2) μ) → ∀ T : Matrix (Fin m) (Fin m) ℝ,
  (∫ r, phase (∑ j, ∑ k, T j k * est p r j k) ∂Measure.pi (fun _ : Fin n => (Measure.pi (fun _ : Fin m => b)).prod μ)) = (∑ s : Mask m, (↑(∏ j, if s j then p else 1-p) : ℂ) * ∫ x, kernel (n := n) p T s x ∂μ)^n := by sorry
end OMA.S_mo_397019
