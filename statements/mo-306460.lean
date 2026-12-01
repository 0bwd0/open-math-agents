import Mathlib
/-! # Approximating the mathematical expectation of the argmax of a Gaussian random vector
https://mathoverflow.net/questions/306460

A sufficient covariance structure is positive diagonal plus one factor. Conditional on the
factor and one residual, the strict winner event is a rectangle. Both moments therefore
require only two-dimensional quadrature and univariate normal distribution functions.
-/
namespace OMA.S_mo_306460
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable def residual {n : ℕ} (v : Fin (n+1) → ℝ≥0) (i : Fin (n+1)) := gaussianReal 0 (v i)
noncomputable def law {n : ℕ} (v : Fin (n+1) → ℝ≥0) := (gaussianReal 0 1).prod (Measure.pi (residual v))
noncomputable def score {n : ℕ} (m b : Fin (n+1) → ℝ) (w : ℝ × (Fin (n+1) → ℝ)) (i : Fin (n+1)) := m i + b i * w.1 + w.2 i
noncomputable def win {n : ℕ} (m b : Fin (n+1) → ℝ) (i : Fin (n+1)) := {w | ∀ j : Fin n, score m b w (i.succAbove j) < score m b w i}
noncomputable def prob {n : ℕ} (m b : Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ≥0) (i : Fin (n+1)) : ℝ := (∫⁻ z, ∫⁻ t, ∏ j : Fin n, residual v (i.succAbove j) (Iio (m i + b i*z+t - (m (i.succAbove j) + b (i.succAbove j)*z))) ∂residual v i ∂gaussianReal 0 1).toReal
noncomputable def mean {k : ℕ} (p : Fin k → ℝ) := ∑ i, ((i.val : ℝ)+1)*p i
noncomputable def varIdx {k : ℕ} (p : Fin k → ℝ) := ∑ i, (((i.val : ℝ)+1)-mean p)^2*p i
theorem main : ∀ (n : ℕ) (m b : Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ≥0), (∀ i, 0 < v i) →
    let p := fun i => (law v).real (win m b i)
    (∀ i, p i = prob m b v i) ∧ mean p = mean (prob m b v) ∧ varIdx p = varIdx (prob m b v) := by sorry
end OMA.S_mo_306460
