import Mathlib
/-! # Concentration inequality for the maximum component of a multivariate Gaussian
Source: https://mathoverflow.net/questions/332325

A covariance-only upper bound is the trace of the covariance matrix, i.e. the sum of the marginal variances. -/
namespace OMA.S_mo_332325
open MeasureTheory ProbabilityTheory

theorem main : ∀ (d : ℕ) [NeZero d] (P : Measure (Fin d → ℝ)) [IsGaussian P],
    variance (fun x : Fin d → ℝ => Finset.univ.sup' Finset.univ_nonempty x) P ≤
      ∑ i : Fin d, variance (fun x : Fin d → ℝ => x i) P := by sorry
end OMA.S_mo_332325
