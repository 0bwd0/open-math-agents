import Mathlib

/-!
# Evaluate $\int_\phi e^{tr(RM)} dR$ where $\phi$ is a set of all real orthonormal matrices of a certain size
[Source](https://mathoverflow.net/questions/428658)

For any $n \ge 1$, any real $n \times n$ matrix $M$, and the normalized Haar probability measure
$\mu$ on the real orthogonal group $O(n)$, we establish the fundamental symmetry, bi-orthogonal
invariance, and sharp two-sided bounds for the integral $I(M) = \int_{O(n)} e^{\operatorname{tr}(RM)} \, d\mu(R)$:
1. $I(M) = \int_{O(n)} \cosh(\operatorname{tr}(RM)) \, d\mu(R)$,
2. $I(U M V) = I(M)$ for all $U, V \in O(n)$,
3. $1 + \frac{\operatorname{tr}(M^T M)}{2n} \le I(M) \le \cosh\!\left(\sqrt{n \operatorname{tr}(M^T M)}\right)$.
-/

namespace OMA.S_mo_428658

open MeasureTheory

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ [MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
      [BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ)]
      (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (M : Matrix (Fin n) (Fin n) ℝ),
      (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ =
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.cosh (Matrix.trace (R.1 * M)) ∂μ) ∧
      (∀ U V : Matrix.orthogonalGroup (Fin n) ℝ,
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * (U.1 * M * V.1))) ∂μ =
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ) ∧
      (1 + Matrix.trace (M.transpose * M) / (2 * (n : ℝ)) ≤
        ∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ) ∧
      (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.1 * M)) ∂μ ≤
        Real.cosh (Real.sqrt ((n : ℝ) * Matrix.trace (M.transpose * M)))) := by
  sorry

end OMA.S_mo_428658
