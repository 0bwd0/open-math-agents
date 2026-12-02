import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral annuli and mean log determinants for sums of two unitaries

Source: https://mathoverflow.net/questions/401313

The source describes an apparent uniform disk for eigenvalues of fixed-length sums of
independent Haar unitary matrices. For two summands, the larger coefficient produces an
explicit deterministic spectral gap. For coefficients of equal size, an exact mean identity
still distinguishes the eigenvalues from a uniform disk in the large-dimension limit.
The finite-dimensional results below require no distributional assumptions on the unitaries.
The phase lower bound also allows a general matrix as the second summand.
-/

namespace OMA.S_mo_401313

open Matrix

/-- Spectral modulus bounds and an exact mean log determinant under phase averaging. -/
theorem main :
    ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ),
    U ∈ unitaryGroup (Fin n) ℂ → V ∈ unitaryGroup (Fin n) ℂ → ∀ (a b : ℂ),
    (∀ z : ℂ, (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (a • U + b • V)).det = 0 →
      |‖a‖ - ‖b‖| ≤ ‖z‖ ∧ ‖z‖ ≤ ‖a‖ + ‖b‖) ∧
    (a ≠ 0 → ‖b‖ ≤ ‖a‖ →
      Real.circleAverage (fun z : ℂ => Real.log ‖(a • U + (z * b) • V).det‖) 0 1 =
        (n : ℝ) * Real.log ‖a‖) ∧
    (∀ W : Matrix (Fin n) (Fin n) ℂ, a ≠ 0 →
      (n : ℝ) * Real.log ‖a‖ ≤
        Real.circleAverage (fun z : ℂ => Real.log ‖(a • U + z • W).det‖) 0 1) := by
  sorry

end OMA.S_mo_401313
