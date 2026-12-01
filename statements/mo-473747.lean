import Mathlib

/-!
# Geometric interpretation of trace of a linear operator
https://mathoverflow.net/questions/473747
-/
namespace OMA.S_mo_473747

/-- Euclidean quadratic form for the real geometric algebra. -/
noncomputable def Q (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ))

/-- Clifford inner product of two vectors (symmetrized geometric product). -/
noncomputable def dot {n : ℕ} (u v : Fin n → ℝ) : CliffordAlgebra (Q n) :=
  (2 : ℝ)⁻¹ • (CliffordAlgebra.ι (Q n) u * CliffordAlgebra.ι (Q n) v +
    CliffordAlgebra.ι (Q n) v * CliffordAlgebra.ι (Q n) u)

/-- Expand the contracted vector derivative of the linear vector field in the
standard orthonormal frame; the reciprocal frame is the same frame. -/
theorem main : ∀ (n : ℕ) (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∑ i, dot (Pi.single i 1) (lineDeriv ℝ A.mulVec x (Pi.single i 1))) =
    algebraMap ℝ (CliffordAlgebra (Q n)) A.trace := by sorry

end OMA.S_mo_473747
