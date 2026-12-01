import Mathlib

/-! # Relation between covariance and correlation eigenspaces
Source: https://mathoverflow.net/questions/123085

With `D` the diagonal matrix of standard deviations, `v` belongs to the
covariance eigenspace precisely when `D v` belongs to the generalized
eigenspace of `(R,D⁻²)`. Conversely, an ordinary correlation eigenspace
is obtained from the generalized covariance eigenproblem with variance weights.
-/
namespace OMA.S_mo_123085

theorem main : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ),
    C.PosSemidef → (∀ i, 0 < C i i) →
    let d := fun i => Real.sqrt (C i i)
    let R : Matrix (Fin n) (Fin n) ℝ := fun i j => C i j / (d i * d j)
    ∀ (t : ℝ) (v : Fin n → ℝ),
      (C.mulVec v = t • v ↔
        R.mulVec (fun i => d i * v i) = fun i => t * (d i * v i) / C i i) ∧
      (R.mulVec v = t • v ↔
        C.mulVec (fun i => v i / d i) = fun i => t * C i i * (v i / d i)) := by sorry

end OMA.S_mo_123085
