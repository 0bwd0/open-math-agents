import Mathlib

namespace OMA.S_mo_236606

/-- https://mathoverflow.net/questions/236606
If an eigenvector of A is supported on one diagonal-value block of D,
it remains an eigenvector of A+D and its eigenvalue shifts by that block
value. This is an exact special case, with no claim that arbitrary
perturbations preserve eigenvectors. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (d v : Fin n → ℝ) (lam δ : ℝ) (hv : v ≠ 0) (hA : A.mulVec v = lam • v) (hD : ∀ i, v i ≠ 0 → d i = δ),
    v ≠ 0 ∧ (A + Matrix.diagonal d).mulVec v = (lam+δ) • v := by
  sorry

end OMA.S_mo_236606
