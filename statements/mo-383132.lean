import Mathlib

/-! # Eigen problem with constrained (equal) eigenvalues
https://mathoverflow.net/questions/383132 -/

namespace OMA.S_mo_383132
open Matrix

/-- Replace each eigenvalue by the arithmetic mean over its prescribed group. -/
noncomputable def pooled {n : ℕ} (g : Fin n → Fin n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  let s := Finset.univ.filter (fun j => g j = g i)
  (∑ j ∈ s, x j) / s.card

/-- In the original orthonormal eigenbasis the new matrix has the pooled eigenvalues.
The trace of the squared symmetric perturbation is its squared Frobenius norm. -/
theorem main : ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (h : A.PosDef)
    (g : Fin n → Fin n),
    let x := h.isHermitian.eigenvalues
    let y := pooled g x
    let U := h.isHermitian.eigenvectorUnitary.val
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.PosDef ∧ B = U * diagonal y * Uᴴ ∧
      (∀ i j, g i = g j → y i = y j) ∧
      ((A - B) * (A - B)).trace = ∑ i, (x i - y i)^2 := by sorry

end OMA.S_mo_383132
