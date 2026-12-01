import OMAStatements.S_mo_365299
import Mathlib
open Matrix OMA.S_mo_365299
private theorem recov {D q : ℕ} (X : Frame D q) (hX : X.transpose * X = 1) (s) (hs : pl X s ≠ 0) : proj (chart (pl X) s) = X * X.transpose := by
  let A := X.submatrix s id
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hs
  have hA := Matrix.nonsing_inv_mul A hu
  have hB := Matrix.mul_nonsing_inv A hu
  let C := X * A⁻¹
  have hc : C * A = X := by simp [C, Matrix.mul_assoc, hA]
  have he : chart (pl X) s = C := by
    ext i k
    change pl X (Function.update s k i) / A.det = C i k
    apply (div_eq_iff (isUnit_iff_ne_zero.mp hu)).2
    have hr : X i = ∑ l, C i l • A l := by
      funext j
      simpa [Matrix.mul_apply] using (congrArg (fun M : Frame D q => M i j) hc.symm)
    have hm : X.submatrix (Function.update s k i) id = A.updateRow k (X i) := by
      ext l j
      by_cases h : l = k <;> simp [Matrix.updateRow_apply, Function.update, h, A]
    unfold pl
    rw [hm, hr, Matrix.det_updateRow_sum]
    rfl
  rw [he]
  have hg : C.transpose * C = A⁻¹.transpose * A⁻¹ := by
    dsimp [C]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.transpose, hX, Matrix.one_mul]
  have hi : (C.transpose * C)⁻¹ = A * A.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [hg, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ A, hA, Matrix.mul_one, ← Matrix.transpose_mul, hB, Matrix.transpose_one]
  unfold proj
  rw [hi, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, ← Matrix.transpose_mul, hc]

theorem OMA.solution : type_of% @OMA.S_mo_365299.main := by
  intro D q hq hD X Y hX hY s t hs ht
  rw [recov X hX s hs, recov Y hY t ht]
