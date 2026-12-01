import OMAStatements.S_mo_158437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro k _ ι _ _ M S T hd R A B C D E F G H I K P ha hk
  let _ := Matrix.invertibleOfIsUnitDet A ha
  have hp : IsUnit P.det := by
    unfold P
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    exact ha.mul hk
  refine ⟨hp, ?_⟩
  let Y := K⁻¹ * (H - G * A⁻¹ * B)
  let X := A⁻¹ * (B - C * Y)
  have hY : K * Y = H - G * A⁻¹ * B := Matrix.mul_nonsing_inv_cancel_left _ _ hk
  have hX : A * X = B - C * Y := Matrix.mul_nonsing_inv_cancel_left _ _ ha
  have hsolve : P * Matrix.fromRows X Y = Matrix.fromRows B H := by
    unfold P
    rw [Matrix.fromBlocks_mul_fromRows, hX, sub_add_cancel]
    congr 1
    unfold K at hY
    rw [Matrix.sub_mul] at hY
    unfold X
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc]
    rw [sub_eq_iff_eq_add.mp hY]
    abel
  have hinv : P⁻¹ * Matrix.fromRows B H = Matrix.fromRows X Y := by
    rw [← hsolve, Matrix.nonsing_inv_mul_cancel_left _ _ hp]
  rw [Matrix.mul_assoc (Matrix.fromCols D F), hinv, Matrix.fromCols_mul_fromRows]
  rw [Matrix.mul_assoc (F - D * A⁻¹ * C)]
  change E - D * A⁻¹ * B - (F - D * A⁻¹ * C) * Y = E - (D * X + F * Y)
  unfold X
  simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
  abel
