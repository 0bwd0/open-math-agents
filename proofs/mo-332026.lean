import OMAStatements.S_mo_332026
import Mathlib

namespace OMA.H332026

open OMA.S_mo_332026

noncomputable def fL : E →ₗ[ℝ] E where
  toFun := fun p => !₂[(5 / 16 : ℝ) * p 0, p 1]
  map_add' := by
    intro p q
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' := by
    intro c p
    ext i
    fin_cases i <;> simp [mul_left_comm]

theorem fL_apply (a b : ℝ) : fL (!₂[a, b] : E) = !₂[(5 / 16 : ℝ) * a, b] := by
  ext i
  fin_cases i <;> simp [fL]

theorem dist2 (a b c d : ℝ) :
    dist (!₂[a, b] : E) !₂[c, d] = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem lip : LipschitzWith 1 (fL : E → E) := by
  refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
  simp only [NNReal.coe_one, one_mul]
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have h0 : (fL p) 0 - (fL q) 0 = 5 / 16 * (p 0 - q 0) := by
    simp [fL]
    ring
  have h1 : (fL p) 1 - (fL q) 1 = p 1 - q 1 := by
    simp [fL]
  rw [h0, h1]
  nlinarith [sq_nonneg (p 0 - q 0)]

theorem sqrt_sq' (x y : ℝ) (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

theorem lT : l = ![20, 20, 32] := by
  unfold l A B C
  rw [dist2, dist2, dist2]
  rw [sqrt_sq' _ 20 (by norm_num) (by norm_num), sqrt_sq' _ 20 (by norm_num) (by norm_num),
    sqrt_sq' _ 32 (by norm_num) (by norm_num)]

theorem lT' : l' = ![13, 13, 10] := by
  unfold l' A' B' C'
  rw [dist2, dist2, dist2]
  rw [sqrt_sq' _ 13 (by norm_num) (by norm_num), sqrt_sq' _ 13 (by norm_num) (by norm_num),
    sqrt_sq' _ 10 (by norm_num) (by norm_num)]

end OMA.H332026

open OMA.S_mo_332026 OMA.H332026 in
theorem OMA.solution : type_of% @OMA.S_mo_332026.main := by
  have hA : fL A = A' := by
    unfold A A'
    rw [fL_apply]
    norm_num
  have hB : fL B = B' := by
    unfold B B'
    rw [fL_apply]
    norm_num
  have hC : fL C = C' := by
    unfold C C'
    rw [fL_apply]
    norm_num
  refine ⟨⟨fL, lip, hA, hB, hC, ?_, ?_, ?_⟩, ?_⟩
  · have := image_segment ℝ fL.toAffineMap A B
    simpa [hA, hB] using this
  · have := image_segment ℝ fL.toAffineMap B C
    simpa [hB, hC] using this
  · have := image_segment ℝ fL.toAffineMap C A
    simpa [hA, hC] using this
  · intro σ
    refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
    have hsum : l' (σ 0) + l' (σ 1) + l' (σ 2) = 36 := by
      have := Equiv.sum_comp σ l'
      rw [Fin.sum_univ_three, Fin.sum_univ_three, lT'] at this
      rw [lT']
      rw [this]
      simp
      norm_num
    have hle : l' (σ 2) ≤ 13 := by
      rw [lT']
      generalize σ 2 = m
      fin_cases m <;> norm_num
    have hl : l 0 + l 1 - l 2 = 8 := by
      rw [lT]
      simp
      norm_num
    rw [hl]
    linarith
