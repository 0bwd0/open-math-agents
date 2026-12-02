import OMAStatements.S_mo_355622
import Mathlib

def mo355622H : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := fun p j => if p.1 = j then 1 else 0

def mo355622W : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i p => if p.1 = i then (if p.2 = 0 then 1 else -1) else 0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355622.main) := by
  intro h
  have hHH : mo355622H.transpose * mo355622H = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mo355622H] <;> norm_num
  have hWW : mo355622W * mo355622W.transpose = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mo355622W] <;> norm_num
  have hWH : mo355622W * mo355622H = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mo355622W, mo355622H]
  have hu : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have hHr : mo355622H.rank = 2 := by
    rw [← Matrix.rank_transpose_mul_self, hHH, Matrix.rank_of_isUnit _ hu]; simp
  have hWr : mo355622W.rank = 2 := by
    rw [← Matrix.rank_self_mul_transpose, hWW, Matrix.rank_of_isUnit _ hu]; simp
  have := h 2 2 2 (by norm_num) (by norm_num) (by norm_num) mo355622H (by rw [hHr]; rfl)
    mo355622W hWr (by
      intro i j u hij
      simp only [mo355622W]
      rw [if_neg (fun h' => hij h'.symm)])
  rw [hWH, Matrix.rank_zero] at this
  norm_num at this

