import OMAStatements.S_mo_489410
import Mathlib

private lemma e12e21 : (Matrix.single 0 1 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 0 1 =
    Matrix.single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private lemma e21e12 : (Matrix.single 1 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 1 1 =
    Matrix.single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private lemma e11e22 : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 1 1 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private lemma d10 : Matrix.diagonal ![(1 : ℂ), 0] = Matrix.single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

private lemma d01 : Matrix.diagonal ![(0 : ℂ), 1] = Matrix.single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem OMA.solution : type_of% @OMA.S_mo_489410.main := by
  refine ⟨fun ψ h => ?_, fun π h => ?_⟩
  · have h1 : ψ (Matrix.single 0 0 1) = 1 := by rw [← d10]; exact h 1 0
    have h2 : ψ (Matrix.single 1 1 1) = 0 := by rw [← d01]; exact h 0 1
    have a := congrArg ψ e12e21
    have b := congrArg ψ e21e12
    rw [map_mul] at a b
    rw [h1] at a
    rw [h2, mul_comm, a] at b
    exact one_ne_zero b
  · have h1 : π (Matrix.single 0 0 1) = 1 := h 1
    have c := congrArg π e11e22
    rw [map_mul, map_zero, h1, one_mul] at c
    have a := congrArg π e12e21
    have b := congrArg π e21e12
    rw [map_mul] at a b
    rw [h1] at a
    rw [c, mul_comm, a] at b
    exact one_ne_zero b
