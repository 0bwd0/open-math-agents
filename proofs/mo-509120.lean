import OMAStatements.S_mo_509120
import Mathlib

open OMA.S_mo_509120

private lemma pinv_unique {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (M : Matrix m n ℝ) (N₁ N₂ : Matrix n m ℝ)
    (h11 : M * N₁ * M = M) (h12 : N₁ * M * N₁ = N₁)
    (h13 : (M * N₁).transpose = M * N₁) (h14 : (N₁ * M).transpose = N₁ * M)
    (h21 : M * N₂ * M = M) (h22 : N₂ * M * N₂ = N₂)
    (h23 : (M * N₂).transpose = M * N₂) (h24 : (N₂ * M).transpose = N₂ * M) : N₁ = N₂ := by
  have step1 : N₁ = N₁ * M * N₂ := by
    calc N₁ = N₁ * M * N₁ := h12.symm
      _ = N₁ * (M * N₁) := by rw [Matrix.mul_assoc]
      _ = N₁ * (M * N₁).transpose := by rw [h13]
      _ = N₁ * (N₁.transpose * M.transpose) := by rw [Matrix.transpose_mul]
      _ = N₁ * (N₁.transpose * (M * N₂ * M).transpose) := by rw [h21]
      _ = N₁ * (N₁.transpose * (M.transpose * (N₂.transpose * M.transpose))) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N₁ * (N₁.transpose * M.transpose) * (N₂.transpose * M.transpose) := by
            simp only [Matrix.mul_assoc]
      _ = N₁ * (M * N₁).transpose * (M * N₂).transpose := by
            simp only [Matrix.transpose_mul]
      _ = N₁ * (M * N₁) * (M * N₂) := by rw [h13, h23]
      _ = (N₁ * M * N₁) * (M * N₂) := by simp only [Matrix.mul_assoc]
      _ = N₁ * (M * N₂) := by rw [h12]
      _ = N₁ * M * N₂ := by rw [Matrix.mul_assoc]
  have step2 : N₁ * M * N₂ = N₂ := by
    calc N₁ * M * N₂ = (N₁ * M) * (N₂ * M * N₂) := by rw [h22]
      _ = (N₁ * M).transpose * (N₂ * M).transpose * N₂ := by
            rw [h14, h24]; simp only [Matrix.mul_assoc]
      _ = (M.transpose * N₁.transpose) * (M.transpose * N₂.transpose) * N₂ := by
            simp only [Matrix.transpose_mul]
      _ = (M * N₁ * M).transpose * (N₂.transpose * N₂) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M.transpose * (N₂.transpose * N₂) := by rw [h11]
      _ = (N₂ * M).transpose * N₂ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N₂ * M * N₂ := by rw [h24]
      _ = N₂ := h22
  exact step1.trans step2

private noncomputable def N₀ : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 0, 0, 2 / 3, -1 / 3;
     0, 0, 0, -1 / 3, 2 / 3;
     0, 0, 0, 1 / 3, 1 / 3;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  have h21 : M * N₀ * M = M := by
    subst hM; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have h22 : N₀ * M * N₀ = N₀ := by
    subst hM; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have h23 : (M * N₀).transpose = M * N₀ := by
    subst hM; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, Matrix.mul_apply, Fin.sum_univ_five]
  have h24 : (N₀ * M).transpose = N₀ * M := by
    subst hM; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hN : N = N₀ := pinv_unique M N N₀ h1 h2 h3 h4 h21 h22 h23 h24
  have hsum : ∑ i, ∑ j, N i j = 4 / 3 := by
    rw [hN]
    simp [N₀, Fin.sum_univ_five]
    norm_num
  refine ⟨hsum, ?_⟩
  rw [hsum]
  rintro ⟨k, hk⟩
  have h43 : (4 : ℝ) = 3 * (k : ℝ) := by linarith
  have h43z : (4 : ℤ) = 3 * k := by exact_mod_cast h43
  omega
