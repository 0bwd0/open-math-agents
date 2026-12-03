import OMAStatements.S_mo_41808
import Mathlib

namespace OMA.S_mo_41808

open Matrix Unitary

theorem solution_aux : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  dsimp only
  set h := hM.isHermitian
  set U := h.eigenvectorUnitary
  set D := diagonal (Real.sqrt ∘ h.eigenvalues)
  set X := (U : Matrix (Fin n) (Fin n) ℝ) * D
  set S := X * (star U : Matrix (Fin n) (Fin n) ℝ)
  have hD_mul : D * D = diagonal h.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
  have hspec : (U : Matrix (Fin n) (Fin n) ℝ) * diagonal h.eigenvalues *
      (star U : Matrix (Fin n) (Fin n) ℝ) = M := by
    have hs := h.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply] using hs.symm
  have hD_tr : Dᵀ = D := diagonal_transpose _
  have hU_tr : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = (star U : Matrix (Fin n) (Fin n) ℝ) := by
    rfl
  refine ⟨?_, ?_, ?_⟩
  · calc X * Xᵀ = (U : Matrix (Fin n) (Fin n) ℝ) * D * (Dᵀ * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp only [X, transpose_mul]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hD_tr, hU_tr]; simp only [Matrix.mul_assoc]
      _ = M := by rw [hD_mul, hspec]
  · have hD_psd : D.PosSemidef :=
      PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
    have hS_eq : S = (star U : Matrix (Fin n) (Fin n) ℝ)ᴴ * D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
      simp [S, X]
    rw [hS_eq]
    exact hD_psd.conjTranspose_mul_mul_same _
  · have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    calc S * S = (U : Matrix (Fin n) (Fin n) ℝ) * D *
            ((star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
            D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [S, X, Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M := by rw [hD_mul, hspec]

end OMA.S_mo_41808

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := OMA.S_mo_41808.solution_aux
