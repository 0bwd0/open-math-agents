import OMAStatements.S_mo_156323
import Mathlib

theorem Y156323_detE (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) (hA : A ^ r = 0) (x : ℂ) :
    (Matrix.scalar (Fin r) x - (1 - A)).det = (x - 1) ^ r := by
  have hch : A.charpoly = Polynomial.X ^ r := by
    have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (M := A) ⟨r, hA⟩).eq_zero
    rw [sub_eq_zero, Fintype.card_fin] at h
    exact h
  have h1 : Matrix.scalar (Fin r) x - (1 - A) = -(Matrix.scalar (Fin r) (1 - x) - A) := by
    rw [map_sub, map_one]; abel
  have h2 := Matrix.eval_charpoly A (1 - x)
  rw [hch, Polynomial.eval_pow, Polynomial.eval_X] at h2
  rw [h1, Matrix.det_neg, ← h2, Fintype.card_fin, ← mul_pow]
  ring

theorem Y156323_blocks (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin r) ℂ) (C : Matrix (Fin r) (Fin n) ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) (x : ℂ) :
    Matrix.scalar (Fin n ⊕ Fin r) x - Matrix.fromBlocks D B (-C) (1 - A) =
      Matrix.fromBlocks (Matrix.scalar (Fin n) x - D) (-B) C (Matrix.scalar (Fin r) x - (1 - A)) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply]

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  set z : ℂ := (1 - x)⁻¹ with hzdef
  have hz : (1 - x) * z = 1 := mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hx))
  set N : Matrix (Fin r) (Fin r) ℂ := z • ∑ j ∈ Finset.range r, (z • A) ^ j with hN
  set E : Matrix (Fin r) (Fin r) ℂ := Matrix.scalar (Fin r) x - (1 - A) with hEdef
  have hE : E = -((1 - x) • (1 - z • A)) := by
    rw [hEdef, smul_sub, smul_smul, hz, one_smul, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, sub_smul, one_smul]
    abel
  have hEN : E * N = -1 := by
    rw [hE, hN, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, one_smul,
      mul_neg_geom_sum, smul_pow, hA, smul_zero, sub_zero]
  letI : Invertible E := invertibleOfRightInverse E (-N) (by rw [Matrix.mul_neg, hEN, neg_neg])
  rw [OMA.S_mo_156323.splitMatrix, Y156323_blocks, Matrix.det_fromBlocks₂₂]
  have hinv : (⅟E : Matrix (Fin r) (Fin r) ℂ) = -N := rfl
  rw [hinv, Y156323_detE r A hA x]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  congr 2
  simp only [OMA.S_mo_156323.pathMatrix, hN, hzdef]
  rw [sub_sub]
