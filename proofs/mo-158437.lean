import OMAStatements.S_mo_158437
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  set S : Matrix W W K := I - G * A⁻¹ * C
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hdet : IsUnit (fromBlocks A C G I).det := by
    have hfac : fromBlocks (1 : Matrix U U K) 0 (G * A⁻¹) 1 * fromBlocks A C 0 S =
        fromBlocks A C G I := by
      rw [fromBlocks_multiply]
      congr 1
      · simp
      · simp
      · simp [Matrix.mul_assoc, hA'A]
      · simp [S]
    rw [← hfac, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
    simp only [det_one, one_mul]
    exact hA.mul hS
  refine ⟨hdet, ?_⟩
  set M : Matrix (U ⊕ W) (U ⊕ W) K :=
    fromBlocks (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) (-(A⁻¹ * C * S⁻¹)) (-(S⁻¹ * G * A⁻¹)) S⁻¹
  have hmul_one : fromBlocks A C G I * M = 1 := by
    rw [← fromBlocks_one, fromBlocks_multiply]
    congr 1
    · calc
        A * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + C * -(S⁻¹ * G * A⁻¹)
            = A * A⁻¹ + (A * A⁻¹) * C * S⁻¹ * G * A⁻¹ + -(C * S⁻¹ * G * A⁻¹) := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
        _ = 1 := by rw [hAA, Matrix.one_mul]; abel
    · calc
        A * -(A⁻¹ * C * S⁻¹) + C * S⁻¹
            = -((A * A⁻¹) * C * S⁻¹) + C * S⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = 0 := by rw [hAA, Matrix.one_mul]; abel
    · calc
        G * (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) + I * -(S⁻¹ * G * A⁻¹)
            = G * A⁻¹ - (I - G * A⁻¹ * C) * S⁻¹ * G * A⁻¹ := by
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
              abel
        _ = G * A⁻¹ - (S * S⁻¹) * G * A⁻¹ := by simp only [S, Matrix.mul_assoc]
        _ = 0 := by rw [hSS, Matrix.one_mul]; abel
    · calc
        G * -(A⁻¹ * C * S⁻¹) + I * S⁻¹
            = (I - G * A⁻¹ * C) * S⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
              abel
        _ = 1 := hSS
  have hinv : (fromBlocks A C G I)⁻¹ = M := by
    calc
      (fromBlocks A C G I)⁻¹ = (fromBlocks A C G I)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (fromBlocks A C G I)⁻¹ * (fromBlocks A C G I * M) := by rw [hmul_one]
      _ = ((fromBlocks A C G I)⁻¹ * fromBlocks A C G I) * M := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * M := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = M := Matrix.one_mul M
  rw [hinv]
  have h1 : ∀ (P : Matrix U U K) (Q : Matrix U W K) (R : Matrix W U K) (T : Matrix W W K),
      fromCols D F * fromBlocks P Q R T = fromCols (D * P + F * R) (D * Q + F * T) := by
    intro P Q R T
    ext i j
    cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have h2 : ∀ (X : Matrix V U K) (Y : Matrix V W K),
      fromCols X Y * fromRows B H = X * B + Y * H := by
    intro X Y
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [h1, h2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel
