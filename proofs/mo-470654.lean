import OMAStatements.S_mo_470654
-- Credit: @Oceanswave

/-!
Every Hermitian complex matrix has purely real spectrum (`Matrix.IsHermitian.spectrum_eq_image_range`),
so for `z.im ≠ 0` the pencil `zI - M` is a unit for any Hermitian `M`. Applying this to `D`
and to the Hermitian block matrix `fromBlocks H E Eᴴ D` shows `K` and `P` are units; the Schur
complement factorization (`Matrix.isUnit_fromBlocks_iff_of_invertible₂₂` and
`Matrix.det_fromBlocks₂₂`) then gives `IsUnit S` and `P.det = K.det * S.det`, and direct block
multiplication verifies the stated right inverse of `P`.
-/

private lemma isUnit_pencil {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix J J ℂ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (OMA.S_mo_470654.pencil z M) := by
  have hnot : z ∉ spectrum ℂ M := by
    rw [hM.spectrum_eq_image_range]
    rintro ⟨r, -, rfl⟩
    exact hz (Complex.ofReal_im r)
  change IsUnit (algebraMap ℂ (Matrix J J ℂ) z - M)
  exact spectrum.notMem_iff.mp hnot

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  dsimp only
  set A := OMA.S_mo_470654.pencil z H
  set B := -E
  set C := -E.conjTranspose
  set K := OMA.S_mo_470654.pencil z D
  set P := Matrix.fromBlocks A B C K
  set S := A - B * K⁻¹ * C
  have hK : IsUnit K := isUnit_pencil hD hz
  let M : Matrix (Fin 2 ⊕ I) (Fin 2 ⊕ I) ℂ := Matrix.fromBlocks H E E.conjTranspose D
  have hM : M.IsHermitian := Matrix.IsHermitian.fromBlocks hH rfl hD
  have hP_eq : P = OMA.S_mo_470654.pencil z M := by
    dsimp only [P, M, A, B, C, K, OMA.S_mo_470654.pencil]
    ext (i | i) (j | j) <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  have hP : IsUnit P := hP_eq ▸ isUnit_pencil hM hz
  let _ : Invertible K := Classical.choice hK.nonempty_invertible
  have hS : IsUnit S := by
    have h := (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂
      (A := A) (B := B) (C := C) (D := K)).mp hP
    rwa [Matrix.invOf_eq_nonsing_inv K] at h
  have hdet : P.det = K.det * S.det := by
    change (Matrix.fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv K]
  refine ⟨hK, hS, hdet, ?_⟩
  have hK_mul : K * K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  have hS_mul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hS_def : A - B * K⁻¹ * C = S := rfl
  apply Matrix.inv_eq_right_inv
  change Matrix.fromBlocks A B C K *
    Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * K⁻¹)) (-(K⁻¹ * C * S⁻¹))
      (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) = 1
  rw [Matrix.fromBlocks_multiply]
  have h11 : A * S⁻¹ + B * -(K⁻¹ * C * S⁻¹) = 1 := by
    rw [Matrix.mul_neg, ← sub_eq_add_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.sub_mul, hS_def]
    exact hS_mul
  have h12 : A * -(S⁻¹ * B * K⁻¹) + B * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) = 0 := by
    have h1 : A * -(S⁻¹ * B * K⁻¹) = -(A * S⁻¹ * (B * K⁻¹)) := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : B * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) =
        B * K⁻¹ + B * K⁻¹ * C * S⁻¹ * (B * K⁻¹) := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    have h3 : -(A * S⁻¹ * (B * K⁻¹)) + (B * K⁻¹ + B * K⁻¹ * C * S⁻¹ * (B * K⁻¹)) =
        -((A - B * K⁻¹ * C) * S⁻¹ * (B * K⁻¹)) + B * K⁻¹ := by
      rw [Matrix.sub_mul, Matrix.sub_mul, neg_sub, sub_eq_add_neg,
        add_comm (B * K⁻¹ * C * S⁻¹ * (B * K⁻¹)) (-(A * S⁻¹ * (B * K⁻¹))), add_assoc,
        add_comm (B * K⁻¹ * C * S⁻¹ * (B * K⁻¹)) (B * K⁻¹)]
    rw [h1, h2, h3, hS_def, hS_mul, Matrix.one_mul, neg_add_cancel]
  have h21 : C * S⁻¹ + K * -(K⁻¹ * C * S⁻¹) = 0 := by
    have h1 : K * -(K⁻¹ * C * S⁻¹) = -((K * K⁻¹) * (C * S⁻¹)) := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
    rw [h1, hK_mul, Matrix.one_mul, add_neg_cancel]
  have h22 : C * -(S⁻¹ * B * K⁻¹) + K * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) = 1 := by
    have h1 : C * -(S⁻¹ * B * K⁻¹) = -(C * S⁻¹ * B * K⁻¹) := by
      simp only [Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : K * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) =
        K * K⁻¹ + (K * K⁻¹) * (C * S⁻¹ * B * K⁻¹) := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    rw [h1, h2, hK_mul, Matrix.one_mul, add_left_comm, neg_add_cancel, add_zero]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]
