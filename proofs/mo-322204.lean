import OMAStatements.S_mo_322204
import Mathlib

open Matrix in
open scoped MatrixOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, hm, hn, A, B, D, hH, hJ⟩
  set H := fromBlocks A B Bᵀ D with hHdef
  set S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks (-1) 0 0 1 with hSdef
  have hJS : fromBlocks (-A) (-B) Bᵀ D = S * H := by
    simp [S, H, fromBlocks_multiply]
  have hSS : S * S = 1 := by simp [S, fromBlocks_multiply]
  have hSt : Sᵀ = S := by
    simp [S, fromBlocks_transpose]
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.posSemidef.nonneg
  have hY' : H = Yᴴ * Y := hY
  have hdetY : IsUnit Y.det := by
    have h1 : H.det ≠ 0 := hH.det_pos.ne'
    rw [hY', det_mul] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
  have hdetYt : IsUnit Yᴴ.det := by
    rw [det_conjTranspose]; simpa using hdetY
  set K := Y * S * Yᴴ with hKdef
  have hK : K.IsHermitian := by
    unfold IsHermitian
    simp [K, conjTranspose_mul, hSt, Matrix.mul_assoc]
  obtain ⟨i, hi⟩ : ∃ i, 0 < hK.eigenvalues i := by
    by_contra hcon
    push Not at hcon
    have hneg : (-K).PosSemidef := by
      have hsp := hK.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hsp
      have : -K = (hK.eigenvectorUnitary : Matrix _ _ ℝ) *
          diagonal (- hK.eigenvalues) * (hK.eigenvectorUnitary : Matrix _ _ ℝ)ᴴ := by
        have hd : diagonal (-hK.eigenvalues) = -diagonal hK.eigenvalues := by
          ext a b; by_cases hab : a = b <;> simp [diagonal, hab]
        rw [hd, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
        conv_lhs => rw [hsp]
        simp [star_eq_conjTranspose]
      rw [this]
      apply PosSemidef.mul_mul_conjTranspose_same
      rw [posSemidef_diagonal_iff]
      intro j; simp only [Pi.neg_apply]; linarith [hcon j]
    obtain ⟨e, he⟩ : ∃ e : Fin m ⊕ Fin n → ℝ, e = Pi.single (Sum.inr ⟨0, hn⟩) 1 := ⟨_, rfl⟩
    let w := (Yᴴ)⁻¹ *ᵥ e
    have hw : Yᴴ *ᵥ w = e := by
      simp only [w, mulVec_mulVec, mul_nonsing_inv _ hdetYt, one_mulVec]
    clear_value w
    have h1 := hneg.dotProduct_mulVec_nonneg w
    have h2 : star w ⬝ᵥ ((-K) *ᵥ w) = - (e ⬝ᵥ (S *ᵥ e)) := by
      rw [neg_mulVec, dotProduct_neg]
      congr 1
      simp only [K, ← mulVec_mulVec, hw]
      rw [dotProduct_mulVec, show star w ᵥ* Y = star (Yᴴ *ᵥ w) by
        rw [star_mulVec, conjTranspose_conjTranspose], hw, star_trivial]
    have h3 : e ⬝ᵥ (S *ᵥ e) = 1 := by
      subst he
      simp [S, fromBlocks]
    rw [h2, h3] at h1
    norm_num at h1
  set lam := hK.eigenvalues i with hlam
  set v : Fin m ⊕ Fin n → ℝ := ⇑(hK.eigenvectorBasis i) with hvdef
  have hKv : K *ᵥ v = lam • v := hK.mulVec_eigenvectorBasis i
  have hv0 : v ≠ 0 := by
    intro h0
    apply hK.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    have := congrFun h0 j
    simpa [v] using this
  clear_value v lam
  obtain ⟨u, hudef⟩ : ∃ u, u = S *ᵥ (Yᴴ *ᵥ v) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    intro h0
    apply hv0
    rw [hudef] at h0
    have h1 : Yᴴ *ᵥ v = 0 := by
      have : Yᴴ *ᵥ v = S *ᵥ (S *ᵥ (Yᴴ *ᵥ v)) := by rw [mulVec_mulVec, hSS, one_mulVec]
      rw [this, h0, mulVec_zero]
    have : v = (Yᴴ)⁻¹ *ᵥ (Yᴴ *ᵥ v) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hdetYt, one_mulVec]
    rw [this, h1, mulVec_zero]
  have hJu : (S * H) *ᵥ u = lam • u := by
    rw [hY', hudef]
    simp only [mulVec_mulVec]
    have : S * (Yᴴ * Y) * (S * Yᴴ) = (S * Yᴴ) * K := by
      simp only [K, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec, hKv, mulVec_smul]
  have hdet : (algebraMap ℝ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) lam - S * H).det = 0 := by
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨u, hu0, ?_⟩
    rw [sub_mulVec, hJu, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]
  have hmem : (lam : ℂ) ∈ spectrum ℂ ((fromBlocks (-A) (-B) Bᵀ D).map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hJS]
    have : algebraMap ℂ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) (lam : ℂ) - (S * H).map (algebraMap ℝ ℂ)
        = (algebraMap ℝ (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) lam - S * H).map (algebraMap ℝ ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [algebraMap_matrix_apply, hab]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
  have := hJ _ hmem
  simp at this
  linarith
