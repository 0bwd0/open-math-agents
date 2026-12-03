import OMAStatements.S_mo_402809

open scoped Matrix ComplexOrder

namespace OMA.S_mo_402809.Proof

open OMA.S_mo_402809

private lemma reverseOrder_reverseOrder {L : ℕ} (i : HarmonicIndex L) :
    reverseOrder (reverseOrder i) = i := by
  simp [reverseOrder]

private lemma orderSign_reverseOrder {L : ℕ} (i : HarmonicIndex L) :
    orderSign (reverseOrder i) = orderSign i := by
  simp only [orderSign, reverseOrder, Fin.val_rev]
  have hlt : i.2.val < 2 * i.1.val + 1 := i.2.isLt
  have heq : (((2 * i.1.val + 1 - (i.2.val + 1) : ℕ) : ℤ) - (i.1.val : ℤ)) =
      -((i.2.val : ℤ) - (i.1.val : ℤ)) := by
    omega
  rw [heq, Int.natAbs_neg]

private lemma orderSign_sq {L : ℕ} (i : HarmonicIndex L) :
    orderSign i ^ 2 = 1 := by
  simp only [orderSign, ← pow_mul]
  norm_num

private lemma orderSign_mul_self {L : ℕ} (i : HarmonicIndex L) :
    orderSign i * orderSign i = 1 := by
  rw [← sq, orderSign_sq]

private noncomputable def revSignMatrix (L : ℕ) : HarmonicMatrix L :=
  Matrix.of fun i j => if j = reverseOrder i then orderSign i else 0

private lemma revSignMatrix_mul_self (L : ℕ) :
    revSignMatrix L * revSignMatrix L = 1 := by
  ext i j
  simp only [Matrix.mul_apply, revSignMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (reverseOrder i)]
  · simp only [↓reduceIte, orderSign_reverseOrder, reverseOrder_reverseOrder]
    by_cases h : j = i
    · subst h
      simp [orderSign_mul_self]
    · simp [h, Ne.symm h]
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

private lemma revSignMatrix_mul_mul_revSignMatrix {L : ℕ} (A : HarmonicMatrix L)
    (i j : HarmonicIndex L) :
    (revSignMatrix L * A * revSignMatrix L) i j =
      orderSign i * A (reverseOrder i) (reverseOrder j) * orderSign j := by
  simp only [Matrix.mul_apply, revSignMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (reverseOrder j)]
  · simp only [reverseOrder_reverseOrder, ↓reduceIte, orderSign_reverseOrder]
    rw [Finset.sum_eq_single (reverseOrder i)]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  · intro k _ hk
    have h' : j ≠ reverseOrder k := by
      intro h
      apply hk
      rw [h, reverseOrder_reverseOrder]
    simp [h']
  · intro hj
    exact absurd (Finset.mem_univ _) hj

end OMA.S_mo_402809.Proof

theorem OMA.solution : type_of% @OMA.S_mo_402809.main := by
  intro L D hD hpos
  have hdet_pos : 0 < (D * Dᴴ).det := hpos.det_pos
  have hdet_ne : (D * Dᴴ).det ≠ 0 := hdet_pos.ne'
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet_ne
  have hD_det : IsUnit D.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne)
  have hDH_det : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_ne)
  refine ⟨D⁻¹, ?_, ?_⟩
  · calc D⁻¹ * (D * Dᴴ) * (D⁻¹)ᴴ
        = (D⁻¹ * D) * (Dᴴ * (Dᴴ)⁻¹) := by
          rw [Matrix.conjTranspose_nonsing_inv]
          simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_nonsing_inv Dᴴ hDH_det]
      _ = 1 := mul_one 1
  · let J := OMA.S_mo_402809.Proof.revSignMatrix L
    have hJJ : J * J = 1 := OMA.S_mo_402809.Proof.revSignMatrix_mul_self L
    have hJDJ : J * D * J = D.map (starRingEnd ℂ) := by
      ext i j
      rw [OMA.S_mo_402809.Proof.revSignMatrix_mul_mul_revSignMatrix, hD i j]
      simp only [Matrix.map_apply, starRingEnd_apply]
      calc OMA.S_mo_402809.orderSign i * (OMA.S_mo_402809.orderSign i *
              OMA.S_mo_402809.orderSign j * star (D i j)) * OMA.S_mo_402809.orderSign j
          = (OMA.S_mo_402809.orderSign i ^ 2) * (OMA.S_mo_402809.orderSign j ^ 2) *
              star (D i j) := by ring
        _ = star (D i j) := by
          rw [OMA.S_mo_402809.Proof.orderSign_sq, OMA.S_mo_402809.Proof.orderSign_sq,
            one_mul, one_mul]
    have hD_map_inv : D.map (starRingEnd ℂ) * (D⁻¹).map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv D hD_det]
      ext i j
      simp [Matrix.one_apply, apply_ite]
    have hJ_Dinv_J : J * D⁻¹ * J = (D⁻¹).map (starRingEnd ℂ) := by
      calc J * D⁻¹ * J
          = (J * D⁻¹ * J) * 1 := (Matrix.mul_one _).symm
        _ = (J * D⁻¹ * J) * (D.map (starRingEnd ℂ) * (D⁻¹).map (starRingEnd ℂ)) := by
          rw [hD_map_inv]
        _ = ((J * D⁻¹ * J) * (J * D * J)) * (D⁻¹).map (starRingEnd ℂ) := by
          rw [hJDJ]; simp only [Matrix.mul_assoc]
        _ = (J * D⁻¹ * (J * J) * D * J) * (D⁻¹).map (starRingEnd ℂ) := by
          simp only [Matrix.mul_assoc]
        _ = (J * (D⁻¹ * D) * J) * (D⁻¹).map (starRingEnd ℂ) := by
          rw [hJJ]; simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = (J * J) * (D⁻¹).map (starRingEnd ℂ) := by
          rw [Matrix.nonsing_inv_mul D hD_det, Matrix.mul_one]
        _ = (D⁻¹).map (starRingEnd ℂ) := by rw [hJJ, Matrix.one_mul]
    intro i j
    have hij := congr_arg (fun M => M i j) hJ_Dinv_J
    rw [OMA.S_mo_402809.Proof.revSignMatrix_mul_mul_revSignMatrix] at hij
    simp only [Matrix.map_apply, starRingEnd_apply] at hij
    calc D⁻¹ (OMA.S_mo_402809.reverseOrder i) (OMA.S_mo_402809.reverseOrder j)
        = (OMA.S_mo_402809.orderSign i * OMA.S_mo_402809.orderSign i) *
            D⁻¹ (OMA.S_mo_402809.reverseOrder i) (OMA.S_mo_402809.reverseOrder j) *
            (OMA.S_mo_402809.orderSign j * OMA.S_mo_402809.orderSign j) := by
          rw [OMA.S_mo_402809.Proof.orderSign_mul_self,
            OMA.S_mo_402809.Proof.orderSign_mul_self, one_mul, mul_one]
      _ = OMA.S_mo_402809.orderSign i * OMA.S_mo_402809.orderSign j *
            (OMA.S_mo_402809.orderSign i *
              D⁻¹ (OMA.S_mo_402809.reverseOrder i) (OMA.S_mo_402809.reverseOrder j) *
              OMA.S_mo_402809.orderSign j) := by ring
      _ = OMA.S_mo_402809.orderSign i * OMA.S_mo_402809.orderSign j * star (D⁻¹ i j) := by
          rw [hij]
