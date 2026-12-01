import OMAStatements.S_mo_243756
import Mathlib
open Matrix OMA.S_mo_243756
open scoped Matrix.Norms.L2Operator
private lemma contract {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) :
    ‖K‖ ≤ 1 ↔ (1 - Kᴴ * K).PosSemidef := by
  let f := (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) K
  have hf (x : Fin p → ℝ) : f (WithLp.toLp 2 x) = WithLp.toLp 2 (K *ᵥ x) := toLpLin_apply 2 2 _ _
  have hn (x : Fin p → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ _)‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, ← sq, Real.norm_eq_abs]
  rw [l2_opNorm_def, posSemidef_iff_dotProduct_mulVec]
  change ‖f‖ ≤ 1 ↔ _
  have hq (x : Fin p → ℝ) : star x ⬝ᵥ (1 - Kᴴ * K) *ᵥ x = x ⬝ᵥ x - (K *ᵥ x) ⬝ᵥ (K *ᵥ x) := by
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec x Kᴴ, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  constructor
  · intro h
    refine ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self K), fun x => ?_⟩
    have hh := f.le_opNorm (WithLp.toLp 2 x)
    rw [hf] at hh
    have ht := mul_le_mul_of_nonneg_right h (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ _))
    rw [one_mul] at ht
    rw [hq, ← hn, ← hn, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hh.trans ht) 2
  · rintro ⟨_, h⟩
    apply f.opNorm_le_bound (by norm_num)
    intro v
    let x := v.ofLp
    change ‖f (WithLp.toLp 2 x)‖ ≤ 1 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ _)‖
    rw [one_mul, hf]
    have hh := h x
    rw [hq, ← hn, ← hn] at hh
    nlinarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ _)]
private lemma cong {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) (h : IsUnit B.det) :
    A.PosSemidef ↔ (Bᴴ * A * B).PosSemidef := by
  refine ⟨fun ha => ha.conjTranspose_mul_mul_same B, fun hb => ?_⟩
  have H := hb.conjTranspose_mul_mul_same B⁻¹
  have he := mul_nonsing_inv B h
  have he' := congrArg Matrix.conjTranspose he
  simp only [conjTranspose_mul, conjTranspose_one] at he'
  simp only [mul_assoc, he, mul_one] at H
  rwa [← mul_assoc, he', one_mul] at H

theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  intro p hp S T hS hT
  let D := S + T
  have hd : D.PosDef := by simpa [D, add_comm] using hT.add_posSemidef hS
  have du := (isUnit_iff_isUnit_det D).mp hd.isUnit
  have tu := (isUnit_iff_isUnit_det T).mp hT.isUnit
  let K := S * D⁻¹
  have hk : K * D = S := by simp [K, mul_assoc, nonsing_inv_mul D du]
  have hk' := congrArg Matrix.conjTranspose hk
  simp only [conjTranspose_mul] at hk'
  change ‖K‖ ≤ 1 ↔ _
  rw [contract, cong _ D du, cong (test S T) T tu]
  apply iff_of_eq
  apply congrArg Matrix.PosSemidef
  rw [mul_sub, mul_one, sub_mul, ← mul_assoc Dᴴ Kᴴ, hk', mul_assoc Sᴴ, hk, hd.isHermitian.eq, hS.isHermitian.eq, hT.isHermitian.eq]
  unfold test D
  simp only [mul_add, add_mul, mul_one, mul_assoc, nonsing_inv_mul T tu]
  rw [← mul_assoc T T⁻¹, mul_nonsing_inv T tu, one_mul]
  abel
