import OMAStatements.S_mo_309980
import Mathlib

open Matrix OMA.S_mo_309980

private theorem rows {n : ℕ} (A : M n) (h : A.det ≠ 0) : conicColumns A ↔ ∀ i, 0 ≤ ∑ j, A⁻¹ i j := by
  have hu := isUnit_iff_ne_zero.mpr h
  constructor
  · rintro ⟨x,hx,he⟩ i
    have e := congrArg A⁻¹.mulVec he
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at e
    simpa [e, Matrix.mulVec, dotProduct] using hx i
  · intro ha
    refine ⟨A⁻¹.mulVec 1, ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using ha
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_309980.main := by
  intro n A hn hd _ ha
  have hu := isUnit_iff_ne_zero.mpr ha
  refine ⟨rows A ha, ?_, ?_, ?_⟩
  · rw [rows A ha]
    have he (i : Fin n) : (A.updateCol i 1).det = A.det * (∑ j, A⁻¹ i j) := by
      have hh := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A 1 hu) i
      simpa [Matrix.cramer_apply, Matrix.mulVec, dotProduct] using hh.symm
    simp only [he, ← mul_assoc]
    have hp : 0 < A.det * A.det := mul_self_pos.mpr ha
    simp [hp]
  · intro h
    let k : Fin n := ⟨0, hn⟩
    let d : Fin n → ℝ := fun j => if j = k then 1 else 0
    have ht : (Matrix.diagonal d).trace = 1 := by simp [d, Matrix.trace_diagonal]
    have hk := h d ht k
    rw [← Matrix.mulVec_mulVec] at hk
    simp [Matrix.mulVec, dotProduct, d, Matrix.diagonal, hd] at hk
  · rw [rows _ (by simpa using ha)]
    have e (x : Fin n → ℝ) : ∑ i, (A⁻¹.mulVec x) i = ∑ j, (∑ i, A⁻¹ i j) * x j := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    simp only [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    constructor
    · intro H k
      by_contra! hk
      let z : Fin n → ℝ := fun j => if j = k then (∑ i, A⁻¹ i k)⁻¹ else 0
      apply H
      refine ⟨A⁻¹.mulVec z, ?_, ?_⟩
      · rw [e]
        simp [z, mul_ite, ne_of_lt hk]
      · intro i
        rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
        by_cases h : i = k <;> simp [z, h, le_of_lt hk]
    · rintro H ⟨x,hx,hy⟩
      have hneg (i : Fin n) : A.mulVec x i ≤ 0 := by simpa [Matrix.neg_mulVec] using hy i
      have he := e (A.mulVec x)
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, hx] at he
      have hh : (∑ j, (∑ i, A⁻¹ i j) * A.mulVec x j) ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (H j) (hneg j)
      linarith
