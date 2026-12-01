import OMAStatements.S_mo_259965
import Mathlib
open Matrix
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_259965.main := by
  classical
  intro m hm N hn S A s σ U V hU hU' hV hV' hs hσ hg
  let B := Uᵀ * A * U
  let Q := Uᵀ * V
  let D := diagonal s
  have ha : Aᵀ = -A := by ext i j; simp [A, Matrix.transpose_apply]; ring
  have hb : Bᵀ = -B := by simp [B, Matrix.transpose_mul, ha, Matrix.mul_assoc]
  have hb0 (i) : B i i = 0 := by
    have h := congrFun (congrFun hb i) i
    change B i i = -B i i at h
    linarith
  have hsum : S + A = N := by ext i j; simp [S,A]; ring
  have ht : Uᵀ * N * U = D + B := by conv_lhs => rw [← hsum, Matrix.mul_add, Matrix.add_mul, hs]
  have hQt : Qᵀ = Vᵀ * U := by simp [Q, Matrix.transpose_mul]
  have hq1 : Q * Qᵀ = 1 := by rw [hQt]; change Uᵀ * V * (Vᵀ * U) = 1; simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc Uᵀ, hV', Matrix.mul_one, hU]
  have hq2 : Qᵀ * Q = 1 := by rw [hQt]; change Vᵀ * U * (Uᵀ * V) = 1; simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc Vᵀ, hU', Matrix.mul_one, hV]
  have hgram : (D+B)ᵀ * (D+B) = Q * diagonal (fun i => σ i ^ 2) * Qᵀ := by
    rw [← ht, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQt]
    unfold Q
    calc
      _ = Uᵀ * (Nᵀ * N) * U := by simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc (Uᵀ * Nᵀ), hU', Matrix.mul_one]
      _ = _ := by rw [hg]; simp only [Matrix.mul_assoc]
  refine ⟨fun i j => Q i j ^ 2, fun i => (Bᵀ * B) i i, fun i j => sq_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun hq1 i) i
  · intro i; simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun hq2 i) i
  · intro i; simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (B j i))
  · change (Bᵀ * B).trace = _
    rw [hb, Matrix.neg_mul, Matrix.trace_neg]; congr 1
    unfold B
    calc
      _ = (Uᵀ * (A * A) * U).trace := by simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc (Uᵀ * A), hU', Matrix.mul_one]
      _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · intro i
    have h := congrFun (congrFun hgram i) i
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply] at h
    simpa [D, Matrix.mul_apply, Matrix.diagonal_apply, hb0, pow_two, mul_assoc, mul_left_comm, mul_comm] using h
