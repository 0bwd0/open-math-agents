import OMAStatements.S_mo_17384
import Mathlib
open OMA.S_mo_17384
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_17384.main) := by
  intro h
  let A : M 2 := !![10, 0; 0, 5]
  let B : M 2 := !![6, 8; -4, 3]
  have hg : A * A.conjTranspose = B * B.conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hs : singular A = singular B := by
    funext i
    unfold singular
    congr 1
    generalize_proofs p q
    congr 2
  obtain ⟨e, he⟩ := h 2 (by decide) A B (by norm_num [A, Matrix.det_fin_two]) (by norm_num [B, Matrix.det_fin_two]) hs
  let u : Fin 2 → ℝ := ![1,0]
  let v : Fin 2 → ℝ := ![-1,0]
  let x : body A := ⟨A.mulVec u, u, by norm_num [Fin.sum_univ_two, u], rfl⟩
  let y : body A := ⟨A.mulVec v, v, by norm_num [Fin.sum_univ_two, v], rfl⟩
  have hd := he x y
  have hxy : sqDist x.val y.val = 400 := by norm_num [sqDist, x, y, A, u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hxy] at hd
  have bound (z : body B) : |z.val 0| ≤ 8 ∧ |z.val 1| ≤ 4 := by
    obtain ⟨z, w, hw, rfl⟩ := z
    change ∑ i, |w i| ≤ 1 at hw
    rw [Fin.sum_univ_two] at hw
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · calc
        _ ≤ |6 * w 0| + |8 * w 1| := abs_add_le _ _
        _ ≤ 8 := by rw [abs_mul, abs_mul]; norm_num; linarith [abs_nonneg (w 0)]
    · calc
        _ ≤ |-(4 * w 0)| + |3 * w 1| := abs_add_le _ _
        _ ≤ 4 := by rw [abs_neg, abs_mul, abs_mul]; norm_num; linarith [abs_nonneg (w 1)]
  obtain ⟨hx0,hx1⟩ := bound (e x)
  obtain ⟨hy0,hy1⟩ := bound (e y)
  rw [abs_le] at hx0 hx1 hy0 hy1
  have h0 : ((e x).val 0 - (e y).val 0)^2 ≤ (16:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  have h1 : ((e x).val 1 - (e y).val 1)^2 ≤ (8:ℝ)^2 := sq_le_sq' (by linarith) (by linarith)
  simp only [sqDist, Fin.sum_univ_two] at hd
  linarith
