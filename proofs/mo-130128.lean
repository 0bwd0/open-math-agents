import OMAStatements.S_mo_130128
import Mathlib

open Matrix OMA.S_mo_130128

private noncomputable def B : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if i = j then 1 else -(1/4)

private theorem posB : B.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [B, eq_comm]
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! he
      apply hx
      funext i
      fin_cases i <;> simp_all
    simp +decide [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rcases hn with h|h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0-x 1), sq_nonneg (x 0-x 2), sq_nonneg (x 1-x 2)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130128.main) := by
  intro h
  let d : Fin 3 → ℕ := fun _ => 1
  let f : Idx d → Fin 3 := Sigma.fst
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij
    change i = j at hij
    subst j
    congr 1
    exact Subsingleton.elim _ _
  let A := B.submatrix f f
  obtain ⟨r,M,N,hr,_,hc⟩ := h d (by intro i; decide) A (posB.submatrix inj) (by intro i a b; have hab : a = b := Subsingleton.elim _ _; subst b; simp [A, Matrix.submatrix_apply, f, B])
  have le : r ≤ 1 := (hr 0).1
  have e01 := hc 0 1 (by decide) 0 0
  have e12 := hc 1 2 (by decide) 0 0
  have e02 := hc 0 2 (by decide) 0 0
  interval_cases r
  · simp +decide [A, B, f, Matrix.submatrix_apply, Matrix.mul_apply] at e01
  · simp +decide [A, B, f, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply] at e01 e12 e02
    have hh := congrArg₂ (fun x y : ℝ => x*y) e01 e12
    nlinarith [sq_nonneg (M 1 0 0), congrArg (fun x : ℝ => x*(M 1 0 0)^2) e02]
