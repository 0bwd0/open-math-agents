import OMAStatements.S_mo_231738
import Mathlib

open scoped BigOperators
open Matrix OMA.S_mo_231738

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  have h0 : v 0 = ![1,0] := rfl
  have h1 : v 1 = ![0,1] := rfl
  have h2 : v 2 = ![1,1] := rfl
  have h3 : v 3 = ![1,-1] := rfl
  constructor
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [step, proj, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_four, h0, h1, h2, h3]
  constructor
  · intro x
    refine ⟨x 0, x 1, ?_⟩
    funext i
    fin_cases i <;> simp [h0,h1]
  constructor
  · intro h
    have hh := h 0 2 (by decide)
    norm_num [ip, Fin.sum_univ_two, h0,h2] at hh
  · rw [show ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ : Fin 2 => (1/2 : ℝ)) by
      ext i j
      by_cases hij : i = j
      · subst i; simp
      · simp [hij]]
    rw [Matrix.rank_diagonal]
    norm_num
