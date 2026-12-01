import OMAStatements.S_mo_496887
import Mathlib

open OMA.S_mo_496887 Matrix
open scoped ComplexOrder

private noncomputable def weight (i : ABIndex 2) : ℂ := if (i.1.val = i.2.val) then 1 / 2 else 0
private noncomputable def state : Matrix (ABIndex 2) (ABIndex 2) ℂ := diagonal weight

private lemma sum_A (f : AIndex 2 → ℂ) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma weight_nonneg (i : ABIndex 2) : 0 ≤ weight i := by
  unfold weight
  split <;> norm_num [Complex.nonneg_iff]

private lemma state_trace : state.trace = 1 := by
  norm_num [state, Matrix.trace, Fintype.sum_prod_type, sum_A, Fin.sum_univ_two, weight]

private lemma state_marginal : marginal state = diagonal (fun _ => (1 / 2 : ℂ)) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [marginal, state, weight, Fin.sum_univ_two, Matrix.diagonal_apply]

private lemma state_mu (i : Fin 3) : mu state i = 0 := by
  fin_cases i <;>
    norm_num [mu, state, Matrix.trace, Matrix.diagonal_mul, Matrix.kronecker_apply,
      Fintype.sum_prod_type, sum_A, Fin.sum_univ_two, weight, pauli]

private lemma state_det : state.det = 0 := by
  rw [state, Matrix.det_diagonal]
  exact Finset.prod_eq_zero (Finset.mem_univ ((0, 1) : ABIndex 2)) (by norm_num [weight])

theorem OMA.solution : type_of% @OMA.S_mo_496887.main := by
  have hs : state.PosSemidef := Matrix.PosSemidef.diagonal weight_nonneg
  constructor
  · intro N hN
    refine ⟨state, hs, state_trace, ?_, ?_, ?_⟩
    · rw [state_marginal]
      apply Matrix.PosDef.diagonal
      intro i
      norm_num [Complex.pos_iff]
    · have hz : blochLength state = 0 := by simp [blochLength, state_mu]
      rw [hz]
      apply hN
      rw [state_marginal]
      intro he
      have h := congr_fun (congr_fun he (0 : AIndex 2)) (0 : AIndex 2)
      norm_num at h
    · intro h
      exact (hs.posDef_iff_det_ne_zero.mp h) state_det
  · intro n hn ρ hρ ht
    exact hρ.posDef_iff_det_ne_zero
