import OMAStatements.S_mo_245331
import Mathlib
open OMA.S_mo_245331
open scoped Matrix.Norms.L2Operator
noncomputable section
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def a : M := !![0,1;0,0]
private def d : M := !![1/2,0;0,1]
private def t : M := !![2,0;0,1]
private theorem td : t * d = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [t,d,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
private def u : Mˣ := Units.mkOfMulEqOne t d td
private theorem astar : star a = !![0,0;1,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [a,Matrix.star_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245331.main) := by
  intro h
  have hu : (u : M) = a * star a + 1 := by
    change t = _
    rw [astar]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [t,a,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have he := h M a u hu
  change beta a d * beta a d = beta a d at he
  have bad := congrArg (fun b : Matrix (Fin 2) (Fin 2) M => b 1 1 1 1) he
  simp only [beta, astar] at bad
  norm_num [a,d,Matrix.mul_apply,Fin.sum_univ_two] at bad
