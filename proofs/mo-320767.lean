import OMAStatements.S_mo_320767
import Mathlib
open OMA.S_mo_320767
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  let W : Mat := !![10,0;0,10]
  let E : Mat := !![1,0;0,1]
  let D : Mat := !![1,0;0,-1]
  let x : Vec := ![1,1]
  have hw : W = (10 : ℝ) • E := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W,E]
  have hd : ‖D‖ = ‖E‖ := by norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,D,E,Real.norm_eq_abs]
  refine ⟨W,W,E,D,x,x,100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,Real.norm_eq_abs] <;> positivity
  · intro h; have hh := congrFun h 0; norm_num [x] at hh
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · norm_num [x, Fin.sum_univ_two]
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,E,Matrix.add_apply,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,E,Matrix.sub_apply,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,D,Matrix.add_apply,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · norm_num [Matrix.frobenius_norm_def, Fin.sum_univ_two,W,D,Matrix.sub_apply,Real.norm_eq_abs,← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  · rw [hw,norm_smul]; norm_num
  · rw [hd,hw,norm_smul]; norm_num
  · norm_num [meanChange,output,Matrix.mulVec,dotProduct,Fin.sum_univ_two,W,E,D,x,Matrix.add_apply,Matrix.sub_apply]
