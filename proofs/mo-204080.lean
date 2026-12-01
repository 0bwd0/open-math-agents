import OMAStatements.S_mo_204080
import Mathlib
open OMA.S_mo_204080
noncomputable section
private def d (i : I) : ℝ := if i = 0 then 1 else -1
private def F : E →L[ℝ] E := ContinuousLinearMap.pi (fun i => d i • ContinuousLinearMap.proj i)
private theorem act (x : E) (i : I) : F x i = d i * x i := rfl
private theorem J (x : E) (a i : I) : jac F x a i = d a * (Pi.single i 1 : E) a := by rw [jac, F.fderiv]; rfl
private theorem invF (x : E) : F (F x) = x := by ext i; simp only [act]; unfold d; split <;> ring
private def s : E := ![1,0]
private def r (a j : I) : ℝ := if a = 0 ∧ j = 1 then 1 else 0
private def t (a i j : I) : ℝ := if a = 0 ∧ i = 0 ∧ j = 1 then -2 else if a = 1 ∧ i = 1 ∧ j = 0 then 1 else 0
theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨F,F,fun _ => s,fun _ => r,fun _ => t,F.contDiff,F.contDiff,invF,invF,F.map_zero,contDiff_const,contDiff_const,contDiff_const,?_,?_,?_,?_⟩
  · intro x a; fin_cases a <;> norm_num [Fin.sum_univ_two,J,d,s,Pi.single_apply]
  · intro x a j; fin_cases a <;> fin_cases j <;> norm_num [Fin.sum_univ_two,J,d,s,r,t,Pi.single_apply]
  · intro x; refine ⟨0,1,?_⟩; norm_num [Fin.sum_univ_two,s,t]
  · rintro ⟨Q,_,h⟩; specialize h 0 1 1 0; norm_num [Fin.sum_univ_two,J,d,t,Pi.single_apply] at h
end
