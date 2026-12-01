import OMAStatements.S_mo_369180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369180.main := by
  let i : (ℝ × ℝ) →ₗ[ℝ] (ℝ → ℝ) := {
    toFun := fun p x => p.1 * x + p.2
    map_add' := by intro a b; ext x; change (a.1 + b.1) * x + (a.2 + b.2) = a.1*x+a.2+(b.1*x+b.2); ring
    map_smul' := by intro r a; ext x; change (r*a.1)*x+r*a.2 = r*(a.1*x+a.2); ring }
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, i, fun p => (p.1*p.1, p.1*p.2+p.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change a.1 * 0 + a.2 = b.1 * 0 + b.2 at h0
    change a.1 * 1 + a.2 = b.1 * 1 + b.2 at h1
    apply Prod.ext <;> linarith
  · intro p
    change ContDiff ℝ 1 (fun x : ℝ => p.1*x+p.2)
    fun_prop
  · refine ⟨(1,0),0,1,?_⟩
    change (1:ℝ)*0+0 ≠ 1*1+0
    norm_num
  · intro p x
    change p.1*p.1*x+(p.1*p.2+p.2) = p.1*(p.1*x+p.2)+p.2
    ring
  · fun_prop
