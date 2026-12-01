import OMAStatements.S_mo_181283
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  constructor
  · exact ⟨1,0,0,1,by norm_num⟩
  intro a b c d h ⟨x,y,h₁,h₂,_⟩
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  have hu : a*Real.cos y+b*Real.sin y=0 := by
    linear_combination Real.cos x*h₁ - Real.sin x*h₂ - (a*Real.cos y+b*Real.sin y)*hx
  have hv : c*Real.cos y+d*Real.sin y=0 := by
    linear_combination Real.sin x*h₁ + Real.cos x*h₂ - (c*Real.cos y+d*Real.sin y)*hx
  have hc : (a*d-b*c)*Real.cos y=0 := by linear_combination d*hu-b*hv
  have hs : (a*d-b*c)*Real.sin y=0 := by linear_combination a*hv-c*hu
  rw [((mul_eq_zero.mp hc).resolve_left h), ((mul_eq_zero.mp hs).resolve_left h)] at hy
  norm_num at hy
