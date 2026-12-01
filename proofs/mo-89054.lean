import OMAStatements.S_mo_89054
import Mathlib
open OMA.S_mo_89054

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  intro a b c B _ _ _ _ m n hm hn
  obtain ⟨x,y,z,w,rfl⟩ := hm
  obtain ⟨u,v,k,l,rfl⟩ := hn
  refine ⟨x*u-a*c*y*v-B*(a*z*k+b*z*l+c*w*l),
    x*v+y*u+b*y*v-B*(w*k-z*l),
    x*k-c*y*l+z*(u+b*v)+c*w*v,
    x*l+a*y*k+b*y*l+w*u-a*z*v, ?_⟩
  unfold h
  ring
