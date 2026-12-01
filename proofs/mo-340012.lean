import OMAStatements.S_mo_340012
import Mathlib

open OMA.S_mo_340012

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro R _ a A b B g s t h hg ht hh
  subst g
  have left : Function.LeftInverse (splitCoords s) (phi h t) := by
    rintro ⟨x,y,X,Y⟩
    simp only [splitCoords, phi, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination x*hh + (x-X)*h*ht
    · linear_combination y*hh + (y-Y)*h*ht
    · linear_combination X*hh - (x-X)*h*ht
    · linear_combination Y*hh - (y-Y)*h*ht
  refine ⟨left, ?_, ?_⟩
  · rintro ⟨u,w,v,z⟩
    simp only [splitCoords, phi, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination u*hh
    · linear_combination w*s*t*hh + w*ht
    · linear_combination v*hh
    · linear_combination z*s*t*hh + z*ht
  · intro P
    suffices eqv : ∀ Q, productChart a A b B s (splitCoords s Q) ↔ weilChart a A b B (s^2) Q by
      simpa only [left P] using eqv (phi h t P)
    rintro ⟨u,w,v,z⟩
    simp only [productChart, weilChart, splitCoords]
    constructor
    · rintro ⟨hp,hm⟩
      constructor
      · linear_combination h*hp + h*hm - (v^2+s^2*z^2-(u^3+3*s^2*u*w^2+a*u+A*s^2*w+b))*hh
      · linear_combination h*t*hp - h*t*hm - (2*v*z-(s^2*w^3+3*u^2*w+a*w+A*u+B))*s*t*hh - (2*v*z-(s^2*w^3+3*u^2*w+a*w+A*u+B))*ht
    · rintro ⟨hp,hm⟩
      constructor
      · linear_combination hp + s*hm
      · linear_combination hp - s*hm
