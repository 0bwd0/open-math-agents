import OMAStatements.S_mo_149612
import Mathlib
open OMA.S_mo_149612
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149612.main) := by
  intro h
  obtain ⟨p,q,r,s,hd,he⟩ := h (1,3,-33,-113) (2,18,36,-15) (by decide) (by decide) ⟨1,0,0,1,by decide,by decide⟩
  have ha := congrArg Prod.fst he
  have hh := congrArg (fun X => (hess X).1) he
  dsimp [subC] at ha
  dsimp [subC,hess] at hh
  have key : (p*s-q*r)^2 * (108*p^2+918*p*r+2106*r^2) = 108 := by
    linear_combination hh
  rw [hd] at key
  have bound : (4*p+17*r)^2 + 23*r^2 = 16 := by nlinarith only [key]
  have hr : r = 0 := by
    by_contra hn
    have hp : 1 ≤ r^2 := by rcases lt_or_gt_of_ne hn with hl|hl <;> nlinarith
    nlinarith [sq_nonneg (4*p+17*r)]
  subst r
  norm_num at ha key
  have hp : p = 1 ∨ p = -1 := by
    have : (p-1)*(p+1)=0 := by nlinarith
    rcases mul_eq_zero.mp this with h|h <;> omega
  rcases hp with h|h <;> subst p <;> norm_num at ha
