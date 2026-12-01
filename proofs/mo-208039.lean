import OMAStatements.S_mo_208039
import Mathlib

open OMA.S_mo_208039

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hx hy ht
  rintro ⟨p, hp, h⟩
  have a (i j : ℤ) : mass (p 1) i j = step dx dy dt (mass (PMF.pure (0,0))) i j := by
    simpa [hp] using h 0 i j
  have b := h 1 (-1) 1
  norm_num [step] at b
  simp only [a] at b
  norm_num [step, mass, PMF.pure_apply] at b
  have hn := ENNReal.toReal_nonneg (a := p 2 (-1,1))
  have hpos : 0 < dy * dt / dx := by positivity
  linarith
