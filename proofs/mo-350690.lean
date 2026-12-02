import OMAStatements.S_mo_350690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have h2 := hasDerivAt_pow n x
  have h3 := h.unique h2
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx : x ^ (n - 1) = 0 := by
    rcases mul_eq_zero.mp h3.symm with h4 | h4
    · exact absurd h4 hn0
    · exact h4
  have hx0 : x = 0 := pow_eq_zero_iff (by omega) |>.mp hx
  subst hx0
  exact zero_pow (by omega)
