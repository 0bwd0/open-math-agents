import OMAReductions.R_oeis_a084743_R1
import Mathlib

-- Step oeis-a084743.R1.H1: hypothesis H1 of reduction oeis-a084743.R1

/-!
Finite range `n ≤ 4`: `1 ^ 1 + 1 = 2`, `2 ^ 1 + 1 = 3`, `3 ^ 2 + 2 = 11` and `4 ^ 1 + 1 = 5`
are prime.
-/

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  unfold OMA.R_oeis_a084743_R1.H1
  intro n h1 h4
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨1, le_rfl, by norm_num⟩
