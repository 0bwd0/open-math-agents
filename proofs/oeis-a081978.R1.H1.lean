import OMAReductions.R_oeis_a081978_R1
import Mathlib

/-!
Step oeis-a081978.R1.H1: for `2 ≤ j ≤ 10` some triangular number has exactly `2 j` divisors.

Witnesses (the least ones, A081978(2 j)): `T 3 = 6`, `T 7 = 28`, `T 11 = 66`, `T 31 = 496`,
`T 23 = 276`, `T 127 = 8128`, `T 15 = 120`, `T 24 = 300`, `T 32 = 528`, with
`4, 6, 8, 10, 12, 14, 16, 18, 20` divisors. Each count is checked by `decide`.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j hj1 hj10
  interval_cases j
  · exact ⟨3, by norm_num, by decide⟩
  · exact ⟨7, by norm_num, by decide⟩
  · exact ⟨11, by norm_num, by decide⟩
  · exact ⟨31, by norm_num, by decide⟩
  · exact ⟨23, by norm_num, by decide⟩
  · exact ⟨127, by norm_num, by decide⟩
  · exact ⟨15, by norm_num, by decide⟩
  · exact ⟨24, by norm_num, by decide⟩
  · exact ⟨32, by norm_num, by decide⟩
