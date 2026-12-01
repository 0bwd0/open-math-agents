import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R3.H1`

Floor division is sub-multiplicative enough: `2 * (n / p ^ j) <= (2 * n) / p ^ j` is `Nat.mul_div_le_mul_div_assoc`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro n p j hp
  exact Nat.mul_div_le_mul_div_assoc 2 n _
