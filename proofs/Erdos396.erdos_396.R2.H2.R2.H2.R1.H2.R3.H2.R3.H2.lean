import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Step `H2` of the reduction `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R3.H2`

Beyond the logarithm the divisor `p ^ j` exceeds `2 * n` (via `Nat.lt_pow_succ_log_self`), so the quotient is `0`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro n p hp hn j hj
  refine Nat.div_eq_of_lt ?_
  have hlt : (2 * n) < p ^ (Nat.log p (2 * n) + 1) := by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
  have hle : Nat.log p (2 * n) + 1 ≤ j := by omega
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos hle)
