import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-!
# Step `H1` of the reduction `Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R2.H1.R2`

Adding `1` to a multiple of `p ^ e` makes it coprime to `p ^ e`: `coprime_add_self_left`
reduces the claim to `Coprime 1 (p ^ e)`, and `1` is coprime to everything.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact (Nat.coprime_one_left_iff (p ^ e)).2 trivial
