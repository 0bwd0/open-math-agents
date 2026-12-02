import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2

theorem OMA.aux_main : ∀ a B : ℕ, 2 ^ a + 1 ≤ B → a ≤ Nat.log 2 B := by
  intro a B h
  have hpos := Nat.two_pow_pos a
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H2_R2.H2 := OMA.aux_main
