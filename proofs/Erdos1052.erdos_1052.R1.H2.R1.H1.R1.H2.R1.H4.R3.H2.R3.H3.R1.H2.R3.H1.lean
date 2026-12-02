import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3

theorem OMA.aux_main : ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ 2 ^ padicValNat 2 n ≤ n := by
  intro n hn
  exact ⟨pow_padicValNat_dvd, Nat.le_of_dvd hn pow_padicValNat_dvd⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H1 := OMA.aux_main
