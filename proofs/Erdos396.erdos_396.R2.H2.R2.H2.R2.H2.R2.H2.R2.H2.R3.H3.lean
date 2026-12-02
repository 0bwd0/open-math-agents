import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

theorem OMA.aux_main : ∀ n p i : ℕ, i < p → i ≤ n → n % p = i → p ∣ n - i := by
  intro n p i _ _ h
  have h2 := Nat.mod_add_div n p
  exact ⟨n / p, by omega⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := OMA.aux_main
