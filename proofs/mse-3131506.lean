import OMAStatements.S_mse_3131506

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have h2a := ha.two_le
    have h2b := hb.two_le
    have hne : ¬ n.Prime → a ≠ b := fun hn e => hn (by
      have : n = a := by omega
      rw [this]; exact ha)
    rcases le_total a b with h | h
    · refine ⟨b, hb, by omega, by omega, fun hn => ?_⟩
      have := hne hn; omega
    · refine ⟨a, ha, by omega, by omega, fun hn => ?_⟩
      have := hne hn; omega
  · intro n p q r hn hp1 hp2 hr1 hr2 hr hq
    have : q ≤ r := by
      by_contra hqr
      exact hq r (by nlinarith) (by omega) hr
    have h1 : q < (n+2)^2 := by omega
    calc q * n^2 < (n+2)^2 * n^2 := by apply Nat.mul_lt_mul_of_pos_right h1; positivity
      _ ≤ p * (n+2)^2 := by nlinarith
