import OMAStatements.S_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn' : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  by_cases h : a + b < n
  · rw [if_pos h, Nat.mod_eq_of_lt h, Nat.cast_add, add_div]
  · have hle : n ≤ a + b := by omega
    have hlt : a + b - n < n := by omega
    rw [if_neg h, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt,
      Nat.cast_sub hle, Nat.cast_add, sub_div, add_div, div_self hn']
