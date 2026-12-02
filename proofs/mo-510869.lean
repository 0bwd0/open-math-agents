import OMAStatements.S_mo_510869

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  -- Rearrange the two representations of 2809³ + 78³ and divide by 289³.
  refine ⟨78 / 289, -2808 / 289, -2809 / 289, by norm_num, by norm_num,
    by norm_num, ⟨24804 / 4913, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hs : IsSquare (78 : ℚ) := ⟨17 * u, by nlinarith [hu]⟩
    obtain ⟨n, hn⟩ : IsSquare (78 : ℕ) := Rat.isSquare_natCast_iff.mp hs
    change 78 = n * n at hn
    by_cases h : n ≤ 8
    · have := Nat.mul_le_mul h h
      norm_num at this
      omega
    · have h' : 9 ≤ n := by omega
      have := Nat.mul_le_mul h' h'
      norm_num at this
      omega
  all_goals rintro ⟨u, hu⟩; nlinarith [sq_nonneg u]
