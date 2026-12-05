import OMAReductions.R_oeis_a362450_R1

-- Step oeis-a362450.R1.H1: hypothesis H1 of reduction oeis-a362450.R1
-- Credit: @0bwd0
-- H1 := ∀ n : ℕ, n ≤ 8 → T n 0 ≤ 1

private theorem key : ∀ n ∈ List.range 9, OMA.S_oeis_a362450.T n 0 ≤ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  have hlt : n < 9 := Nat.lt_succ_of_le hn
  exact key n (by simpa [List.mem_range] using hlt)
