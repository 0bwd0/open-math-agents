import OMAReductions.R_oeis_a362001_R1

-- Step oeis-a362001.R1.H1: hypothesis H1 of reduction oeis-a362001.R1
-- Credit: @0bwd0
-- H1 := ∀ k ∈ Finset.Icc 328 350,
--   (Nat.digits 10 (k ^ 2)).Sublist (Nat.digits 10 (2 ^ k))

private theorem key : ∀ j ∈ List.range 23,
    (Nat.digits 10 ((j + 328) ^ 2)).Sublist (Nat.digits 10 (2 ^ (j + 328))) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  intro k hk
  have hk' : 328 ≤ k ∧ k ≤ 350 := by simpa using hk
  have hj : k - 328 ∈ List.range 23 := by
    simp [List.mem_range]
    omega
  have h := key (k - 328) hj
  simpa [Nat.sub_add_cancel hk'.1] using h
