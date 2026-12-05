import OMAReductions.R_oeis_a360587_R1

-- Step oeis-a360587.R1.H1: hypothesis H1 of reduction oeis-a360587.R1
-- Credit: @0bwd0
-- H1 := ∀ k : ℕ, 1 ≤ k → k ≤ 40 →
--   2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (k + i))

private theorem key : ∀ j ∈ List.range 40,
    2 ∈ Nat.digits 10 (∏ i ∈ Finset.range 31, (j + 1 + i)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a360587_R1.H1 := by
  intro k hk1 hk2
  have hj : k - 1 ∈ List.range 40 := by simp [List.mem_range]; omega
  have h := key (k - 1) hj
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using h
