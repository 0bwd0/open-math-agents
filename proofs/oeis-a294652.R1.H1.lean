import OMAReductions.R_oeis_a294652_R1

open OMA.S_oeis_a294652

-- Step oeis-a294652.R1.H1: hypothesis H1 of reduction oeis-a294652.R1
-- Credit: @0bwd0
-- H1 := ∀ k : ℕ, 446 < k → k ≤ 460 → digsum (4 ^ k - 1) < 3 * k

private theorem key : ∀ j ∈ List.range 14, digsum (4 ^ (j + 447) - 1) < 3 * (j + 447) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k hk1 hk2
  have hmem : k - 447 ∈ List.range 14 := by
    simp [List.mem_range]
    omega
  have hkj : (k - 447) + 447 = k := Nat.sub_add_cancel (by omega)
  have h := key (k - 447) hmem
  simpa [hkj] using h
