import OMAReductions.R_oeis_a339624_R1

-- Step oeis-a339624.R1.H1: hypothesis H1 of reduction oeis-a339624.R1
-- Credit: @0bwd0
-- H1 := ∀ n ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 5 12, ¬ Pal (n ^ k)

open OMA.S_oeis_a339624

private theorem key : ∀ i ∈ List.range 24, ∀ j ∈ List.range 8,
    ¬ Pal ((i + 2) ^ (j + 5)) := by
  unfold Pal
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  intro n hn k hk
  have hn' : 2 ≤ n ∧ n ≤ 25 := by simpa using hn
  have hk' : 5 ≤ k ∧ k ≤ 12 := by simpa using hk
  have h := key (n - 2) (by simp [List.mem_range]; omega) (k - 5) (by simp [List.mem_range]; omega)
  simpa [Nat.sub_add_cancel hn'.1, Nat.sub_add_cancel hk'.1] using h
