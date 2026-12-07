import OMAReductions.R_oeis_a110096_R1

-- Step oeis-a110096.R1.H1: hypothesis H1 of reduction oeis-a110096.R1
-- Credit: @58trgrgy2s-oss
-- k = 1605 is valid for every n ≤ 8 (1605 + 2^i prime for i = 1..8), so a n = Nat.find _ is a valid k, hence positive.

namespace OMA.P_oeis_a110096_R1_H1

theorem pos_of_valid (n k : ℕ) (h : OMA.S_oeis_a110096.IsValid n k) : 0 < OMA.S_oeis_a110096.a n := by
  classical
  unfold OMA.S_oeis_a110096.a
  have hex : ∃ k : ℕ, OMA.S_oeis_a110096.IsValid n k := ⟨k, h⟩
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1

theorem valid_1605 (n : ℕ) (hn : n ≤ 8) : OMA.S_oeis_a110096.IsValid n 1605 := by
  refine ⟨by norm_num, fun i hi => ?_⟩
  rw [Finset.mem_Icc] at hi
  have : i ≤ 8 := by omega
  obtain ⟨h1, -⟩ := hi
  interval_cases i <;> norm_num

end OMA.P_oeis_a110096_R1_H1

theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n _ h2
  exact OMA.P_oeis_a110096_R1_H1.pos_of_valid n 1605 (OMA.P_oeis_a110096_R1_H1.valid_1605 n h2)
