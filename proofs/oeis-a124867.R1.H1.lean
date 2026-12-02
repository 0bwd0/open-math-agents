import OMAReductions.R_oeis_a124867_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124867_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [(2, 3), (2, 5), (2, 7), (2, 11), (2, 13), (2, 19), (2, 97), (2, 107), (2, 109), (2, 149), (3, 5), (3, 7), (3, 11), (3, 13), (5, 7), (5, 13), (5, 19), (7, 79)], _).elim fun x h => ⟨x.1, x.2, n - x.1 - x.2, h.2⟩
  interval_cases n <;> norm_num
