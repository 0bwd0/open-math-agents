import OMAReductions.R_oeis_a341658_R2

-- The reduction establishes the lower bound using multiplicativity of the
-- divisor count and a finite check of the neighbors supported on 2 and 3.
theorem OMA.solution : OMA.R_oeis_a341658_R2.H1 := by
  exact OMA.R_oeis_a341658_R2.lower_bound
