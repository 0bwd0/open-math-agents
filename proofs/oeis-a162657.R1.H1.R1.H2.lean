import OMAReductions.R_oeis_a162657_R1_H1_R1

-- Step oeis-a162657.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a162657.R1.H1.R1
-- Credit: @0bwd0
-- H2 := ∀ m : ℕ, (∑ d ∈ m.divisors, d) = ArithmeticFunction.sigma 1 m

theorem OMA.solution : OMA.R_oeis_a162657_R1_H1_R1.H2 := by
  intro m
  rw [ArithmeticFunction.sigma_apply]
  simp
