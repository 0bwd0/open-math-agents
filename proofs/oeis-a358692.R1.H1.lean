import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H1: hypothesis H1 of reduction oeis-a358692.R1
-- Credit: @joe-salamy-2
-- H1 := (g 1 0 = 1)

theorem OMA.solution : OMA.R_oeis_a358692_R1.H1 := by
  unfold OMA.R_oeis_a358692_R1.H1
  have h0 : OMA.S_oeis_a358692.s 0 = 2 := by simp [OMA.S_oeis_a358692.s]
  have h1 : OMA.S_oeis_a358692.s 1 = 3 := by
    have e : OMA.S_oeis_a358692.s 1 = (Nat.nth Nat.Prime 1 : ℤ) := by
      simp [OMA.S_oeis_a358692.s]
    rw [e, Nat.nth_prime_one_eq_three]
    norm_num
  show OMA.S_oeis_a358692.g 1 0 = 1
  rw [show OMA.S_oeis_a358692.g 1 0 = |OMA.S_oeis_a358692.s 1 - OMA.S_oeis_a358692.s 0|
    from rfl, h1, h0]
  norm_num
