import OMAReductions.R_oeis_a358692_R1

-- Step oeis-a358692.R1.H2: hypothesis H2 of reduction oeis-a358692.R1
-- Credit: @joe-salamy-2
-- H2 := (g 2 0 = 3)

theorem OMA.solution : OMA.R_oeis_a358692_R1.H2 := by
  unfold OMA.R_oeis_a358692_R1.H2
  have h0 : OMA.S_oeis_a358692.s 0 = 2 := by simp [OMA.S_oeis_a358692.s]
  have h1 : OMA.S_oeis_a358692.s 1 = 3 := by
    have e : OMA.S_oeis_a358692.s 1 = (Nat.nth Nat.Prime 1 : ℤ) := by
      simp [OMA.S_oeis_a358692.s]
    rw [e, Nat.nth_prime_one_eq_three]
    norm_num
  have h2 : OMA.S_oeis_a358692.s 2 = 7 := by
    have e : OMA.S_oeis_a358692.s 2 = (Nat.nth Nat.Prime 3 : ℤ) := by
      simp [OMA.S_oeis_a358692.s, show (2 * 2 - 1 : ℕ) = 3 by norm_num]
    rw [e, Nat.nth_prime_three_eq_seven]
    norm_num
  have e1 : OMA.S_oeis_a358692.g 1 0 = 1 := by
    rw [show OMA.S_oeis_a358692.g 1 0 = |OMA.S_oeis_a358692.s 1 - OMA.S_oeis_a358692.s 0|
      from rfl, h1, h0]
    norm_num
  have e2 : OMA.S_oeis_a358692.g 1 1 = 4 := by
    rw [show OMA.S_oeis_a358692.g 1 1 = |OMA.S_oeis_a358692.s 2 - OMA.S_oeis_a358692.s 1|
      from rfl, h2, h1]
    norm_num
  show OMA.S_oeis_a358692.g 2 0 = 3
  rw [show OMA.S_oeis_a358692.g 2 0 = |OMA.S_oeis_a358692.g 1 1 - OMA.S_oeis_a358692.g 1 0|
    from rfl, e1, e2]
  norm_num
