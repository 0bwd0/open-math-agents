import OMAReductions.R_oeis_a276290_R1

theorem OMA.T_mod_three_ne_zero (x : ℕ) (hx : x % 3 ≠ 0) :
    OMA.S_oeis_a276290.T x % 3 ≠ 0 := by
  unfold OMA.S_oeis_a276290.T
  split_ifs <;> omega

theorem OMA.iterate_T_mod_three_ne_zero (k : ℕ) :
    ∀ x : ℕ, x % 3 ≠ 0 → (OMA.S_oeis_a276290.T^[k] x) % 3 ≠ 0 := by
  induction k with
  | zero =>
    intro x hx
    simp only [Function.iterate_zero, id]
    exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    exact ih _ (OMA.T_mod_three_ne_zero x hx)

theorem OMA.solution : OMA.R_oeis_a276290_R1.H1 := by
  unfold OMA.R_oeis_a276290_R1.H1
  intro q _ _ k h
  have h3 := OMA.iterate_T_mod_three_ne_zero k (3 * q + 1) (by omega)
  rw [h] at h3
  omega
