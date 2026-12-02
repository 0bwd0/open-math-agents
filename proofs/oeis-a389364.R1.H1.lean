import OMAReductions.R_oeis_a389364_R1

/-! Deleting a division by ten preserves all the other digit-sum divisions,
because multiplying a positive integer by ten preserves its digit sum. -/

open OMA.S_oeis_a389364

private theorem chain_positive {k n : ℕ} (h : Chain k n) : 0 < n := by
  induction h with
  | stop hr => exact Nat.lt_of_lt_of_le (by decide : 0 < 10) hr.1
  | step _ hd he ih => exact he ▸ Nat.mul_pos (by omega) ih

theorem OMA.solution : OMA.R_oeis_a389364_R1.H1 := by
  intro k
  induction k with
  | zero =>
    rintro n hc ⟨i, hi, hs⟩
    obtain rfl : i = 0 := by omega
    simp at hs
    cases hc with
    | step ht _ hxy => exact ⟨_, by simpa [hs] using hxy, ht⟩
  | succ k ih =>
    rintro n hc ⟨i, hi, hs⟩
    cases hc with
    | @step _ _ y ht hd hxy =>
      cases i with
      | zero =>
        simp at hs
        exact ⟨y, by simpa [hs] using hxy, ht⟩
      | succ i =>
        have hnext : n / digitSum n = y := by
          have h := congrArg (fun t => t / digitSum n) hxy
          simpa [Nat.mul_div_cancel_left _ (show 0 < digitSum n by omega)] using h
        rw [Function.iterate_succ_apply] at hs
        change digitSum ((fun t => t / digitSum t)^[i] (n / digitSum n)) = 10 at hs
        rw [hnext] at hs
        obtain ⟨m, hm, hchain⟩ := ih y ht ⟨i, by omega, hs⟩
        let z := digitSum n * m
        have hz : 0 < z := Nat.mul_pos (by omega) (chain_positive hchain)
        have hxz : n = 10 * z := by
          calc n = digitSum n * (10 * m) := hxy.trans (congrArg (digitSum n * ·) hm)
               _ = 10 * z := by dsimp [z]; ac_rfl
        have hsxz : digitSum n = digitSum z := by
          conv_lhs => rw [hxz]
          simp [digitSum, Nat.digits_base_mul (by decide : 1 < 10) hz]
        exact ⟨z, hxz, Chain.step hchain (by omega) (congrArg (· * m) hsxz)⟩
