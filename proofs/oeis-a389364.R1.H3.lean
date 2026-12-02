import OMAReductions.R_oeis_a389364_R1

/-! The two claimed new terms have short explicit Harshad chains. Removing the
last zero of the larger one leads to the terminal value 14, of digit sum five. -/

open OMA.S_oeis_a389364

private theorem first_member : Member 9723402 := by
  refine ⟨5, by decide, ?_, by decide⟩
  apply Chain.step (y := 360126) _ (by decide) (by decide)
  apply Chain.step (y := 20007) _ (by decide) (by decide)
  apply Chain.step (y := 2223) _ (by decide) (by decide)
  apply Chain.step (y := 247) _ (by decide) (by decide)
  apply Chain.step (y := 19) _ (by decide) (by decide)
  exact Chain.stop (by unfold Terminal; decide)

private theorem last_member : Member 74401740 := by
  refine ⟨6, by decide, ?_, by decide⟩
  apply Chain.step (y := 2755620) _ (by decide) (by decide)
  apply Chain.step (y := 102060) _ (by decide) (by decide)
  apply Chain.step (y := 11340) _ (by decide) (by decide)
  apply Chain.step (y := 1260) _ (by decide) (by decide)
  apply Chain.step (y := 140) _ (by decide) (by decide)
  apply Chain.step (y := 28) _ (by decide) (by decide)
  exact Chain.stop (by unfold Terminal; decide)

private theorem chain_end {k n : ℕ} (h : Chain k n) :
    Terminal ((fun t => t / digitSum t)^[k] n) := by
  induction h with
  | stop hr => simpa using hr
  | @step k x y _ hd hxy ih =>
    have he := congrArg (fun t => t / digitSum x) hxy
    have hnext : x / digitSum x = y := by
      simpa [Nat.mul_div_cancel_left _ (show 0 < digitSum x by omega)] using he
    rw [Function.iterate_succ_apply]
    change Terminal ((fun t => t / digitSum t)^[k] (x / digitSum x))
    rwa [hnext]

private theorem last_without_zero : ¬ Member 7440174 := by
  rintro ⟨k, _, h, hl⟩
  have len : (Nat.digits 10 7440174).length = 7 := by decide
  obtain rfl : k = 5 := by omega
  have hend := chain_end h
  have val : (fun t => t / digitSum t)^[5] 7440174 = 14 := by decide
  rw [val] at hend
  exact (by decide : digitSum 14 ≠ 10) hend.2.2.1

theorem OMA.solution : OMA.R_oeis_a389364_R1.H3 := by
  constructor
  · refine ⟨first_member, ?_⟩
    rintro ⟨m, e, _, _, he, hm⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    have hd : 10 ∣ 9723402 := ⟨10 ^ j * m, by simpa [pow_succ', Nat.mul_assoc] using hm⟩
    exact (by decide : ¬10 ∣ 9723402) hd
  · refine ⟨last_member, ?_⟩
    rintro ⟨m, e, _, hmem, he, hm⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    cases j with
    | zero =>
      simp at hm
      obtain rfl : m = 7440174 := by omega
      exact last_without_zero hmem
    | succ j =>
      have hd : 100 ∣ 74401740 := ⟨10 ^ j * m, by simpa [pow_succ', ← Nat.mul_assoc] using hm⟩
      exact (by decide : ¬100 ∣ 74401740) hd
