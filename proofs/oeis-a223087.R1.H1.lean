import OMAReductions.R_oeis_a223087_R1

def a223087Check : Nat → Nat → Bool
  | _, 0 => true
  | m0, k + 1 => (decide (OMA.S_oeis_a223087.a m0 ≠ OMA.S_oeis_a223087.a 1)) && a223087Check (m0 + 1) k

theorem a223087_check_ok : ∀ (k m0 m : Nat), a223087Check m0 k = true → m0 ≤ m → m < m0 + k → OMA.S_oeis_a223087.a m ≠ OMA.S_oeis_a223087.a 1 := by
  intro k
  induction k with
  | zero =>
      intro m0 m _ hle hlt
      exfalso
      omega
  | succ k ih =>
      intro m0 m hchk hle hlt
      have hstep : a223087Check m0 (k + 1) = ((decide (OMA.S_oeis_a223087.a m0 ≠ OMA.S_oeis_a223087.a 1)) && a223087Check (m0 + 1) k) := rfl
      rw [hstep] at hchk
      rw [Bool.and_eq_true] at hchk
      have hdec : decide (OMA.S_oeis_a223087.a m0 ≠ OMA.S_oeis_a223087.a 1) = true := hchk.1
      have hrest : a223087Check (m0 + 1) k = true := hchk.2
      cases Nat.eq_or_lt_of_le hle with
      | inl he =>
          subst he
          exact of_decide_eq_true hdec
      | inr hgt =>
          exact ih (m0 + 1) m hrest (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a223087_R1.H1 := by
  intro n hn300 hn2
  exact a223087_check_ok 299 2 n (by
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 4000000 in
    rfl) hn2 (by omega)
