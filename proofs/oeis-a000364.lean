import OMAStatements.S_oeis_a000364

-- Credit: published counterexample modulo 27 cited in the statement.
-- Compute exact secant numbers by appending one recurrence value at a time.
open OMA.S_oeis_a000364

private def row : ℕ → List ℤ
  | 0 => [1]
  | n+1 => let v := row n
           v ++ [∑ j : Fin (n+1), (-1 : ℤ)^(j.val+2) *
             (Nat.fast_choose (2*(n+1)) (2*(j.val+1)) : ℤ) * (v[n-j.val]?.getD 0)]

private lemma size (n : ℕ) : (row n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row, ih]

private lemma lookup (n i : ℕ) (hi : i ≤ n) : ((row n)[i]?.getD 0) = secantNumber i := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [secantNumber]
    rfl
  | succ n ih =>
    by_cases h : i ≤ n
    · rw [row, List.getElem?_append_left (by rw [size]; omega)]
      exact ih i h
    · obtain rfl : i = n+1 := by omega
      rw [secantNumber, row, List.getElem?_append_right (by rw [size]), size, Nat.sub_self]
      change (∑ j : Fin (n+1), _) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.choose_eq_fast_choose, ih _ (Nat.sub_le ..)]

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000364.main) := by
  intro h
  obtain ⟨p, hp, hd, step⟩ := h 27 (by decide)
  change p ∣ 18 at hd
  obtain ⟨k, hk⟩ := hd
  have allSteps (r : ℕ) : Int.ModEq 27 (secantNumber (1+p*r)) (secantNumber 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _ (by omega)).trans ih
  have bad := allSteps k
  rw [← hk, ← lookup 19 19 (by decide), ← lookup 1 1 (by decide)] at bad
  revert bad
  decide +kernel
