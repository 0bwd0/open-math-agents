import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1

/-!
The finite band has 17 possible initial sums. For each, replay the recurrence
on every ordered positive split for at most nineteen steps. The replay keeps
only the current pair, so it does not recompute earlier terms recursively.
-/

open OMA.S_oeis_a117339

private def goodPair (s x y : ℕ) : Bool :=
  ((x + y).primeFactorsList.all (fun p => decide (p ≤ 7)) && decide (x + y ≤ s / 2)) ||
  decide (0 < Nat.log2 x ∧ x = 2 ^ Nat.log2 x ∧ y = 2 ^ Nat.log2 x)

private def replay (s x y : ℕ) : ℕ → Bool
  | 0 => goodPair s x y
  | k + 1 => goodPair s x y || replay s y (reduceSum (x + y)) k

private theorem good_pair_sound {s x y : ℕ} (h : goodPair s x y = true) :
    ((∀ p ∈ (x + y).primeFactorsList, p ≤ 7) ∧ x + y ≤ s / 2) ∨
    (∃ e : ℕ, 0 < e ∧ x = 2 ^ e ∧ y = 2 ^ e) := by
  simp only [goodPair, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hs, hle⟩ | hf
  · exact Or.inl ⟨fun p hp => of_decide_eq_true (List.all_eq_true.mp hs p hp), of_decide_eq_true hle⟩
  · exact Or.inr ⟨Nat.log2 x, of_decide_eq_true hf⟩

private theorem replay_sound (s a b i k : ℕ)
    (h : replay s (term a b i) (term a b (i + 1)) k = true) :
    ∃ j ≤ k, goodPair s (term a b (i + j)) (term a b (i + j + 1)) = true := by
  induction k generalizing i with
  | zero => exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    rw [replay, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · change replay s (term a b (i + 1)) (term a b (i + 1 + 1)) k = true at h
      obtain ⟨j, hj, hgood⟩ := ih (i + 1) h
      refine ⟨j + 1, by omega, ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hgood

private theorem sums_in_band (s : ℕ) (hlo : 64 ≤ s) (hhi : s < 128)
    (hs : ∀ p ∈ s.primeFactorsList, p ≤ 7) :
    s ∈ ([64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108, 112, 120, 125, 126] : List ℕ) := by
  have hall : s.primeFactorsList.all (fun p => decide (p ≤ 7)) = true :=
    List.all_eq_true.mpr (fun p hp => decide_eq_true (hs p hp))
  clear hs
  interval_cases s <;> first | decide | (revert hall; decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem replay_by_sum (s : ℕ)
    (h : s ∈ ([64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105, 108, 112, 120, 125, 126] : List ℕ)) :
    ((List.range (s - 1)).all (fun t => replay s (t + 1) (s - (t + 1)) 19)) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1_H1_R1.H2 := by
  intro a b ha hb hs h64 h128
  let s := a + b
  have hall := replay_by_sum s (sums_in_band s h64 h128 hs)
  have hmem : a - 1 ∈ List.range (s - 1) := List.mem_range.mpr (by dsimp [s]; omega)
  have hrun := List.all_eq_true.mp hall (a - 1) hmem
  have ha' : a - 1 + 1 = a := by omega
  have hb' : s - a = b := by dsimp [s]; omega
  rw [ha', hb'] at hrun
  change replay s (term a b 0) (term a b (0 + 1)) 19 = true at hrun
  obtain ⟨i, hi, hgood⟩ := replay_sound s a b 0 19 hrun
  simp only [Nat.zero_add] at hgood
  exact ⟨i, hi, good_pair_sound hgood⟩
