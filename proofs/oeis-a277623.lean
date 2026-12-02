import OMAStatements.S_oeis_a277623

/-!
The nine initial even digits of 2222222221 make it admissible from digit
state 9 only. A positive even term finishes with an even digit, leaving
at most eight even digits due. Thus state 9 cannot coincide with an
opportunity for an odd term. This distinguishes the digit-only exclusions
in OEIS A277694 from the combined term and digit rules of A277623.
-/

namespace A277623Counterexample

open OMA.S_oeis_a277623

private abbrev scan (s : Option ℕ) (d : ℕ) := s.bind (consume · d)

private lemma bounded_step (s : Option ℕ) (d : ℕ)
    (hs : s.getD 0 ≤ 9) (hd : d ≤ 9) : (scan s d).getD 0 ≤ 9 := by
  cases s with
  | none => exact Nat.zero_le 9
  | some t =>
    change t ≤ 9 at hs
    simp only [scan, Option.bind_some, consume]
    split_ifs <;> simp_all <;> omega

private lemma bounded_fold (l : List ℕ) (s : Option ℕ) (hs : s.getD 0 ≤ 9)
    (hd : ∀ d ∈ l, d ≤ 9) : (l.foldl scan s).getD 0 ≤ 9 := by
  induction l generalizing s with
  | nil => exact hs
  | cons d l ih =>
    exact ih _ (bounded_step s d hs (hd d (by simp))) (fun e he => hd e (by simp [he]))

private lemma digit_bound (s k : ℕ) (hs : s ≤ 9) :
    (consumeDigits s k).getD 0 ≤ 9 := by
  unfold consumeDigits
  apply bounded_fold _ (some s) hs
  intro d hd
  exact Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))

private lemma even_last (s k : ℕ) (hs : s ≤ 9) (hk : k ≠ 0) (he : Even k) :
    (consumeDigits s k).getD 0 < 9 := by
  have hd : Even (k % 10) := by rw [Nat.even_iff] at *; omega
  let l := (Nat.digits 10 (k / 10)).reverse
  let pre := l.foldl scan (some s)
  have hb : pre.getD 0 ≤ 9 :=
    bounded_fold _ _ hs (fun _ h => Nat.le_of_lt_succ
      (Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)))
  unfold consumeDigits
  rw [Nat.digits_eq_cons_digits_div (by decide) hk, List.reverse_cons, List.foldl_append]
  change (scan pre (k % 10)).getD 0 < 9
  cases hp : pre with
  | none => simp [scan]
  | some t =>
    rw [hp] at hb
    change t ≤ 9 at hb
    have hodd : ¬ Odd (k % 10) := Nat.not_odd_iff_even.mpr hd
    simp only [scan, Option.bind_some, consume]
    split_ifs <;> simp_all <;> omega

/-- Arbitrarily large even candidates from digit state 9 end in state 0.
Appending the block 10 preserves both properties. -/
private lemma fresh_even (b : ℕ) :
    ∃ k : ℕ, b < k ∧ Even k ∧ consumeDigits 9 k = some 0 := by
  induction b with
  | zero => exact ⟨222222222, by decide, by decide, by decide +kernel⟩
  | succ b ih =>
    obtain ⟨k, hk, _, he⟩ := ih
    refine ⟨100 * k + 10, by omega, ⟨50 * k + 5, by omega⟩, ?_⟩
    have dig : Nat.digits 10 (100*k + 10) = 0 :: 1 :: Nat.digits 10 k := by
      rw [Nat.digits_eq_cons_digits_div (by decide) (by omega),
        show (100*k + 10) % 10 = 0 by omega, show (100*k + 10) / 10 = 10*k+1 by omega,
        Nat.digits_eq_cons_digits_div (by decide) (by omega : 10*k+1 ≠ 0),
        show (10*k+1) % 10 = 1 by omega, show (10*k+1) / 10 = k by omega]
    unfold consumeDigits at he ⊢
    rw [dig]
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, he]
    decide

private def pool (s : Prefix) : Set ℕ :=
  {k | 0 < k ∧ k ∉ s.used ∧ (consume s.evenTermsDue k).isSome = true ∧
    (consumeDigits s.evenDigitsDue k).isSome = true}

private lemma pool_at_nine (s : Prefix) (ht : s.evenTermsDue ≠ 0)
    (hd : s.evenDigitsDue = 9) : (pool s).Nonempty := by
  obtain ⟨k, hk, he, hscan⟩ := fresh_even (s.used.sup id)
  refine ⟨k, by omega, fun h => (not_le_of_gt hk) (Finset.le_sup (f := id) h), ?_, ?_⟩
  · simp [consume, ht, he]
  · simp [hd, hscan]

private lemma requires_nine (d : ℕ) (hd : d ≤ 9)
    (h : (consumeDigits d 2222222221).isSome = true) : d = 9 := by
  have table : ∀ i : Fin 10, (consumeDigits i.val 2222222221).isSome = true → i.val = 9 :=
    by decide +kernel
  exact table ⟨d, by omega⟩ h

private lemma invariant (n : ℕ) :
    let s := greedyState n
    s.evenDigitsDue ≤ 9 ∧ (s.evenTermsDue = 0 → s.evenDigitsDue < 9) ∧
      2222222221 ∉ s.used := by
  induction n with
  | zero => decide
  | succ n ih =>
    let s := greedyState n
    let k := sInf (pool s)
    obtain ⟨hd, ht, hw⟩ := ih
    change s.evenDigitsDue ≤ 9 at hd
    change s.evenTermsDue = 0 → s.evenDigitsDue < 9 at ht
    change 2222222221 ∉ s.used at hw
    change (consumeDigits s.evenDigitsDue k).getD 0 ≤ 9 ∧
      ((consume s.evenTermsDue k).getD 0 = 0 →
        (consumeDigits s.evenDigitsDue k).getD 0 < 9) ∧
      2222222221 ∉ insert k s.used
    refine ⟨digit_bound _ _ hd, ?_⟩
    by_cases H : (pool s).Nonempty
    · obtain ⟨pos, _, term, digits⟩ := Nat.sInf_mem H
      change 0 < k at pos
      change (consume s.evenTermsDue k).isSome = true at term
      change (consumeDigits s.evenDigitsDue k).isSome = true at digits
      constructor
      · intro hz
        rcases Nat.even_or_odd k with he | ho
        · exact even_last _ _ hd pos.ne' he
        · have hn : ¬ Even k := Nat.not_even_iff_odd.mpr ho
          by_cases h : s.evenTermsDue = 0 <;> simp [consume, h, ho, hn, pos.ne'] at hz term
      · rw [Finset.mem_insert, not_or]
        refine ⟨?_, hw⟩
        rintro heq
        rw [← heq] at term digits
        have nine := requires_nine _ hd digits
        have t : s.evenTermsDue = 0 := by
          by_contra ht0
          simp [consume, ht0, show ¬ Even 2222222221 by decide] at term
        have := ht t
        omega
    · have hk : k = 0 := by simp [k, Set.not_nonempty_iff_eq_empty.mp H]
      have lt : s.evenDigitsDue < 9 := by
        by_contra! bad
        have ed : s.evenDigitsDue = 9 := by omega
        have et : s.evenTermsDue ≠ 0 := by intro h; have := ht h; omega
        exact H (pool_at_nine s et ed)
      constructor
      · intro _
        simpa [hk, consumeDigits] using lt
      · simp [hk, hw]

theorem missing (n : ℕ) : 2222222221 ∉ (greedyState n).used := (invariant n).2.2

end A277623Counterexample

open OMA.S_oeis_a277623 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro h
  obtain ⟨n, hn⟩ := h 2222222221 (by decide) ⟨9, by decide, by decide +kernel⟩
  exact A277623Counterexample.missing n hn
