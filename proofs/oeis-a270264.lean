import OMAStatements.S_oeis_a270264

open OMA.S_oeis_a270264

namespace OMA.X_oeis_a270264

private lemma prime_mono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma gap_even (i : ℕ) (hi : 1 ≤ i) : Even (gap i) := by
  have h₁ (j : ℕ) (hj : 1 ≤ j) : 2 < primeAt j := by
    have h := prime_mono.monotone hj
    have he : primeAt 1 = 3 := Nat.nth_prime_one_eq_three
    omega
  have hp (j : ℕ) : Nat.Prime (primeAt j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have ha := Nat.odd_iff.mp ((hp i).odd_of_ne_two (by have := h₁ i hi; omega))
  have hb := Nat.odd_iff.mp ((hp (i+1)).odd_of_ne_two (by have := h₁ (i+1) (by omega); omega))
  have hc := prime_mono (show i < i + 1 by omega)
  unfold gap
  exact Nat.even_iff.mpr (by omega)

private lemma digit_large (d : ℕ) (hd : 0 < d) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ digitSum m = d := by
  let l := List.replicate d (1 : ℕ)
  let b := Nat.ofDigits 10 l
  have hb : digitSum b = d := by
    unfold digitSum b
    rw [Nat.sum_digits_ofDigits_eq_sum (l := d) (by decide : 1 < (10 : ℕ)) (by
      simp [l])]
    simp [l]
  have hb' : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he] at hb
    have hz : digitSum 0 = 0 := by decide +kernel
    omega
  refine ⟨10^B*b, ?_, ?_⟩
  · calc
      B < 2^B := Nat.lt_two_pow_self
      _ ≤ 10^B := by gcongr <;> decide
      _ ≤ 10^B*b := Nat.le_mul_of_pos_right _ hb'
  · unfold digitSum
    rw [Nat.digits_base_pow_mul (by decide : 1 < (10 : ℕ)) hb', List.sum_append]
    simpa [digitSum] using hb

private lemma digit_positive (m : ℕ) (hm : 0 < m) : 0 < digitSum m := by
  apply Nat.pos_of_ne_zero
  intro he
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne'
  have hz : ∀ k ∈ Nat.digits 10 m, k = 0 := List.sum_eq_zero_iff.mp he
  exact Nat.getLast_digit_ne_zero 10 hm.ne' (hz _ (List.getLast_mem hne))

end OMA.X_oeis_a270264

open OMA.X_oeis_a270264

theorem OMA.solution : type_of% @OMA.S_oeis_a270264.main := by
  classical
  intro a h
  obtain ⟨h0,h1,hmin⟩ := h
  have hinj : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hmin j).1.2.2 i hij he)
    · exact hij
    · exact False.elim ((hmin i).1.2.2 j hij he.symm)
  constructor
  · intro h d hd hde B
    let M := (Finset.range (B+2)).sup a
    obtain ⟨m,hm,hmd⟩ := digit_large d hd (max 1 M)
    have hmpos : 0 < m := by have := le_max_left 1 M; omega
    have hmM : M < m := lt_of_le_of_lt (le_max_right 1 M) hm
    have hmrange : m ∈ Set.range a := by
      rw [h]
      exact Or.inr ⟨hmpos,hmd ▸ hde⟩
    obtain ⟨i,hi⟩ := hmrange
    have hiB : B+2 ≤ i := by
      by_contra! hsmall
      have hle : a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hsmall)
      omega
    refine ⟨i-1,by omega,?_⟩
    have hg := (hmin i).1.2.1
    rw [hi,hmd,if_neg (by omega : i ≠ 0)] at hg
    exact hg.symm
  · intro h
    ext m
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i=1
      · subst i; simp [h1]
      · right
        refine ⟨(hmin i).1.1,?_⟩
        rw [(hmin i).1.2.1]
        split_ifs with hi0
        · decide
        · exact gap_even (i-1) (by omega)
    · rintro (rfl | ⟨hm,he⟩)
      · exact ⟨1,h1⟩
      · by_contra hn
        have hfin : (a ⁻¹' {k : ℕ | k ≤ m}).Finite :=
          (Set.finite_le_nat m).preimage hinj.injOn
        obtain ⟨B,hB⟩ := hfin.bddAbove
        obtain ⟨i,hi,hg⟩ := h (digitSum m) (digit_positive m hm) he (B+1)
        have hle : a (i+1) ≤ m := (hmin (i+1)).2
          ⟨hm, by simpa [hg], fun j _ he' => hn ⟨j,he'⟩⟩
        have hh : i+1 ≤ B := hB hle
        omega
