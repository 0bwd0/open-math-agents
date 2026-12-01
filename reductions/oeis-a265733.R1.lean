import OMAStatements.S_oeis_a265733

/-!
# A six-position sieve for almost-repdigit primes

For lengths congruent to one modulo three, both the repunit and the place
value repeat modulo 111111 with period six. A prime above 37 avoids all five
prime divisors of this modulus. For any one exceptional position this leaves
at most four possible digits. We count the unmodified repunit at the units
position, where the last digit must also be odd.
-/

namespace OMA.R_oeis_a265733_R1

open Finset OMA.S_oeis_a265733

private theorem digit_form (l : List ℕ) (h : l.length ≤ l.count 1 + 1) :
    l = List.replicate l.length 1 ∨ ∃ j d : ℕ, j < l.length ∧ d ∈ l ∧ d ≠ 1 ∧
      Nat.ofDigits 10 l + 10^j = Nat.ofDigits 10 (List.replicate l.length 1) + d*10^j := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at h
      rcases ih (by omega) with same | ⟨j, e, hj, he, ne, eq⟩
      · exact Or.inl (by simp only [List.length_cons, List.replicate_succ]; rw [← same])
      · refine Or.inr ⟨j+1, e, by simp [hj], List.mem_cons_of_mem _ he, ne, ?_⟩
        simp only [List.length_cons, List.replicate_succ, Nat.ofDigits_cons, pow_succ]
        linarith
    · simp only [List.length_cons, List.count_cons_of_ne hd] at h
      have hc : l.count 1 = l.length := le_antisymm List.count_le_length (by omega)
      have same := List.eq_replicate_of_mem (l := l) (fun b hb => (List.count_eq_length.mp hc b hb).symm)
      refine Or.inr ⟨0, d, by simp, by simp, hd, ?_⟩
      simp only [List.length_cons, List.replicate_succ, Nat.ofDigits_cons, pow_zero, mul_one]
      rw [← same]
      omega

private theorem repunit_period (n : ℕ) :
    (Nat.ofDigits 10 (List.replicate n 1) : ZMod 111111) =
      (Nat.ofDigits 10 (List.replicate (n%6) 1) : ZMod 111111) := by
  let R (i : ℕ) : ZMod 111111 := Nat.ofDigits 10 (List.replicate i 1)
  have step (i : ℕ) : R (6+i) = R i := by
    change Nat.ofDigits _ (List.replicate (6+i) 1) = _
    rw [List.replicate_add]
    change 1 + 10*(1 + 10*(1 + 10*(1 + 10*(1 + 10*(1 + 10*R i))))) = R i
    calc
      _ = 111111 + 1000000 * R i := by ring
      _ = _ := by rw [show (111111 : ZMod 111111) = 0 by decide,
                         show (1000000 : ZMod 111111) = 1 by decide]; ring
  have loop (k r : ℕ) : R (6*k+r) = R r := by
    induction k with
    | zero => simp
    | succ k ih => rw [show 6*(k+1)+r = 6+(6*k+r) by omega, step, ih]
  change R n = R (n%6)
  calc
    R n = R (6*(n/6) + n%6) := congrArg R (Nat.div_add_mod n 6).symm
    _ = _ := loop _ _

private theorem power_period (j : ℕ) : (10 : ZMod 111111)^j = 10^(j%6) := by
  calc
    _ = (10 : ZMod 111111)^(j%6 + 6*(j/6)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, show (10 : ZMod 111111)^6 = 1 by decide]; simp

private theorem cast_digits (l : List ℕ) :
    ((Nat.ofDigits (10 : ℕ) l : ℕ) : ZMod 111111) = Nat.ofDigits (10 : ZMod 111111) l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [Nat.ofDigits, ih]

private theorem sieve_table : ∀ (r j : Fin 6) (units : Bool), r.val % 3 = 1 →
    (units = true → j = 0) →
    ((range 10).filter (fun d : ℕ => (if units then d % 2 = 1 else d ≠ 1) ∧
      Nat.Coprime ((Nat.ofDigits (10 : ZMod 111111) (List.replicate r.val 1) +
        ((d : ZMod 111111)-1)*10^j.val).val) 111111)).card ≤ 4 := by decide

private theorem coprime_sieve {p : ℕ} (hp : p.Prime) (large : 37 < p) : p.Coprime 111111 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rw [show 111111 = 3*7*11*13*37 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with (((h | h) | h) | h) | h <;>
    have := Nat.le_of_dvd (by decide) h <;> omega

/-- All lengths equal to one modulo three are handled by the finite sieve. -/
theorem one_mod_three (n : ℕ) (hn : 2 ≤ n) (hm : n % 3 = 1) : a n ≤ 4*n := by
  let R := Nat.ofDigits (10 : ℕ) (List.replicate n 1)
  let value (j d : ℕ) := R + d*10^j - 10^j
  let residue (j d : ℕ) := Nat.ofDigits (10 : ZMod 111111) (List.replicate (n%6) 1) +
    ((d : ZMod 111111)-1)*10^(j%6)
  let choices (j : ℕ) := (range 10).filter (fun d : ℕ =>
    (if j = 0 then d % 2 = 1 else d ≠ 1) ∧ (residue j d).val.Coprime 111111)
  have cap (j : ℕ) : (choices j).card ≤ 4 := by
    have ht := sieve_table ⟨n%6, by omega⟩ ⟨j%6, by omega⟩ (decide (j=0))
      (by dsimp; omega) (by intro h; simp at h; subst j; rfl)
    simpa [choices, residue] using ht
  have oddR : R % 2 = 1 := by
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [R, hm', List.replicate_succ, Nat.ofDigits_cons]
    omega
  unfold a
  calc
    _ ≤ ((range n).biUnion (fun j => (choices j).image (value j))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨bounds, prime, count⟩ := mem_filter.mp hp
      obtain ⟨low, high⟩ := mem_Ico.mp bounds
      have large : 37 < p := calc
        37 < 10^2 := by decide
        _ ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ p := low
      have len : (Nat.digits 10 p).length = n := by
        have h₁ := (Nat.digits_length_le_iff (by decide : 1<10) p).mpr high
        have h₂ := (Nat.lt_digits_length_iff (by decide : 1<10) p).mpr low
        omega
      have form : ∃ j d : ℕ, j < n ∧ d < 10 ∧ (j ≠ 0 → d ≠ 1) ∧
          p + 10^j = R + d*10^j := by
        rcases digit_form (Nat.digits 10 p) (by omega) with same | ⟨j,d,hj,hd,ne,eq⟩
        · rw [len] at same
          have ep : p = R := by simpa [R, Nat.ofDigits_digits] using congrArg (Nat.ofDigits (10 : ℕ)) same
          exact ⟨0, 1, by omega, by decide, by simp, by simp [ep]⟩
        · rw [Nat.ofDigits_digits, len] at eq
          exact ⟨j, d, by omega, Nat.digits_lt_base (by decide) hd, fun _ => ne, eq⟩
      obtain ⟨j,d,hj,hd,ne,eq⟩ := form
      apply mem_biUnion.mpr
      refine ⟨j, mem_range.mpr hj, mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr hd, ?_, ?_⟩, ?_⟩⟩
      · split_ifs with h
        · subst j
          simp only [pow_zero, mul_one] at eq
          have po := prime.eq_two_or_odd
          omega
        · exact ne h
      · have congr : residue j d = (p : ZMod 111111) := by
          dsimp only [residue]
          rw [← repunit_period, ← power_period, ← cast_digits]
          change (R : ZMod 111111) + (d-1)*(10 : ZMod 111111)^j = p
          have castEq := congrArg (fun z : ℕ => (z : ZMod 111111)) eq
          push_cast at castEq
          linear_combination -castEq
        rw [congr, ZMod.val_natCast]
        change (p % 111111).gcd 111111 = 1
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact coprime_sieve prime large
      · dsimp [value]; omega
    _ ≤ (range n).card * 4 := card_biUnion_le_card_mul _ _ _
      (fun j _ => card_image_le.trans (cap j))
    _ = _ := by simp [Nat.mul_comm]

/-- Lengths divisible by three. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 = 0 → a n ≤ 4*n

/-- Lengths congruent to two modulo three. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 = 2 → a n ≤ 4*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265733.main := by
  intro h₀ h₂ n hn
  have a2 : a 2 = 8 := by decide
  by_cases one : n = 1
  · subst n
    have a1 : a 1 = 4 := by decide
    norm_num [r, a1, a2]
  have hn' : 2 ≤ n := by omega
  have bound : a n ≤ 4*n := by
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
    · exact h₀ n hn' h
    · exact one_mod_three n hn' h
    · exact h₂ n hn' h
  have pos : 0 < (9*(n:ℚ)) := by positivity
  have bound' : (a n : ℚ) ≤ 4*(n:ℚ) := by exact_mod_cast bound
  simp only [r, a2, zero_pow (show n-1 ≠ 0 by omega), add_zero]
  norm_num
  rw [div_le_iff₀ pos]
  linarith

end OMA.R_oeis_a265733_R1
