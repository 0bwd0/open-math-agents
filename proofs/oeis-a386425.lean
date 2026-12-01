import OMAStatements.S_oeis_a386425
import Mathlib
open OMA.S_oeis_a386425
private theorem inc {n p : ℕ} (ho : Odd n) (hp : p.Prime) (hd : ¬ p ∣ n) (hs : sigma n = p*n) : member n := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  have hn1 : 1 < n := by
    by_contra! h
    obtain rfl : n = 1 := by omega
    simp [sigma] at hs
    have := hp.two_le
    omega
  refine ⟨ho, hn1, ?_, ?_⟩
  · intro h
    unfold sigma at hs
    rw [h.sum_divisors] at hs
    have := Nat.mul_le_mul_right n hp.two_le
    omega
  · funext q
    rw [hs]
    unfold powerfulExponents
    rw [Nat.factorization_mul hp.ne_zero hn, Finsupp.add_apply, hp.factorization]
    by_cases h : p = q
    · subst q
      simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
private theorem parity {n : ℕ} (ho : Odd n) (hs : Odd (sigma n)) : IsSquare n := by
  have hn : n ≠ 0 := by rintro rfl; simp at ho
  unfold sigma at hs
  rw [Finset.odd_sum_iff_odd_card_odd] at hs
  have he : n.divisors.filter Odd = n.divisors := Finset.filter_eq_self.mpr fun d hd => ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
  change Odd (n.divisors.filter Odd).card at hs
  rw [he, Nat.card_divisors hn] at hs
  conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.isSquare_prod
  intro p hp
  apply Even.isSquare_pow
  have hx := hs.of_dvd_nat (Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp)
  exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hx)
theorem OMA.solution : type_of% @OMA.S_oeis_a386425.main := by
  refine ⟨?_, fun _ _ => inc, ?_⟩
  · intro n ho hp
    exact inc ho Nat.prime_two (by simpa [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr ho) ((Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp)
  · intro h
    constructor
    · intro n p ho hp hop hd hs
      exact h n (inc ho hp hd hs) (parity ho (hs ▸ hop.mul ho))
    · intro n hm
      refine ⟨hm.1, ?_⟩
      have hv : Even (sigma n) := by
        by_contra hv
        exact h n hm (parity hm.1 (Nat.not_even_iff_odd.mp hv))
      have hn : n ≠ 0 := by have := hm.2.1; omega
      have hz : sigma n ≠ 0 := by unfold sigma; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
      have hd : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hm.1
      have hf := congrFun hm.2.2.2 2
      have hh : ¬ 4 ∣ sigma n := by
        intro hh
        have hx : 2 ≤ (sigma n).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hz).mp (show 2^2 ∣ sigma n from hh)
        simp [powerfulExponents, Nat.factorization_eq_zero_of_not_dvd hd, hx] at hf
        omega
      rw [Nat.even_iff] at hv
      omega
