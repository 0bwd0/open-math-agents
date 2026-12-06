import OMAStatements.S_oeis_a056606
import Mathlib

/- OEIS A056606 (Bill McEachen and Michel Marcus, 2023). First Lean
   solution by @Volkopat (#34969), shortened by @matteson (#130989).
   This proof by @green87945 uses the row LCM identity of Williams (1976)
   and Farhi (2009). See also Chan and Norrish (2019) on Leibniz triangles,
   and Luc Rousseau's observation about the missing prime on OEIS A056609. -/

namespace PascalRow

open Nat Finset OMA.S_oeis_a056606

def row (n : ℕ) := (range (n + 1)).lcm (choose n)

-- The reciprocal of each scaled entry is the difference of two earlier
-- reciprocals. Clear denominators and subtract multiples in ℕ.
private theorem scaled (k n M : ℕ) (hk : k ≤ n) (h : ∀ i ≤ n, i + 1 ∣ M) :
    (n + 1) * choose n k ∣ M := by
  induction k generalizing n with
  | zero => simpa using h n le_rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have a := ih n (by omega) (fun i hi => h i (by omega))
      have b := ih (n + 1) (by omega) h
      let c := (n + 2) * choose (n + 1) (k + 1) * (k + 1)
      have u : c ∣ (n + 2) * M := by
        unfold c
        rw [mul_assoc, ← Nat.add_one_mul_choose_eq]
        exact mul_dvd_mul_left _ a
      have v : c ∣ (n + 1 - k) * M := by
        unfold c
        rw [mul_assoc, choose_succ_right_eq, ← mul_assoc, mul_comm]
        exact mul_dvd_mul_left _ b
      have w := Nat.dvd_sub u v
      rw [← Nat.sub_mul, show n + 2 - (n + 1 - k) = k + 1 by omega, mul_comm] at w
      exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < k + 1)).mp w

/-- The row LCM times the row length is the LCM of 1 through that length. -/
theorem row_lcm (n : ℕ) : (n + 1) * row n = (n + 1).lcmUpto := by
  have h (i : ℕ) (hi : i ≤ n) : i + 1 ∣ (n + 1).lcmUpto :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr (by omega))
  apply Nat.dvd_antisymm
  · obtain ⟨m, hm⟩ := h n le_rfl
    rw [hm]
    apply mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro k hk
    have a := scaled k n _ (by simpa using hk) h
    rw [hm] at a
    exact (Nat.mul_dvd_mul_iff_left (by omega)).mp a
  · apply Finset.lcm_dvd
    rintro (_ | k) hk
    · simp at hk
    have a : choose n k ∣ row n := Finset.dvd_lcm (by simpa using hk)
    have b := mul_dvd_mul_left (n + 1) a
    rw [Nat.add_one_mul_choose_eq] at b
    exact (dvd_mul_left _ _).trans b

private theorem nonzero (n : ℕ) : row n ≠ 0 := by
  have h := lcmUpto_ne_zero (n + 1)
  rw [← row_lcm] at h
  exact right_ne_zero_of_mul h

/-- A missing prime leaves a cofactor smaller than itself in the row length. -/
theorem missing {n p : ℕ} (hp : p.Prime) :
    ¬ p ∣ row n ↔ ∃ e b : ℕ, b < p ∧ n + 1 = p ^ e * b := by
  have h := factorization_lcmUpto (n + 1) hp
  rw [← row_lcm, Nat.factorization_mul (by omega : n + 1 ≠ 0) (nonzero n), Finsupp.add_apply] at h
  have iffPow (e : ℕ) := hp.pow_dvd_iff_le_factorization (k := e) (by omega : n + 1 ≠ 0)
  constructor
  · intro ha
    rw [factorization_eq_zero_of_not_dvd ha, add_zero] at h
    obtain ⟨b, hb⟩ := (iffPow _).mpr h.ge
    have t := lt_pow_succ_log_self hp.one_lt (n + 1)
    rw [pow_succ] at t
    exact ⟨_, b, Nat.lt_of_mul_lt_mul_left (hb.symm.trans_lt t), hb⟩
  · rintro ⟨e, b, ht, hb⟩ hd
    have := (iffPow e).mp ⟨b, hb⟩
    have := hp.factorization_pos_of_dvd (nonzero n) hd
    have t : n + 1 < p ^ (e + 1) := by
      rw [hb, pow_succ]
      exact Nat.mul_lt_mul_of_pos_left ht (pow_pos hp.pos _)
    have := Nat.log_lt_of_lt_pow (by omega) t
    omega

/-- At most one prime up to the row length is missing. -/
theorem larger_present {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hle : q ≤ n + 1) (hm : ¬ p ∣ row n) : q ∣ row n := by
  have d : q ∣ (n + 1).lcmUpto := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hq.one_le, hle⟩)
  rw [← row_lcm, hq.dvd_mul] at d
  obtain ⟨e, b, hb, eq⟩ := (missing hp).mp hm
  refine d.resolve_left fun hd => ?_
  have pos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at eq)
  rw [eq, hq.dvd_mul] at hd
  rcases hd with h | h
  · exact (Nat.not_dvd_of_pos_of_lt hp.pos hlt) (hq.dvd_of_dvd_pow h)
  · exact (Nat.not_dvd_of_pos_of_lt pos (hb.trans hlt)) h

private theorem odd_row (n : ℕ) : Odd (a n) ↔ ¬ 2 ∣ row n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  apply not_congr
  constructor
  · exact fun h => h.trans (prod_primeFactors_dvd (row n))
  · exact fun h => dvd_prod_of_mem id (mem_primeFactors.mpr ⟨prime_two, h, nonzero n⟩)

/-- Marcus's index observation, including the row of length one. -/
theorem odd_indices (n : ℕ) : Odd (a n) ↔ ∃ e : ℕ, n + 1 = 2 ^ e := by
  rw [odd_row, missing prime_two]
  constructor
  · rintro ⟨e, b, hb, eq⟩
    have : b ≠ 0 := by rintro rfl; simp at eq
    exact ⟨e, by simpa [show b = 1 by omega] using eq⟩
  · rintro ⟨e, h⟩
    exact ⟨e, 1, by decide, by simpa⟩

theorem odd_factors (n : ℕ) (h : Odd (a n)) :
    (row n).primeFactors = (range (n + 2)).filter (fun p => p.Prime ∧ 2 < p) := by
  have ho := (odd_row n).mp h
  ext p
  simp only [mem_filter, mem_range, mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    have d : p ∣ (n + 1).lcmUpto := by rw [← row_lcm]; exact dvd_mul_of_dvd_right hd _
    have := hp.dvd_factorial.mp (d.trans (lcmUpto_dvd_factorial _))
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; contradiction
    exact ⟨by omega, hp, by omega⟩
  · rintro ⟨hl, hp, ht⟩
    exact ⟨hp, larger_present prime_two hp ht (by omega) ho, nonzero n⟩

end PascalRow

theorem OMA.solution : type_of% @OMA.S_oeis_a056606.main := by
  intro n h
  refine ⟨n + 1, ?_⟩
  change ∏ p ∈ (PascalRow.row n).primeFactors, p = _
  rw [PascalRow.odd_factors n h]
