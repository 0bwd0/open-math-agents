import OMAReductions.R_oeis_a008848_R1_H2_R1

namespace A8848Q32
open ArithmeticFunction Finset

theorem geomZ (x : ℤ) (k : ℕ) : (∑ i ∈ range k, x ^ i) * (x - 1) = x ^ k - 1 := geom_sum_mul x k

theorem H4 : ∀ p q e a : ℕ, p.Prime → q.Prime → 1 ≤ e → sigma 1 (p ^ (2 * e)) = q ^ a →
    (2 * e + 1).Prime := by
  intro p q e a hp hq he hs
  rw [sigma_one_apply_prime_pow hp] at hs
  by_contra hn
  set n := 2 * e + 1 with hndef
  have hn1 : n ≠ 1 := by omega
  set r := n.minFac with hrdef
  have hr : r.Prime := Nat.minFac_prime hn1
  set m := n / r with hmdef
  have hrm : r * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · omega
      · rw [Nat.mul_one] at hrm; exact absurd (hrm ▸ hr) hn
    · exact h
  have hp2 := hp.two_le
  set x := p ^ r with hxdef
  have hx2 : 2 ≤ x := le_trans hp2 (Nat.le_self_pow hr.ne_zero p)
  set A := ∑ i ∈ range r, p ^ i with hA
  set B := ∑ j ∈ range m, x ^ j with hB
  -- integer identities
  have iA : (A : ℤ) * ((p : ℤ) - 1) = (x : ℤ) - 1 := by
    rw [hA, hxdef]; push_cast; exact geomZ _ _
  have iB : (B : ℤ) * ((x : ℤ) - 1) = (x : ℤ) ^ m - 1 := by
    rw [hB]; push_cast; exact geomZ _ _
  have iS : ((∑ i ∈ range n, p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1) = (x : ℤ) ^ m - 1 := by
    push_cast; rw [geomZ, hxdef]; push_cast; rw [← pow_mul, hrm]
  have hprod : ∑ i ∈ range n, p ^ i = A * B := by
    have hp1 : ((p : ℤ) - 1) ≠ 0 := by have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
                                       omega
    have : ((∑ i ∈ range n, p ^ i : ℕ) : ℤ) = (A : ℤ) * B := by
      apply mul_right_cancel₀ hp1
      rw [iS, ← iB, ← iA]; ring
    exact_mod_cast this
  rw [hprod] at hs
  -- A and B are powers of q
  obtain ⟨b, -, hAb⟩ := (Nat.dvd_prime_pow hq).1 (Dvd.intro _ hs)
  obtain ⟨c, -, hBc⟩ := (Nat.dvd_prime_pow hq).1 (Dvd.intro_left _ hs)
  have hA1 : 1 < A := by
    have h1 : ∑ i ∈ range 2, p ^ i ≤ A :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hr.two_le)
    simp [Finset.sum_range_succ] at h1
    omega
  have hB1 : m < B := by
    have : ∑ j ∈ range m, (1 : ℕ) < B := by
      rw [hB]
      apply Finset.sum_lt_sum
      · intro j _; exact Nat.one_le_pow _ _ (by omega)
      · exact ⟨1, Finset.mem_range.2 (by omega), by simp; omega⟩
    simpa using this
  have hb : b ≠ 0 := by rintro rfl; simp at hAb; omega
  have hc : c ≠ 0 := by rintro rfl; simp at hBc; omega
  have hqA : q ∣ A := hAb ▸ dvd_pow_self q hb
  have hqB : q ∣ B := hBc ▸ dvd_pow_self q hc
  -- q divides x - 1, hence q divides m
  have hxA : x - 1 = A * (p - 1) := by
    have : ((x - 1 : ℕ) : ℤ) = ((A * (p - 1) : ℕ) : ℤ) := by
      push_cast [Nat.one_le_iff_ne_zero.2 (by omega : x ≠ 0), Nat.one_le_iff_ne_zero.2 (by omega : p ≠ 0)]
      rw [iA]
    exact_mod_cast this
  have hqx : q ∣ x - 1 := hxA ▸ dvd_mul_of_dvd_left hqA _
  have hqm : q ∣ m := by
    have hz : (x : ZMod q) = 1 := by
      have h1 : ((x - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqx
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1
      exact sub_eq_zero.1 h1
    have hBz : (B : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hqB
    rw [hB] at hBz
    push_cast at hBz
    simp only [hz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hBz
    exact (ZMod.natCast_eq_zero_iff _ _).1 hBz
  -- q is odd since q divides the odd number n
  have hqodd : Odd q := by
    have hqn : q ∣ n := dvd_trans hqm (Dvd.intro_left _ hrm)
    rcases hq.eq_two_or_odd' with h | h
    · rw [h] at hqn; omega
    · exact h
  have hqx' : ¬ q ∣ x := by
    intro h
    have := (Nat.dvd_sub_iff_right (by omega) h).2 hqx
    have : q ∣ 1 := by
      have h3 : x - (x - 1) = 1 := by omega
      rw [← h3]; exact Nat.dvd_sub h hqx
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have : Fact q.Prime := ⟨hq⟩
  have hlte := padicValNat.pow_sub_pow (x := x) (y := 1) hqodd (by omega) (by simpa using hqx)
    hqx' (n := m) (by omega)
  have hxB : x ^ m - 1 = (x - 1) * B := by
    have : ((x ^ m - 1 : ℕ) : ℤ) = (((x - 1) * B : ℕ) : ℤ) := by
      push_cast [Nat.one_le_pow m x (by omega), Nat.one_le_iff_ne_zero.2 (by omega : x ≠ 0)]
      rw [← iB]; ring
    exact_mod_cast this
  rw [one_pow, hxB, padicValNat.mul (by omega) (by omega)] at hlte
  have hvB : padicValNat q B = padicValNat q m := by omega
  have hdvd : B ∣ m := by
    have := pow_padicValNat_dvd (p := q) (n := m)
    rw [← hvB, hBc, padicValNat.prime_pow] at this
    rw [hBc]; exact this
  have := Nat.le_of_dvd (by omega) hdvd
  omega

end A8848Q32

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 :=
  A8848Q32.H4
