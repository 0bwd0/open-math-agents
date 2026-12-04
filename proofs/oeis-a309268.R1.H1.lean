import OMAReductions.R_oeis_a309268_R1

-- Step oeis-a309268.R1.H1: hypothesis H1 of reduction oeis-a309268.R1
-- Credit: @absane

/-!
Let `m` be a Carmichael number, `p ∣ m` prime and `m = p * n`.

* Korselt: `p ^ 2 ∤ m` (test `b = 1 + m / p`, whose powers are `1 + k * m / p` mod `m`), and
  `p - 1 ∣ m - 1` (every unit mod `p` lifts by CRT to a base coprime to `m`, so the exponent
  `p - 1` of the cyclic group `(ZMod p)ˣ` divides `m - 1`); also `m - 1` is even (base `m - 1`).
* von Staudt–Clausen (`Bernoulli.vonStaudt_clausen`) for `B = B_{m-1} = N / D` gives
  `B * (p * R) = W` with `R` the product of the other von Staudt primes, `p ∤ R` and
  `p ∣ W + R`. Hence `D = p * D'` with `p ∤ D'` and `p ∣ N + D'`.
* `A309132 m = m ^ 2 / gcd (m ^ 2) X` with `X = N * m + D = p * (N * n + D')`, so
  `p ∣ A309132 m ↔ p ^ 2 ∤ X ↔ p ∤ N * n + D' ↔ p ∤ n - 1`.
-/

namespace OMA.A309268H1

open OMA.S_oeis_a309268 Finset

theorem one_add_pow_of_sq {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0) :
    ∀ n : ℕ, (1 + x) ^ n = 1 + (n : R) * x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, one_add_pow_of_sq x hx n]; push_cast; linear_combination (n : R) * hx

theorem coprime_sub_one {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (m - 1) m := by
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m - 1) m) (Nat.gcd_dvd_left (m - 1) m)
  rwa [show m - (m - 1) = 1 by omega, Nat.dvd_one] at h

theorem even_sub_one {m : ℕ} (hm : IsCarmichael m) : Even (m - 1) := by
  obtain ⟨h1, hnp, hc⟩ := hm
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc (m - 1) (coprime_sub_one h1.le))
  simp only [Nat.cast_pow, Nat.cast_sub h1.le, Nat.cast_one, ZMod.natCast_self, zero_sub] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have : m = 2 := by have := Nat.le_of_dvd two_pos h2; omega
  exact hnp (this ▸ Nat.prime_two)

theorem not_sq_dvd {m p : ℕ} (hm : IsCarmichael m) (hp : p.Prime) (hpm : p ∣ m) :
    ¬ p ^ 2 ∣ m := by
  obtain ⟨h1, -, hc⟩ := hm
  rintro ⟨c, hc'⟩
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc'; omega
    · exact h
  set x := p * c with hx
  have hmx : m ∣ x ^ 2 := ⟨c, by rw [hc', hx]; ring⟩
  have hcop : Nat.Coprime (1 + x) m := by
    have g1 := Nat.gcd_dvd_left (1 + x) m
    have g2 := (Nat.gcd_dvd_right (1 + x) m).trans hmx
    have g3 : Nat.gcd (1 + x) m ∣ x := by
      have : Nat.gcd (1 + x) m ∣ x * (1 + x) := Dvd.dvd.mul_left g1 x
      rw [show x * (1 + x) = x + x ^ 2 by ring] at this
      exact (Nat.dvd_add_left g2).mp this
    exact Nat.dvd_one.mp ((Nat.dvd_add_left g3).mp g1)
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc (1 + x) hcop)
  have hx2 : ((x : ℕ) : ZMod m) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hmx
  push_cast at h
  rw [one_add_pow_of_sq _ hx2] at h
  have h3 : (((m - 1) * x : ℕ) : ZMod m) = 0 := by push_cast; linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h3
  have h4 : p * (p * c) ∣ (m - 1) * (p * c) := by
    rw [show p * (p * c) = m by rw [hc']; ring]; exact h3
  have h5 := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hp.pos hc0) h4
  have h6 := Nat.dvd_sub hpm h5
  rw [show m - (m - 1) = 1 by omega] at h6
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)

theorem sub_one_dvd {m p : ℕ} (hm : IsCarmichael m) (hp : p.Prime) (hpm : p ∣ m) :
    p - 1 ∣ m - 1 := by
  haveI := Fact.mk hp
  have hsq := not_sq_dvd hm hp hpm
  obtain ⟨n, rfl⟩ := hpm
  have hpn : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hsq (by
    obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  obtain ⟨h1, -, hc⟩ := hm
  rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hpn (u : ZMod p).val 1
  have hbp : ((b : ℕ) : ZMod p) = u := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hb1, ZMod.natCast_zmod_val]
  have hcop : Nat.Coprime b (p * n) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, ← ZMod.natCast_eq_zero_iff, hbp]
      exact u.ne_zero
    · rw [Nat.Coprime, hb2.gcd_eq, Nat.gcd_one_left]
  have h := (hc b hcop).of_mul_right n
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at h'
  rw [hbp] at h'
  ext
  rw [Units.val_pow_eq_pow_val, h', Units.val_one]

theorem key {m p : ℕ} (hm : IsCarmichael m) (hp : p.Prime) (hpm : p ∣ m) :
    ∃ W R : ℤ, ¬ (p : ℤ) ∣ R ∧ (p : ℤ) ∣ W + R ∧ bernoulli (m - 1) * (p * R) = W := by
  obtain ⟨k, hk⟩ := even_sub_one hm
  have hm1 := hm.1
  have hpm' : p ≤ m := Nat.le_of_dvd (by omega) hpm
  have h2k : m - 1 = 2 * k := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set Q := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hQ
  have hpQ : p ∈ Q := by
    rw [hQ, mem_filter, mem_range]
    exact ⟨by omega, hp, h2k ▸ sub_one_dvd hm hp hpm⟩
  set Q' := Q.erase p
  set R : ℕ := ∏ q ∈ Q', q with hR
  have hRT : (R : ℚ) * ∑ q ∈ Q', (1 : ℚ) / q = ((∑ q ∈ Q', ∏ r ∈ Q'.erase q, r : ℕ) : ℚ) := by
    rw [mul_sum]; push_cast
    refine sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by
      have := (mem_filter.mp (mem_of_mem_erase hq)).2.1.pos; exact_mod_cast this.ne'
    rw [hR, Nat.cast_prod, ← mul_prod_erase Q' (fun r => (r : ℚ)) hq]
    field_simp
  set t : ℕ := ∑ q ∈ Q', ∏ r ∈ Q'.erase q, r
  have hsum : (∑ q ∈ Q, (1 : ℚ) / q) = 1 / p + ∑ q ∈ Q', (1 : ℚ) / q :=
    (add_sum_erase Q (fun q => (1 : ℚ) / q) hpQ).symm
  refine ⟨p * R * z - R - p * t, R, ?_, ⟨R * z - t, by ring⟩, ?_⟩
  · rw [Int.natCast_dvd_natCast, hR]
    intro hd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
    have hqp := (mem_filter.mp (mem_of_mem_erase hq)).2.1
    exact ne_of_mem_erase hq ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
  · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    rw [h2k]
    have hB : bernoulli (2 * k) = z - 1 / p - ∑ q ∈ Q', (1 : ℚ) / q := by
      rw [hz, hsum]; ring
    rw [hB]
    push_cast
    have : (p : ℚ) * R * (1 / p) = R := by field_simp
    linear_combination (-(p : ℚ)) * hRT - this

theorem den_eq (m : ℕ) (hm : 0 < m) :
    A309132 m = m ^ 2 / Nat.gcd (m ^ 2)
      ((bernoulli (m - 1)).num * m + (bernoulli (m - 1)).den : ℤ).natAbs := by
  unfold A309132
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hF : ((bernoulli (m - 1)).num : ℚ) / m + ((bernoulli (m - 1)).den : ℚ) / (m : ℚ) ^ 2 =
      Rat.divInt ((bernoulli (m - 1)).num * m + (bernoulli (m - 1)).den : ℤ) ((m ^ 2 : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; field_simp
  rw [hF, Rat.den_divInt, if_neg (by positivity)]
  rfl
end OMA.A309268H1

open OMA.A309268H1 OMA.S_oeis_a309268 in
theorem OMA.solution : OMA.R_oeis_a309268_R1.H1 := by
  intro m hm p hp hpm
  obtain ⟨W, R, hR, hWR, hB⟩ := key hm hp hpm
  have hsq := not_sq_dvd hm hp hpm
  have hm1 := hm.1
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨n, rfl⟩ := hpm
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, mul_zero] at hm1; omega
    · exact h
  rw [den_eq _ (Nat.mul_pos hp.pos hn0), Nat.mul_div_cancel_left n hp.pos]
  set N := (bernoulli (p * n - 1)).num with hN
  set D : ℕ := (bernoulli (p * n - 1)).den with hDdef
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (bernoulli (p * n - 1)).den_nz
  have hND : N * (p * R) = W * D := by
    rw [← Rat.num_div_den (bernoulli (p * n - 1)), div_mul_eq_mul_div, div_eq_iff hD0] at hB
    exact_mod_cast hB
  have hcop : IsCoprime N (D : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (bernoulli (p * n - 1)).reduced
  have hW : ¬ (p : ℤ) ∣ W := fun h => hR (by have := dvd_sub hWR h; simpa using this)
  have hpD : (p : ℤ) ∣ D := by
    have : (p : ℤ) ∣ W * D := ⟨N * R, by rw [← hND]; ring⟩
    exact (hpZ.dvd_or_dvd this).resolve_left hW
  obtain ⟨D', hD'⟩ := hpD
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hNR : N * R = W * D' := by
    apply mul_left_cancel₀ hp0
    linear_combination hND + W * hD'
  have hD'p : ¬ (p : ℤ) ∣ D' := by
    intro h
    have hpN : (p : ℤ) ∣ N := by
      have : (p : ℤ) ∣ N * R := hNR ▸ dvd_mul_of_dvd_right h W
      exact (hpZ.dvd_or_dvd this).resolve_right hR
    exact hpZ.not_unit (hcop.isUnit_of_dvd' hpN ⟨D', hD'⟩)
  have hND' : (p : ℤ) ∣ N + D' := by
    have : (p : ℤ) ∣ R * (N + D') := by
      obtain ⟨c, hc⟩ := hWR
      exact ⟨c * D', by linear_combination hNR + D' * hc⟩
    exact (hpZ.dvd_or_dvd this).resolve_left hR
  set X : ℤ := N * (p * n : ℕ) + D with hX
  set g := Nat.gcd ((p * n) ^ 2) X.natAbs
  have hg : g ∣ (p * n) ^ 2 := Nat.gcd_dvd_left _ _
  set A := (p * n) ^ 2 / g
  have hgA : g * A = (p * n) ^ 2 := Nat.mul_div_cancel' hg
  have hpn : ¬ p ∣ n := fun h => hsq (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  have hp2 : p ^ 2 ∣ (p * n) ^ 2 := ⟨n ^ 2, by ring⟩
  have step1 : p ∣ A ↔ ¬ ((p : ℤ) ^ 2) ∣ X := by
    constructor
    · intro hA hX2
      have hX2' : p ^ 2 ∣ X.natAbs := Int.ofNat_dvd_left.mp (by exact_mod_cast hX2)
      have hpg : p ^ 2 ∣ g := Nat.dvd_gcd hp2 hX2'
      have h3 : p ^ 2 * p ∣ (p * n) ^ 2 := hgA ▸ mul_dvd_mul hpg hA
      rw [show (p * n) ^ 2 = p ^ 2 * n ^ 2 by ring] at h3
      have := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h3
      exact hpn (hp.dvd_of_dvd_pow this)
    · intro hX2
      by_contra hA
      have hco : Nat.Coprime (p ^ 2) A :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hA)
      have hpg : p ^ 2 ∣ g := hco.dvd_of_dvd_mul_right (hgA ▸ hp2)
      have h4 : p ^ 2 ∣ X.natAbs := hpg.trans (Nat.gcd_dvd_right _ _)
      exact hX2 (by have := Int.ofNat_dvd_left.mpr h4; exact_mod_cast this)
  have hXeq : X = (p : ℤ) * (N * n + D') := by
    rw [hX, hD']; push_cast; ring
  have step2 : ((p : ℤ) ^ 2) ∣ X ↔ (p : ℤ) ∣ N * n + D' := by
    rw [hXeq, pow_two, mul_dvd_mul_iff_left hp0]
  have step3 : (p : ℤ) ∣ N * n + D' ↔ p ∣ n - 1 := by
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by push_cast [Nat.cast_sub hn0]; ring
    rw [← Int.natCast_dvd_natCast, hn1]
    have hrw : N * n + D' = n * (N + D') - D' * ((n : ℤ) - 1) := by ring
    rw [hrw]
    constructor
    · intro h
      have : (p : ℤ) ∣ D' * ((n : ℤ) - 1) := by
        have := dvd_sub (dvd_mul_of_dvd_right hND' (n : ℤ)) h; simpa using this
      exact (hpZ.dvd_or_dvd this).resolve_left hD'p
    · intro h
      exact dvd_sub (dvd_mul_of_dvd_right hND' _) (dvd_mul_of_dvd_right h _)
  rw [step1, step2, step3]