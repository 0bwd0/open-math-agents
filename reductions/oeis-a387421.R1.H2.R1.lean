import OMAReductions.R_oeis_a387421_R1

-- Reduction oeis-a387421.R1.H2.R1 of step oeis-a387421.R1.H2
-- Credit: @chenran818

namespace OMA.R_oeis_a387421_R1_H2_R1

open ArithmeticFunction Finset
open scoped sigma

private theorem sigma_geom_mul {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p^k) * (p-1) = p^(k+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p-1) (k+1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  omega

private theorem same_residue_square {q p k : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hp : p.Prime) (hqp : ¬ q ∣ p) (hres : q ∣ p-1) :
    q^2 ∣ sigma 1 (p^k) ↔ q^2 ∣ k+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hp1 := hp.one_lt
  have hv := @padicValNat.pow_sub_pow p 1 q _ hqo hp.one_lt hres hqp (k+1) (by omega)
  simp only [one_pow] at hv
  rw [← sigma_geom_mul hp, padicValNat.mul (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
    (by omega : p-1 ≠ 0)] at hv
  have he : padicValNat q (sigma 1 (p^k)) = padicValNat q (k+1) := by omega
  rw [padicValNat_dvd_iff_le (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne',
    padicValNat_dvd_iff_le (by omega : k+1 ≠ 0), he]

private theorem different_residue_valuation {q p k : ℕ} (hq : q.Prime)
    (hqo : Odd q) (hp : p.Prime) (hqp : ¬q ∣ p)
    (hres : ¬q ∣ p-1) (hpow : q ∣ p^(k+1)-1) :
    padicValNat q (sigma 1 (p^k)) =
      padicValNat q (p^(q-1)-1) + padicValNat q (k+1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hq1 := hq.one_lt
  have hp1 := hp.one_lt
  have hqne : q-1 ≠ 0 := by omega
  have hpow_gt (n : ℕ) (hn : n≠0) : 1 < p^n := one_lt_pow₀ hp1 hn
  have hcop : p.Coprime q := (hq.coprime_iff_not_dvd.mpr hqp).symm
  have hF : q ∣ p^(q-1)-1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hq hcop)
  have hndiv (n : ℕ) : ¬q ∣ p^n := by
    intro hd
    exact hqp (hq.dvd_of_dvd_pow hd)
  have h1 := @padicValNat.pow_sub_pow (p^(k+1)) 1 q _ hqo
    (hpow_gt _ (by omega)) hpow (hndiv _) (q-1) hqne
  have h2 := @padicValNat.pow_sub_pow (p^(q-1)) 1 q _ hqo
    (hpow_gt _ hqne) hF (hndiv _) (k+1) (by omega)
  simp only [one_pow, ← pow_mul] at h1 h2
  rw [Nat.mul_comm (k+1) (q-1)] at h1
  have hz : padicValNat q (q-1)=0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [hz,add_zero] at h1
  rw [← sigma_geom_mul hp, padicValNat.mul (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
    (by omega : p-1 ≠ 0), padicValNat.eq_zero_of_not_dvd hres, add_zero] at h1
  exact h1.symm.trans h2

private theorem euler_exp_one_no_square {q m p : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hc : q.Coprime m) (hperf : (q*m^2).Perfect)
    (hp : p ∈ m.primeFactors) : ¬q^2 ∣ sigma 1 (p^(2*m.factorization p)) := by
  have hm : m≠0 := by
    intro he
    have hh := hperf.2
    simp [he] at hh
  have hs : sigma 1 (m^2) = ∏ r ∈ m.primeFactors, sigma 1 (r^(2*m.factorization r)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm),
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m (by decide : 2≠0)]
    simp [Nat.factorization_pow,Finsupp.smul_apply]
  have hperf' := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right 2)] at hperf'
  intro hd
  have hd1 : q^2 ∣ sigma 1 (m^2) := by
    rw [hs]
    exact hd.trans (Finset.dvd_prod_of_mem _ hp)
  have hd2 : q^2 ∣ 2*(q*m^2) := hperf' ▸ (hd1.trans (dvd_mul_left _ _))
  have hcop : q.Coprime (2*m^2) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right (hc.pow_right 2)
  have hrew : 2*(q*m^2) = (2*m^2)*q := by ring
  rw [hrew] at hd2
  have hd3 := (hcop.pow_left 2).dvd_of_dvd_mul_left hd2
  rw [pow_two] at hd3
  have hd4 : q ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hq.pos (by simpa using hd3)
  exact hq.not_dvd_one hd4

private theorem repeated_contribution_iff {q p k : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hp : p.Prime) (hqp : ¬q ∣ p) :
    q^2 ∣ sigma 1 (p^k) ↔
      (q ∣ p-1 ∧ q^2 ∣ k+1) ∨
      (¬q ∣ p-1 ∧ q ∣ p^(k+1)-1 ∧
        (q ∣ k+1 ∨ q^2 ∣ p^(q-1)-1)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hres : q ∣ p-1
  · simp [hres,same_residue_square hq hqo hp hqp hres]
  simp only [hres,false_and,not_false_eq_true,true_and,false_or]
  have hq1 := hq.one_lt
  have hpn := Nat.sub_ne_zero_of_lt
    (one_lt_pow₀ hp.one_lt (by omega : q-1≠0))
  have hkn : k+1≠0 := by omega
  have hsn := (sigma_pos 1 _ (pow_ne_zero k hp.ne_zero)).ne'
  have hF : q ∣ p^(q-1)-1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq (hq.coprime_iff_not_dvd.mpr hqp).symm)
  have hF1 : 1 ≤ padicValNat q (p^(q-1)-1) :=
    (padicValNat_dvd_iff_le hpn).mp (by simpa using hF)
  constructor
  · intro h
    have hpow : q ∣ p^(k+1)-1 := by
      rw [← sigma_geom_mul hp]
      exact ((dvd_pow_self q (by decide : 2≠0)).trans h).trans (dvd_mul_right _ _)
    refine ⟨hpow,?_⟩
    by_cases hkn' : q∣k+1
    · exact Or.inl hkn'
    · right
      have hv := (padicValNat_dvd_iff_le hsn).mp h
      rw [different_residue_valuation hq hqo hp hqp hres hpow,
        padicValNat.eq_zero_of_not_dvd hkn',add_zero] at hv
      exact (padicValNat_dvd_iff_le hpn).mpr hv
  · rintro ⟨hpow,h|h⟩
    · apply (padicValNat_dvd_iff_le hsn).mpr
      rw [different_residue_valuation hq hqo hp hqp hres hpow]
      have hk1 : 1 ≤ padicValNat q (k+1) :=
        (padicValNat_dvd_iff_le hkn).mp (by simpa using h)
      omega
    · apply (padicValNat_dvd_iff_le hsn).mpr
      rw [different_residue_valuation hq hqo hp hqp hres hpow]
      have hv := (padicValNat_dvd_iff_le hpn).mp h
      omega

/-- Same-residue LTE mechanism: a repeated contribution is exactly a
square divisor of the odd geometric-sum length. Only a≥5 remains. -/
def H1 : Prop := ∀ q a m : ℕ, q.Prime → q % 4 = 1 → a % 4 = 1 → 5 ≤ a →
  q.Coprime m → Odd (q^a*m^2) → (q^a*m^2).Perfect →
    ∀ p ∈ m.primeFactors, q ∣ p-1 → ¬q^2 ∣ 2*m.factorization p+1

/-- Different-residue lifting mechanism when the geometric-sum length
itself contains the Euler prime. -/
def H2 : Prop := ∀ q a m : ℕ, q.Prime → q % 4 = 1 → a % 4 = 1 → 5 ≤ a →
  q.Coprime m → Odd (q^a*m^2) → (q^a*m^2).Perfect →
    ∀ p ∈ m.primeFactors, ¬q ∣ p-1 → q ∣ 2*m.factorization p+1 →
      ¬q ∣ p^(2*m.factorization p+1)-1

/-- Different-residue mechanism with length coprime to q: the only
possible repetition is the generalized Wieferich congruence. -/
def H3 : Prop := ∀ q a m : ℕ, q.Prime → q % 4 = 1 → a % 4 = 1 → 5 ≤ a →
  q.Coprime m → Odd (q^a*m^2) → (q^a*m^2).Perfect →
    ∀ p ∈ m.primeFactors, ¬q ∣ p-1 → ¬q ∣ 2*m.factorization p+1 →
      q ∣ p^(2*m.factorization p+1)-1 → ¬q^2 ∣ p^(q-1)-1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387421_R1.H2 := by
  intro h1 h2 h3 q a m hq hq4 ha4 hcop hodd hperf p hp
  have hq2 : q ≠ 2 := by omega
  by_cases ha : a=1
  · subst a
    exact euler_exp_one_no_square hq hq2 hcop (by simpa using hperf) hp
  have ha5 : 5 ≤ a := by omega
  have hqo : Odd q := Nat.odd_iff.mpr (by omega)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hqp : ¬q ∣ p := fun hd => (hq.coprime_iff_not_dvd.mp hcop)
    (hd.trans (Nat.dvd_of_mem_primeFactors hp))
  intro h
  rcases (repeated_contribution_iff hq hqo hp' hqp).mp h with h1' | ⟨hres,hpow,hd⟩
  · exact h1 q a m hq hq4 ha4 ha5 hcop hodd hperf p hp h1'.1 h1'.2
  by_cases hlen : q ∣ 2*m.factorization p+1
  · exact h2 q a m hq hq4 ha4 ha5 hcop hodd hperf p hp hres hlen hpow
  · exact h3 q a m hq hq4 ha4 ha5 hcop hodd hperf p hp hres hlen hpow (hd.resolve_left hlen)

end OMA.R_oeis_a387421_R1_H2_R1
