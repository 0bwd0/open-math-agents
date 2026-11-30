import OMAReductions.R_oeis_a262700_R1
import Mathlib.Data.Nat.Factorization.Root

/-!
# Fourth-power products of prime counts at fourth powers

A square count gives a solution on the diagonal. Otherwise some prime occurs
to odd exponent. If the product were a fourth power, one of the two exponents
at this prime would be 3 modulo 4. Start with that factor, say `u`. Since
`Nat.ceilRoot 4 u` divides the fourth root of the product, the other count
must be a fourth power times the explicit integer `Nat.ceilRoot 4 u ^ 4 / u`.
-/

namespace OMA.R_oeis_a262700_R1_H2_R1

/-- The diagonal question involves a single prime count. -/
def H1 : Prop := ∀ x : ℕ, 2 ≤ x → ¬ IsSquare ((x ^ 4).primeCounting)

/-- For counts with an exponent congruent to 3 modulo 4, exclude the one
fourth-power class that can supply a partner at a different argument. -/
def H2 : Prop := ∀ x : ℕ, 2 ≤ x →
    let u := (x ^ 4).primeCounting
    (∃ p : ℕ, p.Prime ∧ u.factorization p % 4 = 3) →
      ∀ y : ℕ, 2 ≤ y → x ≠ y → ∀ t : ℕ,
        (y ^ 4).primeCounting ≠ (Nat.ceilRoot 4 u ^ 4 / u) * t ^ 4

lemma eq_power_of_factorization {m d : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → d ∣ m.factorization p) : ∃ z : ℕ, m = z ^ d := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]

lemma partner_of_power {u v z d : ℕ} (hu : 0 < u) (hd : d ≠ 0) (hz : u * v = z ^ d) :
    ∃ t : ℕ, v = (Nat.ceilRoot d u ^ d / u) * t ^ d := by
  have hdiv : u ∣ z ^ d := ⟨v, hz.symm⟩
  obtain ⟨t, ht⟩ := (Nat.dvd_pow_iff_ceilRoot_dvd hd).mp hdiv
  refine ⟨t, Nat.eq_of_mul_eq_mul_left hu ?_⟩
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_ceilRoot_pow hd), hz, ht, mul_pow]

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1.H2 := by
  intro nonSquare noPartner x y hx hy
  let u := (x ^ 4).primeCounting
  let v := (y ^ 4).primeCounting
  have count_pos (a : ℕ) (ha : 2 ≤ a) : 0 < (a ^ 4).primeCounting := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (not_lt_of_ge (Nat.primeCounting_eq_zero_iff.mp h))
      (one_lt_pow₀ (by omega : 1 < a) (by decide))
  have hu : 0 < u := count_pos x hx
  have hv : 0 < v := count_pos y hy
  by_contra h
  have hsum (p : ℕ) (hp : p.Prime) : 4 ∣ u.factorization p + v.factorization p := by
    by_contra hbad
    exact h ⟨p, hp, hbad⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, u * v = z ^ 4 := by
    apply eq_power_of_factorization (Nat.mul_ne_zero hu.ne' hv.ne')
    intro p hp
    simpa [Nat.factorization_mul hu.ne' hv.ne'] using hsum p hp
  obtain ⟨p, hp, hodd⟩ : ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ u.factorization p := by
    by_contra! hall
    obtain ⟨w, hw⟩ := eq_power_of_factorization hu.ne' hall
    exact nonSquare x hx ⟨w, by simpa [pow_two] using hw⟩
  have hadd := hsum p hp
  have hxy : x ≠ y := by
    intro heq
    have huv : u = v := by simp [u, v, heq]
    rw [← huv] at hadd
    omega
  by_cases hx3 : u.factorization p % 4 = 3
  · obtain ⟨t, ht⟩ := partner_of_power hu (by decide : 4 ≠ 0) hz
    exact noPartner x hx ⟨p, hp, hx3⟩ y hy hxy t ht
  · have hy3 : v.factorization p % 4 = 3 := by omega
    obtain ⟨t, ht⟩ := partner_of_power hv (by decide : 4 ≠ 0) ((Nat.mul_comm v u).trans hz)
    exact noPartner y hy ⟨p, hp, hy3⟩ x hx (Ne.symm hxy) t ht

end OMA.R_oeis_a262700_R1_H2_R1
