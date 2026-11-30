import OMAReductions.R_oeis_a090483_R1
import Mathlib

/-!
Explicit primes and their two neighboring factorizations give every allowed
divisor-count sum through 80. For a larger odd sum, an odd divisor count must
come from a square. A prime greater than three cannot be one below a square,
so the prime must instead be one above an even square.
-/

namespace OMA.R_oeis_a090483_R1_H2_R1

open Finset OMA.S_oeis_a090483

private theorem divisor_count_prime_power {p : ℕ} (prime : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  unfold tau
  rw [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range]

private def valueOf (factors : List (ℕ × ℕ)) : ℕ := (factors.map (fun (p,e) => p^e)).prod
private def countOf (factors : List (ℕ × ℕ)) : ℕ := (factors.map (fun x => x.2+1)).prod

private theorem prime_power_coprime_tail {p : ℕ} (prime : p.Prime)
    (factors : List (ℕ × ℕ)) (all : ∀ x ∈ factors, x.1.Prime ∧ p ≠ x.1) : p.Coprime (valueOf factors) := by
  induction factors with
  | nil => simp [valueOf]
  | cons x tail ih =>
    obtain ⟨xPrime, ne⟩ := all x (by simp)
    have cop : p.Coprime x.1 := prime.coprime_iff_not_dvd.mpr fun div =>
      ne ((Nat.prime_dvd_prime_iff_eq prime xPrime).mp div)
    exact (cop.pow_right x.2).mul_right (ih fun y mem => all y (by simp [mem]))

private theorem check_factors (factors : List (ℕ × ℕ)) (all : ∀ x ∈ factors, x.1.Prime)
    (distinct : (factors.map Prod.fst).Nodup) : tau (valueOf factors) = countOf factors := by
  induction factors with
  | nil => decide +kernel
  | cons x tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    have xPrime := all x (by simp)
    have cop := prime_power_coprime_tail xPrime tail (fun y hy =>
      ⟨all y (by simp [hy]), fun eq => distinct.1 (List.mem_map.mpr ⟨y,hy,eq.symm⟩)⟩)
    change (x.1^x.2 * valueOf tail).divisors.card = (x.2+1) * countOf tail
    rw [(cop.pow_left x.2).card_divisors_mul, show (x.1^x.2).divisors.card = x.2+1
      from divisor_count_prime_power xPrime _, show (valueOf tail).divisors.card = countOf tail
      from ih (fun y hy => all y (by simp [hy])) distinct.2]

private theorem checked_neighbor (p n : ℕ) (minus plus : List (ℕ × ℕ)) (prime : p.Prime)
    (minusPrime : ∀ x ∈ minus, x.1.Prime) (plusPrime : ∀ x ∈ plus, x.1.Prime)
    (cert : (minus.map Prod.fst).Nodup ∧ (plus.map Prod.fst).Nodup ∧
      valueOf minus = p-1 ∧ valueOf plus = p+1 ∧ countOf minus + countOf plus = n) :
    ∃ q : ℕ, q.Prime ∧ tau (q-1) + tau (q+1) = n := by
  refine ⟨p,prime,?_⟩
  rw [← cert.2.2.1, ← cert.2.2.2.1, check_factors minus minusPrime cert.1,
    check_factors plus plusPrime cert.2.1, cert.2.2.2.2]

private theorem odd_count_square {n : ℕ} (n0 : n ≠ 0) (odd : Odd (tau n)) : ∃ k : ℕ, n = k^2 := by
  have oddProduct : Odd (∏ p ∈ n.primeFactors, (n.factorization p + 1)) := by
    rw [← Nat.card_divisors n0]
    exact odd
  have evenFactors (p : ℕ) (member : p ∈ n.primeFactors) : Even (n.factorization p) := by
    by_contra oddFactor
    obtain ⟨k,eq⟩ := Nat.not_even_iff_odd.mp oddFactor
    have even : 2 ∣ n.factorization p+1 := ⟨k+1, by omega⟩
    have product := even.trans (Finset.dvd_prod_of_mem (fun q => n.factorization q+1) member)
    exact (Nat.not_even_iff_odd.mpr oddProduct) (even_iff_two_dvd.mpr product)
  refine ⟨∏ p ∈ n.primeFactors, p^(n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization n0
    _ = _ := Finset.prod_congr rfl fun p hp => by
      rw [← pow_mul]
      obtain ⟨k,eq⟩ := evenFactors p hp
      congr 1
      omega

private theorem successor_not_square {p s : ℕ} (prime : p.Prime) (large : 3 < p) : p+1 ≠ s^2 := by
  intro eq
  have s0 : s ≠ 0 := by rintro rfl; norm_num at eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have product : p = k*(k+2) := by
    rw [Nat.succ_eq_add_one] at eq
    nlinarith
  rcases prime.eq_one_or_self_of_dvd k ⟨k+2,product⟩ with same | same
  · subst k
    omega
  · rw [same] at product
    nlinarith

private theorem odd_witness_shape {p : ℕ} (prime : p.Prime)
    (large : 3 < p) (odd : Odd (tau (p-1) + tau (p+1))) :
    ∃ k : ℕ, Even k ∧ p = k^2+1 := by
  have evenPlus : Even (tau (p+1)) := by
    by_contra notEven
    obtain ⟨k,eq⟩ := odd_count_square (by omega) (Nat.not_even_iff_odd.mp notEven)
    exact successor_not_square prime large eq
  have oddMinus : Odd (tau (p-1)) := by
    obtain ⟨u,hu⟩ := evenPlus
    obtain ⟨v,hv⟩ := odd
    refine Nat.odd_iff.mpr ?_
    omega
  obtain ⟨k,eq⟩ := odd_count_square (by omega) oddMinus
  refine ⟨k, ?_, by omega⟩
  have oddP : Odd p := (prime.eq_two_or_odd').resolve_left (by omega)
  have evenSquare : Even (k^2) := by
    obtain ⟨t,ht⟩ := oddP
    exact ⟨t, by omega⟩
  by_contra notEven
  have oddK := Nat.not_even_iff_odd.mp notEven
  have oddSquare : Odd (k^2) := by rw [pow_two]; exact Nat.odd_mul.mpr ⟨oddK,oddK⟩
  exact (Nat.not_even_iff_odd.mpr oddSquare) evenSquare

private theorem witness_3 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 3 :=
  checked_neighbor 2 3 [] [(3,1)] (by norm_num)
    (by simp)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by decide +kernel)

private theorem witness_5 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 5 :=
  checked_neighbor 3 5 [(2,1)] [(2,2)] (by norm_num)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by decide +kernel)

private theorem witness_7 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 7 :=
  checked_neighbor 5 7 [(2,2)] [(2,1), (3,1)] (by norm_num)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_8 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 8 :=
  checked_neighbor 7 8 [(2,1), (3,1)] [(2,3)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by decide +kernel)

private theorem witness_10 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 10 :=
  checked_neighbor 11 10 [(2,1), (5,1)] [(2,2), (3,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_11 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 11 :=
  checked_neighbor 17 11 [(2,4)] [(2,1), (3,2)] (by norm_num)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_12 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 12 :=
  checked_neighbor 19 12 [(2,1), (3,2)] [(2,2), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_13 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 13 :=
  checked_neighbor 37 13 [(2,2), (3,2)] [(2,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_14 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 14 :=
  checked_neighbor 29 14 [(2,2), (7,1)] [(2,1), (3,1), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_16 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 16 :=
  checked_neighbor 41 16 [(2,3), (5,1)] [(2,1), (3,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_17 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 17 :=
  checked_neighbor 101 17 [(2,2), (5,2)] [(2,1), (3,1), (17,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_18 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 18 :=
  checked_neighbor 79 18 [(2,1), (3,1), (13,1)] [(2,4), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_20 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 20 :=
  checked_neighbor 71 20 [(2,1), (5,1), (7,1)] [(2,3), (3,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_21 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 21 :=
  checked_neighbor 197 21 [(2,2), (7,2)] [(2,1), (3,2), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_22 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 22 :=
  checked_neighbor 179 22 [(2,1), (89,1)] [(2,2), (3,2), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_23 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 23 :=
  checked_neighbor 401 23 [(2,4), (5,2)] [(2,1), (3,1), (67,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_24 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 24 :=
  checked_neighbor 199 24 [(2,1), (3,2), (11,1)] [(2,3), (5,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_25 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 25 :=
  checked_neighbor 2917 25 [(2,2), (3,6)] [(2,1), (1459,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_26 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 26 :=
  checked_neighbor 181 26 [(2,2), (3,2), (5,1)] [(2,1), (7,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_27 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 27 :=
  checked_neighbor 577 27 [(2,6), (3,2)] [(2,1), (17,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_28 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 28 :=
  checked_neighbor 239 28 [(2,1), (7,1), (17,1)] [(2,4), (3,1), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_29 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 29 :=
  checked_neighbor 3137 29 [(2,6), (7,2)] [(2,1), (3,1), (523,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_30 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 30 :=
  checked_neighbor 883 30 [(2,1), (3,2), (7,2)] [(2,2), (13,1), (17,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_31 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 31 :=
  checked_neighbor 4357 31 [(2,2), (3,2), (11,2)] [(2,1), (2179,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_32 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 32 :=
  checked_neighbor 419 32 [(2,1), (11,1), (19,1)] [(2,2), (3,1), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_33 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 33 :=
  checked_neighbor 1297 33 [(2,4), (3,4)] [(2,1), (11,1), (59,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_34 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 34 :=
  checked_neighbor 701 34 [(2,2), (5,2), (7,1)] [(2,1), (3,3), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_35 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 35 :=
  checked_neighbor 12101 35 [(2,2), (5,2), (11,2)] [(2,1), (3,1), (2017,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_36 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 36 :=
  checked_neighbor 839 36 [(2,1), (419,1)] [(2,3), (3,1), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_37 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 37 :=
  checked_neighbor 62501 37 [(2,2), (5,6)] [(2,1), (3,1), (11,1), (947,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_38 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 38 :=
  checked_neighbor 881 38 [(2,4), (5,1), (11,1)] [(2,1), (3,2), (7,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_39 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 39 :=
  checked_neighbor 30977 39 [(2,8), (11,2)] [(2,1), (3,2), (1721,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_40 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 40 :=
  checked_neighbor 1429 40 [(2,2), (3,1), (7,1), (17,1)] [(2,1), (5,1), (11,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_41 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 41 :=
  checked_neighbor 21317 41 [(2,2), (73,2)] [(2,1), (3,1), (11,1), (17,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_42 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 42 :=
  checked_neighbor 2351 42 [(2,1), (5,2), (47,1)] [(2,4), (3,1), (7,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_43 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 43 :=
  checked_neighbor 16901 43 [(2,2), (5,2), (13,2)] [(2,1), (3,3), (313,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_44 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 44 :=
  checked_neighbor 1259 44 [(2,1), (17,1), (37,1)] [(2,2), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_45 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 45 :=
  checked_neighbor 287297 45 [(2,6), (67,2)] [(2,1), (3,2), (11,1), (1451,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_46 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 46 :=
  checked_neighbor 1871 46 [(2,1), (5,1), (11,1), (17,1)] [(2,4), (3,2), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_47 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 47 :=
  checked_neighbor 1008017 47 [(2,4), (251,2)] [(2,1), (3,3), (11,1), (1697,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_48 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 48 :=
  checked_neighbor 2161 48 [(2,4), (3,3), (5,1)] [(2,1), (23,1), (47,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_49 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 49 :=
  checked_neighbor 7057 49 [(2,4), (3,2), (7,2)] [(2,1), (3529,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_50 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 50 :=
  checked_neighbor 4049 50 [(2,4), (11,1), (23,1)] [(2,1), (3,4), (5,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_51 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 51 :=
  checked_neighbor 215297 51 [(2,8), (29,2)] [(2,1), (3,5), (443,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_52 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 52 :=
  checked_neighbor 3079 52 [(2,1), (3,4), (19,1)] [(2,3), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_53 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 53 :=
  checked_neighbor 15877 53 [(2,2), (3,4), (7,2)] [(2,1), (17,1), (467,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_54 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 54 :=
  checked_neighbor 3361 54 [(2,5), (3,1), (5,1), (7,1)] [(2,1), (41,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_55 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 55 :=
  checked_neighbor 6885377 55 [(2,12), (41,2)] [(2,1), (3,3), (127507,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_56 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 56 :=
  checked_neighbor 2521 56 [(2,3), (3,2), (5,1), (7,1)] [(2,1), (13,1), (97,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_57 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 57 :=
  checked_neighbor 240101 57 [(2,2), (5,2), (7,4)] [(2,1), (3,2), (13339,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_58 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 58 :=
  checked_neighbor 6481 58 [(2,4), (3,4), (5,1)] [(2,1), (7,1), (463,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_59 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 59 :=
  checked_neighbor 1020101 59 [(2,2), (5,2), (101,2)] [(2,1), (3,1), (17,1), (73,1), (137,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_60 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 60 :=
  checked_neighbor 4159 60 [(2,1), (3,3), (7,1), (11,1)] [(2,6), (5,1), (13,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_61 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 61 :=
  checked_neighbor 33857 61 [(2,6), (23,2)] [(2,1), (3,4), (11,1), (19,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_62 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 62 :=
  checked_neighbor 6299 62 [(2,1), (47,1), (67,1)] [(2,2), (3,2), (5,2), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_63 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 63 :=
  checked_neighbor 20214017 63 [(2,8), (281,2)] [(2,1), (3,2), (11,2), (9281,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_64 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 64 :=
  checked_neighbor 5279 64 [(2,1), (7,1), (13,1), (29,1)] [(2,5), (3,1), (5,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_65 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 65 :=
  checked_neighbor 1336337 65 [(2,4), (17,4)] [(2,1), (3,4), (73,1), (113,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_66 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 66 :=
  checked_neighbor 11551 66 [(2,1), (3,1), (5,2), (7,1), (11,1)] [(2,5), (19,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_67 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 67 :=
  checked_neighbor 69697 67 [(2,6), (3,2), (11,2)] [(2,1), (34849,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_68 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 68 :=
  checked_neighbor 5039 68 [(2,1), (11,1), (229,1)] [(2,4), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_69 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 69 :=
  checked_neighbor 739601 69 [(2,4), (5,2), (43,2)] [(2,1), (3,2), (17,1), (2417,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_70 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 70 :=
  checked_neighbor 20789 70 [(2,2), (5197,1)] [(2,1), (3,3), (5,1), (7,1), (11,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_71 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 71 :=
  checked_neighbor 14401 71 [(2,6), (3,2), (5,2)] [(2,1), (19,1), (379,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_72 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 72 :=
  checked_neighbor 7561 72 [(2,3), (3,3), (5,1), (7,1)] [(2,1), (19,1), (199,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_73 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 73 :=
  checked_neighbor 331777 73 [(2,12), (3,4)] [(2,1), (19,1), (8731,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_74 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 74 :=
  checked_neighbor 25919 74 [(2,1), (12959,1)] [(2,6), (3,4), (5,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_75 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 75 :=
  checked_neighbor 577601 75 [(2,6), (5,2), (19,2)] [(2,1), (3,2), (32089,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_76 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 76 :=
  checked_neighbor 10079 76 [(2,1), (5039,1)] [(2,5), (3,2), (5,1), (7,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_77 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 77 :=
  checked_neighbor 614657 77 [(2,8), (7,4)] [(2,1), (3,1), (11,1), (67,1), (139,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_78 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 78 :=
  checked_neighbor 16561 78 [(2,4), (3,2), (5,1), (23,1)] [(2,1), (7,2), (13,2)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_79 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 79 :=
  checked_neighbor 78401 79 [(2,6), (5,2), (7,2)] [(2,1), (3,1), (73,1), (179,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem witness_80 : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = 80 :=
  checked_neighbor 13441 80 [(2,7), (3,1), (5,1), (7,1)] [(2,1), (11,1), (13,1), (47,1)] (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel)

private theorem checked_prefix (n : ℕ) (positive : 1 ≤ n) (small : n ≤ 80)
    (notMissing : n ∉ ({1,2,4,6,9,15,19} : Set ℕ)) :
    ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n := by
  interval_cases n
  · exact (notMissing (by decide)).elim
  · exact (notMissing (by decide)).elim
  · exact witness_3
  · exact (notMissing (by decide)).elim
  · exact witness_5
  · exact (notMissing (by decide)).elim
  · exact witness_7
  · exact witness_8
  · exact (notMissing (by decide)).elim
  · exact witness_10
  · exact witness_11
  · exact witness_12
  · exact witness_13
  · exact witness_14
  · exact (notMissing (by decide)).elim
  · exact witness_16
  · exact witness_17
  · exact witness_18
  · exact (notMissing (by decide)).elim
  · exact witness_20
  · exact witness_21
  · exact witness_22
  · exact witness_23
  · exact witness_24
  · exact witness_25
  · exact witness_26
  · exact witness_27
  · exact witness_28
  · exact witness_29
  · exact witness_30
  · exact witness_31
  · exact witness_32
  · exact witness_33
  · exact witness_34
  · exact witness_35
  · exact witness_36
  · exact witness_37
  · exact witness_38
  · exact witness_39
  · exact witness_40
  · exact witness_41
  · exact witness_42
  · exact witness_43
  · exact witness_44
  · exact witness_45
  · exact witness_46
  · exact witness_47
  · exact witness_48
  · exact witness_49
  · exact witness_50
  · exact witness_51
  · exact witness_52
  · exact witness_53
  · exact witness_54
  · exact witness_55
  · exact witness_56
  · exact witness_57
  · exact witness_58
  · exact witness_59
  · exact witness_60
  · exact witness_61
  · exact witness_62
  · exact witness_63
  · exact witness_64
  · exact witness_65
  · exact witness_66
  · exact witness_67
  · exact witness_68
  · exact witness_69
  · exact witness_70
  · exact witness_71
  · exact witness_72
  · exact witness_73
  · exact witness_74
  · exact witness_75
  · exact witness_76
  · exact witness_77
  · exact witness_78
  · exact witness_79
  · exact witness_80

private theorem square_witness {n k : ℕ} (prime : (k^2+1).Prime)
    (count : tau (k^2)+tau (k^2+2) = n) : ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n := by
  exact ⟨k^2+1,prime,by simpa [Nat.add_assoc] using count⟩

theorem odd_attainment (n : ℕ) (large : 80 < n) (odd : Odd n) :
    (∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n) ↔
      (∃ k : ℕ, Even k ∧ (k^2+1).Prime ∧ tau (k^2)+tau (k^2+2) = n) := by
  constructor
  · rintro ⟨p,prime,count⟩
    have gt : 3 < p := by
      by_contra! small
      have table : ∀ r : Fin 4, r.val.Prime → tau (r.val-1)+tau (r.val+1) ≤ 80 := by decide +kernel
      have limit := table ⟨p,by omega⟩ prime
      change tau (p-1)+tau (p+1) ≤ 80 at limit
      omega
    obtain ⟨k,even,shape⟩ := odd_witness_shape prime gt (count.symm ▸ odd)
    refine ⟨k,even,shape ▸ prime,?_⟩
    rw [shape] at count
    simpa [Nat.add_assoc] using count
  · rintro ⟨k,_,prime,count⟩
    exact square_witness prime count

/-- Odd counts past the verified range arise from primes one above an even square. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → Odd n →
  ∃ k : ℕ, Even k ∧ (k^2+1).Prime ∧ tau (k^2)+tau (k^2+2) = n

/-- The remaining even counts past the verified range. -/
def H2 : Prop := ∀ n : ℕ, 80 < n → Even n →
  ∃ p : ℕ, p.Prime ∧ tau (p-1)+tau (p+1) = n

theorem main : H1 → H2 → OMA.R_oeis_a090483_R1.H2 := by
  intro oddTail evenTail n positive notMissing
  by_cases small : n ≤ 80
  · exact checked_prefix n positive small notMissing
  · have large : 80 < n := by omega
    by_cases even : Even n
    · exact evenTail n large even
    · have odd := Nat.not_even_iff_odd.mp even
      exact (odd_attainment n large odd).mpr (oddTail n large odd)

end OMA.R_oeis_a090483_R1_H2_R1
