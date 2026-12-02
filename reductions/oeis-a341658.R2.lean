import OMAStatements.S_oeis_a341658

/-!
The neighboring OEIS entry A341660 records that every prime p > 73 gives at
least 32 divisors of p² - 1. We prove that lower bound here. Thus the open
infinitude question only needs arbitrarily large primes attaining an upper
bound of 32.

For p > 3 the product (p-1)(p+1) is divisible by 24. Prime factors q,r > 3
of the two respective neighbors are distinct. The divisor 24qr already has
32 divisors. The remaining case has a neighbor supported on 2 and 3. Large
exponents give 32 divisors directly, leaving a finite list of neighbors.
-/

namespace OMA.R_oeis_a341658_R2

private lemma coprime_twenty_four (q : ℕ) (hq : q.Prime) (big : 3 < q) :
    Nat.Coprime 24 q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have h : q ∈ (24 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
  rw [show (24 : ℕ).primeFactors = {2, 3} by decide +kernel] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma smooth_neighbor {d N : ℕ} (hd : d ∣ N)
    (noTwo : ¬ 2 ^ 15 ∣ N) (noThree : ¬ 3 ^ 7 ∣ N)
    (smooth : ¬ ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ d) : d ∣ 2 ^ 14 * 3 ^ 6 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hpow
  by_cases zero : k = 0
  · simp [zero]
  have hqd := (dvd_pow_self q zero).trans hpow
  have small : q ≤ 3 := le_of_not_gt fun big => smooth ⟨q, hq, big, hqd⟩
  have cases : q = 2 ∨ q = 3 := by have := hq.two_le; omega
  rcases cases with rfl | rfl
  · have e : k ≤ 14 := by
      by_contra! large
      exact noTwo ((pow_dvd_pow 2 large).trans (hpow.trans hd))
    exact (pow_dvd_pow 2 e).trans ⟨3^6, rfl⟩
  · have e : k ≤ 6 := by
      by_contra! large
      exact noThree ((pow_dvd_pow 3 large).trans (hpow.trans hd))
    exact (pow_dvd_pow 3 e).trans ⟨2^14, Nat.mul_comm _ _⟩

private lemma count_of_factorization (d : ℕ) (hn : d ≠ 0)
    (h : 32 ≤ d.primeFactors.prod (fun q => d.factorization q + 1)) :
    32 ≤ d.divisors.card := by rwa [Nat.card_divisors hn]

set_option maxRecDepth 12000 in
private lemma finite_neighbors (a b p : ℕ) (ha : a ≤ 14) (hb : b ≤ 6)
    (near : p = 2^a * 3^b - 1 ∨ p = 2^a * 3^b + 1)
    (hp : p.Prime) (big : 73 < p) : 32 ≤ (p^2-1).divisors.card := by
  -- Each witness has at least 32 divisors. For each of the 15 × 7 exponent
  -- pairs, the kernel checks that every eligible prime has a witness dividing p²-1.
  let witnesses : List ℕ := [1080,1920,2016,2376,3456,3672,4704,4896,5184,8856,
    9216,11448,13176,14208,16512,37248,73344,93096,166176,315144]
  have enough : ∀ d ∈ witnesses, d ≠ 0 ∧
      32 ≤ d.primeFactors.prod (fun q => d.factorization q + 1) := by
    dsimp only [witnesses]
    decide +kernel
  have cover : ∀ a : Fin 15, ∀ b : Fin 7,
      ∀ p ∈ ([2^(a:ℕ) * 3^(b:ℕ) - 1, 2^(a:ℕ) * 3^(b:ℕ) + 1] : List ℕ),
      73 < p → (∃ d ∈ witnesses, d ∣ p^2-1) ∨ ¬ p.Prime := by
    dsimp only [witnesses]
    decide +kernel
  have mem : p ∈ ([2^a * 3^b - 1, 2^a * 3^b + 1] : List ℕ) := by simpa using near
  obtain ⟨d, hd, dvd⟩ :=
    (cover ⟨a, by omega⟩ ⟨b, by omega⟩ p mem big).resolve_right (not_not_intro hp)
  have hN : p^2-1 ≠ 0 := by
    have : 1 < p^2 := by nlinarith
    omega
  exact (count_of_factorization d (enough d hd).1 (enough d hd).2).trans
    (Finset.card_le_card (Nat.divisors_subset_of_dvd hN dvd))

theorem lower_bound (p : ℕ) (hp : p.Prime) (big : 73 < p) : 32 ≤ (p^2-1).divisors.card := by
  let N := p^2 - 1
  have fac : N = (p-1)*(p+1) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [N, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have hN : N ≠ 0 := by rw [fac]; exact Nat.mul_ne_zero (by omega) (by omega)
  have left : p-1 ∣ N := ⟨p+1, fac⟩
  have right : p+1 ∣ N := ⟨p-1, fac.trans (Nat.mul_comm _ _)⟩
  have h8 : 8 ∣ N := Nat.eight_dvd_sq_sub_one_of_odd (hp.odd_of_ne_two (by omega))
  have hn3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have h3 : 3 ∣ N := by
    rcases (show 3 ∣ p-1 ∨ 3 ∣ p+1 by omega) with h | h
    · exact h.trans left
    · exact h.trans right
  have h24 : 24 ∣ N :=
    (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd h8 h3
  change 32 ≤ N.divisors.card
  by_contra few
  have exclude {d : ℕ} (hd : d ∣ N) (many : 32 ≤ d.divisors.card) : False :=
    few (many.trans (Finset.card_le_card (Nat.divisors_subset_of_dvd hN hd)))
  have noTwo : ¬ 2 ^ 15 ∣ N := by
    intro h
    apply exclude ((show Nat.Coprime (2^15) 3 by decide).mul_dvd_of_dvd_of_dvd h h3)
    exact count_of_factorization _ (by decide) (by decide +kernel)
  have noThree : ¬ 3 ^ 7 ∣ N := by
    intro h
    apply exclude ((show Nat.Coprime 8 (3^7) by decide).mul_dvd_of_dvd_of_dvd h8 h)
    exact count_of_factorization _ (by decide) (by decide +kernel)
  have extra (d : ℕ) (div : d ∣ N) (near : p = d-1 ∨ p = d+1) :
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ d := by
    by_contra smooth
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (smooth_neighbor div noTwo noThree smooth)
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
    exact few (finite_neighbors a b p ha hb near hp big)
  obtain ⟨q, hq, qbig, qd⟩ := extra (p-1) left (Or.inr (by omega))
  obtain ⟨r, hr, rbig, rd⟩ := extra (p+1) right (Or.inl (by omega))
  have diff : q ≠ r := by
    rintro rfl
    have hd : q ∣ 2 := by simpa only [show p+1-(p-1) = 2 by omega] using Nat.dvd_sub rd qd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have pair := (Nat.coprime_primes hq hr).mpr diff
  have both := pair.mul_dvd_of_dvd_of_dvd (qd.trans left) (rd.trans right)
  have cop := (coprime_twenty_four q hq qbig).mul_right (coprime_twenty_four r hr rbig)
  apply exclude (cop.mul_dvd_of_dvd_of_dvd h24 both)
  rw [cop.card_divisors_mul, pair.card_divisors_mul, hq.divisors, hr.divisors,
    show (24 : ℕ).divisors.card = 8 by decide +kernel]
  simp [hq.ne_one.symm, hr.ne_one.symm]

/-- The cutoff is attained by the last exceptional prime. -/
theorem at_cutoff : (73 : ℕ).Prime ∧ ((73 : ℕ)^2-1).divisors.card = 30 := by
  constructor
  · decide
  · rw [Nat.card_divisors (by decide)]
    decide +kernel

/-- The unconditional lower bound, proved above as lower_bound. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 73 < p → 32 ≤ (p^2-1).divisors.card

/-- The remaining upper bound on an unbounded set of primes. -/
def H2 : Prop := ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p^2-1).divisors.card ≤ 32

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341658.main := by
  intro lower upper
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, large, hp, few⟩ := upper (max B 73)
  exact ⟨p, ⟨hp, le_antisymm few (lower p hp ((le_max_right B 73).trans_lt large))⟩,
    (le_max_left B 73).trans_lt large⟩

end OMA.R_oeis_a341658_R2
