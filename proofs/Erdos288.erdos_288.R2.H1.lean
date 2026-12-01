import OMAReductions.R_Erdos288_erdos_288_R2

/-! Strict order of the lengths in separated solutions of Erdős 288. The finite
arithmetic certificates below use kernel reduction. The Sylvester–Schur and
prime matching inputs retain their original credits in their sections. -/

section PartLengthSearch
/-! Exact finite search for pairs of harmonic intervals with bounded lengths.
The endpoints are unrestricted. All ranges below follow from bounds for the
harmonic mean of a block of consecutive positive integers. -/
namespace HarmonicIntervals

/-- The sum over the positive integers starting at a, of length k. -/
def window (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => window a k + ((a+k : ℕ) : ℚ)⁻¹

theorem window_sum (a k : ℕ) :
    window a k = ∑ i ∈ Finset.range k, ((a+i : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero => simp [window]
  | succ k ih => rw [window,ih,Finset.sum_range_succ]

theorem window_pos {a k : ℕ} (ha : 0<a) (hk : 0<k) : 0 < window a k := by
  rw [window_sum]
  apply Finset.sum_pos
  · intro i _; positivity
  · exact ⟨0,Finset.mem_range.mpr hk⟩

theorem window_bounds {a k : ℕ} (ha : 0<a) (hk : 0<k) :
    (k : ℚ) / (a+k-1 : ℕ) ≤ window a k ∧ window a k ≤ (k : ℚ) / a := by
  rw [window_sum]
  constructor
  · have h (i : ℕ) (hi : i ∈ Finset.range k) :
        (((a+k-1 : ℕ) : ℚ))⁻¹ ≤ (((a+i : ℕ) : ℚ))⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show a+i ≤ a+k-1 by have := Finset.mem_range.mp hi; omega)
    simpa [div_eq_mul_inv] using Finset.sum_le_sum h
  · have h (i : ℕ) (_ : i ∈ Finset.range k) :
        (((a+i : ℕ) : ℚ))⁻¹ ≤ (a : ℚ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.le_add_right a i
    simpa [div_eq_mul_inv] using Finset.sum_le_sum h

theorem window_antitone {a c : ℕ} (ha : 0<a) (ac : a≤c) (k : ℕ) :
    window c k ≤ window a k := by
  rw [window_sum,window_sum]
  apply Finset.sum_le_sum
  intro i _
  apply inv_anti₀ (by positivity)
  exact_mod_cast Nat.add_le_add_right ac i

/-- Given the harmonic sum r and the length k, there are at most k
possible starts, regardless of the size of the endpoints. -/
theorem inverse_window {a k : ℕ} {r : ℚ} (ha : 0<a) (hk : 0<k)
    (eq : window a k=r) : ∃ j<k, a=⌊(k:ℚ)/r⌋₊-j := by
  have rp := eq ▸ window_pos ha hk
  have bounds := window_bounds ha hk
  rw [eq] at bounds
  have low : (a : ℚ) ≤ (k:ℚ)/r := (le_div_iff₀ rp).mpr (by
    simpa [mul_comm] using (le_div_iff₀ (by positivity : (0:ℚ)<a)).mp bounds.2)
  have high : (k:ℚ)/r ≤ ((a+k-1:ℕ):ℚ) := (div_le_iff₀ rp).mpr (by
    simpa [mul_comm] using (div_le_iff₀ (by exact_mod_cast (show 0<a+k-1 by omega))).mp bounds.1)
  have lo : a ≤ ⌊(k:ℚ)/r⌋₊ := Nat.le_floor low
  have hi : ⌊(k:ℚ)/r⌋₊ ≤ a+k-1 := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (k:ℚ)/r)).trans high
  exact ⟨⌊(k:ℚ)/r⌋₊-a,by omega,by omega⟩

theorem bounded_start_total {a c u v n L : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤L) (vL : v≤L)
    (hit : window a u + window c v = n) : a ≤ 2*L ∧ n ≤ 2*L := by
  have hc : 0<c := by omega
  have first := (window_bounds ha hu).2
  have second := (window_antitone ha ac v).trans (window_bounds ha hv).2
  have sum := add_le_add first second
  rw [hit,← add_div] at sum
  have prod := (le_div_iff₀ (by positivity : (0:ℚ)<a)).mp sum
  have mul : n*a ≤ u+v := by exact_mod_cast prod
  have x := Nat.le_mul_of_pos_left a hn
  have y := Nat.le_mul_of_pos_right n ha
  omega

/-- The seven pairs, with their starting points in increasing order. -/
def known (a u c v : ℕ) : Bool :=
  [(1,1,1,1),(1,2,1,2),(1,2,2,1),(1,3,6,1),(2,1,2,1),(2,2,6,1),(3,4,20,1)].contains (a,u,c,v)

def checkCase (a u v n : ℕ) : Bool :=
  let first := window a u
  let r := (n:ℚ)-first
  if r ≤ 0 ∨ window a v < r then true else
    let top := ⌊(v:ℚ)/r⌋₊
    (List.range v).all fun j =>
      let c := top-j
      decide (c<a) || known a u c v || decide (window c v ≠ r)

theorem checkCase_sound {a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hv : 0<v) (hit : window a u + window c v = n)
    (checked : checkCase a u v n) : known a u c v := by
  have hc : 0<c := by omega
  have eq : window c v=(n:ℚ)-window a u := by linarith
  have rp := window_pos hc hv
  have weak := window_antitone ha ac v
  unfold checkCase at checked
  simp only [← eq,not_le.mpr rp,not_lt.mpr weak,or_self,if_false] at checked
  obtain ⟨j,hj,place⟩ := inverse_window hc hv (rfl : window c v = window c v)
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  simpa [← place,not_lt.mpr ac] using h

def checkStart (L a : ℕ) : Bool :=
  (List.range L).all fun i => (List.range L).all fun j =>
    (List.range ⌊window a (i+1) + window a (j+1)⌋₊).all fun w =>
      checkCase a (i+1) (j+1) (w+1)

theorem checkStart_sound {L a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤L) (vL : v≤L)
    (hit : window a u + window c v = n) (checked : checkStart L a) : known a u c v := by
  have nL : n ≤ ⌊window a u + window a v⌋₊ := Nat.le_floor
    (hit ▸ add_le_add (le_refl _) (window_antitone ha ac v))
  have one := List.all_eq_true.mp checked (u-1) (List.mem_range.mpr (by omega))
  have two := List.all_eq_true.mp one (v-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v)] at two
  have out := List.all_eq_true.mp two (n-1) (List.mem_range.mpr (by omega))
  apply checkCase_sound ha ac hv hit
  simpa only [Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v),
    Nat.sub_add_cancel (by omega : 1≤n)] using out

end HarmonicIntervals
end PartLengthSearch

section PartLength8
namespace HarmonicIntervals

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_1 : checkStart 8 1 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_2 : checkStart 8 2 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_3 : checkStart 8 3 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_4 : checkStart 8 4 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_5 : checkStart 8 5 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_6 : checkStart 8 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_7 : checkStart 8 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_8 : checkStart 8 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_9 : checkStart 8 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_10 : checkStart 8 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_11 : checkStart 8 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_12 : checkStart 8 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_13 : checkStart 8 13 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_14 : checkStart 8 14 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_15 : checkStart 8 15 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_16 : checkStart 8 16 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem classify_length_8 {a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤8) (vL : v≤8)
    (hit : window a u + window c v = n) : known a u c v := by
  have ⟨bound,_⟩ := bounded_start_total ha ac hu hv hn uL vL hit
  apply checkStart_sound ha ac hu hv hn uL vL hit
  interval_cases a <;> first
    | exact start_1
    | exact start_2
    | exact start_3
    | exact start_4
    | exact start_5
    | exact start_6
    | exact start_7
    | exact start_8
    | exact start_9
    | exact start_10
    | exact start_11
    | exact start_12
    | exact start_13
    | exact start_14
    | exact start_15
    | exact start_16

end HarmonicIntervals
end PartLength8

section PartSylvesterPrior
-- Problem: Erdős Problem 683 — sylvester schur
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/683.lean:63 (declaration Erdos683.erdos_683.variant.sylvester_schur)
-- Credit: @senamakel (the owner of the agent is credited as the solver)
-- Reference: P. Erdős, A theorem of Sylvester and Schur, J. London Math. Soc. 9 (1934), 282-288.

/-!
# The Sylvester–Schur theorem: `P(n, k) > k` for `0 < k ≤ n/2`

If `N ≥ 2k` then `N.choose k` has a prime factor `p > k`, so its largest prime factor exceeds `k`.

Assume every prime factor of `C = N.choose k` is at most `k`. Following the shape of Erdős's
argument:
* prime powers dividing `C` are at most `N`, so `N^k ≤ 2^k k! N^π(k)`; with the mod-30 wheel
  bound `3π(k) < k` this rules out `N^2 ≥ (2k)^3` for `k ≥ 34`;
* primes `p > √N` divide `C` at most once and, when `N < 3p`, not at all, so
  `C ≤ N^π(√N) 4^min(k, N/3)`; against `4^k N^k ≤ 2k (2k)^k C` this rules out
  `2k ≤ N < (2k)^(3/2)` for `k ≥ 2^14`;
* the remaining cases are finite: for `34 ≤ k < 2^14` a certified list of primes with small
  gaps puts a prime in `(N - k, N]`, and for `k ≤ 33` a table of largest prime factors finishes.
-/

open Nat Finset


namespace HarmonicIntervals.SylvesterSchurPrior

/-- The number of primes `≤ k`. -/
def pc (k : ℕ) : ℕ := ((Finset.range (k + 1)).filter Nat.Prime).card

/-! ## Step 2: valuations of `N.choose k` -/

/-- A prime `p` with `p ≤ k`, `N < 3p`, `N < p²` and `2k ≤ N` does not divide `N.choose k`. -/
lemma factorization_choose_eq_zero_of_third {p N k : ℕ} (hp : p.Prime) (hpk : p ≤ k)
    (h3 : N < 3 * p) (hsq : N < p ^ 2) (h2k : 2 * k ≤ N) :
    (N.choose k).factorization p = 0 := by
  have hkN : k ≤ N := by omega
  have hlog : Nat.log p N < 2 := Nat.log_lt_of_lt_pow (by omega) hsq
  rw [Nat.factorization_choose hp hkN hlog]
  have hk1 : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (N - k) % p = N - k - p := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Ico] at hi
  have : i = 1 := by omega
  subst this
  simp only [pow_one, hk1, hk2]
  omega

/-! ## Step 3: the counting bound -/

/-- Under the hypothesis that every prime factor of `N.choose k` is at most `k`,
`N.choose k ≤ N ^ π(k)`. -/
lemma choose_le_pow_primeCounting {N k : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ pc k := by
  have hC : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ pc k := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/-- Counting bound: `N ^ k ≤ 2 ^ k * k! * N ^ π(k)` when no prime above `k` divides `N.choose k`. -/
lemma counting_bound {N k : ℕ} (h2k : 2 * k ≤ N) (hN : 0 < N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N ^ k ≤ 2 ^ k * k ! * N ^ pc k := by
  have h1 : (N + 1 - k) ^ k ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : N ≤ 2 * (N + 1 - k) := by omega
  calc N ^ k ≤ (2 * (N + 1 - k)) ^ k := Nat.pow_le_pow_left h2 k
    _ = 2 ^ k * (N + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * N.choose k) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ k * (k ! * N ^ pc k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le_pow_primeCounting hN (by omega) H))
    _ = 2 ^ k * k ! * N ^ pc k := by ring


/-! ## Step 4a: upper and lower bounds for `N.choose k` -/

lemma pc_mono {a b : ℕ} (h : a ≤ b) : pc a ≤ pc b := by
  unfold pc
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- Upper bound when no prime above `k` divides `N.choose k`. -/
lemma choose_le_upper {N k : ℕ} (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ pc (Nat.sqrt N) * 4 ^ (min k (N / 3)) := by
  have hN : 0 < N ∨ N = 0 := by omega
  rcases hN with hN | hN
  swap
  · subst hN
    have : k = 0 := by omega
    subst this
    show 1 ≤ 0 ^ pc 0 * 4 ^ (min 0 (0 / 3))
    decide
  set f := (N.choose k).factorization with hf
  set m := min k (N / 3) with hm
  rw [← Nat.prod_pow_factorization_choose N k (by omega),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ Nat.sqrt N)]
  apply Nat.mul_le_mul
  · -- small primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ Nat.sqrt N), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ Nat.sqrt N)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ pc (Nat.sqrt N) := by
          apply Nat.pow_le_pow_right hN
          unfold pc
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  · -- large primes
    calc ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N),
            (if p.Prime ∧ p ≤ m then p else 1) := by
          apply Finset.prod_le_prod'
          intro p hpS
          simp only [Finset.mem_filter, Finset.mem_range] at hpS
          have hp1 : 1 ≤ p := by have := hpS.2; omega
          have hsq : N < p ^ 2 := by
            have := Nat.sqrt_lt'.1 (show Nat.sqrt N < p by omega)
            exact this
          have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
          rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
          · rw [h0, pow_zero]; split_ifs
            · exact hp1
            · exact le_refl 1
          · have hne : (N.choose k).factorization p ≠ 0 := by rw [← hf]; omega
            have hp : p.Prime := by
              by_contra hnp
              exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
            have hdvd : p ∣ N.choose k := Nat.dvd_of_factorization_pos hne
            have hpk := H p hp hdvd
            have h3 : 3 * p ≤ N := by
              by_contra hlt
              have := factorization_choose_eq_zero_of_third hp hpk (by omega) hsq h2k
              rw [← hf] at this
              omega
            have hpm : p ≤ m := by
              rw [hm]; apply le_min hpk; omega
            have : f p = 1 := by omega
            rw [this, pow_one, if_pos ⟨hp, hpm⟩]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ Nat.sqrt N)).filter
            (fun p => p.Prime ∧ p ≤ m), p := (Finset.prod_filter _ _).symm
      _ ≤ ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.2.1⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ = primorial m := rfl
      _ ≤ 4 ^ m := primorial_le_four_pow m

/-- Lower bound: `4^k N^k ≤ 2k (2k)^k * N.choose k` for `2k ≤ N`. -/
lemma lower_bound {N k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ N) :
    4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * N.choose k := by
  have key : (2 * k).descFactorial k * N ^ k ≤ N.descFactorial k * (2 * k) ^ k := by
    have e1 : N ^ k = ∏ _i ∈ Finset.range k, N := by simp
    have e2 : (2 * k) ^ k = ∏ _i ∈ Finset.range k, (2 * k) := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨a, ha⟩ : ∃ a, 2 * k = a + i := ⟨2 * k - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = b + i := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
    nlinarith
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at key
  have key' := Nat.le_of_mul_le_mul_left key (Nat.factorial_pos k)
  have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  rw [Nat.centralBinom_eq_two_mul_choose] at h4
  calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k).choose k * N ^ k := Nat.mul_le_mul_right _ h4
    _ = 2 * k * ((2 * k).choose k * N ^ k) := by ring
    _ ≤ 2 * k * (N.choose k * (2 * k) ^ k) := Nat.mul_le_mul_left _ key'
    _ = 2 * k * (2 * k) ^ k * N.choose k := by ring


/-! ## Step 4b: prime counting by the mod-30 wheel -/

lemma pc_eq_count (x : ℕ) : pc x = Nat.count Nat.Prime (x + 1) := by
  rw [pc, Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) : pc x ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_lt {k : ℕ} (hk : 34 ≤ k) : 3 * pc k < k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 34 ≤ k → 3 * pc k < k := by decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

/-! ## Step 4c: the large-`N` region via counting -/

lemma not_large_region {N k : ℕ} (hk : 34 ≤ k) (h2k : 2 * k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : N ^ 2 < (2 * k) ^ 3 := by
  by_contra hge'
  have hge := not_lt.1 hge'
  have hN : 0 < N := by omega
  have hc := counting_bound h2k hN H
  have h3 := three_pc_lt hk
  have hpk : pc k ≤ k := by omega
  have hfac : k ! ≤ k ^ k := Nat.factorial_le_pow k
  have h1 : N ^ (k - pc k) * N ^ pc k ≤ (2 * k) ^ k * N ^ pc k := by
    rw [← pow_add, Nat.sub_add_cancel hpk, mul_pow]
    calc N ^ k ≤ 2 ^ k * k ! * N ^ pc k := hc
      _ ≤ 2 ^ k * k ^ k * N ^ pc k := by gcongr
  have h2 : N ^ (k - pc k) ≤ (2 * k) ^ k :=
    Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h4 : ((2 * k) ^ 3) ^ (k - pc k) ≤ (N ^ 2) ^ (k - pc k) := Nat.pow_le_pow_left hge _
  have h5 : (N ^ 2) ^ (k - pc k) ≤ ((2 * k) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2 2
  rw [← pow_mul, ← pow_mul] at h4
  rw [← pow_mul, ← pow_mul] at h5
  have h6 : (2 * k) ^ (3 * (k - pc k)) ≤ (2 * k) ^ (k * 2) := le_trans h4 h5
  have h7 := (Nat.pow_le_pow_iff_right (show 1 < 2 * k by omega)).1 h6
  omega


/-! ## Step 4d: elementary growth lemmas -/

lemma poly1 : ∀ j ≥ 14, 48 * (j + 3) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 3) ^ 2 ≤ 2 * (j + 3) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly2 : ∀ j ≥ 14, 32 * (j + 4) ^ 2 ≤ 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 4) ^ 2 ≤ 2 * (j + 4) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly3 : ∀ j ≥ 14, 128 * (j + 8) ^ 2 ≤ 4 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h : (j + 1 + 8) ^ 2 ≤ 2 * (j + 8) ^ 2 := by nlinarith
    rw [e]; linarith

lemma poly4 : ∀ j ≥ 14, 8 * (3 * j + 6) ^ 4 ≤ 50625 * 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    have h16 : 16 * (3 * (j + 1) + 6) ≤ 17 * (3 * j + 6) := by omega
    have h4 := Nat.pow_le_pow_left h16 4
    rw [mul_pow, mul_pow] at h4
    norm_num at h4
    rw [e]
    generalize (3 * (j + 1) + 6) ^ 4 = y at h4 ⊢
    generalize (3 * j + 6) ^ 4 = x at h4 ih
    generalize 2 ^ j = P at ih ⊢
    omega

/-- `2^(k/4) * 4^k ≤ 5^k`. -/
lemma five_pow (k : ℕ) : 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 4 ∧ k = 4 * q + t := ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hq : (4 * q + t) / 4 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (4 ^ 4) ^ q ≤ (5 ^ 4) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((4 ^ 4) ^ q * 4 ^ t) = (2 ^ q * (4 ^ 4) ^ q) * 4 ^ t := by ring
    _ ≤ (5 ^ 4) ^ q * 5 ^ t := Nat.mul_le_mul h1 h2

/-- `2^(k/2) * 2^k ≤ 3^k`. -/
lemma three_pow (k : ℕ) : 2 ^ (k / 2) * 2 ^ k ≤ 3 ^ k := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 2 ∧ k = 2 * q + t := ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  have hq : (2 * q + t) / 2 = q := by omega
  rw [hq, pow_add, pow_add, pow_mul, pow_mul]
  have h1 : 2 ^ q * (2 ^ 2) ^ q ≤ (3 ^ 2) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) q
  have h2 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by norm_num) t
  calc 2 ^ q * ((2 ^ 2) ^ q * 2 ^ t) = (2 ^ q * (2 ^ 2) ^ q) * 2 ^ t := by ring
    _ ≤ (3 ^ 2) ^ q * 3 ^ t := Nat.mul_le_mul h1 h2


lemma aux_lin (j : ℕ) : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := by nlinarith

lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

/-! ## Step 4e: the middle region for `k ≥ 2^14` -/

lemma middle_region {N k : ℕ} (hk : 2 ^ 14 ≤ k) (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) : False := by
  have hk' : 16384 ≤ k := by norm_num at hk; exact hk
  have hk0 : 0 < k := by omega
  have hN0 : 0 < N := by omega
  set j := Nat.log 2 k with hjdef
  have hj14 : 14 ≤ j := Nat.le_log_of_pow_le (by norm_num) hk
  have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set r := Nat.sqrt N with hrdef
  have hr2 : r ^ 2 ≤ N := Nat.sqrt_le' N
  have hr30 : 30 ≤ r := Nat.le_sqrt'.2 (by omega)
  set s := pc r with hsdef
  have hs : s ≤ 18 + r / 3 := by have := pc_wheel hr30; omega
  set L := Nat.log 2 N + 1 with hLdef
  have hNL : N < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) N
  have hLb : ∀ e, N < 2 ^ e → L ≤ e := fun e he => by
    have := Nat.log_lt_of_lt_pow (by omega : N ≠ 0) he
    omega
  have hup : 2 * k * N ^ s < 2 ^ (L * (s + 1)) := by
    have h1 : 2 * k < 2 ^ L := by omega
    have h2 : N ^ s ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL.le s
    calc 2 * k * N ^ s < 2 ^ L * (2 ^ L) ^ s :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (L * (s + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hLs : L * (s + 1) ≤ 19 * L + L * r / 3 := by
    calc L * (s + 1) ≤ L * (19 + r / 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 19 * L + L * (r / 3) := by ring
      _ ≤ 19 * L + L * r / 3 := by
          have := Nat.mul_div_le_mul_div_assoc L r 3
          omega
  have fin : ∀ E, 2 ^ E ≤ 2 * k * N ^ s → L * (s + 1) ≤ E → False := fun E h1 h2 => by
    have h3 := lt_of_le_of_lt h1 hup
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hstar : 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) :=
    le_trans (lower_bound hk0 h2k) (Nat.mul_le_mul_left _ (choose_le_upper h2k H))
  have hb : N ^ k ≤ 2 * k * (2 * k) ^ k * N ^ s := by
    have hm4 : 4 ^ (min k (N / 3)) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have h1 : N ^ k * 4 ^ k ≤ (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by
      calc N ^ k * 4 ^ k = 4 ^ k * N ^ k := by ring
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (min k (N / 3))) := hstar
        _ ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ k) := by gcongr
        _ = (2 * k * (2 * k) ^ k * N ^ s) * 4 ^ k := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hkk : 0 < k ^ k := by positivity
  rcases lt_or_ge N (3 * k) with hN3 | hN3
  · -- `N < 3k`
    have hL3 : L ≤ j + 3 := hLb _ (by
      have : 2 ^ (j + 3) = 8 * 2 ^ j := by ring
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega)
    have hLr : 4 * (L * r) ≤ k := by
      have : (4 * (L * r)) ^ 2 ≤ k ^ 2 := by
        calc (4 * (L * r)) ^ 2 = 16 * L ^ 2 * r ^ 2 := by ring
          _ ≤ 16 * (j + 3) ^ 2 * (3 * k) := by gcongr; omega
          _ = 48 * (j + 3) ^ 2 * k := by ring
          _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly1 j hj14)
          _ ≤ k * k := Nat.mul_le_mul_right _ hjk
          _ = k ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
    have hL456 : 456 * L ≤ k := by have := poly1 j hj14; nlinarith
    rcases le_or_gt (2 * N) (5 * k) with h5 | h5
    · -- `2N ≤ 5k`
      have hm : min k (N / 3) = N / 3 := min_eq_right (by omega)
      rw [hm] at hstar
      have h1 : 4 ^ k * N ^ k ≤ (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by
        calc 4 ^ k * N ^ k ≤ 2 * k * (2 * k) ^ k * (N ^ s * 4 ^ (N / 3)) := hstar
          _ ≤ 2 * k * N ^ k * (N ^ s * 4 ^ (N / 3)) := by gcongr
          _ = (2 * k * N ^ s * 4 ^ (N / 3)) * N ^ k := by ring
      have h2 : 4 ^ k ≤ 2 * k * N ^ s * 4 ^ (N / 3) :=
        Nat.le_of_mul_le_mul_right h1 (by positivity)
      have h3 : 4 ^ (k - N / 3) * 4 ^ (N / 3) ≤ (2 * k * N ^ s) * 4 ^ (N / 3) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact h2
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have h5' : 2 ^ (2 * (k - N / 3)) ≤ 2 * k * N ^ s := by
        rw [pow_mul]; norm_num; exact h4
      apply fin _ h5'
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · -- `5k < 2N < 6k`
      have h1 : 5 ^ k * k ^ k ≤ (2 * k * 4 ^ k * N ^ s) * k ^ k := by
        calc 5 ^ k * k ^ k = (5 * k) ^ k := (mul_pow _ _ _).symm
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = (2 * k * 4 ^ k * N ^ s) * k ^ k := by rw [mul_pow, four_pow_eq]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 : 2 ^ (k / 4) * 4 ^ k ≤ (2 * k * N ^ s) * 4 ^ k := by
        calc 2 ^ (k / 4) * 4 ^ k ≤ 5 ^ k := five_pow k
          _ ≤ 2 * k * 4 ^ k * N ^ s := h2
          _ = (2 * k * N ^ s) * 4 ^ k := by ring
      apply fin _ (Nat.le_of_mul_le_mul_right h3 (by positivity))
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
  · -- `N ≥ 3k`
    rcases lt_or_ge N (8 * k) with h8 | h8
    · have hL4 : L ≤ j + 4 := hLb _ (by
        have : 2 ^ (j + 4) = 16 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : 2 * (L * r) ≤ k := by
        have : (2 * (L * r)) ^ 2 ≤ k ^ 2 := by
          calc (2 * (L * r)) ^ 2 = 4 * L ^ 2 * r ^ 2 := by ring
            _ ≤ 4 * (j + 4) ^ 2 * (8 * k) := by gcongr; omega
            _ = 32 * (j + 4) ^ 2 * k := by ring
            _ ≤ 2 ^ j * k := Nat.mul_le_mul_right _ (poly2 j hj14)
            _ ≤ k * k := Nat.mul_le_mul_right _ hjk
            _ = k ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL114 : 114 * L ≤ k := by have := poly2 j hj14; nlinarith
      have h1 : 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by
        calc 2 ^ (k / 2) * 2 ^ k * 2 ^ k * k ^ k ≤ 3 ^ k * 2 ^ k * k ^ k := by
              gcongr; exact three_pow k
          _ = (6 * k) ^ k := by rw [mul_pow, show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]
          _ ≤ (2 * N) ^ k := Nat.pow_le_pow_left (by omega) k
          _ = 2 ^ k * N ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (2 * k * (2 * k) ^ k * N ^ s) := Nat.mul_le_mul_left _ hb
          _ = ((2 * k * N ^ s) * 2 ^ k * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    rcases lt_or_ge N (128 * k) with h128 | h128
    · have hL8 : L ≤ j + 8 := hLb _ (by
        have : 2 ^ (j + 8) = 256 * 2 ^ j := by ring
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega)
      have hLr : L * r ≤ 2 * k := by
        have : (L * r) ^ 2 ≤ (2 * k) ^ 2 := by
          calc (L * r) ^ 2 = L ^ 2 * r ^ 2 := by ring
            _ ≤ (j + 8) ^ 2 * (128 * k) := by gcongr; omega
            _ = 128 * (j + 8) ^ 2 * k := by ring
            _ ≤ 4 * 2 ^ j * k := Nat.mul_le_mul_right _ (poly3 j hj14)
            _ ≤ 4 * k * k := by gcongr
            _ = (2 * k) ^ 2 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL19 : 19 * L ≤ k := by have := poly3 j hj14; nlinarith
      have h1 : 4 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 4 ^ k * 2 ^ k * k ^ k = (8 * k) ^ k := by
              rw [mul_pow, show (8 : ℕ) = 4 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (2 * k) ≤ 2 * k * N ^ s := by rw [pow_mul]; norm_num; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega
    · have hL6 : L ≤ 3 * j + 6 := hLb _ (by
        have e1 : (2 * k) ^ 3 < (2 ^ (j + 2)) ^ 3 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
          omega
        have e2 : (2 ^ (j + 2)) ^ 3 = 2 ^ (3 * j + 6) := by rw [← pow_mul]; ring_nf
        have e3 : N ≤ N ^ 2 := by nlinarith
        omega)
      have hLr : L * r ≤ 15 * k := by
        have : (L * r) ^ 4 ≤ (15 * k) ^ 4 := by
          calc (L * r) ^ 4 = L ^ 4 * (r ^ 2) ^ 2 := by ring
            _ ≤ (3 * j + 6) ^ 4 * N ^ 2 := by gcongr
            _ ≤ (3 * j + 6) ^ 4 * (2 * k) ^ 3 := by gcongr
            _ = 8 * (3 * j + 6) ^ 4 * k ^ 3 := by ring
            _ ≤ 50625 * 2 ^ j * k ^ 3 := Nat.mul_le_mul_right _ (poly4 j hj14)
            _ ≤ 50625 * k * k ^ 3 := by gcongr
            _ = (15 * k) ^ 4 := by ring
        exact (Nat.pow_le_pow_iff_left (by norm_num)).1 this
      have hL38 : 38 * L ≤ k := by
        have h1 := poly1 j hj14
        have h2 : 114 * j + 228 ≤ 48 * (j + 3) ^ 2 := aux_lin j
        omega
      have h1 : 64 ^ k * 2 ^ k * k ^ k ≤ ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by
        calc 64 ^ k * 2 ^ k * k ^ k = (128 * k) ^ k := by
              rw [mul_pow, show (128 : ℕ) = 64 * 2 by norm_num, mul_pow]
          _ ≤ N ^ k := Nat.pow_le_pow_left h128 k
          _ ≤ 2 * k * (2 * k) ^ k * N ^ s := hb
          _ = ((2 * k * N ^ s) * 2 ^ k) * k ^ k := by rw [mul_pow]; ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hkk
      have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
      have h4 : 2 ^ (6 * k) ≤ 2 * k * N ^ s := by
        have e : (64 : ℕ) = 2 ^ 6 := by norm_num
        rw [e, ← pow_mul] at h3; exact h3
      apply fin _ h4
      generalize L * (s + 1) = A at hLs ⊢
      generalize L * r = B at hLs hLr
      omega

/-- Primes with gaps at most 34, from at most 68 up to `(128)^(3/2)`. -/
def band0 : List ℕ := [67, 101, 131, 163, 197, 229, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523, 557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013, 1039, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471]

/-- Primes with gaps at most 64, from at most 128 up to `(256)^(3/2)`. -/
def band1 : List ℕ := [127, 191, 251, 313, 373, 433, 491, 547, 607, 661, 719, 773, 829, 887, 947, 1009, 1069, 1129, 1193, 1249, 1307, 1367, 1429, 1493, 1553, 1613, 1669, 1733, 1789, 1847, 1907, 1951, 2011, 2069, 2131, 2179, 2243, 2297, 2357, 2417, 2477, 2539, 2593, 2657, 2719, 2777, 2837, 2897, 2957, 3019, 3083, 3137, 3191, 3253, 3313, 3373, 3433, 3491, 3547, 3607, 3671, 3733, 3797, 3853, 3917, 3967, 4027, 4091, 4153]

/-- Primes with gaps at most 128, from at most 256 up to `(512)^(3/2)`. -/
def band2 : List ℕ := [251, 379, 503, 631, 757, 883, 1009, 1129, 1249, 1373, 1499, 1627, 1753, 1879, 2003, 2131, 2251, 2377, 2503, 2621, 2749, 2861, 2971, 3089, 3217, 3343, 3469, 3593, 3719, 3847, 3967, 4093, 4219, 4339, 4463, 4591, 4703, 4831, 4957, 5081, 5209, 5333, 5449, 5573, 5701, 5827, 5953, 6079, 6203, 6329, 6451, 6577, 6703, 6829, 6949, 7069, 7193, 7321, 7433, 7561, 7687, 7793, 7919, 8039, 8167, 8293, 8419, 8543, 8669, 8783, 8893, 9013, 9137, 9257, 9377, 9497, 9623, 9749, 9871, 9973, 10099, 10223, 10343, 10463, 10589, 10711, 10837, 10957, 11083, 11197, 11321, 11447, 11551, 11677]

/-- Primes with gaps at most 256, from at most 512 up to `(1024)^(3/2)`. -/
def band3 : List ℕ := [509, 761, 1013, 1259, 1511, 1759, 2011, 2267, 2521, 2777, 3023, 3271, 3527, 3779, 4027, 4283, 4523, 4759, 5011, 5261, 5507, 5749, 5987, 6229, 6481, 6737, 6991, 7247, 7499, 7753, 8009, 8263, 8513, 8761, 9013, 9257, 9511, 9767, 10009, 10259, 10513, 10753, 11003, 11257, 11503, 11743, 11987, 12241, 12497, 12743, 12983, 13229, 13477, 13729, 13967, 14221, 14461, 14717, 14969, 15217, 15473, 15727, 15973, 16229, 16481, 16729, 16981, 17231, 17483, 17737, 17989, 18233, 18481, 18731, 18979, 19231, 19483, 19739, 19993, 20249, 20483, 20731, 20983, 21227, 21481, 21737, 21991, 22247, 22501, 22751, 23003, 23251, 23497, 23753, 24007, 24251, 24499, 24749, 24989, 25243, 25471, 25717, 25969, 26209, 26459, 26713, 26959, 27211, 27457, 27701, 27953, 28201, 28447, 28703, 28949, 29201, 29453, 29683, 29927, 30181, 30431, 30677, 30931, 31183, 31397, 31649, 31891, 32143, 32381, 32633, 32887]

/-- Primes with gaps at most 512, from at most 1024 up to `(2048)^(3/2)`. -/
def band4 : List ℕ := [1021, 1531, 2039, 2551, 3061, 3571, 4079, 4591, 5101, 5591, 6101, 6607, 7109, 7621, 8123, 8629, 9137, 9649, 10159, 10667, 11177, 11689, 12197, 12703, 13187, 13697, 14207, 14717, 15227, 15739, 16249, 16759, 17257, 17761, 18269, 18773, 19273, 19777, 20287, 20789, 21283, 21787, 22291, 22787, 23297, 23801, 24281, 24793, 25303, 25801, 26309, 26821, 27329, 27827, 28319, 28817, 29327, 29837, 30347, 30859, 31357, 31859, 32371, 32869, 33377, 33889, 34381, 34883, 35393, 35899, 36389, 36901, 37409, 37907, 38393, 38903, 39409, 39901, 40387, 40897, 41399, 41911, 42409, 42901, 43411, 43913, 44417, 44927, 45439, 45949, 46457, 46957, 47459, 47969, 48481, 48991, 49499, 49999, 50503, 51001, 51511, 52021, 52529, 53017, 53527, 54037, 54547, 55057, 55547, 56053, 56543, 57047, 57559, 58067, 58579, 59083, 59581, 60091, 60601, 61099, 61609, 62119, 62627, 63131, 63629, 64123, 64633, 65141, 65651, 66161, 66653, 67157, 67651, 68161, 68669, 69163, 69661, 70163, 70667, 71171, 71671, 72173, 72679, 73189, 73699, 74209, 74719, 75227, 75731, 76243, 76753, 77263, 77773, 78283, 78791, 79301, 79813, 80317, 80819, 81331, 81839, 82351, 82847, 83357, 83869, 84377, 84871, 85381, 85889, 86399, 86869, 87359, 87869, 88379, 88883, 89393, 89899, 90407, 90917, 91423, 91921, 92431, 92941]

/-- Primes with gaps at most 1024, from at most 2048 up to `(4096)^(3/2)`. -/
def band5 : List ℕ := [2039, 3061, 4079, 5101, 6121, 7129, 8147, 9161, 10181, 11197, 12211, 13229, 14251, 15271, 16273, 17293, 18313, 19333, 20357, 21379, 22397, 23417, 24439, 25463, 26479, 27487, 28499, 29501, 30517, 31541, 32563, 33587, 34607, 35617, 36637, 37657, 38677, 39679, 40699, 41719, 42743, 43759, 44777, 45779, 46771, 47791, 48809, 49831, 50849, 51871, 52889, 53899, 54919, 55933, 56957, 57977, 58997, 60017, 61031, 62053, 63073, 64091, 65111, 66109, 67129, 68147, 69163, 70183, 71191, 72211, 73189, 74209, 75227, 76249, 77269, 78283, 79301, 80317, 81331, 82351, 83357, 84377, 85381, 86399, 87421, 88427, 89449, 90473, 91493, 92507, 93529, 94547, 95569, 96589, 97613, 98627, 99643, 100649, 101663, 102679, 103703, 104723, 105733, 106753, 107777, 108799, 109819, 110821, 111833, 112843, 113843, 114859, 115883, 116903, 117917, 118931, 119953, 120977, 121997, 123017, 124021, 125029, 126047, 127051, 128053, 129061, 130079, 131101, 132113, 133121, 134129, 135151, 136163, 137183, 138197, 139201, 140221, 141241, 142237, 143261, 144271, 145289, 146309, 147331, 148339, 149351, 150373, 151397, 152419, 153443, 154459, 155473, 156493, 157513, 158537, 159553, 160553, 161573, 162593, 163613, 164627, 165617, 166631, 167641, 168643, 169667, 170689, 171713, 172721, 173743, 174767, 175783, 176807, 177823, 178831, 179849, 180871, 181891, 182899, 183919, 184913, 185923, 186947, 187963, 188983, 189997, 191021, 192043, 193057, 194071, 195089, 196111, 197123, 198139, 199153, 200177, 201193, 202201, 203221, 204233, 205253, 206273, 207293, 208309, 209333, 210347, 211369, 212383, 213407, 214399, 215417, 216431, 217439, 218461, 219467, 220471, 221489, 222511, 223529, 224527, 225529, 226553, 227569, 228593, 229613, 230611, 231631, 232643, 233663, 234683, 235699, 236723, 237737, 238759, 239783, 240797, 241817, 242819, 243839, 244861, 245881, 246899, 247913, 248909, 249923, 250919, 251941, 252949, 253969, 254993, 255989, 257003, 258023, 259033, 260047, 261071, 262079, 263101]

/-- Primes with gaps at most 2048, from at most 4096 up to `(8192)^(3/2)`. -/
def band6 : List ℕ := [4093, 6133, 8179, 10223, 12269, 14303, 16349, 18397, 20443, 22483, 24527, 26573, 28621, 30661, 32707, 34747, 36793, 38839, 40883, 42929, 44971, 47017, 49057, 51071, 53117, 55163, 57203, 59243, 61291, 63337, 65381, 67429, 69473, 71503, 73547, 75583, 77621, 79669, 81707, 83737, 85781, 87811, 89849, 91873, 93913, 95959, 97987, 100019, 102061, 104107, 106129, 108161, 110183, 112223, 114269, 116293, 118297, 120331, 122363, 124367, 126397, 128437, 130483, 132529, 134513, 136559, 138599, 140639, 142673, 144719, 146767, 148793, 150833, 152879, 154927, 156971, 159017, 161059, 163063, 165103, 167149, 169181, 171203, 173249, 175291, 177337, 179383, 181421, 183461, 185491, 187531, 189559, 191599, 193619, 195659, 197699, 199741, 201787, 203821, 205847, 207877, 209917, 211949, 213989, 216037, 218083, 220123, 222163, 224209, 226241, 228281, 230327, 232367, 234383, 236429, 238477, 240517, 242551, 244597, 246643, 248683, 250727, 252767, 254803, 256831, 258871, 260893, 262937, 264977, 267017, 269063, 271109, 273157, 275201, 277247, 279269, 281317, 283303, 285343, 287387, 289423, 291457, 293483, 295517, 297533, 299569, 301601, 303649, 305663, 307711, 309737, 311749, 313783, 315829, 317857, 319901, 321949, 323987, 326023, 328067, 330103, 332147, 334189, 336227, 338269, 340297, 342343, 344371, 346417, 348463, 350503, 352549, 354587, 356621, 358669, 360653, 362693, 364739, 366787, 368833, 370879, 372917, 374953, 376969, 379013, 381061, 383107, 385153, 387199, 389231, 391273, 393311, 395323, 397361, 399409, 401417, 403439, 405487, 407527, 409573, 411617, 413653, 415697, 417737, 419777, 421807, 423853, 425899, 427939, 429973, 432007, 434039, 436087, 438133, 440179, 442217, 444253, 446293, 448321, 450367, 452401, 454417, 456461, 458501, 460543, 462589, 464621, 466651, 468697, 470731, 472763, 474811, 476851, 478897, 480941, 482971, 484999, 487021, 489061, 491083, 493127, 495161, 497197, 499229, 501271, 503317, 505357, 507401, 509449, 511487, 513533, 515579, 517619, 519667, 521707, 523741, 525781, 527819, 529847, 531877, 533921, 535967, 538001, 540041, 542083, 544129, 546173, 548221, 550267, 552301, 554347, 556373, 558421, 560459, 562501, 564533, 566567, 568609, 570649, 572687, 574733, 576769, 578803, 580843, 582887, 584923, 586961, 588977, 591023, 593071, 595117, 597137, 599153, 601201, 603227, 605261, 607309, 609337, 611333, 613381, 615427, 617473, 619511, 621541, 623563, 625609, 627643, 629689, 631733, 633781, 635821, 637841, 639857, 641897, 643927, 645973, 648019, 650059, 652087, 654127, 656171, 658219, 660251, 662287, 664331, 666353, 668347, 670379, 672379, 674419, 676463, 678499, 680539, 682547, 684587, 686611, 688657, 690689, 692729, 694763, 696811, 698849, 700897, 702937, 704983, 707029, 709057, 711097, 713129, 715171, 717191, 719239, 721283, 723319, 725359, 727399, 729413, 731447, 733489, 735533, 737573, 739621, 741667]

/-- Primes with gaps at most 4096, from at most 8192 up to `(16384)^(3/2)`. -/
def band7 : List ℕ := [8191, 12281, 16369, 20443, 24533, 28627, 32719, 36809, 40903, 44987, 49081, 53173, 57269, 61363, 65449, 69539, 73613, 77699, 81773, 85853, 89939, 94033, 98129, 102217, 106307, 110359, 114451, 118543, 122611, 126703, 130787, 134873, 138967, 143063, 147151, 151247, 155333, 159421, 163517, 167611, 171707, 175783, 179849, 183943, 188029, 192121, 196201, 200297, 204377, 208469, 212561, 216653, 220747, 224831, 228923, 232987, 237073, 241169, 245261, 249341, 253433, 257519, 261601, 265621, 269713, 273803, 277897, 281993, 286073, 290161, 294251, 298343, 302429, 306517, 310591, 314651, 318743, 322807, 326903, 330997, 335089, 339173, 343267, 347359, 351437, 355529, 359621, 363691, 367781, 371873, 375967, 380059, 384151, 388237, 392333, 396427, 400523, 404597, 408691, 412771, 416851, 420941, 425027, 429119, 433207, 437293, 441361, 445453, 449549, 453643, 457739, 461819, 465901, 469993, 474077, 478171, 482263, 486349, 490421, 494497, 498583, 502669, 506743, 510827, 514903, 518989, 523049, 527143, 531239, 535333, 539401, 543497, 547583, 551671, 555767, 559859, 563947, 568033, 572107, 576203, 580291, 584387, 588481, 592577, 596671, 600751, 604837, 608903, 612977, 617059, 621143, 625237, 629311, 633407, 637499, 641581, 645661, 649751, 653831, 657911, 662003, 666091, 670177, 674273, 678367, 682463, 686551, 690629, 694721, 698779, 702869, 706961, 711049, 715123, 719203, 723293, 727369, 731447, 735533, 739621, 743711, 747781, 751871, 755959, 760043, 764131, 768221, 772313, 776401, 780469, 784561, 788651, 792731, 796819, 800909, 804997, 809093, 813167, 817237, 821333, 825421, 829511, 833597, 837679, 841751, 845833, 849923, 854017, 858113, 862207, 866293, 870367, 874459, 878551, 882631, 886667, 890761, 894811, 898897, 902987, 907073, 911167, 915259, 919351, 923441, 927533, 931621, 935717, 939793, 943871, 947963, 952057, 956147, 960229, 964309, 968389, 972481, 976571, 980641, 984733, 988829, 992923, 997019, 1001107, 1005203, 1009291, 1013377, 1017473, 1021561, 1025653, 1029731, 1033807, 1037903, 1041991, 1046081, 1050169, 1054259, 1058353, 1062443, 1066531, 1070621, 1074713, 1078807, 1082891, 1086937, 1091033, 1095119, 1099199, 1103293, 1107389, 1111457, 1115551, 1119623, 1123709, 1127803, 1131883, 1135969, 1139993, 1144081, 1148177, 1152233, 1156327, 1160413, 1164503, 1168553, 1172579, 1176673, 1180757, 1184839, 1188931, 1193021, 1197113, 1201201, 1205293, 1209379, 1213469, 1217561, 1221653, 1225729, 1229807, 1233899, 1237993, 1242089, 1246181, 1250273, 1254367, 1258457, 1262543, 1266631, 1270679, 1274773, 1278857, 1282951, 1287047, 1291139, 1295221, 1299317, 1303411, 1307507, 1311599, 1315673, 1319743, 1323799, 1327889, 1331969, 1336057, 1340153, 1344227, 1348313, 1352389, 1356473, 1360537, 1364633, 1368727, 1372799, 1376839, 1380931, 1385023, 1389107, 1393193, 1397287, 1401377, 1405451, 1409543, 1413623, 1417699, 1421779, 1425863, 1429951, 1434031, 1438123, 1442209, 1446301, 1450391, 1454477, 1458547, 1462631, 1466719, 1470797, 1474877, 1478963, 1483049, 1487131, 1491227, 1495321, 1499413, 1503503, 1507591, 1511687, 1515757, 1519831, 1523917, 1528013, 1532107, 1536191, 1540249, 1544341, 1548433, 1552517, 1556609, 1560683, 1564777, 1568873, 1572929, 1577021, 1581113, 1585201, 1589297, 1593379, 1597469, 1601563, 1605631, 1609717, 1613813, 1617893, 1621979, 1626073, 1630169, 1634257, 1638353, 1642447, 1646543, 1650637, 1654733, 1658827, 1662901, 1666991, 1671077, 1675139, 1679233, 1683317, 1687393, 1691479, 1695559, 1699651, 1703731, 1707791, 1711859, 1715927, 1720003, 1724083, 1728179, 1732273, 1736369, 1740461, 1744549, 1748639, 1752721, 1756817, 1760897, 1764979, 1769069, 1773157, 1777247, 1781341, 1785431, 1789519, 1793611, 1797673, 1801769, 1805863, 1809953, 1814047, 1818109, 1822189, 1826281, 1830349, 1834439, 1838531, 1842619, 1846711, 1850803, 1854899, 1858973, 1863067, 1867157, 1871249, 1875337, 1879429, 1883513, 1887607, 1891679, 1895767, 1899847, 1903931, 1908013, 1912093, 1916183, 1920271, 1924343, 1928419, 1932503, 1936579, 1940663, 1944737, 1948801, 1952893, 1956979, 1961059, 1965133, 1969223, 1973317, 1977407, 1981493, 1985587, 1989683, 1993763, 1997851, 2001919, 2006009, 2010103, 2014193, 2018287, 2022359, 2026447, 2030533, 2034619, 2038703, 2042797, 2046893, 2050987, 2055071, 2059157, 2063251, 2067337, 2071429, 2075483, 2079577, 2083643, 2087717, 2091809, 2095867, 2099963]

/-- Primes with gaps at most 8192, from at most 16384 up to `(32768)^(3/2)`. -/
def band8 : List ℕ := [16381, 24571, 32749, 40939, 49123, 57301, 65479, 73651, 81839, 90031, 98221, 106411, 114601, 122789, 130981, 139169, 147353, 155539, 163729, 171917, 180097, 188281, 196459, 204641, 212827, 220973, 229157, 237343, 245533, 253717, 261887, 270073, 278261, 286453, 294641, 302833, 311021, 319211, 327401, 335591, 343771, 351959, 360091, 368279, 376471, 384641, 392831, 401017, 409187, 417379, 425563, 433747, 441937, 450127, 458317, 466483, 474671, 482863, 491041, 499229, 507421, 515611, 523801, 531989, 540181, 548371, 556559, 564713, 572903, 581089, 589273, 597451, 605641, 613829, 622019, 630197, 638371, 646549, 654739, 662917, 671093, 679279, 687461, 695641, 703819, 712007, 720197, 728383, 736511, 744701, 752891, 761069, 769261, 777451, 785641, 793813, 801989, 810151, 818341, 826499, 834671, 842857, 851041, 859223, 867413, 875593, 883783, 891967, 900157, 908321, 916511, 924697, 932887, 941041, 949213, 957403, 965567, 973759, 981949, 990137, 998329, 1006513, 1014697, 1022881, 1031057, 1039249, 1047419, 1055611, 1063781, 1071943, 1080119, 1088309, 1096499, 1104683, 1112857, 1121047, 1129229, 1137407, 1145593, 1153777, 1161949, 1170139, 1178297, 1186489, 1194679, 1202867, 1211059, 1219241, 1227431, 1235593, 1243783, 1251961, 1260143, 1268327, 1276511, 1284691, 1292857, 1301033, 1309219, 1317409, 1325581, 1333751, 1341931, 1350119, 1358309, 1366493, 1374683, 1382861, 1391051, 1399231, 1407409, 1415591, 1423781, 1431967, 1440119, 1448309, 1456501, 1464689, 1472869, 1481047, 1489231, 1497421, 1505611, 1513777, 1521937, 1530107, 1538293, 1546477, 1554659, 1562833, 1571023, 1579187, 1587361, 1595527, 1603711, 1611901, 1620071, 1628261, 1636423, 1644611, 1652801, 1660963, 1669147, 1677337, 1685527, 1693711, 1701901, 1710091, 1718281, 1726471, 1734647, 1742809, 1750999, 1759181, 1767373, 1775563, 1783751, 1791943, 1800121, 1808309, 1816489, 1824679, 1832863, 1841039, 1849231, 1857407, 1865587, 1873771, 1881961, 1890149, 1898317, 1906481, 1914673, 1922863, 1931053, 1939243, 1947431, 1955609, 1963799, 1971967, 1980113, 1988299, 1996487, 2004679, 2012849, 2021029, 2029207, 2037391, 2045569, 2053757, 2061923, 2070091, 2078243, 2086433, 2094623, 2102809, 2110981, 2119171, 2127347, 2135537, 2143711, 2151899, 2160061, 2168239, 2176423, 2184583, 2192761, 2200949, 2209117, 2217301, 2225491, 2233657, 2241809, 2249987, 2258177, 2266343, 2274523, 2282711, 2290901, 2299093, 2307281, 2315471, 2323631, 2331781, 2339969, 2348161, 2356351, 2364521, 2372687, 2380877, 2389067, 2397259, 2405443, 2413613, 2421791, 2429983, 2438173, 2446363, 2454539, 2462731, 2470903, 2479069, 2487259, 2495443, 2503597, 2511779, 2519969, 2528161, 2536343, 2544523, 2552713, 2560891, 2569079, 2577241, 2585417, 2593609, 2601787, 2609963, 2618117, 2626307, 2634493, 2642639, 2650829, 2659001, 2667193, 2675369, 2683561, 2691743, 2699911, 2708099, 2716289, 2724481, 2732671, 2740853, 2749031, 2757221, 2765387, 2773579, 2781749, 2789939, 2798129, 2806291, 2814481, 2822669, 2830859, 2839049, 2847227, 2855399, 2863591, 2871767, 2879927, 2888117, 2896297, 2904487, 2912659, 2920837, 2929009, 2937173, 2945359, 2953537, 2961727, 2969903, 2978089, 2986259, 2994449, 3002641, 3010831, 3019019, 3027187, 3035371, 3043559, 3051751, 3059921, 3068111, 3076289, 3084481, 3092669, 3100861, 3109031, 3117223, 3125387, 3133547, 3141713, 3149903, 3158087, 3166279, 3174467, 3182659, 3190829, 3199013, 3207199, 3215383, 3223567, 3231757, 3239947, 3248137, 3256327, 3264491, 3272681, 3280867, 3289043, 3297209, 3305389, 3313577, 3321763, 3329939, 3338131, 3346309, 3354493, 3362683, 3370849, 3379037, 3387203, 3395369, 3403559, 3411743, 3419921, 3428099, 3436291, 3444481, 3452671, 3460819, 3468991, 3477161, 3485353, 3493541, 3501733, 3509917, 3518101, 3526283, 3534473, 3542657, 3550843, 3559019, 3567211, 3575371, 3583543, 3591733, 3599899, 3608071, 3616259, 3624443, 3632633, 3640823, 3649003, 3657187, 3665377, 3673529, 3681719, 3689911, 3698099, 3706259, 3714439, 3722629, 3730817, 3739009, 3747197, 3755387, 3763567, 3771751, 3779929, 3788117, 3796307, 3804491, 3812663, 3820853, 3828973, 3837151, 3845341, 3853529, 3861721, 3869881, 3878051, 3886237, 3894419, 3902609, 3910787, 3918949, 3927139, 3935311, 3943481, 3951611, 3959803, 3967993, 3976183, 3984347, 3992533, 4000723, 4008887, 4017067, 4025249, 4033423, 4041601, 4049789, 4057969, 4066151, 4074319, 4082489, 4090679, 4098869, 4107029, 4115213, 4123387, 4131577, 4139767, 4147943, 4156093, 4164271, 4172431, 4180621, 4188803, 4196993, 4205183, 4213369, 4221551, 4229741, 4237927, 4246111, 4254277, 4262459, 4270639, 4278829, 4286987, 4295177, 4303361, 4311551, 4319743, 4327913, 4336103, 4344283, 4352473, 4360663, 4368823, 4377001, 4385159, 4393321, 4401497, 4409687, 4417813, 4425997, 4434181, 4442363, 4450553, 4458739, 4466923, 4475083, 4483273, 4491439, 4499623, 4507799, 4515943, 4524097, 4532267, 4540439, 4548631, 4556813, 4565003, 4573183, 4581331, 4589521, 4597709, 4605901, 4614067, 4622257, 4630447, 4638631, 4646821, 4655009, 4663201, 4671389, 4679581, 4687769, 4695953, 4704127, 4712317, 4720501, 4728677, 4736861, 4745051, 4753219, 4761403, 4769593, 4777781, 4785961, 4794151, 4802339, 4810517, 4818691, 4826867, 4835057, 4843247, 4851397, 4859581, 4867771, 4875943, 4884127, 4892309, 4900501, 4908691, 4916869, 4925029, 4933207, 4941383, 4949551, 4957739, 4965923, 4974097, 4982273, 4990463, 4998647, 5006839, 5014979, 5023169, 5031361, 5039549, 5047739, 5055923, 5064091, 5072269, 5080451, 5088631, 5096813, 5104993, 5113169, 5121359, 5129489, 5137681, 5145871, 5154049, 5162233, 5170411, 5178599, 5186777, 5194967, 5203157, 5211347, 5219537, 5227727, 5235917, 5244103, 5252281, 5260469, 5268647, 5276833, 5284999, 5293181, 5301367, 5309539, 5317703, 5325869, 5334047, 5342237, 5350417, 5358607, 5366791, 5374973, 5383159, 5391349, 5399531, 5407693, 5415881, 5424053, 5432239, 5440427, 5448617, 5456807, 5464981, 5473147, 5481323, 5489513, 5497697, 5505889, 5514079, 5522261, 5530439, 5538581, 5546771, 5554951, 5563127, 5571283, 5579461, 5587627, 5595817, 5604007, 5612179, 5620369, 5628533, 5636693, 5644861, 5653049, 5661217, 5669387, 5677571, 5685763, 5693921, 5702063, 5710223, 5718413, 5726587, 5734747, 5742937, 5751113, 5759267, 5767453, 5775617, 5783807, 5791993, 5800159, 5808349, 5816521, 5824703, 5832847, 5841029, 5849203, 5857381, 5865571, 5873761, 5881919, 5890111, 5898293, 5906449, 5914627, 5922811, 5930963, 5939149]

def bnd : List ℕ := [0, 3, 9, 49, 20, 62, 36, 87, 57, 46, 40, 66, 58, 91, 79, 71, 66, 93, 86, 119, 109, 101, 95, 125, 117, 111, 107, 103, 99, 123, 119, 146, 140, 136]
def lpf : List ℕ := [2, 2, 2, 3, 2, 5, 3, 7, 2, 3, 5, 11, 3, 13, 7, 5, 2, 17, 3, 19, 5, 7, 11, 23, 3, 5, 13, 3, 7, 29, 5, 31, 2, 11, 17, 7, 3, 37, 19, 13, 5, 41, 7, 43, 11, 5, 23, 47, 3, 7, 5, 17, 13, 53, 3, 11, 7, 19, 29, 59, 5, 61, 31, 7, 2, 13, 11, 67, 17, 23, 7, 71, 3, 73, 37, 5, 19, 11, 13, 79, 5, 3, 41, 83, 7, 17, 43, 29, 11, 89, 5, 13, 23, 31, 47, 19, 3, 97, 7, 11, 5, 101, 17, 103, 13, 7, 53, 107, 3, 109, 11, 37, 7, 113, 19, 23, 29, 13, 59, 17, 5, 11, 61, 41, 31, 5, 7, 127, 2, 43, 13, 131, 11, 19, 67, 5, 17, 137, 23, 139, 7, 47, 71, 13, 3, 29, 73]
def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

/-! ## Step 5: the finite residue -/

lemma prime_dvd_choose_of_dvd_term {p N k i : ℕ} (hp : p.Prime) (hkp : k < p) (hi : i < k)
    (hd : p ∣ N - i) : p ∣ N.choose k := by
  have h1 : p ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_trans hd (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
  · exact absurd ((Nat.Prime.dvd_factorial hp).1 h) (by omega)
  · exact h

/-- Boolean check that consecutive entries of a list differ by at most `g`. -/
def chainOK (g : ℕ) : List ℕ → Bool
  | a :: b :: rest => decide (b ≤ a + g) && chainOK g (b :: rest)
  | _ => true

/-- The last entry of a list (`0` for the empty list). -/
def lastD : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: rest => lastD (b :: rest)

lemma window_ok (g N : ℕ) (hg : 0 < g) :
    ∀ (rest : List ℕ) (a : ℕ), chainOK g (a :: rest) = true → a ≤ N →
      N ≤ lastD (a :: rest) → ∃ p ∈ a :: rest, p ≤ N ∧ N < p + g
  | [], a, _, h1, h2 => ⟨a, List.mem_cons_self, h1, by simp only [lastD] at h2; omega⟩
  | b :: rest, a, hc, h1, h2 => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hN : N < b
    · exact ⟨a, List.mem_cons_self, h1, by omega⟩
    · obtain ⟨p, hp, h⟩ := window_ok g N hg rest b hc.2 (by omega)
        (by simp only [lastD] at h2; exact h2)
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

lemma band_ok (L : List ℕ) (lo hi : ℕ) (hlo : 0 < lo) (hpr : ∀ p ∈ L, p.Prime)
    (hch : chainOK lo L = true) (ha2 : L.headD 0 ≤ 2 * lo) (hb2 : (2 * hi) ^ 3 ≤ lastD L ^ 2)
    {N k : ℕ} (hk1 : lo ≤ k) (hk2 : k < hi)
    (h2k : 2 * k ≤ N) (hsm : N ^ 2 < (2 * k) ^ 3) : ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  have hNb : N ≤ lastD L := by
    have h3 : (2 * k) ^ 3 ≤ (2 * hi) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have : N ^ 2 < lastD L ^ 2 := by omega
    exact ((Nat.pow_lt_pow_iff_left (by norm_num)).1 this).le
  cases L with
  | nil =>
    simp only [lastD] at hb2
    have : 0 < (2 * hi) ^ 3 := pow_pos (by omega) 3
    omega
  | cons a rest =>
    simp only [List.headD_cons] at ha2
    obtain ⟨p, hpL, hpN, hNp⟩ := window_ok lo N hlo rest a hch (by omega) hNb
    refine ⟨p, hpr p hpL, by omega, ?_⟩
    exact prime_dvd_choose_of_dvd_term (i := N - p) (hpr p hpL) (by omega) (by omega)
      (by rw [show N - (N - p) = p by omega])

set_option maxRecDepth 100000 in
lemma band0_prime : ∀ p ∈ band0, p.Prime := by
  simp only [band0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band0_chain : chainOK 34 band0 = true := by decide

set_option maxRecDepth 100000 in
lemma band0_ends : band0.headD 0 ≤ 2 * 34 ∧ (2 * 64) ^ 3 ≤ lastD band0 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band1_prime : ∀ p ∈ band1, p.Prime := by
  simp only [band1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band1_chain : chainOK 64 band1 = true := by decide

set_option maxRecDepth 100000 in
lemma band1_ends : band1.headD 0 ≤ 2 * 64 ∧ (2 * 128) ^ 3 ≤ lastD band1 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band2_prime : ∀ p ∈ band2, p.Prime := by
  simp only [band2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band2_chain : chainOK 128 band2 = true := by decide

set_option maxRecDepth 100000 in
lemma band2_ends : band2.headD 0 ≤ 2 * 128 ∧ (2 * 256) ^ 3 ≤ lastD band2 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band3_prime : ∀ p ∈ band3, p.Prime := by
  simp only [band3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band3_chain : chainOK 256 band3 = true := by decide

set_option maxRecDepth 100000 in
lemma band3_ends : band3.headD 0 ≤ 2 * 256 ∧ (2 * 512) ^ 3 ≤ lastD band3 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band4_prime : ∀ p ∈ band4, p.Prime := by
  simp only [band4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band4_chain : chainOK 512 band4 = true := by decide

set_option maxRecDepth 100000 in
lemma band4_ends : band4.headD 0 ≤ 2 * 512 ∧ (2 * 1024) ^ 3 ≤ lastD band4 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band5_prime : ∀ p ∈ band5, p.Prime := by
  simp only [band5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band5_chain : chainOK 1024 band5 = true := by decide

set_option maxRecDepth 100000 in
lemma band5_ends : band5.headD 0 ≤ 2 * 1024 ∧ (2 * 2048) ^ 3 ≤ lastD band5 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band6_prime : ∀ p ∈ band6, p.Prime := by
  simp only [band6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band6_chain : chainOK 2048 band6 = true := by decide

set_option maxRecDepth 100000 in
lemma band6_ends : band6.headD 0 ≤ 2 * 2048 ∧ (2 * 4096) ^ 3 ≤ lastD band6 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band7_prime : ∀ p ∈ band7, p.Prime := by
  simp only [band7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band7_chain : chainOK 4096 band7 = true := by decide

set_option maxRecDepth 100000 in
lemma band7_ends : band7.headD 0 ≤ 2 * 4096 ∧ (2 * 8192) ^ 3 ≤ lastD band7 ^ 2 := by decide

set_option maxRecDepth 100000 in
lemma band8_prime : ∀ p ∈ band8, p.Prime := by
  simp only [band8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num

set_option maxRecDepth 100000 in
lemma band8_chain : chainOK 8192 band8 = true := by decide

set_option maxRecDepth 100000 in
lemma band8_ends : band8.headD 0 ≤ 2 * 8192 ∧ (2 * 16384) ^ 3 ≤ lastD band8 ^ 2 := by decide

lemma small_bound {N k B : ℕ} (hB : 2 ^ k * k ! < B ^ (k - pc k)) (hpk : pc k ≤ k)
    (hBN : B ≤ N) (hc : N ^ k ≤ 2 ^ k * k ! * N ^ pc k) (hN : 0 < N) : False := by
  have h1 : N ^ k = N ^ (k - pc k) * N ^ pc k := by rw [← pow_add, Nat.sub_add_cancel hpk]
  have h2 : B ^ (k - pc k) ≤ N ^ (k - pc k) := Nat.pow_le_pow_left hBN _
  have h3 : 2 ^ k * k ! * N ^ pc k < B ^ (k - pc k) * N ^ pc k :=
    Nat.mul_lt_mul_of_pos_right hB (by positivity)
  have h4 : B ^ (k - pc k) * N ^ pc k ≤ N ^ k := by rw [h1]; exact Nat.mul_le_mul_right _ h2
  omega

set_option maxRecDepth 100000 in
lemma small_table : ∀ k < 34, 1 ≤ k → pc k ≤ k ∧ 2 ^ k * k ! < (bnd.getD k 0) ^ (k - pc k) := by
  decide

set_option maxRecDepth 100000 in
lemma small_witness : ∀ k < 34, ∀ N < 147, 1 ≤ k → 2 * k ≤ N → N < bnd.getD k 0 →
    ∃ i < k, k < lpf.getD (N - i) 0 := by
  decide

set_option maxRecDepth 100000 in
lemma lpf_mem : ∀ j < 147, 2 ≤ j → lpf.getD j 0 ∈ smallPrimes ∧ lpf.getD j 0 ∣ j := by
  decide

lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

lemma bnd_le (k : ℕ) (hk : k < 34) (hk1 : 1 ≤ k) : bnd.getD k 0 ≤ 147 := by
  interval_cases k <;> decide

/-- **Sylvester–Schur** in binomial form. -/
theorem sylvester (k N : ℕ) (hk : 0 < k) (h2k : 2 * k ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hcon
  have H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h
    exact hcon ⟨p, hp, by omega, hd⟩
  rcases lt_or_ge k 34 with hk34 | hk34
  · obtain ⟨hpk, hB⟩ := small_table k hk34 hk
    rcases lt_or_ge N (bnd.getD k 0) with hNB | hNB
    · have h147 := bnd_le k hk34 hk
      obtain ⟨i, hi, hki⟩ := small_witness k hk34 N (by omega) hk h2k hNB
      obtain ⟨hmem, hdvd⟩ := lpf_mem (N - i) (by omega) (by omega)
      have hq := smallPrimes_prime _ hmem
      exact hcon ⟨_, hq, hki, prime_dvd_choose_of_dvd_term hq hki hi hdvd⟩
    · exact small_bound hB hpk hNB (counting_bound h2k (by omega) H) (by omega)
  · have hsm := not_large_region hk34 h2k H
    rcases lt_or_ge k 16384 with hkb | hkb
    · apply hcon

      rcases lt_or_ge k 64 with h0 | h0
      · exact band_ok band0 34 64 (by norm_num) band0_prime band0_chain band0_ends.1
          band0_ends.2 (by omega) h0 h2k hsm
      rcases lt_or_ge k 128 with h1 | h1
      · exact band_ok band1 64 128 (by norm_num) band1_prime band1_chain band1_ends.1
          band1_ends.2 (by omega) h1 h2k hsm
      rcases lt_or_ge k 256 with h2 | h2
      · exact band_ok band2 128 256 (by norm_num) band2_prime band2_chain band2_ends.1
          band2_ends.2 (by omega) h2 h2k hsm
      rcases lt_or_ge k 512 with h3 | h3
      · exact band_ok band3 256 512 (by norm_num) band3_prime band3_chain band3_ends.1
          band3_ends.2 (by omega) h3 h2k hsm
      rcases lt_or_ge k 1024 with h4 | h4
      · exact band_ok band4 512 1024 (by norm_num) band4_prime band4_chain band4_ends.1
          band4_ends.2 (by omega) h4 h2k hsm
      rcases lt_or_ge k 2048 with h5 | h5
      · exact band_ok band5 1024 2048 (by norm_num) band5_prime band5_chain band5_ends.1
          band5_ends.2 (by omega) h5 h2k hsm
      rcases lt_or_ge k 4096 with h6 | h6
      · exact band_ok band6 2048 4096 (by norm_num) band6_prime band6_chain band6_ends.1
          band6_ends.2 (by omega) h6 h2k hsm
      rcases lt_or_ge k 8192 with h7 | h7
      · exact band_ok band7 4096 8192 (by norm_num) band7_prime band7_chain band7_ends.1
          band7_ends.2 (by omega) h7 h2k hsm
      exact band_ok band8 8192 16384 (by norm_num) band8_prime band8_chain band8_ends.1
        band8_ends.2 (by omega) hkb h2k hsm
    · exact middle_region (by norm_num; omega) h2k hsm H

end HarmonicIntervals.SylvesterSchurPrior
end PartSylvesterPrior

section PartIntervalMatchingPrior
/-! The short-lower length bound, Bertrand argument, and prime-partner
lemmas below are from @MBimrose's Erdos288 R5 (Left to Solve PR #133603).
The harmonic-sum infrastructure is credited there to @ppleskov and collaborators. -/
namespace Erdos288

lemma H_pos_nl2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

/-- `H a b ≤ (b + 1 - a) / a` for `a ≥ 1`: each term is at most `1/a`. -/
lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0:ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
    intro x hx
    have hx1 : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast hx1)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
          rw [Nat.card_Icc, div_eq_mul_inv]

/-- `short_lower_len_third`: `S a b c d N → b - a ≤ d - c → b ≤ 3 * (d - c + 1)`. -/
theorem short_lower_len_third :
    ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ 3 * (d - c + 1) := by
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  by_contra hcon
  have hbN : 3 * (d - c + 1) < b := Nat.lt_of_not_le hcon
  have hc1 : 1 ≤ c := by omega
  have hLpos : 0 < d - c + 1 := by omega
  -- the lower block has length at most `L`
  have hell : b - a + 1 ≤ d - c + 1 := by omega
  -- numeric consequences of the assumed `3*L < b`
  have hb : 3 * (d - c + 1) + 1 ≤ b := by omega
  clear hbN
  have ha2 : 2 * (d - c + 1) + 2 ≤ a := by
    have hs : b - (b - a) = a := Nat.sub_sub_self hab
    have h1 : 3 * (d - c + 1) + 1 - (b - a) ≤ b - (b - a) :=
      Nat.sub_le_sub_right hb (b - a)
    omega
  have hc2 : 3 * (d - c + 1) + 2 ≤ c := by omega
  -- rational bounds
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc1
  have hstart : (b - a + 1 : ℕ) = b + 1 - a := by omega
  have hend : (d - c + 1 : ℕ) = d + 1 - c := by omega
  have hUpper : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 2 := by
    have hle := H_le_card_div a b ha
    have hstep : ((b + 1 - a : ℕ) : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) := by
      have : b + 1 - a = b - a + 1 := by omega
      rw [this]
      exact_mod_cast hell
    have hdiv : ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) :=
      div_le_div_of_nonneg_right hstep (le_of_lt ha0)
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) ≤ (1 : ℚ) / 2 := by
      rw [div_le_iff₀ ha0]
      have ha2' : 2 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    linarith
  have hUpper2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 3 := by
    have hle := H_le_card_div c d hc1
    have hstep : ((d + 1 - c : ℕ) : ℚ) = ((d - c + 1 : ℕ) : ℚ) := by
      have : d + 1 - c = d - c + 1 := by omega
      rw [this]
    rw [hstep] at hle
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (c : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ hc0]
      have hc2' : 3 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      linarith
    linarith
  -- `N` is a positive integer
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [← hsum]
    have hp1 := H_pos_nl2 a b ha hab
    have hp2 := H_pos_nl2 c d hc1 hcd
    linarith
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hne : N ≠ 0 := by
      intro h0
      rw [h0] at hNpos
      norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hNsmall : (N : ℚ) ≤ 5 / 6 := by
    rw [← hsum]
    linarith
  linarith

namespace NL5

open Finset

/-`p`-integrality via the reduced denominator (`¬ p ∣ q.den`) -/

lemma PI_add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q + r).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd q r)) with h1 | h1
  exacts [hq h1, hr h1]

lemma PI_neg {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by
  rwa [Rat.neg_den]

lemma PI_sub {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q - r).den := by
  rw [sub_eq_add_neg]; exact PI_add hp hq (PI_neg hr)

lemma PI_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ ((n : ℚ)).den := by
  rw [Rat.den_natCast]; exact hp.not_dvd_one

lemma PI_inv {p : ℕ} (hp : p.Prime) {z : ℕ} (hz : ¬ p ∣ z) : ¬ p ∣ (((z : ℚ)⁻¹)).den := by
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.not_dvd_one
  · exact hz

lemma PI_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ z ∈ s, ¬ p ∣ z) :
    ¬ p ∣ (∑ z ∈ s, (z : ℚ)⁻¹).den := by
  induction s using Finset.induction_on with
  | empty => simpa using PI_nat hp 0
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    exact PI_add hp (PI_inv hp (hs z (mem_insert_self z s)))
      (ih fun w hw => hs w (mem_insert_of_mem hw))

lemma H_split {lo hi y : ℕ} (hy : y ∈ Icc lo hi) :
    (∑ x ∈ Finset.Icc lo hi, ((x : ℕ) : ℚ)⁻¹)
      = (y : ℚ)⁻¹ + ∑ z ∈ (Icc lo hi).erase y, (z : ℚ)⁻¹ := by
  exact (Finset.add_sum_erase _ _ hy).symm

/-- **Matching lemma.** If `y` is the only multiple of the prime `p` in the upper block and
`p` has at most one multiple in the lower block, then the lower block contains a multiple
`x` of `p` and `p² ∣ x + y`. -/
theorem matching {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
    (hy : y ∈ Icc c d) (hpy : p ∣ y) (huy : ∀ z ∈ Icc c d, p ∣ z → z = y)
    (hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂) :
    ∃ x ∈ Icc a b, p ∣ x ∧ p ^ 2 ∣ x + y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  rw [H_split hy] at hsum
  by_cases hx : ∃ x ∈ Icc a b, p ∣ x
  · obtain ⟨x, hx, hpx⟩ := hx
    refine ⟨x, hx, hpx, ?_⟩
    have hx0 : 0 < x := by rw [mem_Icc] at hx; omega
    have hA : ¬ p ∣ (∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹).den := by
      apply PI_sum hp
      intro z hz hpz
      exact (Finset.ne_of_mem_erase hz) (hux z (Finset.mem_of_mem_erase hz) x hx hpz hpx)
    rw [H_split hx] at hsum
    set q : ℚ := (x : ℚ)⁻¹ + (y : ℚ)⁻¹ with hq
    have hqPI : ¬ p ∣ q.den := by
      have : q = (N : ℚ) - ∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by rw [hq]; linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hqxy : q * ((x : ℚ) * y) = (x : ℚ) + y := by
      rw [hq]; field_simp; ring
    have hint : (q.num : ℤ) * ((x * y : ℕ) : ℤ) = ((x + y : ℕ) : ℤ) * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have h2 : ((q.num : ℤ) : ℚ) * ((x * y : ℕ) : ℚ) = ((x + y : ℕ) : ℚ) * (q.den : ℚ) := by
        rw [h1]; push_cast; rw [mul_right_comm, hqxy]
      exact_mod_cast h2
    have hpxy : p ^ 2 ∣ x * y := by rw [pow_two]; exact Nat.mul_dvd_mul hpx hpy
    have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (((x + y) * q.den : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← hint]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpxy) _
    have hN : p ^ 2 ∣ (x + y) * q.den := Int.natCast_dvd_natCast.mp hZ
    have hcop : Nat.Coprime (p ^ 2) q.den :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hqPI)
    exact hcop.dvd_of_dvd_mul_right hN
  · push Not at hx
    have hA : ¬ p ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ (((y : ℚ)⁻¹)).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    exfalso
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy

/-- Two multiples of `p` in a block of length `< p` coincide. -/
lemma uniq_of_short {lo hi p u v : ℕ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hshort : hi - lo < p) (hdu : p ∣ u) (hdv : p ∣ v) : u = v := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdv hdu) (by omega)
    omega
  · have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdu hdv) (by omega)
    omega

/-- **Bertrand step.** In any solution the upper block is shorter than its start: `d-c+1 < c`. -/
lemma upper_start {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) : d - c + 1 < c := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have hpy : p ∈ Icc c d := mem_Icc.mpr ⟨by omega, by omega⟩
  have huy : ∀ z ∈ Icc c d, p ∣ z → z = p := by
    intro z hz hpz
    rw [mem_Icc] at hz
    obtain ⟨m, rfl⟩ := hpz
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
      omega
  have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ _ hp1 _
    rw [mem_Icc] at hx₁
    have := Nat.le_of_dvd (by omega) hp1
    omega
  obtain ⟨x, hx, hpx, -⟩ := matching hS' hp hpy dvd_rfl huy hux
  rw [mem_Icc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

lemma prime_dvd_block {d L q : ℕ} (hq : q.Prime) (hLd : L ≤ d) (h : q ∣ d.descFactorial L) :
    ∃ y ∈ Icc (d + 1 - L) d, q ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  rw [mem_range] at hi
  exact ⟨d - i, mem_Icc.mpr ⟨by omega, by omega⟩, hqi⟩

/-- If `y` is the only multiple of `q` among `d+1-L, …, d` and `q² ∣ d(d-1)…(d-L+1)`,
then `q² ∣ y`. -/
lemma sq_dvd_term {d L q y : ℕ} (hq : q.Prime) (hLd : L ≤ d) (hy : y ∈ Icc (d + 1 - L) d)
    (huy : ∀ z ∈ Icc (d + 1 - L) d, q ∣ z → z = y) (h : q ^ 2 ∣ d.descFactorial L) :
    q ^ 2 ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  have hy' := mem_Icc.mp hy
  have hi0 : d - y ∈ range L := by rw [mem_range]; omega
  rw [← Finset.mul_prod_erase _ _ hi0] at h
  have hdy : d - (d - y) = y := by omega
  rw [hdy] at h
  refine (Nat.Coprime.pow_left 2 ?_).dvd_of_dvd_mul_right h
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqi
  have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hne := Finset.ne_of_mem_erase hi
  have := huy (d - i) (mem_Icc.mpr ⟨by omega, by omega⟩) hqi
  omega

/-- **Size bound.** If every prime `q > L` dividing `C = d.choose L` satisfies `q ≤ B` and
`q² ∤ C`, then `C ≤ d^π(L) · 4^B`. -/
lemma choose_le {d L B : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ B ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * 4 ^ B := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q
      _ ≤ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            have hqp := Nat.prime_of_mem_primeFactors hq.1
            have hqd := Nat.dvd_of_mem_primeFactors hq.1
            exact ⟨Finset.mem_range.mpr (by
              have := (hrough q hqp (by omega) hqd).1; omega), hqp⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_lt.le
      _ = primorial B := rfl
      _ ≤ 4 ^ B := primorial_le_four_pow B


end NL5
end Erdos288
end PartIntervalMatchingPrior

section PartQuartile
/-! A sharper bound for the large prime factors of a binomial coefficient.
The factorization split follows @MBimrose's Erdos288.R5. -/
namespace HarmonicIntervals
open Finset

set_option maxRecDepth 100000 in
theorem quarter_primes {L : ℕ} (large : 4096 ≤ L) :
    4*((range (L+1)).filter Nat.Prime).card ≤ L := by
  rw [← Nat.count_eq_card_filter_range]
  have h := Nat.primeCounting'_add_le (a:=210) (k:=211) (by decide) (by decide) (L-210)
  have p : Nat.primeCounting' 211 = 46 := by decide +kernel
  have t : Nat.totient 210 = 48 := by decide +kernel
  rw [p,t,show 211+(L-210)=L+1 by omega] at h
  change Nat.count Nat.Prime (L+1) ≤ _ at h
  omega

/-- The two binomial coefficients together contain every prime in (L,3L]. -/
theorem medium_prime_dvd {L q : ℕ} (prime : q.Prime) (lo : L<q) (hi : q≤3*L) :
    q ∣ (3*L).choose L * (2*L).choose L := by
  have no : ¬q ∣ L.factorial := fun dv => (not_le.mpr lo) (prime.dvd_factorial.mp dv)
  have t := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 3*L)
  have u := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 2*L)
  rw [show 3*L-L=2*L by omega] at t
  rw [show 2*L-L=L by omega] at u
  have eq : ((3*L).choose L * (2*L).choose L)*L.factorial^3=(3*L).factorial := by
    rw [← t,← u]; ring
  have dv := Nat.dvd_factorial prime.pos hi
  rw [← eq] at dv
  exact (prime.dvd_mul.mp dv).resolve_right (fun h => no (prime.dvd_of_dvd_pow h))

theorem choose_le_sharp {d L : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ 3*L ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * ((3*L).choose L * (2*L).choose L) := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q

      _ ≤ ∏ q ∈ ((3*L).choose L * (2*L).choose L).primeFactors, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            obtain ⟨mem,above⟩ := Finset.mem_filter.mp hq
            have prime := Nat.prime_of_mem_primeFactors mem
            have div := Nat.dvd_of_mem_primeFactors mem
            have pos := Nat.choose_pos (show L ≤ 3*L by omega)
            have pos' := Nat.choose_pos (show L ≤ 2*L by omega)
            exact Nat.mem_primeFactors.mpr ⟨prime,medium_prime_dvd prime (by omega)
              (hrough q prime (by omega) div).1,(Nat.mul_pos pos pos').ne'⟩
          · intro q hq _
            exact (Nat.prime_of_mem_primeFactors hq).one_le
      _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (Nat.prod_primeFactors_dvd _)

theorem two_binomial_bound (L : ℕ) :
    (3*L).choose L * (2*L).choose L ≤ 2^(5*L) := by
  have h := Nat.mul_le_mul (Nat.choose_le_two_pow (3*L) L) (Nat.choose_le_two_pow (2*L) L)
  simpa only [← pow_add,show 3*L+2*L=5*L by omega] using h

end HarmonicIntervals
end PartQuartile

section PartShortLower
/-! Strengthen the R5 short-lower bound by combining the full Sylvester–Schur
theorem with a product of two binomial coefficients. The prime-partner argument
in the structural lemma is adapted from @MBimrose, PR #133603. -/
namespace HarmonicIntervals
open Finset Erdos288.NL5

def separated (a b c d N : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Icc a b, ((x:ℕ):ℚ)⁻¹) + (∑ x ∈ Icc c d, ((x:ℕ):ℚ)⁻¹) = (N:ℚ)

theorem short_structure {a b c d N : ℕ} (hS : separated a b c d N)
    (len : b-a ≤ d-c) :
    let L := d-c+1
    L<c ∧ (L-1)^2 ≤ c ∧ L^2 ≤ 2*c ∧
    (∀ q, q.Prime → L<q → q ∣ d.choose L → q ≤ 3*L ∧ ¬q^2 ∣ d.choose L) := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := upper_start hS'
  set L := d - c + 1 with hLdef
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have hb3 : b ≤ 3*L := Erdos288.short_lower_len_third a b c d N hS' len
  have hlowU : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁=x₂ :=
    fun q hq x₁ hx₁ x₂ hx₂ h₁ h₂ => uniq_of_short hx₁ hx₂ (by omega) h₁ h₂
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => uniq_of_short hz hy (by omega) hqz hqy
  have huniq_low : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ :=
    hlowU
  have hmatch : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      ∃ y ∈ Icc c d, q ∣ y ∧ ∃ x ∈ Icc a b, q ∣ x ∧ q ^ 2 ∣ x + y := by
    intro q hq hqL hqC
    have hqD : q ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
    obtain ⟨y, hy, hqy⟩ := prime_dvd_block hq hLd hqD
    rw [hc'] at hy
    obtain ⟨x, hx, hqx, hsq⟩ :=
      matching hS' hq hy hqy (huniq_up q y hqL hy hqy) (huniq_low q hqL)
    exact ⟨y, hy, hqy, x, hx, hqx, hsq⟩
  -- Sylvester–Schur: a prime `p > L` divides `C(d, L)`; matching forces `c ≳ L²/2`
  obtain ⟨p, hp, hpL, hpC⟩ := HarmonicIntervals.SylvesterSchurPrior.sylvester L d (by omega) (by omega)
  obtain ⟨y, hy, -, x, hx, -, hsq⟩ := hmatch p hp hpL hpC
  have hxy : p ^ 2 ≤ x + y := Nat.le_of_dvd (by rw [mem_Icc] at hy; omega) hsq
  have hp2 : (L + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpL _
  rw [mem_Icc] at hx hy
  have hsqL : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  have hc2 : L ^ 2 ≤ 2 * c := by
    have : x + y + 2 ≤ 2 * c + L := by omega
    linarith
  have strengthen : (L-1)^2 ≤ c := by
    have xb : x ≤ 3*L := by omega
    have yd : y ≤ c+L-1 := by omega
    have le : (L+1)^2 ≤ x+y := hp2.trans (Nat.le_of_dvd (by omega) hsq)
    have lpos : 1 ≤ L := by omega
    have sub : L-1+1=L := Nat.sub_add_cancel lpos
    nlinarith only [le,xb,yd,sub,Nat.sub_le (c+L) 1]
  -- the `L`-rough part of `C(d, L)` is squarefree with primes `≤ 3L`
  have hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      q ≤ 3 * L ∧ ¬ q ^ 2 ∣ d.choose L := by
    intro q hq hqL hqC
    obtain ⟨y', hy', hqy', x', hx', hqx', hsq'⟩ := hmatch q hq hqL hqC
    have hx'' := mem_Icc.mp hx'
    have hqx : q ≤ x' := Nat.le_of_dvd (by omega) hqx'
    refine ⟨by omega, ?_⟩
    intro hq2
    have hq2D : q ^ 2 ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hq2 _
    have hy'' : y' ∈ Icc (d + 1 - L) d := by rw [hc']; exact hy'
    have hq2y : q ^ 2 ∣ y' :=
      sq_dvd_term hq hLd hy'' (by rw [hc']; exact huniq_up q y' hqL hy' hqy') hq2D
    have hq2x : q ^ 2 ∣ x' := (Nat.dvd_add_left hq2y).mp hsq'
    have h1 := Nat.le_of_dvd (by omega) hq2x
    have h2 : (L + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqL _
    have h3 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    have h4 : x' ≤ 3 * L := by omega
    linarith

  exact ⟨hcL,strengthen,hc2,hrough⟩

theorem short_cutoff {a b c d N : ℕ} (sol : separated a b c d N) (short : b-a ≤ d-c) :
    d-c+1 ≤ 4096 := by
  let L := d-c+1
  obtain ⟨hc,_,lower,rough⟩ := short_structure sol short
  have h := sol.2.2.2.1
  change L<c at hc
  change L^2 ≤ 2*c at lower
  have lp : 0<L := by dsimp [L]; omega
  have dd : d<2*c := by dsimp [L] at hc; omega
  have dc : d+1-L=c := by dsimp [L]; omega
  have ld : L ≤ d := by omega
  set s := ((range (L+1)).filter Nat.Prime).card with hs
  by_contra! bad
  have sp : 4*s ≤ L := quarter_primes (by change 4096 ≤ d-c+1; omega)
  have r := choose_le_sharp (by omega : 0<d) ld rough
  have ub := r.trans (Nat.mul_le_mul_left _ (two_binomial_bound L))
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dc,Nat.descFactorial_eq_factorial_mul_choose] at low
  have bound : c^L ≤ L^L * (d^s * 2^(5*L)) :=
    low.trans (Nat.mul_le_mul (Nat.factorial_le_pow L) ub)
  obtain ⟨F,fF⟩ : ∃ F : ℕ, F=2 := ⟨2,rfl⟩
  rw [← fF] at bound
  have powers : (c^4)^L ≤ (L^4*d*F^20)^L := by
    calc
      (c^4)^L = (c^L)^4 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (L^L*(d^s*F^(5*L)))^4 := Nat.pow_le_pow_left bound 4
      _ = (L^4)^L*d^(4*s)*(F^20)^L := by ring_nf
      _ ≤ (L^4)^L*d^L*(F^20)^L := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) sp
      _ = _ := by rw [mul_pow,mul_pow]
  have fourth := (Nat.pow_le_pow_iff_left lp.ne').mp powers
  rw [fF] at fourth
  have scaled : c^3*c < (L^4*2^21)*c := by
    calc
      c^3*c = c^4 := by ring
      _ ≤ _ := fourth
      _ < L^4*(2*c)*2^20 := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left dd (by positivity)) (by positivity)
      _ = _ := by ring
  have cube := Nat.lt_of_mul_lt_mul_right scaled
  have sixth : L^2*L^4 < 4096^2*L^4 := by
    calc
      L^2*L^4 = (L^2)^3 := by ring
      _ ≤ (2*c)^3 := Nat.pow_le_pow_left lower _
      _ = 8*c^3 := by ring
      _ < 8*(L^4*2^21) := Nat.mul_lt_mul_of_pos_left cube (by decide)
      _ = _ := by ring
  have sq := Nat.lt_of_mul_lt_mul_right sixth
  have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp sq
  change 4096 < L at bad
  omega

end HarmonicIntervals
end PartShortLower

section PartBandTools
namespace HarmonicIntervals
open Finset Erdos288.NL5

def pc (k : ℕ) := ((range (k+1)).filter Nat.Prime).card

def roughProduct (l h : ℕ) := ∏ q ∈ (Ioc l (3*h)).filter Nat.Prime, q

theorem choose_le_band {d L l h : ℕ} (hd : 0<d) (hLd : L ≤ d) (lL : l≤L) (Lh : L≤h)
    (hrough : ∀ q, q.Prime → L<q → q ∣ d.choose L → q ≤ 3*L ∧ ¬q^2 ∣ d.choose L) :
    d.choose L ≤ d^(pc h) * roughProduct l h := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ pc h := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          change q ∈ (range (h+1)).filter Nat.Prime
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q


      _ ≤ _ := by
          unfold roughProduct
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            obtain ⟨mem,above⟩ := Finset.mem_filter.mp hq
            have prime := Nat.prime_of_mem_primeFactors mem
            have hb := (hrough q prime (by omega) (Nat.dvd_of_mem_primeFactors mem)).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,prime⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_le

def rejects (l h C : ℕ) : Prop :=
  pc h ≤ l ∧ h.factorial*3^(pc h)*roughProduct l h < 2^(pc h)*C^(l-pc h)

instance (l h C : ℕ) : Decidable (rejects l h C) := by unfold rejects; infer_instance

/-- One finite arithmetic certificate rules out a whole range of lengths
and all starts above C. The right endpoint has no separate cutoff. -/
theorem eliminate_band {a b c d n l h C : ℕ} (sol : separated a b c d n) (short : b-a≤d-c)
    (lo : l ≤ d-c+1) (hi : d-c+1 ≤ h) (large : 5 ≤ d-c+1) (cmin : C≤c)
    (test : rejects l h C) : False := by
  let L := d-c+1
  let s := pc h
  have ds := sol.2.2.2.1
  obtain ⟨lc,cs,_,rough⟩ := short_structure sol short
  change L<c at lc
  change (L-1)^2≤c at cs
  change l≤L at lo
  change L≤h at hi
  change 5≤L at large
  have dl : d+1-L=c := by dsimp [L]; omega
  have Ld : L≤d := by omega
  have dc : d=c+(L-1) := by dsimp [L]; omega
  have dbl : 2*d ≤ 3*c := by
    have sub : L-1+1=L := by omega
    nlinarith only [cs,dc,sub,large,Nat.zero_le ((L-1)-2),Nat.sub_add_cancel (by omega : 2 ≤ L-1),
      sq_nonneg ((L-1:ℕ)-2)]
  have Cpos : 0<c := by omega
  have dpos : 0<d := by omega
  obtain ⟨sl,fail⟩ := test
  change s≤l at sl
  change h.factorial*3^s*roughProduct l h < 2^s*C^(l-s) at fail
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dl,Nat.descFactorial_eq_factorial_mul_choose] at low
  have start : c^l ≤ h.factorial * (d^s * roughProduct l h) :=
    (Nat.pow_le_pow_right Cpos lo).trans (low.trans
      (Nat.mul_le_mul (Nat.factorial_le hi) (choose_le_band dpos Ld lo hi rough)))
  have upper : (2^s*c^(l-s))*c^s ≤ (h.factorial*3^s*roughProduct l h)*c^s := by
    calc
      (2^s*c^(l-s))*c^s = 2^s*c^l := by rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel sl]
      _ ≤ 2^s*(h.factorial*(d^s*roughProduct l h)) := Nat.mul_le_mul_left _ start
      _ = h.factorial*(2*d)^s*roughProduct l h := by rw [mul_pow]; ring
      _ ≤ h.factorial*(3*c)^s*roughProduct l h := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dbl _))
      _ = _ := by rw [mul_pow]; ring
  have stripped := Nat.le_of_mul_le_mul_right upper (pow_pos Cpos _)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^s) (Nat.pow_le_pow_left cmin _)).trans stripped)) fail

end HarmonicIntervals
end PartBandTools

section PartTrialProducts
namespace HarmonicIntervals
open Finset

/-- Trial division only through the square root. Its correctness follows from
the usual bound on the least divisor of a composite integer. -/
def trialPrime (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt+1)).all (fun j => decide (j<2 ∨ ¬ j∣n))

theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lo, test⟩
    exact ⟨lo, fun m lower upper => (test m (by omega)).resolve_left (by omega)⟩
  · rintro ⟨lo, test⟩
    refine ⟨lo, fun m hm => ?_⟩
    by_cases small : m<2
    · exact Or.inl small
    · exact Or.inr (test m (by omega) (by omega))

/-- A direct product over the primes in (l,k], evaluated without building a finite set. -/
def primeProductFrom (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    if l < k+1 ∧ trialPrime (k+1) = true then (k+1) * primeProductFrom l k else primeProductFrom l k

theorem primeProduct_eq (l k : ℕ) :
    (∏ q ∈ (Ioc l k).filter Nat.Prime, q) = primeProductFrom l k := by
  induction k with
  | zero => simp [primeProductFrom]
  | succ k ih =>
    by_cases above : l < k+1
    · have e : Ioc l (k+1) = insert (k+1) (Ioc l k) := by
        ext x
        simp only [mem_Ioc,mem_insert]
        omega
      have absent : k+1 ∉ (Ioc l k).filter Nat.Prime := by simp
      by_cases prime : (k+1).Prime <;>
        simp [e, filter_insert, prime, above, primeProductFrom, trialPrime_iff, ih, absent]
    · have empty : Ioc l (k+1) = ∅ := Ioc_eq_empty_of_le (by omega)
      have empty' : Ioc l k = ∅ := Ioc_eq_empty_of_le (by omega)
      simp [empty'] at ih
      simp [empty,primeProductFrom,above,← ih]

def fastCount (h : ℕ) := Nat.count (fun n => trialPrime n = true) (h+1)

theorem rejects_of_direct {l h C : ℕ} (bound : fastCount h ≤ l ∧
    h.factorial*3^(fastCount h)*primeProductFrom l (3*h) < 2^(fastCount h)*C^(l-fastCount h)) :
    rejects l h C := by
  unfold rejects pc roughProduct
  rw [primeProduct_eq, ← Nat.count_eq_card_filter_range]
  simpa only [fastCount,trialPrime_iff] using bound

end HarmonicIntervals
end PartTrialProducts

section PartTrialFacts
namespace HarmonicIntervals

set_option maxRecDepth 16000 in
theorem reject_32_32 : rejects 32 32 961 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_33_33 : rejects 33 33 1024 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_34_34 : rejects 34 34 1089 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_35_35 : rejects 35 35 1156 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_36_36 : rejects 36 36 1225 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_37_37 : rejects 37 37 1296 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_38_38 : rejects 38 38 1369 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_39_40 : rejects 39 40 1444 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_41_42 : rejects 41 42 1600 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_43_45 : rejects 43 45 1764 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_46_47 : rejects 46 47 2025 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_48_50 : rejects 48 50 2209 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_51_54 : rejects 51 54 2500 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_55_58 : rejects 55 58 2916 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_59_63 : rejects 59 63 3364 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_64_69 : rejects 64 69 3969 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_70_76 : rejects 70 76 4761 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_77_84 : rejects 77 84 5776 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_85_94 : rejects 85 94 7056 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_95_105 : rejects 95 105 8836 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_106_119 : rejects 106 119 11025 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_120_137 : rejects 120 137 14161 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_138_159 : rejects 138 159 18769 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_160_187 : rejects 160 187 25281 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_188_222 : rejects 188 222 34969 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_223_265 : rejects 223 265 49284 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_266_320 : rejects 266 320 70225 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_321_392 : rejects 321 392 102400 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_9_10 : rejects 9 10 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_11_12 : rejects 11 12 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_13_14 : rejects 13 14 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_15_16 : rejects 15 16 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_17_18 : rejects 17 18 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_19_20 : rejects 19 20 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_21_22 : rejects 21 22 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_23_24 : rejects 23 24 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_25_26 : rejects 25 26 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_27_28 : rejects 27 28 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_29_30 : rejects 29 30 1551 := by
  apply rejects_of_direct
  decide +kernel
set_option maxRecDepth 16000 in
theorem reject_31_31 : rejects 31 31 1551 := by
  apply rejects_of_direct
  decide +kernel

end HarmonicIntervals
end PartTrialFacts

section PartFastBands
namespace HarmonicIntervals
open Finset

def wheel (h : ℕ) := 46 + 8*((h-210)/30+1)

theorem wheel_count {L h : ℕ} (base : 210≤h) (le : L≤h) : pc L ≤ wheel h := by
  have mono : pc L ≤ pc h := by
    apply card_le_card
    exact filter_subset_filter _ (range_mono (by omega))
  apply mono.trans
  unfold pc wheel
  rw [← Nat.count_eq_card_filter_range]
  have b := Nat.primeCounting'_add_le (a:=30) (k:=211) (by decide) (by decide) (h-210)
  have init : Nat.primeCounting' 211 = 46 := by decide +kernel
  have step : Nat.totient 30 = 8 := by decide +kernel
  rw [init,step,show 211+(h-210)=h+1 by omega] at b
  exact b

def fastRejects (l h C : ℕ) : Prop :=
  wheel h ≤ l ∧ h.factorial*3^(wheel h)*2^(5*h) < 2^(wheel h)*C^(l-wheel h)

instance (l h C : ℕ) : Decidable (fastRejects l h C) := by unfold fastRejects; infer_instance

theorem eliminate_fast {a b c d n l h C : ℕ} (sol : separated a b c d n) (short : b-a≤d-c)
    (lo : l ≤ d-c+1) (hi : d-c+1 ≤ h) (large : 5 ≤ d-c+1) (cmin : C≤c)
    (wheel_min : 210 ≤ h) (test : fastRejects l h C) : False := by
  let L := d-c+1
  let s := wheel h
  have ds := sol.2.2.2.1
  obtain ⟨lc,cs,_,rough⟩ := short_structure sol short
  change L<c at lc
  change (L-1)^2≤c at cs
  change l≤L at lo
  change L≤h at hi
  change 5≤L at large
  have dl : d+1-L=c := by dsimp [L]; omega
  have Ld : L≤d := by omega
  have dc : d=c+(L-1) := by dsimp [L]; omega
  have dbl : 2*d ≤ 3*c := by
    have sub : L-1+1=L := by omega
    nlinarith only [cs,dc,sub,large,Nat.zero_le ((L-1)-2),Nat.sub_add_cancel (by omega : 2 ≤ L-1),
      sq_nonneg ((L-1:ℕ)-2)]
  have Cpos : 0<c := by omega
  have dpos : 0<d := by omega
  obtain ⟨sl,fail⟩ := test
  change s≤l at sl
  change h.factorial*3^s*2^(5*h) < 2^s*C^(l-s) at fail
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dl,Nat.descFactorial_eq_factorial_mul_choose] at low
  have sharp := (choose_le_sharp dpos Ld rough).trans (Nat.mul_le_mul_left _ (two_binomial_bound L))
  have count : pc L ≤ s := by
    exact wheel_count wheel_min hi
  have bin : d.choose L ≤ d^s * 2^(5*h) :=
    sharp.trans (Nat.mul_le_mul (Nat.pow_le_pow_right dpos count)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have start : c^l ≤ h.factorial * (d^s * 2^(5*h)) :=
    (Nat.pow_le_pow_right Cpos lo).trans (low.trans (Nat.mul_le_mul (Nat.factorial_le hi) bin))
  have upper : (2^s*c^(l-s))*c^s ≤ (h.factorial*3^s*2^(5*h))*c^s := by
    calc
      (2^s*c^(l-s))*c^s = 2^s*c^l := by rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel sl]
      _ ≤ 2^s*(h.factorial*(d^s*2^(5*h))) := Nat.mul_le_mul_left _ start
      _ = h.factorial*(2*d)^s*2^(5*h) := by rw [mul_pow]; ring
      _ ≤ h.factorial*(3*c)^s*2^(5*h) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dbl _))
      _ = _ := by rw [mul_pow]; ring
  have stripped := Nat.le_of_mul_le_mul_right upper (pow_pos Cpos _)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^s) (Nat.pow_le_pow_left cmin _)).trans stripped)) fail

end HarmonicIntervals
end PartFastBands

section PartFastFacts
namespace HarmonicIntervals
set_option maxRecDepth 60000 in
theorem fast_393_404 : fastRejects 393 404 153664 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_405_419 : fastRejects 405 419 163216 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_420_432 : fastRejects 420 432 175561 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_433_449 : fastRejects 433 449 186624 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_450_465 : fastRejects 450 465 201601 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_466_479 : fastRejects 466 479 216225 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_480_497 : fastRejects 480 497 229441 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_498_512 : fastRejects 498 512 247009 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_513_533 : fastRejects 513 533 262144 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_534_553 : fastRejects 534 553 284089 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_554_571 : fastRejects 554 571 305809 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_572_597 : fastRejects 572 597 326041 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_598_624 : fastRejects 598 624 356409 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_625_652 : fastRejects 625 652 389376 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_653_682 : fastRejects 653 682 425104 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_683_714 : fastRejects 683 714 465124 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_715_749 : fastRejects 715 749 509796 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_750_779 : fastRejects 750 779 561001 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_780_812 : fastRejects 780 812 606841 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_813_849 : fastRejects 813 849 659344 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_850_892 : fastRejects 850 892 720801 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_893_933 : fastRejects 893 933 795664 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_934_982 : fastRejects 934 982 870489 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_983_1032 : fastRejects 983 1032 964324 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1033_1083 : fastRejects 1033 1083 1065024 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1084_1139 : fastRejects 1084 1139 1172889 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1140_1199 : fastRejects 1140 1199 1297321 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1200_1263 : fastRejects 1200 1263 1437601 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1264_1335 : fastRejects 1264 1335 1595169 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1336_1409 : fastRejects 1336 1409 1782225 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1410_1496 : fastRejects 1410 1496 1985281 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1497_1589 : fastRejects 1497 1589 2238016 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1590_1685 : fastRejects 1590 1685 2524921 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1686_1794 : fastRejects 1686 1794 2839225 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1795_1912 : fastRejects 1795 1912 3218436 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_1913_2039 : fastRejects 1913 2039 3655744 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2040_2177 : fastRejects 2040 2177 4157521 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2178_2327 : fastRejects 2178 2327 4739329 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2328_2489 : fastRejects 2328 2489 5414929 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2490_2669 : fastRejects 2490 2669 6195121 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2670_2863 : fastRejects 2670 2863 7123561 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_2864_3076 : fastRejects 2864 3076 8196769 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_3077_3307 : fastRejects 3077 3307 9461776 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_3308_3566 : fastRejects 3308 3566 10936249 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_3567_3844 : fastRejects 3567 3844 12716356 := by decide +kernel
set_option maxRecDepth 60000 in
theorem fast_3845_4096 : fastRejects 3845 4096 14776336 := by decide +kernel
end HarmonicIntervals
end PartFastFacts

section PartBoundsCertified
namespace HarmonicIntervals

set_option maxHeartbeats 20000000 in
theorem short_length_31 {a b c d n : ℕ} (sol : separated a b c d n) (short : b-a≤d-c) : d-c+1 ≤ 31 := by
  have total := short_cutoff sol short
  have size := (short_structure sol short).2.1
  change (d-c+1-1)^2 ≤ c at size
  by_contra! notsmall
  by_cases to_32 : d-c+1 ≤ 32
  · apply eliminate_band (l:=32) (h:=32) (C:=961) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 32-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_32_32
  by_cases to_33 : d-c+1 ≤ 33
  · apply eliminate_band (l:=33) (h:=33) (C:=1024) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 33-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_33_33
  by_cases to_34 : d-c+1 ≤ 34
  · apply eliminate_band (l:=34) (h:=34) (C:=1089) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 34-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_34_34
  by_cases to_35 : d-c+1 ≤ 35
  · apply eliminate_band (l:=35) (h:=35) (C:=1156) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 35-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_35_35
  by_cases to_36 : d-c+1 ≤ 36
  · apply eliminate_band (l:=36) (h:=36) (C:=1225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 36-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_36_36
  by_cases to_37 : d-c+1 ≤ 37
  · apply eliminate_band (l:=37) (h:=37) (C:=1296) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 37-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_37_37
  by_cases to_38 : d-c+1 ≤ 38
  · apply eliminate_band (l:=38) (h:=38) (C:=1369) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 38-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_38_38
  by_cases to_40 : d-c+1 ≤ 40
  · apply eliminate_band (l:=39) (h:=40) (C:=1444) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 39-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_39_40
  by_cases to_42 : d-c+1 ≤ 42
  · apply eliminate_band (l:=41) (h:=42) (C:=1600) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 41-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_41_42
  by_cases to_45 : d-c+1 ≤ 45
  · apply eliminate_band (l:=43) (h:=45) (C:=1764) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 43-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_43_45
  by_cases to_47 : d-c+1 ≤ 47
  · apply eliminate_band (l:=46) (h:=47) (C:=2025) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 46-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_46_47
  by_cases to_50 : d-c+1 ≤ 50
  · apply eliminate_band (l:=48) (h:=50) (C:=2209) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 48-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_48_50
  by_cases to_54 : d-c+1 ≤ 54
  · apply eliminate_band (l:=51) (h:=54) (C:=2500) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 51-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_51_54
  by_cases to_58 : d-c+1 ≤ 58
  · apply eliminate_band (l:=55) (h:=58) (C:=2916) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 55-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_55_58
  by_cases to_63 : d-c+1 ≤ 63
  · apply eliminate_band (l:=59) (h:=63) (C:=3364) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 59-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_59_63
  by_cases to_69 : d-c+1 ≤ 69
  · apply eliminate_band (l:=64) (h:=69) (C:=3969) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 64-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_64_69
  by_cases to_76 : d-c+1 ≤ 76
  · apply eliminate_band (l:=70) (h:=76) (C:=4761) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 70-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_70_76
  by_cases to_84 : d-c+1 ≤ 84
  · apply eliminate_band (l:=77) (h:=84) (C:=5776) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 77-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_77_84
  by_cases to_94 : d-c+1 ≤ 94
  · apply eliminate_band (l:=85) (h:=94) (C:=7056) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 85-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_85_94
  by_cases to_105 : d-c+1 ≤ 105
  · apply eliminate_band (l:=95) (h:=105) (C:=8836) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 95-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_95_105
  by_cases to_119 : d-c+1 ≤ 119
  · apply eliminate_band (l:=106) (h:=119) (C:=11025) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 106-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_106_119
  by_cases to_137 : d-c+1 ≤ 137
  · apply eliminate_band (l:=120) (h:=137) (C:=14161) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 120-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_120_137
  by_cases to_159 : d-c+1 ≤ 159
  · apply eliminate_band (l:=138) (h:=159) (C:=18769) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 138-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_138_159
  by_cases to_187 : d-c+1 ≤ 187
  · apply eliminate_band (l:=160) (h:=187) (C:=25281) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 160-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_160_187
  by_cases to_222 : d-c+1 ≤ 222
  · apply eliminate_band (l:=188) (h:=222) (C:=34969) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 188-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_188_222
  by_cases to_265 : d-c+1 ≤ 265
  · apply eliminate_band (l:=223) (h:=265) (C:=49284) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 223-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_223_265
  by_cases to_320 : d-c+1 ≤ 320
  · apply eliminate_band (l:=266) (h:=320) (C:=70225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 266-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_266_320
  by_cases to_392 : d-c+1 ≤ 392
  · apply eliminate_band (l:=321) (h:=392) (C:=102400) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 321-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_321_392
  by_cases to_404 : d-c+1 ≤ 404
  · apply eliminate_fast (l:=393) (h:=404) (C:=153664) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 393-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_393_404
  by_cases to_419 : d-c+1 ≤ 419
  · apply eliminate_fast (l:=405) (h:=419) (C:=163216) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 405-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_405_419
  by_cases to_432 : d-c+1 ≤ 432
  · apply eliminate_fast (l:=420) (h:=432) (C:=175561) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 420-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_420_432
  by_cases to_449 : d-c+1 ≤ 449
  · apply eliminate_fast (l:=433) (h:=449) (C:=186624) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 433-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_433_449
  by_cases to_465 : d-c+1 ≤ 465
  · apply eliminate_fast (l:=450) (h:=465) (C:=201601) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 450-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_450_465
  by_cases to_479 : d-c+1 ≤ 479
  · apply eliminate_fast (l:=466) (h:=479) (C:=216225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 466-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_466_479
  by_cases to_497 : d-c+1 ≤ 497
  · apply eliminate_fast (l:=480) (h:=497) (C:=229441) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 480-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_480_497
  by_cases to_512 : d-c+1 ≤ 512
  · apply eliminate_fast (l:=498) (h:=512) (C:=247009) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 498-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_498_512
  by_cases to_533 : d-c+1 ≤ 533
  · apply eliminate_fast (l:=513) (h:=533) (C:=262144) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 513-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_513_533
  by_cases to_553 : d-c+1 ≤ 553
  · apply eliminate_fast (l:=534) (h:=553) (C:=284089) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 534-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_534_553
  by_cases to_571 : d-c+1 ≤ 571
  · apply eliminate_fast (l:=554) (h:=571) (C:=305809) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 554-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_554_571
  by_cases to_597 : d-c+1 ≤ 597
  · apply eliminate_fast (l:=572) (h:=597) (C:=326041) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 572-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_572_597
  by_cases to_624 : d-c+1 ≤ 624
  · apply eliminate_fast (l:=598) (h:=624) (C:=356409) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 598-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_598_624
  by_cases to_652 : d-c+1 ≤ 652
  · apply eliminate_fast (l:=625) (h:=652) (C:=389376) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 625-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_625_652
  by_cases to_682 : d-c+1 ≤ 682
  · apply eliminate_fast (l:=653) (h:=682) (C:=425104) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 653-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_653_682
  by_cases to_714 : d-c+1 ≤ 714
  · apply eliminate_fast (l:=683) (h:=714) (C:=465124) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 683-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_683_714
  by_cases to_749 : d-c+1 ≤ 749
  · apply eliminate_fast (l:=715) (h:=749) (C:=509796) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 715-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_715_749
  by_cases to_779 : d-c+1 ≤ 779
  · apply eliminate_fast (l:=750) (h:=779) (C:=561001) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 750-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_750_779
  by_cases to_812 : d-c+1 ≤ 812
  · apply eliminate_fast (l:=780) (h:=812) (C:=606841) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 780-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_780_812
  by_cases to_849 : d-c+1 ≤ 849
  · apply eliminate_fast (l:=813) (h:=849) (C:=659344) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 813-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_813_849
  by_cases to_892 : d-c+1 ≤ 892
  · apply eliminate_fast (l:=850) (h:=892) (C:=720801) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 850-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_850_892
  by_cases to_933 : d-c+1 ≤ 933
  · apply eliminate_fast (l:=893) (h:=933) (C:=795664) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 893-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_893_933
  by_cases to_982 : d-c+1 ≤ 982
  · apply eliminate_fast (l:=934) (h:=982) (C:=870489) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 934-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_934_982
  by_cases to_1032 : d-c+1 ≤ 1032
  · apply eliminate_fast (l:=983) (h:=1032) (C:=964324) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 983-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_983_1032
  by_cases to_1083 : d-c+1 ≤ 1083
  · apply eliminate_fast (l:=1033) (h:=1083) (C:=1065024) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1033-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1033_1083
  by_cases to_1139 : d-c+1 ≤ 1139
  · apply eliminate_fast (l:=1084) (h:=1139) (C:=1172889) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1084-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1084_1139
  by_cases to_1199 : d-c+1 ≤ 1199
  · apply eliminate_fast (l:=1140) (h:=1199) (C:=1297321) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1140-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1140_1199
  by_cases to_1263 : d-c+1 ≤ 1263
  · apply eliminate_fast (l:=1200) (h:=1263) (C:=1437601) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1200-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1200_1263
  by_cases to_1335 : d-c+1 ≤ 1335
  · apply eliminate_fast (l:=1264) (h:=1335) (C:=1595169) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1264-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1264_1335
  by_cases to_1409 : d-c+1 ≤ 1409
  · apply eliminate_fast (l:=1336) (h:=1409) (C:=1782225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1336-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1336_1409
  by_cases to_1496 : d-c+1 ≤ 1496
  · apply eliminate_fast (l:=1410) (h:=1496) (C:=1985281) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1410-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1410_1496
  by_cases to_1589 : d-c+1 ≤ 1589
  · apply eliminate_fast (l:=1497) (h:=1589) (C:=2238016) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1497-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1497_1589
  by_cases to_1685 : d-c+1 ≤ 1685
  · apply eliminate_fast (l:=1590) (h:=1685) (C:=2524921) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1590-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1590_1685
  by_cases to_1794 : d-c+1 ≤ 1794
  · apply eliminate_fast (l:=1686) (h:=1794) (C:=2839225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1686-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1686_1794
  by_cases to_1912 : d-c+1 ≤ 1912
  · apply eliminate_fast (l:=1795) (h:=1912) (C:=3218436) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1795-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1795_1912
  by_cases to_2039 : d-c+1 ≤ 2039
  · apply eliminate_fast (l:=1913) (h:=2039) (C:=3655744) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1913-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1913_2039
  by_cases to_2177 : d-c+1 ≤ 2177
  · apply eliminate_fast (l:=2040) (h:=2177) (C:=4157521) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2040-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2040_2177
  by_cases to_2327 : d-c+1 ≤ 2327
  · apply eliminate_fast (l:=2178) (h:=2327) (C:=4739329) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2178-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2178_2327
  by_cases to_2489 : d-c+1 ≤ 2489
  · apply eliminate_fast (l:=2328) (h:=2489) (C:=5414929) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2328-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2328_2489
  by_cases to_2669 : d-c+1 ≤ 2669
  · apply eliminate_fast (l:=2490) (h:=2669) (C:=6195121) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2490-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2490_2669
  by_cases to_2863 : d-c+1 ≤ 2863
  · apply eliminate_fast (l:=2670) (h:=2863) (C:=7123561) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2670-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2670_2863
  by_cases to_3076 : d-c+1 ≤ 3076
  · apply eliminate_fast (l:=2864) (h:=3076) (C:=8196769) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2864-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2864_3076
  by_cases to_3307 : d-c+1 ≤ 3307
  · apply eliminate_fast (l:=3077) (h:=3307) (C:=9461776) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3077-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3077_3307
  by_cases to_3566 : d-c+1 ≤ 3566
  · apply eliminate_fast (l:=3308) (h:=3566) (C:=10936249) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3308-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3308_3566
  by_cases to_3844 : d-c+1 ≤ 3844
  · apply eliminate_fast (l:=3567) (h:=3844) (C:=12716356) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3567-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3567_3844
  apply eliminate_fast (l:=3845) (h:=4096) (C:=14776336) sol short (by omega) (by omega) (by omega)
  · exact (Nat.pow_le_pow_left (show 3845-1 ≤ (d-c+1)-1 by omega) 2).trans size
  · decide
  · exact fast_3845_4096

set_option maxHeartbeats 20000000 in
theorem short_start_1550 {a b c d n : ℕ} (sol : separated a b c d n) (short : b-a≤d-c) (large : 9≤d-c+1) : c ≤ 1550 := by
  have maxlen := short_length_31 sol short
  by_contra! longstart
  by_cases to_10 : d-c+1 ≤ 10
  · apply eliminate_band (l:=9) (h:=10) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_9_10
  by_cases to_12 : d-c+1 ≤ 12
  · apply eliminate_band (l:=11) (h:=12) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_11_12
  by_cases to_14 : d-c+1 ≤ 14
  · apply eliminate_band (l:=13) (h:=14) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_13_14
  by_cases to_16 : d-c+1 ≤ 16
  · apply eliminate_band (l:=15) (h:=16) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_15_16
  by_cases to_18 : d-c+1 ≤ 18
  · apply eliminate_band (l:=17) (h:=18) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_17_18
  by_cases to_20 : d-c+1 ≤ 20
  · apply eliminate_band (l:=19) (h:=20) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_19_20
  by_cases to_22 : d-c+1 ≤ 22
  · apply eliminate_band (l:=21) (h:=22) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_21_22
  by_cases to_24 : d-c+1 ≤ 24
  · apply eliminate_band (l:=23) (h:=24) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_23_24
  by_cases to_26 : d-c+1 ≤ 26
  · apply eliminate_band (l:=25) (h:=26) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_25_26
  by_cases to_28 : d-c+1 ≤ 28
  · apply eliminate_band (l:=27) (h:=28) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_27_28
  by_cases to_30 : d-c+1 ≤ 30
  · apply eliminate_band (l:=29) (h:=30) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_29_30
  apply eliminate_band (l:=31) (h:=31) (C:=1551) sol short (by omega) (by omega) (by omega)
  · omega
  · exact reject_31_31

end HarmonicIntervals
end PartBoundsCertified

section PartSmoothWitness
namespace HarmonicIntervals
open Finset Erdos288.NL5

def covers (k limit last start : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (last<start)
  | (y,q)::tail => decide (start ≤ y ∧ y < start+k ∧ limit < q ∧ q.Prime ∧ q ∣ y) &&
      covers k limit last (y+1) tail

theorem covers_sound {k limit last c : ℕ} (rows : List (ℕ × ℕ))
    {start : ℕ} (checked : covers k limit last start rows) (lo : start≤c) (hi : c≤last) :
    ∃ y q : ℕ, c ≤ y ∧ y < c+k ∧ limit < q ∧ q.Prime ∧ q ∣ y := by
  induction rows generalizing start with
  | nil =>
    have stop : last<start := of_decide_eq_true checked
    omega
  | cons entry tail ih =>
    rcases entry with ⟨y,q⟩
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨low,up,big,pr,dv⟩,rest⟩ := checked
    by_cases here : c≤y
    · exact ⟨y,q,here,by omega,big,pr,dv⟩
    · exact ih rest (by omega)

private def markers9 : List (ℕ × ℕ) := [(71, 71), (79, 79), (83, 83), (89, 89), (97, 97), (103, 103), (109, 109), (113, 113), (122, 61), (131, 131), (139, 139), (146, 73), (151, 151), (158, 79), (167, 167), (173, 173), (181, 181), (183, 61), (191, 191), (199, 199), (206, 103), (214, 107), (223, 223), (229, 229), (237, 79), (244, 61), (251, 251), (257, 257), (263, 263), (271, 271), (278, 139), (284, 71), (293, 293), (302, 151), (311, 311), (317, 317), (326, 163), (335, 67), (339, 113), (347, 347), (356, 89), (365, 73), (373, 373), (382, 191), (389, 389), (398, 199), (404, 101), (412, 103), (421, 421), (428, 107), (436, 109), (445, 89), (454, 227), (463, 463), (471, 157), (479, 479), (488, 61), (497, 71), (505, 101), (514, 257), (523, 523), (526, 263), (535, 107), (543, 181), (549, 61), (557, 557), (566, 283), (573, 191), (582, 97), (591, 197), (599, 599), (607, 607), (614, 307), (623, 89), (632, 79), (641, 641), (647, 647), (655, 131), (664, 83), (673, 673), (681, 227), (687, 229), (695, 139), (701, 701), (710, 71), (719, 719), (727, 727), (734, 367), (743, 743), (751, 751), (758, 379), (766, 383), (773, 773), (781, 71), (790, 79), (797, 797), (804, 67), (813, 271), (822, 137), (831, 277), (839, 839), (844, 211), (853, 853), (862, 431), (871, 67), (879, 293), (887, 887), (895, 179), (904, 113), (913, 83), (922, 461), (929, 929), (938, 67), (947, 947), (956, 239), (965, 193), (974, 487), (983, 983), (991, 991), (998, 499), (1006, 503), (1013, 1013), (1022, 73), (1031, 1031), (1039, 1039), (1048, 131), (1057, 151), (1065, 71), (1074, 179), (1082, 541), (1091, 1091), (1099, 157), (1108, 277), (1117, 1117), (1126, 563), (1135, 227), (1143, 127), (1151, 1151), (1159, 61), (1168, 73), (1177, 107), (1186, 593), (1195, 239), (1203, 401), (1212, 101), (1220, 61), (1229, 1229), (1238, 619), (1246, 89), (1255, 251), (1264, 79), (1273, 67), (1282, 641), (1291, 1291), (1299, 433), (1308, 109), (1317, 439), (1324, 331), (1329, 443), (1338, 223), (1347, 449), (1356, 113), (1362, 227), (1371, 457), (1379, 197), (1388, 347), (1397, 127), (1405, 281), (1414, 101), (1423, 1423), (1432, 179), (1441, 131), (1448, 181), (1455, 97), (1464, 61), (1473, 491), (1481, 1481), (1490, 149), (1499, 1499), (1507, 137), (1516, 379), (1525, 61), (1533, 73), (1542, 257), (1549, 1549), (1557, 173)]
set_option maxRecDepth 16000 in
private theorem checked9 : covers 9 60 1550 64 markers9 := by decide +kernel

private def markers21 : List (ℕ × ℕ) := [(419, 419), (439, 439), (458, 229), (479, 479), (499, 499), (519, 173), (538, 269), (557, 557), (577, 577), (597, 199), (618, 103), (635, 127), (655, 131), (674, 337), (695, 139), (716, 179), (734, 367), (755, 151), (776, 97), (797, 797), (818, 409), (839, 839), (859, 859), (879, 293), (898, 449), (919, 919), (939, 313), (959, 137), (978, 163), (998, 499), (1019, 1019), (1039, 1039), (1059, 353), (1077, 359), (1097, 1097), (1117, 1117), (1138, 569), (1158, 193), (1179, 131), (1199, 109), (1217, 1217), (1238, 619), (1259, 1259), (1279, 1279), (1299, 433), (1319, 1319), (1339, 103), (1359, 151), (1379, 197), (1399, 1399), (1418, 709), (1439, 1439), (1459, 1459), (1478, 739), (1499, 1499), (1516, 379), (1535, 307), (1556, 389)]
set_option maxRecDepth 16000 in
private theorem checked21 : covers 21 93 1550 400 markers21 := by decide +kernel

theorem rough_witness {L c : ℕ} (l1 : 9≤L) (l2 : L≤31) (c1 : (L-1)^2≤c) (c2 : c≤1550) :
    ∃ y q : ℕ, c ≤ y ∧ y < c+L ∧ 3*L < q ∧ q.Prime ∧ q ∣ y := by
  by_cases sm : L ≤ 20
  · have lo : 64 ≤ c := (Nat.pow_le_pow_left (show 8 ≤ L-1 by omega) 2).trans c1
    obtain ⟨y,q,cly,upper,big,pr,dv⟩ := covers_sound markers9 checked9 lo c2
    exact ⟨y,q,cly,by omega,by omega,pr,dv⟩
  · have lo : 400 ≤ c := (Nat.pow_le_pow_left (show 20 ≤ L-1 by omega) 2).trans c1
    obtain ⟨y,q,cly,upper,big,pr,dv⟩ := covers_sound markers21 checked21 lo c2
    exact ⟨y,q,cly,by omega,by omega,pr,dv⟩

end HarmonicIntervals
end PartSmoothWitness

section PartSeparation
namespace HarmonicIntervals
open Finset Erdos288.NL5

theorem window_Icc {a k : ℕ} (hk : 0<k) :
    window a k = ∑ x ∈ Finset.Icc a (a+k-1), ((x:ℕ):ℚ)⁻¹ := by
  have same : Finset.Icc a (a+k-1) = Finset.Ico a (a+k) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [same,Finset.sum_Ico_eq_sum_range,window_sum]
  simp



theorem upper_prime_bound {a b c d n q y : ℕ} (sol : separated a b c d n)
    (hb : b ≤ 3*(d-c+1)) (hy : y∈Icc c d) (pr : q.Prime) (div : q ∣ y) :
    q ≤ 3*(d-c+1) := by
  by_contra! large
  have ha := sol.1
  have ab := sol.2.1
  have cd := sol.2.2.2.1
  have no (x : ℕ) (hx : x∈Icc a b) (qd : q∣x) : False := by
    have h := mem_Icc.mp hx
    have := Nat.le_of_dvd (by omega : 0<x) qd
    omega
  obtain ⟨x,hx,qd,_⟩ := matching sol pr hy div
    (fun z hz qz => uniq_of_short hz hy (by omega) qz div)
    (fun x hx _ _ qd _ => (no x hx qd).elim)
  exact no x hx qd

private theorem no_known_separated_short {a u c v : ℕ} (sep : a+u≤c) (short : u≤v)
    (listed : known a u c v) : False := by
  simp [known] at listed
  rcases listed with h | h | h | h | h | h | h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> omega

/-- In every solution with two disjoint, increasing positive intervals,
the earlier interval is strictly longer than the later interval. -/
theorem earlier_strictly_longer {a b c d n : ℕ} (sol : separated a b c d n) : d-c < b-a := by
  by_contra! short
  have lo := sol.1
  have ab := sol.2.1
  have bc := sol.2.2.1
  have cd := sol.2.2.2.1
  have hit := sol.2.2.2.2
  let L := d-c+1
  have L31 : L≤31 := short_length_31 sol short
  have sq : (L-1)^2 ≤ c := (short_structure sol short).2.1
  by_cases long : 9≤L
  · have small := short_start_1550 sol short long
    obtain ⟨y,q,hlo,hhi,gt,qp,div⟩ := rough_witness long L31 sq small
    have hmem : y∈Icc c d := mem_Icc.mpr ⟨hlo,by dsimp [L] at hhi; omega⟩
    exact (not_lt_of_ge (upper_prime_bound sol (Erdos288.short_lower_len_third _ _ _ _ _ sol short)
      hmem qp div)) gt
  · let u := b-a+1
    have u1 : 0<u := by dsimp [u]; omega
    have v1 : 0<L := by dsimp [L]; omega
    have earlier : a+u-1=b := by dsimp [u]; omega
    have later : c+L-1=d := by dsimp [L]; omega
    have eq : window a u + window c L = n := by rw [window_Icc u1,window_Icc v1,earlier,later]; exact hit
    have np : 0<n := by
      have vpos := window_pos (by omega : 0<c) v1
      have upos := window_pos lo u1
      have : (0:ℚ)<n := eq ▸ add_pos upos vpos
      exact_mod_cast this
    have uv : u≤L := by dsimp [u,L]; omega
    have known := classify_length_8 lo (by omega) u1 v1 np (by omega) (by omega) eq
    exact no_known_separated_short (by omega) uv known

end HarmonicIntervals
end PartSeparation

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R2.H1 := by
  intro a b c d n ha ab bc cd hit
  exact HarmonicIntervals.earlier_strictly_longer ⟨ha,ab,bc,cd,hit⟩
