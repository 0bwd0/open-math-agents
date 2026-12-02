import OMAReductions.R_oeis_a309581_R1
import Mathlib

/-!
Step oeis-a309581.R1.H1: every prime `p ≡ 3 (mod 8)` has exactly two zeros of the Pell numbers
in a fundamental period modulo `p`.

Proof. Write `u n` for the Pell number `P n` modulo `p`.
* Frobenius: in `R = (ZMod p)[s]/(s ^ 2 - 2)`, `(1 + s) ^ n = (u (n + 1) - u n) + u n s`. Since `2`
  is not a square modulo `p` (as `p ≡ 3 (mod 8)`), Euler's criterion gives `s ^ p = -s`, so
  `(1 + s) ^ (p + 1) = (1 - s) (1 + s) = -1`. As `s` is not in `ZMod p`, comparing coefficients
  gives `u (p + 1) = 0` and `u (p + 2) = -1`.
* Let `α` be the first positive zero and `c = u (α + 1)`. The addition formula gives
  `u (q α + r) = c ^ q u r`, Cassini gives `c ^ 2 = (-1) ^ α`, and the zeros are the multiples of
  `α`. So `α ∣ p + 1` and `c ^ ((p + 1) / α) = u (p + 2) = -1`.
* If `α` were odd then `4 ∣ (p + 1) / α` and `c ^ 4 = 1`, so `c ^ ((p + 1) / α) = 1`; hence `α` is
  even, `c ^ 2 = 1`, and `c ≠ 1`, so `c = -1`.
* Then `u (k α + 1) = (-1) ^ k`, so the period is `2 α` and its zeros are `0` and `α`.
-/

namespace OMA.A309581R1H1Proof

open OMA.S_oeis_a309581

theorem pell_rec (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := rfl

/-- The addition formula `P (m + n + 1) = P (m + 1) P (n + 1) + P m P n`. -/
theorem pell_add (n : ℕ) : ∀ m : ℕ,
    pell (m + n + 1) = pell (m + 1) * pell (n + 1) + pell m * pell n
  | 0 => by simp [pell]
  | 1 => by
    rw [show 1 + n + 1 = n + 2 by ring, pell_rec]
    simp [pell]
  | m + 2 => by
    have h1 := pell_add n m
    have h2 := pell_add n (m + 1)
    have r1 : pell (m + 2 + n + 1) = 2 * pell (m + 1 + n + 1) + pell (m + n + 1) := by
      rw [show m + 2 + n + 1 = (m + n + 1) + 2 by ring,
        show m + 1 + n + 1 = (m + n + 1) + 1 by ring]
      exact pell_rec _
    have r2 : pell (m + 2 + 1) = 2 * pell (m + 1 + 1) + pell (m + 1) := pell_rec (m + 1)
    have r3 : pell (m + 1 + 1) = pell (m + 2) := rfl
    rw [r1, h1, h2, r2, r3, pell_rec m]
    ring

/-- Cassini's identity for the Pell numbers. -/
theorem cassini (n : ℕ) :
    (pell (n + 1) : ℤ) ^ 2 - (pell (n + 2) : ℤ) * pell n = (-1) ^ n := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    have e1 : (pell (n + 1 + 2) : ℤ) = 2 * pell (n + 2) + pell (n + 1) := by
      exact_mod_cast pell_rec (n + 1)
    have e2 : (pell (n + 2) : ℤ) = 2 * pell (n + 1) + pell n := by
      exact_mod_cast pell_rec n
    rw [show n + 1 + 1 = n + 2 by ring, e1, pow_succ]
    rw [e2] at ih ⊢
    linear_combination -ih

variable {p : ℕ}

/-- The Pell numbers modulo `p`. -/
def u (p n : ℕ) : ZMod p := (pell n : ZMod p)

theorem u_rec (n : ℕ) : u p (n + 2) = 2 * u p (n + 1) + u p n := by
  simp only [u, pell_rec n]
  push_cast
  ring

theorem u_add (m n : ℕ) : u p (m + n + 1) = u p (m + 1) * u p (n + 1) + u p m * u p n := by
  simp only [u, pell_add n m]
  push_cast
  ring

theorem u_cassini (n : ℕ) : u p (n + 1) ^ 2 - u p (n + 2) * u p n = (-1) ^ n := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (cassini n)
  simp only [u]
  push_cast at h
  exact h

theorem u_zero : u p 0 = 0 := by simp [u, pell]

theorem u_one : u p 1 = 1 := by simp [u, pell]

/-- After a zero at `a`, the sequence restarts scaled by `u (a + 1)`. -/
theorem shift {a : ℕ} (ha : u p a = 0) (n : ℕ) : u p (a + n) = u p (a + 1) * u p n := by
  cases n with
  | zero => simp [ha, u_zero]
  | succ k =>
    rw [show a + (k + 1) = a + k + 1 by ring, u_add, ha]
    ring

theorem shift_mul {a : ℕ} (ha : u p a = 0) (q r : ℕ) :
    u p (q * a + r) = u p (a + 1) ^ q * u p r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * a + r = a + (q * a + r) by ring, shift ha, ih]
    ring

/-- `c ≠ 0` at a zero: Cassini gives `u (a + 1) ^ 2 = (-1) ^ a`. -/
theorem sq_at_zero {a : ℕ} (ha : u p a = 0) : u p (a + 1) ^ 2 = (-1) ^ a := by
  have h := u_cassini (p := p) a
  rw [ha, mul_zero, sub_zero] at h
  exact h

theorem ne_zero_at_zero [Fact p.Prime] {a : ℕ} (ha : u p a = 0) : u p (a + 1) ≠ 0 := by
  intro h0
  have h := sq_at_zero ha
  rw [h0] at h
  have : ((-1 : ZMod p) ^ a) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact this (by rw [← h]; ring)

theorem zmod_two_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem u_eq_zero_iff (n : ℕ) : u p n = 0 ↔ p ∣ pell n := by
  simp only [u]
  exact ZMod.natCast_eq_zero_iff _ _


/-- Frobenius in `(ZMod p)[√2]`: if `2` is not a square modulo the odd prime `p`, then
`u (p + 1) = 0` and `u (p + 2) = -1`. -/
theorem frobenius (hp : p.Prime) (hp2 : p ≠ 2) (hns : ¬ IsSquare (2 : ZMod p)) :
    u p (p + 1) = 0 ∧ u p (p + 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  set f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C 2 with hf
  have hdeg : f.degree ≠ 0 := by
    rw [hf, Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  have hinj : Function.Injective (AdjoinRoot.of f) := AdjoinRoot.of.injective_of_degree_ne_zero hdeg
  have : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (by rw [AdjoinRoot.algebraMap_eq]; exact hinj) p
  set s := AdjoinRoot.root f with hs
  set of := AdjoinRoot.of f with hof
  have hs2 : s ^ 2 = of 2 := by
    have h := AdjoinRoot.eval₂_root f
    rw [hf] at h
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
    exact sub_eq_zero.mp h
  have hs2' : s ^ 2 = 2 := by rw [hs2]; exact map_ofNat of 2
  -- the powers of `1 + s`
  have hpow : ∀ n : ℕ, (1 + s) ^ n = of (u p (n + 1) - u p n) + of (u p n) * s := by
    intro n
    induction n with
    | zero => simp [u_zero, u_one]
    | succ n ih =>
      rw [pow_succ, ih, show n + 1 + 1 = n + 2 by ring, u_rec]
      simp only [map_sub, map_add, map_mul, map_ofNat]
      linear_combination (of (u p n)) * hs2'
  -- `2 ^ (p / 2) = -1`
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have heuler : (2 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h2ne with h | h
    · exact absurd ((ZMod.euler_criterion p h2ne).mpr h) hns
    · exact h
  have hodd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_two_or_odd
    omega
  have hsp : s ^ p = -s := by
    calc s ^ p = s ^ (2 * (p / 2) + 1) := by rw [← hodd]
      _ = -s := by
        rw [pow_succ, pow_mul, hs2, ← map_pow, heuler, map_neg, map_one]
        ring
  have hfrob : (1 + s) ^ (p + 1) = of (-1) := by
    rw [pow_succ, add_pow_char, one_pow, hsp, map_neg, map_one]
    linear_combination (-1 : AdjoinRoot f) * hs2'
  rw [hpow, show p + 1 + 1 = p + 2 by ring] at hfrob
  -- compare coefficients: `s` is not in `ZMod p`
  have hu : u p (p + 1) = 0 := by
    by_contra hne
    apply hns
    set k := (-1 - (u p (p + 2) - u p (p + 1))) / u p (p + 1) with hk
    have hsk : s = of k := by
      have h1 : of (u p (p + 1)) * s = of (-1 - (u p (p + 2) - u p (p + 1))) := by
        rw [map_sub, ← hfrob]
        ring
      have h2 : of (u p (p + 1)) * of (u p (p + 1))⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      calc s = of (u p (p + 1))⁻¹ * (of (u p (p + 1)) * s) := by
            rw [← mul_assoc, mul_comm (of (u p (p + 1))⁻¹), h2, one_mul]
        _ = of k := by rw [h1, ← map_mul, hk, div_eq_mul_inv, mul_comm]
    refine ⟨k, hinj ?_⟩
    rw [map_mul, ← hsk, ← sq, hs2]
  refine ⟨hu, ?_⟩
  rw [hu, map_zero, zero_mul, add_zero] at hfrob
  have := hinj hfrob
  rw [sub_zero] at this
  exact this

theorem main_h1 (hp : p.Prime) (h3 : p % 8 = 3) : zeros p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  obtain ⟨hzero, hneg⟩ := frobenius hp hp2 hns
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hone : (1 : ZMod p) ≠ -1 := by
    intro h
    exact htwo (by linear_combination h)
  -- the first positive zero
  have hex : ∃ k, 0 < k ∧ p ∣ pell k := ⟨p + 1, by omega, (u_eq_zero_iff _).mp hzero⟩
  set α := Nat.find hex with hα
  have hαspec := Nat.find_spec hex
  have hαpos : 0 < α := hαspec.1
  have huα : u p α = 0 := (u_eq_zero_iff α).mpr hαspec.2
  have hαmin : ∀ k, 0 < k → k < α → u p k ≠ 0 := by
    intro k hk hkα hk0
    exact Nat.find_min hex hkα ⟨hk, (u_eq_zero_iff k).mp hk0⟩
  set c := u p (α + 1) with hc
  have hc0 : c ≠ 0 := ne_zero_at_zero huα
  have hmult : ∀ i, u p i = 0 → α ∣ i := by
    intro i hi
    have hdm := Nat.div_add_mod i α
    have hshift := shift_mul huα (i / α) (i % α)
    rw [mul_comm (i / α) α, hdm, hi] at hshift
    have hr : u p (i % α) = 0 := by
      rcases mul_eq_zero.mp hshift.symm with h | h
      · exact absurd (pow_eq_zero_iff'.mp h).1 hc0
      · exact h
    by_contra hnd
    have hpos : 0 < i % α := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    exact hαmin _ hpos (Nat.mod_lt _ hαpos) hr
  have hmulone : ∀ k, u p (k * α + 1) = c ^ k := by
    intro k
    rw [shift_mul huα k 1, u_one, mul_one]
  -- `c ^ ((p + 1) / α) = -1`
  obtain ⟨q, hq⟩ := hmult (p + 1) hzero
  have hcq : c ^ q = -1 := by
    rw [← hmulone, mul_comm, ← hq, ← hneg]
  have hc2 := sq_at_zero huα
  rw [← hc] at hc2
  -- `α` is even
  have hαeven : Even α := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hc2
    have h4 : 4 ∣ q := by
      have h4p : 4 ∣ α * q := by rw [← hq]; omega
      have hcop : Nat.Coprime 4 α := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 ((Nat.coprime_two_left).mpr hodd)
      exact hcop.dvd_of_dvd_mul_left h4p
    obtain ⟨r, hr⟩ := h4
    have : c ^ q = 1 := by
      rw [hr, pow_mul, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
      ring
    exact hone (this.symm.trans hcq)
  rw [hαeven.neg_one_pow] at hc2
  -- `c = -1`
  have hcneg : c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by ring_nf; rw [hc2]; ring
    rcases mul_eq_zero.mp this with h | h
    · have hc1 : c = 1 := sub_eq_zero.mp h
      rw [hc1, one_pow] at hcq
      exact absurd hcq hone
    · exact eq_neg_of_add_eq_zero_left h
  -- the period is `2 α`
  set S := {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} with hS
  have h2αS : 2 * α ∈ S := by
    refine ⟨by omega, ?_, ?_⟩
    · have := shift_mul huα 2 0
      rw [add_zero, u_zero, mul_zero] at this
      exact (u_eq_zero_iff _).mp this
    · have h1 : u p (2 * α + 1) = 1 := by rw [hmulone, hc2]
      have h1' : ((pell (2 * α + 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_one]
        exact h1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'
  have hSmin : ∀ s ∈ S, 2 * α ≤ s := by
    rintro s ⟨hs0, hsd, hs1⟩
    obtain ⟨k, hk⟩ := hmult s ((u_eq_zero_iff s).mpr hsd)
    have hus : u p (s + 1) = 1 := by
      simp only [u]
      rw [← ZMod.natCast_mod, hs1, ZMod.natCast_mod, Nat.cast_one]
    rw [hk, mul_comm, hmulone, hcneg] at hus
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk
        omega
      · exact h
    have hkeven : Even k := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at hus
      exact hone hus.symm
    have hk2 : 2 ≤ k := by
      obtain ⟨r, hr⟩ := hkeven
      omega
    rw [hk]
    nlinarith
  have hper : period p = 2 * α :=
    le_antisymm (Nat.sInf_le h2αS) (le_csInf ⟨_, h2αS⟩ hSmin)
  -- the zeros in the period are `0` and `α`
  have hset : (Finset.range (period p)).filter (fun i => p ∣ pell i) = {0, α} := by
    rw [hper]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hid⟩
      obtain ⟨k, hk⟩ := hmult i ((u_eq_zero_iff i).mpr hid)
      have hk2 : k < 2 := by
        by_contra hge
        rw [not_lt] at hge
        have : α * 2 ≤ α * k := Nat.mul_le_mul_left α hge
        omega
      interval_cases k
      · left
        simpa using hk
      · right
        simpa using hk
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp [pell]⟩
      · exact ⟨by omega, (u_eq_zero_iff _).mp huα⟩
  unfold zeros
  rw [hset, Finset.card_pair (by omega)]

end OMA.A309581R1H1Proof

theorem OMA.solution : OMA.R_oeis_a309581_R1.H1 := fun _ hp h3 =>
  OMA.A309581R1H1Proof.main_h1 hp h3
