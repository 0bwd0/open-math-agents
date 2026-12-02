import OMAReductions.R_oeis_a309581_R1
import Mathlib

/-!
Step oeis-a309581.R1.H2: a prime `p` with exactly two zeros of the Pell numbers in a
fundamental period modulo `p` satisfies `p ≡ 1` or `3 (mod 8)`.

Proof. Write `u n` for the Pell number `P n` modulo `p`. The addition formula
`P (m + n + 1) = P (m + 1) P (n + 1) + P m P n` gives, for the first positive zero `α` and
`c = u (α + 1)`, the shift rule `u (q α + r) = c ^ q u r`; Cassini's identity
`P (n + 1) ^ 2 - P (n + 2) P n = (-1) ^ n` gives `c ^ 2 = (-1) ^ α`, so `c ≠ 0` and the zeros are
exactly the multiples of `α`. Two zeros in the period `t` mean `t = 2 α` and `c ≠ 1`, so
`c ^ 2 = u (t + 1) = 1` and `c = -1`; then `α` is even (else `1 = -1`), say `α = 2 β`.
From `P (2 β) = P β (P (β + 1) + P (β - 1))` and `p ∤ P β` we get `u (β + 1) = u β`, so
`-1 = c = u (β + 1) ^ 2 + u β ^ 2 = 2 u β ^ 2`, i.e. `-2 = (2 u β) ^ 2` is a square modulo `p`,
which happens exactly when `p ≡ 1` or `3 (mod 8)`. (For `p = 2`, `c ≠ 0` and `c ≠ 1` cannot
both hold.)
-/

namespace OMA.A309581R1H2Proof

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

theorem main_h2 (hp : p.Prime) (hz : zeros p = 2) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  -- the period is positive and in its defining set
  set S := {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} with hS
  have ht0 : period p ≠ 0 := by
    intro h0
    simp [zeros, h0] at hz
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply ht0
    simp only [period]
    rw [← hS, hne, Nat.sInf_empty]
  have htS : period p ∈ S := Nat.sInf_mem hSne
  have htmin : ∀ s ∈ S, period p ≤ s := fun s hs => Nat.sInf_le hs
  set t := period p with ht
  obtain ⟨htpos, htdvd, htone⟩ := htS
  -- the zero set in the period has two elements, one of them positive
  set Z := (Finset.range t).filter (fun i => p ∣ pell i) with hZ
  have hZcard : Z.card = 2 := hz
  have h0Z : 0 ∈ Z := by simp [hZ, htpos, pell]
  obtain ⟨j, hjZ, hj0⟩ : ∃ j ∈ Z, j ≠ 0 := Finset.exists_mem_ne (by omega) 0
  have hjt : j < t := (Finset.mem_filter.mp hjZ).1 |> Finset.mem_range.mp
  have hjd : p ∣ pell j := (Finset.mem_filter.mp hjZ).2
  -- the first positive zero
  have hex : ∃ k, 0 < k ∧ p ∣ pell k := ⟨j, Nat.pos_of_ne_zero hj0, hjd⟩
  set α := Nat.find hex with hα
  have hαspec := Nat.find_spec hex
  have hαpos : 0 < α := hαspec.1
  have huα : u p α = 0 := (u_eq_zero_iff α).mpr hαspec.2
  have hαmin : ∀ k, 0 < k → k < α → u p k ≠ 0 := by
    intro k hk hkα hk0
    exact Nat.find_min hex hkα ⟨hk, (u_eq_zero_iff k).mp hk0⟩
  set c := u p (α + 1) with hc
  have hc0 : c ≠ 0 := ne_zero_at_zero huα
  -- zeros are multiples of `α`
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
  have hαt : α ≤ j := Nat.find_min' hex ⟨Nat.pos_of_ne_zero hj0, hjd⟩
  have hαlt : α < t := lt_of_le_of_lt hαt hjt
  -- the period is `2 α`
  have hu2α : u p (2 * α) = 0 := by
    have := shift_mul huα 2 0
    rw [add_zero, u_zero, mul_zero] at this
    exact this
  have ht2 : t ≤ 2 * α := by
    by_contra hlt
    rw [not_le] at hlt
    have hsub : ({0, α, 2 * α} : Finset ℕ) ⊆ Z := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact h0Z
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hαlt, (u_eq_zero_iff _).mp huα⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (u_eq_zero_iff _).mp hu2α⟩
    have hcard3 : ({0, α, 2 * α} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    have := Finset.card_le_card hsub
    omega
  have htα : t = 2 * α := by
    obtain ⟨k, hk⟩ := hmult t ((u_eq_zero_iff t).mpr htdvd)
    have hk2 : k = 2 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp_all
      · have : α * k ≤ α * 2 := by rw [← hk]; linarith
        have := Nat.le_of_mul_le_mul_left this hαpos
        omega
    rw [hk, hk2, mul_comm]
  -- `c ^ 2 = 1` and `c ≠ 1`, so `c = -1`
  have hut1 : u p (t + 1) = 1 := by
    simp only [u]
    rw [← ZMod.natCast_mod, htone, ZMod.natCast_mod, Nat.cast_one]
  have hc2 : c ^ 2 = 1 := by
    have := shift_mul huα 2 1
    rw [← htα, hut1, u_one, mul_one] at this
    exact this.symm
  have hc1 : c ≠ 1 := by
    intro h1
    have hαS : α ∈ S := by
      refine ⟨hαpos, (u_eq_zero_iff α).mp huα, ?_⟩
      have h1' : ((pell (α + 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [Nat.cast_one]
        exact h1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1'
    have := htmin α hαS
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases zmod_two_cases c with h | h
    · exact hc0 h
    · exact hc1 h
  have hcneg : c = -1 := by
    have h := hc2
    have : (c - 1) * (c + 1) = 0 := by ring_nf; rw [h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (sub_eq_zero.mp h') hc1
    · exact eq_neg_of_add_eq_zero_left h'
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : (p : ℕ) ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    exact hp2 this
  -- `α` is even
  have hαeven : Even α := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h := sq_at_zero huα
    rw [← hc, hc2, hodd.neg_one_pow] at h
    exact htwo (by linear_combination h)
  obtain ⟨β, hβ⟩ := hαeven
  have hβpos : 0 < β := by omega
  have huβ : u p β ≠ 0 := hαmin β hβpos (by omega)
  -- `u (β + 1) = u β`
  have hdouble : u p α = u p β * (u p (β + 1) + u p (β - 1)) := by
    have := u_add (p := p) (β - 1) β
    rw [show β - 1 + β + 1 = α by omega, show β - 1 + 1 = β by omega] at this
    rw [this]
    ring
  have hsum : u p (β + 1) + u p (β - 1) = 0 := by
    rw [huα] at hdouble
    rcases mul_eq_zero.mp hdouble.symm with h | h
    · exact absurd h huβ
    · exact h
  have hrec : u p (β + 1) = 2 * u p β + u p (β - 1) := by
    have := u_rec (p := p) (β - 1)
    rw [show β - 1 + 2 = β + 1 by omega, show β - 1 + 1 = β by omega] at this
    exact this
  have hequal : u p (β + 1) = u p β := by
    have h2 : 2 * (u p (β + 1) - u p β) = 0 := by
      linear_combination hsum + hrec
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h htwo
    · exact sub_eq_zero.mp h
  -- `c = 2 u β ^ 2 = -1`
  have hcβ : c = u p (β + 1) ^ 2 + u p β ^ 2 := by
    have := u_add (p := p) β β
    rw [show β + β + 1 = α + 1 by omega] at this
    rw [hc, this]
    ring
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 * u p β, ?_⟩
    rw [hequal] at hcβ
    have : (2 * u p β) * (2 * u p β) = 2 * c := by rw [hcβ]; ring
    rw [this, hcneg]
    ring
  exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

end OMA.A309581R1H2Proof

theorem OMA.solution : OMA.R_oeis_a309581_R1.H2 := fun _ hp hz =>
  OMA.A309581R1H2Proof.main_h2 hp hz
