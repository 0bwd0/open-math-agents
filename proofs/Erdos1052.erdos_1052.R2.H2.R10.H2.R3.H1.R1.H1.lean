import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
import Mathlib

/-!
# A prime divisor of `2^a + 1` has `v₂(1 + p) ≤ 2`

If `p` is prime and `p ∣ 2^a + 1`, then `8 ∤ 1 + p`, i.e. the `2`-adic valuation of `1 + p` is at
most `2`. This is hypothesis `H1` of the merged reduction
`Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1`.

Proof of the modular input (Mathlib only): in `ZMod p`, `2^a = -1`. If `8 ∣ 1 + p` then
`p % 8 = 7`, hence `p % 4 = 3`, so `2` is a square modulo `p` (`ZMod.exists_sq_eq_two_iff`) and
`-1 = (x^a)^2` is a square, contradicting `ZMod.exists_sq_eq_neg_one_iff`.

The rest is `Nat.factorization` plumbing: `8 ∣ n ↔ 3 ≤ n.factorization 2` for `n ≠ 0`, via
`Nat.factorization_le_iff_dvd` and `Nat.Prime.factorization_pow`.
-/

theorem Indep1052.not_eight_dvd (a p : ℕ) (hp : p.Prime) (hdiv : p ∣ 2 ^ a + 1) :
    ¬ (8 ∣ 1 + p) := by
  intro h8
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h8
  have hp8 : p % 8 = 7 := by
    have h0 : (p + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by omega)
    rw [Nat.add_mod] at h0
    simp only [Nat.reduceMod] at h0
    have hd : 8 ∣ p % 8 + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      exact h0
    obtain ⟨k, hk⟩ := hd
    have hlt : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    omega
  have hp4 : p % 4 = 3 := by
    rw [← Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 8), hp8]
  haveI : Fact p.Prime := ⟨hp⟩
  have hneg : ((2 : ZMod p)) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdiv
    push_cast at h0
    linear_combination h0
  have hsq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
  have hsqm1 : IsSquare (-1 : ZMod p) := by
    obtain ⟨x, hx⟩ := hsq
    exact ⟨x ^ a, by rw [← mul_pow, ← hx, hneg]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsqm1 hp4

theorem Indep1052.eight_dvd_iff_factorization (n : ℕ) (hn : n ≠ 0) :
    (8 ∣ n) ↔ 3 ≤ n.factorization 2 := by
  have h8fac : (8 : ℕ).factorization = Finsupp.single 2 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
  rw [← Nat.factorization_le_iff_dvd (by norm_num : (8 : ℕ) ≠ 0) hn, h8fac]
  exact ⟨fun h => Finsupp.single_le_iff.mp h, fun h => Finsupp.single_le_iff.mpr h⟩

/-- Hypothesis `H1` of `Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1`, verbatim. -/
theorem Indep1052.factorization_two_le_two :
    ∀ a p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → (1 + p).factorization 2 ≤ 2 := by
  intro a p hp hdiv
  by_contra h
  push Not at h
  exact Indep1052.not_eight_dvd a p hp hdiv
    ((Indep1052.eight_dvd_iff_factorization (1 + p) (by omega)).mpr h)

/-- The same statement at top level, in exactly the shape requested (copy-paste ready). -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 :=
  Indep1052.factorization_two_le_two

