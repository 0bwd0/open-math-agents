import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1
import Mathlib

/-!
Step OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction
OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.H1.R1.

Assume that no odd `m ≥ 15` which is not a prime power has `σ₁(m²) ∣ m² σ₀(m²)`. Let `n` be in
A001599 (so `σ₁(n) ∣ n σ₀(n)`), odd, not a prime power and a square. Then `n = 1`.

Proof. Write `n = m * m`. Then `m` is odd, and `m` is not a prime power, since otherwise `m²`
would be one. If `m < 15`, then `m` is one of `1, 3, 5, 7, 9, 11, 13`, and all of these except `1`
are prime powers, so `m = 1` and `n = 1`. If `m ≥ 15`, the assumption contradicts
`σ₁(m²) ∣ m² σ₀(m²)`.
-/

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1.H1 := by
  intro hyp n hA hodd hpp _ hsq
  obtain ⟨m, rfl⟩ := hsq
  have hmodd : Odd m := (Nat.odd_mul.mp hodd).1
  have hmpp : ¬ IsPrimePow m := by
    intro h
    apply hpp
    have h2 := h.pow two_ne_zero
    rwa [sq] at h2
  rcases Nat.lt_or_ge m 15 with hlt | hge
  · -- An odd `m < 15` other than `1` is a prime power.
    interval_cases m
    · exact absurd hmodd (by decide)
    · rfl
    · exact absurd hmodd (by decide)
    · exact absurd Nat.prime_three.isPrimePow hmpp
    · exact absurd hmodd (by decide)
    · exact absurd Nat.prime_five.isPrimePow hmpp
    · exact absurd hmodd (by decide)
    · exact absurd Nat.prime_seven.isPrimePow hmpp
    · exact absurd hmodd (by decide)
    · exact absurd (⟨3, 2, Nat.prime_three.prime, two_pos, rfl⟩ : IsPrimePow 9) hmpp
    · exact absurd hmodd (by decide)
    · exact absurd Nat.prime_eleven.isPrimePow hmpp
    · exact absurd hmodd (by decide)
    · exact absurd (Nat.Prime.isPrimePow (by norm_num : Nat.Prime 13)) hmpp
    · exact absurd hmodd (by decide)
  · exfalso
    apply hyp m hge hmodd hmpp
    rw [sq]
    unfold OeisA1599.A at hA
    exact hA.2
