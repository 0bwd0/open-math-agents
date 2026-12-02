import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1
import Mathlib

/-!
Step Erdos52.erdos_52.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos52.erdos_52.R3.H1.R1.H2.R1.

Statement. Suppose that for every `m ≥ 3` there is `D ≥ 1` with
`A.card ^ (2 * m - 1) ≤ (D * (A * A).card) ^ m` for every finite set `A` of positive integers
with gcd `1`, `(A + A).card ^ 2 ≤ A.card ^ 3` and `A.card ^ 5 ≤ addEnergy A A ^ 2`. Then for
every `0 < ε < 1/2` there is `C > 0` with `C * A.card ^ (2 - ε) ≤ (A * A).card` for every such
`A` given by the real-power hypotheses `(A + A).card ≤ A.card ^ (3/2)` and
`A.card ^ (5/2) ≤ addEnergy A A`.

Proof. Take `m = ⌈1/ε⌉ + 3`, so `m ≥ 3` and `ε * m ≥ 1`, and let `D` be given by the hypothesis.
Put `C = 1 / D`. Squaring the two real hypotheses gives the natural-number ones, since
`(n ^ (3/2)) ^ 2 = n ^ 3` and `(n ^ (5/2)) ^ 2 = n ^ 5`. Write `n = A.card` and `p = (A * A).card`.
If `n = 0` the left side is `0`. Otherwise `n ≥ 1` and `(2 - ε) * m ≤ 2 * m - 1`, so
`(n ^ (2 - ε)) ^ m = n ^ ((2 - ε) * m) ≤ n ^ (2 * m - 1) ≤ (D * p) ^ m`, and taking `m`-th roots
gives `n ^ (2 - ε) ≤ D * p`, that is `C * n ^ (2 - ε) ≤ p`.
-/

namespace OMA.Erdos52R3H1R1H2R1H1Proof

/-- From `s ≤ n ^ (3/2)` over the reals to `s ^ 2 ≤ n ^ 3` over the naturals. -/
theorem sq_le_cube_of_rpow (s n : ℕ) (h : (s : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2)) : s ^ 2 ≤ n ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h2 : (s : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hs h 2
  have h3 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hn,
      ← Real.rpow_natCast (n : ℝ) 3]
    norm_num
  rw [h3] at h2
  exact_mod_cast h2

/-- From `n ^ (5/2) ≤ E` over the reals to `n ^ 5 ≤ E ^ 2` over the naturals. -/
theorem fifth_le_sq_of_rpow (n E : ℕ) (h : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (E : ℝ)) :
    n ^ 5 ≤ E ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hn _
  have h2 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤ (E : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h3 : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hn,
      ← Real.rpow_natCast (n : ℝ) 5]
    norm_num
  rw [h3] at h2
  exact_mod_cast h2

/-- The root-taking step: `n ^ (2 * m - 1) ≤ (D * p) ^ m` and `ε * m ≥ 1` give
`(1 / D) * n ^ (2 - ε) ≤ p`. -/
theorem bridge (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (m D n p : ℕ) (hm : 1 ≤ ε * m)
    (hm3 : 3 ≤ m) (hD : 1 ≤ D) (h : n ^ (2 * m - 1) ≤ (D * p) ^ m) :
    1 / (D : ℝ) * (n : ℝ) ^ (2 - ε) ≤ p := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hne : (2 - ε) ≠ 0 := by linarith
    rw [Nat.cast_zero, Real.zero_rpow hne, mul_zero]
    exact Nat.cast_nonneg p
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    have hk : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * m := by omega
      rw [Nat.cast_sub h1]
      push_cast
      ring
    have hexp : (2 - ε) * (m : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by
      rw [hk]
      linarith
    have h1 : ((n : ℝ) ^ (2 - ε)) ^ m ≤ (n : ℝ) ^ (2 * m - 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - ε)) m, ← Real.rpow_mul (Nat.cast_nonneg n),
        ← Real.rpow_natCast (n : ℝ) (2 * m - 1)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hexp
    have h2 : (n : ℝ) ^ (2 * m - 1) ≤ ((D : ℝ) * p) ^ m := by exact_mod_cast h
    have h3 : ((n : ℝ) ^ (2 - ε)) ^ m ≤ ((D : ℝ) * p) ^ m := h1.trans h2
    have hm0 : m ≠ 0 := by omega
    have h4 : (n : ℝ) ^ (2 - ε) ≤ (D : ℝ) * p :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm0).mp h3
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos, mul_comm]
    exact h4

/-- The choice `m = ⌈1/ε⌉ + 3` satisfies `ε * m ≥ 1`. -/
theorem one_le_mul_ceil (ε : ℝ) (hε : 0 < ε) : 1 ≤ ε * ((⌈1 / ε⌉₊ + 3 : ℕ) : ℝ) := by
  have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hε] at hc
  push_cast
  nlinarith

end OMA.Erdos52R3H1R1H2R1H1Proof

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H1 := by
  intro hfam ε hε hε2
  obtain ⟨D, hD1, hD⟩ := hfam (⌈1 / ε⌉₊ + 3) (by omega)
  refine ⟨1 / (D : ℝ), one_div_pos.mpr (Nat.cast_pos.mpr (by omega)), ?_⟩
  intro A hpos hgcd hs hE
  exact OMA.Erdos52R3H1R1H2R1H1Proof.bridge ε hε hε2 _ D _ _
    (OMA.Erdos52R3H1R1H2R1H1Proof.one_le_mul_ceil ε hε) (by omega) hD1
    (hD A hpos hgcd (OMA.Erdos52R3H1R1H2R1H1Proof.sq_le_cube_of_rpow _ _ hs)
      (OMA.Erdos52R3H1R1H2R1H1Proof.fifth_le_sq_of_rpow _ _ hE))
