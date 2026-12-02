import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1
import Mathlib

/-!
Step Erdos87.erdos_87.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction
Erdos87.erdos_87.parts.i.R1.H2.R1.

The reduction states Erdős #87 (i) with integer ratios `(m - 1) / m` in place of `1 - ε`.
This step converts back: if for every `m ≥ 2` and all large `k`,
`m ^ k * |V| ≤ (m - 1) ^ k * R(k)` implies `(m - 1) ^ k * R(k) < m ^ k * R(G)`, then for every
`0 < ε < 1` and all large `k`, `|V| ≤ (1 - ε) ^ k * R(k)` implies `R(G) > (1 - ε) ^ k * R(k)`.

Proof. Take `m = ⌈1/ε⌉ + 1`, so `m ≥ 2` and `ε * m ≥ 1`. Then `0 ≤ m * (1 - ε) ≤ m - 1`, so
`m ^ k * (1 - ε) ^ k ≤ (m - 1) ^ k`. Multiplying `|V| ≤ (1 - ε) ^ k * R(k)` by `m ^ k` gives the
integer premise, and the conclusion `(m - 1) ^ k * R(k) < m ^ k * R(G)` gives
`m ^ k * ((1 - ε) ^ k * R(k)) < m ^ k * R(G)`; divide by `m ^ k > 0`.
-/

namespace OMA.Erdos87PartsIR1H2R1H1Proof

/-- The numeric core of the conversion. -/
theorem key (ε : ℝ) (hε1 : ε < 1) (m k v r g : ℕ) (hm : 1 ≤ ε * m) (hm1 : 1 ≤ m)
    (hV : (v : ℝ) ≤ (1 - ε) ^ k * r)
    (himp : m ^ k * v ≤ (m - 1) ^ k * r → (m - 1) ^ k * r < m ^ k * g) :
    (g : ℝ) > (1 - ε) ^ k * r := by
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hbase0 : 0 ≤ (m : ℝ) * (1 - ε) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  have hbase : (m : ℝ) * (1 - ε) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [hm']
    nlinarith
  have hpow : ((m : ℝ) * (1 - ε)) ^ k ≤ ((m - 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ hbase0 hbase k
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hmpos k
  have h1 : (m : ℝ) ^ k * ((1 - ε) ^ k * r) ≤ ((m - 1 : ℕ) : ℝ) ^ k * r := by
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hpow hr0
  have hnat : m ^ k * v ≤ (m - 1) ^ k * r := by
    have h2 : (m : ℝ) ^ k * v ≤ ((m - 1 : ℕ) : ℝ) ^ k * r :=
      le_trans (mul_le_mul_of_nonneg_left hV hmk.le) h1
    exact_mod_cast h2
  have h3 : ((m - 1 : ℕ) : ℝ) ^ k * r < (m : ℝ) ^ k * g := by
    exact_mod_cast himp hnat
  have h4 : (m : ℝ) ^ k * ((1 - ε) ^ k * r) < (m : ℝ) ^ k * g := lt_of_le_of_lt h1 h3
  exact lt_of_mul_lt_mul_left h4 hmk.le

/-- The choice `m = ⌈1/ε⌉ + 1` satisfies `ε * m ≥ 1`. -/
theorem one_le_mul (ε : ℝ) (hε : 0 < ε) : 1 ≤ ε * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
  have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hε] at hc
  push_cast
  nlinarith

end OMA.Erdos87PartsIR1H2R1H1Proof

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  have hpos : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk V _ G hχ hfree hV => ?_⟩
  exact OMA.Erdos87PartsIR1H2R1H1Proof.key ε hε1 (⌈1 / ε⌉₊ + 1) k _ _ _
    (OMA.Erdos87PartsIR1H2R1H1Proof.one_le_mul ε hε) (by omega) hV (hK k hk V G hχ hfree)
