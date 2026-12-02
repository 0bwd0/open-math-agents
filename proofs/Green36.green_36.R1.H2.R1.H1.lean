import OMAReductions.R_Green36_green_36_R1_H2_R1
import Mathlib

/-!
Step Green36.green_36.R1.H2.R1.H1: the natural-number power bounds give the real-exponent bounds.

For `d ≥ 1`, `x ^ d ≤ n ^ (2 * d + 1)` gives `x ≤ n ^ (2 + 1 / d)`, and
`n ^ (2 * d - 1) ≤ y ^ d` gives `n ^ (2 - 1 / d) ≤ y`: the `d`-th powers of `n ^ (2 + 1 / d)` and
`n ^ (2 - 1 / d)` are `n ^ (2 * d + 1)` and `n ^ (2 * d - 1)`, and `t ↦ t ^ d` is monotone on
`[0, ∞)`. The same witnesses then satisfy the real-exponent statement.
-/

namespace OMA.Green36R1H2R1H1Proof

/-- The `d`-th power of `n ^ r` is `n ^ (r * d)`. -/
theorem rpow_pow (n : ℕ) (r : ℝ) (d : ℕ) :
    ((n : ℝ) ^ r) ^ d = (n : ℝ) ^ (r * d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]

theorem upper (x n d : ℕ) (hd : 1 ≤ d) (h : x ^ d ≤ n ^ (2 * d + 1)) :
    (x : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hy0 : 0 ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hexp : (2 + (1 : ℝ) / (d : ℝ)) * d = ((2 * d + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hyd : ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d + 1) := by
    rw [rpow_pow, hexp, Real.rpow_natCast]
  have hx : (x : ℝ) ^ d ≤ ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d := by
    rw [hyd]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by omega) hy0 hx

theorem lower (y n d : ℕ) (hd : 1 ≤ d) (h : n ^ (2 * d - 1) ≤ y ^ d) :
    (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ (y : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : (2 - (1 : ℝ) / (d : ℝ)) * d = ((2 * d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hyd : ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d - 1) := by
    rw [rpow_pow, hexp, Real.rpow_natCast]
  have hx : ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d ≤ (y : ℝ) ^ d := by
    rw [hyd]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg y) hx

end OMA.Green36R1H2R1H1Proof

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hN, hn, H, i1, i2, A, B, hH, hAB, hP⟩ := h d N hd
  refine ⟨n, hN, hn, H, i1, i2, A, B,
    OMA.Green36R1H2R1H1Proof.upper (Nat.card H) n d hd hH, fun i => ?_, hP⟩
  have := OMA.Green36R1H2R1H1Proof.lower ((A i).card * (B i).card) n d hd (hAB i)
  push_cast at this
  exact this
