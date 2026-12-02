import OMAReductions.R_Green36_green_36_R1_H2_R1

/-!
Proof of the integer-to-real exponent bridge for Green36.
Credit: @bouchetcyril-commits. The reductions are by @Oceanswave (PR137153).
Only the exponent conversion is proved; the existence hypothesis H2 is retained.
Mathlib supplies positivity, monotonicity and multiplication of real powers.
Context: Ben Green, 100 Open Problems, Problem 36, p.19,
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.36 .
-/

namespace Green36PowerBridge

private lemma upper (n d u : ℕ) (hd : 1 ≤ d)
    (h : u ^ d ≤ n ^ (2 * d + 1)) :
    (u : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : (2 + (1 : ℝ) / d) * d = ((2 * d + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
  apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg u)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) hdpos).mp
  rw [← Real.rpow_mul (Nat.cast_nonneg n), hexp,
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h

private lemma lower (n d v : ℕ) (hd : 1 ≤ d)
    (h : n ^ (2 * d - 1) ≤ v ^ d) :
    (n : ℝ) ^ (2 - (1 : ℝ) / d) ≤ v := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hexp : (2 - (1 : ℝ) / d) * d = ((2 * d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    push_cast
    field_simp
  apply (Real.rpow_le_rpow_iff
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg v) hdpos).mp
  rw [← Real.rpow_mul (Nat.cast_nonneg n), hexp,
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h

end Green36PowerBridge

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hN, hn, H, hgroup, hfinite, A, B, hupper, hlower, hprop⟩ := h d N hd
  refine ⟨n, hN, hn, H, hgroup, hfinite, A, B,
    Green36PowerBridge.upper n d (Nat.card H) hd hupper, ?_, hprop⟩
  intro i
  simpa only [Nat.cast_mul] using
    Green36PowerBridge.lower n d ((A i).card * (B i).card) hd (hlower i)
