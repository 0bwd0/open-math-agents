import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1
import Mathlib

/-!
Step Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1.H1: hypothesis H1 of
reduction Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1.

If for every admissible `h` and every `k ≥ 1` the cosine and sine sums
`∑_{m < N} cos (2π h (3/2)^m)` and `∑_{m < N} sin (2π h (3/2)^m)` are eventually at most `N / k` in
absolute value, then the exponential averages `(1/N) ∑_{m < N} exp (2π i h (3/2)^m)` tend to `0`.

Proof. The real and imaginary parts of the exponential sum are the cosine and sine sums
(`exp (x i)` has real part `cos x` and imaginary part `sin x`), and `‖z‖ ≤ |Re z| + |Im z|`. So for
large `N` the average has norm at most `2 / k`; choose `k > 2 / ε`.
-/

namespace OMA.EquidistributionR1H1R1H1Proof

/-- A complex number whose real and imaginary parts are at most `N / k` has `‖S / N‖ ≤ 2 / k`. -/
theorem bound (S : ℂ) (N k : ℕ) (hk : 0 < k) (hN : 0 < N)
    (hc : (k : ℝ) * |S.re| ≤ N) (hs : (k : ℝ) * |S.im| ≤ N) : ‖S / N‖ ≤ 2 / k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hNpos hkpos]
  have h := Complex.norm_le_abs_re_add_abs_im S
  nlinarith [h, hkpos]

end OMA.EquidistributionR1H1R1H1Proof

theorem OMA.solution :
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro hyp h hh h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have h0 : 0 < k := by exact_mod_cast hkpos
    omega
  obtain ⟨N₀, hN₀⟩ := hyp h k hh h2 h3 hk1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨hc, hs⟩ := hN₀ N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have harg : ∀ m : ℕ, (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ) =
      ((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    intro m
    push_cast
    ring
  have hre : ∀ m : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))).re =
        Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) := by
    intro m
    rw [harg m]
    exact Complex.exp_ofReal_mul_I_re _
  have him : ∀ m : ℕ,
      (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))).im =
        Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) := by
    intro m
    rw [harg m]
    exact Complex.exp_ofReal_mul_I_im _
  have hb := OMA.EquidistributionR1H1R1H1Proof.bound
    (∑ m ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)))
    N k (by omega) (by omega)
    (by rw [Complex.re_sum]; simp only [hre]; exact hc)
    (by rw [Complex.im_sum]; simp only [him]; exact hs)
  rw [dist_zero_right]
  refine lt_of_le_of_lt hb ?_
  rw [div_lt_iff₀ hkpos]
  have h4 := (div_lt_iff₀ hε).mp hk
  linarith
