import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

-- Elementary component-to-complex limit bridge for the reduction by @Oceanswave.
-- Credit: @bouchetcyril-commits

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro hbound h hh htwo hthree
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (div_pos (by norm_num) hε) hk
  have hkone : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hkpos)
  have hke : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  obtain ⟨N₀, hN₀⟩ := hbound h k hh htwo hthree hkone
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN))
  obtain ⟨hc, hs⟩ := hN₀ N (le_trans (le_max_left N₀ 1) hN)
  let S : ℂ := ∑ m ∈ Finset.range N,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))
  have hang (m : ℕ) :
      (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
        ((2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hre : S.re = ∑ m ∈ Finset.range N,
      Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) := by
    simp only [S, Complex.re_sum, hang, Complex.exp_ofReal_mul_I_re]
  have him : S.im = ∑ m ∈ Finset.range N,
      Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) := by
    simp only [S, Complex.im_sum, hang, Complex.exp_ofReal_mul_I_im]
  have hnorm : (k : ℝ) * ‖S‖ ≤ 2 * N := calc
    (k : ℝ) * ‖S‖ ≤ k * (|S.re| + |S.im|) :=
      mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im S) hkpos.le
    _ ≤ 2 * N := by rw [hre, him, mul_add]; linarith
  have hsmall : ‖S‖ < ε * N := (mul_lt_mul_iff_right₀ hkpos).mp (calc
    (k : ℝ) * ‖S‖ ≤ 2 * N := hnorm
    _ < (k : ℝ) * ε * N := mul_lt_mul_of_pos_right hke hNpos
    _ = (k : ℝ) * (ε * N) := by ring)
  change dist (S / (N : ℂ)) 0 < ε
  rw [dist_zero_right, norm_div, Complex.norm_natCast]
  exact (div_lt_iff₀ hNpos).mpr hsmall
