import OMAStatements.S_mo_250634
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of MathOverflow 250634

We refute the existence of an almost-everywhere uniform convergence rate in the rotation parameter
`θ ∈ [0, 1]` for Birkhoff rotation averages of continuous 1-periodic observables.

Take `f(t) = cos(2π t)` and `x = 0`. Then `f` is continuous, 1-periodic, and satisfies
`∫ t in 0..1, f t = 0`. For every `N > 0`, the map `θ ↦ rotationAverage f N θ 0` is continuous
and evaluates to `1` at `θ = 0`, so it exceeds `1/2` on some open interval `(0, r) ⊆ [0, 1]` of
positive Lebesgue measure. Hence any almost-everywhere upper bound `b N` satisfies `1/2 ≤ b N` for
all `N > 0`, contradicting `b N → 0`.
-/

namespace OMA.S_mo_250634

open Filter MeasureTheory Set

private theorem not_main :
    ¬ (∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        ∀ x : ℝ, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
          ∀ N : ℕ, 0 < N →
            ∀ᵐ θ ∂(volume.restrict (Icc (0 : ℝ) 1)),
              |rotationAverage f N θ x - ∫ t in (0 : ℝ)..1, f t| ≤ b N) := by
  intro h
  let f : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * t)
  have hf_cont : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hf_per : Function.Periodic f 1 := by
    intro t
    change Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t)
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  obtain ⟨b, hb_tend, hb_ae⟩ := h f hf_cont hf_per 0
  have hint : ∫ t in (0 : ℝ)..1, f t = 0 := by
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.sin (2 * Real.pi * s) / (2 * Real.pi)) (f t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
          (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t :=
        (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t (hasDerivAt_const_mul (2 * Real.pi))
      have h2 := h1.div_const (2 * Real.pi)
      rwa [mul_div_cancel_right₀ _ hpi] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 1)]
    rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, sub_self]
  have hb_ge : ∀ N : ℕ, 0 < N → (1 / 2 : ℝ) ≤ b N := by
    intro N hN
    let g : ℝ → ℝ := fun θ => rotationAverage f N θ 0
    have hg_cont : Continuous g := by
      unfold g rotationAverage
      refine (continuous_finsetSum (Finset.range N) fun j _ => ?_).div_const (N : ℝ)
      exact hf_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hg0 : g 0 = 1 := by
      simp only [g, rotationAverage, f, mul_zero, add_zero, Real.cos_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_pos.mpr hN).ne'
    have hmem : g ⁻¹' Ioi (1 / 2 : ℝ) ∈ nhds (0 : ℝ) := by
      have h1 : Ioi (1 / 2 : ℝ) ∈ nhds (g 0) := Ioi_mem_nhds (by rw [hg0]; norm_num)
      exact hg_cont.continuousAt.preimage_mem_nhds h1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
    let r : ℝ := min δ 1
    have hr_pos : 0 < r := lt_min hδ_pos zero_lt_one
    have hr_le_δ : r ≤ δ := min_le_left δ 1
    have hr_le_one : r ≤ 1 := min_le_right δ 1
    have hsub_Icc : Ioo (0 : ℝ) r ⊆ Icc (0 : ℝ) 1 := by
      intro θ hθ
      exact ⟨le_of_lt hθ.1, le_trans (le_of_lt hθ.2) hr_le_one⟩
    by_contra hlt
    have hb_lt : b N < 1 / 2 := not_le.mp hlt
    have hsub_bad : Ioo (0 : ℝ) r ⊆
        {θ : ℝ | ¬ |rotationAverage f N θ 0 - ∫ t in (0 : ℝ)..1, f t| ≤ b N} := by
      intro θ hθ
      have hθ_ball : θ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
        exact lt_of_lt_of_le hθ.2 hr_le_δ
      have hg_gt : (1 / 2 : ℝ) < g θ := hball hθ_ball
      have hg_pos : 0 < g θ := by linarith
      change ¬ |g θ - ∫ t in (0 : ℝ)..1, f t| ≤ b N
      rw [hint, sub_zero, abs_of_pos hg_pos]
      linarith
    have hnull_bad : (volume.restrict (Icc (0 : ℝ) 1))
        {θ : ℝ | ¬ |rotationAverage f N θ 0 - ∫ t in (0 : ℝ)..1, f t| ≤ b N} = 0 :=
      ae_iff.mp (hb_ae N hN)
    have hnull_Ioo : (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) r) = 0 :=
      measure_mono_null hsub_bad hnull_bad
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub_Icc,
      Real.volume_Ioo, sub_zero] at hnull_Ioo
    have hpos_Ioo : (0 : ENNReal) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr_pos
    rw [hnull_Ioo] at hpos_Ioo
    exact lt_irrefl 0 hpos_Ioo
  have hev : ∀ᶠ N in atTop, b N < (1 / 2 : ℝ) :=
    hb_tend.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  have h1 := hb_ge (max N₀ 1) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have h2 := hN₀ (max N₀ 1) (le_max_left N₀ 1)
  linarith

end OMA.S_mo_250634

/-- Disproof of MathOverflow 250634 via `f(t) = cos(2π t)` and `x = 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) :=
  OMA.S_mo_250634.not_main
