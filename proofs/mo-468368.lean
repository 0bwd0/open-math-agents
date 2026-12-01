import OMAStatements.S_mo_468368
import Mathlib

open Filter Topology
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ _ A
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  have hb := spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) A
  constructor
  · intro h
    by_contra! hn
    have he : ∀ n : ℕ, 0 < n → ‖A ^ n‖ = ‖A‖ ^ n := by
      intro n hp
      exact le_antisymm (norm_pow_le A n) (hn n hp)
    have he' : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) = ENNReal.ofReal ‖A‖ := by
      filter_upwards [eventually_gt_atTop 0] with n hp
      rw [he n hp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg A)]
      simp [ne_of_gt hp]
    have hc : Tendsto (fun n : ℕ => ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ)))) atTop (𝓝 (ENNReal.ofReal ‖A‖)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [he'] with n hn' using hn'.symm
    have heq := tendsto_nhds_unique hlim hc
    simp [heq] at h
  · rintro ⟨n,hp,hn⟩
    have hx := (spectrum.spectralRadius_pow_le (𝕜 := ℂ) A n hp.ne').trans (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (A ^ n))
    have hy : (‖A ^ n‖₊ : ℝ≥0∞) < (‖A‖₊ : ℝ≥0∞)^n := by
      rw [← ENNReal.coe_pow, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_pow]
      exact hn
    have hz : spectralRadius ℂ A < (‖A‖₊ : ℝ≥0∞) := lt_of_not_ge (fun h => (hx.trans_lt hy).not_ge (pow_le_pow_left' h n))
    exact sub_pos.mpr ((ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hb) ENNReal.coe_ne_top).mpr hz)
