import OMAStatements.S_mo_200811

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  let f (x : Ω) := (Z x : ℝ) / m
  have hf : Integrable f μ := hZ.div_const _
  have hnon : 0 ≤ᵐ[μ] f := Eventually.of_forall fun x => div_nonneg (Nat.cast_nonneg _) hm.le
  have hc : μ {ω | m ≤ (Z ω : ℝ)} ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
    hf.measure_le_integral hnon fun x hx => (le_div_iff₀ hm).2 (by simpa using hx)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)] at h
  simpa [Measure.real, f, integral_div] using h
