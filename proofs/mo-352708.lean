import OMAStatements.S_mo_352708

open CompactlySupported MeasureTheory RealRMK CompactlySupportedContinuousMap

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro h
    letI : μ.Regular := h
    refine ⟨integralPositiveLinearMap μ, RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    ext f
    change Λ f = ∫ x, f x ∂μ
    rw [← RealRMK.integral_rieszMeasure Λ f, hΛ]
  · rintro ⟨Λ, rfl, _⟩
    infer_instance
