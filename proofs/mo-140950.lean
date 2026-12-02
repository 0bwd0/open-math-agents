import OMAStatements.S_mo_140950

-- Credit: @Oceanswave

/-!
If `R t (v t) = 0` a.e. on `[0, T]` for every `v ∈ L²`, testing on constant functions shows
`R t w = 0` a.e. for every fixed `w : V`. When `V` is separable, intersecting over a countable
dense subset of `V` forces `R t = 0` a.e. by continuity. When `R` is `AEStronglyMeasurable`,
its essential range lies in the closure of a countable set `E ⊆ V →L[ℝ] ℝ`; testing on unit
vectors nearly attaining `‖f‖` for `f ∈ E` similarly forces `R t = 0` a.e.
-/

open MeasureTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hsep_or_meas
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne
  constructor
  · intro h
    have hconst (w : V) : ∀ᵐ t ∂μ, R t w = 0 := h (fun _ => w) (memLp_const w)
    have hae : ∀ᵐ t ∂μ, ∀ v : V, R t v = 0 := by
      rcases hsep_or_meas with hsep | hmeas
      · obtain ⟨D, hD_count, hD_dense⟩ := isSeparable_univ_iff.mpr hsep
        have hD_ae : ∀ᵐ t ∂μ, ∀ w ∈ D, R t w = 0 := (ae_ball_iff hD_count).mpr fun w _ => hconst w
        filter_upwards [hD_ae] with t htD v
        have hsub : D ⊆ {x : V | R t x = 0} := fun w hw => htD w hw
        have hcl : IsClosed {x : V | R t x = 0} := isClosed_eq (R t).continuous continuous_const
        exact (hD_dense.trans (closure_minimal hsub hcl)) (Set.mem_univ v)
      · obtain ⟨S, ⟨E, hE_count, hSE⟩, hRS⟩ := hmeas.isSeparable_ae_range
        have hex_w (f : V →L[ℝ] ℝ) : ∃ w : V, ‖w‖ ≤ 1 ∧ ‖f‖ / 2 ≤ ‖f w‖ := by
          by_cases hf : f = 0
          · exact ⟨0, by simp, by simp [hf]⟩
          · by_contra hno
            push Not at hno
            have hle : ‖f‖ ≤ ‖f‖ / 2 := by
              refine ContinuousLinearMap.opNorm_le_bound f (by positivity) fun x => ?_
              by_cases hx : x = 0
              · simp [hx]
              · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
                let u : V := ‖x‖⁻¹ • x
                have hu : ‖u‖ ≤ 1 := le_of_eq (by
                  dsimp only [u]
                  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos,
                    inv_mul_cancel₀ hxpos.ne'])
                have hfu : ‖f u‖ < ‖f‖ / 2 := hno u hu
                have hfx : ‖f x‖ = ‖x‖ * ‖f u‖ := by
                  rw [show f u = ‖x‖⁻¹ • f x from map_smul f ‖x‖⁻¹ x, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), ← mul_assoc,
                    mul_inv_cancel₀ hxpos.ne', one_mul]
                rw [hfx]
                nlinarith [hxpos, hfu]
            have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
            linarith
        choose w hw_norm hw_val using hex_w
        have hE_ae : ∀ᵐ t ∂μ, ∀ f ∈ E, R t (w f) = 0 :=
          (ae_ball_iff hE_count).mpr fun f _ => hconst (w f)
        filter_upwards [hRS, hE_ae] with t htS htE
        have hRt0 : R t = 0 := by
          by_contra hne
          have hpos : 0 < ‖R t‖ := norm_pos_iff.mpr hne
          obtain ⟨f, hfE, hdist⟩ :=
            Metric.mem_closure_iff.mp (hSE htS) (‖R t‖ / 4) (by linarith)
          rw [dist_eq_norm] at hdist
          have htri : ‖R t‖ ≤ ‖f‖ + ‖R t - f‖ := by
            simpa [add_sub_cancel] using norm_add_le f (R t - f)
          have hfw_le : ‖f (w f)‖ ≤ ‖R t - f‖ := by
            have heq : f (w f) = -((R t - f) (w f)) := by
              simp [htE f hfE]
            rw [heq, norm_neg]
            calc ‖(R t - f) (w f)‖ ≤ ‖R t - f‖ * ‖w f‖ := (R t - f).le_opNorm (w f)
              _ ≤ ‖R t - f‖ * 1 := mul_le_mul_of_nonneg_left (hw_norm f) (norm_nonneg _)
              _ = ‖R t - f‖ := mul_one _
          linarith [hw_val f]
        intro v
        rw [hRt0, zero_apply]
    let B : Set ℝ := {t : ℝ | ¬ ∀ v : V, R t v = 0}
    refine ⟨toMeasurable μ B, measurableSet_toMeasurable μ B, ?_, fun t ht => ?_⟩
    · rw [measure_toMeasurable]
      exact ae_iff.mp hae
    · by_contra hnot
      exact ht (subset_toMeasurable μ B hnot)
  · rintro ⟨N, _hN_meas, hN_zero, hN_on⟩ v _hv
    rw [ae_iff]
    exact measure_mono_null (fun t ht => by
      by_contra hnot
      exact ht (hN_on t hnot (v t))) hN_zero
