import OMAStatements.S_mo_369165

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  classical
  rintro ⟨g, h⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply_univ, Real.volume_Ioc]⟩
  obtain ⟨hg, hnorm⟩ := h 0 (fun _ => 1) (by simpa using (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume))
    (fun _ => rfl) (memLp_const 1)
  simp only [Pi.zero_apply, zero_add, mul_one] at hg hnorm
  have hvanish : g =ᵐ[volume] 0 := hg.ae_eq_zero_of_forall_setIntegral_eq_zero (by
    intro s hs hv
    have hh := (h (s.indicator fun _ => 1) 0 (memLp_indicator_const 2 hs 1 (Or.inr hv.ne))
      (fun _ => rfl) MemLp.zero).2
    simp only [Pi.zero_apply, add_zero, integral_zero] at hh
    rw [← integral_indicator hs]
    have he : s.indicator g = fun x => g x * s.indicator (fun _ => 1) x := by
      funext x
      by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
    simpa only [he] using hh)
  rw [integral_congr_ae hvanish] at hnorm
  simp [Real.volume_Ioc] at hnorm
