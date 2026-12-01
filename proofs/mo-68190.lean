import OMAStatements.S_mo_68190

open MeasureTheory OMA.S_mo_68190

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  have heq (U V : Set Ω) (hU : MeasurableSet[m₀] U) :
      (∫ x, eventIndicator U x * (μ[eventIndicator V | m]) x ∂μ) =
        ∫ x, (μ[eventIndicator U | m]) x * (μ[eventIndicator V | m]) x ∂μ := by
    let f := eventIndicator U
    let g := μ[eventIndicator V | m]
    have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hU
    have hg : StronglyMeasurable[m] g := stronglyMeasurable_condExp
    have hfg : Integrable (f*g) μ := by
      have he : f*g = U.indicator g := by
        funext x
        by_cases hx : x ∈ U <;> simp [f, eventIndicator, hx]
      rw [he]
      exact integrable_condExp.indicator hU
    calc
      _ = ∫ x, (μ[f*g | m]) x ∂μ := (integral_condExp hm).symm
      _ = _ := integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg hfg hf)
  refine ⟨heq E A hE, ?_⟩
  rw [heq E A hE, heq A E hA]
  simp only [mul_comm]
