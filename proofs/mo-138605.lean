import OMAStatements.S_mo_138605

set_option maxHeartbeats 900000 in
open MeasureTheory Set in
open scoped ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138605.main) := by
  classical
  intro h
  let μ : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype Bool).toMeasure)
  let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun n => if n < 3 then ⊥ else inferInstance, by
      intro i j hij; dsimp; split <;> split <;> first | exact le_rfl | exact bot_le | omega,
      fun n => by split <;> simp⟩
  let X (b : Bool) : ℝ := if b then 1 else 0
  let Y (i : ℕ) := μ[X | F i]
  have mass (b : Bool) : μ.real {b} = 1/2 := by
    simp [μ,measureReal_def,PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton b),
      ENNReal.toReal_div]
    <;> norm_num
  have ev (f : Bool → ℝ) : (∫ b, f b ∂μ) = (f false + f true)/2 := by
    rw [integral_fintype Integrable.of_finite,Fintype.sum_bool]
    simp [mass]; ring
  have y2 : Y 2 = fun _ => 1/2 := by
    change μ[X | ⊥] = _
    rw [condExp_bot,ev]; norm_num [X]
  have y3 : Y 3 = X := by
    apply condExp_of_stronglyMeasurable le_rfl _ Integrable.of_finite
    exact StronglyMeasurable.of_discrete
  have bad := h μ F Y (martingale_condExp X F μ).supermartingale 1
    (fun _ => (2:ℕ)) (fun _ => (3:ℕ)) {true} (by decide) (isStoppingTime_const _ 2)
    (isStoppingTime_const _ 3) (by intro; decide) (by intro; decide) (measurableSet_singleton _)
    (by intros; decide) Integrable.of_finite Integrable.of_finite
  have s2 : stoppedValue Y (fun _ => ((2:ℕ) : WithTop ℕ)) = Y 2 := rfl
  have s3 : stoppedValue Y (fun _ => ((3:ℕ) : WithTop ℕ)) = Y 3 := rfl
  have f1 : F 1 = ⊥ := rfl
  rw [s2,s3,y2,y3,f1] at bad
  rw [condExp_bot,condExp_bot,ev,ev] at bad
  obtain ⟨b,hb⟩ := bad.exists
  norm_num [X,Set.indicator] at hb
