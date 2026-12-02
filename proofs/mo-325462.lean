import OMAStatements.S_mo_325462

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  intro f hf ⟨C, hC⟩ n μ _ ε hε
  set ν : Measure (Set.Icc (0 : ℝ) 1) := ∑ i, μ i with hν
  haveI : IsFiniteMeasure ν := by
    constructor
    rw [hν, Measure.coe_finset_sum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top (μ i) _
  have hle : ∀ i, μ i ≤ ν := fun i => by
    rw [hν]
    exact Finset.single_le_sum (f := μ) (fun j _ => Measure.zero_le (μ j)) (Finset.mem_univ i)
  have hfi : ∀ m : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure m → Integrable f m := by
    intro m _
    refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hC x
  obtain ⟨g, hg, hgi⟩ := (hfi ν inferInstance).exists_boundedContinuous_integral_sub_le
    (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hgi' : Integrable (fun x => g x) (μ i) :=
    g.integrable (μ i)
  have hfi' := hfi (μ i) inferInstance
  calc |∫ x, g.toContinuousMap x ∂μ i - ∫ x, f x ∂μ i|
      = |∫ x, (f x - g x) ∂μ i| := by
        rw [integral_sub hfi' hgi', abs_sub_comm]; rfl
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ i := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x - g x‖ ∂ν := by
        apply integral_mono_measure (hle i) (ae_of_all _ fun x => norm_nonneg _)
        exact ((hfi ν inferInstance).sub (g.integrable ν)).norm
    _ ≤ ε / 2 := hg
    _ < ε := half_lt_self hε
