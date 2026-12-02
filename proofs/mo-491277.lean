import OMAStatements.S_mo_491277
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n A _ hfr B _
  apply BoxIntegral.integrable_of_bounded_and_ae_continuous
  · refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · have : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)), x ∉ frontier A :=
      MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hfr
    filter_upwards [this] with x hx
    exact (continuousOn_const).continuousAt_indicator hx
