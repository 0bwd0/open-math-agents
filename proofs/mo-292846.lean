import OMAStatements.S_mo_292846
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_292846.main := by
  intro Ω X Y _
  intro _ _ _ _ _ _
  intro _ _ _ _ _ _
  intro P _ U V hV hi hu μ _ p hp hn hd hc bdata
  obtain ⟨b, hb, hbound⟩ := bdata
  let m : Y → X := fun y => ∫ x, p y x • x ∂μ
  have hm : Continuous m := by
    apply continuous_of_dominated (bound := b)
    · intro y
      exact ((hp y).smul measurable_id).aestronglyMeasurable
    · intro y
      filter_upwards [hbound y] with x hx
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn y x)] using hx
    · exact hb
    · filter_upwards [hc] with x hx
      exact hx.smul continuous_const
  refine ⟨m, hm, ?_⟩
  have hce := condExp_ae_eq_integral_condDistrib hV hu.aemeasurable stronglyMeasurable_id hi
  have he := ae_of_ae_map hV.aemeasurable hd
  filter_upwards [hce, he] with ω hω hden
  change m (V ω) = _
  change P[U | MeasurableSpace.comap V ‹MeasurableSpace Y›] ω = ∫ x, x ∂condDistrib U V P (V ω) at hω
  rw [hω, hden, integral_withDensity_eq_integral_toReal_smul]
  · simp [m, ENNReal.toReal_ofReal, hn]
  · exact (hp (V ω)).ennreal_ofReal
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
