import OMAStatements.S_mo_68190
import Mathlib

open MeasureTheory in
theorem OMA.w218_key68 {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m₀) (A E : Set Ω)
    (hE : MeasurableSet[m₀] E) :
    (∫ x, OMA.S_mo_68190.eventIndicator E x * (μ[OMA.S_mo_68190.eventIndicator A | m]) x ∂μ) =
      (∫ x, (μ[OMA.S_mo_68190.eventIndicator E | m]) x *
        (μ[OMA.S_mo_68190.eventIndicator A | m]) x ∂μ) := by
  set g := μ[OMA.S_mo_68190.eventIndicator A | m]
  have hE1 : Integrable (OMA.S_mo_68190.eventIndicator E) μ :=
    (integrable_const (1:ℝ)).indicator hE
  have heq : (OMA.S_mo_68190.eventIndicator E * g) = E.indicator g := by
    funext x
    simp only [Pi.mul_apply, OMA.S_mo_68190.eventIndicator, Set.indicator]
    split_ifs <;> simp
  have hint : Integrable (OMA.S_mo_68190.eventIndicator E * g) μ := by
    rw [heq]; exact integrable_condExp.indicator hE
  have h1 := condExp_mul_of_stronglyMeasurable_right (μ := μ) (m := m)
    (stronglyMeasurable_condExp (f := OMA.S_mo_68190.eventIndicator A)) hint hE1
  calc (∫ x, OMA.S_mo_68190.eventIndicator E x * g x ∂μ)
      = ∫ x, (μ[OMA.S_mo_68190.eventIndicator E * g | m]) x ∂μ := by
        rw [integral_condExp hm]; rfl
    _ = ∫ x, (μ[OMA.S_mo_68190.eventIndicator E | m]) x * g x ∂μ := by
        apply integral_congr_ae
        filter_upwards [h1] with x hx
        rw [hx]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  have k1 := @OMA.w218_key68 Ω m₀ μ _ m hm A E hE
  have k2 := @OMA.w218_key68 Ω m₀ μ _ m hm E A hA
  refine ⟨k1, k1.trans (Eq.trans ?_ k2.symm)⟩
  congr 1
  funext x
  ring
