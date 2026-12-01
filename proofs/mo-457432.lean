import OMAStatements.S_mo_457432
import Mathlib
open MeasureTheory Set OMA.S_mo_457432

theorem OMA.solution : type_of% @OMA.S_mo_457432.main := by
  intro m n hm hn μ hμ S hS hfull
  let p := μ.map Prod.fst
  let q := μ.map Prod.snd
  have : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  constructor
  · intro h x hx hp B hB hz
    have hz' := h hz
    rw [Measure.prod_prod] at hz'
    exact (mul_eq_zero.mp hz').resolve_left hp
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro T hT hz
    change (p.prod q) T = 0
    rw [Measure.prod_apply hT]
    apply lintegral_eq_zero_of_ae_eq_zero
    have hs : ∀ᵐ x ∂p, x ∈ S := ae_iff.mpr hfull
    have ha : ∀ᵐ x ∂p, x ∈ S → p {x} ≠ 0 := by
      rw [ae_iff]
      let N := {x | x ∈ S ∧ p {x} = 0}
      have hc : N.Countable := hS.mono fun _ hx => hx.1
      have hu : p (⋃ x ∈ N, ({x} : Set (E m))) = 0 := (measure_biUnion_null_iff hc).2 (fun x hx => hx.2)
      apply measure_mono_null _ hu
      intro x hx
      simp only [mem_ofPred_eq, _root_.not_imp, not_not] at hx
      exact mem_iUnion₂.mpr ⟨x, hx, rfl⟩
    filter_upwards [hs, ha] with x hx ha
    apply h x hx (ha hx) _ (measurable_prodMk_left hT)
    apply measure_mono_null _ hz
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    obtain rfl : a = x := ha
    exact hb
