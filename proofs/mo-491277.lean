import OMAStatements.S_mo_491277
import Mathlib
open Set MeasureTheory BoxIntegral Filter
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n hn A hA hnull B hB
  apply BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
  · refine ⟨1, fun x hx => ?_⟩
    by_cases h : x ∈ A <;> simp [Set.indicator, h]
  · apply ae_restrict_of_ae
    have h : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∉ frontier A := by simpa [ae_iff] using hnull
    filter_upwards [h] with x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hi : x ∈ interior A
    · apply (continuousAt_const : ContinuousAt (fun _ : Fin n → ℝ => (1 : ℝ)) x).congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      simp [hy]
    · have ho : x ∉ closure A := fun hc => hx ⟨hc, hi⟩
      apply (continuousAt_const : ContinuousAt (fun _ : Fin n → ℝ => (0 : ℝ)) x).congr_of_eventuallyEq
      have he : (closure A)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds ho
      filter_upwards [he] with y hy
      have hya : y ∉ A := fun ha => hy (subset_closure ha)
      simp [hya]
