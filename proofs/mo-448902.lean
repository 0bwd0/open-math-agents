import OMAStatements.S_mo_448902
import Mathlib
open OMA.S_mo_448902 BoundedContinuousFunction
theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f hf n _
  have hc : IsClosed ((fun g : D →ᵇ K => g ^ n) ⁻¹' krasner D) := isClosed_closure.preimage (continuous_id.pow n)
  apply closure_minimal (s := rational D) _ hc hf
  rintro g ⟨p,q,h⟩
  apply subset_closure
  refine ⟨p ^ n, q ^ n, fun x => ?_⟩
  obtain ⟨hn,he⟩ := h x
  simp [hn, he, div_pow]
