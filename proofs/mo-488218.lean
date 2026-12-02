import OMAStatements.S_mo_488218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  obtain ⟨V, h, hV⟩ := IsLocalRing.exists_factor_valuationRing (A.subtype)
  refine ⟨V, fun x hx => h ⟨x, hx⟩, ?_⟩
  exact hV
