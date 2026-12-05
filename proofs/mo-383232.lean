import OMAStatements.S_mo_383232
import Mathlib

/-!
Mathlib proves that filtered colimits commute with finite limits in Type: the instance
`CategoryTheory.Limits.colimitLimitToLimitColimit_isIso` gives exactly the claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383232.main := by
  intro J K _ _ _ _ F
  exact CategoryTheory.Limits.colimitLimitToLimitColimit_isIso F
