import OMAStatements.S_mo_233788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro K _ _ _ X hopen _ f
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hopen.isClosed_compl f
  exact ⟨F, fun p => DFunLike.congr_fun hF p⟩
