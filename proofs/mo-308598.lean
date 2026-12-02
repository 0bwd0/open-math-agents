import OMAStatements.S_mo_308598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308598.main := by
  intro R M _ _ _ _ _
  obtain ⟨N, hN, -⟩ := IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R M)
    |>.resolve_left bot_ne_top
  exact ⟨N, hN⟩
