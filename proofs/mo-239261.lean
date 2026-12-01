import OMAStatements.S_mo_239261
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_239261.main := by
  intro M W _ _ _ Φ _ hΦ hsec W₀ hopen hdense
  refine ⟨hopen.preimage hΦ, hdense.preimage ?_⟩
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hv, s, hV, hs, hbase, hright⟩ := hsec x
  refine ⟨Subtype.val '' (s ⁻¹' U), ?_, hV.isOpenMap_subtype_val _ (hU.preimage hs), ?_⟩
  · rintro _ ⟨v, h, rfl⟩
    exact ⟨s v, h, hright v⟩
  · exact ⟨⟨Φ x, hv⟩, show s ⟨Φ x, hv⟩ ∈ U by rwa [hbase], rfl⟩
