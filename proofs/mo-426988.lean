import OMAStatements.S_mo_426988
import Mathlib

open OMA.S_mo_426988

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro V d rows hp hc v
  constructor
  · rintro ⟨t, ht, hv⟩
    exact (hp t ht).2.1 v hv
  · rintro ⟨c, hc', hv⟩
    obtain ⟨t, ht, hsub⟩ := hc c hc'
    exact ⟨t, ht, fun l hl => hv l (hsub hl)⟩
