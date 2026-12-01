import OMAStatements.S_mo_244375
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _
    obtain ⟨F, ⟨hF⟩⟩ := GaloisCategory.hasFiberFunctor (C := C)
    have : FinitaryExtensive FintypeCat :=
      finitaryExtensive_of_preserves_and_reflects_isomorphism FintypeCat.incl
    exact finitaryExtensive_of_preserves_and_reflects_isomorphism F
  · refine ⟨Action _root_.FintypeCat.{0} (Multiplicative (ZMod 2)), inferInstance, inferInstance,
      Action.forget _root_.FintypeCat.{0} (Multiplicative (ZMod 2)), inferInstance,
      Action.FintypeCat.ofMulAction (Multiplicative (ZMod 2))
        (_root_.FintypeCat.of (Multiplicative (ZMod 2))),
      ?_, ?_⟩
    · exact CategoryTheory.FintypeCat.Action.isConnected_of_transitive _ _
    · intro h
      have h01 : (0 : ZMod 2) = 1 := by
        have := h.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
        exact congrArg Multiplicative.toAdd this
      revert h01
      decide
