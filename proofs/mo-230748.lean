import OMAStatements.S_mo_230748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h₀ := h 0 0
  have h₁ := h 1 0
  have h₂ := h (-1) 0
  have h₃ := h 0 1
  have h₄ := h 0 (-1)
  have h₅ := h 1 1
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
