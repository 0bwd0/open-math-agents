import OMAStatements.S_mo_416421
import Mathlib

open OMA.S_mo_416421

theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  refine ⟨rfl, ?_, ?_⟩
  · unfold h₂ p₁ p₂
    ring
  · unfold h₃ p₁ p₂ p₃
    ring