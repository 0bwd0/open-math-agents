import OMAStatements.S_mo_202036
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  let P : ℕ → ℤ[X] := fun n => ∏ i ∈ Finset.range n, (X + (i : ℤ[X]))
  have step (n : ℕ) : P (n+1) = P n * (X + (n : ℤ[X])) := Finset.prod_range_succ _ _
  refine ⟨P, by simp [P], by simp [P], fun _ => rfl, ?_⟩
  intro n
  rw [step (n+1), step n]
  push_cast
  ring
