import OMAStatements.S_mo_473435
import Mathlib

open OMA.S_mo_473435

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x y => y ≤ x, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n x hx
    exact le_trans hx (Nat.le_succ n)
  · intro n
    refine ⟨n, le_rfl, fun y hy => ⟨n, le_rfl, le_rfl, hy⟩⟩
  · rintro ⟨x, _, hx⟩
    have hy : x + 1 ∈ ⋃ n : ℕ, Set.Iic n :=
      Set.mem_iUnion.mpr ⟨x + 1, le_rfl⟩
    obtain ⟨z, _, hzx, hxz⟩ := hx (x + 1) hy
    omega
