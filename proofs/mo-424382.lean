import OMAStatements.S_mo_424382
import Mathlib

open OMA.S_mo_424382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424382.main) := by
  intro h
  let K : Set ℝ := Set.Ici 0
  have h0 : (0 : ℝ) ∈ K := by change (0 : ℝ) ≤ 0; exact le_rfl
  have hn : K.Nonempty := ⟨0, h0⟩
  have hp : IsPerfectRealSet K := by
    refine ⟨isClosed_Ici, ?_⟩
    intro x hx ε hε
    change 0 ≤ x at hx
    refine ⟨x + ε / 2, ?_, ?_, ?_⟩
    · change 0 ≤ x + ε / 2
      linarith
    · linarith
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
  obtain ⟨g, hg⟩ := h (fun i _ => i) K hn hp
  let i : ℝ := -g 0 - 1
  have hs := (Set.ssubset_def.mp (hg i K hn hp)).1
  have bad := hs (Set.mem_image_of_mem (fun x : ℝ => g x + i) h0)
  change 0 ≤ g 0 + (-g 0 - 1) at bad
  linarith
