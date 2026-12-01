import OMAStatements.S_mo_355376
import Mathlib
open OMA.S_mo_355376
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro H
  have hd : fderiv ℝ (fun _ : E 2 => (0 : ℝ)) = fun _ => 0 := by funext x; simp
  specialize H 2 (by decide) Set.univ isOpen_univ (fun _ => (0 : ℝ)) (by
    intro x hx
    rw [hd]
    exact ⟨differentiableAt_const _, differentiableAt_const _⟩) 1 1 zero_lt_one (by
    intro x hx v
    simp) 0 (Set.mem_univ _)
  norm_num [hess, hd] at H
