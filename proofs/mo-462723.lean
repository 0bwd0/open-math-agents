import OMAStatements.S_mo_462723
import Mathlib

open OMA.S_mo_462723 Filter

theorem OMA.solution : type_of% @OMA.S_mo_462723.main := by
  classical
  have hz (n : ℕ) (hn : 2 ≤ n) : proportion n = 0 := by
    have hnone (p : P n) : ¬ asymmetric n p := by
      intro h
      have hp := h p (fun _ => rfl)
      subst p
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hs := h (Equiv.swap a b) (fun _ => rfl)
      have hab := DFunLike.congr_fun hs a
      have : b = a := by simpa using hab
      have := congrArg Fin.val this
      simp [a, b] at this
    simp [proportion, hnone]
  have he : proportion =ᶠ[atTop] (fun _ => (0 : ℝ)) := eventually_atTop.2 ⟨2, hz⟩
  intro h
  have h0 : Tendsto proportion atTop (nhds 0) := tendsto_const_nhds.congr' he.symm
  have := tendsto_nhds_unique h0 h
  norm_num at this
