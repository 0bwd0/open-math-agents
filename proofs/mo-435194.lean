import OMAStatements.S_mo_435194
import Mathlib

open OMA.S_mo_435194

theorem OMA.solution : type_of% @OMA.S_mo_435194.main := by
  intro n hn H _ _ ρ _
  have he : Submodule.span ℝ (fixedCube ρ) = ρ.invariants := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun x hx => hx.2)
    · intro x hx
      let t : ℝ := ‖x‖ + 1
      have ht : 0 < t := by dsimp [t]; positivity
      have hs : t⁻¹ • x ∈ fixedCube ρ := by
        constructor
        · intro i
          change |t⁻¹ * x i| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
          apply (div_le_iff₀ ht).mpr
          have hb := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at hb
          dsimp [t]
          linarith
        · intro h
          rw [map_smul, show ρ h x = x from hx h]
      have hmem := (Submodule.span ℝ (fixedCube ρ)).smul_mem t (Submodule.subset_span hs)
      simpa [smul_smul, ht.ne'] using hmem
  refine ⟨he, ?_⟩
  rw [he]
  exact ρ.card_inv_mul_sum_char_eq_finrank.symm
