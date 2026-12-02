import OMAStatements.S_mo_98434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n _ a d C lambda _ _ z
  have key : ∀ x : ZMod n, (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * x) * lambda k = (a x : ℂ) := by
    intro x
    have := congrFun ((ZMod.dft (N := n) (E := ℂ)).symm_apply_apply (fun j => (a j : ℂ))) x
    rw [ZMod.invDFT_apply] at this
    simpa [smul_eq_mul] using this
  have hC : ∀ i j, (C + Matrix.diagonal d) i j = a (j - i) + (if i = j then d i else 0) :=
    fun i j => rfl
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  rw [Matrix.of_apply, key, Matrix.sub_apply, Matrix.map_apply, hC]
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Matrix.scalar_apply]
