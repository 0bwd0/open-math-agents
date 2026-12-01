import OMAStatements.S_mo_72584
import Mathlib

open OMA.S_mo_72584

private theorem compat (a b : Plane → ℝ) : Compatible a b := by
  intro p i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [schouten, Fin.sum_univ_two, bivector, dbivector] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  let a : Plane → ℝ := fun _ => 1
  let b : Plane → ℝ := Prod.fst
  let f : Plane → ℝ := Prod.snd
  refine ⟨a, b, f, ⟨contDiff_const, compat _ _⟩, ⟨contDiff_fst, compat _ _⟩, compat _ _, contDiff_snd, ?_⟩
  have hx : hamiltonian a f = fun _ => ((1,0) : Plane) := by
    funext p
    simp [hamiltonian, basis, a, f, fderiv_snd]
  have hy : hamiltonian b f = fun p => (p.1, 0) := by
    funext p
    simp [hamiltonian, basis, b, f, fderiv_snd]
  rw [hx, hy]
  let L : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  change fderiv ℝ L (1,0) (1,0) - fderiv ℝ (fun _ : Plane => ((1,0) : Plane)) (1,0) _ ≠ (0,0)
  simp [L.fderiv, L]
