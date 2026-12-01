import OMAStatements.S_mo_491243
import Mathlib

open OMA.S_mo_491243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491243.main) := by
  intro H
  let L : Density := fun _ y v => Real.exp (y+v)
  have hL : CircleDensity L := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    dsimp [L]
    fun_prop
  have hc : CircleField (fun _ => 1) := ⟨fun _ => rfl, contDiff_const⟩
  have hv (y v : ℝ) : deriv (fun w => Real.exp (y+w)) v = Real.exp (y+v) := by
    simpa using (((hasDerivAt_const v y).add (hasDerivAt_id v)).exp).deriv
  have hy (y v : ℝ) : deriv (fun z => Real.exp (z+v)) y = Real.exp (y+v) := by
    simpa using (((hasDerivAt_id y).add (hasDerivAt_const y v)).exp).deriv
  obtain ⟨φ,hφ,h'⟩ := (H _ _ hc hc).mp ⟨L,L,hL,hL,fun _ _ _ => Real.exp_pos _, by
    intro x y v a
    simp [EL,L,hv,hy]
    ring⟩
  obtain ⟨c, hc', he⟩ := exists_deriv_eq_slope φ (show (0:ℝ) < 1 by norm_num) hφ.2.continuous.continuousOn (hφ.2.differentiable (by simp)).differentiableOn
  have hp := hφ.1 0
  norm_num at hp
  rw [h' c,hp] at he
  norm_num at he
