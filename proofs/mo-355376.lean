import OMAStatements.S_mo_355376

open OMA.S_mo_355376 in
open scoped Matrix.Norms.Frobenius in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro h
  have e : hessianMatrix (0 : Coordinates 1 →L[ℝ] Coordinates 1 →L[ℝ] ℝ) = 0 := by ext; simp [hessianMatrix]
  have hh := h 1 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 one_ne_zero
    (fun _ _ => (hasFDerivWithinAt_const _ _ _)) (fun _ _ => (hasFDerivWithinAt_const _ _ _))
    (fun _ _ => by simpa [e] using (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef))
    0 (Set.mem_univ _)
  norm_num [e] at hh
