import OMAStatements.S_mo_188432

open OMA.S_mo_188432 in
open scoped Matrix.Norms.Frobenius in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188432.main) := by
  intro h
  obtain ⟨inst, hcont⟩ := h 2 1 zero_lt_one one_lt_two
  let u : Fin 2 → ℝ := ![1, 0]; let v : Fin 2 → ℝ := ![0, 1]
  let U0 : SubspaceK 2 1 := ⟨Submodule.span ℝ {u}, finrank_span_singleton fun e => by simpa [u] using congrFun e 0⟩
  let V0 : SubspaceK 2 1 := ⟨Submodule.span ℝ {v}, finrank_span_singleton fun e => by simpa [v] using congrFun e 1⟩
  have hne : U0 ≠ V0 := fun e => by
    have hu : u ∈ V0.1 := congrArg Subtype.val e ▸ Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.1 hu with ⟨c, hc⟩
    simpa [u, v] using congrFun hc 0
  let d : ℝ := @dist (SubspaceK 2 1) inst.toDist U0 V0
  obtain ⟨δ, hδ, hclose⟩ := hcont d ((@dist_pos (SubspaceK 2 1) inst U0 V0).2 hne)
  let mk (M N : Matrix (Fin 2) (Fin 2) ℝ) (h1 : M * N = 1) (h2 : N * M = 1) :
      Matrix.GeneralLinearGroup (Fin 2) ℝ := ⟨M, N, h1, h2⟩
  let η := δ / 4
  let A := mk !![1, η; 0, 1] !![1, -η; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
  let B := mk !![1, 0; η, 1] !![1, 0; -η, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
  have hlt : dist (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) < δ := by
    rw [dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_lt' hδ]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, A, B, mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, η]
    norm_num; nlinarith
  have hA : IsInvariant (A : Matrix (Fin 2) (Fin 2) ℝ) U0.1 := fun x hx => by
    rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨c, by ext i; fin_cases i <;> simp [A, mk, Matrix.mulVec, dotProduct, u]⟩
  have hB : IsInvariant (B : Matrix (Fin 2) (Fin 2) ℝ) V0.1 := fun x hx => by
    rcases Submodule.mem_span_singleton.1 hx with ⟨c, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨c, by ext i; fin_cases i <;> simp [B, mk, Matrix.mulVec, dotProduct, v]⟩
  exact lt_irrefl d (hclose A B U0 V0 hlt hA hB)
