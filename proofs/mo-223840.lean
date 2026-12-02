import OMAStatements.S_mo_223840

theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N h
  let M (i : Fin n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun row col => N i col row)
  change ∀ i j, M i * M j = ∑ k, N i j k • M k
  intro i j
  ext row col
  rw [Matrix.mul_apply,Matrix.sum_apply]
  simpa only [M, Matrix.of_apply,Matrix.smul_apply,zsmul_eq_mul,Int.cast_id, id_def,mul_comm] using (h i j col row).symm
