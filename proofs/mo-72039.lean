import OMAStatements.S_mo_72039

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  let d := z - (1-u)/t
  have hd : d ≠ 0 := by
    intro hh
    apply ht
    simpa [hh] using (show t = -d⁻¹ from h)
  have he : t * d = -1 := by
    rw [show t = -d⁻¹ from h, neg_mul, inv_mul_cancel₀ hd]
  have he' : t * z = -u := by
    dsimp [d] at he
    field_simp at he
    linear_combination he
  apply (eq_div_iff hz).2
  linear_combination t * he'
