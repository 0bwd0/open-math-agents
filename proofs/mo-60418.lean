import OMAStatements.S_mo_60418

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60418.main) := by
  intro h
  let p : Bool → ℝ := fun s => if s then 1 / 4 else 3 / 4
  have h₁ : ∀ s, 0 ≤ p s := by intro s; cases s <;> norm_num [p]
  have h₂ : ∑ s, p s = 1 := by norm_num [Fintype.sum_bool, p]
  have bad := h Bool p h₁ h₂ 1 (1 / 2)
  simp only [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at bad
  norm_num [Fintype.sum_bool, Fin.forall_fin_one, Fin.prod_univ_one, p,
    Equiv.funUnique, Equiv.piUnique] at bad
