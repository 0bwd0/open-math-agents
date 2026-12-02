import OMAStatements.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps h
  induction steps with
  | nil => simp
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨hv, hvs⟩ := h
    have := ih hvs
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    generalize (List.map (fun v : ℤ × ℤ => v.1 + v.2) vs).sum = s at this ⊢
    rcases hv with rfl | rfl | rfl | rfl <;> norm_num <;> omega
