import OMAStatements.S_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV hV0
  have hVc : ∀ t, V t = V 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt) (fun s => (hV s).deriv) t 0
  have hVz : ∀ t, V t = 0 := fun t => by rw [hVc t]; exact hV0 0 le_rfl
  refine ⟨hVz, fun s t => ?_⟩
  exact is_const_of_deriv_eq_zero (fun r => (hY r).differentiableAt)
    (fun r => by rw [(hY r).deriv, hVz r]) s t
