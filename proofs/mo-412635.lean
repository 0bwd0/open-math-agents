import OMAStatements.S_mo_412635

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + (y - x) * t, by simp, by simp, fun t => ?_⟩, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul (y - x)).const_add x
  · intro ρ hρ x
    have h : ∀ t, deriv (fun s => ρ s x) t = 0 := fun t => (hρ x t).deriv
    have hd : Differentiable ℝ (fun s => ρ s x) := fun t => (hρ x t).differentiableAt
    exact is_const_of_deriv_eq_zero hd h 1 0
