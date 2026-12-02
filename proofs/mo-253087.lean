import OMAStatements.S_mo_253087

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  have d1 : ∀ c : ℝ, deriv (fun s => Real.sin s * c) = fun u => Real.cos u * c := by
    intro c; funext u
    exact ((Real.hasDerivAt_sin u).mul_const c).deriv
  have d2 : ∀ c : ℝ, deriv (fun u => Real.cos u * c) t = -(Real.sin t * c) := by
    intro c
    rw [((Real.hasDerivAt_cos t).mul_const c).deriv]
    ring
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_⟩
  · have := Real.sin_sq_add_cos_sq t
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith [this, h2]
  · rw [d1, d2]
  · rw [d1, d2]
  · rw [show (fun u => deriv Real.cos u) = fun u => -Real.sin u from
      funext fun u => (Real.hasDerivAt_cos u).deriv]
    exact (Real.hasDerivAt_sin t).neg.deriv
