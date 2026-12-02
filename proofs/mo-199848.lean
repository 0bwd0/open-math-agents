import OMAStatements.S_mo_199848

open OMA.S_mo_199848

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [u], ?_, ?_⟩
  · rw [show (fun τ => u p b s τ x) =
      (fun τ => (s * Real.sqrt (1 + p ^ 2)) * τ + (p * x + b)) from
      funext fun τ => by unfold u; ring]
    simpa using
      (((hasDerivAt_id t).const_mul (s * Real.sqrt (1 + p ^ 2))).add_const (p * x + b))
  · simpa [u] using
      ((((hasDerivAt_id x).const_mul p).add_const b).add_const
        (s * Real.sqrt (1 + p ^ 2) * t))
