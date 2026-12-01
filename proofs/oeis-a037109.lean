import OMAStatements.S_oeis_a037109

open OMA.S_oeis_a037109

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  let a : ℕ → ℕ := fun n => a037109Step^[n] 3
  refine ⟨a, ⟨rfl, ?_⟩, ?_⟩
  · intro n
    exact Function.iterate_succ_apply' _ _ _
  · intro b hb
    funext n
    induction n with
    | zero => exact hb.1
    | succ n ih =>
      rw [hb.2, ih]
      exact (Function.iterate_succ_apply' _ _ _).symm
