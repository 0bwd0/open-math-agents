import OMAStatements.S_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    ·
      intro x y he
      exact (Finset.card_le_one.mp (h (f x))) x (by simp) y (by simp [← he])
    · exact Finite.surjective_of_injective (fun x y he =>
        (Finset.card_le_one.mp (h (f x))) x (by simp) y (by simp [← he]))
  · intro h z
    refine Finset.card_le_one.mpr (fun x hx y hy => h.1 ?_)
    exact ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
