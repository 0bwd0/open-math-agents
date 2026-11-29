import OMAStatements.S_mo_251867

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251867.main) := by
  intro h
  obtain ⟨e⟩ := (h 0 1 ⊥ ⊥ (fun _ => 0) (fun _ => 0) ⟨⟨Equiv.equivOfIsEmpty _ _, fun {x} => x.1.elim0⟩⟩).1
  exact (e.symm 0).elim0
