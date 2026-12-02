import OMAStatements.S_mo_403541

open OMA.S_mo_403541

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, ?_, ⟨[()], [(), ()], [()], by decide, rfl, rfl, by simp [evenWord]⟩⟩
  intro u v hu hv
  change u.length % 2 = 0 at hu
  change v.length % 2 = 0 at hv
  simp [evenWord, Nat.add_mod, hu, hv]
