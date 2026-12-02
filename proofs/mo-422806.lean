import OMAStatements.S_mo_422806

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro W A _ belief hmono s _ _ p
  let F : Set W →o Set W :=
    { toFun := fun q => OMA.S_mo_422806.thresholdBelief belief s (p ∩ q)
      monotone' := by
        intro q q' hq w hw
        obtain ⟨S, hS, hb⟩ := hw
        exact ⟨S, hS, fun a ha => hmono a (Set.inter_subset_inter_right p hq) (hb a ha)⟩ }
  exact ⟨OrderHom.lfp F, (OrderHom.map_lfp F).symm⟩
