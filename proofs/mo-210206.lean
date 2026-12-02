import OMAStatements.S_mo_210206

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  constructor
  · intro d V _ _ b
    exact ⟨b.constr ℝ (fun _ => 1), fun i => by simp⟩
  · intro V _ _ r hr
    obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
      by_contra! h
      exact hr (LinearMap.ext h)
    let w := (r v)⁻¹ • v
    have hw : r w = 1 := by simp [w, hv]
    refine ⟨w, hw, fun x => ?_⟩
    refine ⟨⟨x - r x • w, ?_⟩, (sub_add_cancel _ _).symm, ?_⟩
    · simp [LinearMap.mem_ker, hw]
    · intro z hz
      apply Subtype.ext
      exact (eq_sub_iff_add_eq.mpr hz.symm)
