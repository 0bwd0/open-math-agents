import OMAStatements.S_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if 1/2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    exact ⟨by linarith, by ring⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    simp only [if_pos h0]
    refine ⟨by linarith, by ring, by nlinarith, trivial⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have : ¬ (1/2 < x) := by linarith
    simp only [if_neg this]
    refine ⟨by linarith, by ring, by nlinarith, by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro a ha b hb h
    simp only at h
    obtain ⟨h0, _⟩ := ha
    obtain ⟨h1, _⟩ := hb
    nlinarith
