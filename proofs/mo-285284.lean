import OMAStatements.S_mo_285284

theorem OMA.solution : type_of% @OMA.S_mo_285284.main := by
  constructor
  · intro S _
    constructor
    · rintro ⟨add, _, hl, hr, h⟩
      constructor
      · intro x y z
        simpa only [← h] using hl x y z
      · intro x y z
        simpa only [← h] using hr x y z
    · rintro ⟨hl, hr⟩
      exact ⟨(· * ·), mul_assoc, hl, hr, fun _ _ => rfl⟩
  · refine ⟨ℕ, inferInstance, ?_⟩
    rintro ⟨add, _, hl, _, h⟩
    have hbad : (2 : ℕ) * (1 * 1) = (2 * 1) * (2 * 1) := by
      simpa only [← h] using hl 2 1 1
    norm_num at hbad
