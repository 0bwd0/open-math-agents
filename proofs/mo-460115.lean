import OMAStatements.S_mo_460115

-- Problem: Implicit function theorem without uniqueness?
-- Upstream: formal-conjectures statements/mo-460115.lean:0 (declaration OMA.S_mo_460115.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_460115.main := by
  refine ⟨?_, ?_⟩
  · intro b c x₀ hb hc hc0
    constructor
    · intro hpos
      refine ⟨fun x => b x + Real.sqrt (c x), ?_, ?_, ?_⟩
      · exact hb.add (Real.continuous_sqrt.continuousAt.comp hc)
      · simp [hc0]
      · filter_upwards [hpos] with x hx
        simp [Real.sq_sqrt hx]
    · rintro ⟨y, -, -, hy⟩
      filter_upwards [hy] with x hx
      nlinarith [sq_nonneg (y x - b x)]
  · refine ⟨Real.sin, fun x => -Real.sin x, Real.contDiff_sin, Real.contDiff_sin.neg,
      Real.sin_zero, by simp, fun x => ⟨by ring, by ring⟩, ?_⟩
    have hmem : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx hx0
    have hsin : Real.sin x ≠ 0 := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · have hpos : 0 < Real.sin (-x) :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (neg_lt.mp hx.1)
        rw [Real.sin_neg] at hpos
        linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hgt hx.2).ne'
    intro heq
    apply hsin
    linarith
