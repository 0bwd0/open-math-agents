import OMAStatements.S_mo_197878

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x ⟨hx0, hxL⟩
    have H (y : ℝ) (hy₀ : r ≤ y) (hy₁ : y ≤ L-r) :
        y ∈ Set.Icc 0 L ∧ Metric.closedBall y r ⊆ Set.Icc 0 L := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      intro z hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    by_cases h₀ : x ≤ r
    · obtain ⟨hy, hb⟩ := H r le_rfl (by linarith)
      refine ⟨r, hy, hb, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · by_cases h₁ : x ≤ L-r
      · obtain ⟨hy, hb⟩ := H x (le_of_lt (lt_of_not_ge h₀)) h₁
        exact ⟨x, hy, hb, by simpa⟩
      · obtain ⟨hy, hb⟩ := H (L-r) (by linarith) le_rfl
        refine ⟨L-r, hy, hb, ?_⟩
        rw [Real.dist_eq, abs_le]
        push Not at h₁
        constructor <;> linarith
  · intro y ⟨hy₀, _⟩ hb
    have hmem : y-r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    have hlo := (hb hmem).1
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg hy₀]
    linarith
