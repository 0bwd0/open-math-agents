import OMAStatements.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_212890.triangle, OMA.S_mo_212890.p0, OMA.S_mo_212890.p1,
    OMA.S_mo_212890.p2, Set.mem_union, Set.mem_setOf_eq, Set.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hxy⟩
    by_cases hx2 : x ≤ 1 / 2
    · by_cases hy2 : y ≤ 1 / 2
      · left; left
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩,
          by ring, by ring⟩
      · right
        exact ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * (1 - x - y), ⟨by linarith, by linarith⟩,
          by ring, by ring⟩
    · left; right
      exact ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩, 2 * y, ⟨by linarith, by linarith⟩,
        by ring, by ring⟩
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩ |
      ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) |
      ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl, rfl⟩) <;>
    exact ⟨by linarith, by linarith, by linarith⟩
