import OMAStatements.S_mo_212890
-- Credit: @Oceanswave

/-!
A point `(x, y)` in the planar simplex `0 ≤ x`, `0 ≤ y`, `x + y ≤ 1` lies in `p0` if
`x ≤ 1/2` and `y ≤ 1/2` (via `(s, t) = (2x, 2y)`), in `p1` if `1/2 < x` (via
`(s, t) = (2(1 - x - y), 2y)`), and in `p2` if `x ≤ 1/2` and `1/2 < y` (via
`(s, t) = (2x, 2(1 - x - y))`). Conversely, linear bounds show `p0, p1, p2 ⊆ triangle`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy, hxy⟩
    dsimp only at hx hy hxy
    by_cases h1 : x ≤ 1 / 2
    · by_cases h2 : y ≤ 1 / 2
      · exact Or.inl (Or.inl ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * y,
          ⟨by linarith, by linarith⟩, Prod.ext (by ring) (by ring)⟩)
      · exact Or.inr ⟨2 * x, ⟨by linarith, by linarith⟩, 2 * (1 - x - y),
          ⟨by linarith, by linarith⟩, Prod.ext (by ring) (by ring)⟩
    · exact Or.inl (Or.inr ⟨2 * (1 - x - y), ⟨by linarith, by linarith⟩, 2 * y,
        ⟨by linarith, by linarith⟩, Prod.ext (by ring) (by ring)⟩)
  · rintro ((⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩ |
        ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩) |
        ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, h⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      dsimp only [OMA.S_mo_212890.triangle]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      dsimp only [OMA.S_mo_212890.triangle]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      dsimp only [OMA.S_mo_212890.triangle]
      exact ⟨by linarith, by linarith, by linarith⟩
