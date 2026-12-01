import OMAStatements.S_arxiv_2009_10121

open OMA.S_arxiv_2009_10121

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10121.main := by
  intro k w h
  obtain ⟨i, hi⟩ := h
  let e := exponentSum i w
  refine ⟨e.natAbs, Int.natAbs_pos.mpr hi, ?_⟩
  intro G _ g
  let t := if 0 ≤ e then g else g⁻¹
  let φ : Multiplicative ℤ →* G :=
    { toFun := fun a => t ^ Multiplicative.toAdd a
      map_one' := zpow_zero _
      map_mul' := fun a b => zpow_add _ _ _ }
  let z (j : Fin k) := if j = i then Multiplicative.ofAdd (1 : ℤ) else 1
  refine ⟨fun j => φ (z j), ?_⟩
  have he : (φ.comp (FreeGroup.lift z)) w =
      FreeGroup.lift (fun j => φ (z j)) w :=
    FreeGroup.lift_unique _ (fun j => by simp)
  rw [← he]
  change (if 0 ≤ e then g else g⁻¹) ^ e = g ^ e.natAbs
  by_cases hp : 0 ≤ e
  · rw [if_pos hp, ← zpow_natCast, Int.natAbs_of_nonneg hp]
  · have hn : (e.natAbs : ℤ) = -e := by
      simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (a := -e) (by omega)
    rw [if_neg hp, inv_zpow, ← zpow_neg, ← hn, zpow_natCast]
