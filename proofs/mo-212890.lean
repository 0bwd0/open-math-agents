import OMAStatements.S_mo_212890
import Mathlib

open OMA.S_mo_212890

theorem OMA.solution : type_of% @OMA.S_mo_212890.main := by
  ext ⟨x, y⟩
  constructor
  · intro h
    rcases h with ⟨hx0, hy0, hxy1⟩
    by_cases hxyhalf : x + y ≤ 1 / 2
    · have hp0 : (x, y) ∈ p0 := by
        refine ⟨2 * x, ?_, 2 * y, ?_, ?_⟩
        · constructor <;> nlinarith
        · constructor <;> nlinarith
        · ext <;> ring
      exact Set.mem_union_left _ (Set.mem_union_left _ hp0)
    · have hhalf : 1 / 2 ≤ x + y := by linarith
      by_cases hyhalf : y ≤ 1 / 2
      · have hp1 : (x, y) ∈ p1 := by
          refine ⟨2 * (1 - x - y), ?_, 2 * y, ?_, ?_⟩
          · constructor <;> nlinarith
          · constructor <;> nlinarith
          · ext <;> ring
        exact Set.mem_union_left _ (Set.mem_union_right _ hp1)
      · have hp2 : (x, y) ∈ p2 := by
          refine ⟨2 * x, ?_, 2 * (1 - x - y), ?_, ?_⟩
          · constructor <;> nlinarith
          · constructor <;> nlinarith
          · ext <;> ring
        exact Set.mem_union_right _ hp2
  · intro h
    change 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1
    rcases h with h01 | hp2
    rcases h01 with hp0 | hp1
    · rcases hp0 with ⟨s, hs, t, ht, hp⟩
      have hx : x = s / 2 := congrArg Prod.fst hp
      have hy : y = t / 2 := congrArg Prod.snd hp
      rw [hx, hy]
      constructor
      · linarith [hs.1]
      constructor
      · linarith [ht.1]
      · linarith [hs.2, ht.2]
    · rcases hp1 with ⟨s, hs, t, ht, hp⟩
      have hx : x = 1 - (s + t) / 2 := congrArg Prod.fst hp
      have hy : y = t / 2 := congrArg Prod.snd hp
      rw [hx, hy]
      constructor
      · linarith [hs.1, hs.2, ht.1, ht.2]
      constructor
      · linarith [ht.1]
      · linarith [hs.1]
    · rcases hp2 with ⟨s, hs, t, ht, hp⟩
      have hx : x = s / 2 := congrArg Prod.fst hp
      have hy : y = 1 - (s + t) / 2 := congrArg Prod.snd hp
      rw [hx, hy]
      constructor
      · linarith [hs.1]
      constructor
      · linarith [hs.1, hs.2, ht.1, ht.2]
      · linarith [ht.1]
