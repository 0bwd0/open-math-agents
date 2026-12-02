import OMAStatements.S_mo_467955
import Mathlib


namespace OMA.W282b

theorem iter {X : Type} [DecidableEq X] (𝓕 : Finset (Finset X))
    (h : ∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) :
    ∀ (k : ℕ) (Y : Finset X), ∃ T ⊆ 𝓕, T.card ≤ k ∧ ∃ Z ⊆ Y,
      (∀ x ∈ Y, x ∉ Z → ∃ F ∈ T, x ∈ F) ∧ 100 ^ k * Z.card ≤ 99 ^ k * Y.card := by
  intro k
  induction k with
  | zero =>
    intro Y
    exact ⟨∅, Finset.empty_subset _, by simp, Y, subset_rfl, fun x hx hn => absurd hx hn, by simp⟩
  | succ k ih =>
    intro Y
    obtain ⟨T, hT, hTc, Z, hZY, hcov, hZ⟩ := ih Y
    obtain ⟨F, hF, hFZ⟩ := h Z
    have e := Finset.card_sdiff_add_card_inter Z F
    rw [Finset.inter_comm] at e
    refine ⟨insert F T, Finset.insert_subset hF hT, ?_, Z \ F,
      subset_trans Finset.sdiff_subset hZY, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · intro x hx hxn
      by_cases hz : x ∈ Z
      · have : x ∈ F := by
          by_contra hf
          exact hxn (Finset.mem_sdiff.2 ⟨hz, hf⟩)
        exact ⟨F, Finset.mem_insert_self _ _, this⟩
      · obtain ⟨G, hG, hxG⟩ := hcov x hx hz
        exact ⟨G, Finset.mem_insert_of_mem hG, hxG⟩
    · have h1 : 100 * (Z \ F).card ≤ 99 * Z.card := by omega
      calc 100 ^ (k + 1) * (Z \ F).card = 100 ^ k * (100 * (Z \ F).card) := by ring
        _ ≤ 100 ^ k * (99 * Z.card) := Nat.mul_le_mul_left _ h1
        _ = 99 * (100 ^ k * Z.card) := by ring
        _ ≤ 99 * (99 ^ k * Y.card) := Nat.mul_le_mul_left _ hZ
        _ = 99 ^ (k + 1) * Y.card := by ring

theorem cover {X : Type} [DecidableEq X] (𝓕 : Finset (Finset X))
    (h : ∀ Y : Finset X, ∃ F ∈ 𝓕, Y.card ≤ 100 * (F ∩ Y).card) :
    ∀ (m : ℕ) (Y : Finset X), Y.card = m → ∃ T ⊆ 𝓕, (∀ x ∈ Y, ∃ F ∈ T, x ∈ F) ∧
      T.card ≤ 70 * (Nat.log 2 Y.card + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Y hm
    obtain ⟨T1, hT1, hT1c, Z, hZY, hcov, hZ⟩ := iter 𝓕 h 70 Y
    have hpow : 2 * 99 ^ 70 < 100 ^ 70 := by norm_num
    by_cases hZe : Z = ∅
    · subst hZe
      refine ⟨T1, hT1, fun x hx => hcov x hx (Finset.notMem_empty x), ?_⟩
      nlinarith
    · have hZpos : 0 < Z.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hZe)
      have h2 : 2 * Z.card ≤ Y.card := by
        by_contra hc
        rw [not_le] at hc
        have : 100 ^ 70 * Y.card < 100 ^ 70 * (2 * Z.card) := Nat.mul_lt_mul_of_pos_left hc (by positivity)
        have h3 : 99 ^ 70 * Y.card * 2 < 100 ^ 70 * Y.card := by
          have : 0 < Y.card := by omega
          nlinarith
        nlinarith
      obtain ⟨T2, hT2, hcov2, hT2c⟩ := ih Z.card (by omega) Z rfl
      refine ⟨T1 ∪ T2, Finset.union_subset hT1 hT2, ?_, ?_⟩
      · intro x hx
        by_cases hz : x ∈ Z
        · obtain ⟨G, hG, hxG⟩ := hcov2 x hz
          exact ⟨G, Finset.mem_union_right _ hG, hxG⟩
        · obtain ⟨G, hG, hxG⟩ := hcov x hx hz
          exact ⟨G, Finset.mem_union_left _ hG, hxG⟩
      · have hlog : Nat.log 2 Z.card + 1 ≤ Nat.log 2 Y.card := by
          rw [← Nat.log_mul_base (by norm_num) hZpos.ne']
          exact Nat.log_mono_right (by omega)
        calc (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le _ _
          _ ≤ 70 + 70 * (Nat.log 2 Z.card + 1) := Nat.add_le_add hT1c hT2c
          _ ≤ 70 * (Nat.log 2 Y.card + 1) := by nlinarith

end OMA.W282b

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨70, fun X _ _ 𝓕 h => ?_⟩
  obtain ⟨T, hT, hcov, hc⟩ := OMA.W282b.cover 𝓕 h _ Finset.univ rfl
  exact ⟨T, hT, fun x => hcov x (Finset.mem_univ x), by simpa using hc⟩
