import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477 Finset

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  classical
  intro n m k hn hm v
  dsimp only
  let N := neighbors v
  let U := (univ : Finset (Vertex n m))
  let T := U \ insert v N
  let C := U.powersetCard k
  have hu : U.card = n*m := by simp [U, Vertex, Fintype.card_prod]
  have hC : C.card = (n*m).choose k := by rw [show C = U.powersetCard k from rfl, card_powersetCard, hu]
  have hg : count n m k = (C.filter admissible).card := rfl
  rw [hg]
  by_cases hk : 2 ≤ k
  · rw [if_pos hk]
    have hv : v ∉ N := by simp [N, neighbors, adjacent]
    have ht : T.card = n*m - (N.card+1) := by
      dsimp only [T]; rw [card_sdiff_of_subset (subset_univ _), hu, card_insert_of_notMem hv]
    let D := N ×ˢ T.powersetCard (k-2)
    let B := C.filter (fun s => ¬ admissible s)
    let f : Vertex n m × Finset (Vertex n m) → Finset (Vertex n m) := fun p => insert v (insert p.1 p.2)
    have props (p) (hp : p ∈ D) :
        p.1 ∈ N ∧ p.2 ⊆ T ∧ p.2.card = k-2 := by
      simpa only [D, mem_product, mem_powersetCard] using hp
    have away {s : Finset (Vertex n m)} (hs : s ⊆ T) {x} (hx : x ∈ s) : x ≠ v ∧ x ∉ N := by
      have h := (mem_sdiff.mp (hs hx)).2
      simpa using h
    have key (p) (hp : p ∈ D) : N ∩ f p = {p.1} := by
      obtain ⟨hnp, hs, -⟩ := props p hp
      ext x
      simp only [f, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, rfl | he | h⟩
        · exact (hv hx).elim
        · exact he
        · exact ((away hs h).2 hx).elim
      · rintro rfl; exact ⟨hnp, Or.inr (Or.inl rfl)⟩
    have hf : D.card ≤ B.card := by
      apply card_le_card_of_injOn f
      · intro p hp
        obtain ⟨ha, hs, hcard⟩ := props p hp
        have h₁ : p.1 ∉ p.2 := fun h => (away hs h).2 ha
        have h₂ : v ∉ insert p.1 p.2 := by
          simp only [mem_insert]; rintro (h | h)
          · exact hv (h ▸ ha)
          · exact (away hs h).1 rfl
        apply mem_filter.mpr
        constructor
        · apply mem_powersetCard.mpr
          refine ⟨subset_univ _, ?_⟩
          simp only [f, card_insert_of_notMem h₂, card_insert_of_notMem h₁, hcard]; omega
        · intro h
          have e := h v (mem_insert_self _ _)
          change Even (N ∩ f p).card at e
          rw [key p hp, card_singleton] at e
          exact (by decide : ¬Even (1:ℕ)) e
      · intro p hp q hq he
        have hfst : p.1 = q.1 := by
          have h := congrArg (fun s => N ∩ s) he
          simpa only [key p hp, key q hq, singleton_inj] using h
        apply Prod.ext hfst
        ext x
        have hmem : x ∈ f p ↔ x ∈ f q := he ▸ Iff.rfl
        have hs := (props p hp).2.1
        have ht' := (props q hq).2.1
        simp only [f, mem_insert] at hmem
        have ha := (props p hp).1
        have hb := (props q hq).1
        constructor
        · intro h
          obtain ⟨h₁,h₂⟩ := away hs h
          exact ((hmem.mp (Or.inr (Or.inr h))).resolve_left h₁).resolve_left (fun heq => h₂ (heq ▸ hb))
        · intro h
          obtain ⟨h₁,h₂⟩ := away ht' h
          exact ((hmem.mpr (Or.inr (Or.inr h))).resolve_left h₁).resolve_left (fun heq => h₂ (heq ▸ ha))
    have hd : D.card = N.card * (n*m-(N.card+1)).choose (k-2) := by simp only [D, card_product, card_powersetCard, ht]
    have sum : (C.filter admissible).card + B.card = C.card := card_filter_add_card_filter_not _
    rw [hC] at sum
    rw [hd] at hf
    change (C.filter admissible).card ≤ (n*m).choose k - N.card * (n*m-(N.card+1)).choose (k-2)
    omega
  · rw [if_neg hk, Nat.sub_zero, ← hC]; exact card_filter_le _ _
