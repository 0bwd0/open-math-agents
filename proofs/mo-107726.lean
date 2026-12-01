import OMAStatements.S_mo_107726
import Mathlib

open OMA.S_mo_107726
open Finset

private theorem memJ {α : Type*} [SemilatticeSup α] [OrderBot α] {a : α} {S : Finset α} : a ∈ J S ↔ a ∈ S ∧ a ≠ ⊥ ∧ ∀ b ∈ S, ∀ c ∈ S, b ⊔ c = a → b = a ∨ c = a := by classical simp [J]

theorem OMA.solution : type_of% @OMA.S_mo_107726.main := by
  classical
  constructor
  · intro n k hk _
    let S := (univ : Finset (Finset (Fin n))).filter (fun a => a = ∅ ∨ k ≤ a.card)
    have memS (a : Finset (Fin n)) : a ∈ S ↔ a = ∅ ∨ k ≤ a.card := by simp [S]
    refine ⟨S, ⟨(memS _).2 (Or.inl rfl), ?_⟩, ?_⟩
    · intro a ha b hb
      rcases (memS a).1 ha with h | h
      · subst a
        simpa using hb
      · exact (memS _).2 (Or.inr (h.trans (card_le_card (show a ≤ a ⊔ b from le_sup_left))))
    · have hsub : (univ : Finset (Fin n)).powersetCard k ⊆ J S := by
        intro a ha
        have hcard := (mem_powersetCard.mp ha).2
        apply memJ.mpr
        refine ⟨(memS _).2 (Or.inr hcard.ge), ?_, ?_⟩
        · intro he
          change a = ∅ at he
          rw [he, card_empty] at hcard
          omega
        · intro b hb c hc hbc
          rcases (memS b).1 hb with h | hsize
          · right
            simpa [h] using hbc
          · left
            apply eq_of_subset_of_card_le
            · exact hbc ▸ (show b ≤ b ⊔ c from le_sup_left)
            · omega
      simpa using card_le_card hsub
  · intro n S _
    let T := J S
    let fiber (a : Finset (Fin n)) := T.filter (fun p => p.1 = a)
    have bound (a : Finset (Fin n)) : (fiber a).card ≤ 3 := by
      let R := (fiber a).image Prod.snd
      have liftmem {q : Bool × Bool} (hq : q ∈ R) : (a,q) ∈ J S := by
        obtain ⟨⟨b,c⟩, h, rfl⟩ := mem_image.mp hq
        obtain ⟨ht, rfl⟩ := mem_filter.mp h
        exact ht
      have hne : R ≠ univ := by
        intro he
        have hfull (q : Bool × Bool) := liftmem (q := q) (he ▸ mem_univ q)
        have h1 := (memJ.mp (hfull (false,true))).1
        have h2 := (memJ.mp (hfull (true,false))).1
        have h3 := (memJ.mp (hfull (true,true))).2.2 _ h1 _ h2
        have heq : (a,false,true) ⊔ (a,true,false) = (a,true,true) := by
          apply Prod.ext
          · exact sup_idem a
          · rfl
        rcases h3 heq with h | h <;> simp at h
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ R, hne⟩)
      have hR : R.card < 4 := by simpa using hlt
      have hinj : (fiber a).card ≤ R.card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p hp
          exact mem_image_of_mem _ hp
        · intro p hp q hq he
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      omega
    calc
      (J S).card = ∑ a, (fiber a).card := by
        simpa [fiber,T] using (sum_card_fiberwise_eq_card_filter T univ Prod.fst).symm
      _ ≤ ∑ _a : Finset (Fin n), 3 := Finset.sum_le_sum fun a _ => bound a
      _ = _ := by simp [Nat.mul_comm]
