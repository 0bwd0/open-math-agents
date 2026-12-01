import OMAStatements.S_mo_91331
import Mathlib

/-!
# MathOverflow 91331: correctness of the exact packing recursion

`packingRec L s` is the maximum number of pairwise disjoint members of the list `L` contained in
`s`. Achievability is by induction on `L` (choosing the branch attaining the `max`, using that
`L` has no duplicates), and optimality is by induction on `L` for an arbitrary packing `P`
(splitting on whether the head of the list belongs to `P`). Applied to the duplicate-free list of
admissible candidates and `s = univ`, this gives the `IsGreatest` statement; the other
hypotheses are not needed.
-/

namespace OMA.MO91331

open Finset OMA.S_mo_91331

variable {X : Type} [DecidableEq X]

lemma achieve : ∀ (L : List (Finset X)) (s : Finset X), L.Nodup →
    ∃ P : Finset (Finset X), (∀ a ∈ P, a ∈ L) ∧ (∀ a ∈ P, a ⊆ s) ∧
      (P : Set (Finset X)).PairwiseDisjoint id ∧ P.card = packingRec L s := by
  intro L
  induction L with
  | nil =>
    intro s _
    exact ⟨∅, by simp, by simp, by simp, by simp [packingRec]⟩
  | cons a rest ih =>
    intro s hnd
    rw [List.nodup_cons] at hnd
    obtain ⟨har, hnd⟩ := hnd
    simp only [packingRec]
    split_ifs with has
    · rcases le_total (packingRec rest s) (packingRec rest (s \ a) + 1) with h | h
      · rw [max_eq_right h]
        obtain ⟨P, h1, h2, h3, h4⟩ := ih (s \ a) hnd
        have haP : a ∉ P := fun ha => har (h1 a ha)
        refine ⟨insert a P, ?_, ?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h1 b hb)
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact has
          · exact (h2 b hb).trans sdiff_subset
        · rw [Finset.coe_insert]
          refine h3.insert ?_
          intro j hj _
          exact Finset.disjoint_of_subset_right (h2 j hj) Finset.disjoint_sdiff
        · rw [Finset.card_insert_eq_ite, if_neg haP, h4]
      · rw [max_eq_left h]
        obtain ⟨P, h1, h2, h3, h4⟩ := ih s hnd
        exact ⟨P, fun b hb => List.mem_cons_of_mem _ (h1 b hb), h2, h3, h4⟩
    · obtain ⟨P, h1, h2, h3, h4⟩ := ih s hnd
      exact ⟨P, fun b hb => List.mem_cons_of_mem _ (h1 b hb), h2, h3, h4⟩

lemma le_cons (a : Finset X) (rest : List (Finset X)) (s : Finset X) :
    packingRec rest s ≤ packingRec (a :: rest) s := by
  simp only [packingRec]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma upper : ∀ (L : List (Finset X)) (s : Finset X) (P : Finset (Finset X)),
    (∀ a ∈ P, a ∈ L) → (∀ a ∈ P, a ⊆ s) → (P : Set (Finset X)).PairwiseDisjoint id →
      P.card ≤ packingRec L s := by
  intro L
  induction L with
  | nil =>
    intro s P h1 _ _
    have : P = ∅ := Finset.eq_empty_of_forall_notMem (fun a ha => by simpa using h1 a ha)
    simp [this]
  | cons a rest ih =>
    intro s P h1 h2 h3
    by_cases ha : a ∈ P
    · have has : a ⊆ s := h2 a ha
      have hcard := Finset.card_erase_add_one ha
      have hP' := ih (s \ a) (P.erase a)
        (by
          intro b hb
          obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
          rcases List.mem_cons.mp (h1 b hb) with rfl | h
          · exact absurd rfl hne
          · exact h)
        (by
          intro b hb
          obtain ⟨hne, hbP⟩ := Finset.mem_erase.mp hb
          exact Finset.subset_sdiff.mpr ⟨h2 b hbP, h3 hbP ha hne⟩)
        (h3.subset (by rw [Finset.coe_erase]; exact Set.diff_subset))
      simp only [packingRec, if_pos has]
      omega
    · have := ih s P
        (by
          intro b hb
          rcases List.mem_cons.mp (h1 b hb) with rfl | h
          · exact absurd hb ha
          · exact h) h2 h3
      exact this.trans (le_cons a rest s)

end OMA.MO91331

open Finset OMA.MO91331 OMA.S_mo_91331

theorem OMA.solution : type_of% @OMA.S_mo_91331.main := by
  intro X _ _ _ k α _ _ ed _
  have hmem : ∀ a, a ∈ (candidates (X := X) k α ed).toList ↔ admissible k α ed a := by
    intro a
    rw [Finset.mem_toList]
    unfold candidates
    simp
  constructor
  · obtain ⟨P, h1, -, h3, h4⟩ := achieve (candidates (X := X) k α ed).toList univ
      (Finset.nodup_toList _)
    exact ⟨P, h4, fun a ha => (hmem a).mp (h1 a ha), h3⟩
  · rintro m ⟨P, rfl, hP1, hP2⟩
    exact upper _ univ P (fun a ha => (hmem a).mpr (hP1 a ha)) (fun a _ => subset_univ _) hP2
