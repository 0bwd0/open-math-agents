import OMAStatements.S_mo_139918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X _ R S B hrefl hsymm hpack hB hlt
  have hcard : (S.biUnion fun x => OMA.S_mo_139918.forbidden R x).card < Fintype.card X := by
    calc (S.biUnion fun x => OMA.S_mo_139918.forbidden R x).card
        ≤ ∑ x ∈ S, (OMA.S_mo_139918.forbidden R x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum hB
      _ = S.card * B := by simp
      _ < Fintype.card X := hlt
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S.biUnion fun x => OMA.S_mo_139918.forbidden R x := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : S.biUnion (fun x => OMA.S_mo_139918.forbidden R x) = Finset.univ :=
      Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  have hnR : ∀ x ∈ S, ¬ R x y := by
    intro x hx hxy
    apply hy
    rw [Finset.mem_biUnion]
    refine ⟨x, hx, ?_⟩
    unfold OMA.S_mo_139918.forbidden
    simpa using hxy
  have hyS : y ∉ S := fun h => hnR y h (hrefl y)
  refine ⟨insert y S, Finset.subset_insert _ _, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact fun h => hnR b hb (hsymm _ _ h)
    · exact hnR a ha
    · exact hpack a ha b hb hab
  · rw [Finset.card_insert_of_notMem hyS]
    omega
