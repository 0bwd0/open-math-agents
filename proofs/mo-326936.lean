import OMAStatements.S_mo_326936
import Mathlib

open OMA.S_mo_326936

theorem OMA.solution : type_of% @OMA.S_mo_326936.main := by
  classical
  intro n E w he k hk
  have symmN {v u : Fin n} (h : u ∈ neighbors E v) : v ∈ neighbors E u := by
    obtain ⟨_, huv, e, hem, hv, hu⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, e, hem, hu, hv⟩
  have aux (s : Finset (Fin n)) : ∃ C : Fin n → Finset (Fin k),
      (∀ v, (C v).card ≤ w v) ∧ (∀ v ∈ s, (C v).card = w v) ∧
      ∀ v, ∀ u ∈ neighbors E v, ∀ c ∈ C v, c ∉ C u := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨C, hle, heq, hd⟩ := ih
      let B := (neighbors E a).biUnion C
      have hb : B.card ≤ ∑ u ∈ neighbors E a, w u :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => hle u)
      have hav : w a ≤ Bᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have := hk a
        omega
      obtain ⟨T, ht, hT⟩ := Finset.exists_subset_card_eq hav
      have havoid {u c} (hu : u ∈ neighbors E a) (hc : c ∈ T) : c ∉ C u := by
        intro hx
        exact (Finset.mem_compl.mp (ht hc)) (Finset.mem_biUnion.mpr ⟨u, hu, hx⟩)
      refine ⟨fun v => if v = a then T else C v, ?_, ?_, ?_⟩
      · intro v
        by_cases h : v = a
        · subst v
          simp [hT]
        · simpa [h] using hle v
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | h
        · simpa using hT
        · have hv' : v ≠ a := fun he => ha (he ▸ h)
          simpa [hv'] using heq v h
      · intro v u hu c hc hx
        have hne := (Finset.mem_filter.mp hu).2.1
        by_cases hv : v = a
        · subst v
          exact havoid hu (by simpa using hc) (by simpa [hne] using hx)
        · by_cases hu' : u = a
          · subst u
            exact havoid (symmN hu) (by simpa using hx) (by simpa [hv] using hc)
          · exact hd v u hu c (by simpa [hv] using hc) (by simpa [hu'] using hx)
  obtain ⟨C, _, heq, hd⟩ := aux Finset.univ
  refine ⟨C, fun v => heq v (Finset.mem_univ _), ?_⟩
  intro e hem c hall
  obtain ⟨v, hv, u, hu, hne⟩ := Finset.one_lt_card.mp (he e hem)
  have hn : u ∈ neighbors E v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, e, hem, hv, hu⟩
  exact hd v u hn c (hall v hv) (hall u hu)
