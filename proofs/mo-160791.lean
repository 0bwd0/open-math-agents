import OMAStatements.S_mo_160791
import Mathlib
open OMA.S_mo_160791
private theorem memTabs (s : Finset Box) (c : Box) (d : ℕ) (l : List Box) : l ∈ tabs s c d ↔ l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ s) ∧ l.Pairwise (fun a b => ¬ Precedes a b) ∧ l[d]? = some c := by
  classical
  simp only [tabs, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨h, hp, he⟩
    exact ⟨h.nodup_iff.mpr s.nodup_toList, fun a => h.mem_iff.trans Finset.mem_toList, hp, he⟩
  · rintro ⟨hn, hm, hp, he⟩
    exact ⟨(List.perm_ext_iff_of_nodup hn s.nodup_toList).mpr (by simpa using hm), hp, he⟩
theorem OMA.solution : type_of% @OMA.S_mo_160791.main := by
  classical
  intro s c d _ _ _
  let f := fun b : Box => (tabs (s.erase b) c d).image (List.cons b)
  have h : tabs s c (d+1) = ((Corners s).erase c).biUnion f := by
    ext l
    rw [Finset.mem_biUnion, memTabs]
    constructor
    · rintro ⟨hn, hm, hp, he⟩
      cases l with
      | nil => simp at he
      | cons b t =>
        obtain ⟨hb, ht⟩ := List.nodup_cons.mp hn
        obtain ⟨hbt, hpt⟩ := List.pairwise_cons.mp hp
        have hc : c ∈ t := List.mem_of_getElem? (by simpa using he : t[d]? = some c)
        have hbs := (hm b).mp (by simp)
        refine ⟨b, Finset.mem_erase.mpr ⟨fun e => hb (e ▸ hc), Finset.mem_filter.mpr ⟨hbs, ?_⟩⟩, Finset.mem_image.mpr ⟨t, (memTabs ..).mpr ⟨ht, ?_, hpt, by simpa using he⟩, rfl⟩⟩
        · intro x hx
          rcases List.mem_cons.mp ((hm x).mpr hx) with rfl | hx
          · simp [Precedes]
          · exact hbt x hx
        · intro x
          simp only [Finset.mem_erase, ← hm, List.mem_cons]
          grind
    · rintro ⟨b, hbc, hL⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨hn, hm, hp, he⟩ := (memTabs ..).mp ht
      obtain ⟨_, hb⟩ := Finset.mem_erase.mp hbc
      obtain ⟨hbs, hmax⟩ := Finset.mem_filter.mp hb
      refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_, List.pairwise_cons.mpr ⟨?_, hp⟩, by simpa using he⟩
      · simpa [hm] using (Finset.notMem_erase b s)
      · intro x
        simp only [List.mem_cons, hm, Finset.mem_erase]
        grind
      · intro x hx
        exact hmax x (Finset.mem_of_mem_erase ((hm x).mp hx))
  rw [h, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro b _
    exact Finset.card_image_of_injective _ (List.cons_injective)
  · intro b _ b' _ hne
    apply (Finset.disjoint_left).mpr
    intro l hl hl'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨u, _, e⟩ := Finset.mem_image.mp hl'
    exact hne ((List.cons.inj e).1.symm)
