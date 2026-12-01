import OMAStatements.S_mo_482783
import Mathlib

open OMA.S_mo_482783

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨r, hs, hm⟩
    let c := r ∅
    have ht : r Set.univ = c := by simpa [c] using hm ∅
    refine ⟨c, ?_⟩
    intro x
    by_contra hx
    have hd : ({c} : Set X) ∩ {x} = ∅ := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩
      exact hx rfl
    have hp : r ({c, x} : Set X) = c := by
      have h := hm {({c} : Set X), {x}}
      simpa [Set.sInter_insert, Set.image_insert_eq, hs, hd, c] using h.symm
    have h := hm {(Set.univ : Set X), {x}}
    have h' : x = r ({c, x} : Set X) := by
      simpa [Set.sInter_insert, Set.image_insert_eq, hs, ht] using h
    exact hx (h'.trans hp)
  · rintro ⟨c, hc⟩
    exact ⟨fun _ => c, fun x => (hc x).symm, fun _ => rfl⟩
