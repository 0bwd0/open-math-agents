import OMAStatements.S_mo_298194
import Mathlib
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  classical
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra! hn
  have hz (a : J) : μ (Set.Ici (a : L))ᶜ = 0 := by
    rw [measure_compl (hm a a.property) (by finiteness), measure_univ]
    exact tsub_eq_zero_of_le (hn a a.property)
  have he : (⋃ a : J, (Set.Ici (a : L))ᶜ) = ({⊤} : Set L)ᶜ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha⟩ rfl
      exact ha le_top
    · intro hx
      by_contra! h
      apply hx
      apply top_unique
      rw [← hSup]
      exact sSup_le (fun a ha => h ⟨a, ha⟩)
  have hzero := measure_iUnion_null hz
  rw [he] at hzero
  have hh := measure_union_null hTop hzero
  rw [Set.union_compl_self, measure_univ] at hh
  exact one_ne_zero hh
