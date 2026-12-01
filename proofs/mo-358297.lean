import OMAStatements.S_mo_358297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358297.main := by
  constructor
  · intro e ⟨i, j, hij⟩
    have hs : (Finset.univ.filter fun p : Fin 2 × Fin 2 => e p.1 p.2 = true) ⊆ Finset.univ.erase (i,j) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      simp [hij] at hp
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ (i,j))]
    decide
  · refine ⟨fun i j => decide ((i,j) ≠ (0,0)), ⟨0,0,by decide⟩, ?_⟩
    decide
