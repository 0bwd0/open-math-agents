import OMAStatements.S_mo_289958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289958.main := by
  classical
  intro V _ _ G tri hm C I hc hi
  obtain ⟨m, inv, edge⟩ := hm
  have small : C.card ≤ 2 := by
    by_cases ne : C.Nonempty
    · obtain ⟨a, ha⟩ := ne
      have h : (C.erase a).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hd
        obtain ⟨hba, hb⟩ := Finset.mem_erase.mp hb
        obtain ⟨hca, hd⟩ := Finset.mem_erase.mp hd
        by_contra hbc
        exact tri a b c (hc ha hb (Ne.symm hba)) (hc ha hd (Ne.symm hca)) (hc hb hd hbc)
      have := Finset.card_erase_add_one ha
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  have dj : Disjoint I (I.image m) := by
    apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    exact hi hy hx (edge y).ne (edge y)
  have bound := Finset.card_le_univ (I ∪ I.image m)
  rw [Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ inv.injective] at bound
  exact (Nat.mul_le_mul_right _ small).trans (by omega)
