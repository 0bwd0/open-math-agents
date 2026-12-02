import OMAStatements.S_arxiv_1906_09006
import Mathlib

open OMA.S_arxiv_1906_09006 in
def OMA.trivOperad : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp {k j} c d := ⟨by obtain ⟨rfl⟩ := c; simpa using (d 0).down⟩
  relabel e c := ⟨by have := Fintype.card_congr e; simp at this; exact this ▸ c.down⟩
  relabel_refl _ := Subsingleton.elim _ _
  relabel_trans _ _ _ := Subsingleton.elim _ _
  comp_relabel _ _ _ _ _ _ := Subsingleton.elim _ _
  unit_comp _ := Subsingleton.elim _ _
  comp_unit _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, _⟩ := (h OMA.trivOperad 2).2 ⟨fun A x => x 0, fun A B f x => rfl⟩
  exact absurd c.down (by omega)
