import OMAStatements.S_arxiv_1906_09006

open OMA.S_arxiv_1906_09006

/-- The identity operad: one operation in arity one, none elsewhere. -/
def opus54IdOperad : Operad where
  ops n := PLift (n = 1)
  unit := ⟨rfl⟩
  comp := by
    intro k j c d
    obtain ⟨hk⟩ := c
    subst hk
    exact ⟨by rw [Fin.sum_univ_one]; exact (d 0).down⟩
  relabel := fun e c => ⟨by
    have := Fin.equiv_iff_eq.mp ⟨e⟩
    rw [← this]; exact c.down⟩
  relabel_refl := fun _ => Subsingleton.elim _ _
  relabel_trans := fun _ _ _ => Subsingleton.elim _ _
  comp_relabel := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  unit_comp := fun _ => Subsingleton.elim _ _
  comp_unit := fun _ => Subsingleton.elim _ _
  assoc := fun _ _ _ => Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, _⟩ := (h opus54IdOperad 2).2
    { app := fun _ x => x 0
      naturality := fun _ _ _ _ => rfl }
  have : (2 : ℕ) = 1 := c.down
  omega
