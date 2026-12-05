import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3

-- Step Erdos1191.erdos_1191.parts.i.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R1.H2.R3
-- Credit: @0bwd0
-- H2 := ∀ (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],     (S.filter p).card = ((↑S : Set ℕ) ∩ {a : ℕ | p a}).ncard

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H2 := by
  intro S p hp
  have hfin : ((↑S : Set ℕ) ∩ {a : ℕ | p a}).Finite :=
    S.finite_toSet.subset (by intro x hx; exact hx.1)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext x
  simp
