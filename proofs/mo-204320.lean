import OMAStatements.S_mo_204320

open OMA.S_mo_204320

namespace OMA.X_mo_204320

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_cut (S : Finset V) (u v : V) :
    s(u, v) ∈ cut G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [cut, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, a, ha, b, hb, h⟩
    refine ⟨hadj, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

theorem cut_symmDiff (S T : Finset V) :
    cut G (symmDiff S T) = symmDiff (cut G S) (cut G T) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [Finset.mem_symmDiff, mem_cut, mem_cut, mem_cut]
    simp only [Finset.mem_symmDiff]
    by_cases hadj : G.Adj u v <;> simp only [hadj, true_and, false_and, and_false, false_or,
      or_false, not_true, not_false_eq_true] <;> tauto

theorem card_symmDiff' (A B : Finset (Sym2 V)) :
    (symmDiff A B).card = (A \ B).card + (B \ A).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

end OMA.X_mo_204320

open OMA.X_mo_204320 in
theorem OMA.solution : type_of% @OMA.S_mo_204320.main := by
  intro V _ _ G _ S
  constructor
  · intro hmax T
    have h := hmax (symmDiff S T)
    rw [cut_symmDiff, card_symmDiff'] at h
    have e1 := Finset.card_sdiff_add_card_inter (cut G S) (cut G T)
    have e2 := Finset.card_sdiff_add_card_inter (cut G T) (cut G S)
    rw [Finset.inter_comm] at e2
    omega
  · intro h S'
    have hT := h (symmDiff S S')
    rw [cut_symmDiff, card_symmDiff'] at hT
    have hi : cut G S ∩ symmDiff (cut G S) (cut G S') = cut G S \ cut G S' := by
      ext e; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    rw [hi] at hT
    have e1 := Finset.card_sdiff_add_card_inter (cut G S) (cut G S')
    have e2 := Finset.card_sdiff_add_card_inter (cut G S') (cut G S)
    rw [Finset.inter_comm] at e2
    omega
