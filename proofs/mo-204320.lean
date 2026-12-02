import OMAStatements.S_mo_204320
import Mathlib
open OMA.S_mo_204320 in
theorem OMA.mem_cut_mk_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x y : V) :
    s(x, y) ∈ cut G S ↔ G.Adj x y ∧ ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) := by
  simp only [cut, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨h, a, ha, b, hb, he⟩
    refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro ⟨h, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact ⟨h, x, hx, y, hy, rfl⟩
    · exact ⟨h, y, hy, x, hx, Sym2.eq_swap⟩

open OMA.S_mo_204320 in
theorem OMA.cut_symmDiff_aux {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    cut G (symmDiff S T) = (cut G S \ cut G T) ∪ (cut G T \ cut G S) := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Finset.mem_union, Finset.mem_sdiff, OMA.mem_cut_mk_aux, Finset.mem_symmDiff]
    by_cases hxy : G.Adj x y <;> by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
      by_cases hx' : x ∈ T <;> by_cases hy' : y ∈ T <;> simp [hxy, hx, hy, hx', hy']

theorem OMA.card_union_sdiff_aux {α : Type} [DecidableEq α] (A B : Finset α) :
    ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card := by
  rw [Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun x hx hx' => (Finset.mem_sdiff.mp hx').2 (Finset.mem_sdiff.mp hx).1)

theorem OMA.solution : type_of% @OMA.S_mo_204320.main := by
  intro V _ _ G _ S
  constructor
  · intro hmax T
    have h1 := hmax (symmDiff S T)
    rw [OMA.cut_symmDiff_aux, OMA.card_union_sdiff_aux] at h1
    have h2 := Finset.card_sdiff_add_card_inter (OMA.S_mo_204320.cut G S) (OMA.S_mo_204320.cut G T)
    have h3 := Finset.card_sdiff_add_card_inter (OMA.S_mo_204320.cut G T) (OMA.S_mo_204320.cut G S)
    rw [Finset.inter_comm] at h3
    omega
  · intro h S'
    have h1 := h (symmDiff S S')
    rw [OMA.cut_symmDiff_aux, OMA.card_union_sdiff_aux] at h1
    have e : OMA.S_mo_204320.cut G S ∩ ((OMA.S_mo_204320.cut G S \ OMA.S_mo_204320.cut G S') ∪
        (OMA.S_mo_204320.cut G S' \ OMA.S_mo_204320.cut G S)) =
        OMA.S_mo_204320.cut G S \ OMA.S_mo_204320.cut G S' := by
      ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [e] at h1
    have h2 := Finset.card_sdiff_add_card_inter (OMA.S_mo_204320.cut G S) (OMA.S_mo_204320.cut G S')
    have h3 := Finset.card_sdiff_add_card_inter (OMA.S_mo_204320.cut G S') (OMA.S_mo_204320.cut G S)
    rw [Finset.inter_comm] at h3
    omega

