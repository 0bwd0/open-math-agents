import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have hA : M.IsAcyclic := by
    intro u c hc
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support
    obtain ⟨w, hw, hwu⟩ := hM u
    have hsub : c.toSubgraph.neighborSet u ⊆ {w} := by
      intro x hx
      exact hwu x (c.toSubgraph.neighborSet_subset u hx)
    have := Set.ncard_le_ncard hsub (Set.finite_singleton w)
    rw [h2, Set.ncard_singleton] at this
    omega
  exact (SimpleGraph.Iso.map π M).isAcyclic_iff.mp hA
