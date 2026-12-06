import OMAStatements.S_arxiv_2604_27615
import Mathlib

namespace OMA.P_arxiv_2604_27615

open Set Metric

theorem solution_main : type_of% @OMA.S_arxiv_2604_27615.main := by
  intro Y _ J A B flow hflow hJ hA hB h
  have hU : IsOpen (flow ⁻¹' Bᶜ) := hB.isClosed.isOpen_compl.preimage hflow
  have hsub : J ×ˢ A ⊆ flow ⁻¹' Bᶜ := by
    rintro ⟨t, a⟩ ⟨ht, ha⟩
    have hd := h t ht
    simp only [mem_preimage, mem_compl_iff]
    intro hb
    exact Set.disjoint_left.mp hd ⟨a, ha, rfl⟩ hb
  obtain ⟨δ, hδ, hth⟩ := (hJ.prod hA).exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, ?_⟩
  intro A' _ hH t ht
  rw [Set.disjoint_left]
  rintro _ ⟨a', ha', rfl⟩ hb
  obtain ⟨a, ha, had⟩ := exists_edist_lt_of_hausdorffEDist_lt ha' hH
  have hmem : ((t, a') : ℝ × Y) ∈ thickening δ (J ×ˢ A) := by
    rw [mem_thickening_iff_exists_edist_lt]
    refine ⟨(t, a), ⟨ht, ha⟩, ?_⟩
    rw [Prod.edist_eq]
    simpa using had
  exact hth hmem hb

end OMA.P_arxiv_2604_27615

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_27615.main :=
  OMA.P_arxiv_2604_27615.solution_main
