import OMAStatements.S_mo_223262
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  let _ : TopologicalSpace Bool := ⊤
  have hsep : TopologicalSpace.SeparableSpace Bool := by
    refine ⟨⟨{true}, Set.countable_singleton _, ?_⟩⟩
    intro x
    rw [mem_closure_iff_nhds]
    intro t ht
    rw [nhds_top, Filter.mem_top] at ht
    subst ht
    exact ⟨true, trivial, rfl⟩
  have hsepP : TopologicalSpace.SeparableSpace (ℝ → Bool) := by
    refine ⟨⟨{fun _ => true}, Set.countable_singleton _, ?_⟩⟩
    intro x
    rw [mem_closure_iff_nhds]
    intro t ht
    rw [nhds_pi] at ht
    simp only [nhds_top, Filter.pi, Filter.comap_top, iInf_top, Filter.mem_top] at ht
    subst ht
    exact ⟨fun _ => true, trivial, rfl⟩
  have hc := (h ℝ Bool hsep ⟨true, false, by decide⟩).1 hsepP
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
