import OMAStatements.S_mo_271939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271939.main := by
  intro n adj _ hH
  obtain ⟨f, hf, hft⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun s => Finset.univ.filter (fun t => adj s t))).1 hH
  have hb : Function.Bijective f := (Finite.injective_iff_bijective).1 hf
  refine ⟨fun s t => if f s = t then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro s t; dsimp only; split_ifs <;> norm_num
  · intro s t h
    have := hft s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    dsimp only; split_ifs with h1
    · exact absurd (h1 ▸ this) h
    · rfl
  · intro s
    simp
  · intro t
    obtain ⟨s0, hs0⟩ := hb.2 t
    rw [Finset.sum_eq_single s0]
    · simp [hs0]
    · intro b _ hb0
      have : f b ≠ t := fun h => hb0 (hf (h.trans hs0.symm))
      simp [this]
    · simp
