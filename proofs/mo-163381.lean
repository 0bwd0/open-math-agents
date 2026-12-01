import OMAStatements.S_mo_163381
import Mathlib

open OMA.S_mo_163381

theorem OMA.solution : type_of% @OMA.S_mo_163381.main := by
  intro n hn
  have hu : UniformContinuous (@profile n) := by
    change UniformContinuous (Subtype.val ∘ (fun p : Domain n => p.2))
    exact uniformContinuous_subtype_val.comp uniformContinuous_snd
  refine ⟨hu, ?_, ?_⟩
  · intro T hT
    refine ⟨⟨T, ?_⟩, hu.uniformContinuousOn⟩
    intro p hp
    change |p.2.1| ≤ T
    rw [abs_of_nonneg p.2.property]
    exact hp
  · rintro ⟨⟨C, hC⟩, _⟩
    have h0 : 0 ≤ |C| + 1 := by linarith [abs_nonneg C]
    have hb := hC ((0, ⟨|C|+1, h0⟩) : Domain n) (Set.mem_univ _)
    change abs (|C| + 1) ≤ C at hb
    rw [abs_of_nonneg h0] at hb
    linarith [le_abs_self C]
