import OMAStatements.S_mo_177396
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra hz
    rw [not_le] at hz
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hz
    have := hC n
    rw [norm_pow] at this
    linarith
  · intro hz
    refine ⟨1, fun n => ?_⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz

