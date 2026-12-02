import OMAStatements.S_mo_166116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [OMA.S_mo_166116.u, OMA.S_mo_166116.v]
  · simp [Fin.sum_univ_two, OMA.S_mo_166116.u, OMA.S_mo_166116.v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have h1 := hu 1
    have h2 := hv 1
    simp [OMA.S_mo_166116.u, OMA.S_mo_166116.v] at h1 h2
    rcases h1 with h1 | h1
    · exact hs h1
    · rw [h1] at h2; simp at h2
