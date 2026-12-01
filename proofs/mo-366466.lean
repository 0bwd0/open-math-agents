import OMAStatements.S_mo_366466
import Mathlib
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366466.main) := by
  intro h
  let a : Fin 2 → Fin 2 → Fin 2 → ℂ := fun k i j => if i = 0 ∧ k = j then 1 else 0
  obtain ⟨u, hu⟩ := h 2 (by decide) a (by
    intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [a, Fin.sum_univ_two]) (by
    intro k l; fin_cases k <;> fin_cases l <;> norm_num [a, Fin.sum_univ_two]) (by
    intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [a, Fin.sum_univ_two])
  have hf := (hu 1 1).2
  norm_num [a, Fin.sum_univ_two] at hf
