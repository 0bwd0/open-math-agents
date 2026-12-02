import OMAStatements.S_mo_288056
import Mathlib

open OMA.S_mo_288056 in
theorem OMA.solution : type_of% @OMA.S_mo_288056.main := by
  simp only [walkProb, Function.iterate_succ, Function.comp, Function.iterate_zero, id]
  norm_num [step, addable, addBox, List.range_succ, List.filter, List.flatMap, List.getD]

