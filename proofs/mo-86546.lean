import OMAStatements.S_mo_86546
import Mathlib

open OMA.S_mo_86546 in
theorem OMA.aux_mo_86546 : ∀ a < 13, ∀ b < 13, a + b ≤ 12 →
    ((((partitions (a + b)).filter (fun t => cRes 0 t = a ∧ cRes 1 t = b)).map a0).sum : ℤ)
      = rhsCoeff a b := by
  unfold rhsCoeff
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_86546.main := by
  intro a b h
  exact OMA.aux_mo_86546 a (by omega) b (by omega) h
