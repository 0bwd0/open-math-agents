import OMAStatements.S_mo_415945
import Mathlib

open NumberField NumberField.InfinitePlace in
theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun w => ?_⟩
  by_contra hw
  have hc : w.IsComplex := not_isReal_iff_isComplex.mp hw
  have hr : ¬ w.IsUnramified ℚ := by
    rw [not_isUnramified_iff]
    exact ⟨hc, IsTotallyReal.isReal _⟩
  have he := even_nat_card_aut_of_not_isUnramified hr
  exact (Nat.not_even_iff_odd.mpr hodd) he

