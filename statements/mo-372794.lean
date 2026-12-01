import Mathlib

/-! # How to give a Borel set whose projection is not Borel?
https://mathoverflow.net/questions/372794 -/

namespace OMA.S_mo_372794

abbrev Baire := ℕ → ℕ

theorem main : ∃ C : Set (Baire × Baire), IsClosed C ∧
    ¬ MeasurableSet (Prod.fst '' C) := by sorry

end OMA.S_mo_372794
