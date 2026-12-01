import Mathlib

/-! # Invariant measure for composition on space of continuous functions
https://mathoverflow.net/questions/345362 -/
namespace OMA.S_mo_345362
open MeasureTheory
abbrev E (d : ℕ) := Fin d → ℝ
abbrev Maps (d : ℕ) := C(E d, E d)

theorem main : ∀ d : ℕ, 0 < d → letI := borel (Maps d); ∃ μ : Measure (Maps d),
    IsProbabilityMeasure μ ∧ NoAtoms μ ∧ ∀ g : Maps d,
    MeasurePreserving (fun f : Maps d => f.comp g) μ μ := by sorry
end OMA.S_mo_345362
