import Mathlib
/-! # Is every bijective analytic map bi-analytic?
https://mathoverflow.net/questions/244105 -/
namespace OMA.S_mo_244105

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (U : Set E) (V : Set F) (f : E → F), IsOpen U → IsOpen V → AnalyticOnNhd ℂ f U →
    Set.BijOn f U V → ∃ g : F → E, AnalyticOnNhd ℂ g V ∧ Set.LeftInvOn g f U ∧ Set.RightInvOn g f V := by sorry

end OMA.S_mo_244105
