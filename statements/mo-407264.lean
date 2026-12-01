import Mathlib

/-!
# Computing global maximum
[Source](https://mathoverflow.net/questions/407264)
-/

namespace OMA.S_mo_407264

noncomputable def g (z : ℂ) : ℝ :=
  Real.arcosh ((‖z‖ + ‖z - 4‖) / 4)

noncomputable def obj (lam : ℝ) (E : ℂ) : ℝ :=
  g (E ^ 2 + Complex.I * (lam : ℂ) * E) - g (E ^ 2 - Complex.I * (lam : ℂ) * E)

noncomputable def f (lam : ℝ) : ℝ :=
  Real.arcosh (max (1 + lam ^ 2) (|lam| + Real.sqrt (1 + lam ^ 2 / 2)))

theorem main : ∀ lam : ℝ, IsGreatest (Set.range (obj lam)) (f lam) := by
  sorry

end OMA.S_mo_407264
