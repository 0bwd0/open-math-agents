import Mathlib

/-!
# Definite integral probably equal to zeta with known (but unusable) closed form for the indefinite integral
[Source](https://mathoverflow.net/questions/140292)
-/

namespace OMA.S_mo_140292

noncomputable def F (x : ℝ) : ℝ :=
  -(Real.arctan (Real.cot (Real.pi * x)) / Real.pi) + 1 / 2

noncomputable def Z (s : ℂ) : ℂ :=
  s / (s - 1) - 1 / 2 +
    s * ∫ x in Set.Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

theorem main :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = riemannZeta s := by
  sorry

end OMA.S_mo_140292
