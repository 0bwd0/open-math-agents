import Mathlib
/-! # On random Dirichlet distributions
https://mathoverflow.net/questions/55147

In dimension two write each simplex point as `(x,1-x)`. The outer
Dirichlet parameters are `(2,1)` and both coordinate multipliers are one.
-/
namespace OMA.S_mo_55147
noncomputable def betaDensity (p q x : ℝ) : ℝ :=
  Real.Gamma (p+q) / (Real.Gamma p * Real.Gamma q) * x ^ (p-1) * (1-x) ^ (q-1)
theorem main : ∀ x : ℝ, 0 < x → x < 1 →
    let t := Real.log (x / (1-x))
    let D := t^2 + Real.pi^2
    (∫ w in (0:ℝ)..1, betaDensity w (1-w) x * betaDensity 2 1 w) =
      2 / (x*(1-x)) * (x/D - 2*t/D^2) := by sorry
end OMA.S_mo_55147
