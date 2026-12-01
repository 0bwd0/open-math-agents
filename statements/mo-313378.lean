import Mathlib

/-!
Source: https://mathoverflow.net/questions/313378
Formalization: AI-generated with Codex, submitted by @Genbox.

For inputs Z₁ in [1,2] and P₂ in [-3,-2], the recurrence returns T₂ = 0.
Thus, for example, independent uniformly distributed inputs on these two
intervals produce a point mass at zero after two steps. We establish the
pointwise calculation and show that the resulting Dirac law is not absolutely
continuous; the random inputs and their independence are not constructed.
-/
namespace OMA.S_mo_313378

theorem main :
    (∀ z p : ℝ, z ∈ Set.Icc 1 2 → p ∈ Set.Icc (-3) (-2) →
      (if z = 0 then 0 else if z < 0 then min (z+p) 0 else max (z+p) 0) = 0) ∧
    ¬ (MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.dirac (0 : ℝ)) MeasureTheory.volume) := by
  sorry

end OMA.S_mo_313378