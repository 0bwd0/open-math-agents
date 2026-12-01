import Mathlib

/-!
# Complex integral
[Source](https://mathoverflow.net/questions/300299)
-/

namespace OMA.S_mo_300299

/-- The open sector `S_α = {z ∈ ℂ | |arg z| < α}`. -/
noncomputable def sector (α : ℝ) : Set ℂ :=
  {z : ℂ | |Complex.arg z| < α}

theorem main :
    ∀ (ω α : ℝ), 0 < ω → ω < α → α < Real.pi →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ lam : ℂ, lam ∉ sector α →
          ∃ f : ℝ → ℂ,
            (∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
              Filter.Tendsto
                (fun R : ℝ =>
                  ∫ (s : ℝ) in (-R)..R,
                    Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) /
                      (Complex.exp (s : ℂ) - lam))
                Filter.atTop (nhds (f t))) ∧
            MeasureTheory.IntegrableOn (fun t : ℝ => ‖f t‖) (Set.Ioi (0 : ℝ)) ∧
            ∫ t in Set.Ioi (0 : ℝ), ‖f t‖ ≤ C' / ‖lam‖ := by
  sorry

end OMA.S_mo_300299
