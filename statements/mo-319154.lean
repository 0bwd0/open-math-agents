import Mathlib

/-!
# The use of dissipation in parabolic equations
[Source](https://mathoverflow.net/questions/319154)
-/

namespace OMA.S_mo_319154

open MeasureTheory FourierTransform SchwartzMap

abbrev R2 := EuclideanSpace ℝ (Fin 2)

noncomputable def fracDeriv (s : ℝ) (u : 𝓢(R2, ℝ)) (x : R2) : ℝ :=
  (𝓕⁻ (fun ξ : R2 => ((‖ξ‖ ^ s : ℝ) : ℂ) • 𝓕 (fun y : R2 => (u y : ℂ)) ξ) x).re

theorem main :
    ∀ (q s : ℝ), 2 < q → 1 < s → ∃ C : ℝ, 0 < C ∧
      ∀ u : 𝓢(R2, ℝ),
        ∫ x : R2, ‖gradient (fracDeriv s u) x‖ ^ 2 ≤
          C * ((∫ x : R2, ‖gradient (fun y => |fracDeriv s u y| ^ (q / 2)) x‖ ^ 2) +
               ∫ x : R2, |fracDeriv s u x| ^ q) := by
  sorry

end OMA.S_mo_319154
