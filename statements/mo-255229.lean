import Mathlib

/-!
# integrating with respect to parameters in beta function
[Source](https://mathoverflow.net/questions/255229)
-/

namespace OMA.S_mo_255229

theorem main :
    ∀ (p φ t : ℝ),
      0 < p → p < 1 → 0 < φ → 0 < t → t < 1 →
      (∫ s in t..1,
        (1 / ProbabilityTheory.beta (1 + s * φ) (1 + φ * (1 - s))) *
          p ^ (s * φ) * (1 - p) ^ (φ * (1 - s))) =
        ∫ x in (0 : ℝ)..p, x ^ (t * φ - 1) * (1 - x) ^ (φ * (1 - t)) := by
  sorry

end OMA.S_mo_255229
