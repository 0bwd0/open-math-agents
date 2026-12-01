import Mathlib

/-!
# Maximum of a mollified/convolution function
[Source](https://mathoverflow.net/questions/186083)
-/

namespace OMA.S_mo_186083

theorem main :
    ∀ (ε : ℝ) (φ : ℝ → ℝ),
      0 < ε →
      Continuous φ →
      (∀ y ∈ Set.Icc (-ε) ε, 0 ≤ φ y) →
      0 < ∫ y in (-ε)..ε, φ y →
      ∃ f : ℝ → ℝ,
        Continuous f ∧
        (∀ x : ℝ, 0 < f x) ∧
        (∀ x : ℝ, f (-x) = f x) ∧
        (∀ x : ℝ, x ≠ 0 → f x < f 0) ∧
        ¬ ∃! x₀ : ℝ, ∀ x : ℝ,
          (∫ y in (-ε)..ε, φ y * f (x - y)) ≤ (∫ y in (-ε)..ε, φ y * f (x₀ - y)) := by
  sorry

end OMA.S_mo_186083
