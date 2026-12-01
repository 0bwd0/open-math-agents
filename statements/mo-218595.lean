import Mathlib

/-! # Derivatives of O-regular varying functions are O-regular varying functions?

Source: https://mathoverflow.net/questions/218595
-/
namespace OMA.S_mo_218595

open Filter Set

/-- Positivity on a tail and two-sided multiplicative comparison with each dilation. -/
def ORegular (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < f x) ∧ ∀ t : ℝ, 0 < t →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ x in atTop, c * f x ≤ f (t*x) ∧ f (t*x) ≤ C * f x

theorem main : ∀ (a : ℝ) (f : ℝ → ℝ), 0 ≤ a →
    (∀ x ∈ Ici a, 0 < f x) → DifferentiableOn ℝ f (Ici a) → ORegular f →
    (∃ b ≥ a, MonotoneOn (deriv f) (Ici b) ∨ AntitoneOn (deriv f) (Ici b)) →
    ORegular (deriv f) := by sorry

end OMA.S_mo_218595
