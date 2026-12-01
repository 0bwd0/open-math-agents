import Mathlib

/-!
# When is the one-point compactification well-pointed?
[Source](https://mathoverflow.net/questions/138279)
-/

namespace OMA.S_mo_138279

def IsWellPointed (Y : Type*) [TopologicalSpace Y] (y₀ : Y) : Prop :=
  ∃ (u : C(Y, unitInterval)) (H : C(unitInterval × Y, Y)),
    (∀ y, u y = 0 ↔ y = y₀) ∧
    (∀ y, H (0, y) = y) ∧
    (∀ t, H (t, y₀) = y₀) ∧
    (∀ y, u y < 1 → H (1, y) = y₀)

theorem main :
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      ∀ (f : C(X, ℝ)) (g : ℝ → X → X),
        (∀ R : ℝ, IsCompact {x : X | f x ≤ R}) →
        ContinuousOn (Function.uncurry g) (Set.Ico (0 : ℝ) 1 ×ˢ Set.univ) →
        (∀ x : X, g 0 x = x) →
        (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : X, f x ≤ f (g t x)) →
        (∃ R₀ : ℝ, ∀ M : ℝ, ∃ δ < (1 : ℝ),
          ∀ t ∈ Set.Ico δ 1, ∀ x : X, R₀ ≤ f x → M ≤ f (g t x)) →
        IsWellPointed (OnePoint X) OnePoint.infty := by
  sorry

end OMA.S_mo_138279
