import Mathlib

/-! # Hölder continuity of Radon transform of smooth function
Source: https://mathoverflow.net/questions/421899

The requested bounds already fail in dimension one, without using the singular normal zero.
For nonzero `w` the delta change-of-variable formula gives `f (b/w) / |w|`:
the linear coordinate has derivative `w` and the fiber is the singleton `{b/w}`.
We give a general obstruction and also exhibit a positive smooth integrable example.
-/
namespace OMA.S_mo_421899
noncomputable section
open scoped ContDiff

def radon (f : ℝ → ℝ) (w b : ℝ) : ℝ := f (b / w) / |w|

def failsBounds (f : ℝ → ℝ) : Prop :=
  (¬ ∃ M : ℝ, ∀ w : ℝ, w ≠ 0 → ∀ b : ℝ, |radon f w b| ≤ M) ∧
  (¬ ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ w : ℝ, w ≠ 0 → ∀ b b' : ℝ,
    |radon f w b' - radon f w b| ≤ C * |b' - b| ^ α)

theorem main :
    (∀ f : ℝ → ℝ, (∃ x, f x ≠ 0) → (∃ x y, f x ≠ f y) → failsBounds f) ∧
    (∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ MeasureTheory.Integrable f ∧ (∀ x, 0 < f x) ∧ failsBounds f) := by
  sorry
end
end OMA.S_mo_421899
