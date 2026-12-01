import Mathlib

/-! # Positivity of an operator on a compact subset of a manifold
https://mathoverflow.net/questions/407866

Specialize to the trivial real line bundle on the circle, with K the entire circle.
Sections are represented by their smooth periodic lifts. The operator in this
instance is the second derivative in the angular coordinate.
-/
namespace OMA.S_mo_407866

open scoped ContDiff
noncomputable abbrev T : ℝ := 2 * Real.pi
def Section (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ Function.Periodic f T
noncomputable def P (f : ℝ → ℝ) := deriv (deriv f)
noncomputable def pairing (f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..T, f x * g x

theorem main : (∀ f g, Section f → Section g → pairing (P f) g = pairing f (P g)) →
    ∃ k : ℝ, 0 < k ∧ ∀ f, Section f → 0 ≤ pairing (fun x => P f x + k * f x) f := by sorry

end OMA.S_mo_407866
