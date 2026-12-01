import Mathlib

/-! # One-dimensional integral equation uniquely solvable?
https://mathoverflow.net/questions/274992

A sufficient condition using an approximation of each kernel row by a multiple of a single row, with uniform row-integral error strictly less than one. The kernel rows are specified for real output arguments, since the fixed-point equation is on the real line; on the open positive quadrant they agree with the given continuous kernel vanishing at infinity.
-/
namespace OMA.S_mo_274992
open MeasureTheory Set
open scoped ZeroAtInfty

abbrev Pos := Ioi (0 : ℝ)

def Fixed (K : ℝ → ℝ → ℝ) (f : ℝ →C₀ ℝ) : Prop := ∀ q,
  IntegrableOn (fun p => K q p * f p) (Ioi 0) ∧
  f q = ∫ p in Ioi (0 : ℝ), K q p * f p

theorem main : ∀ (k : (Pos × Pos) →C₀ ℝ) (K : ℝ → ℝ → ℝ),
    (∀ q p : Pos, K q p = k (q,p)) →
    ((∀ x, 0 ≤ k x) ∨ (∀ x, k x ≤ 0)) →
    ∀ (q₀ : Pos) (a : ℝ → ℝ) (r : ℝ), 0 ≤ r → r < 1 →
    (∀ q, IntegrableOn (fun p => |K q p - a q * K q₀ p|) (Ioi 0) ∧
      (∫ p in Ioi (0 : ℝ), |K q p - a q * K q₀ p|) ≤ r) →
    ∀ f g : ℝ →C₀ ℝ, Fixed K f → Fixed K g → f ≠ 0 → ∃ c : ℝ, g = c • f := by
  sorry
end OMA.S_mo_274992
