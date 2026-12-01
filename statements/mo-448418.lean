import Mathlib

/-! # How to estimate an integral by the variation and upper bound of the integrand?
https://mathoverflow.net/questions/448418

On any mesh extending the initial delta-grid up to c, choose the better of
the amplitude and accumulated oscillation estimates separately on each cell.
-/
namespace OMA.S_mo_448418
open MeasureTheory Set

noncomputable def variation (f : ℝ → ℝ) (x δ : ℝ) : ℝ :=
  sSup ((fun y => |f x - f y|) '' Icc x (x + δ))

theorem main : ∀ (f : ℝ → ℝ) (a c δ M : ℝ) (k n : ℕ) (p : ℕ → ℝ),
    Continuous f → 0 < δ → 0 < c → c < a →
    (∀ x ∈ Icc (0 : ℝ) a, |f x| ≤ M) → 0 < k → 0 < n → (k : ℝ) * δ < c →
    Monotone p → (∀ i ≤ k, p i = (i : ℝ) * δ) → p (k+n) = c →
    (∀ i < k+n, p (i+1) - p i ≤ δ) →
    |∫ x in (k : ℝ) * δ..c, (f x - f 0)| ≤
      ∑ i ∈ Finset.range n, (p (k+i+1) - p (k+i)) *
        min (M + |f 0|) (∑ j ∈ Finset.range (k+i+1), variation f (p j) (p (j+1) - p j)) := by
  sorry

end OMA.S_mo_448418
