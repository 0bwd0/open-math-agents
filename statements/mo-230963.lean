import Mathlib

/-! # No domain-independent bound for the Neumann problem
https://mathoverflow.net/questions/230963

Already on bounded intervals, for fixed positive flux and mass coefficient, smooth
weak solutions can exceed any proposed bound everywhere. Tests are the absolutely
continuous representatives of interval H¹ functions (square integrable derivative).
-/
namespace OMA.S_mo_230963
open Set MeasureTheory

 theorem main : ∀ (α lam : ℝ), 0 < α → 0 < lam → ∀ M : ℝ,
    ∃ (r : ℝ) (u : ℝ → ℝ), 0 < r ∧ ContDiff ℝ ⊤ u ∧
      (∀ φ : ℝ → ℝ, AbsolutelyContinuousOnInterval φ (-r) r →
        MemLp (deriv φ) 2 (volume.restrict (Ioo (-r) r)) →
        (∫ x in (-r)..r, deriv u x * deriv φ x + lam * u x * φ x) =
          α * (φ (-r) + φ r)) ∧ (∀ x ∈ Ioo (-r) r, M + 1 ≤ u x) := by sorry
end OMA.S_mo_230963
