import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential hitting times and a killed generator

Source: https://mathoverflow.net/questions/362713

For a conservative symmetric semigroup the integral against the finite
reference measure is preserved. A bounded positive hitting-time moment
cannot satisfy the proposed global generator equation. For the killed
semigroup outside the target, subtracting the boundary value one yields
the integral identity below. Its one-sided Banach-space derivative is
the exact generator value -u-1 for the shifted function u.
-/

open MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_362713

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (u one : E) (Qone Qu : ℝ → E),
      Continuous Qone → Qone 0 = one →
      (∀ t ≥ 0, Qu t = Real.exp (-t) •
        (u - ∫ s in (0 : ℝ)..t, Real.exp s • Qone s)) →
      HasDerivWithinAt Qu (-u - one) (Ici 0) 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : E) (L : E →L[ℝ] ℝ) (T : ℝ → E),
      0 < L u → (∀ t ≥ 0, L (T t) = L u) →
      ¬ HasDerivWithinAt T (-u) (Ici 0) 0) := by
  sorry


end OMA.S_mo_362713
