import Mathlib

/-!
# The central value of the Somos-4 family in OEIS A378125

The conjectural assertion in A378125 concerns every integer parameter m>0 or m<-1.
For those parameters the central Hasse–Weil value of the listed curve is zero.
Writing the original abscissa as −X and the original ordinate as
2Y+(m+1)X+1 gives the integral equation Y²+((m+1)X+1)Y=X(X+1)².
The value at 1 is taken on the complex analytic continuation from the
half-plane of absolute convergence of the Hasse–Weil series.

Source: https://oeis.org/A378125
Credit: @manolosake
-/

namespace OMA.S_oeis_a378125

def curve (m : ℤ) : WeierstrassCurve ℚ :=
  ⟨(m : ℚ) + 1, 2, 1, 1, 0⟩

def CentralZero (E : WeierstrassCurve ℚ) : Prop :=
  ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧
    (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ L 1 = 0

theorem main : ∀ m : ℤ, (0 < m ∨ m < -1) → CentralZero (curve m) := by
  sorry

end OMA.S_oeis_a378125
