import Mathlib

namespace OMA.S_mo_235103

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

/--
RandomGuy, Question on Wiener processes not hitting 0.
https://mathoverflow.net/questions/235103

The probability that a standard Wiener process avoids zero throughout the closed
interval from a to b equals the probability that the maximum of its increments
from a through b is strictly less than the absolute value at a. Both equal the
probability that the absolute value of the second standard normal scaled by
the square root of b minus a is at most the absolute value of the first
standard normal scaled by the square root of a.

The opening sentence uses a real standard Wiener process and 0 ≤ a < b.
We use Mathlib's IsBrownianReal, with standard Brownian finite-dimensional
laws and almost surely continuous paths. The time type and endpoints are
nonnegative reals, and a < b makes their truncated difference agree with
the ordinary real difference. The definition of the shifted process in
the question is used directly in the real supremum over the closed
increment interval. The displayed chain uses measure values under P,
with the strict comparison in the middle and the weak comparison at the
end. The last sentence specifying X and Y is represented by their laws
with mean zero and variance one and by their mutual independence under P.

Numerical controls compared Simpson quadrature of the conditional survival
probability from reflection, also the conditional probability for the
increment maximum given the starting value in absolute value, with the
angular probability for the independent standard normal pair. For (a,b)
equal to (1,2), (1,5), and (4,5), both calculations gave 0.500000000,
0.295167235, and 0.704832765, respectively. At (0,1), all three probabilities
are zero by the zero initial value, the inclusion of time zero in the
supremum, and the absence of a standard normal atom at zero.
-/
theorem main :
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ (a b : ℝ≥0), a < b →
    ∀ (X Y : Ω → ℝ), HasLaw X (gaussianReal 0 1) P →
      HasLaw Y (gaussianReal 0 1) P → IndepFun X Y P →
    let pAvoid := P {ω | ∀ s ∈ Set.Icc a b, W s ω ≠ 0}
    let pSup := P {ω | sSup ((fun v => W (a + v) ω - W a ω) '' Set.Icc 0 (b - a)) <
      |W a ω|}
    let pNormal := P {ω | Real.sqrt (↑(b - a) : ℝ) * |Y ω| ≤ Real.sqrt (a : ℝ) * |X ω|}
    pAvoid = pSup ∧ pSup = pNormal := by
  sorry

end OMA.S_mo_235103
