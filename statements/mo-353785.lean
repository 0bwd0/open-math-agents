import Mathlib

/-!
# Reconstructing a sine wave using square waves and Möbius inversion: L² convergence?
[Source](https://mathoverflow.net/questions/353785)
-/

namespace OMA.S_mo_353785

open Filter MeasureTheory
open scoped Topology

/-- The 1-periodic square wave function: `1` on `(0, 1/2)`, `-1` on `(1/2, 1)`,
and `0` at `0` and `1/2` (modulo `1`). -/
noncomputable def squareWave (x : ℝ) : ℝ :=
  if Int.fract x = 0 ∨ Int.fract x = 1 / 2 then 0
  else if Int.fract x < 1 / 2 then 1
  else -1

/-- The `N`-th partial sum of the Möbius-weighted square wave series
`∑_{m=0}^{N-1} (μ(2m+1) / (2m+1)) * s((2m+1) x)`. -/
noncomputable def partialSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N,
    ((ArithmeticFunction.moebius (2 * m + 1) : ℝ) / (2 * m + 1 : ℝ)) *
      squareWave ((2 * m + 1 : ℝ) * x)

/-- The Möbius-weighted square wave series converges in `L²(ℝ/ℤ)` to `(4 / π) * sin(2πx)`. -/
theorem main :
    Tendsto
      (fun N : ℕ =>
        eLpNorm (fun x : ℝ => partialSum N x - (4 / Real.pi) * Real.sin (2 * Real.pi * x)) 2
          (volume.restrict (Set.Ioc (0 : ℝ) 1)))
      atTop (𝓝 0) := by
  sorry

end OMA.S_mo_353785
