import Mathlib

/-!
# Finite version of Mehlers formula?
[Source](https://mathoverflow.net/questions/401389)
-/

namespace OMA.S_mo_401389

/-- Physicist's Hermite polynomials `H_n(x)`, defined by `H_0(x) = 1`, `H_1(x) = 2x`,
and `H_{n+2}(x) = 2x H_{n+1}(x) - 2(n+1) H_n(x)`. -/
noncomputable def physHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * physHermite (n + 1) x - 2 * (n + 1 : ℝ) * physHermite n x

/-- The Mehler kernel `(1 - t^2)^{-1/2} exp(-(t^2 (x^2 + y^2) - 2 t x y) / (1 - t^2))`. -/
noncomputable def mehlerKernel (x y t : ℝ) : ℝ :=
  (1 / Real.sqrt (1 - t ^ 2)) *
    Real.exp (-((t ^ 2 * (x ^ 2 + y ^ 2) - 2 * t * x * y) / (1 - t ^ 2)))

/-- Exact finite version of Mehler's formula for all `N : ℕ`, `x, y : ℝ`, and `|t| < 1`. -/
theorem main :
    ∀ (N : ℕ) (x y t : ℝ), |t| < 1 →
      ∑ n ∈ Finset.range (N + 1),
          t ^ n / (2 ^ n * (n.factorial : ℝ)) * physHermite n x * physHermite n y =
        mehlerKernel x y t *
          (1 - (1 / (2 ^ (N + 1) * (N.factorial : ℝ))) *
            ∫ s in (0 : ℝ)..t,
              s ^ N / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2)) *
                Real.exp ((s ^ 2 * (x ^ 2 + y ^ 2) - 2 * s * x * y) / (1 - s ^ 2)) *
                ((1 - s ^ 2) * physHermite (N + 1) x * physHermite (N + 1) y
                  + 2 * s * (s * y - x) * physHermite (N + 1) x * physHermite N y
                  + 2 * s * (s * x - y) * physHermite N x * physHermite (N + 1) y
                  + 2 * (N + 1 : ℝ) * s * (1 - s ^ 2) * physHermite N x * physHermite N y)) := by
  sorry

end OMA.S_mo_401389
