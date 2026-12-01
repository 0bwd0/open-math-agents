import Mathlib

/-!
# Mutual Information - Correlation, Continuous Random Variables
[Source](https://mathoverflow.net/questions/236505)

Unlike the bivariate Gaussian case where mutual information is a strictly increasing
function of the correlation coefficient, continuous joint probability distributions on
`ℝ × ℝ` can simultaneously have Pearson correlation arbitrarily close to `1` and mutual
information arbitrarily close to `0` (while still being strictly positive and non-degenerate).
-/

namespace OMA.S_mo_236505

open MeasureTheory

noncomputable section

def marginalX (p : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, p (x, y)

def marginalY (p : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, p (x, y)

def meanX (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, z.1 * p z

def meanY (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, z.2 * p z

def varX (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (z.1 - meanX p) ^ 2 * p z

def varY (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (z.2 - meanY p) ^ 2 * p z

def covXY (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, (z.1 - meanX p) * (z.2 - meanY p) * p z

def corr (p : ℝ × ℝ → ℝ) : ℝ :=
  covXY p / Real.sqrt (varX p * varY p)

def mutualInfo (p : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, p z * Real.log (p z / (marginalX p z.1 * marginalY p z.2))

def IsValidJointDensity (p : ℝ × ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧
  Integrable p ∧
  (∫ z : ℝ × ℝ, p z) = 1 ∧
  Integrable (fun z : ℝ × ℝ => z.1 * p z) ∧
  Integrable (fun z : ℝ × ℝ => z.2 * p z) ∧
  Integrable (fun z : ℝ × ℝ => z.1 ^ 2 * p z) ∧
  Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * p z) ∧
  Integrable (fun z : ℝ × ℝ => z.1 * z.2 * p z) ∧
  Integrable (fun z : ℝ × ℝ => p z * Real.log (p z / (marginalX p z.1 * marginalY p z.2))) ∧
  0 < varX p ∧
  0 < varY p

theorem main :
    ∀ r ε : ℝ, r < 1 → 0 < ε →
      ∃ p : ℝ × ℝ → ℝ,
        IsValidJointDensity p ∧
        r < corr p ∧
        corr p < 1 ∧
        0 < mutualInfo p ∧
        mutualInfo p < ε := by
  sorry

end

end OMA.S_mo_236505
