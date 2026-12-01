import Mathlib

/-! # Upper bound on the maxima of ratio of expectation of quantities under Gaussian measure
Source: https://mathoverflow.net/questions/140407
-/
namespace OMA.S_mo_140407

noncomputable def delta (lam eta : ℝ) (u : ℝ → ℝ) : ℝ :=
  (∫ h : ℝ, u h * Real.exp (-eta * u h) * Real.exp (-(lam / 2) * h^2)) /
  (∫ h : ℝ, Real.exp (-eta * u h) * Real.exp (-(lam / 2) * h^2))

theorem main : ∀ (lam eta : ℝ) (L : NNReal) (a : ℝ), 0 < lam → 0 < eta →
  sSup {d : ℝ | ∃ u : ℝ → ℝ, LipschitzWith L u ∧ u a = 0 ∧ d = delta lam eta u} ≤
    ((1 / eta) * Real.sqrt (Real.pi / (lam / 2))) /
    (Real.exp (-(eta * L * |a| + (eta * L)^2 / lam)) * Real.sqrt (Real.pi / (3 * lam / 4))) := by sorry

end OMA.S_mo_140407
