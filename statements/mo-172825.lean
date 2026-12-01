import Mathlib

/-!
# A question on existence of solutions of a linear ODE system
[Source](https://mathoverflow.net/questions/172825)
-/

namespace OMA.S_mo_172825

/-- For any constants `ε > 0`, `δ > 0`, `C : ℝ`, and `R : ℝ`, there do not exist twice
differentiable functions `u, w : ℝ → ℝ` on `[R, ∞)` with `u r ≠ 0` satisfying
`-u''/u + w'' ≥ -C`, `-u''/u + (u'/u) * w' ≥ -C`, `u(r) = O(exp(-r^(2+ε)))`, and
`limsup_{r → ∞} |r^(-1-δ) * w(r)| > 0`. -/
theorem main :
    ∀ (ε δ C R : ℝ), 0 < ε → 0 < δ →
      ¬ ∃ (u w : ℝ → ℝ),
        (∀ r ≥ R, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ (deriv u) r ∧
          DifferentiableAt ℝ w r ∧ DifferentiableAt ℝ (deriv w) r) ∧
        (∀ r ≥ R, u r ≠ 0) ∧
        (∀ r ≥ R, -deriv (deriv u) r / u r + deriv (deriv w) r ≥ -C) ∧
        (∀ r ≥ R, -deriv (deriv u) r / u r + (deriv u r / u r) * deriv w r ≥ -C) ∧
        Asymptotics.IsBigO Filter.atTop u (fun r => Real.exp (-(r ^ (2 + ε)))) ∧
        0 < Filter.limsup (fun r => ((|r ^ (-1 - δ) * w r| : ℝ) : EReal)) Filter.atTop := by
  sorry

end OMA.S_mo_172825
