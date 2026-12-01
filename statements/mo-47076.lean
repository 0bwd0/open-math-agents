import Mathlib

/-!
# The scalar case of a phase minimization problem

For one-dimensional self-adjoint operators a,b, write H = cosh(t),
S = sinh(t), and u = Re(λ). The bounds |S| ≤ H and |u| ≤ 1 hold. This
proves the resulting real scalar statement: if some u gives a contraction,
then one of the choices u = 1 or u = -1 already gives a contraction.

Source: https://mathoverflow.net/questions/47076
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_47076

theorem main : ∀ H S u a b : ℝ, |S| ≤ H → |u| ≤ 1 →
    |H * (a ^ 2 + b ^ 2) + 2 * S * u * a * b| ≤ 1 →
    |H * (a ^ 2 + b ^ 2) + 2 * S * a * b| ≤ 1 ∨
      |H * (a ^ 2 + b ^ 2) - 2 * S * a * b| ≤ 1 := by sorry

end OMA.S_mo_47076