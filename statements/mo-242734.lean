import Mathlib

/-!
# Symmetry of function defined by integral

Source: https://mathoverflow.net/questions/242734
Credit: @thechendev-tech

For alpha, beta in (-1, 1), define
  f(alpha, beta) = integral_0^infty x^alpha / (1 + 2 * x * cos(pi * beta) + x^2) dx.
The theorem states the closed-form identity (for alpha, beta != 0) and the symmetry
f(alpha, beta) = f(beta, alpha) for all alpha, beta in (-1, 1).
-/

namespace OMA.S_mo_242734

/-- The parametric integral f(alpha, beta) on (0, infty). -/
noncomputable def f (α β : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ α / (1 + 2 * x * Real.cos (Real.pi * β) + x ^ 2)

theorem main :
    ∀ α ∈ Set.Ioo (-1 : ℝ) 1, ∀ β ∈ Set.Ioo (-1 : ℝ) 1,
      f α β = f β α ∧
      (α ≠ 0 → β ≠ 0 →
        f α β = Real.pi * Real.sin (Real.pi * α * β) /
          (Real.sin (Real.pi * α) * Real.sin (Real.pi * β))) := by
  sorry

end OMA.S_mo_242734
