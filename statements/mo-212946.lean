import Mathlib

/-!
# Fourier normalization in the constant-kernel example
MathOverflow question 212946 asks when an integral extracts Fourier
coefficients from a kernel. With only the zero-frequency coefficient equal
to one, the kernel is the constant 1. We show its integral over [0,2π] is
2π, which is not the coefficient 1. Thus the displayed unnormalized formula
needs a normalization factor even in this finite case. The original nested
infinite sum and any L² convergence conditions are not formalized.

Source: https://mathoverflow.net/questions/212946
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_212946

theorem main : (∫ _q in (0:ℝ)..(2*Real.pi), (1:ℂ)) = ((2*Real.pi:ℝ):ℂ) ∧
    ((2*Real.pi:ℝ):ℂ) ≠ 1 := by sorry

end OMA.S_mo_212946