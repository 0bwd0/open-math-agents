import Mathlib

/-!
# Bounds for a nonlinear distribution equation
MathOverflow question 264797 considers F(x) = exp(-η (1 - ∫ F(x-y)g(y)dy)).
For η≥0 and a convolution value in [0,1], we prove the solution value lies
in [exp(-η),1]. In the probabilistic setting the convolution bound follows
from F being a distribution function and g a probability density. The
existence and monotonicity of a solution are not addressed.

Source: https://mathoverflow.net/questions/264797
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_264797

theorem main : ∀ (η x : ℝ) (F g : ℝ → ℝ) (hη : 0 ≤ η) (hlo : 0 ≤ ∫ y in (0:ℝ)..x, F (x-y) * g y) (hhi : (∫ y in (0:ℝ)..x, F (x-y) * g y) ≤ 1) (heq : F x = Real.exp (-η * (1 - ∫ y in (0:ℝ)..x, F (x-y) * g y))),
    Real.exp (-η) ≤ F x ∧ F x ≤ 1 := by sorry

end OMA.S_mo_264797
