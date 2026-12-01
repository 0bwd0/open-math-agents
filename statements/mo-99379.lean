import Mathlib

/-!
# Geometric-series product coefficients

In the special case ₂F₁(1,1;1;z)=∑ zⁿ, the coefficient of zⁿ in the
product with scaled arguments λz and φz is the finite convolution displayed
here. For λ≠φ it has the indicated closed form. The general hypergeometric
product and convergence of the infinite series are not addressed.

Source: https://mathoverflow.net/questions/99379
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_99379

theorem main : ∀ (l p : ℂ) (n : ℕ), l ≠ p →
  (∑ k ∈ Finset.range (n+1), l^k*p^(n-k)) = (l^(n+1)-p^(n+1))/(l-p) := by sorry

end OMA.S_mo_99379