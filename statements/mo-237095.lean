import Mathlib

/-!
On the circle, for every natural frequency n, sine and cosine are 2π-periodic
and are eigenfunctions of the negative one-dimensional Laplacian with
eigenvalue n². This supplies an explicit global family for the compact
manifold question; completeness is not asserted.

Source: https://mathoverflow.net/questions/237095
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237095

theorem main : ∀ (n : ℕ) (x : ℝ),
    deriv (deriv (fun t => Real.cos ((n:ℝ)*t))) x = -(n:ℝ)^2 * Real.cos ((n:ℝ)*x) ∧
    deriv (deriv (fun t => Real.sin ((n:ℝ)*t))) x = -(n:ℝ)^2 * Real.sin ((n:ℝ)*x) ∧
    Real.cos ((n:ℝ)*(x+2*Real.pi)) = Real.cos ((n:ℝ)*x) ∧
    Real.sin ((n:ℝ)*(x+2*Real.pi)) = Real.sin ((n:ℝ)*x) := by sorry

end OMA.S_mo_237095