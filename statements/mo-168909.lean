import Mathlib
/-! # Smooth function over a manifold into an algebra
https://mathoverflow.net/questions/168909

Test the canonical algebraic tensor-product parametrization for the manifold
ℝ and the product Fréchet star-algebra ℝ^ℕ (pointwise operations and
identity involution). Smoothness into a product is coordinatewise smoothness;
the image of the algebraic tensor map consists of finite separated sums.
-/
namespace OMA.S_mo_168909
open scoped ContDiff BigOperators

theorem main : ∀ F : ℝ → ℕ → ℝ, (∀ j, ContDiff ℝ ∞ (fun x => F x j)) →
    ∃ (k : ℕ) (g : Fin k → ℝ → ℝ) (a : Fin k → ℕ → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i)) ∧ ∀ x j, F x j = ∑ i, g i x * a i j := by sorry
end OMA.S_mo_168909
