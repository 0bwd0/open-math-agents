import Mathlib

/-!
# Full-simplex identity in two variables

The question states that for the full degree-d simplex, the squared Newton
polynomial is (x₁² + ⋯ + xₙ²)ᵈ. We verify its two-variable case, expressing
the multinomial coefficients as binomial coefficients.

Source: https://mathoverflow.net/questions/236328
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236328

theorem main : ∀ (d : ℕ) (x y : ℝ),
    (∑ k ∈ Finset.range (d+1), (Nat.choose d k : ℝ) * (x^2)^k * (y^2)^(d-k)) =
      (x^2+y^2)^d := by sorry

end OMA.S_mo_236328