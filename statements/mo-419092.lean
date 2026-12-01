import Mathlib
/-! # Failure of Baire's grand theorem for separable metric domains
https://mathoverflow.net/questions/419092

On the separable metric space of rationals, condition (1) need not imply (2),
so the three-way equivalence fails.
-/
namespace OMA.S_mo_419092
theorem main : ∃ f : ℚ → ℕ,
    (∀ V : Set ℕ, IsOpen V → ∃ C : ℕ → Set ℚ,
      (∀ n, IsClosed (C n)) ∧ f ⁻¹' V = ⋃ n, C n) ∧
    ∃ F : Set ℚ, IsClosed F ∧ F.Nonempty ∧ ∀ x ∈ F, ¬ ContinuousWithinAt f F x := by sorry
end OMA.S_mo_419092
