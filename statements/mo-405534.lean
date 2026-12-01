import Mathlib
/-! # Automorphisms of a Lie group versus a covering group
https://mathoverflow.net/questions/405534

For the additive circle and its real cover, both abelian, outer automorphisms are total automorphisms. The cover does not identify them by descent.
-/
namespace OMA.S_mo_405534
abbrev T := AddCircle (1 : ℝ)
theorem main : IsCoveringMap ((↑) : ℝ → T) ∧ ∃ f : ℝ ≃ₜ+ ℝ,
    ¬ ∃ g : T ≃ₜ+ T, ∀ x : ℝ, g (x : T) = (f x : T) := by sorry
end OMA.S_mo_405534
