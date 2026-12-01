import Mathlib

/-!
Source: https://mathoverflow.net/questions/334484
Formalization: AI-generated with Codex, submitted by @Genbox.

A point of a product maximizes the sum of coordinate functionals exactly
when its components maximize the respective functionals. Thus every
exposed face of a product factors into the corresponding exposed faces;
using a zero functional on one factor gives the claimed padded normal.
The facet-dimension classification is not formalized.
-/
namespace OMA.S_mo_334484

theorem main : ∀ {X Y : Type*} (P : Set X) (Q : Set Y) (f : X → ℝ) (g : Y → ℝ) (x : X) (y : Y) (hx : x ∈ P) (hy : y ∈ Q),
    (∀ a ∈ P, ∀ b ∈ Q, f a + g b ≤ f x + g y) ↔
    (∀ a ∈ P, f a ≤ f x) ∧ (∀ b ∈ Q, g b ≤ g y) := by
  sorry

end OMA.S_mo_334484
