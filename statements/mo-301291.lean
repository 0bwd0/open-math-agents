import Mathlib
/-! # Extending a holomorphic map on diffeomorphic affine varieties
https://mathoverflow.net/questions/301291

Negative answer by counterexamples in standard smooth affine space itself.
`A k` is affine (k+3)-space, hence real-diffeomorphic to Euclidean (2(k+3))-space.
-/
namespace OMA.S_mo_301291
abbrev A (k : ℕ) := ℂ × (Fin (k+2) → ℂ)
/-- Ambient representatives of a biholomorphism on open sets and its inverse. -/
def Bihol {k : ℕ} (U V : Set (A k)) (f g : A k → A k) : Prop :=
  Set.MapsTo f U V ∧ Set.MapsTo g V U ∧ Set.LeftInvOn g f U ∧ Set.LeftInvOn f g V ∧ DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g V

theorem main : ∀ k : ℕ, ∃ (U V : Set (A k)) (f g : A k → A k),
  IsOpen U ∧ Dense U ∧ IsOpen V ∧ Dense V ∧ Bihol U V f g ∧
  ¬ ∃ F G : A k → A k, Bihol Set.univ Set.univ F G ∧ Set.EqOn F f U := by sorry
end OMA.S_mo_301291
