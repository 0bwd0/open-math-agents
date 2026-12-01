import Mathlib

/-! # Do the gradients of convex (Fenchel) conjugates preserve distance?
https://mathoverflow.net/questions/319946 -/
namespace OMA.S_mo_319946

def Gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (β q a : ℝ) (x z : E) : Prop :=
  f (a • x + (1-a) • z) ≤ a * f x + (1-a) * f z - β * (a * (1-a)) / q * ‖x-z‖ ^ q

/-- The optimizer characterization of the gradient of the conjugate at y. -/
def IsConjGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (y u : E) : Prop := ∀ x, f u - inner ℝ u y ≤ f x - inner ℝ x y

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (f g : E → ℝ) (β ε : ℝ), 0 < β → 0 < ε →
    (∀ x z : E, ∀ a ∈ Set.Icc (0:ℝ) 1, ∃ q : ℝ, 2 ≤ q ∧ Gap f β q a x z ∧ Gap g β q a x z) →
    (∀ x, |f x - g x| ≤ ε * ‖x‖) →
    ∃ c : ℝ, 0 < c ∧ ∀ y u v, IsConjGrad f y u → IsConjGrad g y v → ‖u-v‖ ≤ c * ε * ‖y‖ := by sorry

end OMA.S_mo_319946
