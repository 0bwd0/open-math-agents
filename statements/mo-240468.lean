import Mathlib

/-! # Can a finite group have its third cohomology determined by a quotient group?
https://mathoverflow.net/questions/240468

We answer the existence question via the second alternative. Coefficients are the circle
in additive coordinates, with trivial group action.
-/
namespace OMA.S_mo_240468

abbrev T := AddCircle (1 : ℝ)

def NormalizedCocycle {G : Type} [Group G] (f : G → G → G → T) : Prop :=
  (∀ a b, f 1 a b = 0 ∧ f a 1 b = 0 ∧ f a b 1 = 0) ∧
  ∀ a b c d, f b c d - f (a*b) c d + f a (b*c) d - f a b (c*d) + f a b c = 0

theorem main : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (s : G ≃* G),
    (¬ ∃ u : G, ∀ a, s a = u*a*u⁻¹) ∧
    ∀ f : G → G → G → T, NormalizedCocycle f → ∃ b : G → G → T,
      ∀ x y z, f (s x) (s y) (s z) - f x y z =
        b y z - b (x*y) z + b x (y*z) - b x y := by sorry
end OMA.S_mo_240468
