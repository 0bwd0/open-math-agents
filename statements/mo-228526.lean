import Mathlib
/-! # Is central extension of a group equivalent to a bundle with gauge field?
https://mathoverflow.net/questions/228526

Necessary Wilson-loop property for the proposed interpretation: for each extension
there is a single holonomy on closed words agreeing with the indicated integral in
every normalized section. Phases are written multiplicatively in the circle.
-/
namespace OMA.S_mo_228526

noncomputable def loopPhase {G : Type*} [Group G] (θ : G → G → Circle) (x : G) : List G → Circle
  | [] => 1
  | g :: w => θ x g * loopPhase θ (x * g) w

theorem main : ∀ (G E : Type) [Group G] [Group E]
    (ι : Circle →* E) (π : E →* G), Function.Injective ι → Function.Surjective π →
    ι.range = π.ker → (∀ u x, Commute (ι u) x) →
    ∃ hol : List G → Circle, ∀ (s : G → E) (θ : G → G → Circle),
      s 1 = 1 → (∀ g, π (s g) = g) →
      (∀ g h, s g * s h = ι (θ g h) * s (g * h)) →
      ∀ w : List G, w.prod = 1 → hol w = loopPhase θ 1 w := by sorry
end OMA.S_mo_228526
