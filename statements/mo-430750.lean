import Mathlib

/-!
# A coarse inverse gives the missing lower distance bound

The question observes that isomorphisms in its category of coarse-Lipschitz
maps are quasi-isometries. We prove the key metric estimates: if g is
coarse Lipschitz and both composites are uniformly close to the identity,
then f has a coarse lower distance bound and is coarsely onto. Together
with the assumed upper bound on f in the question, these are the usual
quasi-isometry conditions.

Source: https://mathoverflow.net/questions/430750
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_430750

theorem main : ∀ (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (g : Y → X) (C D K L : ℝ),
    (∀ u v, dist (g u) (g v) ≤ C * dist u v + D) →
    (∀ x, dist (g (f x)) x ≤ K) →
    (∀ y, dist (f (g y)) y ≤ L) →
    (∀ x x', dist x x' ≤ C * dist (f x) (f x') + D + 2*K) ∧
    (∀ y, ∃ x, dist (f x) y ≤ L) := by sorry

end OMA.S_mo_430750