import Mathlib
/-! # Reductive Lie groups and existence of maximal compact subgroup
https://mathoverflow.net/questions/363302

This is the topological core of Knapp's Cartan-coordinate argument. The set
`E` represents `exp \mathfrak p`; `expP` is the exponential map, and `d` is
the stated diffeomorphism `K × exp \mathfrak p ≃ G`.
-/
namespace OMA.S_mo_363302

theorem main : ∀ {G P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (K : Subgroup G) (expP : P → G) (E : Set G),
    IsCompact (K : Set G) → (∀ X, expP X ∈ E) →
    (eP : P ≃ₜ E) → (∀ X, (eP X : G) = expP X) →
    (expP 0 = 1) →
    (∀ (n : ℕ) (X : P), expP ((n : ℝ) • X) = (expP X) ^ n) →
    ∀ d : (K × E) ≃ₜ G, (∀ (k : K) (Y : E), d (k, Y) = (k : G) * (Y : G)) →
    ∀ H : Subgroup G, IsCompact (H : Set G) → K ≤ H → H = K := by sorry
end OMA.S_mo_363302
