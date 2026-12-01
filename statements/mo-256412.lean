import Mathlib
/-! # Can one bound the minimal degree of a solution to an inhomogeneous linear equation?
https://mathoverflow.net/questions/256412

A sufficient condition is local finite dimensionality of the module filtration over the base field.
-/
namespace OMA.S_mo_256412
theorem main : ∀ (k A M : Type*) [Field k] [Ring A] [Algebra k A] [AddCommGroup M]
    [Module k M] [Module A M] [IsScalarTower k A M] [IsNoetherianRing A] [Module.Finite A M]
    (F : ℕ → Submodule k A) (G : ℕ → Submodule k M)
    (_hF : Monotone F) (hG : Monotone G) (_one : (1 : A) ∈ F 0)
    (_mul : ∀ i j (x : A) (hx : x ∈ F i) (y : A) (hy : y ∈ F j), x*y ∈ F (i+j))
    (_act : ∀ i j (x : A) (hx : x ∈ F i) (y : M) (hy : y ∈ G j), x • y ∈ G (i+j))
    (_exF : ∀ x, ∃ i, x ∈ F i) (exG : ∀ x, ∃ i, x ∈ G i)
    [∀ i, FiniteDimensional k (G i)] (a : A) (i : ℕ),
    ∃ j, ∀ m, m ∈ G i → (∃ x : M, a • x = m) → ∃ x, x ∈ G j ∧ a • x = m := by sorry
end OMA.S_mo_256412
