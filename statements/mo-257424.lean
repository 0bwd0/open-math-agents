import Mathlib

/-! # Long exact sequence of free modules and rank inequality
https://mathoverflow.net/questions/257424

A sufficient condition is that the ring is finite dimensional as a left vector space over a division subring, not necessarily central. Write three consecutive free modules in basis coordinates.
-/
namespace OMA.S_mo_257424

theorem main : ∀ (D R : Type*) [DivisionRing D] [Ring R] [Nontrivial R]
    [Module D R] [IsScalarTower D R R] [FiniteDimensional D R]
    (a b c : ℕ) (f : (Fin a → R) →ₗ[R] (Fin b → R))
    (g : (Fin b → R) →ₗ[R] (Fin c → R)),
    LinearMap.range f = LinearMap.ker g → b ≤ a + c := by sorry

end OMA.S_mo_257424
