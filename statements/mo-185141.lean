import Mathlib
/-! # Equations over ℤ[[T]] vs. equations over ℤ_p
https://mathoverflow.net/questions/185141

A counterexample among affine hypersurfaces in one variable; local points are
required even for every choice of specialization to the p-adic integers.
-/
namespace OMA.S_mo_185141

theorem main : ∃ F : Polynomial (PowerSeries ℤ),
    (∀ (p : ℕ) [Fact p.Prime] (φ : PowerSeries ℤ →+* ℤ_[p]),
      ∃ x : ℤ_[p], F.eval₂ φ x = 0) ∧ ¬ ∃ x : PowerSeries ℤ, F.eval x = 0 := by sorry
end OMA.S_mo_185141
