import Mathlib

/-! # Probabilistic interpretation of a finite difference scheme
https://mathoverflow.net/questions/208039
-/
namespace OMA.S_mo_208039

noncomputable def mass (p : PMF (ℤ × ℤ)) (i j : ℤ) : ℝ := (p (i,j)).toReal

/-- Forward update after substituting D = Δy² / Δt and collecting the diffusion terms. -/
noncomputable def step (dx dy dt : ℝ) (p : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (p i (j+1) + p i (j-1)) / 2 -
  (if j < 0 then (j : ℝ)*dy*dt/dx * (p i j - p (i-1) j) else 0) -
  (if 0 < j then (j : ℝ)*dy*dt/dx * (p (i+1) j - p i j) else 0)

theorem main : ∀ dx dy dt : ℝ, 0 < dx → 0 < dy → 0 < dt →
    ¬ ∃ p : ℕ → PMF (ℤ × ℤ), p 0 = PMF.pure (0,0) ∧
      ∀ n i j, mass (p (n+1)) i j = step dx dy dt (mass (p n)) i j := by sorry

end OMA.S_mo_208039
