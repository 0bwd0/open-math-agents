import Mathlib

/-!
# Laplace Transform: Are there theorems similar to the Bernstein Theorem?
[Source](https://mathoverflow.net/questions/82391)
-/

namespace OMA.S_mo_82391

open MeasureTheory Set
open scoped ENNReal

/-- The one-sided Laplace transform of `g : ℝ → ℂ` at `z : ℂ`. -/
noncomputable def laplace (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * g t

/-- If `f` is the Laplace transform of `g` on the half-plane `Re(z) ≥ c` with
`t ↦ exp(-c t) g(t)` integrable on `(0, ∞)`, and the boundary trace
`y ↦ f(c + i y)` belongs to `L²(ℝ)`, then `t ↦ exp(-c t) g(t)` belongs to
`L²(0, ∞)` and `g ∈ Lᵖ_loc((0, ∞))` for all `1 ≤ p ≤ 2`. -/
theorem main :
    ∀ (g : ℝ → ℂ) (f : ℂ → ℂ) (c : ℝ),
      IntegrableOn (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t) (Ioi 0) →
      (∀ z : ℂ, c ≤ z.re → f z = laplace g z) →
      MemLp (fun y : ℝ => f ((c : ℂ) + (y : ℂ) * Complex.I)) 2 volume →
      MemLp (fun t : ℝ => Complex.exp (-(c : ℂ) * (t : ℂ)) * g t) 2 (volume.restrict (Ioi 0)) ∧
        ∀ (p : ℝ≥0∞), 1 ≤ p → p ≤ 2 → ∀ (T : ℝ), 0 < T →
          MemLp g p (volume.restrict (Ioc 0 T)) := by
  sorry

end OMA.S_mo_82391
