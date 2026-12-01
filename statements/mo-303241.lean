import Mathlib

/-! # Existence of sections of a fibre bundle which are covariantly constant along certain directions
https://mathoverflow.net/questions/303241
-/

namespace OMA.S_mo_303241

abbrev Base := ℝ × ℝ × ℝ

noncomputable def X : Base := (1, 0, 0)

noncomputable def Y (p : Base) : Base := (0, 1, p.1)

noncomputable def Horizontal (p : Base) : Submodule ℝ Base :=
  Submodule.span ℝ {X, Y p}

/-- Exterior derivative of a connection one-form on a trivial real line bundle. -/
noncomputable def Curvature (A : Base → Base →L[ℝ] ℝ) (p u v : Base) : ℝ :=
  fderiv ℝ A p u v - fderiv ℝ A p v u

noncomputable def CovDeriv (A : Base → Base →L[ℝ] ℝ) (s : Base → ℝ)
    (p v : Base) : ℝ := fderiv ℝ s p v + A p v * s p

/-- A local parallel frame of the line bundle is a smooth nowhere-zero section
on a neighborhood with zero covariant derivative along the distribution. -/
def LocalFrame (A : Base → Base →L[ℝ] ℝ) (p : Base) : Prop :=
  ∃ (U : Set Base) (s : Base → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ⊤ s U ∧
    ∀ q ∈ U, s q ≠ 0 ∧ ∀ v ∈ Horizontal q, CovDeriv A s q v = 0

theorem main : ∀ A : Base → Base →L[ℝ] ℝ, ContDiff ℝ ⊤ A →
    ((∀ p u v, u ∈ Horizontal p → v ∈ Horizontal p → Curvature A p u v = 0) ↔
      ∀ p, LocalFrame A p) := by sorry

end OMA.S_mo_303241
