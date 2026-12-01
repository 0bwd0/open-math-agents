import Mathlib

/-!
# Does Every Extreme Point Maximize Some Linear Functional
[Source](https://mathoverflow.net/questions/327206)
-/

namespace OMA.S_mo_327206

open MeasureTheory Set

/-- The Hilbert space `L^2([0, 1], ℝ)` with respect to Lebesgue measure restricted to `[0, 1]`. -/
noncomputable abbrev L2Unit := Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))

/-- The linear functional `J(f) = ∫_0^1 f(t) h(t) dt`. -/
noncomputable def linFunc (h : ℝ → ℝ) (f : L2Unit) : ℝ :=
  ∫ t in (0 : ℝ)..1, f t * h t

/-- If `S ⊆ L^2([0, 1])` is a nontrivial closed convex set of `[0, 1]`-valued functions containing
`0` whose linear span is finite-dimensional, then every extreme point `f₀ ∈ S` maximizes a
non-constant integral linear functional `J(f) = ∫_0^1 f(t) h(t) dt` with `h ∈ L^1([0, 1])`. -/
theorem main :
    ∀ (S : Set L2Unit),
      (∀ f ∈ S, ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), f t ∈ Icc (0 : ℝ) 1) →
      IsClosed S →
      Convex ℝ S →
      (0 : L2Unit) ∈ S →
      S.Nontrivial →
      FiniteDimensional ℝ (Submodule.span ℝ S) →
      ∀ f₀ ∈ S.extremePoints ℝ,
        ∃ h : ℝ → ℝ,
          IntegrableOn h (Icc (0 : ℝ) 1) volume ∧
          sSup (linFunc h '' S) ≤ linFunc h f₀ ∧
          (∀ f ∈ S, linFunc h f ≤ linFunc h f₀) ∧
          (∃ g ∈ S, linFunc h g < linFunc h f₀) := by
  sorry

end OMA.S_mo_327206
