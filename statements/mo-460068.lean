import Mathlib
/-! # A variant of Hardy's inequality for convolutions?
https://mathoverflow.net/questions/460068

Use measurable representatives of Sobolev functions and their weak partial derivatives.
The hypothesis is the ordinary one-centre Hardy inequality.
-/
namespace OMA.S_mo_460068
open MeasureTheory
open scoped ENNReal ContDiff
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def partialD (i : Fin 3) (t : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ t x (EuclideanSpace.single i 1)
def HOne (u : E → ℂ) (g : Fin 3 → E → ℂ) : Prop :=
  Measurable u ∧ MemLp u 2 volume ∧ ∀ i, Measurable (g i) ∧ MemLp (g i) 2 volume ∧
    ∀ t : E → ℂ, ContDiff ℝ ∞ t → HasCompactSupport t →
      (∫ x, u x * partialD i t x) = -(∫ x, g i x * t x)
noncomputable def density (g : Fin 3 → E → ℂ) (x : E) : ℝ≥0∞ := ∑ i, ‖g i x‖ₑ ^ 2
noncomputable def kernel (u : E → ℂ) (a x : E) : ℝ≥0∞ := ‖u x‖ₑ ^ 2 / ‖x - a‖ₑ ^ 2
theorem main : ∀ K : NNReal,
    (∀ u g, HOne u g → (∫⁻ x, kernel u 0 x) ≤ K * ∫⁻ x, density g x) →
    ∀ u g, HOne u g →
    (∀ a, (∫⁻ x, kernel u a x) ≤ K * ∫⁻ x, density g x) ∧
    ∀ v : E → ℂ, Measurable v → MemLp v 2 volume →
      (∫⁻ p : E × E, kernel u p.2 p.1 * ‖v p.2‖ₑ ^ 2) ≤
        K * ∫⁻ p : E × E, density g p.1 * ‖v p.2‖ₑ ^ 2 := by sorry
end OMA.S_mo_460068
