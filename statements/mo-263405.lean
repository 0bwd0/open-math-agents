import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace OMA.S_mo_263405

/--
The multiplication and phase-conjugacy properties used for a nondegenerate
Weyl system. The last property expresses surjectivity of the conjugation
phase along any nonzero label.
-/
def IsWeylFamily {X A : Type} [AddCommGroup X] [CStarAlgebra A]
    (W : X → unitary A) : Prop :=
  (∀ x, W (-x) = star (W x)) ∧
  (∀ x y, ∃ z : ℂ, ‖z‖ = 1 ∧ (↑(W x * W y) : A) = z • (W (x+y) : A)) ∧
  ∀ x, x ≠ 0 → ∀ z : ℂ, ‖z‖ = 1 →
    ∃ v : unitary A, (v : A) * (W x : A) * star (v : A) = z • (W x : A)

noncomputable def weighted {X A : Type} [CStarAlgebra A]
    (W : X → unitary A) (f : X → ℝ) : X → A :=
  fun x => (f x : ℂ) • (W x : A)

/--
Distinct Weyl labels have operator-norm distance equal to the sum of
their nonnegative scalar weights. For a measure assigning zero mass
to singletons, a weighted family is a.e. strongly measurable in this
norm exactly when the weight vanishes almost everywhere. In particular
the positive Gaussian integrand in MathOverflow 263405 is outside
the operator-norm Bochner integration setting.
-/
theorem main :
    ∀ {X A : Type} [AddCommGroup X] [MeasurableSpace X] [CStarAlgebra A] [Nontrivial A]
      (W : X → unitary A), IsWeylFamily W →
      ∀ (μ : Measure X) [NullSingletonClass μ] (f : X → ℝ), (∀ x, 0 ≤ f x) →
      (∀ x y, x ≠ y → ‖weighted W f x - weighted W f y‖ = f x + f y) ∧
      (AEStronglyMeasurable (weighted W f) μ ↔ ∀ᵐ x ∂μ, f x = 0) ∧
      (Integrable (weighted W f) μ ↔ ∀ᵐ x ∂μ, f x = 0) := by
  sorry

end OMA.S_mo_263405
