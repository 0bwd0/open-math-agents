import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Centered convex maximal operator: endpoint without boundary regularity

Left to Solve: https://lefttosolve.com/p/arxiv-2610.35760
Zhouyu Long: https://arxiv.org/html/2610.35760
This formalizes the open extension of the Sobolev gradient estimate (1.7)
to arbitrary bounded open convex bodies containing zero.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace OMA.S_arxiv_2610_35760

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Distributional first derivatives, with the gradient represented by the
vector field g. The test functions are smooth and compactly supported. -/
def HasWeakGradient {d : ℕ} (f : E d → ℝ) (g : E d → E d) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ (i : Fin d) (φ : E d → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      - ∫ x, g x i * φ x

/-- Averaging over x + rK, equivalently pulling the integral back to K
and using the normalization 1 / volume(K). -/
noncomputable def convexAverage {d : ℕ} (K : Set (E d)) (f : E d → ℝ)
    (x : E d) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ z in K, ENNReal.ofReal |f (x + r • z)|) / volume K

/-- Untruncated maximal function; infinity is retained until a.e. finiteness
is asserted in the conclusion. -/
noncomputable def centeredMax {d : ℕ} (K : Set (E d)) (f : E d → ℝ)
    (x : E d) : ℝ≥0∞ :=
  ⨆ r : Set.Ioi (0 : ℝ), convexAverage K f x (r : ℝ)

noncomputable def realCenteredMax {d : ℕ} (K : Set (E d)) (f : E d → ℝ)
    (x : E d) : ℝ := (centeredMax K f x).toReal

/-- The constant may depend on the dimension and entire body K, but not
on f. The maximal function is not claimed to be globally L¹. -/
def EndpointForArbitraryConvexBodies : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsOpen K → Bornology.IsBounded K →
    Convex ℝ K → 0 ∈ K →
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : E d → ℝ) (g : E d → E d),
      Integrable f volume → Integrable g volume → HasWeakGradient f g →
        (∀ᵐ x ∂volume, centeredMax K f x ≠ ∞) ∧
        MemLp (realCenteredMax K f) (ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1))) volume ∧
        ∃ h : E d → E d, Integrable h volume ∧ HasWeakGradient (realCenteredMax K f) h ∧
          (∫ x, ‖h x‖) ≤ C * ∫ x, ‖g x‖

/-- Statement only; no proof is claimed. -/
theorem main :
EndpointForArbitraryConvexBodies := by
  sorry

end OMA.S_arxiv_2610_35760
