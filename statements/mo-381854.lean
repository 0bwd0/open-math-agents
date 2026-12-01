import Mathlib

/-! # Regarding sample continuity of Gaussian Processes
https://mathoverflow.net/questions/381854 -/

namespace OMA.S_mo_381854
open MeasureTheory ProbabilityTheory

theorem main : ∀ (n : ℕ) (_ : 0 < n) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (Fin n → ℝ) → Ω → ℝ),
    IsGaussianProcess X P →
    ((∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ↔
      ∃ Y : (Fin n → ℝ) → Ω → ℝ, (∀ t, X t =ᵐ[P] Y t) ∧
        (∀ᵐ ω ∂P, Continuous (fun t => Y t ω))) := by sorry

end OMA.S_mo_381854
