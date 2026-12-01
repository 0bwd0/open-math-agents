import Mathlib
/-! # Nth-order approximation of point stabilizing diffeomorphisms by Nth-order jet group?
https://mathoverflow.net/questions/450033
-/
namespace OMA.S_mo_450033
open Filter Topology
open scoped ContDiff
/-- Even for the standard smooth plane, the map to the compatible family of all finite jets has a kernel element with nonidentity germ. -/
theorem main : ∃ f : (ℝ × ℝ) ≃ (ℝ × ℝ),
    ContDiff ℝ ∞ (f : (ℝ × ℝ) → (ℝ × ℝ)) ∧ ContDiff ℝ ∞ (f.symm : (ℝ × ℝ) → (ℝ × ℝ)) ∧
    f 0 = 0 ∧ (∀ n : ℕ, iteratedFDeriv ℝ n (f : (ℝ × ℝ) → (ℝ × ℝ)) 0 = iteratedFDeriv ℝ n (id : (ℝ × ℝ) → (ℝ × ℝ)) 0) ∧
    ¬ (f : (ℝ × ℝ) → (ℝ × ℝ)) =ᶠ[𝓝 0] id := by sorry
end OMA.S_mo_450033
