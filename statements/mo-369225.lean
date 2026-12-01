import Mathlib

/-! # What is the weak limit of fₙ sign(fₙ - 1) if fₙ converges weakly in Lᵖ([0,1])?
https://mathoverflow.net/questions/369225 -/
namespace OMA.S_mo_369225
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable abbrev Space (p : ℝ≥0∞) := Lp ℝ p (volume : Measure unitInterval)
def Weak (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : ℕ → Space p) (f : Space p) : Prop :=
  ∀ L : Space p →L[ℝ] ℝ, Tendsto (fun n => L (u n)) atTop (𝓝 (L f))
theorem main : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ¬ ∃ T : Space p → Space p,
    ∀ (u v : ℕ → Space p) (f g : Space p), (∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) →
      Weak p u f → (∀ n, ∀ᵐ x ∂(volume : Measure unitInterval),
        v n x = u n x * Real.sign (u n x - 1)) → Weak p v g → g = T f := by sorry
end OMA.S_mo_369225
