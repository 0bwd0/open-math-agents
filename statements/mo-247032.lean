import Mathlib
/-! # Is multiplication by bounded, continuous functions bounded on BMO?
https://mathoverflow.net/questions/247032

Use the usual mean oscillation seminorm on the real line. Bounds for this
seminorm are expressed interval by interval, without taking a supremum.
-/
namespace OMA.S_mo_247032
open MeasureTheory
noncomputable def avg (u : ℝ → ℝ) (a b : ℝ) : ℝ := (∫ x in a..b, u x) / (b-a)
noncomputable def osc (u : ℝ → ℝ) (a b : ℝ) : ℝ := avg (fun x => |u x - avg u a b|) a b
def BMOBound (u : ℝ → ℝ) (K : ℝ) : Prop := (∀ a b, IntervalIntegrable u volume a b) ∧ ∀ a b, a < b → osc u a b ≤ K
theorem main : ∀ (f u : ℝ → ℝ) (M K : ℝ), Continuous f → (∀ x, |f x| ≤ M) → BMOBound u K → BMOBound (fun x => u x * f x) (K*M) := by sorry
end OMA.S_mo_247032
