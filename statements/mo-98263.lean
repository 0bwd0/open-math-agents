import Mathlib
/-! # Max of Fourier transform?
https://mathoverflow.net/questions/98263

A two-translate estimate, uniform over the entire frequency axis.
-/
namespace OMA.S_mo_98263
open MeasureTheory
noncomputable def ft (f : ℝ → ℝ) := Fourier.fourierIntegral Real.fourierChar volume (fun x => (f x : ℂ))
theorem main : ∀ (f : ℝ → ℝ), Integrable f → ∀ h t : ℝ,
    4 * ‖ft f t‖ ^ 2 ≤ (∫ x, |f x + f (x+h)|) ^ 2 + (∫ x, |f x - f (x+h)|) ^ 2 := by sorry
end OMA.S_mo_98263
