import Mathlib
/-! # Limit of stochastic subsequence of stationary ergodic sequence
https://mathoverflow.net/questions/245214
-/
namespace OMA.S_mo_245214
open MeasureTheory Filter
/-- `X` is the first observation, subsequent observations are its shifts. Each test for selecting time `n` uses only observations strictly before `n` (indexed starting at one). -/
theorem main : ∀ (Ω E : Type) [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → Ω), MeasurePreserving T P P → (∀ s : Set Ω, MeasurableSet s → T ⁻¹' s = s → P s = 0 ∨ P sᶜ = 0) → ∀ (X : Ω → E), Measurable X → ∀ (v : ℕ → Ω → ℕ), (∀ k, Measurable (v k)) → (∀ w, 0 < v 0 w ∧ StrictMono (fun k => v k w)) → (∀ k n, ∃ D : Set (Fin (n-1) → E), MeasurableSet D ∧ ∀ w, v k w = n ↔ (fun i => X (T^[i.val] w)) ∈ D) → ∀ A : Set Ω, MeasurableSet A → 0 < P A → 0 < limsup (fun k => P {w | T^[v k w] w ∈ A}) atTop := by sorry
end OMA.S_mo_245214
