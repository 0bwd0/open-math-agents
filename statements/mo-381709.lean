import Mathlib
/-! # Decomposition of the Orlicz norm into sequential norm
https://mathoverflow.net/questions/381709 -/
namespace OMA.S_mo_381709
open MeasureTheory Set Filter
open scoped ENNReal Topology
abbrev X (d : ℕ) := Fin d → ℝ
def band {d : ℕ} (u : X d → ℝ) (n : ℤ) := {x | (2:ℝ)^n ≤ |u x| ∧ |u x| < (2:ℝ)^(n+1)}
noncomputable def modular {d : ℕ} (φ : ℝ → ℝ) (u : X d → ℝ) (r : ℝ) := ∫⁻ x, ENNReal.ofReal (φ (|u x| / r))
noncomputable def series {d : ℕ} (φ : ℝ → ℝ) (u : X d → ℝ) (r : ℝ) := ∑' n : ℤ, ENNReal.ofReal (φ ((2:ℝ)^n / r)) * volume (band u n)
noncomputable def gauge (M : ℝ → ℝ≥0∞) := sInf {r : ℝ | 0 < r ∧ M r ≤ 1}
theorem main : ∀ (d : ℕ), 0 < d → ∀ (φ : ℝ → ℝ), φ 0 = 0 → (∀ x > 0, 0 < φ x) → ContinuousOn φ (Ici 0) → MonotoneOn φ (Ici 0) → ConvexOn ℝ (Ici 0) φ → MonotoneOn (fun x => φ x / x) (Ioi 0) → Tendsto (fun x => φ x / x) (𝓝[>] 0) (𝓝 0) → Tendsto (fun x => x / φ x) atTop (𝓝 0) → ∀ (u : X d → ℝ), Measurable u → (∃ r > 0, modular φ u r ≤ 1) → gauge (modular φ u) / 2 ≤ gauge (series φ u) ∧ gauge (series φ u) ≤ gauge (modular φ u) := by sorry
end OMA.S_mo_381709
