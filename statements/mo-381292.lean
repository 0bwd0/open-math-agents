import Mathlib
/-! # A certain expectation of a function of independent gammas
https://mathoverflow.net/questions/381292

Lattice quadrature with univariate gamma interval probabilities. -/
namespace OMA.S_mo_381292
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable def cell (N : ℕ) (z : ℤ) : Set ℝ := Set.Ico ((z:ℝ)/(N+1)) (((z:ℝ)+1)/(N+1))
noncomputable def value {m : ℕ} (a b : Fin m → ℝ) (s : ℝ) := ∏ j, (b j + max 0 s) ^ (-a j)
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (α β : Fin n → ℝ) (a b : Fin m → ℝ) (_ : ∀ i, 0 < α i) (_ : ∀ i, 0 < β i) (_ : ∀ j, 0 < a j) (_ : ∀ j, 0 < b j) (Y : Fin n → Ω → ℝ) (_ : ∀ i, Measurable (Y i)) (_ : iIndepFun Y P) (_ : ∀ i, P.map (Y i) = gammaMeasure (α i) (β i)⁻¹), Tendsto (fun N : ℕ => ∑' z : Fin n → ℤ, value a b (∑ i, (z i : ℝ)/(N+1)) * ∏ i, ((gammaMeasure (α i) (β i)⁻¹).real (cell N (z i)))) atTop (𝓝 (∫ ω, ∏ j, (b j + ∑ i, Y i ω)^(-a j) ∂P)) := by sorry
end OMA.S_mo_381292
