import Mathlib
/-! # An inequality for a generalized random energy model
https://mathoverflow.net/questions/405958

Couple the two disorders by deleting a uniformly chosen label at each site.
Every deletion leaves k independent standard normals. The Gibbs law factors over sites.
-/
namespace OMA.S_mo_405958
open MeasureTheory ProbabilityTheory
noncomputable def energy {m : ℕ} (β : ℝ) (x : Fin m → ℝ) (s : Finset (Fin m)) :=
  (∑ j ∈ s, x j * Real.exp (β * x j)) / ∑ j ∈ s, Real.exp (β * x j)

theorem main : ∀ (β : ℝ) (n k : ℕ), 0 ≤ β → 1 ≤ n → 2 ≤ k →
  let μ := Measure.pi (fun _ : Fin (k+1) => gaussianReal 0 1)
  (n : ℝ) * (∫ x, (∑ i : Fin (k+1), energy β x (Finset.univ.erase i)) / (k+1 : ℝ) ∂μ) ≤
  n * (∫ x, energy β x Finset.univ ∂μ) := by sorry
end OMA.S_mo_405958
