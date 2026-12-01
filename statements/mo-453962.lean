import Mathlib

/-!
https://mathoverflow.net/questions/453962

Does the diagonal action with entries t^a and t^(-a) equidistribute for
Lebesgue time averages and almost every unimodular lattice, for all a > 0?
The space is the left coset space SL(2,ℝ)/SL(2,ℤ), with its Borel sets.
The invariant probability measure is characterized by invariance under every
left translation. For t > 0 its first diagonal entry is exp(a log t).
As in the question, removing the bounded initial interval leaves the limit
unchanged. The MathOverflow answer by Asaf gives a negative answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_453962

open Matrix Set Filter MeasureTheory
open scoped Topology MatrixGroups

abbrev G := SpecialLinearGroup (Fin 2) ℝ
abbrev Gamma : Subgroup G := (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range
abbrev X := G ⧸ Gamma

instance measurableX : MeasurableSpace X := borel X

noncomputable def diag (a t : ℝ) : G :=
  let u := Real.exp (a * Real.log t)
  ⟨!![u, 0; 0, u⁻¹], by simp [det_fin_two,u]⟩

def Equidistributes (a : ℝ) (μ : Measure X) (x : X) := ∀ f : C(X,ℝ), HasCompactSupport f →
  Tendsto (fun T : ℝ => (∫ t in (1:ℝ)..T, f (diag a t • x)) / T) atTop (𝓝 (∫ y, f y ∂μ))

theorem main : ∃ μ : Measure X, IsProbabilityMeasure μ ∧
    (∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ) ∧
    ∀ a : ℝ, 0 < a → ∀ᵐ x ∂μ, Equidistributes a μ x := by
  sorry

end OMA.S_mo_453962
