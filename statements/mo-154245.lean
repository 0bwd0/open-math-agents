import Mathlib

/-!
# Asymptotic symmetry of distributions
[Source](https://mathoverflow.net/questions/154245)

For a triangular array of row-wise independent positive random variables
`{X_{n,j} : j ∈ Fin (n + 1)}` with common mean `μ` and row variance `(n + 1)^c - 1`
(`0 < c < 1`), the row arithmetic averages `S_n = (1 / (n + 1)) ∑_j X_{n,j}` converge
in distribution to a probability measure that is symmetric around its mean `μ`
(namely, the Dirac mass at `μ`).
-/

namespace OMA.S_mo_154245

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

noncomputable def rowAvg {Ω : Type*} (X : (n : ℕ) → Fin (n + 1) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j : Fin (n + 1), X n j ω) / (n + 1 : ℝ)

noncomputable def rowAvgLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : (n : ℕ) → Fin (n + 1) → Ω → ℝ)
    (hX : ∀ n j, Measurable (X n j)) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨P.map (rowAvg X n),
    Measure.isProbabilityMeasure_map
      ((Finset.measurable_sum Finset.univ fun j _ => hX n j).div_const _).aemeasurable⟩

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : (n : ℕ) → Fin (n + 1) → Ω → ℝ) (μ c : ℝ),
      0 < c → c < 1 →
      (hmeas : ∀ n j, Measurable (X n j)) →
      (∀ n j ω, 0 < X n j ω) →
      (∀ n j, MemLp (X n j) 2 P) →
      (∀ n, iIndepFun (X n) P) →
      (∀ n j, ∫ ω, X n j ω ∂P = μ) →
      (∀ n j, Var[X n j; P] = (n + 1 : ℝ) ^ c - 1) →
      ∃ ν : ProbabilityMeasure ℝ,
        Tendsto (rowAvgLaw P X hmeas) atTop (𝓝 ν) ∧
        (∫ x, x ∂(ν : Measure ℝ)) = μ ∧
        (ν : Measure ℝ).map (fun x => 2 * μ - x) = (ν : Measure ℝ) := by
  sorry

end OMA.S_mo_154245
