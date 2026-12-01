import Mathlib
/-! # Maximal ergodic theorem on some dyadic intervals
https://mathoverflow.net/questions/308811 -/
namespace OMA.S_mo_308811
open MeasureTheory Set
open scoped ENNReal BigOperators

def exceed {Ω : Type} (T : Ω → Ω) (f : Ω → ℝ) (l : ℕ) (t : ℝ) : Set Ω :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ t < |∑ i ∈ Finset.Icc ((2*l-1)*2^n) (2*l*2^n), f (T^[i] x)| / (2:ℝ)^n}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω), MeasurePreserving T μ μ → ∀ (f : Ω → ℝ), Integrable f μ →
    ∀ l : ℕ, 1 ≤ l → ∀ t : ℝ, 0 < t → μ (exceed T f l t) ≤
      ∫⁻ u : ℝ in Ioi 1, μ {x | t*u/2 < |f x|} := by sorry
end OMA.S_mo_308811
