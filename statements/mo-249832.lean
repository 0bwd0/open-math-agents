import Mathlib

/-! # Regularity Conditions for L1 convergence of maximum likelihood estimators
https://mathoverflow.net/questions/249832

A bounded real parameter space suffices in addition to the usual consistency
conditions. Sample size is indexed by `n + 1`.
-/
namespace OMA.S_mo_249832
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

theorem main : ∀ {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) (Θ : Set ℝ)
    (f : Θ → S → ℝ≥0∞) (θ : Θ) (X : ℕ → Ω → S)
    (T : (n : ℕ) → (Fin (n+1) → S) → Θ),
    (∀ t, Measurable (f t) ∧ (∫⁻ x, f t x ∂ν) = 1) →
    (∀ i, Measurable (X i)) → iIndepFun X P →
    (∀ i, P.map (X i) = ν.withDensity (f θ)) →
    (∀ n, Measurable (T n)) →
    (∀ n, ∀ᵐ ω ∂P, ∀ t : Θ,
      (∏ i : Fin (n+1), f t (X i ω)) ≤
      ∏ i : Fin (n+1), f (T n (fun j => X j ω)) (X i ω)) →
    (∃ B : ℝ, ∀ t : Θ, |(t : ℝ)| ≤ B) →
    let est := fun n ω => (T n (fun j => X j ω) : ℝ)
    TendstoInMeasure P est atTop (fun _ => (θ : ℝ)) →
    (∀ n k : ℕ, Integrable (fun ω => |est n ω| ^ k) P) ∧
    Tendsto (fun n => ∫ ω, |est n ω - θ| ∂P) atTop (𝓝 0) := by sorry
end OMA.S_mo_249832
