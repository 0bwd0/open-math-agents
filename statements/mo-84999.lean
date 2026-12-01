import Mathlib

/-!
# Error exponent in hypothesis testing
[Source](https://mathoverflow.net/questions/84999)
-/

namespace OMA.S_mo_84999

noncomputable def klDiv {X : Type*} [Fintype X] (P Q : X → ℝ) : ℝ :=
  ∑ x : X, P x * Real.log (P x / Q x)

noncomputable def chernoffInfo {X : Type*} [Fintype X] (P₁ P₂ : X → ℝ) : ℝ :=
  -Real.log (sInf ((fun t : ℝ => ∑ x : X, (P₁ x) ^ t * (P₂ x) ^ (1 - t)) '' Set.Icc 0 1))

noncomputable def prodProb {X : Type*} (P : X → ℝ) {n : ℕ} (ω : Fin n → X) : ℝ :=
  ∏ i : Fin n, P (ω i)

noncomputable def typeIError {X : Type*} [Fintype X] [DecidableEq X] (P₁ : X → ℝ) {n : ℕ}
    (A : Finset (Fin n → X)) : ℝ :=
  ∑ ω ∈ Aᶜ, prodProb P₁ ω

noncomputable def typeIIError {X : Type*} [Fintype X] [DecidableEq X] (P₂ : X → ℝ) {n : ℕ}
    (A : Finset (Fin n → X)) : ℝ :=
  ∑ ω ∈ A, prodProb P₂ ω

noncomputable def bayesError {X : Type*} [Fintype X] [DecidableEq X] (P₁ P₂ : X → ℝ)
    (π₁ π₂ : ℝ) {n : ℕ} (A : Finset (Fin n → X)) : ℝ :=
  π₁ * typeIError P₁ A + π₂ * typeIIError P₂ A

theorem main :
    ∀ {X : Type*} [Fintype X] [DecidableEq X]
      (P₁ P₂ : X → ℝ),
      (∀ x, 0 < P₁ x) → (∑ x, P₁ x = 1) →
      (∀ x, 0 < P₂ x) → (∑ x, P₂ x = 1) →
      P₁ ≠ P₂ →
      ∀ (π₁ π₂ : ℝ), 0 < π₁ → 0 < π₂ → π₁ + π₂ = 1 →
      chernoffInfo P₁ P₂ < min (klDiv P₁ P₂) (klDiv P₂ P₁) ∧
      (∃ A : ∀ n : ℕ, Finset (Fin n → X),
        Filter.Tendsto (fun n : ℕ => -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ))
          Filter.atTop (nhds (chernoffInfo P₁ P₂))) ∧
      (∀ A : ∀ n : ℕ, Finset (Fin n → X),
        ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
          -(Real.log (bayesError P₁ P₂ π₁ π₂ (A n))) / (n : ℝ) ≤ chernoffInfo P₁ P₂ + ε) ∧
      (∀ (A : ∀ n : ℕ, Finset (Fin n → X)) (L₁ L₂ : ℝ),
        Filter.Tendsto (fun n : ℕ => -(Real.log (typeIError P₁ (A n))) / (n : ℝ))
          Filter.atTop (nhds L₁) →
        Filter.Tendsto (fun n : ℕ => -(Real.log (typeIIError P₂ (A n))) / (n : ℝ))
          Filter.atTop (nhds L₂) →
        min L₁ L₂ ≤ chernoffInfo P₁ P₂) ∧
      (¬ ∃ A : ∀ n : ℕ, Finset (Fin n → X),
        Filter.Tendsto (fun n : ℕ => -(Real.log (typeIError P₁ (A n))) / (n : ℝ))
          Filter.atTop (nhds (klDiv P₂ P₁)) ∧
        Filter.Tendsto (fun n : ℕ => -(Real.log (typeIIError P₂ (A n))) / (n : ℝ))
          Filter.atTop (nhds (klDiv P₁ P₂))) := by
  sorry

end OMA.S_mo_84999
