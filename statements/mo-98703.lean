import Mathlib

/-!
# Additional Constraint Baum Welch for HMMs
[Source](https://mathoverflow.net/questions/98703)
-/

namespace OMA.S_mo_98703

/-- A matrix of strictly positive emission probabilities whose rows (over output symbols
for each state) and columns (over states for each output symbol) all sum to `1`. -/
def IsPosDoublyStochastic {n m : ℕ} (B : Fin n → Fin m → ℝ) : Prop :=
  (∀ i k, 0 < B i k) ∧ (∀ i, ∑ k, B i k = 1) ∧ (∀ k, ∑ i, B i k = 1)

/-- The Baum-Welch M-step objective for the emission matrix `B` given expected
state-symbol co-occurrence weights `w`. -/
noncomputable def emissionObj {n m : ℕ} (w B : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i, ∑ k, w i k * Real.log (B i k)

theorem main :
    (∀ (n m : ℕ) (B : Fin n → Fin m → ℝ), IsPosDoublyStochastic B → n = m) ∧
    (∀ (n : ℕ), 0 < n → ∀ (w : Fin n → Fin n → ℝ), (∀ i k, 0 < w i k) →
      (∃! B : Fin n → Fin n → ℝ,
        IsPosDoublyStochastic B ∧
        ∀ B', IsPosDoublyStochastic B' → emissionObj w B' ≤ emissionObj w B) ∧
      (∀ B : Fin n → Fin n → ℝ, IsPosDoublyStochastic B →
        ((∀ B', IsPosDoublyStochastic B' → emissionObj w B' ≤ emissionObj w B) ↔
          ∃ (lam mu : Fin n → ℝ),
            (∀ i k, 0 < lam i + mu k) ∧
            ∀ i k, B i k = w i k / (lam i + mu k))) ∧
      (∀ (B : Fin n → Fin n → ℝ) (lam mu lam' mu' : Fin n → ℝ),
        (∀ i k, 0 < lam i + mu k) →
        (∀ i k, 0 < lam' i + mu' k) →
        (∀ i k, B i k = w i k / (lam i + mu k)) →
        (∀ i k, B i k = w i k / (lam' i + mu' k)) →
        ∃ c : ℝ, (∀ i, lam' i = lam i + c) ∧ (∀ k, mu' k = mu k - c))) := by
  sorry

end OMA.S_mo_98703
