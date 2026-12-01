import Mathlib
/-! # Multiplicity of zeros of partial sums of the Dirichlet Eta function
https://mathoverflow.net/questions/370509

The proposed generalization to freely chosen increasing positive phases.
Index `i` represents the summation index `n = i+1`.
-/
namespace OMA.S_mo_370509
noncomputable def weight {K : ℕ} (σ : ℝ) (i : Fin K) : ℝ :=
  (-1 : ℝ) ^ i.val / ((i.val + 1 : ℕ) : ℝ) ^ σ

theorem main : ∀ (K : ℕ), 0 < K → ∀ (σ : ℝ) (a : Fin K → ℝ),
    StrictMono a → (∀ i, 0 < a i) →
    (∑ i, weight σ i * Real.cos (a i)) = 0 →
    (∑ i, weight σ i * Real.sin (a i)) = 0 →
    ¬ ((∑ i, -(weight σ i) * a i * Real.cos (a i)) = 0 ∧
       (∑ i, -(weight σ i) * a i * Real.sin (a i)) = 0) := by sorry
end OMA.S_mo_370509
