import Mathlib

/-! # How to determine there exists a unique invariant subspace for a set of matrices
https://mathoverflow.net/questions/134127
-/
namespace OMA.S_mo_134127

def Common {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : Prop :=
  ∀ i, ∃ c : ℂ, (A i).mulVec x = c • x

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
    v ≠ 0 → Common A v →
    (∀ w ≠ 0, Common A w → w ∈ Submodule.span ℂ {v}) →
    (∀ T : Matrix (Fin n) (Fin n) ℂ,
      (∀ i, T * A i = A i * T) → (∀ i, T * (A i).conjTranspose = (A i).conjTranspose * T) →
      ∃ c : ℂ, T = c • 1) →
    ∀ W : Submodule ℂ (Fin n → ℂ), W ≠ ⊥ → W ≠ ⊤ →
      (∀ i x, x ∈ W → (A i).mulVec x ∈ W) → W = Submodule.span ℂ {v} := by sorry
end OMA.S_mo_134127
