import Mathlib

/-! # Canonical forms for block-positive-definite matrices
https://mathoverflow.net/questions/130128

Direct three-block analogue with one common noise and three private noises.
-/
namespace OMA.S_mo_130128

abbrev Idx (d : Fin 3 → ℕ) := (i : Fin 3) × Fin (d i)

theorem main : ∀ (d : Fin 3 → ℕ), (∀ i, 0 < d i) →
    ∀ A : Matrix (Idx d) (Idx d) ℝ, A.PosDef →
    (∀ i a b, A ⟨i,a⟩ ⟨i,b⟩ = (1 : Matrix (Fin (d i)) (Fin (d i)) ℝ) a b) →
    ∃ (r : ℕ) (M : (i : Fin 3) → Matrix (Fin (d i)) (Fin r) ℝ)
      (N : (i : Fin 3) → Matrix (Fin (d i)) (Fin (d i)) ℝ),
      (∀ i, r ≤ d i ∧ (M i).rank = r ∧ IsUnit (N i)) ∧
      (∀ i, M i * (M i).transpose + N i * (N i).transpose = 1) ∧
      (∀ i j, i ≠ j → ∀ a b, A ⟨i,a⟩ ⟨j,b⟩ = (M i * (M j).transpose) a b) := by sorry
end OMA.S_mo_130128
