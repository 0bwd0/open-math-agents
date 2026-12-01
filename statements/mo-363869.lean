import Mathlib

/-!
# Compressed sensing for partitioning instead of recovery
[Source](https://mathoverflow.net/questions/363869)
-/

namespace OMA.S_mo_363869

noncomputable def supp {m : ℕ} (x : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun t => x t ≠ 0)

theorem main :
    ∀ k m : ℕ, 2 ≤ k → 2 * k ≤ m →
      (∀ n : ℕ, n < 2 * k → ∀ A : Matrix (Fin n) (Fin m) ℝ,
        ∃ x₁ x₂ : Fin m → ℝ,
          x₁ ≠ x₂ ∧
          (supp x₁).card ≤ k ∧
          (supp x₂).card ≤ k ∧
          Matrix.mulVec A x₁ = Matrix.mulVec A x₂) ∧
      (∃ (A : Matrix (Fin (2 * k - 1)) (Fin m) ℝ)
         (r : (Fin (2 * k - 1) → ℝ) → ℕ)
         (p : ∀ y : Fin (2 * k - 1) → ℝ, Fin m → Fin (r y)),
        ∀ x₀ : Fin m → ℝ, 0 < (supp x₀).card → (supp x₀).card ≤ k →
          r (Matrix.mulVec A x₀) = (supp x₀).card ∧
          ∀ i : Fin (r (Matrix.mulVec A x₀)),
            ((supp x₀).filter (fun t => p (Matrix.mulVec A x₀) t = i)).card = 1) := by
  sorry

end OMA.S_mo_363869
