import Mathlib

/-!
# Asymptotics of system of linear equations
[Source](https://mathoverflow.net/questions/119182)
-/

namespace OMA.S_mo_119182

def IsSolution (n : ℕ) (M N : ℕ → ℝ) : Prop :=
  N 0 = 1 + ((n : ℝ) - 1) / (n : ℝ) * M (n - 1) ∧
  M 1 = 1 + ((n : ℝ) - 2) / (n : ℝ) * M (n - 1) + 2 / (n : ℝ) * N 0 ∧
  (∀ p : ℕ, 1 ≤ p → p ≤ n - 2 →
    N p = 1 + ((n : ℝ) - (p : ℝ) - 1) / (n : ℝ) * M (n - 1) + (p : ℝ) / (n : ℝ) * N (p - 1)) ∧
  (∀ p : ℕ, 2 ≤ p → p ≤ n - 1 →
    M p = 1 + ((n : ℝ) - (p : ℝ) - 1) / (n : ℝ) * M (n - 1) +
      2 / (n : ℝ) * N (p - 1) + ((p : ℝ) - 1) / (n : ℝ) * M (p - 1))

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ M N : ℕ → ℝ, IsSolution n M N) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ M N : ℕ → ℝ, IsSolution n M N →
        c₁ * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ M (n - 1) ∧
        M (n - 1) ≤ c₂ * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  sorry

end OMA.S_mo_119182
