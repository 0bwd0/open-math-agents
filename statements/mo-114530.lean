import Mathlib

/-! # How to implement linear constraints that include several absolute values
https://mathoverflow.net/questions/114530
-/
namespace OMA.S_mo_114530

theorem main : ∀ (n : ℕ), 1 ≤ n →
    (∀ x : Fin n → ℝ, (∑ i, |x i| = 1) ↔
      ∃ b : Fin n → Bool,
        (∀ i, 0 ≤ (if b i then x i else -x i)) ∧
        (∑ i, (if b i then x i else -x i)) = 1) ∧
    ¬ Convex ℝ {x : Fin n → ℝ | ∑ i, |x i| = 1} := by sorry

end OMA.S_mo_114530
