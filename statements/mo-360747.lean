import Mathlib

/-! # Max weighted matching where edge weight depends on the matching
https://mathoverflow.net/questions/360747

Exact mixed-integer linear formulation at every objective threshold. Only edge
variables are binary; the ordered-pair variables can be continuous.
-/
namespace OMA.S_mo_360747
abbrev Edge (m n : ℕ) := Fin m × Fin n

def clash {m n} (a b : Edge m n) : Prop := a.1 = b.1 ∨ a.2 = b.2

def matching {m n} (G M : Finset (Edge m n)) : Prop :=
  M ⊆ G ∧ ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ clash a b

noncomputable def score {m n} (M : Finset (Edge m n)) (c : Edge m n → ℝ)
    (w : Edge m n → Edge m n → ℝ) : ℝ :=
  (∑ a ∈ M, c a) + ∑ a ∈ M, ∑ b ∈ M, if a = b then 0 else w a b

theorem main : ∀ (m n : ℕ) (G : Finset (Edge m n)) (c : Edge m n → ℝ)
    (w : Edge m n → Edge m n → ℝ), (∀ a ∈ G, ∀ b ∈ G, a ≠ b → w a b ≤ 0) →
    ∀ t : ℝ, (∃ M, matching G M ∧ t ≤ score M c w) ↔
    ∃ (x : Edge m n → ℝ) (y : Edge m n → Edge m n → ℝ),
      (∀ a ∈ G, x a = 0 ∨ x a = 1) ∧
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → clash a b → x a + x b ≤ 1) ∧
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → 0 ≤ y a b ∧ x a + x b - 1 ≤ y a b) ∧
      t ≤ (∑ a ∈ G, c a * x a) + ∑ a ∈ G, ∑ b ∈ G, if a = b then 0 else w a b * y a b := by sorry
end OMA.S_mo_360747
