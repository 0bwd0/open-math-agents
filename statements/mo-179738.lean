import Mathlib

/-! # Family of (Cumulative Distribution) Functions
Source: https://mathoverflow.net/questions/179738

We use three ordered levels in the unit interval as parameters. -/
namespace OMA.S_mo_179738

abbrev P := {v : ℝ × ℝ × ℝ // 0 ≤ v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧ v.2.2 ≤ 1}

theorem main : ∃ F : P → ℝ → ℝ, Function.Injective F ∧
    (∀ p, F p 0 = 0 ∧ F p 1 = 1 ∧ Monotone (F p)) ∧
    (∀ p q, ∃ r : P, r.val = (p.val.1*q.val.1, p.val.2.1*q.val.2.1, p.val.2.2*q.val.2.2) ∧
      ∀ x, F r x = F p x * F q x) ∧
    (∀ p, ∃ q : P, q.val = (1-p.val.2.2, 1-p.val.2.1, 1-p.val.1) ∧
      ∀ x, F q x = 1 - F p (1-x)) := by sorry
end OMA.S_mo_179738
