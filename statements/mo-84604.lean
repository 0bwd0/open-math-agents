import Mathlib

open scoped BigOperators

/-! On error probability bounds in Bayesian hypothesis testing.
Source: https://mathoverflow.net/questions/84604 -/
namespace OMA.S_mo_84604

noncomputable def harmonicTerm (a b : ℝ) : ℝ :=
  if a + b = 0 then 0 else a * b / (a + b)

theorem main :
    ∀ (X : Type*) [Fintype X] [DecidableEq X]
      (pA pB : ℝ) (qA qB : X → ℝ),
      0 ≤ pA → 0 ≤ pB → pA + pB = 1 →
      (∀ x, 0 ≤ qA x) → (∀ x, 0 ≤ qB x) →
      (∑ x, qA x) = 1 → (∑ x, qB x) = 1 →
      let a : X → ℝ := fun x => pA * qA x
      let b : X → ℝ := fun x => pB * qB x
      (1 - ∑ x, max (a x) (b x) ≥ ∑ x, harmonicTerm (a x) (b x)) ∧
        (1 - ∑ x, max (a x) (b x) =
          1 - ((∑ x, |a x - b x|) + 1) / 2) := by
  sorry
end OMA.S_mo_84604
