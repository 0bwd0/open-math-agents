import Mathlib

/-!
# Univariate vanishing with first-order tangency
For the question's tangential interpolation problem, in one variable and
for any finite set S over any field, there is a nonzero polynomial of
degree at most 2|S| whose value and derivative both vanish at every point
of S. This supplies the full tangency case in dimension one.
Source: https://mathoverflow.net/questions/311206
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
open Polynomial

namespace OMA.S_mo_311206

theorem main : ∀ (K : Type*) [Field K] (S : Finset K),
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ 2*S.card ∧
      ∀ x ∈ S, p.eval x = 0 ∧ p.derivative.eval x = 0 := by sorry
end OMA.S_mo_311206