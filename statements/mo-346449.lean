import Mathlib
/-! # The scalar saddle-point matrix
For n=m=1, A=[a] with a>0 and B=[b], the Schur complement is b²/a.
The hypothesis S≤A holds exactly when |b|≤a. When b≠0, the usual negative
root (a-√(a²+4b²))/2 is strictly negative and satisfies the characteristic
polynomial of the saddle-point matrix.
Source: https://mathoverflow.net/questions/346449
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_346449
theorem main : ∀ a b : ℝ, 0 < a → b ≠ 0 →
  (b^2/a ≤ a ↔ |b| ≤ a) ∧
  (let l := (a-Real.sqrt (a^2+4*b^2))/2
   l < 0 ∧ l^2-a*l-b^2 = 0) := by sorry
end OMA.S_mo_346449