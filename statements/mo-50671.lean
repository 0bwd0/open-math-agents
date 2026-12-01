import Mathlib

/-!
# A constant-phase counterexample to a Laplace quotient assertion
MathOverflow question 50671 asks whether a displayed Laplace-integral
quotient always tends to the ratio at an interior maximum. In the real-valued
special case f(x)=1, φ(x)=x, ψ(x)=1 on [0,1], the point ξ=1/4 is an
interior maximum and f'(ξ)=0, but every quotient equals 1/2 instead of 1/4.
Thus the assertion as stated needs an additional hypothesis, such as a
suitable uniqueness condition on the maximum.

Source: https://mathoverflow.net/questions/50671
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_50671

theorem main :
    (0 : ℝ) < 1/4 ∧ (1:ℝ)/4 < 1 ∧
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (1/4) ∧
    (∀ n : ℕ, (∫ x in (0:ℝ)..1, x * (1:ℝ)^n) /
      (∫ _x in (0:ℝ)..1, (1:ℝ)^n) = 1/2) ∧
    (1:ℝ)/2 ≠ 1/4 := by sorry

end OMA.S_mo_50671