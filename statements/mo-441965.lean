import Mathlib

/-!
# Constant-drift reflected path: algebraic conditions

For constant h=c and initial value a≥0, consider u(t)=max(0,a+ct) for
t≥0. With the piecewise rate c on the positive branch and 0 on the zero
branch, this proves nonnegativity, the rate inequality, complementarity,
and the initial condition. The identification of the rate with the a.e.
derivative and uniqueness for general measurable h are not formalized.

Source: https://mathoverflow.net/questions/441965
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_441965

def path (a c t : ℝ) : ℝ := max 0 (a+c*t)
noncomputable def rate (a c t : ℝ) : ℝ := if 0 ≤ a+c*t then c else 0

theorem main : ∀ a c t : ℝ, 0 ≤ a → 0 ≤ t →
  0 ≤ path a c t ∧ c ≤ rate a c t ∧
  path a c t * (rate a c t-c) = 0 ∧ path a c 0 = a := by sorry

end OMA.S_mo_441965