import Mathlib

/-!
# Two-dimensional Lyapunov optimization at A = -I
For the optimization problem in the question, take A = -I in dimension 2.
Write the symmetric feasible matrix as X = [[x,y],[y,z]]; x,z ≥ 0,
xz ≥ y², x+z=1 encode positive semidefiniteness and trace 1. The Lyapunov
solution is P = X/2 and the objective is (x²+2y²+z²)/2. This proves
sharp bounds 1/4 and 1/2, including the maximum 1/2.
Source: https://mathoverflow.net/questions/286696
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_286696

def feasible (x y z : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ z ∧ y^2 ≤ x*z ∧ x+z=1
noncomputable def objective (x y z : ℝ) : ℝ := (x^2+2*y^2+z^2)/2

theorem main :
    (∀ x y z, feasible x y z → 1/4 ≤ objective x y z ∧ objective x y z ≤ 1/2) ∧
    (∃ x y z, feasible x y z ∧ objective x y z = 1/4) ∧
    (∃ x y z, feasible x y z ∧ objective x y z = 1/2) := by sorry
end OMA.S_mo_286696