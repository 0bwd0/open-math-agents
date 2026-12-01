import Mathlib

/-!
# Set of discontinuities for Thomae's function in $\mathbb{R}^2$
[Source](https://mathoverflow.net/questions/375255)
-/

namespace OMA.S_mo_375255

noncomputable section

def ratSet : Set ℝ := Set.range ((↑) : ℚ → ℝ)

def unitIntervalSet : Set ℝ := Set.Icc 0 1

def unitSquare : Set (ℝ × ℝ) := unitIntervalSet ×ˢ unitIntervalSet

open Classical in
def thomae (x : ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) = x then (1 : ℝ) / (Classical.choose h).den else 0

open Classical in
/-- Part A (Spivak, Calculus on Manifolds, Problem 3-7):
`f(x, y) = 1/q` if `x ∈ ℚ` and `y = p/q` in lowest terms, and `0` otherwise. -/
def thomaeSpivak (p : ℝ × ℝ) : ℝ :=
  if p.1 ∈ ratSet then thomae p.2 else 0

/-- Part B (product of Thomae's function): `f(x, y) = thomae x * thomae y`. -/
def thomaeProd (p : ℝ × ℝ) : ℝ :=
  thomae p.1 * thomae p.2

theorem main :
    {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeSpivak unitSquare p} =
      unitIntervalSet ×ˢ (unitIntervalSet ∩ ratSet) ∧
    {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeProd unitSquare p} =
      (unitIntervalSet ∩ ratSet) ×ˢ (unitIntervalSet ∩ ratSet) ∧
    MeasureTheory.volume {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeSpivak unitSquare p} = 0 ∧
    MeasureTheory.volume {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeProd unitSquare p} = 0 := by
  sorry

end

end OMA.S_mo_375255
