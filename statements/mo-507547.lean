import Mathlib

/-! # Five integers which sum in pairs to squares
https://mathoverflow.net/questions/507547

A divisor-and-circle parametrization, with the gap between the two smallest entries as outer parameter. -/
namespace OMA.S_mo_507547

def SquareSummed (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → ∃ n : ℤ, x + y = n^2

/-- From each positive factor pair of the gap, take half its difference when integral. -/
def GapRoot (d u : ℤ) : Prop :=
  ∃ s t : ℤ, 0 < s ∧ s ≤ t ∧ s*t = d ∧ t-s = 2*u

/-- First coordinates of integral points on a circle of squared radius N. -/
def Leg (N z : ℤ) : Prop := ∃ h : ℤ, z^2 + h^2 = N

theorem main :
    SquareSummed {7442, 28658, 148583, 177458, 763442} ∧
    (∀ a b c e f : ℤ, a < b → b < c → c < e → e < f →
      (SquareSummed {a,b,c,e,f} ↔
        ∃ d u v w z : ℤ, 0 < d ∧ GapRoot d u ∧ GapRoot d v ∧ GapRoot d w ∧
          Leg (d+u^2+v^2) z ∧ Leg (d+u^2+w^2) z ∧ Leg (d+v^2+w^2) z ∧
          2 ∣ z^2-d ∧ a = (z^2-d)/2 ∧ b = a+d ∧
          c = u^2-a ∧ e = v^2-a ∧ f = w^2-a)) := by sorry
end OMA.S_mo_507547
