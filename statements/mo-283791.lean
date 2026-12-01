import Mathlib

/-! # What is the probability x triangles can be formed?
https://mathoverflow.net/questions/283791

Case of two independent uniform cuts (three pieces): normalized area of the
one-triangle event in the square of ordered pairs of cut positions.
-/
namespace OMA.S_mo_283791
open MeasureTheory Set
noncomputable def event (g : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc 0 g ×ˢ Icc 0 g ∧
    let a := min p.1 p.2
    let b := max p.1 p.2 - a
    let c := g - max p.1 p.2
    a < b + c ∧ b < a + c ∧ c < a + b}

theorem main : ∀ g : ℝ, 0 < g →
    (volume.prod volume) (event g) / (volume.prod volume) (Icc 0 g ×ˢ Icc 0 g) = 1 / 4 := by sorry
end OMA.S_mo_283791
