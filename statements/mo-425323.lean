import Mathlib

/-! # Is the homogeneous coordinate ring of a flag variety a UFD?
https://mathoverflow.net/questions/425323

Counterexample: the full flag variety of SL₂ is the projective line. Embed it
by O(2). On the chart [1:s] its quadratic Veronese coordinates are [1:s:s²];
retaining the homogeneous scale t gives the cone coordinate ring C[t,ts,ts²].
-/
namespace OMA.S_mo_425323
open Polynomial
noncomputable section
abbrev P := Polynomial (Polynomial ℂ)
abbrev t : P := X
abbrev s : P := C X
def conic : Subalgebra ℂ P := Algebra.adjoin ℂ ({t, t*s, t*s^2} : Set P)
theorem main : ¬ UniqueFactorizationMonoid conic := by sorry
end
end OMA.S_mo_425323
