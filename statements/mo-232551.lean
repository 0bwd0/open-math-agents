import Mathlib

namespace OMA.S_mo_232551

/-- Source: https://mathoverflow.net/questions/232551
For the Euclidean plane identified with C, every map z ↦ u*z+v with |u|=1
is a bijective isometry. This gives the rotations and translations inside
the isometry group of a two-dimensional nonnegatively curved example; it
does not classify all isometries or general Alexandrov spaces. -/
theorem main : ∀ u v : ℂ, ‖u‖ = 1 →
    Isometry (fun z : ℂ => u*z+v) ∧ Function.Bijective (fun z : ℂ => u*z+v) := by
  sorry

end OMA.S_mo_232551