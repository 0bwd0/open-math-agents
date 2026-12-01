import Mathlib

/-! # A Linear Order from AP Calculus
https://mathoverflow.net/questions/215798
-/
namespace OMA.S_mo_215798

/-- Representatives, extended arbitrarily to the left of their interval. -/
def Omega₀ := {f : ℝ → ℝ // ∃ a : ℝ, ContinuousOn f (Set.Ioi a)}

/-- The ratio has finite lower and upper limiting bounds. -/
def Dominated (f g : Omega₀) : Prop :=
  ∃ C a : ℝ, ∀ x ≥ a, |f.val x / g.val x| ≤ C

/-- A linear-order presentation of the quotient would, on representatives,
be a surjective comparison-preserving and comparison-reflecting map. -/
theorem main : ∃ (L : Type) (_ : LinearOrder L) (q : Omega₀ → L),
    Function.Surjective q ∧ ∀ f g, Dominated f g ↔ q f ≤ q g := by sorry
end OMA.S_mo_215798
