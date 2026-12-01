import Mathlib
/-! # Rational expression for j
https://mathoverflow.net/questions/330131

Use the standard rational-coordinate presentation of the level-one modular function field F₁,ℂ = ℂ(j): its indeterminate X is the modular invariant j.
-/
namespace OMA.S_mo_330131
open IntermediateField
theorem main : ∃ f : RatFunc ℂ, f ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) ∧ ¬ adjoin ℂ ({RatFunc.X} : Set (RatFunc ℂ)) ≤ adjoin ℂ {f} := by sorry
end OMA.S_mo_330131
