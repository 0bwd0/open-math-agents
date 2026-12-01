import Mathlib
/-! # Ideals in the one-generator exterior algebra over F₂
The exterior algebra on one generator is F₂[ε]/(ε²), represented by pairs
(a,b) for a+bε. Exhaustive enumeration of its ideals gives a₁,₂=3, the first
value stated in the question.
Source: https://mathoverflow.net/questions/350198
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_350198
abbrev R := ZMod 2 × ZMod 2
def product (x y : R) : R := (x.1*y.1, x.1*y.2+x.2*y.1)
def IsIdeal (s : Finset R) : Prop :=
  (0,0) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) ∧
    (∀ x ∈ s, ∀ y : R, product x y ∈ s)
instance (s : Finset R) : Decidable (IsIdeal s) := by
  unfold IsIdeal
  infer_instance
theorem main :
  (Finset.univ.powerset.filter IsIdeal).card = 3 := by sorry
end OMA.S_mo_350198