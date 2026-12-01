import Mathlib

/-! # Rings all of whose torsion modules are cyclic
https://mathoverflow.net/questions/222706 -/
namespace OMA.S_mo_222706

/-- Two copies of the identity split off with mutually orthogonal coordinates. -/
def SplitPair (R : Type*) [Ring R] : Prop :=
  ∃ a b p q : R, p*a = 1 ∧ p*b = 0 ∧ q*a = 0 ∧ q*b = 1

def VeryGood (R : Type*) [Ring R] : Prop :=
  ∀ (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∀ x : M, ∃ r : R, r ∈ nonZeroDivisors R ∧ r • x = 0) →
    ∃ x : M, Submodule.span R {x} = ⊤

theorem main : (∀ (R : Type*) [Ring R] [Nontrivial R], SplitPair R → VeryGood R) ∧
    (∀ (K : Type*) [CommRing K] [Nontrivial K],
      SplitPair (Module.End K (ℕ → K)) ∧ VeryGood (Module.End K (ℕ → K))) := by sorry
end OMA.S_mo_222706
