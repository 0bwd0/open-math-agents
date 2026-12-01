import Mathlib

/-! # When do θ-commuting CP maps preserve the Osterwalder–Schrader reflection positivity cone?
https://mathoverflow.net/questions/503899

A counterexample on the commutative finite C*-algebra of a pair of two-valued spins.
Reflection conjugates and swaps the spins; left observables depend only on the first spin.
Matrix positivity for functions on a finite space is pointwise matrix positivity.
-/
namespace OMA.S_mo_503899
open scoped ComplexOrder

abbrev Sites := Bool × Bool
abbrev A := Sites → ℂ

def theta (f : A) (p : Sites) : ℂ := star (f (p.2,p.1))
def leftObs (g : Bool → ℂ) : A := fun p => g p.1
def leftSide : Set A := Set.range leftObs
noncomputable def cone : Set A := closure {f | ∃ (n : ℕ) (z : Fin n → A),
  (∀ i, z i ∈ leftSide) ∧ f = ∑ i, theta (z i) * z i}

def completelyPositive (K : A →L[ℂ] A) : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) A),
  (∀ p : Sites, (Matrix.of fun i j => M i j p).PosSemidef) →
  ∀ p : Sites, (Matrix.of fun i j => K (M i j) p).PosSemidef

theorem main : ∃ K : A →L[ℂ] A, completelyPositive K ∧ K 1 = 1 ∧
    Set.MapsTo K leftSide leftSide ∧ (∀ f ∈ leftSide, K (theta f) = theta (K f)) ∧
    ¬ Set.MapsTo K cone cone := by sorry

end OMA.S_mo_503899
