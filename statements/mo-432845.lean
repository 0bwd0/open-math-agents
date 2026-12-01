import Mathlib

/-!
# Is the Grothendieck topology equivalent to its Singleton Grothendieck topology?
https://mathoverflow.net/questions/432845

Use the jointly surjective pretopology on sets. The coproduct map of a
family is the map out of its dependent sum. A singleton family refines a
family exactly when its one arrow factors through a fixed member.
-/
namespace OMA.S_mo_432845

def sumMap {U I : Type} {X : I → Type} (f : ∀ i, X i → U) : (Σ i, X i) → U :=
  fun p => f p.1 p.2

def SingletonRefinement {U I : Type} {X : I → Type} (f : ∀ i, X i → U) : Prop :=
  ∃ (J : Type) (Y : J → Type) (g : ∀ j, Y j → U), Function.Surjective (sumMap g) ∧
    ∃ i, ∃ h : (Σ j, Y j) → X i, sumMap g = f i ∘ h

theorem main :
    (∀ {U I : Type} {X : I → Type} (f : ∀ i, X i → U),
      SingletonRefinement f ↔ ∃ i, Function.Surjective (f i)) ∧
    (Function.Surjective (sumMap (fun i : Fin 2 => fun _ : Fin 1 => i)) ∧
      ¬ SingletonRefinement (fun i : Fin 2 => fun _ : Fin 1 => i)) := by
  sorry
end OMA.S_mo_432845
