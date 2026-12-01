import Mathlib

/-!
# When $C_k(X,2)$ is Baire?
[Source](https://mathoverflow.net/questions/295369)
-/

namespace OMA.S_mo_295369

open Topology

theorem main :
    (∀ (X : Type*) [TopologicalSpace X], CompactSpace X → BaireSpace C(X, Bool)) ∧
    (∀ (X : Type*) [TopologicalSpace X], DiscreteTopology X → BaireSpace C(X, Bool)) ∧
    (∀ (X : Type*) [TopologicalSpace X], T2Space X →
      TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} →
      (∃ (x₀ : X) (U : ℕ → Set X),
        (∀ n, U n ∈ 𝓝 x₀) ∧
        (∀ V ∈ 𝓝 x₀, ∃ n, U n ⊆ V) ∧
        (∀ n (K : Set X), IsCompact K → ¬ U n ⊆ K)) →
      IsMeagre (Set.univ : Set C(X, Bool)) ∧ ¬ BaireSpace C(X, Bool)) := by
  sorry

end OMA.S_mo_295369
