import Mathlib

namespace OMA.S_mo_430056

/-- Source: https://mathoverflow.net/questions/430056
One direction of the desired separation statement holds in every topological
space: if a preconnected set C lies outside A and contains x and y, no subset
J of A can separate them into disjoint open sides of its complement. This
applies to a Jordan curve J in the union of disk interiors. The converse and
the Jordan curve theorem are not formalized. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] (A J C L R : Set X) (x y : X),
    IsOpen L → IsOpen R → Disjoint L R → L ∪ R = Jᶜ → J ⊆ A → C ⊆ Aᶜ →
    IsPreconnected C → x ∈ C → y ∈ C → ¬ (x ∈ L ∧ y ∈ R) := by
  sorry

end OMA.S_mo_430056