import Mathlib
/-! # Surjective homomorphisms of non-connected Lie groups
https://mathoverflow.net/questions/262185

Countability of the component group suffices, more generally for locally compact,
locally connected Hausdorff topological groups.
-/
namespace OMA.S_mo_262185

theorem main : ∀ (B C : Type*) [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [T2Space B] [LocallyConnectedSpace B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    [LocallyCompactSpace C] [ConnectedSpace C]
    [Countable (B ⧸ Subgroup.connectedComponentOfOne B)]
    (ψ : B →* C), Continuous ψ → Function.Surjective ψ →
    ψ '' connectedComponent (1 : B) = Set.univ := by sorry

end OMA.S_mo_262185
