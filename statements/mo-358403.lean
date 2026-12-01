import Mathlib

/-! # Continuity upgrade for nonlinear maps
https://mathoverflow.net/questions/358403

Write `f` for the map with values in the finer space and `i ∘ f` for its
ambient-space realization. Compact containment of the range in the finer
topology suffices, and for a compact source it is also necessary.
-/
namespace OMA.S_mo_358403

open Set

theorem main : ∀ {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [T2Space G] (i : F → G) (f : E → F),
    Function.Injective i → Continuous i → Continuous (i ∘ f) →
    ((∃ K : Set F, IsCompact K ∧ range f ⊆ K) → Continuous f) ∧
    (IsCompact (univ : Set E) → (Continuous f ↔ IsCompact (range f))) := by sorry

end OMA.S_mo_358403
