import Mathlib

/-!
# Local cross sections in infinite dimensional groups
[Source](https://mathoverflow.net/questions/180250)
-/

namespace OMA.S_mo_180250

/-- A compact abelian topological group is infinite-dimensional if it admits
continuous surjective homomorphisms onto arbitrarily high-dimensional tori. -/
def IsInfiniteDim (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, ∃ f : X →+ (Fin n → AddCircle (1 : ℝ)), Continuous f ∧ Function.Surjective f

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [CompactSpace G] [ConnectedSpace G] [T2Space G]
      (H : AddSubgroup G),
      IsClosed (H : Set G) →
      IsConnected (H : Set G) →
      IsInfiniteDim G →
      IsInfiniteDim (G ⧸ H) →
      ∃ (U : Set (G ⧸ H)) (s : U → G),
        IsOpen U ∧ U.Nonempty ∧ Continuous s ∧ ∀ u : U, QuotientAddGroup.mk (s u) = u.1 := by
  sorry

end OMA.S_mo_180250
