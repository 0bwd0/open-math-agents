import Mathlib

/-! # In a quasi-compact space, constructible implies globally constructible

Source: https://mathoverflow.net/questions/499696
-/
namespace OMA.S_mo_499696
open Set

/-- Retro-compact open subset of the open subspace `W`. Opens in that subspace
are precisely ambient opens contained in `W`, and compactness is absolute. -/
def RetroOpenIn {X : Type*} [TopologicalSpace X] (W A : Set X) : Prop :=
  A ⊆ W ∧ IsOpen A ∧ ∀ K : Set X, K ⊆ W → IsOpen K → IsCompact K → IsCompact (A ∩ K)

/-- A finite union of differences of retro-compact opens of `W`. -/
def GlobalIn {X : Type*} [TopologicalSpace X] (W C : Set X) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Set X), (∀ i, RetroOpenIn W (U i) ∧ RetroOpenIn W (V i)) ∧
    C = ⋃ i, U i \ V i

def LocallyConstructible {X : Type*} [TopologicalSpace X] (C : Set X) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ GlobalIn W (C ∩ W)

theorem main : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (C : Set X),
    LocallyConstructible C ↔ GlobalIn univ C := by sorry
end OMA.S_mo_499696
