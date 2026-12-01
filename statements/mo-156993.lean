import Mathlib

/-! # About subposet of Levy collapse
https://mathoverflow.net/questions/156993 -/
namespace OMA.S_mo_156993

/-- Graph presentation of the partial functions of size less than the domain cardinal. -/
def Coll (K L : Type) := {g : Set (K × L) //
  (∀ i a b, (i,a) ∈ g → (i,b) ∈ g → a = b) ∧ Cardinal.mk g < Cardinal.mk K}

instance (K L : Type) : PartialOrder (Coll K L) :=
  PartialOrder.lift (fun p => OrderDual.toDual p.val) (fun _ _ h => Subtype.ext h)

def Compatible {A : Type} [PartialOrder A] (x y : A) := ∃ z, z ≤ x ∧ z ≤ y

def DenseMap {A B : Type} [PartialOrder A] [PartialOrder B] (f : A → B) :=
  Monotone f ∧ (∀ x y, Compatible (f x) (f y) → Compatible x y) ∧ ∀ b, ∃ a, f a ≤ b

def ForcingEquiv (A B : Type) [PartialOrder A] [PartialOrder B] :=
  ∃ (Q : Type) (_ : PartialOrder Q) (f : A → Q) (g : B → Q), DenseMap f ∧ DenseMap g

def ClosedBelow (κ : Cardinal.{0}) (A : Type) [PartialOrder A] :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I], Cardinal.mk I < κ →
    ∀ s : I → A, Antitone s → ∃ a, ∀ i, a ≤ s i

theorem main : ∀ (K L : Type) [Infinite K], Cardinal.mk K < Cardinal.mk L →
  ∀ P : Set (Coll K L), ClosedBelow (Cardinal.mk K) P → Cardinal.mk P = Cardinal.mk L →
    ForcingEquiv P (Coll K L) := by sorry
end OMA.S_mo_156993
