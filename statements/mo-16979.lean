import Mathlib

/-! # Coloring Cartesian Products with Constraints
https://mathoverflow.net/questions/16979
-/
namespace OMA.S_mo_16979

def Half {X : Type} (T : Finset (Finset X)) [DecidableEq X] : Prop :=
  ∀ S : Finset X, ∃ U ∈ T, S.card ≤ 2 * (S ∩ U).card

def Lax {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (TX : Finset (Finset X)) (TY : Finset (Finset Y)) : Prop :=
  ∃ A B : Finset (X × Y), A ∪ B = Finset.univ ∧
    (∀ x : X, Finset.univ.filter (fun y => (x,y) ∈ A) ∈ TY) ∧
    (∀ y : Y, Finset.univ.filter (fun x => (x,y) ∈ B) ∈ TX)

theorem main : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (TX : Finset (Finset X)) (TY : Finset (Finset Y)),
    Half TX ∨ Half TY → Lax TX TY := by sorry

end OMA.S_mo_16979
