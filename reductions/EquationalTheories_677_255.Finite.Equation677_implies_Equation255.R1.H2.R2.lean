import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
import Mathlib

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1

/-- The term inverse to a left translation preserves every congruence. -/
lemma cancel_left_related {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (y : G) {x z : G} (hxz : r.r (y ◇ x) (y ◇ z)) : r.r x z := by
  have hinverse := hc _ _ _ _ hxz
    (hc _ _ _ _ (hc _ _ _ _ (r.refl y) hxz) (r.refl y))
  simpa only [inverse_left h y x, inverse_left h y z] using hinverse

/-- A two-cycle of squaring in a quotient satisfying E255 is trivial. -/
lemma square_two_cycle_in_quotient {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    {x y : G} (hq : r.r x (((x ◇ x) ◇ x) ◇ x))
    (hxy : r.r (x ◇ x) y) (hyx : r.r (y ◇ y) x) : r.r x y := by
  have hfix : r.r x ((y ◇ x) ◇ x) :=
    r.trans hq (hc _ _ _ _ (hc _ _ _ _ hxy (r.refl x)) (r.refl x))
  have houter : r.r (y ◇ y) (y ◇ (x ◇ ((y ◇ x) ◇ y))) := by
    rw [← h x y]
    exact hyx
  have hinner : r.r y (x ◇ ((y ◇ x) ◇ y)) := cancel_left_related h r hc y houter
  have hswap : r.r x ((y ◇ x) ◇ y) := cancel_left_related h r hc x (r.trans hxy hinner)
  exact cancel_left_related h r hc (y ◇ x) (r.trans (r.symm hfix) hswap)

/-- Lift E255 when the congruence classes have at most three elements.
The two relevant substitutions into E677 give a local permutation proof. -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∀ a : G, Nat.card {x : G // r.r x a} ≤ 3) → Equation255 G

/-- Lift E255 when the congruence has a class with at least four elements. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      r ≠ ⊥ → r ≠ ⊤ →
      (∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x)) →
      (∃ a : G, 4 ≤ Nat.card {x : G // r.r x a}) → Equation255 G

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1.H2 := by
  intro hsmall hlarge G _ _ h r hc hbot htop hq
  classical
  by_cases hs : ∀ a : G, Nat.card {x : G // r.r x a} ≤ 3
  · exact hsmall G h r hc hbot htop hq hs
  · obtain ⟨a, ha⟩ := not_forall.mp hs
    exact hlarge G h r hc hbot htop hq ⟨a, by omega⟩

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

namespace OMA.E677SmallFibres

private def permValue (code : Fin 6) (x : Fin 3) : Fin 3 :=
  (![![0, 1, 2], ![1, 0, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0], ![2, 0, 1]] :
    Fin 6 → Fin 3 → Fin 3) code x

private def inverseCode (code : Fin 6) : Fin 6 :=
  ![0, 1, 2, 3, 5, 4] code

private theorem permLeftInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue (inverseCode c) (permValue c x) = x := by
  decide +kernel

private theorem permRightInverse :
    ∀ c : Fin 6, ∀ x : Fin 3, permValue c (permValue (inverseCode c) x) = x := by
  decide +kernel

private def decodePerm (c : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := permValue c
  invFun := permValue (inverseCode c)
  left_inv := permLeftInverse c
  right_inv := permRightInverse c

private theorem permValuesInjective :
    ∀ i j : Fin 6, (permValue i 0, permValue i 1) = (permValue j 0, permValue j 1) →
      i = j := by
  decide +kernel

private theorem decodePermInjective : Function.Injective decodePerm := by
  intro i j h
  exact permValuesInjective i j
    (congrArg (fun f : Equiv.Perm (Fin 3) => (f 0, f 1)) h)

private theorem decodePermSurjective : Function.Surjective decodePerm := by
  refine ((Fintype.bijective_iff_injective_and_card decodePerm).mpr
    ⟨decodePermInjective, ?_⟩).2
  simp [Fintype.card_perm] <;> decide

private def forcedValue (p inverse : Fin 3 → Fin 6) (z u : Fin 3) : Fin 3 :=
  let v := inverseCode (p u)
  let t := permValue v z
  permValue (inverse t) (permValue v t)

/- There are six permutations on three labels. With the inverse row at zero
normalized to the identity, only two inverse rows need to be enumerated. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem checkedThree :
    ∀ a b c i j : Fin 6,
      let p : Fin 3 → Fin 6 := ![a, b, c]
      let inverse : Fin 3 → Fin 6 := ![0, i, j]
      (∀ u : Fin 3, permValue (p u) 0 ≠ 0) →
      (∀ z u v : Fin 3, forcedValue p inverse z u = forcedValue p inverse z v → u = v) →
      (∀ s z : Fin 3, permValue (inverse s) z = z) ∧
        (∃ u : Fin 3, ∀ z : Fin 3, forcedValue p inverse z u = z) := by
  decide +kernel

end OMA.E677SmallFibres
