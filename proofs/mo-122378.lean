import OMAStatements.S_mo_122378
import Mathlib

open CategoryTheory
open OMA.S_mo_122378

private structure ADTree (R : Type) where
  entry : List Bool → R

private lemma ADTree.ext_entry {R : Type} {a b : ADTree R}
    (h : ∀ w, a.entry w = b.entry w) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

private def ADTree.data {R : Type} (t : ADTree R) : R :=
  t.entry []

private def ADTree.val {R : Type} (t : ADTree R) : ADTree R :=
  ⟨fun w => t.entry (false :: w)⟩

private def ADTree.deriv {R : Type} (t : ADTree R) : ADTree R :=
  ⟨fun w => t.entry (true :: w)⟩

private def treeCoalg (R : Type) : Endofunctor.Coalgebra (adoubleFunctor R) where
  V := ADTree R
  str := TypeCat.ofHom fun t => (t.data, t.val, t.deriv)

private def unfoldEntry {R : Type} (X : Endofunctor.Coalgebra (adoubleFunctor R)) :
    X.V → List Bool → R
  | x, [] => (X.str x).1
  | x, false :: w => unfoldEntry X (X.str x).2.1 w
  | x, true :: w => unfoldEntry X (X.str x).2.2 w

private def unfoldHom {R : Type} (X : Endofunctor.Coalgebra (adoubleFunctor R)) :
    X ⟶ treeCoalg R where
  f := TypeCat.ofHom fun x => ⟨unfoldEntry X x⟩
  h := by
    ext x
    rfl

private lemma unfoldHom_uniq {R : Type} (X : Endofunctor.Coalgebra (adoubleFunctor R))
    (m : X ⟶ treeCoalg R) : m = unfoldHom X := by
  apply Endofunctor.Coalgebra.ext
  ext x
  apply ADTree.ext_entry
  intro w
  have hstep : ∀ (w : List Bool) (y : X.V), (m.f y).entry w = unfoldEntry X y w := by
    intro w
    induction w with
    | nil =>
      intro y
      have hm := congrArg (fun g => (g y).1) m.h
      exact hm.symm
    | cons b w ih =>
      intro y
      cases b with
      | false =>
        have hm : (m.f y).entry (false :: w) = (m.f (X.str y).2.1).entry w :=
          (congrArg (fun g => ((g y).2.1).entry w) m.h).symm
        exact hm.trans (ih (X.str y).2.1)
      | true =>
        have hm : (m.f y).entry (true :: w) = (m.f (X.str y).2.2).entry w :=
          (congrArg (fun g => ((g y).2.2).entry w) m.h).symm
        exact hm.trans (ih (X.str y).2.2)
  exact hstep w x

private def treeCoalgIsTerminal (R : Type) : Limits.IsTerminal (treeCoalg R) :=
  Limits.IsTerminal.ofUniqueHom unfoldHom unfoldHom_uniq

private def oneEntry {R : Type} [CommRing R] : List Bool → R
  | [] => 1
  | false :: w => oneEntry w
  | true :: _ => 0

private def mulEntry {R : Type} [CommRing R] (x y : List Bool → R) : List Bool → R
  | [] => x [] * y []
  | false :: w => mulEntry (fun u => x (false :: u)) (fun u => y (false :: u)) w
  | true :: w =>
      mulEntry (fun u => x (true :: u)) (fun u => y (false :: u)) w +
      mulEntry (fun u => x (false :: u)) (fun u => y (true :: u)) w

private lemma mulEntry_comm {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x y : List Bool → R), mulEntry x y w = mulEntry y x w := by
  intro w
  induction w with
  | nil =>
    intro x y
    exact mul_comm (x []) (y [])
  | cons b w ih =>
    intro x y
    cases b with
    | false =>
      exact ih _ _
    | true =>
      dsimp [mulEntry]
      rw [ih (fun u => x (true :: u)) (fun u => y (false :: u)),
        ih (fun u => x (false :: u)) (fun u => y (true :: u)), add_comm]

private lemma mulEntry_left_distrib {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x y z : List Bool → R),
      mulEntry x (fun u => y u + z u) w = mulEntry x y w + mulEntry x z w := by
  intro w
  induction w with
  | nil =>
    intro x y z
    exact mul_add (x []) (y []) (z [])
  | cons b w ih =>
    intro x y z
    cases b with
    | false =>
      exact ih _ _ _
    | true =>
      dsimp [mulEntry]
      rw [ih (fun u => x (true :: u)) (fun u => y (false :: u)) (fun u => z (false :: u)),
        ih (fun u => x (false :: u)) (fun u => y (true :: u)) (fun u => z (true :: u))]
      ring

private lemma mulEntry_right_distrib {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x y z : List Bool → R),
      mulEntry (fun u => x u + y u) z w = mulEntry x z w + mulEntry y z w := by
  intro w x y z
  rw [mulEntry_comm, mulEntry_left_distrib, mulEntry_comm _ z x, mulEntry_comm _ z y]

private lemma mulEntry_assoc {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x y z : List Bool → R),
      mulEntry (mulEntry x y) z w = mulEntry x (mulEntry y z) w := by
  intro w
  induction w with
  | nil =>
    intro x y z
    exact mul_assoc (x []) (y []) (z [])
  | cons b w ih =>
    intro x y z
    cases b with
    | false =>
      exact ih _ _ _
    | true =>
      dsimp [mulEntry]
      rw [mulEntry_right_distrib, mulEntry_left_distrib, ih, ih, ih]
      ring

private lemma mulEntry_zero_left {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x : List Bool → R), mulEntry (fun _ => 0) x w = 0 := by
  intro w
  induction w with
  | nil =>
    intro x
    exact zero_mul (x [])
  | cons b w ih =>
    intro x
    cases b with
    | false =>
      exact ih _
    | true =>
      dsimp [mulEntry]
      rw [ih, ih, add_zero]

private lemma oneEntry_mul {R : Type} [CommRing R] :
    ∀ (w : List Bool) (x : List Bool → R), mulEntry oneEntry x w = x w := by
  intro w
  induction w with
  | nil =>
    intro x
    exact one_mul (x [])
  | cons b w ih =>
    intro x
    cases b with
    | false =>
      exact ih (fun u => x (false :: u))
    | true =>
      dsimp [mulEntry, oneEntry]
      rw [mulEntry_zero_left, zero_add]
      exact ih (fun u => x (true :: u))

private def adTreeCommRing (R : Type) [CommRing R] : CommRing (ADTree R) :=
  letI : Add (ADTree R) := ⟨fun x y => ⟨fun w => x.entry w + y.entry w⟩⟩
  letI : Zero (ADTree R) := ⟨⟨fun _ => 0⟩⟩
  letI : Neg (ADTree R) := ⟨fun x => ⟨fun w => -x.entry w⟩⟩
  letI : One (ADTree R) := ⟨⟨oneEntry⟩⟩
  letI : Mul (ADTree R) := ⟨fun x y => ⟨mulEntry x.entry y.entry⟩⟩
  CommRing.ofMinimalAxioms
    (fun a b c => ADTree.ext_entry fun w => add_assoc (a.entry w) (b.entry w) (c.entry w))
    (fun a => ADTree.ext_entry fun w => zero_add (a.entry w))
    (fun a => ADTree.ext_entry fun w => neg_add_cancel (a.entry w))
    (fun a b c => ADTree.ext_entry fun w => mulEntry_assoc w a.entry b.entry c.entry)
    (fun a b => ADTree.ext_entry fun w => mulEntry_comm w a.entry b.entry)
    (fun a => ADTree.ext_entry fun w => oneEntry_mul w a.entry)
    (fun a b c => ADTree.ext_entry fun w => mulEntry_left_distrib w a.entry b.entry c.entry)

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro R _
  refine ⟨treeCoalg R, ⟨treeCoalgIsTerminal R⟩,
    Endofunctor.Coalgebra.Terminal.str_isIso (treeCoalgIsTerminal R),
    adTreeCommRing R, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨rfl, rfl, rfl⟩
  · intro x y
    exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
