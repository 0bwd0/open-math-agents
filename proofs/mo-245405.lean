import OMAStatements.S_mo_245405
import Mathlib

open OMA.S_mo_245405 CategoryTheory

private theorem mapDeal {A B : Type _} (f : A → B) (p : List Bool) (xs ys : List A) :
    (deal p xs ys).map f = deal p (xs.map f) (ys.map f) := by
  induction p generalizing xs ys with
  | nil => simp [deal]
  | cons b p ih => cases xs <;> cases ys <;> cases b <;> simp [deal, ih]

private theorem mapRows {A B : Type _} (f : A → B) (p : ℕ → List Bool) (i : ℕ) (xs : List (List A)) :
    (dealRows p i xs).map f = dealRows p i (xs.map (List.map f)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [dealRows, mapDeal, ih]

theorem OMA.solution : type_of% @OMA.S_mo_245405.main := by
  constructor
  · refine ⟨{ app := fun A => ↾(@shuffles A), naturality := ?_ }, fun _ _ => rfl⟩
    intro A B f
    ext xss
    apply Set.ext
    intro ys
    change (∃ p, dealRows p 0 (xss.map (List.map f)) = ys) ↔ ∃ z, (∃ p, dealRows p 0 xss = z) ∧ z.map f = ys
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, mapRows f p 0 xss⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, (mapRows f p 0 xss).symm⟩
  · rintro ⟨μ, h⟩
    let a : ULift Bool := ⟨false⟩
    let b : ULift Bool := ⟨true⟩
    let rows := [[a], [b]]
    have ha : [a,b] ∈ shuffles rows := ⟨fun _ => [], rfl⟩
    have hb : [b,a] ∈ shuffles rows := ⟨fun _ => [false], rfl⟩
    rw [h] at ha hb
    have eq := ha.trans hb.symm
    simpa [a,b] using eq
