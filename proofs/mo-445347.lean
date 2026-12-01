import OMAStatements.S_mo_445347
import Mathlib

open OMA.S_mo_445347

private theorem flip_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_445347.main := by
  intro D _ r s hr _ conn _ base
  constructor
  · rintro ⟨c, hf, he⟩
    have edge {x y : D} (h : Move r s x y) : c y = !(c x) := by
      rcases h with h | h <;> subst y
      · exact flip_of_ne (he x)
      · have hh := hf (r x)
        rw [hr x] at hh
        exact hh.trans (flip_of_ne (he x))
    have inv {u v : D × Bool} (h : Relation.EqvGen (LiftMove r s) u v) :
        (c u.1 = u.2 ↔ c v.1 = v.2) := by
      induction h with
      | rel a b h => rw [edge h.1, h.2]; simp
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ij => exact ih.trans ij
    intro path
    have h : c base = false ↔ c base = true := inv path
    cases hb : c base <;> simp_all
  · intro sep
    let R (d : D) (b : Bool) := Relation.EqvGen (LiftMove r s) (base, false) (d,b)
    have along {x y : D} (e : Move r s x y) (b : Bool) : R x b ↔ R y (!b) := by
      have step : Relation.EqvGen (LiftMove r s) (x,b) (y,!b) := .rel _ _ ⟨e,rfl⟩
      exact ⟨fun h => .trans _ _ _ h step, fun h => .trans _ _ _ h (.symm _ _ step)⟩
    let P (x : D) := R x false ↔ ¬ R x true
    have transport {x y : D} (h : Relation.EqvGen (Move r s) x y) : P x ↔ P y := by
      induction h with
      | rel a b e =>
        have z : R a false ↔ R b true := along e false
        have o : R a true ↔ R b false := along e true
        dsimp only [P]
        tauto
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ij => exact ih.trans ij
    have pb : P base := ⟨fun _ => sep, fun _ => .refl _⟩
    have unique (x : D) : P x := (transport (conn base x)).mp pb
    classical
    let c (x : D) : Bool := decide (R x true)
    have alt {x y : D} (e : Move r s x y) : c y = !(c x) := by
      have a : R x false ↔ R y true := along e false
      have h : R y true ↔ ¬ R x true := a.symm.trans (unique x)
      simp [c, h]
    refine ⟨c, fun x => ?_, fun x => ?_⟩
    · rw [alt (x := r x) (y := s (r x)) (Or.inr rfl), alt (x := x) (y := r x) (Or.inl rfl), Bool.not_not]
    · rw [alt (x := x) (y := r x) (Or.inl rfl)]
      cases c x <;> decide
