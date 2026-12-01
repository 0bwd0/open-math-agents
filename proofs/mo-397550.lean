import OMAStatements.S_mo_397550
import Mathlib

open OMA.S_mo_397550
universe u

private lemma inj_of_good {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (good : Good f) : Function.Injective f := by
  intro x z hxz
  have h : Lifts f PUnit.{u+1} := by
    intro a y ha
    exact ⟨a PUnit.unit, ha _, fun t => congrArg a (Subsingleton.elim _ _)⟩
  let a : C(PUnit.{u+1} ⊕ PUnit.{u+1}, X) :=
    ⟨Sum.elim (fun _ => x) (fun _ => z), continuous_const.sumElim continuous_const⟩
  obtain ⟨w, _, hw⟩ := good _ _ h h a (f z) (by
    intro t
    cases t with
    | inl t => exact hxz
    | inr t => rfl)
  exact (hw (Sum.inl PUnit.unit)).trans (hw (Sum.inr PUnit.unit)).symm

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  refine ⟨inj_of_good f, ?_⟩
  intro hf C D _ _ hC _ a y ha
  obtain ⟨x, hx, _⟩ := hC (a.comp ⟨Sum.inl, continuous_inl⟩) y (fun t => ha (.inl t))
  exact ⟨x, hx, fun t => hf ((ha t).trans hx.symm)⟩
