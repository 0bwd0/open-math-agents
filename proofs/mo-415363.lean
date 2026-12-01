import OMAStatements.S_mo_415363
import Mathlib
open CategoryTheory OMA.S_mo_415363
universe u
private abbrev Obj := Option (Type u)
private def carrier : Obj.{u} → Type u
  | none => PUnit
  | some A => A
private def Hom' (A : Obj.{u}) : Obj.{u} → Type u
  | none => carrier A
  | some B => B → carrier A
private def act (A B : Obj.{u}) : Hom' A B ≃ (carrier B → carrier A) := by
  cases B with
  | none => exact ⟨fun a _ => a, fun f => f PUnit.unit, fun _ => rfl, fun _ => funext (fun ⟨⟩ => rfl)⟩
  | some B => exact Equiv.refl _
private instance catObj : Category.{u} Obj.{u} where
  Hom := Hom'
  id A := (act A A).symm id
  comp {A B D} f g := (act A D).symm ((act A B f) ∘ (act B D g))
  id_comp := by intros; simp
  comp_id := by intros; simp
  assoc := by intros; simp only [Equiv.apply_symm_apply]; rfl

private theorem crit {C : Type*} [Category* C] (X : C)
      (hs : ∀ S : Type _, ∃ Y : C, S = (Y ⟶ X))
      (hb : ∀ A B : C, Function.Bijective (fun (f : A ⟶ B) (t : B ⟶ X) => f ≫ t)) : RepFibration X := by
    intro A S p
    obtain ⟨Y, e⟩ := hs S
    subst S
    obtain ⟨f, hf⟩ := (hb A Y).2 p
    refine ⟨Y, rfl, f, congrFun hf, ?_⟩
    intro Z g q hq
    obtain ⟨w, hw⟩ := (hb Y Z).2 q
    refine ⟨w, ⟨(hb A Z).1 (funext (fun t => ?_)), congrFun hw⟩, ?_⟩
    · simpa [Category.assoc, congrFun hw t] using hq t
    · intro w' hw'
      exact (hb Y Z).1 ((funext hw'.2).trans hw.symm)

theorem OMA.solution : type_of% @OMA.S_mo_415363.main := by
  constructor
  · intro C inst X hs hb
    exact crit X hs hb
  · refine ⟨Obj, catObj, none, ?_⟩
    apply crit
    · intro S
      exact ⟨some S, rfl⟩
    · intro A B
      change Function.Bijective (fun (f : Hom' A B) (t : carrier B) => (act A none).symm ((act A B f) ∘ (act B none t)))
      exact (act A B).bijective
