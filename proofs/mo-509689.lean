import OMAStatements.S_mo_509689
import Mathlib

namespace OMA.Counter509689
open CategoryTheory Opposite OMA.S_mo_509689
universe u
inductive Ob : Type (u+1)
| apex
| leaf (j : Type u)

private def H : Ob.{u} → Ob.{u} → Type u
| .apex, .apex => ULift Bool
| .apex, .leaf _ => PEmpty
| .leaf _, .apex => PUnit
| .leaf i, .leaf j => ULift (PLift (i = j))

private def ident : (a : Ob) → H a a
| .apex => ⟨false⟩
| .leaf _ => ⟨⟨rfl⟩⟩

private def cmp : {a b c : Ob} → H a b → H b c → H a c
| .apex, .apex, .apex, f, g => ⟨f.down ^^ g.down⟩
| .apex, .apex, .leaf _, _, g => nomatch g
| .apex, .leaf _, _, f, _ => nomatch f
| .leaf _, .apex, .apex, _, _ => ⟨⟩
| .leaf _, .apex, .leaf _, _, g => nomatch g
| .leaf _, .leaf _, .apex, _, _ => ⟨⟩
| .leaf _, .leaf _, .leaf _, f, g => ⟨⟨f.down.down.trans g.down.down⟩⟩

private instance : Category.{u} Ob.{u} where
  Hom := H
  id := ident
  comp := cmp
  id_comp := by rintro (_|i) (_|j) f <;> cases f <;> simp [cmp, ident] <;> rfl
  comp_id := by rintro (_|i) (_|j) f <;> cases f <;> simp [cmp, ident] <;> rfl
  assoc := by
    rintro (_|i) (_|j) (_|k) (_|l) f g h <;> cases f <;> cases g <;> cases h <;> simp [cmp, Bool.xor_assoc] <;> rfl

private def ar (b : Bool) : Ob.apex.{u} ⟶ Ob.apex := ULift.up b

private theorem pettyY (a : Ob.{u}) : Petty (yoneda.obj a) := by
  refine ⟨PUnit, fun _ => a, fun _ => 𝟙 a, ?_⟩
  intro b y
  exact ⟨PUnit.unit, y, Category.comp_id y⟩

private def idx : Ob.{u} → Type u
| .apex => ULift Bool
| .leaf j => j

private theorem index_eq (j : Type u) (a : Ob.{u}) (x : a ⟶ Ob.apex) (f : Ob.leaf j ⟶ a)
    (h : x ≫ ar false = x ≫ ar true) : idx a = j := by
  cases a with
  | leaf k => exact f.down.down.symm
  | apex =>
    change ULift.up (x.down ^^ false) = ULift.up (x.down ^^ true) at h
    cases x.down <;> simp_all

theorem bad : ¬ Lucid (yoneda.obj Ob.apex.{u}) := by
  intro hl
  obtain ⟨I, a, x, he, hc⟩ := hl.2 _ (pettyY Ob.apex) (yoneda.map (ar false)) (yoneda.map (ar true))
  have sur : Function.Surjective (fun i => idx (a i)) := by
    intro j
    let y : Ob.leaf j ⟶ Ob.apex := PUnit.unit
    obtain ⟨i, f, _⟩ := hc (.leaf j) y rfl
    exact ⟨i, index_eq j (a i) (x i) f (he i)⟩
  exact not_small_type.{u,u} (small_of_surjective sur)
end OMA.Counter509689

theorem OMA.solution : type_of% @OMA.S_mo_509689.main := by
  exact ⟨Counter509689.Ob, inferInstance, Counter509689.Ob.apex, Counter509689.bad⟩
