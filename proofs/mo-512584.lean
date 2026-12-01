import OMAStatements.S_mo_512584
import Mathlib
open CategoryTheory OMA.S_mo_512584
namespace Counter512584
structure P where
  side : Bool
  ht : ℕ
instance : Preorder P where
  le x y := x.side = y.side ∧ x.ht ≤ y.ht
  le_refl x := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
def act (a : Bool) (x : P) : P := ⟨x.side, x.ht + (if a && x.side then 1 else 0)⟩
def F : Bool × P ⥤ P where
  obj p := act p.1 p.2
  map {p q} f := homOfLE (by
    have ha := leOfHom f.1
    have hx := leOfHom f.2
    obtain ⟨hs, hh⟩ := hx
    refine ⟨hs, Nat.add_le_add hh ?_⟩
    rw [hs]
    cases hp : p.1 <;> cases hq : q.1 <;> cases q.2.side <;> simp_all
    cases ha rfl)
def root : P := ⟨false,0⟩
def G : Bool ⥤ P := (Functor.const Bool).obj root
def s : liftObj F G ⟶ G where
  app a := homOfLE (by change (act a root).side = root.side ∧ (act a root).ht ≤ root.ht; simp [act, root])
theorem gi : GlobalInitial F G s := by
  intro H t
  have ht := (leOfHom (t.app true)).2
  change (H.obj true).ht + (if true && (H.obj true).side then 1 else 0) ≤ (H.obj true).ht at ht
  have hb : (H.obj true).side = false := by cases he : (H.obj true).side <;> simp_all
  have h (a : Bool) : root ≤ H.obj a := by
    have e := (leOfHom (H.map (homOfLE (Bool.le_true a)))).1
    exact ⟨(e.trans hb).symm, Nat.zero_le _⟩
  refine ⟨{ app := fun a => homOfLE (h a) }, fun _ => Subsingleton.elim _ _, fun y _ => ?_⟩
  ext
  apply Subsingleton.elim
end Counter512584
open Counter512584
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro h
  let y : P := ⟨true,0⟩
  have b : F.obj (false,y) ⟶ y := homOfLE (by exact ⟨rfl, Nat.le_refl _⟩)
  obtain ⟨f, _, _⟩ := h Bool P F G s gi false y b
  have e : false = true := (leOfHom f).1
  contradiction
