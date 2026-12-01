import OMAStatements.S_mo_350307
import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace Counter350307
abbrev Ab0 := AddCommGrpCat.{0}
def pairs (X : Ab0) : AddSubgroup (X × X) where
  carrier := {p | p.1 + p.1 = p.2 + p.2}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h k
    change a+a=b+b at h; change c+c=d+d at k
    change (a+c)+(a+c)=(b+d)+(b+d)
    calc _ = (a+a)+(c+c) := by abel
         _ = (b+b)+(d+d) := by rw [h,k]
         _ = _ := by abel
  neg_mem' := by rintro ⟨a,b⟩ h; change a+a=b+b at h; change -a + -a = -b + -b; simpa only [neg_add] using congrArg Neg.neg h
abbrev P (X : Ab0) := AddCommGrpCat.of (pairs X)
def ff {X Y : Ab0} (f : X ⟶ Y) : P X ⟶ P Y := AddCommGrpCat.ofHom {
  toFun := fun p => ⟨(f p.val.1, f p.val.2), by
    change f p.val.1 + f p.val.1 = f p.val.2 + f p.val.2
    simpa only [map_add] using congrArg (ConcreteCategory.hom f) p.property⟩
  map_zero' := by ext <;> simp
  map_add' := by intro a b; apply Subtype.ext; apply Prod.ext <;> apply map_add }
def F : Ab0 ⥤ Ab0 where
  obj := P
  map := ff
  map_id := by intro X; ext x <;> rfl
  map_comp := by intros; ext x <;> rfl
def diagP (X : Ab0) : X ⟶ P X := AddCommGrpCat.ofHom {
  toFun := fun x => ⟨(x,x),rfl⟩
  map_zero' := rfl
  map_add' := by intros; rfl }
def joinP (X : Ab0) : P (P X) ⟶ P X := AddCommGrpCat.ofHom {
  toFun := fun q => ⟨(q.val.1.val.1,q.val.2.val.2), by
    have h : q.val.1 + q.val.1 = q.val.2 + q.val.2 := q.property
    exact (congrArg (fun z : P X => z.val.1) h).trans q.val.2.property⟩
  map_zero' := rfl
  map_add' := by intros; rfl }
def T : CategoryTheory.Monad Ab0 where
  toFunctor := F
  η := { app := diagP, naturality := by intros; ext x <;> rfl }
  μ := { app := joinP, naturality := by intros; ext x <;> rfl }
  assoc := by intros; ext x <;> rfl
  left_unit := by intros; ext x <;> rfl
  right_unit := by intros; ext x <;> rfl
abbrev A := AddCommGrpCat.of (ZMod 4)
def twice : ZMod 4 →+ ZMod 4 := AddMonoidHom.id _ + AddMonoidHom.id _
def dbl : A ⟶ A := AddCommGrpCat.ofHom twice
def firstD : P A ⟶ A := AddCommGrpCat.ofHom (twice.comp ((AddMonoidHom.fst _ _).comp (pairs A).subtype))
end Counter350307
open Counter350307
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350307.main) := by
  intro claim
  have hm (X : Ab0) : Mono (T.η.app X) := ConcreteCategory.mono_of_injective _ (fun a b h => congrArg (fun z : P X => z.val.1) h)
  have hp : T.toFunctor.PreservesMonomorphisms := by
    constructor; intro X Y f hf; apply ConcreteCategory.mono_of_injective; intro a b h
    apply Subtype.ext; apply Prod.ext <;> apply (AddCommGrpCat.mono_iff_injective f).mp hf
    · exact congrArg (fun z : P Y => z.val.1) h
    · exact congrArg (fun z : P Y => z.val.2) h
  have hr : T.toFunctor.ReflectsMonomorphisms := by
    constructor; intro X Y f hf; apply ConcreteCategory.mono_of_injective; intro a b h
    have hi := (AddCommGrpCat.mono_iff_injective _).mp hf
    exact congrArg (fun z : P X => z.val.1) (hi (show T.map f (diagP X a) = T.map f (diagP X b) from congrArg (diagP Y) h))
  have hc : T.map dbl = firstD ≫ T.η.app A := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; apply Subtype.ext; exact Prod.ext rfl x.property.symm
  obtain ⟨D,i,p,hD,fac⟩ := claim Ab0 T hm hp hr A A dbl ⟨firstD,hc⟩
  have noTwo (x : D) (hx : x+x=0) : x=0 := by
    let z : P D := ⟨(x,0), by change x+x=0+0; simpa using hx⟩
    obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso (T.η.app D)).2 z
    exact (congrArg (fun w : P D => w.val.1) ha).symm.trans (congrArg (fun w : P D => w.val.2) ha)
  have h2 : i (2 : ZMod 4) = 0 := noTwo _ (by rw [← map_add]; change i (0 : ZMod 4) = 0; exact map_zero i.hom)
  have h1 : i (1 : ZMod 4) = 0 := noTwo _ (by rw [← map_add]; exact h2)
  have bad := congrArg (fun k : A ⟶ A => k (1 : ZMod 4)) fac
  change (2 : ZMod 4) = p (i (1 : ZMod 4)) at bad
  rw [h1,map_zero] at bad
  revert bad; decide
