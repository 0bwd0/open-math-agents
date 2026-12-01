import OMAStatements.S_mo_191677
import Mathlib
open CategoryTheory Opposite
namespace YonedaCounter
abbrev D := Type
abbrev P := Dᵒᵖ ⥤ Type
def F : P ⥤ D where
  obj X := X.obj (op PUnit) × X.obj (op PEmpty)
  map f := TypeCat.ofHom fun z => (f.app _ z.1, f.app _ z.2)
  map_id _ := rfl
  map_comp _ _ := rfl
def eqv (X : D) : ((PUnit ⟶ X) × (PEmpty ⟶ X)) ≃ X where
  toFun z := z.1 PUnit.unit
  invFun x := (TypeCat.ofHom fun _ => x, TypeCat.ofHom fun e => nomatch e)
  left_inv z := by
    apply Prod.ext <;> apply ConcreteCategory.hom_ext <;> intro t
    · cases t; rfl
    · cases t
  right_inv _ := rfl
def ret : yoneda ⋙ F ≅ 𝟭 D := NatIso.ofComponents (fun X => (eqv X).toIso) (by intros; rfl)
abbrev K : P := (Functor.const _).obj Bool
def detect (a : K ⟶ yoneda.obj Bool) : Bool → Bool := fun b => TypeCat.homEquiv (X := PUnit) (Y := Bool) (a.app (op PUnit) b) PUnit.unit
theorem inject : Function.Injective detect := by
  intro a b h
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro t
  apply ConcreteCategory.hom_ext (C := Type) (X := X.unop) (Y := Bool)
  intro x
  let f : PUnit ⟶ X.unop := TypeCat.ofHom fun _ => x
  have ha := congrArg (fun k : PUnit ⟶ Bool => k PUnit.unit) (a.naturality_apply f.op t)
  have hb := congrArg (fun k : PUnit ⟶ Bool => k PUnit.unit) (b.naturality_apply f.op t)
  exact ha.symm.trans ((congrFun h t).trans hb)
end YonedaCounter
open YonedaCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191677.main) := by
  intro h
  obtain ⟨a⟩ := h D F ⟨ret⟩
  let g : ((Bool × Bool) → Bool) → (Bool → Bool) := fun f => detect (a.homEquiv K Bool (TypeCat.homEquiv.symm f))
  have hg : Function.Injective g := fun _ _ h => TypeCat.homEquiv.symm.injective ((a.homEquiv K Bool).injective (inject h))
  have := Fintype.card_le_of_injective g hg
  norm_num [Fintype.card_fun] at this
