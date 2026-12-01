import Mathlib

/-!
# Reflexive graphs as presheaves
[Source](https://mathoverflow.net/questions/499466)
-/

namespace OMA.S_mo_499466

open CategoryTheory

universe u

inductive ReflObj : Type
  | V : ReflObj
  | E : ReflObj
  deriving DecidableEq

inductive ReflHom : ReflObj → ReflObj → Type
  | idV : ReflHom .V .V
  | s : ReflHom .V .E
  | t : ReflHom .V .E
  | ε : ReflHom .E .V
  | idE : ReflHom .E .E
  | se : ReflHom .E .E
  | te : ReflHom .E .E
  deriving DecidableEq

def reflComp : ∀ {X Y Z : ReflObj}, ReflHom X Y → ReflHom Y Z → ReflHom X Z
  | .V, .V, _, .idV, g => g
  | .V, .E, .V, _, .ε => .idV
  | .V, .E, .E, f, .idE => f
  | .V, .E, .E, _, .se => .s
  | .V, .E, .E, _, .te => .t
  | .E, .V, .V, .ε, .idV => .ε
  | .E, .V, .E, .ε, .s => .se
  | .E, .V, .E, .ε, .t => .te
  | .E, .E, .V, _, .ε => .ε
  | .E, .E, .E, f, .idE => f
  | .E, .E, .E, .idE, g => g
  | .E, .E, .E, _, .se => .se
  | .E, .E, .E, _, .te => .te

instance : SmallCategory ReflObj where
  Hom := ReflHom
  id X := match X with | .V => .idV | .E => .idE
  comp := reflComp
  id_comp := by
    intro X Y f
    cases f <;> rfl
  comp_id := by
    intro X Y f
    cases f <;> rfl
  assoc := by
    intro W X Y Z f g h
    cases f <;> cases g <;> cases h <;> rfl

structure ReflGraph : Type (u + 1) where
  V : Type u
  E : Type u
  src : E → V
  tgt : E → V
  refl : V → E
  src_refl : ∀ v, src (refl v) = v
  tgt_refl : ∀ v, tgt (refl v) = v

structure ReflGraphHom (G H : ReflGraph.{u}) : Type u where
  mapV : G.V → H.V
  mapE : G.E → H.E
  map_src : ∀ e, H.src (mapE e) = mapV (G.src e)
  map_tgt : ∀ e, H.tgt (mapE e) = mapV (G.tgt e)
  map_refl : ∀ v, mapE (G.refl v) = H.refl (mapV v)

instance : Category ReflGraph.{u} where
  Hom := ReflGraphHom
  id G :=
    { mapV := id
      mapE := id
      map_src := fun _ => rfl
      map_tgt := fun _ => rfl
      map_refl := fun _ => rfl }
  comp f g :=
    { mapV := g.mapV ∘ f.mapV
      mapE := g.mapE ∘ f.mapE
      map_src := fun e => by simp [g.map_src, f.map_src]
      map_tgt := fun e => by simp [g.map_tgt, f.map_tgt]
      map_refl := fun v => by simp [f.map_refl, g.map_refl] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem main :
    ((ReflHom.s ≫ ReflHom.ε = 𝟙 ReflObj.V) ∧ (ReflHom.t ≫ ReflHom.ε = 𝟙 ReflObj.V)) ∧
    Nonempty ((ReflObjᵒᵖ ⥤ Type u) ≌ ReflGraph.{u}) ∧
    (∀ {C : Type} [Category C] (V E : C) (s t : V ⟶ E) (ε : E ⟶ V),
      (ε ≫ s = 𝟙 E) → (ε ≫ t = 𝟙 E) →
      ¬ ∃ F : Cᵒᵖ ⥤ Type, Nonempty (F.obj (.op V) ≃ Unit) ∧ Nonempty (F.obj (.op E) ≃ Bool)) := by
  sorry

end OMA.S_mo_499466
