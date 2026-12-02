import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Universal abstract σ-algebras on σ-frames

Source: https://mathoverflow.net/questions/226372

An abstract σ-algebra is a Boolean algebra equipped with countable (ℕ-indexed) joins.
A σ-frame is a bounded lattice equipped with countable joins such that finite meets distribute
over countable joins: `(⨆ n, f n) ⊓ x = ⨆ n, (f n ⊓ x)`.

Every abstract σ-algebra is canonically a σ-frame, giving a forgetful functor
`forgetFunctor : SigmaAlgebraCat ⥤ SigmaFrameCat`. We state that this forgetful functor admits
a left adjoint `F : SigmaFrameCat ⥤ SigmaAlgebraCat` whose values `F.obj L` are generated as
abstract σ-algebras by the image of the unit `L → U(F(L))`.
-/

namespace OMA.S_mo_226372

open CategoryTheory

universe u

/-- A σ-frame: a bounded lattice with ℕ-indexed joins distributing over binary meets. -/
class SigmaFrame (α : Type u) extends Lattice α, BoundedOrder α where
  csup : (ℕ → α) → α
  le_csup : ∀ (f : ℕ → α) (n : ℕ), f n ≤ csup f
  csup_le : ∀ (f : ℕ → α) (b : α), (∀ n, f n ≤ b) → csup f ≤ b
  csup_inf_eq : ∀ (f : ℕ → α) (x : α), csup f ⊓ x = csup (fun n => f n ⊓ x)

/-- An abstract σ-algebra: a Boolean algebra with ℕ-indexed joins. -/
class SigmaAlgebra (α : Type u) extends BooleanAlgebra α where
  csup : (ℕ → α) → α
  le_csup : ∀ (f : ℕ → α) (n : ℕ), f n ≤ csup f
  csup_le : ∀ (f : ℕ → α) (b : α), (∀ n, f n ≤ b) → csup f ≤ b

/-- Every abstract σ-algebra is a σ-frame. -/
instance SigmaAlgebra.toSigmaFrame (α : Type u) [SigmaAlgebra α] : SigmaFrame α where
  csup := SigmaAlgebra.csup
  le_csup := SigmaAlgebra.le_csup
  csup_le := SigmaAlgebra.csup_le
  csup_inf_eq f x := by
    apply le_antisymm
    · have hle : SigmaAlgebra.csup f ≤ xᶜ ⊔ SigmaAlgebra.csup (fun n => f n ⊓ x) := by
        apply SigmaAlgebra.csup_le
        intro n
        calc
          f n = f n ⊓ (xᶜ ⊔ x) := by rw [compl_sup_eq_top, inf_top_eq]
          _ = (f n ⊓ xᶜ) ⊔ (f n ⊓ x) := inf_sup_left _ _ _
          _ ≤ xᶜ ⊔ SigmaAlgebra.csup (fun k => f k ⊓ x) :=
            sup_le_sup inf_le_right (SigmaAlgebra.le_csup (fun k => f k ⊓ x) n)
      calc
        SigmaAlgebra.csup f ⊓ x ≤ (xᶜ ⊔ SigmaAlgebra.csup (fun n => f n ⊓ x)) ⊓ x :=
          inf_le_inf_right x hle
        _ = (xᶜ ⊓ x) ⊔ (SigmaAlgebra.csup (fun n => f n ⊓ x) ⊓ x) := inf_sup_right _ _ _
        _ = SigmaAlgebra.csup (fun n => f n ⊓ x) ⊓ x := by rw [compl_inf_eq_bot, bot_sup_eq]
        _ ≤ SigmaAlgebra.csup (fun n => f n ⊓ x) := inf_le_left
    · apply SigmaAlgebra.csup_le
      intro n
      exact inf_le_inf_right x (SigmaAlgebra.le_csup f n)

/-- Morphism of σ-frames preserving bounds, binary meets and joins, and countable joins. -/
structure SigmaFrameHom (α β : Type u) [SigmaFrame α] [SigmaFrame β] where
  toFun : α → β
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sup' : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_csup' : ∀ f : ℕ → α, toFun (SigmaFrame.csup f) = SigmaFrame.csup (fun n => toFun (f n))

/-- Morphism of abstract σ-algebras preserving Boolean operations and countable joins. -/
structure SigmaAlgebraHom (α β : Type u) [SigmaAlgebra α] [SigmaAlgebra β] where
  toFun : α → β
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sup' : ∀ a b, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_compl' : ∀ a, toFun aᶜ = (toFun a)ᶜ
  map_csup' : ∀ f : ℕ → α, toFun (SigmaAlgebra.csup f) = SigmaAlgebra.csup (fun n => toFun (f n))

/-- The category of σ-frames in universe `u`. -/
structure SigmaFrameCat where
  carrier : Type u
  [str : SigmaFrame carrier]

instance (X : SigmaFrameCat.{u}) : SigmaFrame X.carrier := X.str

instance : Category.{u} SigmaFrameCat.{u} where
  Hom X Y := SigmaFrameHom X.carrier Y.carrier
  id X :=
    { toFun := id
      map_bot' := Eq.refl _
      map_top' := Eq.refl _
      map_inf' := fun _ _ => Eq.refl _
      map_sup' := fun _ _ => Eq.refl _
      map_csup' := fun _ => Eq.refl _ }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_bot' := by simp [f.map_bot', g.map_bot']
      map_top' := by simp [f.map_top', g.map_top']
      map_inf' := fun a b => by simp [f.map_inf', g.map_inf']
      map_sup' := fun a b => by simp [f.map_sup', g.map_sup']
      map_csup' := fun s => by simp [f.map_csup', g.map_csup'] }
  id_comp f := by cases f; exact Eq.refl _
  comp_id f := by cases f; exact Eq.refl _
  assoc f g h := by cases f; cases g; cases h; exact Eq.refl _

/-- The category of abstract σ-algebras in universe `u`. -/
structure SigmaAlgebraCat where
  carrier : Type u
  [str : SigmaAlgebra carrier]

instance (X : SigmaAlgebraCat.{u}) : SigmaAlgebra X.carrier := X.str

instance : Category.{u} SigmaAlgebraCat.{u} where
  Hom X Y := SigmaAlgebraHom X.carrier Y.carrier
  id X :=
    { toFun := id
      map_bot' := Eq.refl _
      map_top' := Eq.refl _
      map_inf' := fun _ _ => Eq.refl _
      map_sup' := fun _ _ => Eq.refl _
      map_compl' := fun _ => Eq.refl _
      map_csup' := fun _ => Eq.refl _ }
  comp f g :=
    { toFun := g.toFun ∘ f.toFun
      map_bot' := by simp [f.map_bot', g.map_bot']
      map_top' := by simp [f.map_top', g.map_top']
      map_inf' := fun a b => by simp [f.map_inf', g.map_inf']
      map_sup' := fun a b => by simp [f.map_sup', g.map_sup']
      map_compl' := fun a => by simp [f.map_compl', g.map_compl']
      map_csup' := fun s => by simp [f.map_csup', g.map_csup'] }
  id_comp f := by cases f; exact Eq.refl _
  comp_id f := by cases f; exact Eq.refl _
  assoc f g h := by cases f; cases g; cases h; exact Eq.refl _

/-- The forgetful functor from abstract σ-algebras to σ-frames. -/
def forgetFunctor : SigmaAlgebraCat.{u} ⥤ SigmaFrameCat.{u} where
  obj B := @SigmaFrameCat.mk B.carrier (SigmaAlgebra.toSigmaFrame B.carrier)
  map {A B} f :=
    @SigmaFrameHom.mk A.carrier B.carrier (SigmaAlgebra.toSigmaFrame A.carrier)
      (SigmaAlgebra.toSigmaFrame B.carrier)
      f.toFun f.map_bot' f.map_top' f.map_inf' f.map_sup' f.map_csup'
  map_id _ := Eq.refl _
  map_comp _ _ := Eq.refl _

/-- The forgetful functor `forgetFunctor : SigmaAlgebraCat ⥤ SigmaFrameCat` admits a left adjoint
`F`, and for every σ-frame `L`, the universal abstract σ-algebra `F.obj L` is generated as a
σ-algebra by the image of the adjunction unit `L → forgetFunctor(F(L))`. -/
theorem main :
    ∃ (F : SigmaFrameCat.{u} ⥤ SigmaAlgebraCat.{u}) (adj : F ⊣ forgetFunctor.{u}),
      ∀ (L : SigmaFrameCat.{u}) (S : Set (F.obj L).carrier),
        (∀ x : L.carrier, (adj.unit.app L).toFun x ∈ S) →
        (⊥ ∈ S) →
        (⊤ ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) →
        (∀ a ∈ S, aᶜ ∈ S) →
        (∀ f : ℕ → (F.obj L).carrier, (∀ n, f n ∈ S) → SigmaAlgebra.csup f ∈ S) →
        ∀ z : (F.obj L).carrier, z ∈ S := by
  sorry

end OMA.S_mo_226372
