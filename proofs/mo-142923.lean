import OMAStatements.S_mo_142923
import Mathlib
open CategoryTheory Limits
namespace OMA.Counter
abbrev C := Under (PUnit : Type)
abbrev pt (X : C) : X.right := X.hom PUnit.unit
abbrev app {X Y : C} (f : X ⟶ Y) (x : X.right) : Y.right := f.right x
lemma atPt {X Y : C} (f : X ⟶ Y) : app f (pt X) = pt Y := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
def map {X Y : C} (g : X.right → Y.right) (h : g (pt X) = pt Y) : X ⟶ Y := Under.homMk (↾g) (by apply ConcreteCategory.hom_ext; intro x; cases x; exact h)
lemma extm {X Y : C} {f g : X ⟶ Y} (h : ∀ x, app f x = app g x) : f = g := Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ h)
abbrev obj (A : Type) (a : A) : C := Under.mk (Y := A) (↾fun _ => a)
instance : HasZeroObject C := ⟨obj PUnit PUnit.unit, ⟨fun Y => ⟨⟨⟨map (fun _ => pt Y) rfl⟩, fun f => extm fun x => by cases x; exact atPt f⟩⟩, fun Y => ⟨⟨⟨map (fun _ => PUnit.unit) rfl⟩, fun _ => extm fun _ => @Subsingleton.elim PUnit _ _ _⟩⟩⟩⟩
instance : HasZeroMorphisms C where
  zero X Y := ⟨map (fun _ => pt Y) rfl⟩
  comp_zero _ _ := extm fun _ => rfl
  zero_comp := by intro X Y Z f; exact extm fun _ => atPt f
lemma inj {X Y : C} (f : X ⟶ Y) [hf : Mono f] : Function.Injective (app f) := (mono_iff_injective _).mp ((Under.mono_iff_mono_right f).mp hf)
noncomputable def rng {X : C} (S : Subobject X) : Set X.right := Set.range (app S.arrow)
lemma leR {X : C} (S T : Subobject X) (h : rng S ⊆ rng T) : S ≤ T := by
  classical
  have ex (x : (Subobject.underlying.obj S).right) : ∃ y, app T.arrow y = app S.arrow x := h ⟨x,rfl⟩
  let g := fun x => (ex x).choose
  have eqn x : app T.arrow (g x) = app S.arrow x := (ex x).choose_spec
  exact Subobject.le_of_comm (map g (by apply inj T.arrow; rw [eqn, atPt, atPt])) (extm eqn)
instance : WellPowered.{0} C := ⟨fun X => small_of_injective (f := @rng X) (fun S T e => le_antisymm (leR S T e.le) (leR T S e.ge))⟩
abbrev X := obj ℕ 0
abbrev Y := obj Bool false
def d (n : ℕ) : Bool := decide (n ≠ 0)
def f : X ⟶ Y := map d rfl
end OMA.Counter
open OMA.Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  have hk : kernel.ι f = 0 := by
    apply extm
    intro x
    let n : ℕ := app (kernel.ι f) x
    have e := congrArg (fun g : kernel f ⟶ Y => app g x) (kernel.condition f)
    change d n = false at e
    change n = 0
    simpa [d] using e
  have := cokernel.π_of_zero hk
  have := h C f
  have hf : Mono f := by
    rw [← cokernel.π_desc (kernel.ι f) f (kernel.condition f)]
    infer_instance
  have hi : Function.Injective d := inj f
  have bad := hi (a₁ := 1) (a₂ := 2) rfl
  norm_num at bad
