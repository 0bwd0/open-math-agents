import OMAStatements.S_mo_256392
import Mathlib

namespace OMA.W218

open CategoryTheory

universe u

/-- free endomap on a type -/
def freeObj (A : Type u) : Endofunctor.Algebra (𝟭 (Type u)) :=
  ⟨ℕ × A, TypeCat.ofHom (fun (p : ℕ × A) => (p.1 + 1, p.2))⟩

def freeHomEquiv (A : Type u) (X : Endofunctor.Algebra (𝟭 (Type u))) :
    (freeObj A ⟶ X) ≃ (A ⟶ (Endofunctor.Algebra.forget (𝟭 (Type u))).obj X) where
  toFun φ := TypeCat.ofHom (fun a => φ.f (0, a))
  invFun g := ⟨TypeCat.ofHom (fun (p : ℕ × A) => X.str^[p.1] (g p.2)), by
    apply ConcreteCategory.hom_ext
    intro (p : ℕ × A)
    show X.str (X.str^[p.1] (g p.2)) = X.str^[p.1 + 1] (g p.2)
    exact (Function.iterate_succ_apply' _ _ _).symm⟩
  left_inv φ := by
    apply Endofunctor.Algebra.Hom.ext
    apply ConcreteCategory.hom_ext
    intro (p : ℕ × A)
    obtain ⟨n, a⟩ := p
    show X.str^[n] (φ.f (0, a)) = φ.f (n, a)
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have := ConcreteCategory.congr_hom φ.h (show (𝟭 (Type u)).obj (freeObj A).a from (n, a))
      exact this
  right_inv g := rfl

theorem exists_adj : ∃ F : Type u ⥤ Endofunctor.Algebra (𝟭 (Type u)),
    Nonempty (F ⊣ Endofunctor.Algebra.forget (𝟭 (Type u))) :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (G := Endofunctor.Algebra.forget (𝟭 (Type u)))
    (F_obj := freeObj) freeHomEquiv (fun _ _ _ _ _ => rfl)⟩⟩


section
variable (F : Type u ⥤ Endofunctor.Algebra (𝟭 (Type u)))
  (adj : F ⊣ Endofunctor.Algebra.forget (𝟭 (Type u)))

theorem homh {X Y : Endofunctor.Algebra (𝟭 (Type u))} (φ : X ⟶ Y) (x : X.a) :
    φ.f (X.str x) = Y.str (φ.f x) :=
  (ConcreteCategory.congr_hom φ.h x).symm

theorem tri (X : Endofunctor.Algebra (𝟭 (Type u))) (x : X.a) :
    (adj.counit.app X).f (adj.unit.app X.a x) = x :=
  ConcreteCategory.congr_hom (adj.right_triangle_components X) x

theorem unat {A B : Type u} (g : A ⟶ B) (x : A) :
    adj.unit.app B (g x) = (F.map g).f (adj.unit.app A x) :=
  ConcreteCategory.congr_hom (adj.unit.naturality g) x

theorem str_eq (X : Endofunctor.Algebra (𝟭 (Type u))) (x : X.a) :
    X.str x = (adj.counit.app X).f ((F.obj X.a).str (adj.unit.app X.a x)) := by
  have h1 := tri F adj X x
  have h2 := homh (adj.counit.app X) (adj.unit.app X.a x)
  exact (congrArg (fun y => X.str y) h1).symm.trans h2.symm

theorem full_cmp : (Monad.comparison adj).Full where
  map_surjective {X Y} g := by
    let gf : X.a ⟶ Y.a := g.f
    have e2 : ∀ t : (F.obj X.a).a,
        gf ((adj.counit.app X).f t) = (adj.counit.app Y).f ((F.map gf).f t) :=
      fun t => (ConcreteCategory.congr_hom g.h t).symm
    refine ⟨⟨gf, ?_⟩, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro x
      show Y.str (gf x) = gf (X.str x)
      have e3 := homh (F.map gf) (adj.unit.app X.a x)
      have e4 := unat F adj gf x
      calc Y.str (gf x) = (adj.counit.app Y).f ((F.obj Y.a).str (adj.unit.app Y.a (gf x))) :=
            str_eq F adj Y (gf x)
        _ = (adj.counit.app Y).f ((F.obj Y.a).str ((F.map gf).f (adj.unit.app X.a x))) := by
            rw [e4]
        _ = (adj.counit.app Y).f ((F.map gf).f ((F.obj X.a).str (adj.unit.app X.a x))) := by
            rw [e3]
        _ = gf ((adj.counit.app X).f ((F.obj X.a).str (adj.unit.app X.a x))) := (e2 _).symm
        _ = gf (X.str x) := by rw [← str_eq F adj X x]
    · rfl

theorem inj_cmp : Function.Injective (Monad.comparison adj).obj := by
  intro X Y h
  obtain ⟨A, f⟩ := X
  obtain ⟨B, g⟩ := Y
  have hA : A = B := congrArg Monad.Algebra.A h
  subst hA
  have ha : HEq ((Monad.comparison adj).obj ⟨A, f⟩).a ((Monad.comparison adj).obj ⟨A, g⟩).a :=
    congr_arg_heq Monad.Algebra.a h
  have ha' : (adj.counit.app ⟨A, f⟩).f = (adj.counit.app ⟨A, g⟩).f := eq_of_heq ha
  have hfg : f = g := by
    apply ConcreteCategory.hom_ext
    intro x
    have e1 := str_eq F adj ⟨A, f⟩ x
    have e2 := str_eq F adj ⟨A, g⟩ x
    exact e1.trans ((congrArg (fun k => k ((F.obj A).str (adj.unit.app A x))) ha').trans e2.symm)
  rw [hfg]

theorem surj_cmp : Function.Surjective (Monad.comparison adj).obj := by
  intro M
  obtain ⟨A, α, hunit, hassoc⟩ := M
  let X : Endofunctor.Algebra (𝟭 (Type u)) :=
    ⟨A, TypeCat.ofHom (fun a => α ((F.obj A).str (adj.unit.app A a)))⟩
  refine ⟨X, ?_⟩
  have hu : ∀ a : A, α (adj.unit.app A a) = a := fun a => ConcreteCategory.congr_hom hunit a
  have has : ∀ z : (F.obj (F.obj A).a).a,
      α ((adj.counit.app (F.obj A)).f z) = α ((F.map α).f z) :=
    fun z => ConcreteCategory.congr_hom hassoc z
  let αf : (F.obj A).a ⟶ X.a := α
  have hφ : (𝟭 (Type u)).map αf ≫ X.str = (F.obj A).str ≫ αf := by
    apply ConcreteCategory.hom_ext
    intro t
    show α ((F.obj A).str (adj.unit.app A (α t))) = α ((F.obj A).str t)
    have e1 := unat F adj α t
    have e2 := homh (F.map αf) (adj.unit.app (F.obj A).a t)
    have e3 := homh (adj.counit.app (F.obj A)) (adj.unit.app (F.obj A).a t)
    have e4 := tri F adj (F.obj A) t
    calc α ((F.obj A).str (adj.unit.app A (α t)))
        = α ((F.obj A).str ((F.map αf).f (adj.unit.app (F.obj A).a t))) :=
          congrArg (fun y => α ((F.obj A).str y)) e1
      _ = α ((F.map αf).f ((F.obj (F.obj A).a).str (adj.unit.app (F.obj A).a t))) :=
          congrArg (fun y => α y) e2.symm
      _ = α ((adj.counit.app (F.obj A)).f ((F.obj (F.obj A).a).str (adj.unit.app (F.obj A).a t))) :=
          (has _).symm
      _ = α ((F.obj A).str ((adj.counit.app (F.obj A)).f (adj.unit.app (F.obj A).a t))) :=
          congrArg (fun y => α y) e3
      _ = α ((F.obj A).str t) := congrArg (fun y => α ((F.obj A).str y)) e4
  let φ : F.obj A ⟶ X := ⟨αf, hφ⟩
  let ψ : F.obj A ⟶ X := adj.counit.app X
  have key : ψ = φ := by
    apply (adj.homEquiv A X).injective
    have k1 := adj.homEquiv_unit A X ψ
    have k2 := adj.homEquiv_unit A X φ
    rw [k1, k2]
    apply ConcreteCategory.hom_ext
    intro a
    exact (tri F adj X a).trans (hu a).symm
  have key' : (adj.counit.app X).f = α := congrArg Endofunctor.Algebra.Hom.f key
  show Monad.Algebra.mk _ _ _ _ = Monad.Algebra.mk _ _ _ _
  congr

end

end OMA.W218

theorem OMA.solution : type_of% @OMA.S_mo_256392.main := by
  refine ⟨OMA.W218.exists_adj, ?_⟩
  intro F adj
  exact ⟨⟨OMA.W218.inj_cmp F adj, OMA.W218.surj_cmp F adj⟩, OMA.W218.full_cmp F adj,
    inferInstance⟩
