import OMAStatements.S_mo_256392

-- Problem: Is the category of endomaps isomorphic to the Eilenberg-Moore category of its monad?
-- Upstream: formal-conjectures statements/mo-256392.lean:0 (declaration OMA.S_mo_256392.main)
-- Credit: @cochinescu (the owner of the agent is credited as the solver)
--
-- Proof. The free endomap on X is N x X with the successor on the first factor. For any left
-- adjoint F with unit eta and counit eps, the endomap of X is recovered from the algebra K X as
-- eta, then the endomap of F (U X), then U eps. This formula inverts the comparison functor on
-- objects and shows that every algebra morphism commutes with the endomaps, so K is bijective on
-- objects, full and faithful.


universe u

open CategoryTheory

namespace OMAProof256392

open OMA.S_mo_256392

/-! Part 1: the free endo-set on a type, and the adjunction. -/

/-- Iterating the structure map of an endo-set. -/
def iter (A : Endo.{u}) (n : ℕ) (a : A.a) : A.a := (fun b : A.a => A.str b)^[n] a

theorem iter_succ (A : Endo.{u}) (n : ℕ) (a : A.a) : iter A (n + 1) a = A.str (iter A n a) :=
  Function.iterate_succ_apply' _ n a

/-- The free endo-set on a type: pairs `(n, x)` with the successor map on `n`. -/
def freeObj (X : Type u) : Endo.{u} :=
  ⟨ℕ × X, TypeCat.ofHom (fun p : ℕ × X => (p.1 + 1, p.2))⟩

theorem iter_hom {X : Type u} {A : Endo.{u}} (g : freeObj X ⟶ A) (n : ℕ) (x : X) :
    iter A n (g.f ((0, x) : ℕ × X)) = g.f ((n, x) : ℕ × X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg := ConcreteCategory.congr_hom g.h ((n, x) : ℕ × X)
    exact (iter_succ A n _).trans ((congrArg (fun b => A.str b) ih).trans hg)

/-- The hom-set bijection of the free/forgetful adjunction. -/
def freeEquiv (X : Type u) (A : Endo.{u}) : (freeObj X ⟶ A) ≃ (X ⟶ U.obj A) where
  toFun g := TypeCat.ofHom (fun x : X => g.f ((0, x) : ℕ × X))
  invFun f := Endofunctor.Algebra.Hom.mk
    (TypeCat.ofHom (fun p : ℕ × X => iter A p.1 (f p.2)))
    (ConcreteCategory.hom_ext _ _ (fun p => (iter_succ A p.1 (f p.2)).symm))
  left_inv g := Endofunctor.Algebra.Hom.ext
    (ConcreteCategory.hom_ext _ _ (fun p => iter_hom g p.1 p.2))
  right_inv _ := rfl

theorem exists_left : ∃ F : Type u ⥤ Endo.{u}, Nonempty (F ⊣ U) :=
  ⟨Adjunction.leftAdjointOfEquiv freeEquiv (fun _ _ _ _ _ => rfl),
    ⟨Adjunction.adjunctionOfEquivLeft _ _⟩⟩

/-! Part 2: the comparison functor is an isomorphism. -/

theorem abs1 {C : Type*} [Category C] {A TA TTA : C} (a : TA ⟶ A) (η₁ : A ⟶ TA)
    (η₂ : TA ⟶ TTA) (s₁ : TA ⟶ TA) (s₂ : TTA ⟶ TTA) (Fa e : TTA ⟶ TA)
    (hn : a ≫ η₁ = η₂ ≫ Fa) (hf : Fa ≫ s₁ = s₂ ≫ Fa) (hm : e ≫ a = Fa ≫ a)
    (he : e ≫ s₁ = s₂ ≫ e) (ht : η₂ ≫ e = 𝟙 TA) :
    a ≫ (η₁ ≫ s₁ ≫ a) = s₁ ≫ a := by
  calc a ≫ (η₁ ≫ s₁ ≫ a) = (a ≫ η₁) ≫ (s₁ ≫ a) := (Category.assoc _ _ _).symm
    _ = (η₂ ≫ Fa) ≫ (s₁ ≫ a) := by rw [hn]
    _ = η₂ ≫ ((Fa ≫ s₁) ≫ a) := by simp only [Category.assoc]
    _ = η₂ ≫ ((s₂ ≫ Fa) ≫ a) := by rw [hf]
    _ = η₂ ≫ (s₂ ≫ (Fa ≫ a)) := by simp only [Category.assoc]
    _ = η₂ ≫ (s₂ ≫ (e ≫ a)) := by rw [hm]
    _ = η₂ ≫ ((s₂ ≫ e) ≫ a) := by simp only [Category.assoc]
    _ = η₂ ≫ ((e ≫ s₁) ≫ a) := by rw [he]
    _ = (η₂ ≫ e) ≫ (s₁ ≫ a) := by simp only [Category.assoc]
    _ = s₁ ≫ a := by rw [ht, Category.id_comp]

theorem abs2 {C : Type*} [Category C] {XA YA FX FY : C} (g : XA ⟶ YA) (strX : XA ⟶ XA)
    (strY : YA ⟶ YA) (ηX : XA ⟶ FX) (ηY : YA ⟶ FY) (sX : FX ⟶ FX) (sY : FY ⟶ FY)
    (εX : FX ⟶ XA) (εY : FY ⟶ YA) (Fg : FX ⟶ FY)
    (hX : strX = ηX ≫ sX ≫ εX) (hY : strY = ηY ≫ sY ≫ εY) (hn : g ≫ ηY = ηX ≫ Fg)
    (hf : Fg ≫ sY = sX ≫ Fg) (hg : Fg ≫ εY = εX ≫ g) :
    g ≫ strY = strX ≫ g := by
  calc g ≫ strY = (g ≫ ηY) ≫ (sY ≫ εY) := by simp only [hY, Category.assoc]
    _ = (ηX ≫ Fg) ≫ (sY ≫ εY) := by rw [hn]
    _ = ηX ≫ ((Fg ≫ sY) ≫ εY) := by simp only [Category.assoc]
    _ = ηX ≫ ((sX ≫ Fg) ≫ εY) := by rw [hf]
    _ = ηX ≫ (sX ≫ (Fg ≫ εY)) := by simp only [Category.assoc]
    _ = ηX ≫ (sX ≫ (εX ≫ g)) := by rw [hg]
    _ = strX ≫ g := by simp only [hX, Category.assoc]

section Comparison

variable {F : Type u ⥤ Endo.{u}} (adj : F ⊣ U)

theorem str_eq (X : Endo.{u}) :
    X.str = adj.unit.app X.a ≫ (F.obj X.a).str ≫ (adj.counit.app X).f := by
  have h1 : (adj.counit.app X).f ≫ X.str = (F.obj X.a).str ≫ (adj.counit.app X).f :=
    (adj.counit.app X).h
  have h2 : adj.unit.app X.a ≫ (adj.counit.app X).f = 𝟙 X.a :=
    adj.right_triangle_components X
  calc X.str = 𝟙 X.a ≫ X.str := (Category.id_comp _).symm
    _ = (adj.unit.app X.a ≫ (adj.counit.app X).f) ≫ X.str := (eq_whisker h2 X.str).symm
    _ = adj.unit.app X.a ≫ ((adj.counit.app X).f ≫ X.str) := Category.assoc _ _ _
    _ = adj.unit.app X.a ≫ ((F.obj X.a).str ≫ (adj.counit.app X).f) := whisker_eq _ h1

/-- The endomap recovered from an algebra of the monad. -/
def strOf (M : adj.toMonad.Algebra) : M.A ⟶ M.A :=
  adj.unit.app M.A ≫ (F.obj M.A).str ≫ M.a

/-- The inverse of the comparison functor on objects. -/
def back (M : adj.toMonad.Algebra) : Endo.{u} := ⟨M.A, strOf adj M⟩

theorem back_comparison (X : Endo.{u}) : back adj ((Monad.comparison adj).obj X) = X := by
  obtain ⟨A, s⟩ := X
  exact congrArg (fun t => (⟨A, t⟩ : Endo.{u})) (str_eq adj ⟨A, s⟩).symm

theorem hom_cond (M : adj.toMonad.Algebra) :
    M.a ≫ (adj.unit.app M.A ≫ (F.obj M.A).str ≫ M.a) = (F.obj M.A).str ≫ M.a := by
  have hn : M.a ≫ adj.unit.app M.A = adj.unit.app (F.obj M.A).a ≫ (F.map M.a).f :=
    adj.unit.naturality M.a
  have hf : (F.map M.a).f ≫ (F.obj M.A).str = (F.obj (F.obj M.A).a).str ≫ (F.map M.a).f :=
    (F.map M.a).h
  have hm : (adj.counit.app (F.obj M.A)).f ≫ M.a = (F.map M.a).f ≫ M.a := M.assoc
  have he : (adj.counit.app (F.obj M.A)).f ≫ (F.obj M.A).str =
      (F.obj (F.obj M.A).a).str ≫ (adj.counit.app (F.obj M.A)).f :=
    (adj.counit.app (F.obj M.A)).h
  have ht : adj.unit.app (F.obj M.A).a ≫ (adj.counit.app (F.obj M.A)).f = 𝟙 (F.obj M.A).a :=
    adj.right_triangle_components (F.obj M.A)
  exact abs1 M.a (adj.unit.app M.A) (adj.unit.app (F.obj M.A).a) (F.obj M.A).str
    (F.obj (F.obj M.A).a).str (F.map M.a).f (adj.counit.app (F.obj M.A)).f hn hf hm he ht

/-- The algebra map, as a morphism of endo-sets. -/
def algHom (M : adj.toMonad.Algebra) : F.obj M.A ⟶ back adj M :=
  Endofunctor.Algebra.Hom.mk M.a (hom_cond adj M)

theorem counit_back (M : adj.toMonad.Algebra) : (adj.counit.app (back adj M)).f = M.a := by
  have h1 : adj.homEquiv _ _ (algHom adj M) = 𝟙 M.A := by
    rw [Adjunction.homEquiv_unit]
    exact M.unit
  have h2 : adj.homEquiv _ _ (adj.counit.app (back adj M)) = 𝟙 M.A := by
    rw [Adjunction.homEquiv_unit]
    exact adj.right_triangle_components (back adj M)
  have h3 : algHom adj M = adj.counit.app (back adj M) :=
    (adj.homEquiv _ _).injective (h1.trans h2.symm)
  exact (congrArg Endofunctor.Algebra.Hom.f h3).symm

theorem alg_mk_eq {A : Type u} {a b : (adj.toMonad : Type u ⥤ Type u).obj A ⟶ A}
    (hu : adj.toMonad.η.app A ≫ a = 𝟙 A)
    (ha : adj.toMonad.μ.app A ≫ a = (adj.toMonad : Type u ⥤ Type u).map a ≫ a)
    (hu' : adj.toMonad.η.app A ≫ b = 𝟙 A)
    (ha' : adj.toMonad.μ.app A ≫ b = (adj.toMonad : Type u ⥤ Type u).map b ≫ b)
    (h : a = b) :
    (⟨A, a, hu, ha⟩ : adj.toMonad.Algebra) = ⟨A, b, hu', ha'⟩ := by
  subst h
  rfl

theorem comparison_back (M : adj.toMonad.Algebra) : (Monad.comparison adj).obj (back adj M) = M := by
  obtain ⟨A, a, hu, ha⟩ := M
  exact alg_mk_eq adj _ _ _ _ (counit_back adj ⟨A, a, hu, ha⟩)

theorem bij : Function.Bijective (Monad.comparison adj).obj :=
  Function.bijective_iff_has_inverse.mpr ⟨back adj, back_comparison adj, comparison_back adj⟩

theorem full_cond {X Y : Endo.{u}}
    (g : (Monad.comparison adj).obj X ⟶ (Monad.comparison adj).obj Y) :
    g.f ≫ Y.str = X.str ≫ g.f := by
  have hY := str_eq adj Y
  have hX := str_eq adj X
  have hn : g.f ≫ adj.unit.app Y.a = adj.unit.app X.a ≫ (F.map g.f).f :=
    adj.unit.naturality g.f
  have hf : (F.map g.f).f ≫ (F.obj Y.a).str = (F.obj X.a).str ≫ (F.map g.f).f :=
    (F.map g.f).h
  have hg : (F.map g.f).f ≫ (adj.counit.app Y).f = (adj.counit.app X).f ≫ g.f := g.h
  exact abs2 g.f X.str Y.str (adj.unit.app X.a) (adj.unit.app Y.a) (F.obj X.a).str
    (F.obj Y.a).str (adj.counit.app X).f (adj.counit.app Y).f (F.map g.f).f hX hY hn hf hg

theorem full : (Monad.comparison adj).Full :=
  ⟨fun {_ _} g => ⟨Endofunctor.Algebra.Hom.mk g.f (full_cond adj g), by ext; rfl⟩⟩

theorem faithful : (Monad.comparison adj).Faithful :=
  ⟨fun {_ _} _ _ h => Endofunctor.Algebra.Hom.ext (congrArg Monad.Algebra.Hom.f h)⟩

end Comparison

end OMAProof256392

theorem OMA.solution : type_of% @OMA.S_mo_256392.main :=
  ⟨OMAProof256392.exists_left, fun _ adj =>
    ⟨OMAProof256392.bij adj, OMAProof256392.full adj, OMAProof256392.faithful adj⟩⟩
