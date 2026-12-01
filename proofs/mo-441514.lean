import OMAStatements.S_mo_441514
import Mathlib

open CategoryTheory OMA.S_mo_441514

private def boolPoly : PFunctor.{0, 0} :=
  ⟨Bool, fun _ => Unit⟩

private def boolMonad : PolyMonad where
  P := boolPoly
  η :=
    { app := fun X => TypeCat.ofHom fun x => ⟨false, fun _ => x⟩
      naturality := fun _ _ _ => rfl }
  μ :=
    { app := fun X => TypeCat.ofHom fun p => ⟨xor p.1 (p.2 ()).1, fun _ => (p.2 ()).2 ()⟩
      naturality := fun _ _ _ => rfl }
  assoc := fun X => by
    ext ⟨b, g⟩
    refine Sigma.ext ?_ (heq_of_eq (funext fun u => by cases u; rfl))
    change xor b (xor (g ()).1 ((g ()).2 ()).1) = xor (xor b (g ()).1) ((g ()).2 ()).1
    cases b <;> cases (g ()).1 <;> cases ((g ()).2 ()).1 <;> rfl
  left_unit := fun X => by
    ext ⟨b, g⟩
    refine Sigma.ext ?_ (heq_of_eq (funext fun u => by cases u; rfl))
    cases b <;> rfl
  right_unit := fun X => by
    ext ⟨b, g⟩
    refine Sigma.ext ?_ (heq_of_eq (funext fun u => by cases u; rfl))
    cases b <;> rfl

private def boolQuine : polyToFunctor boolPoly ⟶ freeMonadFunctor boolPoly where
  app X := TypeCat.ofHom fun p =>
    match p.1 with
    | true => FreeMonadTree.node true (fun _ => FreeMonadTree.leaf (p.2 ()))
    | false => FreeMonadTree.leaf (p.2 ())
  naturality X Y f := by
    ext ⟨b, g⟩
    cases b <;> rfl

private lemma boolMonad_η_cartesian : IsCartesianNatTrans boolMonad.η := by
  intro X Y f
  rw [Limits.Types.isPullback_iff]
  refine ⟨boolMonad.η.naturality f, ?_, ?_⟩
  · intro x₁ y₁ ⟨h₁, _⟩
    have h2 : (fun _ : Unit => x₁) = (fun _ : Unit => y₁) := eq_of_heq (Sigma.mk.inj h₁).2
    exact congrFun h2 ()
  · intro ⟨b, g⟩ y h
    have hb : b = false := (Sigma.mk.inj h).1
    have hg : (fun _ : Unit => f (g ())) = (fun _ : Unit => y) := by
      cases hb
      exact eq_of_heq (Sigma.mk.inj h).2
    refine ⟨g (), ?_, congrFun hg ()⟩
    cases hb
    refine Sigma.ext rfl (heq_of_eq (funext fun u => by cases u; rfl))

private lemma boolMonad_μ_cartesian : IsCartesianNatTrans boolMonad.μ := by
  intro X Y f
  rw [Limits.Types.isPullback_iff]
  refine ⟨boolMonad.μ.naturality f, ?_, ?_⟩
  · intro ⟨b₁, g₁⟩ ⟨b₂, g₂⟩ ⟨hμ, hmap⟩
    have hb : b₁ = b₂ := (Sigma.mk.inj hmap).1
    subst hb
    have hmap2 : (fun u : Unit => boolPoly.map f (g₁ u)) =
        (fun u : Unit => boolPoly.map f (g₂ u)) := eq_of_heq (Sigma.mk.inj hmap).2
    have hinner := congrFun hmap2 ()
    have hc : (g₁ ()).1 = (g₂ ()).1 := (Sigma.mk.inj hinner).1
    have hval : (fun _ : Unit => (g₁ ()).2 ()) = (fun _ : Unit => (g₂ ()).2 ()) := by
      have hμ' : (⟨xor b₁ (g₁ ()).1, fun _ : Unit => (g₁ ()).2 ()⟩ : boolPoly.Obj X) =
          ⟨xor b₁ (g₂ ()).1, fun _ : Unit => (g₂ ()).2 ()⟩ := hμ
      rw [hc] at hμ'
      exact eq_of_heq (Sigma.mk.inj hμ').2
    refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
    cases u
    refine Sigma.ext hc (heq_of_eq (funext fun v => ?_))
    cases v
    exact congrFun hval ()
  · intro ⟨c, h⟩ ⟨b₁, g₁⟩ heq
    have hc : c = xor b₁ (g₁ ()).1 := (Sigma.mk.inj heq).1
    have hf : f (h ()) = (g₁ ()).2 () := by
      have h' : (⟨c, fun u : Unit => f (h u)⟩ : boolPoly.Obj Y) =
          ⟨xor b₁ (g₁ ()).1, fun _ : Unit => (g₁ ()).2 ()⟩ := heq
      rw [hc] at h'
      exact congrFun (eq_of_heq (Sigma.mk.inj h').2) ()
    refine ⟨⟨b₁, fun _ => ⟨(g₁ ()).1, fun _ => h ()⟩⟩, ?_, ?_⟩
    · refine Sigma.ext hc.symm (heq_of_eq (funext fun u => by cases u; rfl))
    · refine Sigma.ext rfl (heq_of_eq (funext fun u => ?_))
      cases u
      refine Sigma.ext rfl (heq_of_eq (funext fun v => ?_))
      cases v
      exact hf

private lemma boolQuine_section :
    boolQuine ≫ boolMonad.algebraMap = 𝟙 (polyToFunctor boolPoly) := by
  ext X ⟨b, g⟩
  cases b
  · change (⟨false, fun _ => g ()⟩ : boolPoly.Obj X) = ⟨false, g⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun u => by cases u; rfl))
  · change (⟨true, fun _ => g ()⟩ : boolPoly.Obj X) = ⟨true, g⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun u => by cases u; rfl))

private lemma boolQuine_nontrivial : boolQuine ≠ etaFree boolPoly := by
  intro h
  have h0 : FreeMonadTree.leaf () =
      FreeMonadTree.node (P := boolPoly) false (fun _ => FreeMonadTree.leaf ()) :=
    congrArg (fun τ => (τ.app Unit) ⟨false, fun _ => ()⟩) h
  cases h0

private def tower {P : PFunctor.{0, 0}} (a : P.A) : ℕ → FreeMonadTree P Unit
  | 0 => FreeMonadTree.leaf ()
  | n + 1 => FreeMonadTree.node a (fun _ => tower a n)

private lemma tower_injective {P : PFunctor.{0, 0}} (a : P.A) (b₀ : P.B a) :
    Function.Injective (tower a) := by
  intro n
  induction n with
  | zero =>
    intro m hm
    cases m with
    | zero => rfl
    | succ m => cases hm
  | succ n ih =>
    intro m hm
    cases m with
    | zero => cases hm
    | succ m =>
      injection hm with _ h2
      exact congrArg Nat.succ (ih (congrFun h2 b₀))

private lemma boolMonad_not_free (P : PFunctor.{0, 0}) :
    IsEmpty (freeMonadFunctor P ≅ polyToFunctor boolPoly) := by
  refine ⟨fun e => ?_⟩
  by_cases hA : Nonempty P.A
  · obtain ⟨a⟩ := hA
    by_cases hB : Nonempty (P.B a)
    · obtain ⟨b₀⟩ := hB
      let f : ℕ → Bool := fun n => (e.hom.app Unit (tower a n)).1
      have hf : Function.Injective f := by
        intro m n hmn
        apply tower_injective a b₀
        have heq : e.hom.app Unit (tower a m) = e.hom.app Unit (tower a n) := by
          refine Sigma.ext hmn (heq_of_eq (funext fun u => ?_))
          cases u
          rfl
        have hlm : e.inv.app Unit (e.hom.app Unit (tower a m)) = tower a m :=
          congrArg (fun k => k (tower a m)) (congrArg (fun τ => τ.app Unit) e.hom_inv_id)
        have hln : e.inv.app Unit (e.hom.app Unit (tower a n)) = tower a n :=
          congrArg (fun k => k (tower a n)) (congrArg (fun τ => τ.app Unit) e.hom_inv_id)
        exact hlm.symm.trans ((congrArg (e.inv.app Unit) heq).trans hln)
      cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
      · exact absurd (hf (h0.trans h1.symm)) (by decide)
      · exact absurd (hf (h0.trans h1.symm)) (by decide)
      · exact absurd (hf (h0.trans h2.symm)) (by decide)
      · exact absurd (hf (h1.trans h2.symm)) (by decide)
      · exact absurd (hf (h1.trans h2.symm)) (by decide)
      · exact absurd (hf (h0.trans h2.symm)) (by decide)
      · exact absurd (hf (h0.trans h1.symm)) (by decide)
      · exact absurd (hf (h0.trans h1.symm)) (by decide)
    · have hne : P.B a → False := fun b => hB ⟨b⟩
      let tr : FreeMonadTree P (PLift False) :=
        FreeMonadTree.node a (fun b => False.elim (hne b))
      exact ((e.hom.app (PLift False) tr).2 ()).down
  · have hne : P.A → False := fun a => hA ⟨a⟩
    have hall : ∀ tr : FreeMonadTree P Unit, tr = FreeMonadTree.leaf () := by
      intro tr
      cases tr with
      | leaf u => cases u; rfl
      | node a _ => exact False.elim (hne a)
    have htr : e.inv.app Unit ⟨false, fun _ => ()⟩ = e.inv.app Unit ⟨true, fun _ => ()⟩ :=
      (hall _).trans (hall _).symm
    have hrf : e.hom.app Unit (e.inv.app Unit ⟨false, fun _ => ()⟩) = ⟨false, fun _ => ()⟩ :=
      congrArg (fun k => k ⟨false, fun _ => ()⟩) (congrArg (fun τ => τ.app Unit) e.inv_hom_id)
    have hrt : e.hom.app Unit (e.inv.app Unit ⟨true, fun _ => ()⟩) = ⟨true, fun _ => ()⟩ :=
      congrArg (fun k => k ⟨true, fun _ => ()⟩) (congrArg (fun τ => τ.app Unit) e.inv_hom_id)
    have hft : (⟨false, fun _ : Unit => ()⟩ : boolPoly.Obj Unit) = ⟨true, fun _ => ()⟩ :=
      hrf.symm.trans ((congrArg (e.hom.app Unit) htr).trans hrt)
    exact Bool.false_ne_true (Sigma.mk.inj hft).1

theorem OMA.solution : type_of% @OMA.S_mo_441514.main :=
  ⟨boolMonad, boolQuine, boolMonad_η_cartesian, boolMonad_μ_cartesian,
    boolQuine_section, boolQuine_nontrivial, boolMonad_not_free⟩
