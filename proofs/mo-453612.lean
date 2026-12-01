import OMAStatements.S_mo_453612
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_453612 CategoryTheory.Functor
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_453612.main := by
  classical
  intro A _ _ B _ proj incl D _ _ _ _ F _ H G _ _ e s q col
  let i := ObjectProperty.ιOfLE incl
  let p (X : (Presented B).FullSubcategory) : i.obj (s X).P ⟶ X := ObjectProperty.homMk (s X).p
  have wp (X) : i.map (s X).d ≫ p X = 0 := by ext; exact (s X).w
  have hp (X) : Epi (H.map (p X)) := epi_of_isColimit_cofork (col X).some
  have liftP (T : B.FullSubcategory) (X) (f : i.obj T ⟶ X) : ∃ t : T ⟶ (s X).P, i.map t ≫ p X = f := by
    have : Projective (i.obj T).obj := proj T
    have : Epi (s X).p := epi_of_isColimit_cofork (s X).cok
    obtain ⟨t, ht⟩ := Projective.factors f.hom (s X).p
    exact ⟨ObjectProperty.homMk t, by ext; exact ht⟩
  constructor
  · intro a b hab
    have h : whiskerLeft i a = whiskerLeft i b := (cancel_epi e.hom).mp hab
    apply NatTrans.ext
    funext X
    have := hp X
    apply (cancel_epi (H.map (p X))).mp
    rw [a.naturality, b.naturality]
    exact congrArg (fun z => z ≫ G.map (p X)) (NatTrans.congr_app h (s X).P)
  · intro b
    let c : i ⋙ H ⟶ i ⋙ G := e.inv ≫ b
    have cn {T U : B.FullSubcategory} (t : T ⟶ U) : H.map (i.map t) ≫ c.app U = c.app T ≫ G.map (i.map t) := c.naturality t
    have w (X) : H.map (i.map (s X).d) ≫ (c.app (s X).P ≫ G.map (p X)) = 0 := by
      rw [← Category.assoc, cn, Category.assoc, ← G.map_comp, wp, G.map_zero, comp_zero]
    let a (X) : H.obj X ⟶ G.obj X := (col X).some.desc (CokernelCofork.ofπ _ (w X))
    have ha (X) : H.map (p X) ≫ a X = c.app (s X).P ≫ G.map (p X) := (col X).some.fac _ WalkingParallelPair.one
    have htest (T : B.FullSubcategory) (X) (f : i.obj T ⟶ X) : H.map f ≫ a X = c.app T ≫ G.map f := by
      obtain ⟨t, rfl⟩ := liftP T X f
      rw [H.map_comp, G.map_comp, Category.assoc, ha, ← Category.assoc, cn, Category.assoc]
    have nat (X Y) (f : X ⟶ Y) : H.map f ≫ a Y = a X ≫ G.map f := by
      have := hp X
      apply (cancel_epi (H.map (p X))).mp
      rw [← Category.assoc, ← H.map_comp, htest, ← Category.assoc, ha, Category.assoc, G.map_comp]
    let α : H ⟶ G := ⟨a, @nat⟩
    refine ⟨α, ?_⟩
    have res : whiskerLeft i α = c := by
      apply NatTrans.ext
      funext T
      simpa [α] using htest T (i.obj T) (𝟙 _)
    change e.hom ≫ whiskerLeft i α = b
    rw [res]
    simp [c]
