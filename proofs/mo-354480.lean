import OMAStatements.S_mo_354480
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe v u

private def mapMoggiForkIsLimit {C : Type u} [Category.{v} C] (T : Monad C) (X : C) :
    IsLimit (T.toFunctor.mapCone (Fork.ofι (T.η.app X) (T.η.naturality (T.η.app X)))) where
  lift s := s.π.app WalkingParallelPair.zero ≫ T.μ.app X
  fac s j := by
    have hzero :
        (s.π.app WalkingParallelPair.zero ≫ T.μ.app X) ≫
          (T.toFunctor.mapCone (Fork.ofι (T.η.app X) (T.η.naturality (T.η.app X)))).π.app
            WalkingParallelPair.zero =
        s.π.app WalkingParallelPair.zero := by
      have hcomm :
          s.π.app WalkingParallelPair.zero ≫ T.map (T.η.app (T.obj X)) =
          s.π.app WalkingParallelPair.zero ≫ T.map (T.map (T.η.app X)) := by
        have h1 := s.w WalkingParallelPairHom.left
        have h2 := s.w WalkingParallelPairHom.right
        dsimp at h1 h2
        exact h1.trans h2.symm
      dsimp [Fork.ofι]
      rw [Category.assoc]
      have hnat := T.μ.naturality (T.η.app X)
      have hru := T.right_unit (T.obj X)
      dsimp at hnat hru
      rw [← hnat, ← Category.assoc, ← hcomm, Category.assoc, hru]
      exact Category.comp_id _
    cases j with
    | zero => exact hzero
    | one =>
      have hw1 :=
        (T.toFunctor.mapCone (Fork.ofι (T.η.app X) (T.η.naturality (T.η.app X)))).w
          WalkingParallelPairHom.left
      have hw2 := s.w WalkingParallelPairHom.left
      rw [← hw1, ← Category.assoc, hzero, hw2]
  uniq s m hm := by
    have h0 := hm WalkingParallelPair.zero
    have hru := T.right_unit X
    dsimp [Fork.ofι] at h0 hru
    calc
      m = m ≫ 𝟙 (T.obj X) := (Category.comp_id m).symm
      _ = m ≫ (T.map (T.η.app X) ≫ T.μ.app X) := by rw [hru]
      _ = (m ≫ T.map (T.η.app X)) ≫ T.μ.app X := (Category.assoc _ _ _).symm
      _ = s.π.app WalkingParallelPair.zero ≫ T.μ.app X := by rw [h0]

theorem OMA.solution : type_of% @OMA.S_mo_354480.main := by
  intro C _ _ T
  constructor
  · intro h
    refine ⟨⟨fun {X Y} f hf => ?_⟩, fun X => ?_⟩
    · obtain ⟨hX⟩ := h X
      obtain ⟨hY⟩ := h Y
      have : Mono (T.η.app X) := mono_of_isLimit_fork hX
      have : Mono (T.η.app Y) := mono_of_isLimit_fork hY
      let e : Y ⟶ T.obj X := T.η.app Y ≫ inv (T.map f)
      have he : e ≫ T.η.app (T.obj X) = e ≫ T.map (T.η.app X) := by
        have : IsIso (T.map (T.map f)) := inferInstance
        rw [← cancel_mono (T.map (T.map f))]
        have hnat1 := T.η.naturality (T.map f)
        have hnat2 := T.η.naturality f
        have hnatY := T.η.naturality (T.η.app Y)
        dsimp at hnat1 hnat2 hnatY
        calc
          (e ≫ T.η.app (T.obj X)) ≫ T.map (T.map f)
              = T.η.app Y ≫ inv (T.map f) ≫ (T.η.app (T.obj X) ≫ T.map (T.map f)) := by
                  simp only [e, Category.assoc]
          _ = T.η.app Y ≫ inv (T.map f) ≫ (T.map f ≫ T.η.app (T.obj Y)) := by
                  rw [← hnat1]
          _ = T.η.app Y ≫ T.η.app (T.obj Y) := by
                  simp only [IsIso.inv_hom_id_assoc]
          _ = T.η.app Y ≫ T.map (T.η.app Y) := hnatY
          _ = T.η.app Y ≫ inv (T.map f) ≫ T.map f ≫ T.map (T.η.app Y) := by
                  simp only [IsIso.inv_hom_id_assoc]
          _ = T.η.app Y ≫ inv (T.map f) ≫ T.map (f ≫ T.η.app Y) := by
                  rw [Functor.map_comp]
          _ = T.η.app Y ≫ inv (T.map f) ≫ T.map (T.η.app X ≫ T.map f) := by
                  rw [hnat2]
          _ = (e ≫ T.map (T.η.app X)) ≫ T.map (T.map f) := by
                  simp only [e, Functor.map_comp, Category.assoc]
      let g : Y ⟶ X := hX.lift (Fork.ofι e he)
      have hg : g ≫ T.η.app X = e := hX.fac (Fork.ofι e he) WalkingParallelPair.zero
      refine ⟨⟨g, ?_, ?_⟩⟩
      · rw [← cancel_mono (T.η.app X)]
        have hnat := T.η.naturality f
        dsimp at hnat
        calc
          (f ≫ g) ≫ T.η.app X = f ≫ (g ≫ T.η.app X) := Category.assoc _ _ _
          _ = f ≫ T.η.app Y ≫ inv (T.map f) := by rw [hg]
          _ = (f ≫ T.η.app Y) ≫ inv (T.map f) := (Category.assoc _ _ _).symm
          _ = (T.η.app X ≫ T.map f) ≫ inv (T.map f) := by rw [hnat]
          _ = T.η.app X := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          _ = 𝟙 X ≫ T.η.app X := (Category.id_comp _).symm
      · rw [← cancel_mono (T.η.app Y)]
        have hnat := T.η.naturality f
        dsimp at hnat
        calc
          (g ≫ f) ≫ T.η.app Y = g ≫ (f ≫ T.η.app Y) := Category.assoc _ _ _
          _ = g ≫ (T.η.app X ≫ T.map f) := by rw [hnat]
          _ = (g ≫ T.η.app X) ≫ T.map f := (Category.assoc _ _ _).symm
          _ = (T.η.app Y ≫ inv (T.map f)) ≫ T.map f := by rw [hg]
          _ = T.η.app Y := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
          _ = 𝟙 Y ≫ T.η.app Y := (Category.id_comp _).symm
    · obtain ⟨hX⟩ := h X
      exact preservesLimit_of_preserves_limit_cone hX (mapMoggiForkIsLimit T X)
  · rintro ⟨hRefl, hPres⟩ X
    have : T.toFunctor.ReflectsIsomorphisms := hRefl
    have : PreservesLimit (parallelPair (T.η.app (T.obj X)) (T.map (T.η.app X))) T.toFunctor :=
      hPres X
    let K := parallelPair (T.η.app (T.obj X)) (T.map (T.η.app X))
    let m : Cone K := Fork.ofι (T.η.app X) (T.η.naturality (T.η.app X))
    let c : Cone K := limit.cone K
    let hc : IsLimit c := limit.isLimit K
    let u : X ⟶ c.pt := hc.lift m
    obtain ⟨hcT⟩ := PreservesLimit.preserves (F := T.toFunctor) hc
    let hmT : IsLimit (T.toFunctor.mapCone m) := mapMoggiForkIsLimit T X
    let α : T.toFunctor.mapCone m ≅ T.toFunctor.mapCone c := IsLimit.uniqueUpToIso hmT hcT
    have hu : T.map u = α.hom.hom := by
      apply hcT.uniq (T.toFunctor.mapCone m)
      intro j
      have hfac := hc.fac m j
      calc
        T.map u ≫ (T.toFunctor.mapCone c).π.app j = T.map (u ≫ c.π.app j) := by
          dsimp [Functor.mapCone]
          rw [Functor.map_comp]
        _ = T.map (m.π.app j) := by rw [hfac]
        _ = (T.toFunctor.mapCone m).π.app j := rfl
    have : IsIso (T.map u) := by
      rw [hu]
      exact ⟨α.inv.hom, congrArg ConeMorphism.hom α.hom_inv_id,
        congrArg ConeMorphism.hom α.inv_hom_id⟩
    have : IsIso u := isIso_of_reflects_iso u T.toFunctor
    let eCone : c ≅ m :=
      Cone.ext (asIso u).symm fun j => by
        dsimp [asIso]
        rw [IsIso.eq_inv_comp]
        exact hc.fac m j
    exact ⟨hc.ofIsoLimit eCone⟩
