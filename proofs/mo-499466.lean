import OMAStatements.S_mo_499466
import Mathlib

open CategoryTheory OMA.S_mo_499466

universe u

private abbrev sHom : ReflObj.V ⟶ ReflObj.E := ReflHom.s
private abbrev tHom : ReflObj.V ⟶ ReflObj.E := ReflHom.t
private abbrev εHom : ReflObj.E ⟶ ReflObj.V := ReflHom.ε
private abbrev idVHom : ReflObj.V ⟶ ReflObj.V := ReflHom.idV
private abbrev idEHom : ReflObj.E ⟶ ReflObj.E := ReflHom.idE
private abbrev seHom : ReflObj.E ⟶ ReflObj.E := ReflHom.se
private abbrev teHom : ReflObj.E ⟶ ReflObj.E := ReflHom.te

private abbrev objType (G : ReflGraph.{u}) : ReflObj → Type u
  | .V => G.V
  | .E => G.E

private def mapHom (G : ReflGraph.{u}) :
    ∀ {A B : ReflObj}, ReflHom A B → objType G B → objType G A
  | .V, .V, .idV => id
  | .V, .E, .s => G.src
  | .V, .E, .t => G.tgt
  | .E, .V, .ε => G.refl
  | .E, .E, .idE => id
  | .E, .E, .se => G.refl ∘ G.src
  | .E, .E, .te => G.refl ∘ G.tgt

private lemma mapHom_comp (G : ReflGraph.{u}) {A B C : ReflObj}
    (f : ReflHom A B) (g : ReflHom B C) :
    mapHom G (reflComp f g) = mapHom G f ∘ mapHom G g := by
  cases f <;> cases g <;> ext x <;> simp [mapHom, reflComp, Function.comp_apply, G.src_refl, G.tgt_refl]

private def toReflGraph : (ReflObjᵒᵖ ⥤ Type u) ⥤ ReflGraph.{u} where
  obj P :=
    { V := P.obj (.op .V)
      E := P.obj (.op .E)
      src := fun e => P.map sHom.op e
      tgt := fun e => P.map tHom.op e
      refl := fun v => P.map εHom.op v
      src_refl := fun v => by
        change (P.map εHom.op ≫ P.map sHom.op) v = v
        rw [← P.map_comp, ← op_comp]
        have h : sHom ≫ εHom = 𝟙 ReflObj.V := rfl
        rw [h, op_id, P.map_id]
        rfl
      tgt_refl := fun v => by
        change (P.map εHom.op ≫ P.map tHom.op) v = v
        rw [← P.map_comp, ← op_comp]
        have h : tHom ≫ εHom = 𝟙 ReflObj.V := rfl
        rw [h, op_id, P.map_id]
        rfl }
  map {P Q} α :=
    { mapV := α.app (.op .V)
      mapE := α.app (.op .E)
      map_src := fun e => by simp
      map_tgt := fun e => by simp
      map_refl := fun v => by simp }
  map_id _ := rfl
  map_comp _ _ := rfl

private def ofReflGraph : ReflGraph.{u} ⥤ (ReflObjᵒᵖ ⥤ Type u) where
  obj G :=
    { obj := fun X => objType G X.unop
      map := fun f => TypeCat.ofHom (mapHom G f.unop)
      map_id := fun X => by
        cases X using Opposite.rec with
        | op X => cases X <;> rfl
      map_comp := fun f g => by
        ext x
        change mapHom G (reflComp g.unop f.unop) x = mapHom G g.unop (mapHom G f.unop x)
        rw [mapHom_comp]
        rfl }
  map {G H} φ :=
    { app := fun X => match X with
        | .op .V => TypeCat.ofHom φ.mapV
        | .op .E => TypeCat.ofHom φ.mapE
      naturality := fun {X Y} f => by
        rcases X with ⟨X⟩
        rcases Y with ⟨Y⟩
        obtain ⟨f⟩ := f
        change ReflHom Y X at f
        cases f <;> ext x
        · rfl
        · exact (φ.map_src x).symm
        · exact (φ.map_tgt x).symm
        · exact φ.map_refl x
        · rfl
        · exact (by change φ.mapE (G.refl (G.src x)) = H.refl (H.src (φ.mapE x)); rw [φ.map_refl, φ.map_src])
        · exact (by change φ.mapE (G.refl (G.tgt x)) = H.refl (H.tgt (φ.mapE x)); rw [φ.map_refl, φ.map_tgt]) }
  map_id G := by
    ext X x
    rcases X with ⟨X⟩
    cases X <;> rfl
  map_comp f g := by
    ext X x
    rcases X with ⟨X⟩
    cases X <;> rfl

private def unitIso : 𝟭 (ReflObjᵒᵖ ⥤ Type u) ≅ toReflGraph ⋙ ofReflGraph :=
  NatIso.ofComponents
    (fun P => NatIso.ofComponents
      (fun X => match X with
        | .op .V => Iso.refl (P.obj (.op .V))
        | .op .E => Iso.refl (P.obj (.op .E)))
      (fun {X Y} f => by
        rcases X with ⟨X⟩
        rcases Y with ⟨Y⟩
        obtain ⟨f⟩ := f
        change ReflHom Y X at f
        cases f <;> ext x <;> dsimp [toReflGraph, ofReflGraph, mapHom, objType]
        · change P.map idVHom.op x = x
          have h : idVHom = 𝟙 ReflObj.V := rfl
          rw [h, op_id, P.map_id]
          rfl
        · rfl
        · rfl
        · rfl
        · change P.map idEHom.op x = x
          have h : idEHom = 𝟙 ReflObj.E := rfl
          rw [h, op_id, P.map_id]
          rfl
        · change P.map seHom.op x = P.map εHom.op (P.map sHom.op x)
          have h : seHom = εHom ≫ sHom := rfl
          rw [h, op_comp, P.map_comp]
          rfl
        · change P.map teHom.op x = P.map εHom.op (P.map tHom.op x)
          have h : teHom = εHom ≫ tHom := rfl
          rw [h, op_comp, P.map_comp]
          rfl))
    (fun {P Q} α => by
      ext X x
      rcases X with ⟨X⟩
      cases X <;> rfl)

private def counitIso : ofReflGraph ⋙ toReflGraph ≅ 𝟭 ReflGraph.{u} :=
  NatIso.ofComponents
    (fun G =>
      { hom :=
          { mapV := id
            mapE := id
            map_src := fun _ => rfl
            map_tgt := fun _ => rfl
            map_refl := fun _ => rfl }
        inv :=
          { mapV := id
            mapE := id
            map_src := fun _ => rfl
            map_tgt := fun _ => rfl
            map_refl := fun _ => rfl }
        hom_inv_id := by cases G; rfl
        inv_hom_id := by cases G; rfl })
    (fun {G H} φ => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  constructor
  · exact ⟨rfl, rfl⟩
  constructor
  · exact ⟨CategoryTheory.Equivalence.mk toReflGraph ofReflGraph unitIso counitIso⟩
  · rintro C _ V E s t ε hs _ ⟨F, ⟨eV⟩, ⟨eE⟩⟩
    have h1 : F.map s.op ≫ F.map ε.op = 𝟙 (F.obj (.op E)) := by
      rw [← F.map_comp, ← op_comp, hs, op_id, F.map_id]
    have h2 : F.map ε.op (F.map s.op (eE.symm true)) = eE.symm true :=
      congrArg (fun (g : F.obj (.op E) ⟶ F.obj (.op E)) => g (eE.symm true)) h1
    have h3 : F.map ε.op (F.map s.op (eE.symm false)) = eE.symm false :=
      congrArg (fun (g : F.obj (.op E) ⟶ F.obj (.op E)) => g (eE.symm false)) h1
    have hunit : eV (F.map s.op (eE.symm true)) = eV (F.map s.op (eE.symm false)) := rfl
    have h4 : F.map s.op (eE.symm true) = F.map s.op (eE.symm false) := eV.injective hunit
    have h5 : eE.symm true = eE.symm false := by
      rw [← h2, ← h3, h4]
    have h6 : true = false := eE.symm.injective h5
    cases h6
