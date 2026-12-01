import OMAStatements.S_mo_344767

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace OMA.S_mo_344767

private def abMonStruct (s : ℤ) (hs : s * s = 1) :
    MonoidalCategoryStruct AddCommGrpCat.{0} where
  tensorObj X Y := AddCommGrpCat.of (X × Y)
  whiskerLeft X {_ _} f :=
    AddCommGrpCat.ofHom (AddMonoidHom.prodMap (AddMonoidHom.id X) f.hom)
  whiskerRight {_ _} f Y :=
    AddCommGrpCat.ofHom (AddMonoidHom.prodMap f.hom (AddMonoidHom.id Y))
  tensorHom {_ _ _ _} f g :=
    AddCommGrpCat.ofHom (AddMonoidHom.prodMap f.hom g.hom)
  tensorUnit := AddCommGrpCat.of PUnit
  associator X Y Z :=
    { hom := AddCommGrpCat.ofHom
        { toFun := fun p => (s • p.1.1, (p.1.2, s • p.2))
          map_zero' := by ext <;> simp
          map_add' := fun p q => by ext <;> simp [smul_add] }
      inv := AddCommGrpCat.ofHom
        { toFun := fun p => ((s • p.1, p.2.1), s • p.2.2)
          map_zero' := by ext <;> simp
          map_add' := fun p q => by ext <;> simp [smul_add] }
      hom_inv_id := by
        ext p
        · simp [smul_smul, hs]
        · rfl
        · simp [smul_smul, hs]
      inv_hom_id := by
        ext p
        · simp [smul_smul, hs]
        · rfl
        · simp [smul_smul, hs] }
  leftUnitor X :=
    { hom := AddCommGrpCat.ofHom
        { toFun := fun p => s • p.2
          map_zero' := by simp
          map_add' := fun p q => by simp [smul_add] }
      inv := AddCommGrpCat.ofHom
        { toFun := fun x => (PUnit.unit, s • x)
          map_zero' := by ext; simp
          map_add' := fun x y => by ext; simp [smul_add] }
      hom_inv_id := by
        ext p
        change s • (s • p.2) = p.2
        rw [smul_smul, hs, one_smul]
      inv_hom_id := by
        ext x
        change s • (s • x) = x
        rw [smul_smul, hs, one_smul] }
  rightUnitor X :=
    { hom := AddCommGrpCat.ofHom
        { toFun := fun p => s • p.1
          map_zero' := by simp
          map_add' := fun p q => by simp [smul_add] }
      inv := AddCommGrpCat.ofHom
        { toFun := fun x => (s • x, PUnit.unit)
          map_zero' := by ext; simp
          map_add' := fun x y => by ext; simp [smul_add] }
      hom_inv_id := by
        ext p
        change s • (s • p.1) = p.1
        rw [smul_smul, hs, one_smul]
      inv_hom_id := by
        ext x
        change s • (s • x) = x
        rw [smul_smul, hs, one_smul] }

private noncomputable def abCart (s : ℤ) (hs : s * s = 1) :
    CartesianMonoidalCategory AddCommGrpCat.{0} :=
  letI : MonoidalCategoryStruct AddCommGrpCat.{0} := abMonStruct s hs
  letI : MonoidalCategory AddCommGrpCat.{0} :=
    { tensorHom_def := fun f g => by
        ext p; rfl
      id_tensorHom_id := fun X₁ X₂ => by
        ext p; rfl
      tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
        ext p; rfl
      whiskerLeft_id := fun X Y => by
        ext p; rfl
      id_whiskerRight := fun X Y => by
        ext p; rfl
      associator_naturality := fun f₁ f₂ f₃ => by
        apply ConcreteCategory.hom_ext
        intro p
        apply Prod.ext
        · change s • f₁ p.1.1 = f₁ (s • p.1.1)
          exact (map_zsmul f₁.hom s p.1.1).symm
        · apply Prod.ext
          · rfl
          · change s • f₃ p.2 = f₃ (s • p.2)
            exact (map_zsmul f₃.hom s p.2).symm
      leftUnitor_naturality := fun f => by
        apply ConcreteCategory.hom_ext
        intro p
        change s • f p.2 = f (s • p.2)
        exact (map_zsmul f.hom s p.2).symm
      rightUnitor_naturality := fun f => by
        apply ConcreteCategory.hom_ext
        intro p
        change s • f p.1 = f (s • p.1)
        exact (map_zsmul f.hom s p.1).symm
      pentagon := fun W X Y Z => by
        apply ConcreteCategory.hom_ext
        intro p
        apply Prod.ext
        · change s • (s • p.1.1.1) = s • (s • p.1.1.1)
          rfl
        · apply Prod.ext
          · rfl
          · apply Prod.ext <;> rfl
      triangle := fun X Y => by
        apply ConcreteCategory.hom_ext
        intro p
        apply Prod.ext
        · rfl
        · change s • (s • p.2) = p.2
          rw [smul_smul, hs, one_smul] }
  { isTerminalTensorUnit :=
      IsTerminal.ofUniqueHom (fun X => AddCommGrpCat.ofHom
        { toFun := fun _ => PUnit.unit
          map_zero' := rfl
          map_add' := fun _ _ => rfl }) (fun X m => by ext x; rfl)
    fst := fun X Y => AddCommGrpCat.ofHom
      { toFun := fun p => s • p.1
        map_zero' := by simp
        map_add' := fun p q => by simp [smul_add] }
    snd := fun X Y => AddCommGrpCat.ofHom
      { toFun := fun p => s • p.2
        map_zero' := by simp
        map_add' := fun p q => by simp [smul_add] }
    fst_def := fun X Y => by
      apply ConcreteCategory.hom_ext
      intro p
      rfl
    snd_def := fun X Y => by
      apply ConcreteCategory.hom_ext
      intro p
      rfl
    tensorProductIsBinaryProduct := fun X Y =>
      BinaryFan.IsLimit.mk _
        (fun f g => AddCommGrpCat.ofHom
          { toFun := fun t => (s • f t, s • g t)
            map_zero' := by ext <;> simp
            map_add' := fun a b => by ext <;> simp [smul_add] })
        (fun f g => by
          apply ConcreteCategory.hom_ext
          intro t
          change s • (s • f t) = f t
          rw [smul_smul, hs, one_smul])
        (fun f g => by
          apply ConcreteCategory.hom_ext
          intro t
          change s • (s • g t) = g t
          rw [smul_smul, hs, one_smul])
        (fun f g m hm1 hm2 => by
          apply ConcreteCategory.hom_ext
          intro t
          apply Prod.ext
          · have h1 := ConcreteCategory.congr_hom hm1 t
            change s • (m t).1 = f t at h1
            have h1' := congrArg (fun x => s • x) h1
            dsimp at h1'
            rw [smul_smul, hs, one_smul] at h1'
            exact h1'
          · have h2 := ConcreteCategory.congr_hom hm2 t
            change s • (m t).2 = g t at h2
            have h2' := congrArg (fun x => s • x) h2
            dsimp at h2'
            rw [smul_smul, hs, one_smul] at h2'
            exact h2') }

private lemma canChangeCoherence_true : CanChangeCoherence := by
  let m := abCart 1 (by norm_num)
  let n := abCart (-1) (by norm_num)
  refine ⟨AddCommGrpCat.{0}, inferInstance, m, n, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨AddCommGrpCat.of ℤ, fun h => ?_⟩
    have heq := eq_of_heq h
    have hpt := ConcreteCategory.congr_hom heq (PUnit.unit, (1 : ℤ))
    change (1 : ℤ) • (1 : ℤ) = (-1 : ℤ) • (1 : ℤ) at hpt
    norm_num at hpt
  · refine ⟨AddCommGrpCat.of ℤ, fun h => ?_⟩
    have heq := eq_of_heq h
    have hpt := ConcreteCategory.congr_hom heq ((1 : ℤ), PUnit.unit)
    change (1 : ℤ) • (1 : ℤ) = (-1 : ℤ) • (1 : ℤ) at hpt
    norm_num at hpt
  · refine ⟨AddCommGrpCat.of ℤ, AddCommGrpCat.of ℤ, AddCommGrpCat.of ℤ, fun h => ?_⟩
    have heq := eq_of_heq h
    have hpt := ConcreteCategory.congr_hom heq (((1 : ℤ), (1 : ℤ)), (1 : ℤ))
    change ((1 : ℤ) • (1 : ℤ), ((1 : ℤ), (1 : ℤ) • (1 : ℤ))) =
      ((-1 : ℤ) • (1 : ℤ), ((1 : ℤ), (-1 : ℤ) • (1 : ℤ))) at hpt
    have h1 := congrArg Prod.fst hpt
    norm_num at h1
  · refine ⟨AddCommGrpCat.of ℤ, AddCommGrpCat.of ℤ, fun h => ?_⟩
    have heq := eq_of_heq h
    have hpt := ConcreteCategory.congr_hom heq ((1 : ℤ), (0 : ℤ))
    change (1 : ℤ) • (1 : ℤ) = (-1 : ℤ) • (1 : ℤ) at hpt
    norm_num at hpt

private def isLimit_binaryFan_comp_iso {C : Type u} [Category.{v} C]
    {P P' X Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
    (lim : IsLimit (BinaryFan.mk p₁ p₂))
    (e : P' ≅ P) (φ : X ≅ X) (ψ : Y ≅ Y)
    {q₁ : P' ⟶ X} {q₂ : P' ⟶ Y}
    (hq₁ : q₁ = e.hom ≫ p₁ ≫ φ.hom)
    (hq₂ : q₂ = e.hom ≫ p₂ ≫ ψ.hom) :
    IsLimit (BinaryFan.mk q₁ q₂) :=
  BinaryFan.IsLimit.mk _
    (fun {Z} f g => lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ e.inv)
    (fun {Z} f g => by
      dsimp only [BinaryFan.mk_fst]
      have hf := lim.fac (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ⟨WalkingPair.left⟩
      dsimp only [BinaryFan.mk_fst] at hf
      rw [hq₁]
      calc (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ e.inv) ≫ (e.hom ≫ p₁ ≫ φ.hom)
          = (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ (e.inv ≫ e.hom)) ≫ p₁ ≫ φ.hom := by
              simp only [Category.assoc]
        _ = (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ p₁) ≫ φ.hom := by
              rw [e.inv_hom_id]; erw [Category.comp_id, Category.assoc]
        _ = (f ≫ φ.inv) ≫ φ.hom := by erw [hf]
        _ = f := by simp)
    (fun {Z} f g => by
      dsimp only [BinaryFan.mk_snd]
      have hg := lim.fac (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ⟨WalkingPair.right⟩
      dsimp only [BinaryFan.mk_snd] at hg
      rw [hq₂]
      calc (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ e.inv) ≫ (e.hom ≫ p₂ ≫ ψ.hom)
          = (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ (e.inv ≫ e.hom)) ≫ p₂ ≫ ψ.hom := by
              simp only [Category.assoc]
        _ = (lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ p₂) ≫ ψ.hom := by
              rw [e.inv_hom_id]; erw [Category.comp_id, Category.assoc]
        _ = (g ≫ ψ.inv) ≫ ψ.hom := by erw [hg]
        _ = g := by simp)
    (fun {Z} f g q h1 h2 => by
      dsimp only [BinaryFan.mk_fst] at h1
      dsimp only [BinaryFan.mk_snd] at h2
      have h1' : (q ≫ e.hom) ≫ p₁ = f ≫ φ.inv := by
        calc (q ≫ e.hom) ≫ p₁
            = ((q ≫ (e.hom ≫ p₁ ≫ φ.hom)) ≫ φ.inv) := by
                simp only [Category.assoc, φ.hom_inv_id, Category.comp_id]
          _ = (q ≫ q₁) ≫ φ.inv := by rw [← hq₁]
          _ = f ≫ φ.inv := by erw [h1]
      have h2' : (q ≫ e.hom) ≫ p₂ = g ≫ ψ.inv := by
        calc (q ≫ e.hom) ≫ p₂
            = ((q ≫ (e.hom ≫ p₂ ≫ ψ.hom)) ≫ ψ.inv) := by
                simp only [Category.assoc, ψ.hom_inv_id, Category.comp_id]
          _ = (q ≫ q₂) ≫ ψ.inv := by rw [← hq₂]
          _ = g ≫ ψ.inv := by erw [h2]
      have hu : q ≫ e.hom = lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) := by
        refine BinaryFan.IsLimit.hom_ext lim ?_ ?_
        · dsimp only [BinaryFan.mk_fst]
          have hf := lim.fac (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ⟨WalkingPair.left⟩
          dsimp only [BinaryFan.mk_fst] at hf
          exact h1'.trans hf.symm
        · dsimp only [BinaryFan.mk_snd]
          have hg := lim.fac (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ⟨WalkingPair.right⟩
          dsimp only [BinaryFan.mk_snd] at hg
          exact h2'.trans hg.symm
      calc q = (q ≫ e.hom) ≫ e.inv := by simp
        _ = lim.lift (BinaryFan.mk (f ≫ φ.inv) (g ≫ ψ.inv)) ≫ e.inv := by rw [hu])

private lemma cartesian_of_sameTensor {C : Type u} [Category.{v} C]
    (m : CartesianMonoidalCategory C) (n : MonoidalCategory C)
    (h : SameTensor m.toMonoidalCategory n) :
    ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  have htensor_fun : @tensor C _ m.toMonoidalCategory = @tensor C _ n := h.1
  have hunit : m.toMonoidalCategory.tensorUnit = n.tensorUnit := h.2
  have htensor : ∀ X Y : C, m.toMonoidalCategory.tensorObj X Y = n.tensorObj X Y :=
    fun X Y => Functor.congr_obj htensor_fun (X, Y)
  let t : IsTerminal n.tensorUnit := m.isTerminalTensorUnit.ofIso (eqToIso hunit)
  let fst' : ∀ X Y : C, n.tensorObj X Y ⟶ X :=
    fun X Y => n.whiskerLeft X (t.from Y) ≫ (n.rightUnitor X).hom
  let snd' : ∀ X Y : C, n.tensorObj X Y ⟶ Y :=
    fun X Y => n.whiskerRight (t.from X) Y ≫ (n.leftUnitor Y).hom
  have h_whiskerLeft_m : ∀ (X Y₁ Y₂ : C) (f : Y₁ ⟶ Y₂),
      m.toMonoidalCategory.whiskerLeft X f = m.toMonoidalCategory.tensorHom (𝟙 X) f := by
    intro X Y₁ Y₂ f
    let := m.toMonoidalCategory
    simp [MonoidalCategory.tensorHom_def]
  have h_whiskerRight_m : ∀ (X₁ X₂ Y : C) (f : X₁ ⟶ X₂),
      m.toMonoidalCategory.whiskerRight f Y = m.toMonoidalCategory.tensorHom f (𝟙 Y) := by
    intro X₁ X₂ Y f
    let := m.toMonoidalCategory
    simp [MonoidalCategory.tensorHom_def]
  have h_whiskerLeft_n : ∀ (X Y₁ Y₂ : C) (f : Y₁ ⟶ Y₂),
      n.whiskerLeft X f = n.tensorHom (𝟙 X) f := by
    intro X Y₁ Y₂ f
    let := n
    simp [MonoidalCategory.tensorHom_def]
  have h_whiskerRight_n : ∀ (X₁ X₂ Y : C) (f : X₁ ⟶ X₂),
      n.whiskerRight f Y = n.tensorHom f (𝟙 Y) := by
    intro X₁ X₂ Y f
    let := n
    simp [MonoidalCategory.tensorHom_def]
  have h_isLimit : ∀ X Y : C, IsLimit (BinaryFan.mk (fst' X Y) (snd' X Y)) := by
    intro X Y
    letI := m.toMonoidalCategory
    let φ : X ≅ X :=
      (m.toMonoidalCategory.rightUnitor X).symm ≪≫
      ((Iso.refl X) ⊗ᵢ (eqToIso hunit)) ≪≫
      eqToIso (htensor X n.tensorUnit) ≪≫
      (n.rightUnitor X)
    let ψ : Y ≅ Y :=
      (m.toMonoidalCategory.leftUnitor Y).symm ≪≫
      ((eqToIso hunit) ⊗ᵢ (Iso.refl Y)) ≪≫
      eqToIso (htensor n.tensorUnit Y) ≪≫
      (n.leftUnitor Y)
    have hfst_eq : fst' X Y = (eqToIso (htensor X Y).symm).hom ≫ m.fst X Y ≫ φ.hom := by
      dsimp [fst', φ]
      rw [h_whiskerLeft_n]
      have hcongr' : n.tensorHom (𝟙 X) (t.from Y) =
          eqToHom (htensor X Y).symm ≫ m.toMonoidalCategory.tensorHom (𝟙 X) (t.from Y) ≫
            eqToHom (htensor X n.tensorUnit) :=
        Functor.congr_hom htensor_fun.symm ((𝟙 X, t.from Y) : (X, Y) ⟶ (X, n.tensorUnit))
      rw [hcongr']
      have htfrom : t.from Y = m.isTerminalTensorUnit.from Y ≫ eqToHom hunit := by
        have h1 : t.from Y ≫ eqToHom hunit.symm = m.isTerminalTensorUnit.from Y :=
          m.isTerminalTensorUnit.hom_ext _ _
        calc t.from Y = t.from Y ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = t.from Y ≫ (eqToHom hunit.symm ≫ eqToHom hunit) := by simp
          _ = (t.from Y ≫ eqToHom hunit.symm) ≫ eqToHom hunit := by rw [Category.assoc]
          _ = m.isTerminalTensorUnit.from Y ≫ eqToHom hunit := by rw [h1]
      rw [htfrom]
      have hcomp : m.toMonoidalCategory.tensorHom (𝟙 X) (m.isTerminalTensorUnit.from Y ≫ eqToHom hunit) =
          m.toMonoidalCategory.tensorHom (𝟙 X) (m.isTerminalTensorUnit.from Y) ≫
            m.toMonoidalCategory.tensorHom (𝟙 X) (eqToHom hunit) := by
        rw [m.toMonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      rw [hcomp, ← h_whiskerLeft_m]
      have hmfst := m.fst_def X Y
      have hmfst' : m.toMonoidalCategory.whiskerLeft X (m.isTerminalTensorUnit.from Y) =
          m.fst X Y ≫ (m.toMonoidalCategory.rightUnitor X).inv := by
        rw [hmfst, Category.assoc]
        simp
      rw [hmfst']
      simp [Category.assoc]
    have hsnd_eq : snd' X Y = (eqToIso (htensor X Y).symm).hom ≫ m.snd X Y ≫ ψ.hom := by
      dsimp [snd', ψ]
      rw [h_whiskerRight_n]
      have hcongr' : n.tensorHom (t.from X) (𝟙 Y) =
          eqToHom (htensor X Y).symm ≫ m.toMonoidalCategory.tensorHom (t.from X) (𝟙 Y) ≫
            eqToHom (htensor n.tensorUnit Y) :=
        Functor.congr_hom htensor_fun.symm ((t.from X, 𝟙 Y) : (X, Y) ⟶ (n.tensorUnit, Y))
      rw [hcongr']
      have htfrom : t.from X = m.isTerminalTensorUnit.from X ≫ eqToHom hunit := by
        have h1 : t.from X ≫ eqToHom hunit.symm = m.isTerminalTensorUnit.from X :=
          m.isTerminalTensorUnit.hom_ext _ _
        calc t.from X = t.from X ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = t.from X ≫ (eqToHom hunit.symm ≫ eqToHom hunit) := by simp
          _ = (t.from X ≫ eqToHom hunit.symm) ≫ eqToHom hunit := by rw [Category.assoc]
          _ = m.isTerminalTensorUnit.from X ≫ eqToHom hunit := by rw [h1]
      rw [htfrom]
      have hcomp : m.toMonoidalCategory.tensorHom (m.isTerminalTensorUnit.from X ≫ eqToHom hunit) (𝟙 Y) =
          m.toMonoidalCategory.tensorHom (m.isTerminalTensorUnit.from X) (𝟙 Y) ≫
            m.toMonoidalCategory.tensorHom (eqToHom hunit) (𝟙 Y) := by
        rw [m.toMonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      rw [hcomp, ← h_whiskerRight_m]
      have hmsnd := m.snd_def X Y
      have hmsnd' : m.toMonoidalCategory.whiskerRight (m.isTerminalTensorUnit.from X) Y =
          m.snd X Y ≫ (m.toMonoidalCategory.leftUnitor Y).inv := by
        rw [hmsnd, Category.assoc]
        simp
      rw [hmsnd']
      simp [Category.assoc]
    exact isLimit_binaryFan_comp_iso (m.tensorProductIsBinaryProduct X Y)
      (eqToIso (htensor X Y).symm) φ ψ hfst_eq hsnd_eq
  refine ⟨
    { toMonoidalCategory := n
      isTerminalTensorUnit := t
      fst := fst'
      snd := snd'
      fst_def := fun _ _ => rfl
      snd_def := fun _ _ => rfl
      tensorProductIsBinaryProduct := h_isLimit }, rfl⟩

end OMA.S_mo_344767

theorem OMA.solution : type_of% @OMA.S_mo_344767.main :=
  ⟨OMA.S_mo_344767.canChangeCoherence_true, fun _ _ m n h =>
    OMA.S_mo_344767.cartesian_of_sameTensor m n h⟩
