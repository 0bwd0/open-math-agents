import OMAStatements.S_mo_156626
import Mathlib

namespace OMA.P156626

open CategoryTheory OMA.S_mo_156626

universe u

variable {b : Bool}

abbrev mk {G H : ScopedGroup.{u} b} (φ : G.obj →* H.obj) : G ⟶ H :=
  ObjectProperty.homMk (GrpCat.ofHom φ)

theorem hext {G H : ScopedGroup.{u} b} {f g : G ⟶ H} (h : ∀ x, f.hom.hom x = g.hom.hom x) :
    f = g := by
  apply ObjectProperty.hom_ext
  ext x
  exact h x

theorem app {G H : ScopedGroup.{u} b} {f g : G ⟶ H} (h : f = g) (x : G.obj) :
    f.hom.hom x = g.hom.hom x := by
  rw [h]

theorem comp_app {G H K : ScopedGroup.{u} b} (f : G ⟶ H) (g : H ⟶ K) (x : G.obj) :
    (f ≫ g).hom.hom x = g.hom.hom (f.hom.hom x) := rfl

theorem mk_app {G H : ScopedGroup.{u} b} (φ : G.obj →* H.obj) (x : G.obj) :
    (mk φ).hom.hom x = φ x := rfl

theorem W_iff {G H : ScopedGroup.{u} b} (f : G ⟶ H) :
    finiteIndexInclusions.{u} b f ↔
      Function.Injective f.hom.hom ∧ f.hom.hom.range.FiniteIndex := Iff.rfl

theorem fi_comap {G H : Type*} [Group G] [Group H] (K : Subgroup H) [K.FiniteIndex]
    (φ : G →* H) : (K.comap φ).FiniteIndex := by
  have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := K) (K := φ.range)
  rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
  exact Subgroup.relIndex_ne_zero

theorem W_id (G : ScopedGroup.{u} b) : finiteIndexInclusions.{u} b (𝟙 G) := by
  refine ⟨fun x y h => h, ?_⟩
  have : (𝟙 G : G ⟶ G).hom.hom.range = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  rw [this]
  infer_instance

theorem W_comp {G H K : ScopedGroup.{u} b} (f : G ⟶ H) (g : H ⟶ K)
    (hf : finiteIndexInclusions.{u} b f) (hg : finiteIndexInclusions.{u} b g) :
    finiteIndexInclusions.{u} b (f ≫ g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨fun x y h => hf1 (hg1 h), ?_⟩
  have e : (f ≫ g).hom.hom.range = f.hom.hom.range.map g.hom.hom := by
    ext z
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f.hom.hom x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  rw [e, Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective _ hg1]
  exact Nat.mul_ne_zero hf2.index_ne_zero hg2.index_ne_zero

theorem W_of_comp {G H K : ScopedGroup.{u} b} (a : G ⟶ H) (s : H ⟶ K)
    (hs : Function.Injective s.hom.hom) (has : finiteIndexInclusions.{u} b (a ≫ s)) :
    finiteIndexInclusions.{u} b a := by
  obtain ⟨h1, h2⟩ := has
  refine ⟨fun x y h => h1 (by rw [comp_app, comp_app, h]), ?_⟩
  have hle : (a ≫ s).hom.hom.range.comap s.hom.hom ≤ a.hom.hom.range := by
    rintro y ⟨x, hx⟩
    exact ⟨x, hs ((comp_app a s x).symm.trans hx)⟩
  have := fi_comap (a ≫ s).hom.hom.range s.hom.hom
  exact Subgroup.finiteIndex_of_le hle

instance isMult : (finiteIndexInclusions.{u} b).IsMultiplicative where
  id_mem G := W_id G
  comp_mem f g hf hg := W_comp f g hf hg

instance hrc : (finiteIndexInclusions.{u} b).HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨hs1, hs2⟩ := φ.hs
    let K : Subgroup X.obj := φ.s.hom.hom.range.comap φ.f.hom.hom
    have hK : K.FiniteIndex := fi_comap _ _
    let e := MonoidHom.ofInjective hs1
    let g : K →* Y.obj := e.symm.toMonoidHom.comp
      ((φ.f.hom.hom.comp K.subtype).codRestrict φ.s.hom.hom.range (fun x => x.2))
    refine ⟨⟨(mk K.subtype : scopedSubgroup X K hK ⟶ X), ?_,
      (mk g : scopedSubgroup X K hK ⟶ Y)⟩, ?_⟩
    · refine ⟨Subtype.val_injective, ?_⟩
      change K.subtype.range.FiniteIndex
      rw [Subgroup.range_subtype]
      exact hK
    · apply hext
      intro x
      change φ.f.hom.hom x.1 = φ.s.hom.hom (e.symm ⟨φ.f.hom.hom x.1, x.2⟩)
      rw [MonoidHom.apply_ofInjective_symm]
  ext X Y Y' f₁ f₂ s hs h := by
    refine ⟨X, 𝟙 X, W_id X, ?_⟩
    have : f₁ = f₂ := hext fun x => hs.1 (app h x)
    rw [this]

theorem part2 (G H : ScopedGroup.{u} b)
    (m : (finiteIndexInclusions.{u} b).Q.obj G ⟶ (finiteIndexInclusions.{u} b).Q.obj H) :
    ∃ f : VirtualHom G.obj H.obj, f.localize (G := G) (H := H) = m := by
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction (finiteIndexInclusions.{u} b).Q
    (finiteIndexInclusions.{u} b) m
  obtain ⟨hs1, hs2⟩ := φ.hs
  let e := MonoidHom.ofInjective hs1
  let f : VirtualHom G.obj H.obj := ⟨φ.s.hom.hom.range, hs2, φ.f.hom.hom.comp e.symm.toMonoidHom⟩
  refine ⟨f, ?_⟩
  unfold VirtualHom.localize
  rw [MorphismProperty.RightFraction.map_eq_iff]
  let t₁ : φ.X' ⟶ (f.fraction (G := G) (H := H)).X' := mk e.toMonoidHom
  have e1 : t₁ ≫ (f.fraction (G := G) (H := H)).s = 𝟙 _ ≫ φ.s := by
    apply hext
    intro x
    exact MonoidHom.ofInjective_apply hs1
  refine ⟨φ.X', t₁, 𝟙 _, e1, ?_, ?_⟩
  · apply hext
    intro x
    change φ.f.hom.hom (e.symm (e x)) = φ.f.hom.hom x
    rw [MulEquiv.symm_apply_apply]
  · rw [W_iff, e1, Category.id_comp]
    exact ⟨hs1, hs2⟩

theorem part3 (G H : ScopedGroup.{u} b) (f g : VirtualHom G.obj H.obj) :
    f.localize (G := G) (H := H) = g.localize (G := G) (H := H) ↔ f.Agree g := by
  unfold VirtualHom.localize
  rw [MorphismProperty.RightFraction.map_eq_iff]
  constructor
  · rintro ⟨Z, t₁, t₂, h1, h2, ⟨hW1, hW2⟩⟩
    refine ⟨(t₁ ≫ (f.fraction (G := G) (H := H)).s).hom.hom.range, hW2, ?_, ?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (t₁.hom.hom z).2
    · rintro _ ⟨z, rfl⟩
      rw [app h1 z]
      exact (t₂.hom.hom z).2
    · rintro ⟨_, ⟨z, rfl⟩⟩
      have e1 := app h1 z
      have e2 := app h2 z
      calc f.hom _ = f.hom (t₁.hom.hom z) := rfl
        _ = g.hom (t₂.hom.hom z) := e2
        _ = g.hom _ := congrArg g.hom (Subtype.ext (by exact e1.symm))
  · rintro ⟨K, hK, hf, hg, h⟩
    let t₁ : scopedSubgroup G K hK ⟶ (f.fraction (G := G) (H := H)).X' :=
      mk (Subgroup.inclusion hf)
    let t₂ : scopedSubgroup G K hK ⟶ (g.fraction (G := G) (H := H)).X' :=
      mk (Subgroup.inclusion hg)
    refine ⟨scopedSubgroup G K hK, t₁, t₂, ?_, ?_, ?_⟩
    · apply hext
      intro x
      rfl
    · apply hext
      intro x
      exact h x
    · have : t₁ ≫ (f.fraction (G := G) (H := H)).s = mk K.subtype := by
        apply hext
        intro x
        rfl
      rw [W_iff, this]
      refine ⟨Subtype.val_injective, ?_⟩
      change K.subtype.range.FiniteIndex
      rw [Subgroup.range_subtype]
      exact hK

theorem part4 (G H K : ScopedGroup.{u} b) (f : VirtualHom G.obj H.obj)
    (g : VirtualHom H.obj K.obj) :
    ∃ h : VirtualHom G.obj K.obj, f.Composes g h ∧
      h.localize (G := G) (H := K) =
        f.localize (G := G) (H := H) ≫ g.localize (G := H) (H := K) := by
  have := f.finiteIndex
  have := g.finiteIndex
  let L : Subgroup f.domain := g.domain.comap f.hom
  have hL : L.FiniteIndex := fi_comap _ _
  let D : Subgroup G.obj := L.map f.domain.subtype
  have hDf : D ≤ f.domain := Subgroup.map_subtype_le L
  have hD : D.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_of_injective _ Subtype.val_injective,
      Subgroup.range_subtype]
    exact Nat.mul_ne_zero hL.index_ne_zero f.finiteIndex.index_ne_zero
  have hmem : ∀ x : D, f.hom (Subgroup.inclusion hDf x) ∈ g.domain := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact hy
  let β : D →* g.domain := (f.hom.comp (Subgroup.inclusion hDf)).codRestrict g.domain hmem
  let h : VirtualHom G.obj K.obj := ⟨D, hD, g.hom.comp β⟩
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · intro x
    show x ∈ D ↔ _
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  · intro x hx hy
    rfl
  · let a : (h.fraction (G := G) (H := K)).X' ⟶ (f.fraction (G := G) (H := H)).X' :=
      mk (Subgroup.inclusion hDf)
    let bb : (h.fraction (G := G) (H := K)).X' ⟶ (g.fraction (G := H) (H := K)).X' := mk β
    have e1 : a ≫ (f.fraction (G := G) (H := H)).s = (h.fraction (G := G) (H := K)).s :=
      hext fun x => rfl
    have e2 : a ≫ (f.fraction (G := G) (H := H)).f = bb ≫ (g.fraction (G := H) (H := K)).s :=
      hext fun x => rfl
    have e3 : bb ≫ (g.fraction (G := H) (H := K)).f = (h.fraction (G := G) (H := K)).f :=
      hext fun x => rfl
    simp only [VirtualHom.localize, MorphismProperty.RightFraction.map]
    rw [IsIso.inv_comp_eq, ← e1, ← e3]
    simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, e2, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]

theorem part5 : ¬ (finiteIndexInclusions.{u} b).HasTwoOutOfThreeProperty := by
  intro h
  let T : ScopedGroup.{u} b := ⟨GrpCat.of PUnit.{u+1}, fun _ => (inferInstance : Group.FG PUnit.{u+1})⟩
  let P : ScopedGroup.{u} b := ⟨GrpCat.of (Equiv.Perm (ULift.{u} Bool)),
    fun _ => (inferInstance : Group.FG (Equiv.Perm (ULift.{u} Bool)))⟩
  let f : T ⟶ P := mk 1
  let g : P ⟶ T := mk 1
  have hf : finiteIndexInclusions.{u} b f := by
    refine ⟨fun x y _ => Subsingleton.elim (α := PUnit.{u+1}) x y, ?_⟩
    have : Finite (Equiv.Perm (ULift.{u} Bool)) := inferInstance
    exact Subgroup.finiteIndex_of_finite (G := Equiv.Perm (ULift.{u} Bool))
  have hfg : finiteIndexInclusions.{u} b (f ≫ g) := by
    refine ⟨fun x y _ => Subsingleton.elim (α := PUnit.{u+1}) x y, ?_⟩
    exact Subgroup.finiteIndex_of_finite (G := PUnit.{u+1})
  have hg := MorphismProperty.of_precomp (finiteIndexInclusions.{u} b) f g hf hfg
  have := hg.1 (show g.hom.hom (Equiv.swap (ULift.up true) (ULift.up false)) = g.hom.hom 1 from rfl)
  have h2 := congrArg (fun σ : Equiv.Perm (ULift.{u} Bool) => σ (ULift.up true)) this
  simp at h2

end OMA.P156626

open OMA.P156626 in
theorem OMA.solution : type_of% @OMA.S_mo_156626.main := by
  intro b
  dsimp only
  exact ⟨inferInstance, part2, part3, part4, part5⟩
