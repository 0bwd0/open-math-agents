import OMAStatements.S_mo_510734
import Mathlib
open CategoryTheory OMA.S_mo_510734
universe u
private def preds {C : Type u} [SmallCategory C] (c : C) : C ⥤ Type u where
  obj a := Set (a ⟶ c)
  map g := TypeCat.ofHom (fun P => {k | g ≫ k ∈ P})
  map_id := by intros; ext; simp
  map_comp := by intros; ext; simp [Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  intro C D _ _ F
  constructor
  · intro h c
    let Q := preds c
    let Y := F.leftKanExtension Q
    let e := F.leftKanExtensionUnit Q
    have inj := (mono_iff_injective (e.app c)).mp (h Q c)
    let good : Set (Y.obj (F.obj c)) := {z | ∃ P : Set (c ⟶ c), 𝟙 c ∈ P ∧ e.app c P = z}
    refine ⟨fun a t P => Y.map t (e.app a P) ∈ good, ?_, ?_⟩
    · intro a b g t P
      have hn := ConcreteCategory.congr_hom (e.naturality g) P
      change e.app b ((preds c).map g P) = Y.map (F.map g) (e.app a P) at hn
      simp only [Y.map_comp, types_comp_apply, ← hn]
      rfl
    · intro P
      simp only [Y.map_id, types_id_apply]
      constructor
      · rintro ⟨S, hs, eq⟩
        exact inj eq ▸ hs
      · intro hp
        exact ⟨P, hp, rfl⟩
  · intro hb X c
    apply (mono_iff_injective _).mpr
    intro x y eq
    obtain ⟨B, hn, hi⟩ := hb c
    let label (a : C) (z : X.obj a) : Set (a ⟶ c) := {k | X.map k z = x}
    let φ : X ⟶ F ⋙ preds (F.obj c) := {
      app := fun a => TypeCat.ofHom (fun z => {t | B a t (label a z)})
      naturality := by
        intro a b g
        apply ConcreteCategory.hom_ext
        intro z
        apply Set.ext
        intro t
        change B b t (label b (X.map g z)) ↔ B a (F.map g ≫ t) (label a z)
        rw [hn]
        have hh : label b (X.map g z) = {k | g ≫ k ∈ label a z} := by
          ext k
          simp [label, X.map_comp]
        rw [hh] }
    let m := (F.leftKanExtension X).descOfIsLeftKanExtension (F.leftKanExtensionUnit X) _ φ
    have fac := (F.leftKanExtension X).descOfIsLeftKanExtension_fac (F.leftKanExtensionUnit X) _ φ
    have exy : φ.app c x = φ.app c y := by
      rw [← fac]
      exact congrArg (fun z => m.app (F.obj c) z) eq
    have hx : B c (𝟙 _) (label c x) := (hi _).mpr (by simp [label])
    have hsame := congrArg (fun (S : Set (F.obj c ⟶ F.obj c)) => S (𝟙 (F.obj c))) exy
    have hy : B c (𝟙 _) (label c y) := Eq.mp hsame hx
    have hyx : X.map (𝟙 c) y = x := (hi _).mp hy
    simpa using hyx.symm
