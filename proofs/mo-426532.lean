import OMAStatements.S_mo_426532
import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_426532

theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C D _ _ I J _ _ L R adj detect
  have e (A : C) : coyoneda.obj (op (L.obj A)) ≅ R ⋙ coyoneda.obj (op A) :=
    NatIso.ofComponents (fun Y => (adj.homEquiv A Y).toIso) (by
      intro Y Z f
      ext g
      exact adj.homEquiv_naturality_right g f)
  constructor
  · intro h A hA i
    letI := h i
    letI := hA i
    exact preservesColimitsOfShape_of_natIso (e A).symm
  · intro h i
    constructor
    intro K
    constructor
    intro c hc
    let s := R.mapCocone c
    let p := colimit.desc (K ⋙ R) s
    have hp : IsIso p := by
      apply detect
      intro A hA
      let F := coyoneda.obj (op A)
      letI := hA i
      letI := h A hA i
      letI : PreservesColimitsOfShape (J i) (R ⋙ F) := preservesColimitsOfShape_of_natIso (e A)
      let h₁ := isColimitOfPreserves F (colimit.isColimit (K ⋙ R))
      let h₂ := isColimitOfPreserves (R ⋙ F) hc
      have he : F.map p = (h₁.coconePointUniqueUpToIso h₂).hom := by
        apply h₁.hom_ext
        intro j
        rw [h₁.comp_coconePointUniqueUpToIso_hom h₂]
        change F.map (colimit.ι (K ⋙ R) j) ≫ F.map (colimit.desc (K ⋙ R) s) = F.map (s.ι.app j)
        rw [← F.map_comp, colimit.ι_desc]
      change IsIso (F.map p)
      rw [he]
      infer_instance
    exact ⟨@IsColimit.ofPointIso _ _ _ _ _ _ _ (colimit.isColimit (K ⋙ R)) hp⟩
