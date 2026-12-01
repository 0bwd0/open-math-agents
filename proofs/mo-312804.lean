import OMAStatements.S_mo_312804
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_312804

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  constructor
  · intro C _ _ A T hA hT f s
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    have h : IsZero T := hZ.of_iso (hT.uniqueUpToIso hZ.isTerminal)
    let t : PushoutCocone f f := PushoutCocone.mk (𝟙 T) (𝟙 T) rfl
    have ht : IsColimit t := PushoutCocone.IsColimit.mk rfl (fun q => q.inl)
      (fun q => h.eq_of_src _ _) (fun q => h.eq_of_src _ _) (fun q m _ _ => h.eq_of_src _ _)
    constructor
    · rintro ⟨hs⟩
      exact h.of_iso (hs.coconePointUniqueUpToIso ht)
    · intro hs
      refine ⟨IsColimit.mk (fun q => hs.isInitial.to q.pt) ?_ ?_⟩
      · intro q j
        cases j with
        | none => exact hA.hom_ext _ _
        | some b => cases b <;> exact h.eq_of_src _ _
      · intro q m _
        exact hs.eq_of_src _ _
  · intro D _ T ht _
    constructor
    · constructor
      · intro X
        refine ⟨{ default := Under.homMk X.hom (by simp), uniq := ?_ }⟩
        intro f
        apply Under.UnderMorphism.ext
        simpa using Under.w f
      · intro X
        refine ⟨{ default := Under.homMk (ht.from X.right) (ht.hom_ext _ _), uniq := ?_ }⟩
        intro f
        apply Under.UnderMorphism.ext
        exact ht.hom_ext _ _
    · intro X x
      let f : pointedSphere T ⟶ X := Under.homMk (coprod.desc X.hom x) (coprod.inl_desc _ _)
      refine ⟨f, coprod.inr_desc _ _, ?_⟩
      intro g hg
      apply Under.UnderMorphism.ext
      apply coprod.hom_ext
      · exact (Under.w g).trans (Under.w f).symm
      · exact hg.trans (coprod.inr_desc _ _).symm
