import OMAStatements.S_mo_232044
import Mathlib
open CategoryTheory OMA.S_mo_232044
theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f _
  rw [AddMonoidHom.ker_eq_bot_iff, AddMonoidHom.range_eq_top]
  constructor
  · rintro ⟨e, rfl⟩
    have h₁ := HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId
    have h₂ := HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId
    rw [(Q R).map_comp, (Q R).map_id C] at h₁
    rw [(Q R).map_comp, (Q R).map_id D] at h₂
    constructor
    · intro a b h
      change a ≫ (Q R).map e.hom = b ≫ (Q R).map e.hom at h
      simpa only [Category.assoc, h₁, Category.comp_id] using congrArg (fun x => x ≫ (Q R).map e.inv) h
    · intro b
      refine ⟨b ≫ (Q R).map e.inv, ?_⟩
      change (b ≫ (Q R).map e.inv) ≫ (Q R).map e.hom = b
      rw [Category.assoc, h₂, Category.comp_id]
  · rintro ⟨hi,hs⟩
    obtain ⟨g,hg⟩ := hs (𝟙 _)
    change g ≫ (Q R).map f = 𝟙 _ at hg
    have hf : (Q R).map f ≫ g = 𝟙 _ := by
      apply hi
      change ((Q R).map f ≫ g) ≫ (Q R).map f = 𝟙 ((Q R).obj C) ≫ (Q R).map f
      rw [Category.assoc,hg, Category.id_comp, Category.comp_id]
    let i := (Q R).preimage g
    have hi' : (Q R).map i = g := (Q R).map_preimage g
    refine ⟨⟨f,i, HomotopyCategory.homotopyOfEq _ _ ?_, HomotopyCategory.homotopyOfEq _ _ ?_⟩,rfl⟩
    · rw [(Q R).map_comp, (Q R).map_id C, hi', hf]
    · rw [(Q R).map_comp, (Q R).map_id D, hi', hg]
