import OMAStatements.S_mo_281351
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_281351

theorem OMA.solution : type_of% @OMA.S_mo_281351.main := by
  intro D C _ _ F G _ a B I q _ _
  let e := a.counit.app B
  let f := F.map q
  have compat {X : C} (h : B ⟶ X) (p : F.obj I ⟶ X) :
      e ≫ h = f ≫ p ↔ G.map h = q ≫ a.homEquiv I X p := by
    rw [← (a.homEquiv (G.obj B) X).injective.eq_iff]
    simp [e, f, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  let Q := pushout.inl e f
  let P := pushout.inr e f
  refine ⟨_, Q, ⟨_, ((compat Q P).mp pushout.condition).symm⟩, ?_⟩
  intro X h ha
  obtain ⟨k, hk⟩ := ha
  let p := (a.homEquiv I X).symm k
  have w : e ≫ h = f ≫ p := (compat h p).mpr (by simpa [p] using hk.symm)
  refine ⟨pushout.desc h p w, by dsimp [Q]; rw [pushout.inl_desc], ?_⟩
  intro m hm
  apply pushout.hom_ext
  · rw [pushout.inl_desc]; exact hm
  · rw [pushout.inr_desc]
    apply (a.homEquiv I X).injective
    apply (cancel_epi q).mp
    rw [← (compat h (P ≫ m)).mp ?_, ← (compat h p).mp w]
    rw [← hm, ← Category.assoc, ← Category.assoc, pushout.condition]
