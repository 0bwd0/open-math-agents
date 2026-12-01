import OMAStatements.S_mo_415040
import Mathlib

open CategoryTheory CategoryTheory.Limits

private lemma pushout_desc_mono_and_iso {C : Type*} [Category C] [Abelian C]
    {M : C} (S T : Subobject M)
    {Q : C} {iS : (S : C) ⟶ Q} {iT : (T : C) ⟶ Q}
    (hpo : IsPushout (Subobject.ofLE (S ⊓ T) S inf_le_left)
      (Subobject.ofLE (S ⊓ T) T inf_le_right) iS iT)
    (k : Q ⟶ ((S ⊔ T : Subobject M) : C))
    (hkS : iS ≫ k = Subobject.ofLE S (S ⊔ T) le_sup_left)
    (hkT : iT ≫ k = Subobject.ofLE T (S ⊔ T) le_sup_right) :
    Mono k ∧ IsIso k := by
  let kM : Q ⟶ M := k ≫ (S ⊔ T).arrow
  have hkMS : iS ≫ kM = S.arrow := by
    simp [kM, ← Category.assoc, hkS]
  have hkMT : iT ≫ kM = T.arrow := by
    simp [kM, ← Category.assoc, hkT]
  have : Mono kM :=
    hpo.mono_of_isPullback_of_mono (Subobject.inf_isPullback S T) kM hkMS hkMT
  have hk_mono : Mono k := mono_of_mono k (S ⊔ T).arrow
  have hS : S ≤ Subobject.mk kM := Subobject.le_mk_of_comm iS hkMS
  have hT : T ≤ Subobject.mk kM := Subobject.le_mk_of_comm iT hkMT
  have hST : S ⊔ T ≤ Subobject.mk kM := sup_le hS hT
  let invk : ((S ⊔ T : Subobject M) : C) ⟶ Q := Subobject.ofLEMk (S ⊔ T) kM hST
  have hinv_k : invk ≫ k = 𝟙 _ := by
    rw [← cancel_mono (S ⊔ T).arrow, Category.assoc, Category.id_comp]
    exact Subobject.ofLEMk_comp hST
  have hk_inv : k ≫ invk = 𝟙 _ := by
    rw [← cancel_mono kM, Category.assoc, Category.id_comp]
    change k ≫ Subobject.ofLEMk (S ⊔ T) kM hST ≫ kM = kM
    rw [Subobject.ofLEMk_comp]
  exact ⟨hk_mono, ⟨⟨invk, hk_inv, hinv_k⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_415040.main := by
  intro C _ _ M S T
  have hcomm :
      Subobject.ofLE (S ⊓ T) S inf_le_left ≫ Subobject.ofLE S (S ⊔ T) le_sup_left =
      Subobject.ofLE (S ⊓ T) T inf_le_right ≫ Subobject.ofLE T (S ⊔ T) le_sup_right := by
    rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_comp_ofLE]
  refine ⟨?_, ?_, ?_⟩
  · have hpbM := Subobject.inf_isPullback S T
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm
      (fun s => hpbM.lift s.fst s.snd (by
        have hs := congrArg (· ≫ (S ⊔ T).arrow) s.condition
        simpa [Category.assoc] using hs))
      (fun s => hpbM.lift_fst _ _ _)
      (fun s => hpbM.lift_snd _ _ _)
      (fun s m hm₁ hm₂ => hpbM.hom_ext
        (by rw [hm₁, hpbM.lift_fst])
        (by rw [hm₂, hpbM.lift_snd])))
  · let f := Subobject.ofLE (S ⊓ T) S inf_le_left
    let g := Subobject.ofLE (S ⊓ T) T inf_le_right
    let r := Subobject.ofLE S (S ⊔ T) le_sup_left
    let b := Subobject.ofLE T (S ⊔ T) le_sup_right
    let k : pushout f g ⟶ ((S ⊔ T : Subobject M) : C) := pushout.desc r b hcomm
    have hk : Mono k ∧ IsIso k :=
      pushout_desc_mono_and_iso S T (IsPushout.of_hasPushout f g) k
        (pushout.inl_desc r b hcomm) (pushout.inr_desc r b hcomm)
    have : IsIso k := hk.2
    refine IsPushout.of_iso_pushout ⟨hcomm⟩ (asIso k).symm ?_ ?_
    · simp [IsIso.comp_inv_eq]
      exact (pushout.inl_desc r b hcomm).symm
    · simp [IsIso.comp_inv_eq]
      exact (pushout.inr_desc r b hcomm).symm
  · intro Q iS iT hpo k hkS hkT
    exact pushout_desc_mono_and_iso S T hpo k hkS hkT
