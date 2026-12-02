import OMAStatements.S_mo_426901

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hinit
  let fst' : A ⨿ B ⟶ A := coprod.desc (𝟙 A) 0
  let snd' : A ⨿ B ⟶ B := coprod.desc 0 (𝟙 B)
  have total : fst' ≫ coprod.inl + snd' ≫ coprod.inr = 𝟙 (A ⨿ B) := by
    apply coprod.hom_ext
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, coprod.inl_desc, coprod.inl_desc]
      simp
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, coprod.inr_desc, coprod.inr_desc]
      simp
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  have hg' : g = (g ≫ fst') ≫ coprod.inl + (g ≫ snd') ≫ coprod.inr := by
    conv_lhs => rw [← Category.comp_id g, ← total]
    simp [Preadditive.comp_add]
  have hsum : (g ≫ fst') ≫ i + (g ≫ snd') ≫ j = 0 := by
    rw [hg', Preadditive.add_comp, Category.assoc, Category.assoc (g ≫ snd'), coprod.inl_desc,
      coprod.inr_desc] at hg
    simpa only [Category.assoc] using hg
  have hw : (g ≫ fst') ≫ i = (-(g ≫ snd')) ≫ j := by
    rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left hsum
  let u : Z ⟶ pullback i j := pullback.lift (g ≫ fst') (-(g ≫ snd')) hw
  have hu : u = 0 := hinit.isZero.eq_of_tgt _ _
  have h1 : g ≫ fst' = 0 := by
    have := pullback.lift_fst (g ≫ fst') (-(g ≫ snd')) hw
    rw [← this]; show u ≫ _ = 0; rw [hu, zero_comp]
  have h2 : g ≫ snd' = 0 := by
    have := pullback.lift_snd (g ≫ fst') (-(g ≫ snd')) hw
    have h0 : -(g ≫ snd') = 0 := by
      rw [← this]; show u ≫ _ = 0; rw [hu, zero_comp]
    exact neg_eq_zero.mp h0
  rw [hg', h1, h2, zero_comp, zero_comp, add_zero]
