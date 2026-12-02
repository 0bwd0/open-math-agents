import OMAStatements.S_mo_44771
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  set d : M ⊞ N ⟶ A := biprod.desc f g with hd
  set e := factorThruImage d with he
  have hfac : e ≫ image.ι d = d := image.fac d
  have hpb : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
  have sq : CommSq (pullback.fst f g) (pullback.snd f g) (biprod.inl ≫ e) (biprod.inr ≫ e) := ⟨by
    rw [← cancel_mono (image.ι d)]
    simp only [Category.assoc, hfac, hd, biprod.inl_desc, biprod.inr_desc]
    exact pullback.condition⟩
  -- the short complex with g := d
  let S1 : ShortComplex C := hpb.shortComplex'
  have hS1 : S1.Exact := hpb.exact_shortComplex'
  let S2 : ShortComplex C := ShortComplex.mk (biprod.lift (pullback.fst f g) (-pullback.snd f g)) d
    (by simp [hd, pullback.condition])
  let σ : M ⊞ N ≅ M ⊞ N :=
    { hom := biprod.map (𝟙 M) (-𝟙 N)
      inv := biprod.map (𝟙 M) (-𝟙 N)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  let φ : S1 ≅ S2 := ShortComplex.isoMk (Iso.refl _) σ (Iso.refl _)
    (by
      dsimp [S1, S2, σ, CommSq.shortComplex']
      apply biprod.hom_ext <;> simp)
    (by
      dsimp [S1, S2, σ, CommSq.shortComplex']
      apply biprod.hom_ext' <;> simp [hd])
  have hS2 : S2.Exact := ShortComplex.exact_of_iso φ hS1
  let S3 : ShortComplex C := ShortComplex.mk (biprod.lift (pullback.fst f g) (-pullback.snd f g)) e
    (by rw [← cancel_mono (image.ι d)]; simp [hfac, hd, pullback.condition])
  let ψ : S3 ⟶ S2 := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι d, comm₁₂ := by simp [S3, S2], comm₂₃ := by simp [S3, S2, hfac] }
  have hS3 : S3.Exact := by
    have : Mono ψ.τ₃ := by dsimp [ψ]; infer_instance
    have : Epi ψ.τ₁ := by dsimp [ψ]; infer_instance
    have : IsIso ψ.τ₂ := by dsimp [ψ]; infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr hS2
  have : Epi S3.g := by dsimp [S3, he]; infer_instance
  have hc := hS3.gIsCokernel
  refine ⟨sq, ⟨sq.isColimitEquivIsColimitCokernelCofork.symm ?_⟩⟩
  have hde : biprod.desc (biprod.inl ≫ e) (biprod.inr ≫ e) = e := by ext <;> simp
  convert hc using 2
