import OMAStatements.S_mo_142923
import Mathlib
theorem OMA.phi_inj (y : Multiplicative (ℕ × ℕ))
    (h : AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ)) y = 1) :
    y = 1 := by
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℕ × ℕ, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  have h2 := congrArg Multiplicative.toAdd h
  simp at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl
theorem OMA.phi_ne : AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))
    (Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ))) =
    AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))
    (Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ))) := by
  simp

theorem OMA.powersHom_one {Z : MonCat.{0}} (z : Z) :
    (MonCat.ofHom (powersHom Z z) : MonCat.of (Multiplicative ℕ) ⟶ Z).hom
      (Multiplicative.ofAdd (1 : ℕ)) = z := (powersHom Z).symm_apply_apply z

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.mc_isZero_of_subsingleton (G : MonCat.{0}) [Subsingleton G] : IsZero G := by
  refine ⟨fun X => ⟨⟨⟨1⟩, fun f => ?_⟩⟩, fun X => ⟨⟨⟨1⟩, fun f => ?_⟩⟩⟩
  · ext x
    have : x = 1 := Subsingleton.elim _ _
    rw [this, map_one, map_one]
  · ext
    subsingleton

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.mc_eq_one_of_isZero {Z : MonCat.{0}} (hZ : IsZero Z) (z : Z) : z = 1 := by
  have h := hZ.eq_of_tgt (MonCat.ofHom (powersHom Z z) : MonCat.of (Multiplicative ℕ) ⟶ Z)
    (MonCat.ofHom 1)
  have := congrArg (fun g => g.hom (Multiplicative.ofAdd (1 : ℕ))) h
  erw [OMA.powersHom_one] at this
  exact this

open CategoryTheory CategoryTheory.Limits ZeroObject in
instance OMA.mc_hasZero : HasZeroObject MonCat.{0} :=
  ⟨⟨MonCat.of PUnit, OMA.mc_isZero_of_subsingleton _⟩⟩

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.mc_detector : IsDetector (MonCat.of (Multiplicative ℕ)) := by
  rw [isDetector_def]
  intro X Y f hf
  have hbij : Function.Bijective f.hom := by
    constructor
    · intro a b hab
      obtain ⟨h', -, huniq⟩ := hf (MonCat.ofHom (powersHom Y (f.hom a)))
      have ha := huniq (MonCat.ofHom (powersHom X a)) (by
        ext; erw [MonCat.hom_comp, MonoidHom.comp_apply, OMA.powersHom_one, OMA.powersHom_one])
      have hb := huniq (MonCat.ofHom (powersHom X b)) (by
        ext; erw [MonCat.hom_comp, MonoidHom.comp_apply, OMA.powersHom_one, OMA.powersHom_one, hab])
      have := congrArg (fun g => g.hom (Multiplicative.ofAdd (1 : ℕ))) (ha.trans hb.symm)
      erw [OMA.powersHom_one] at this
      erw [OMA.powersHom_one] at this
      exact this
    · intro y
      obtain ⟨h', hh', -⟩ := hf (MonCat.ofHom (powersHom Y y))
      refine ⟨h'.hom (Multiplicative.ofAdd (1 : ℕ)), ?_⟩
      have := congrArg (fun g => g.hom (Multiplicative.ofAdd (1 : ℕ))) hh'
      erw [MonCat.hom_comp, MonoidHom.comp_apply, OMA.powersHom_one] at this
      exact this
  have : IsIso ((forget MonCat).map f) := (isIso_iff_bijective _).mpr hbij
  exact isIso_of_reflects_iso f (forget MonCat)

open CategoryTheory CategoryTheory.Limits ZeroObject in
instance OMA.mc_wellPowered : WellPowered.{0} MonCat.{0} :=
  wellPowered_of_isDetector _ OMA.mc_detector

open CategoryTheory in
theorem OMA.e12 :
    (MonCat.ofHom (powersHom (Multiplicative (ℕ × ℕ)) (Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ)))) :
      MonCat.of (Multiplicative ℕ) ⟶ MonCat.of (Multiplicative (ℕ × ℕ))) ≫
      MonCat.ofHom (AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))) =
    (MonCat.ofHom (powersHom (Multiplicative (ℕ × ℕ)) (Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ)))) :
      MonCat.of (Multiplicative ℕ) ⟶ MonCat.of (Multiplicative (ℕ × ℕ))) ≫
      MonCat.ofHom (AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))) := by
  rw [← MonCat.ofHom_comp, ← MonCat.ofHom_comp]
  congr 1
  ext
  simp
theorem OMA.ne12 : (MonCat.ofHom (powersHom (Multiplicative (ℕ × ℕ)) (Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ)))) :
      MonCat.of (Multiplicative ℕ) ⟶ MonCat.of (Multiplicative (ℕ × ℕ))) ≠
    (MonCat.ofHom (powersHom (Multiplicative (ℕ × ℕ)) (Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ)))) :
      MonCat.of (Multiplicative ℕ) ⟶ MonCat.of (Multiplicative (ℕ × ℕ))) := by
  intro h
  have h1 := congrArg MonCat.Hom.hom h
  rw [MonCat.hom_ofHom, MonCat.hom_ofHom] at h1
  have h2 := (powersHom _).injective h1
  simp at h2

open CategoryTheory CategoryTheory.Limits ZeroObject in
set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  let _ : HasZeroMorphisms MonCat.{0} := HasZeroObject.zeroMorphismsOfZeroObject
  have hm := h MonCat.{0}
    (MonCat.ofHom (AddMonoidHom.toMultiplicative ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ))))
  generalize hf : (MonCat.ofHom (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.id ℕ).coprod (AddMonoidHom.id ℕ)))) = f at hm
  have hzero : ∀ {P Q : MonCat.{0}} (x : P), (0 : P ⟶ Q).hom x = 1 := by
    intro P Q x
    have e : (0 : P ⟶ Q) = (0 : P ⟶ (0 : MonCat.{0})) ≫ (0 : (0 : MonCat.{0}) ⟶ Q) :=
      (comp_zero).symm
    rw [e, MonCat.hom_comp, MonoidHom.comp_apply,
      OMA.mc_eq_one_of_isZero (isZero_zero MonCat.{0}) ((0 : P ⟶ (0 : MonCat.{0})).hom x),
      map_one]
  have hι : kernel.ι f = 0 := by
    ext k
    have h1 := congrArg (fun g => g.hom k) (kernel.condition f)
    simp only [MonCat.hom_comp, MonoidHom.comp_apply] at h1
    rw [hzero] at h1 ⊢
    generalize (kernel.ι f).hom k = y at h1 ⊢
    subst hf
    rw [MonCat.hom_ofHom] at h1
    exact OMA.phi_inj y h1
  have := cokernel.π_of_zero hι
  have hfm : Mono f := by
    have e : f = Abelian.coimage.π f ≫ Abelian.factorThruCoimage f := (Abelian.coimage.fac f).symm
    rw [e]; infer_instance
  subst hf
  exact OMA.ne12 ((cancel_mono _).mp OMA.e12)
