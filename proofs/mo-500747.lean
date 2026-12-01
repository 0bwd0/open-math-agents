import OMAStatements.S_mo_500747
import Mathlib

open OMA.S_mo_500747 AlgebraicGeometry CategoryTheory

private noncomputable abbrev A1 : Scheme.{0} := Spec (.of (Polynomial ℂ))

private noncomputable def pA1 : A1 ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))

private noncomputable def ptToVal {L : Type} [Field L] [Algebra ℂ L]
    (x : PointOver pA1 L) : L :=
  (Spec.preimage x.1).hom Polynomial.X

private noncomputable def valToPt {L : Type} [Field L] [Algebra ℂ L]
    (a : L) : PointOver pA1 L :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom), by
    rw [pA1, ← Spec.map_comp]
    congr 1
    ext c
    exact (Polynomial.aeval a).commutes c⟩

private lemma ptToVal_valToPt {L : Type} [Field L] [Algebra ℂ L] (a : L) :
    ptToVal (valToPt a) = a := by
  simp [ptToVal, valToPt, Spec.preimage_map]

private lemma valToPt_ptToVal {L : Type} [Field L] [Algebra ℂ L]
    (x : PointOver pA1 L) : valToPt (ptToVal x) = x := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (ptToVal x)).toRingHom) = x.1
  rw [← Spec.map_preimage x.1]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    have hcomp := congrArg Spec.preimage x.2
    rw [Spec.preimage_comp] at hcomp
    unfold pA1 at hcomp
    rw [Spec.preimage_map, Spec.preimage_map] at hcomp
    have hc := congrArg (fun f => f.hom c) hcomp
    simpa [Polynomial.aeval_C] using hc.symm
  · simp [ptToVal]

private lemma ptToVal_mapPoint {L₁ L₂ : Type} [Field L₁] [Field L₂]
    [Algebra ℂ L₁] [Algebra ℂ L₂] (φ : L₁ →ₐ[ℂ] L₂) (x : PointOver pA1 L₁) :
    ptToVal (mapPoint φ x) = φ (ptToVal x) := by
  simp [ptToVal, mapPoint, Spec.preimage_comp, Spec.preimage_map]

private lemma valToPt_map {L₁ L₂ : Type} [Field L₁] [Field L₂]
    [Algebra ℂ L₁] [Algebra ℂ L₂] (φ : L₁ →ₐ[ℂ] L₂) (a : L₁) :
    valToPt (φ a) = mapPoint φ (valToPt a) := by
  rw [← valToPt_ptToVal (mapPoint φ (valToPt a)), ptToVal_mapPoint, ptToVal_valToPt]

private noncomputable def swap01 (L : Type) [Field L] (a : L) : L := by
  classical exact if a = 0 then 1 else if a = 1 then 0 else a

private lemma swap01_involutive (L : Type) [Field L] :
    Function.Involutive (swap01 L) := by
  intro a
  classical
  simp only [swap01]
  by_cases h0 : a = 0
  · subst h0; simp [one_ne_zero]
  · by_cases h1 : a = 1
    · subst h1; simp [one_ne_zero]
    · simp [h0, h1]

private lemma swap01_map {L₁ L₂ : Type} [Field L₁] [Field L₂]
    [Algebra ℂ L₁] [Algebra ℂ L₂] (φ : L₁ →ₐ[ℂ] L₂) (a : L₁) :
    swap01 L₂ (φ a) = φ (swap01 L₁ a) := by
  classical
  have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
  simp only [swap01]
  by_cases h0 : a = 0
  · subst h0; simp
  · have h0' : φ a ≠ 0 := fun h => h0 (hinj (by simpa using h))
    by_cases h1 : a = 1
    · subst h1; simp [one_ne_zero]
    · have h1' : φ a ≠ 1 := fun h => h1 (hinj (by simpa using h))
      simp [h0, h1, h0', h1']

private lemma isIntegral_A1 : IsIntegral A1 := by
  have : Nonempty A1 := inferInstance
  have : IsDomain Γ(A1, ⊤) :=
    (Scheme.ΓSpecIso (.of (Polynomial ℂ))).commRingCatIsoToRingEquiv.toMulEquiv.isDomain
      (Polynomial ℂ)
  exact isIntegral_of_isAffine_of_isDomain A1

private lemma formallySmooth_poly : Algebra.FormallySmooth ℂ (Polynomial ℂ) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I _ g
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (g Polynomial.X)
  refine ⟨Polynomial.aeval b, ?_⟩
  apply Polynomial.algHom_ext
  simpa using hb

private lemma smooth_pA1 : Smooth pA1 := by
  rw [pA1, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℂ (Polynomial ℂ)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨formallySmooth_poly, inferInstance⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500747.main) := by
  intro hmain
  have : IsIntegral A1 := isIntegral_A1
  have : Smooth pA1 := smooth_pA1
  have : IsSeparated pA1 := inferInstance
  have : QuasiCompact pA1 := inferInstance
  let η : ∀ (L : Type) [Field L] [Algebra ℂ L], PointOver pA1 L → PointOver pA1 L :=
    fun L _ _ x => valToPt (swap01 L (ptToVal x))
  have hη_bij : ∀ (L : Type) [Field L] [Algebra ℂ L], Function.Bijective (η L) := by
    intro L _ _
    refine Function.Involutive.bijective ?_
    intro x
    simp only [η, ptToVal_valToPt, swap01_involutive L _, valToPt_ptToVal]
  have hη_nat : ∀ (L₁ L₂ : Type) [Field L₁] [Field L₂] [Algebra ℂ L₁] [Algebra ℂ L₂]
      (φ : L₁ →ₐ[ℂ] L₂) (x : PointOver pA1 L₁),
      η L₂ (mapPoint φ x) = mapPoint φ (η L₁ x) := by
    intro L₁ L₂ _ _ _ _ φ x
    simp only [η, ptToVal_mapPoint, swap01_map, valToPt_map]
  obtain ⟨f, _, hf_pts⟩ := hmain ℂ A1 A1 pA1 pA1 η hη_bij hη_nat
  let P : Polynomial ℂ := (Spec.preimage f).hom Polynomial.X
  have hP : ∀ a : ℂ, P.eval a = swap01 ℂ a := by
    intro a
    have ha := hf_pts ℂ (valToPt a)
    have hpre := congrArg Spec.preimage ha
    rw [Spec.preimage_comp] at hpre
    have hX := congrArg (fun g => g.hom Polynomial.X) hpre
    have hlhs : (Spec.preimage (η ℂ (valToPt a)).1).hom Polynomial.X = swap01 ℂ a := by
      change ptToVal (η ℂ (valToPt a)) = swap01 ℂ a
      simp [η, ptToVal_valToPt]
    have hrhs : (Spec.preimage f ≫ Spec.preimage (valToPt a).1).hom Polynomial.X = P.eval a := by
      change (Spec.preimage (valToPt a).1).hom P = P.eval a
      rw [valToPt, Spec.preimage_map]
      simp
    exact hrhs.symm.trans (hX.symm.trans hlhs)
  have hinf : Set.Infinite {a : ℂ | P.eval a = Polynomial.X.eval a} := by
    refine ((Set.toFinite ({0, 1} : Set ℂ)).infinite_compl).mono ?_
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
    simp only [Set.mem_ofPred_eq, Polynomial.eval_X, hP a, swap01]
    classical
    simp [ha.1, ha.2]
  have hPX : P = Polynomial.X := Polynomial.eq_of_infinite_eval_eq P Polynomial.X hinf
  have h0 : P.eval 0 = 1 := by
    rw [hP 0]
    classical
    simp [swap01]
  rw [hPX, Polynomial.eval_X] at h0
  exact zero_ne_one h0
