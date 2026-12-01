import OMAStatements.S_mo_379036
import Mathlib

open OMA.S_mo_379036

private lemma henselianLocalRing_padicInt2 : HenselianLocalRing ℤ_[2] := by
  refine ⟨fun f _ a₀ hf hf' => ?_⟩
  have h1 : ‖f.eval a₀‖ < 1 :=
    PadicInt.not_isUnit_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hf)
  have h2 : ‖f.derivative.eval a₀‖ = 1 :=
    PadicInt.isUnit_iff.mp hf'
  have hlt : ‖f.aeval a₀‖ < ‖f.derivative.aeval a₀‖ ^ 2 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply, h2] using h1
  obtain ⟨z, hz1, hz2, _, _⟩ := hensels_lemma (p := 2) (F := f) (a := a₀) hlt
  refine ⟨z, ?_, ?_⟩
  · simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hz1
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.not_isUnit_iff]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply, h2] using hz2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro H
  have : HenselianLocalRing ℤ_[2] := henselianLocalRing_padicInt2
  let r : Polynomial ℤ_[2] := 1 + Polynomial.C (2 : ℤ_[2]) * Polynomial.X
  let S := Localization.Away r
  let f : Polynomial ℤ_[2] →ₐ[ℤ_[2]] S := IsScalarTower.toAlgHom ℤ_[2] (Polynomial ℤ_[2]) S
  have hSmooth : f.toRingHom.Smooth := by
    change (algebraMap (Polynomial ℤ_[2]) S).Smooth
    exact RingHom.Smooth.holdsForLocalizationAway S r
  have hFT_RS : Algebra.FiniteType (Polynomial ℤ_[2]) S := by
    have hFP : (algebraMap (Polynomial ℤ_[2]) S).FinitePresentation := hSmooth.finitePresentation
    have : Algebra.FinitePresentation (Polynomial ℤ_[2]) S :=
      (RingHom.finitePresentation_algebraMap).mp hFP
    infer_instance
  have hFT_AS : Algebra.FiniteType ℤ_[2] S :=
    Algebra.FiniteType.trans (R := ℤ_[2]) (S := Polynomial ℤ_[2]) (A := S) inferInstance hFT_RS
  have hSectionMod :
      ∃ g₀ : (S ⧸ (IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] S)) →+*
          (Polynomial ℤ_[2] ⧸
            (IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] (Polynomial ℤ_[2]))),
        g₀.comp (inducedQuotientMap f) = RingHom.id _ := by
    let m := IsLocalRing.maximalIdeal ℤ_[2]
    let mR := m.map (algebraMap ℤ_[2] (Polynomial ℤ_[2]))
    let mS := m.map (algebraMap ℤ_[2] S)
    have h2m : (2 : ℤ_[2]) ∈ m := by
      dsimp only [m]
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hr_sub : r - 1 ∈ mR := by
      have h : r - 1 = algebraMap ℤ_[2] (Polynomial ℤ_[2]) 2 * Polynomial.X := by
        simp [r, Polynomial.algebraMap_eq]
      rw [h]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap ℤ_[2] (Polynomial ℤ_[2])) h2m)
    have hr_mk : Ideal.Quotient.mk mR r = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk mR), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hr_sub
    have hunit : IsUnit (Ideal.Quotient.mk mR r) := by
      rw [hr_mk]
      exact isUnit_one
    let φ : S →+* Polynomial ℤ_[2] ⧸ mR := Localization.awayLift (Ideal.Quotient.mk mR) r hunit
    have hφ_comp : ∀ x : Polynomial ℤ_[2], φ (algebraMap (Polynomial ℤ_[2]) S x) =
        Ideal.Quotient.mk mR x := by
      intro x
      exact IsLocalization.lift_eq (M := Submonoid.powers r) _ x
    have hker : ∀ s ∈ mS, φ s = 0 := by
      intro s hs
      have hle : mS ≤ RingHom.ker φ := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change φ (algebraMap ℤ_[2] S a) = 0
        rw [IsScalarTower.algebraMap_apply ℤ_[2] (Polynomial ℤ_[2]) S a, hφ_comp,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_map_of_mem (algebraMap ℤ_[2] (Polynomial ℤ_[2])) ha
      exact hle hs
    refine ⟨Ideal.Quotient.lift mS φ hker, ?_⟩
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x => ?_
    change Ideal.Quotient.lift mS φ hker (inducedQuotientMap f (Ideal.Quotient.mk mR x)) =
      Ideal.Quotient.mk mR x
    dsimp only [inducedQuotientMap, mR, mS, m]
    rw [Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
    exact hφ_comp x
  obtain ⟨g, hg⟩ := H ℤ_[2] (Polynomial ℤ_[2]) S f hSmooth hSectionMod
  have hunit_fr : IsUnit (f r) :=
    IsLocalization.Away.algebraMap_isUnit r
  have hunit_r : IsUnit r := by
    have h1 : IsUnit (g (f r)) := hunit_fr.map g.toRingHom
    have h2 : g (f r) = r := AlgHom.congr_fun hg r
    rwa [h2] at h1
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hunit_r
  have hcoeff := congrArg (fun p : Polynomial ℤ_[2] => p.coeff 1) hc
  simp [r, Polynomial.coeff_one] at hcoeff
