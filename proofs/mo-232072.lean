import OMAStatements.S_mo_232072
import Mathlib

namespace OMA.W224C

open MvPolynomial Topology

noncomputable def ι {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  MvPolynomial.pointToPoint (k := ℂ) x

theorem mem_ι {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    p ∈ (ι x).asIdeal ↔ aeval x p = 0 :=
  MvPolynomial.mem_vanishingIdeal_singleton_iff x p

theorem pre_zeroLocus {n : ℕ} (s : Set (MvPolynomial (Fin n) ℂ)) :
    ι ⁻¹' PrimeSpectrum.zeroLocus s = MvPolynomial.zeroLocus ℂ (Ideal.span s) := by
  rw [MvPolynomial.zeroLocus_span]
  ext x
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.subset_def, SetLike.mem_coe,
    mem_ι, Set.mem_ofPred_eq]

theorem isConstructible_zeroLocus {n : ℕ} (s : Set (MvPolynomial (Fin n) ℂ)) :
    IsConstructible (PrimeSpectrum.zeroLocus s) := by
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (Ideal.span s) : (Ideal.span s).FG)
  have : PrimeSpectrum.zeroLocus s = PrimeSpectrum.zeroLocus (t : Set _) := by
    rw [← PrimeSpectrum.zeroLocus_span s, ← ht, PrimeSpectrum.zeroLocus_span]
  rw [this, ← isConstructible_compl]
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl t.finite_toSet).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

theorem lift {n : ℕ} (S : Set (Fin n → ℂ)) (hS : OMA.S_mo_232072.IsZariskiConstructible S) :
    ∃ T : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)), IsConstructible T ∧ ι ⁻¹' T = S := by
  unfold OMA.S_mo_232072.IsZariskiConstructible at hS
  induction hS using BooleanSubalgebra.closure_bot_sup_induction with
  | mem x hx =>
    obtain ⟨I, rfl⟩ := hx
    refine ⟨PrimeSpectrum.zeroLocus I, isConstructible_zeroLocus _, ?_⟩
    rw [pre_zeroLocus, Ideal.span_eq]
  | bot => exact ⟨∅, IsConstructible.empty, rfl⟩
  | sup x _ y _ hx hy =>
    obtain ⟨T, hT, rfl⟩ := hx
    obtain ⟨U, hU, rfl⟩ := hy
    exact ⟨T ∪ U, hT.union hU, rfl⟩
  | compl x _ hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    exact ⟨Tᶜ, isConstructible_compl.mpr hT, rfl⟩

theorem zc_zeroLocus {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) :
    OMA.S_mo_232072.IsZariskiConstructible (MvPolynomial.zeroLocus ℂ I) :=
  BooleanSubalgebra.subset_closure ⟨I, rfl⟩

theorem down {m : ℕ} (T : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))) (hT : IsConstructible T) :
    OMA.S_mo_232072.IsZariskiConstructible (ι ⁻¹' T) := by
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  clear hT
  unfold PrimeSpectrum.ConstructibleSetData.toSet OMA.S_mo_232072.IsZariskiConstructible
  induction D using Finset.induction_on with
  | empty => simpa using (BooleanSubalgebra.bot_mem (L := BooleanSubalgebra.closure
      {Z : Set (Fin m → ℂ) | ∃ I : Ideal (MvPolynomial (Fin m) ℂ),
        Z = MvPolynomial.zeroLocus ℂ I}))
  | insert C D _ ih =>
    rw [Finset.set_biUnion_insert, Set.preimage_union]
    refine BooleanSubalgebra.supClosed _ ?_ ih
    rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.preimage_sdiff, pre_zeroLocus,
      pre_zeroLocus]
    exact BooleanSubalgebra.sdiff_mem (zc_zeroLocus _) (zc_zeroLocus _)

theorem ι_inj {n : ℕ} (x y : Fin n → ℂ) (h : ι x = ι y) : x = y := by
  funext i
  have h1 : (X i - C (y i) : MvPolynomial (Fin n) ℂ) ∈ (ι y).asIdeal := by
    rw [mem_ι]; simp
  rw [← h, mem_ι] at h1
  simpa [sub_eq_zero] using h1

theorem comap_ι {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    PrimeSpectrum.comap (bind₁ P).toRingHom (ι x) = ι (fun j => aeval x (P j)) := by
  ext p
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_ι, mem_ι]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_bind₁]

theorem closed_point {n : ℕ} (q : PrimeSpectrum (MvPolynomial (Fin n) ℂ))
    (hq : q ∈ closedPoints _) : ∃ x, q = ι x := by
  rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal,
    MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton] at hq
  obtain ⟨x, hx⟩ := hq
  exact ⟨x, PrimeSpectrum.ext hx⟩

theorem has_closed_point {n : ℕ} (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)))
    (hZ : IsConstructible Z) (hne : Z.Nonempty) : ∃ x, ι x ∈ Z := by
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hZ
  obtain ⟨q, hq⟩ := hne
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hq
  obtain ⟨C, hC, hqC⟩ := hq
  have hlc : IsLocallyClosed C.toSet := by
    rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.sdiff_eq, Set.inter_comm]
    exact ⟨_, _, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl,
      PrimeSpectrum.isClosed_zeroLocus _, rfl⟩
  obtain ⟨q', hq'C, hq'⟩ := nonempty_inter_closedPoints ⟨q, hqC⟩ hlc
  obtain ⟨x, rfl⟩ := closed_point q' hq'
  refine ⟨x, ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
  exact ⟨C, hC, hq'C⟩

theorem main_aux (n m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℂ) (S : Set (Fin n → ℂ))
    (hS : OMA.S_mo_232072.IsZariskiConstructible S) :
    OMA.S_mo_232072.IsZariskiConstructible ((fun x j => MvPolynomial.eval x (P j)) '' S) := by
  obtain ⟨T, hT, rfl⟩ := lift S hS
  set φ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ := (bind₁ P).toRingHom with hφ
  have hfp : φ.FinitePresentation := by
    rw [← RingHom.FinitePresentation.of_finiteType]
    have h1 : (φ.comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).FiniteType := by
      have : φ.comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) =
          algebraMap ℂ (MvPolynomial (Fin n) ℂ) := by
        rw [hφ]; exact (bind₁ P).comp_algebraMap
      rw [this]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact RingHom.FiniteType.of_comp_finiteType h1
  have himg := PrimeSpectrum.isConstructible_comap_image hfp hT
  have key : (fun x j => MvPolynomial.eval x (P j)) '' (ι ⁻¹' T) =
      ι ⁻¹' (PrimeSpectrum.comap φ '' T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ι x, hx, ?_⟩
      rw [hφ, comap_ι]
      rfl
    · rintro ⟨q, hqT, hq⟩
      let F := PrimeSpectrum.zeroLocus (φ '' (ι y).asIdeal)
      have hZ : IsConstructible (T ∩ F) := hT.inter (isConstructible_zeroLocus _)
      have hne : (T ∩ F).Nonempty := by
        refine ⟨q, hqT, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have : p ∈ (PrimeSpectrum.comap φ q).asIdeal := by rw [hq]; exact hp
        exact this
      obtain ⟨x, hxT, hxF⟩ := has_closed_point _ hZ hne
      refine ⟨x, hxT, ?_⟩
      apply ι_inj
      have e := comap_ι P x
      rw [← hφ] at e
      have e2 : (fun j => aeval x (P j)) = fun j => MvPolynomial.eval x (P j) := rfl
      show ι (fun j => MvPolynomial.eval x (P j)) = ι y
      rw [← e2, ← e]
      symm
      apply PrimeSpectrum.ext
      have hmax : (ι y).asIdeal.IsMaximal := by
        show (MvPolynomial.vanishingIdeal ℂ {y} : Ideal (MvPolynomial (Fin m) ℂ)).IsMaximal
        infer_instance
      apply hmax.eq_of_le (PrimeSpectrum.comap φ (ι x)).isPrime.ne_top
      intro p hp
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      exact hxF ⟨p, hp, rfl⟩
  rw [key]
  exact down _ himg

end OMA.W224C

theorem OMA.solution : type_of% @OMA.S_mo_232072.main := OMA.W224C.main_aux
