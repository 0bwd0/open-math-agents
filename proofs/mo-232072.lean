import OMAStatements.S_mo_232072

namespace OMA.P_mo_232072

private noncomputable def iota (n : ℕ) (x : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩

private lemma preimage_zeroLocus_iota (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    iota n ⁻¹' PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) =
      MvPolynomial.zeroLocus ℂ I := by
  ext x
  simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, iota,
    MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  rfl

private lemma lift_to_spec {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : OMA.S_mo_232072.IsZariskiConstructible S) :
    ∃ S_spec ∈ BooleanSubalgebra.closure
      {Z : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)) |
        ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
          Z = PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ))},
      iota n ⁻¹' S_spec = S := by
  classical
  let C := BooleanSubalgebra.closure
    {Z : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ)) |
      ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
        Z = PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ))}
  let L : BooleanSubalgebra (Set (Fin n → ℂ)) :=
    { carrier := {A : Set (Fin n → ℂ) | ∃ A_spec ∈ C, iota n ⁻¹' A_spec = A}
      supClosed' := by
        rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩
        exact ⟨a' ∪ b', C.sup_mem ha' hb', Set.preimage_union⟩
      infClosed' := by
        rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩
        exact ⟨a' ∩ b', C.inf_mem ha' hb', Set.preimage_inter⟩
      bot_mem' := ⟨∅, C.bot_mem, Set.preimage_empty⟩
      compl_mem' := by
        rintro a ⟨a', ha', rfl⟩
        exact ⟨a'ᶜ, C.compl_mem ha', Set.preimage_compl⟩ }
  refine (BooleanSubalgebra.mem_closure.mp hS (L := L)) ?_
  rintro Z ⟨I, rfl⟩
  refine ⟨PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)), ?_,
    preimage_zeroLocus_iota n I⟩
  exact BooleanSubalgebra.subset_closure ⟨I, rfl⟩

private def IsSpecDNF {R : Type*} [CommRing R] (A : Set (PrimeSpectrum R)) : Prop :=
  ∃ L : Finset (Ideal R × R),
    A = ⋃ p ∈ L,
      (PrimeSpectrum.zeroLocus (p.1 : Set R) ∩
        (PrimeSpectrum.basicOpen p.2 : Set (PrimeSpectrum R)))

private lemma isSpecDNF_top {R : Type*} [CommRing R] :
    IsSpecDNF (Set.univ : Set (PrimeSpectrum R)) := by
  refine ⟨{(⊥, 1)}, ?_⟩
  ext x
  simp

private lemma isSpecDNF_bot {R : Type*} [CommRing R] :
    IsSpecDNF (∅ : Set (PrimeSpectrum R)) := by
  refine ⟨∅, ?_⟩
  simp

private lemma isSpecDNF_union {R : Type*} [CommRing R] {A B : Set (PrimeSpectrum R)}
    (hA : IsSpecDNF A) (hB : IsSpecDNF B) : IsSpecDNF (A ∪ B) := by
  classical
  rcases hA with ⟨L₁, rfl⟩
  rcases hB with ⟨L₂, rfl⟩
  refine ⟨L₁ ∪ L₂, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
  constructor
  · rintro (⟨p, hp, hxp⟩ | ⟨p, hp, hxp⟩)
    · exact ⟨p, Or.inl hp, hxp⟩
    · exact ⟨p, Or.inr hp, hxp⟩
  · rintro ⟨p, hp | hp, hxp⟩
    · exact Or.inl ⟨p, hp, hxp⟩
    · exact Or.inr ⟨p, hp, hxp⟩

private lemma isSpecDNF_inter {R : Type*} [CommRing R] {A B : Set (PrimeSpectrum R)}
    (hA : IsSpecDNF A) (hB : IsSpecDNF B) : IsSpecDNF (A ∩ B) := by
  classical
  rcases hA with ⟨L₁, rfl⟩
  rcases hB with ⟨L₂, rfl⟩
  refine ⟨(L₁ ×ˢ L₂).image (fun pq => (pq.1.1 ⊔ pq.2.1, pq.1.2 * pq.2.2)), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨⟨I₁, g₁⟩, h₁, hxI₁, hxg₁⟩, ⟨⟨I₂, g₂⟩, h₂, hxI₂, hxg₂⟩⟩
    refine ⟨(I₁ ⊔ I₂, g₁ * g₂), Finset.mem_image.mpr ⟨((I₁, g₁), (I₂, g₂)),
      Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩, ?_, ?_⟩
    · rw [PrimeSpectrum.zeroLocus_sup]
      exact ⟨hxI₁, hxI₂⟩
    · change x ∈ PrimeSpectrum.basicOpen (g₁ * g₂)
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hxg₁, hxg₂⟩
  · rintro ⟨⟨I, g⟩, hmem, hxI, hxg⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨⟨I₁, g₁⟩, ⟨I₂, g₂⟩⟩, hprod, heq⟩
    rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
    have hI : I = I₁ ⊔ I₂ := congrArg Prod.fst heq.symm
    have hg : g = g₁ * g₂ := congrArg Prod.snd heq.symm
    subst hI
    subst hg
    rw [PrimeSpectrum.zeroLocus_sup] at hxI
    change x ∈ PrimeSpectrum.basicOpen (g₁ * g₂) at hxg
    rw [PrimeSpectrum.basicOpen_mul] at hxg
    exact ⟨⟨(I₁, g₁), h₁, hxI.1, hxg.1⟩, ⟨(I₂, g₂), h₂, hxI.2, hxg.2⟩⟩

private lemma isSpecDNF_zeroLocus_compl {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsSpecDNF (PrimeSpectrum.zeroLocus (I : Set R))ᶜ := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  refine ⟨F.image (fun f => (⊥, f)), ?_⟩
  have hI_eq : (I : Set R) = (Ideal.span (F : Set R) : Set R) := congrArg SetLike.coe hF.symm
  have hI : PrimeSpectrum.zeroLocus (I : Set R) =
      ⋂ f ∈ F, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))ᶜ := by
    rw [hI_eq, PrimeSpectrum.zeroLocus_span]
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      PrimeSpectrum.mem_zeroLocus, not_not]
    rfl
  rw [hI, Set.compl_iInter₂]
  simp only [compl_compl]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and,
    PrimeSpectrum.zeroLocus_bot, Set.univ_inter]

private lemma isSpecDNF_basicOpen_compl {R : Type*} [CommRing R] (g : R) :
    IsSpecDNF (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R))ᶜ := by
  refine ⟨{(Ideal.span {g}, 1)}, ?_⟩
  ext x
  simp only [Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not,
    Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left, Set.mem_inter_iff,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  exact ⟨fun h => ⟨h, x.isPrime.one_notMem⟩, fun ⟨h, _⟩ => h⟩

private lemma isSpecDNF_compl {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A : Set (PrimeSpectrum R)} (hA : IsSpecDNF A) : IsSpecDNF Aᶜ := by
  classical
  rcases hA with ⟨L, rfl⟩
  rw [Set.compl_iUnion₂]
  induction L using Finset.induction_on with
  | empty =>
    simpa using isSpecDNF_top
  | @insert p L hp ih =>
    rw [Finset.set_biInter_insert, Set.compl_inter]
    exact isSpecDNF_inter (isSpecDNF_union (isSpecDNF_zeroLocus_compl p.1)
      (isSpecDNF_basicOpen_compl p.2)) ih

private lemma isConstructible_zeroLocus {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : Topology.IsConstructible (PrimeSpectrum.zeroLocus (I : Set R)) := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  have hI_eq : (I : Set R) = (Ideal.span (F : Set R) : Set R) := congrArg SetLike.coe hF.symm
  have hI : PrimeSpectrum.zeroLocus (I : Set R) =
      (⋃ f ∈ F, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)))ᶜ := by
    rw [hI_eq, PrimeSpectrum.zeroLocus_span, Set.compl_iUnion₂]
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      PrimeSpectrum.mem_zeroLocus, not_not]
    rfl
  rw [hI]
  apply BooleanSubalgebra.compl_mem
  clear hF hI_eq hI
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact BooleanSubalgebra.bot_mem
  | @insert f F hf ih =>
    rw [Finset.set_biUnion_insert]
    exact BooleanSubalgebra.sup_mem (PrimeSpectrum.isConstructible_basicOpen (f := f)) ih

private lemma spec_closure_constructible_and_dnf {R : Type*} [CommRing R] [IsNoetherianRing R]
    {S_spec : Set (PrimeSpectrum R)}
    (hS_spec : S_spec ∈ BooleanSubalgebra.closure
      {Z : Set (PrimeSpectrum R) | ∃ I : Ideal R, Z = PrimeSpectrum.zeroLocus (I : Set R)}) :
    Topology.IsConstructible S_spec ∧ IsSpecDNF S_spec := by
  let L : BooleanSubalgebra (Set (PrimeSpectrum R)) :=
    { carrier := {A | Topology.IsConstructible A ∧ IsSpecDNF A}
      supClosed' := fun _ ⟨ha1, ha2⟩ _ ⟨hb1, hb2⟩ =>
        ⟨BooleanSubalgebra.sup_mem ha1 hb1, isSpecDNF_union ha2 hb2⟩
      infClosed' := fun _ ⟨ha1, ha2⟩ _ ⟨hb1, hb2⟩ =>
        ⟨BooleanSubalgebra.inf_mem ha1 hb1, isSpecDNF_inter ha2 hb2⟩
      bot_mem' := ⟨BooleanSubalgebra.bot_mem, isSpecDNF_bot⟩
      compl_mem' := fun ⟨ha1, ha2⟩ =>
        ⟨BooleanSubalgebra.compl_mem ha1, isSpecDNF_compl ha2⟩ }
  exact (BooleanSubalgebra.mem_closure.mp hS_spec (L := L)) (by
    rintro Z ⟨I, rfl⟩
    exact ⟨isConstructible_zeroLocus I, ⟨{(I, 1)}, by simp⟩⟩)

private lemma preimage_constructible_iota {m : ℕ}
    {T_spec : Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))}
    (hT_spec : Topology.IsConstructible T_spec) :
    OMA.S_mo_232072.IsZariskiConstructible (iota m ⁻¹' T_spec) := by
  let C := BooleanSubalgebra.closure
    {Z : Set (Fin m → ℂ) |
      ∃ I : Ideal (MvPolynomial (Fin m) ℂ), Z = MvPolynomial.zeroLocus ℂ I}
  let L : BooleanSubalgebra (Set (PrimeSpectrum (MvPolynomial (Fin m) ℂ))) :=
    { carrier := {A | iota m ⁻¹' A ∈ C}
      supClosed' := by
        intro a ha b hb
        show iota m ⁻¹' (a ∪ b) ∈ C
        rw [Set.preimage_union]
        exact C.sup_mem ha hb
      infClosed' := by
        intro a ha b hb
        show iota m ⁻¹' (a ∩ b) ∈ C
        rw [Set.preimage_inter]
        exact C.inf_mem ha hb
      bot_mem' := by
        show iota m ⁻¹' ∅ ∈ C
        rw [Set.preimage_empty]
        exact C.bot_mem
      compl_mem' := by
        intro a ha
        show iota m ⁻¹' aᶜ ∈ C
        rw [Set.preimage_compl]
        exact C.compl_mem ha }
  refine (BooleanSubalgebra.mem_closure.mp hT_spec (L := L)) ?_
  rintro U ⟨hUopen, _⟩
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Uᶜ).mp hUopen.isClosed_compl
  have hU : U = (PrimeSpectrum.zeroLocus (Ideal.span s : Set (MvPolynomial (Fin m) ℂ)))ᶜ := by
    rw [PrimeSpectrum.zeroLocus_span, ← hs, compl_compl]
  change iota m ⁻¹' U ∈ C
  rw [hU, Set.preimage_compl, preimage_zeroLocus_iota]
  exact C.compl_mem (BooleanSubalgebra.subset_closure ⟨Ideal.span s, rfl⟩)

private lemma finitePresentation_aeval {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval P :
      MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.FinitePresentation := by
  have hftℂ : (algebraMap ℂ (MvPolynomial (Fin n) ℂ)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr Algebra.FiniteType.of_finitePresentation
  have hcomp :
      (MvPolynomial.aeval P :
        MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.comp
        (algebraMap ℂ (MvPolynomial (Fin m) ℂ)) =
      algebraMap ℂ (MvPolynomial (Fin n) ℂ) :=
    AlgHom.comp_algebraMap (MvPolynomial.aeval P)
  exact RingHom.FinitePresentation.of_finiteType.mp
    (RingHom.FiniteType.of_comp_finiteType (hcomp ▸ hftℂ))

private lemma comap_iota {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    PrimeSpectrum.comap
        (MvPolynomial.aeval P : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
        (iota n x) =
      iota m (fun j => MvPolynomial.eval x (P j)) := by
  ext p
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, iota, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval P) =
      MvPolynomial.aeval (fun j => MvPolynomial.eval x (P j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [MvPolynomial.aeval_eq_eval]
  have hp := AlgHom.congr_fun h p
  simpa [MvPolynomial.aeval_eq_eval] using congrArg (· = 0) hp

theorem main : type_of% @OMA.S_mo_232072.main := by
  intro n m P S hS
  obtain ⟨S_spec, hS_spec_closure, hS_spec_pre⟩ := lift_to_spec hS
  obtain ⟨hS_spec_constr, ⟨L, hS_spec_dnf⟩⟩ :=
    spec_closure_constructible_and_dnf hS_spec_closure
  let f : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.aeval P : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
  have hf : f.FinitePresentation := finitePresentation_aeval P
  have h_img_constr : Topology.IsConstructible (PrimeSpectrum.comap f '' S_spec) :=
    PrimeSpectrum.isConstructible_comap_image hf hS_spec_constr
  have h_eq : (fun x j => MvPolynomial.eval x (P j)) '' S =
      iota m ⁻¹' (PrimeSpectrum.comap f '' S_spec) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨iota n x, ?_, comap_iota P x⟩
      rw [← hS_spec_pre] at hxS
      exact hxS
    · rintro ⟨p_spec, hp_spec, hp_spec_eq⟩
      rw [hS_spec_dnf] at hp_spec
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop] at hp_spec
      rcases hp_spec with ⟨⟨I, g⟩, hIgL, hpI, hpg⟩
      let K : Ideal (MvPolynomial (Fin n) ℂ) :=
        I ⊔ Ideal.span (Set.range fun j : Fin m => P j - MvPolynomial.C (y j))
      have hK_le : K ≤ p_spec.asIdeal := by
        refine sup_le ?_ ?_
        · simpa [PrimeSpectrum.mem_zeroLocus] using hpI
        · rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          have hmem : MvPolynomial.X j - MvPolynomial.C (y j) ∈ (iota m y).asIdeal := by
            simp [iota, RingHom.mem_ker]
          rw [← hp_spec_eq, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hmem
          simpa [f, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] using hmem
      have hg_not_rad : g ∉ K.radical := by
        intro hrad
        obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
        have hkp : g ^ k ∈ p_spec.asIdeal := hK_le hk
        have hgp : g ∈ p_spec.asIdeal := p_spec.isPrime.mem_of_pow_mem k hkp
        exact (PrimeSpectrum.mem_basicOpen g p_spec).mp hpg hgp
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) K,
        MvPolynomial.mem_vanishingIdeal_iff] at hg_not_rad
      push Not at hg_not_rad
      obtain ⟨x, hxK, hxg⟩ := hg_not_rad
      rw [MvPolynomial.aeval_eq_eval] at hxg
      refine ⟨x, ?_, ?_⟩
      · rw [← hS_spec_pre, Set.mem_preimage, hS_spec_dnf]
        simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        refine ⟨(I, g), hIgL, ?_, ?_⟩
        · rw [PrimeSpectrum.mem_zeroLocus]
          intro p hp
          change MvPolynomial.eval x p = 0
          rw [← MvPolynomial.aeval_eq_eval]
          exact (MvPolynomial.mem_zeroLocus_iff.mp hxK) p (Ideal.mem_sup_left hp)
        · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
          simpa [iota, RingHom.mem_ker] using hxg
      · ext j
        have hj : P j - MvPolynomial.C (y j) ∈ K :=
          Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
        have hev := (MvPolynomial.mem_zeroLocus_iff.mp hxK) _ hj
        rw [MvPolynomial.aeval_eq_eval, map_sub, MvPolynomial.eval_C, sub_eq_zero] at hev
        exact hev
  rw [h_eq]
  exact preimage_constructible_iota h_img_constr

end OMA.P_mo_232072

theorem OMA.solution : type_of% @OMA.S_mo_232072.main := OMA.P_mo_232072.main
