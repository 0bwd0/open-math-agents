import OMAStatements.S_mo_201773
import Mathlib

open AlgebraicGeometry TopologicalSpace

private lemma isDomain_iff_subsingleton_minimalPrimes
    {S : Type*} [CommRing S] [IsReduced S] [Nontrivial S] :
    IsDomain S ↔ (minimalPrimes S).Subsingleton := by
  constructor
  · intro hS p hp q hq
    have hp0 : p = ⊥ := le_antisymm (hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    have hq0 : q = ⊥ := le_antisymm (hq.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    rw [hp0, hq0]
  · intro hsub
    obtain ⟨m, hm⟩ := Ideal.exists_maximal S
    have : m.IsPrime := hm.isPrime
    obtain ⟨q, hq, _⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := m) bot_le
    have hmin_eq : minimalPrimes S = {q} := by
      ext p
      exact ⟨fun hp => hsub hp hq, fun hp => by rwa [Set.mem_singleton_iff.mp hp]⟩
    have hrad_bot : (⊥ : Ideal S).radical = ⊥ := by
      ext x
      simp only [Ideal.mem_radical_iff, Ideal.mem_bot]
      exact ⟨fun ⟨n, hn⟩ => IsReduced.eq_zero x ⟨n, hn⟩, fun hx => ⟨1, by simp [hx]⟩⟩
    have hq_bot : q = ⊥ := by
      have hsInf : sInf (minimalPrimes S) = (⊥ : Ideal S).radical := Ideal.sInf_minimalPrimes
      rw [hmin_eq, csInf_singleton, hrad_bot] at hsInf
      exact hsInf
    have hbot_prime : (⊥ : Ideal S).IsPrime := by
      rw [← hq_bot]
      exact hq.1.1
    rw [← Ideal.Quotient.isDomain_iff_prime] at hbot_prime
    exact (RingEquiv.quotientBot S).toMulEquiv.isDomain_iff.mp hbot_prime

private lemma unique_minimalPrime_le_iff_isDomain_localization.{u}
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsReduced R]
    (p : PrimeSpectrum R) [IsLocalization.AtPrime S p.asIdeal] :
    (∀ q₁ ∈ minimalPrimes R, ∀ q₂ ∈ minimalPrimes R,
      q₁ ≤ p.asIdeal → q₂ ≤ p.asIdeal → q₁ = q₂) ↔ IsDomain S := by
  have : IsReduced S := isReduced_localizationPreserves p.asIdeal.primeCompl S ‹_›
  have : Nontrivial S := IsLocalization.AtPrime.nontrivial (S := S) p.asIdeal
  rw [isDomain_iff_subsingleton_minimalPrimes]
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso (R := R) (S := S) p.asIdeal
  constructor
  · intro h q₁ hq₁ q₂ hq₂
    have : q₁.IsPrime := hq₁.1.1
    have : q₂.IsPrime := hq₂.1.1
    let x₁ : PrimeSpectrum S := ⟨q₁, hq₁.1.1⟩
    let x₂ : PrimeSpectrum S := ⟨q₂, hq₂.1.1⟩
    have hx₁ : IsMin x₁ := PrimeSpectrum.isMin_iff.mpr hq₁
    have hx₂ : IsMin x₂ := PrimeSpectrum.isMin_iff.mpr hq₂
    have he₁ : (e x₁).1.asIdeal ∈ minimalPrimes R := by
      rw [← PrimeSpectrum.isMin_iff]
      intro y hy
      have hy_le : y ≤ p := le_trans hy (e x₁).2
      have h1 : e.symm ⟨y, hy_le⟩ ≤ x₁ := by
        rw [← e.le_iff_le, e.apply_symm_apply]
        exact hy
      have h2 : x₁ ≤ e.symm ⟨y, hy_le⟩ := hx₁ h1
      rw [← e.le_iff_le, e.apply_symm_apply] at h2
      exact h2
    have he₂ : (e x₂).1.asIdeal ∈ minimalPrimes R := by
      rw [← PrimeSpectrum.isMin_iff]
      intro y hy
      have hy_le : y ≤ p := le_trans hy (e x₂).2
      have h1 : e.symm ⟨y, hy_le⟩ ≤ x₂ := by
        rw [← e.le_iff_le, e.apply_symm_apply]
        exact hy
      have h2 : x₂ ≤ e.symm ⟨y, hy_le⟩ := hx₂ h1
      rw [← e.le_iff_le, e.apply_symm_apply] at h2
      exact h2
    have heq : (e x₁).1 = (e x₂).1 :=
      PrimeSpectrum.ext (h _ he₁ _ he₂ (e x₁).2 (e x₂).2)
    have hxeq : x₁ = x₂ := e.injective (Subtype.ext heq)
    exact congrArg PrimeSpectrum.asIdeal hxeq
  · intro hsub q₁ hq₁ q₂ hq₂ h1p h2p
    let y₁ : Set.Iic p := ⟨⟨q₁, hq₁.1.1⟩, h1p⟩
    let y₂ : Set.Iic p := ⟨⟨q₂, hq₂.1.1⟩, h2p⟩
    have hx₁ : (e.symm y₁).asIdeal ∈ minimalPrimes S := by
      rw [← PrimeSpectrum.isMin_iff]
      intro z hz
      have h1 : e z ≤ y₁ := by
        rw [← e.symm.le_iff_le, e.symm_apply_apply]
        exact hz
      have h2 : y₁.1 ≤ (e z).1 := (PrimeSpectrum.isMin_iff.mpr hq₁) h1
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact h2
    have hx₂ : (e.symm y₂).asIdeal ∈ minimalPrimes S := by
      rw [← PrimeSpectrum.isMin_iff]
      intro z hz
      have h1 : e z ≤ y₂ := by
        rw [← e.symm.le_iff_le, e.symm_apply_apply]
        exact hz
      have h2 : y₂.1 ≤ (e z).1 := (PrimeSpectrum.isMin_iff.mpr hq₂) h1
      rw [← e.le_iff_le, e.apply_symm_apply]
      exact h2
    have hxeq : e.symm y₁ = e.symm y₂ := PrimeSpectrum.ext (hsub hx₁ hx₂)
    have hyeq : y₁ = y₂ := e.symm.injective hxeq
    exact congrArg (fun z : Set.Iic p => z.1.asIdeal) hyeq

private lemma closure_inter_open_eq_of_isClosed_isIrreducible
    {X : Type*} [TopologicalSpace X] {Z U : Set X}
    (hZc : IsClosed Z) (hZi : IsIrreducible Z) (hUo : IsOpen U) (hZU : (Z ∩ U).Nonempty) :
    closure (Z ∩ U) = Z := by
  apply Set.Subset.antisymm
  · exact hZc.closure_subset_iff.mpr Set.inter_subset_left
  · intro y hy
    rw [mem_closure_iff]
    intro O hOo hyO
    have h1 : (Z ∩ O).Nonempty := ⟨y, hy, hyO⟩
    obtain ⟨z, hzZ, hzO, hzU⟩ := hZi.2 O U hOo hUo h1 hZU
    exact ⟨z, hzO, hzZ, hzU⟩

private lemma eq_of_preimage_eq_of_isOpenEmbedding
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f : Y → X} (hf : Topology.IsOpenEmbedding f)
    {Z₁ Z₂ : Set X} (hZ₁ : Z₁ ∈ irreducibleComponents X) (hZ₂ : Z₂ ∈ irreducibleComponents X)
    (h1 : (Z₁ ∩ Set.range f).Nonempty) (h2 : (Z₂ ∩ Set.range f).Nonempty)
    (heq : f ⁻¹' Z₁ = f ⁻¹' Z₂) : Z₁ = Z₂ := by
  have hinter : Z₁ ∩ Set.range f = Z₂ ∩ Set.range f := by
    rw [← Set.image_preimage_eq_inter_range, ← Set.image_preimage_eq_inter_range, heq]
  rw [← closure_inter_open_eq_of_isClosed_isIrreducible
        (isClosed_of_mem_irreducibleComponents Z₁ hZ₁) hZ₁.1 hf.isOpen_range h1,
      ← closure_inter_open_eq_of_isClosed_isIrreducible
        (isClosed_of_mem_irreducibleComponents Z₂ hZ₂) hZ₂.1 hf.isOpen_range h2,
      hinter]

private lemma unique_irreducibleComponent_at_iff_isDomain_stalk
    (X : Scheme) [IsReduced X] (x : X) :
    (∀ Z₁ ∈ irreducibleComponents X, ∀ Z₂ ∈ irreducibleComponents X,
      x ∈ Z₁ → x ∈ Z₂ → Z₁ = Z₂) ↔ IsDomain (X.presheaf.stalk x) := by
  have hx_mem : x ∈ (⨆ i : X.affineOpens, (i : X.Opens) : X.Opens) := by
    rw [iSup_affineOpens_eq_top]
    trivial
  rw [Opens.mem_iSup] at hx_mem
  obtain ⟨U, hxU⟩ := hx_mem
  have hU : IsAffineOpen U.1 := U.2
  let xU : U.1 := ⟨x, hxU⟩
  let R := Γ(X, U.1)
  let p : PrimeSpectrum R := hU.primeIdealOf xU
  let : Algebra R (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hxU).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p.asIdeal := hU.isLocalization_stalk xU
  have : _root_.IsReduced R := IsReduced.component_reduced U.1
  rw [← unique_minimalPrime_le_iff_isDomain_localization (R := R) (S := X.presheaf.stalk x) p]
  let f : PrimeSpectrum R → X := hU.fromSpec
  have hf : Topology.IsOpenEmbedding f := hU.fromSpec.isOpenEmbedding
  have hfp : f p = x := hU.fromSpec_primeIdealOf xU
  constructor
  · intro h q₁ hq₁ q₂ hq₂ h1p h2p
    have hW₁ : PrimeSpectrum.zeroLocus (q₁ : Set R) ∈ irreducibleComponents (PrimeSpectrum R) := by
      rw [← PrimeSpectrum.zeroLocus_minimalPrimes]
      exact ⟨q₁, hq₁, rfl⟩
    have hW₂ : PrimeSpectrum.zeroLocus (q₂ : Set R) ∈ irreducibleComponents (PrimeSpectrum R) := by
      rw [← PrimeSpectrum.zeroLocus_minimalPrimes]
      exact ⟨q₂, hq₂, rfl⟩
    obtain ⟨Z₁, hZ₁, hsub₁⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (f '' PrimeSpectrum.zeroLocus (q₁ : Set R)) (hW₁.1.image f hf.continuous.continuousOn)
    obtain ⟨Z₂, hZ₂, hsub₂⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (f '' PrimeSpectrum.zeroLocus (q₂ : Set R)) (hW₂.1.image f hf.continuous.continuousOn)
    have hp₁ : p ∈ PrimeSpectrum.zeroLocus (q₁ : Set R) := by
      simpa [PrimeSpectrum.mem_zeroLocus] using h1p
    have hp₂ : p ∈ PrimeSpectrum.zeroLocus (q₂ : Set R) := by
      simpa [PrimeSpectrum.mem_zeroLocus] using h2p
    have hx₁ : x ∈ Z₁ := hsub₁ ⟨p, hp₁, hfp⟩
    have hx₂ : x ∈ Z₂ := hsub₂ ⟨p, hp₂, hfp⟩
    have hZeq : Z₁ = Z₂ := h Z₁ hZ₁ Z₂ hZ₂ hx₁ hx₂
    have hpre₁ : f ⁻¹' Z₁ ∈ irreducibleComponents (PrimeSpectrum R) :=
      preimage_mem_irreducibleComponents hZ₁ hf ⟨x, hx₁, p, hfp⟩
    have hpre₂ : f ⁻¹' Z₂ ∈ irreducibleComponents (PrimeSpectrum R) :=
      preimage_mem_irreducibleComponents hZ₂ hf ⟨x, hx₂, p, hfp⟩
    have heq₁ : PrimeSpectrum.zeroLocus (q₁ : Set R) = f ⁻¹' Z₁ :=
      le_antisymm (Set.image_subset_iff.mp hsub₁) (hW₁.2 hpre₁.1 (Set.image_subset_iff.mp hsub₁))
    have heq₂ : PrimeSpectrum.zeroLocus (q₂ : Set R) = f ⁻¹' Z₂ :=
      le_antisymm (Set.image_subset_iff.mp hsub₂) (hW₂.2 hpre₂.1 (Set.image_subset_iff.mp hsub₂))
    have hzero : PrimeSpectrum.zeroLocus (q₁ : Set R) = PrimeSpectrum.zeroLocus (q₂ : Set R) := by
      rw [heq₁, heq₂, hZeq]
    have : q₁.IsPrime := hq₁.1.1
    have : q₂.IsPrime := hq₂.1.1
    have hvan : PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (q₁ : Set R)) =
        PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (q₂ : Set R)) := by rw [hzero]
    rwa [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      hq₁.1.1.isRadical.radical, hq₂.1.1.isRadical.radical] at hvan
  · intro h Z₁ hZ₁ Z₂ hZ₂ hx₁ hx₂
    have hpre₁ : f ⁻¹' Z₁ ∈ irreducibleComponents (PrimeSpectrum R) :=
      preimage_mem_irreducibleComponents hZ₁ hf ⟨x, hx₁, p, hfp⟩
    have hpre₂ : f ⁻¹' Z₂ ∈ irreducibleComponents (PrimeSpectrum R) :=
      preimage_mem_irreducibleComponents hZ₂ hf ⟨x, hx₂, p, hfp⟩
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hpre₁ hpre₂
    obtain ⟨q₁, hq₁, hEq₁⟩ := hpre₁
    obtain ⟨q₂, hq₂, hEq₂⟩ := hpre₂
    change PrimeSpectrum.zeroLocus (q₁ : Set R) = f ⁻¹' Z₁ at hEq₁
    change PrimeSpectrum.zeroLocus (q₂ : Set R) = f ⁻¹' Z₂ at hEq₂
    have h1p : q₁ ≤ p.asIdeal := by
      have : p ∈ PrimeSpectrum.zeroLocus (q₁ : Set R) := by
        rw [hEq₁]; simpa [hfp] using hx₁
      simpa [PrimeSpectrum.mem_zeroLocus] using this
    have h2p : q₂ ≤ p.asIdeal := by
      have : p ∈ PrimeSpectrum.zeroLocus (q₂ : Set R) := by
        rw [hEq₂]; simpa [hfp] using hx₂
      simpa [PrimeSpectrum.mem_zeroLocus] using this
    have hqeq : q₁ = q₂ := h q₁ hq₁ q₂ hq₂ h1p h2p
    have hpre_eq : f ⁻¹' Z₁ = f ⁻¹' Z₂ := by
      rw [← hEq₁, ← hEq₂, hqeq]
    exact eq_of_preimage_eq_of_isOpenEmbedding hf hZ₁ hZ₂ ⟨x, hx₁, p, hfp⟩ ⟨x, hx₂, p, hfp⟩ hpre_eq

private lemma isOpen_of_mem_irreducibleComponents_of_unique
    (X : Scheme) [IsLocallyNoetherian X]
    (huniq : ∀ x : X, ∀ Z₁ ∈ irreducibleComponents X, ∀ Z₂ ∈ irreducibleComponents X,
      x ∈ Z₁ → x ∈ Z₂ → Z₁ = Z₂)
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : IsOpen Z := by
  rw [isOpen_iff_forall_mem_open]
  intro x hxZ
  have hx_mem : x ∈ (⨆ i : X.affineOpens, (i : X.Opens) : X.Opens) := by
    rw [iSup_affineOpens_eq_top]
    trivial
  rw [Opens.mem_iSup] at hx_mem
  obtain ⟨U, hxU⟩ := hx_mem
  have hU : IsAffineOpen U.1 := U.2
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  have : NoetherianSpace U.1 := noetherianSpace_of_isAffineOpen U.1 hU
  let S : Set (Set X) := {W ∈ irreducibleComponents X | (W ∩ (U.1 : Set X)).Nonempty}
  let g : U.1 → X := Subtype.val
  have hf : Topology.IsOpenEmbedding g := U.1.isOpen.isOpenEmbedding_subtypeVal
  have hS_fin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun W => g ⁻¹' W) ?_ ?_
    · refine (NoetherianSpace.finite_irreducibleComponents (α := U.1)).subset ?_
      rintro _ ⟨W, ⟨hW, ⟨y, hyW, hyU⟩⟩, rfl⟩
      exact preimage_mem_irreducibleComponents hW hf ⟨y, hyW, ⟨y, hyU⟩, rfl⟩
    · intro W₁ hW₁ W₂ hW₂ heq
      obtain ⟨y₁, hy₁W, hy₁U⟩ := hW₁.2
      obtain ⟨y₂, hy₂W, hy₂U⟩ := hW₂.2
      exact eq_of_preimage_eq_of_isOpenEmbedding hf hW₁.1 hW₂.1
        ⟨y₁, hy₁W, ⟨y₁, hy₁U⟩, rfl⟩ ⟨y₂, hy₂W, ⟨y₂, hy₂U⟩, rfl⟩ heq
  let S' : Set (Set X) := S \ {Z}
  have hS'_fin : S'.Finite := hS_fin.sdiff
  refine ⟨(U.1 : Set X) \ ⋃₀ S', ?_, ?_, ?_⟩
  · intro y ⟨hyU, hyS'⟩
    have hy_univ : y ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨W, hW, hyW⟩ := hy_univ
    have hWS : W ∈ S := ⟨hW, ⟨y, hyW, hyU⟩⟩
    by_contra hyZ
    have hWZ : W ≠ Z := fun h => hyZ (h ▸ hyW)
    exact hyS' ⟨W, ⟨hWS, hWZ⟩, hyW⟩
  · refine U.1.isOpen.sdiff ?_
    rw [Set.sUnion_eq_biUnion]
    exact hS'_fin.isClosed_biUnion fun W hW =>
      isClosed_of_mem_irreducibleComponents W hW.1.1
  · refine ⟨hxU, ?_⟩
    rintro ⟨W, ⟨⟨hW, _⟩, hWZ⟩, hxW⟩
    exact hWZ (huniq x W hW Z hZ hxW hxZ)

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _
  constructor
  · intro hirr x
    rw [← unique_irreducibleComponent_at_iff_isDomain_stalk]
    intro Z₁ hZ₁ Z₂ hZ₂ hx₁ hx₂
    have h1 : Z₁ ⊆ connectedComponent x := hZ₁.1.2.isPreconnected.subset_connectedComponent hx₁
    have h2 : Z₂ ⊆ connectedComponent x := hZ₂.1.2.isPreconnected.subset_connectedComponent hx₂
    have heq₁ : Z₁ = connectedComponent x := le_antisymm h1 (hZ₁.2 (hirr x) h1)
    have heq₂ : Z₂ = connectedComponent x := le_antisymm h2 (hZ₂.2 (hirr x) h2)
    rw [heq₁, heq₂]
  · intro hdom x
    have huniq : ∀ y : X, ∀ Z₁ ∈ irreducibleComponents X, ∀ Z₂ ∈ irreducibleComponents X,
        y ∈ Z₁ → y ∈ Z₂ → Z₁ = Z₂ := fun y =>
      (unique_irreducibleComponent_at_iff_isDomain_stalk X y).mpr (hdom y)
    have hmem : irreducibleComponent x ∈ irreducibleComponents X :=
      irreducibleComponent_mem_irreducibleComponents x
    have hclopen : IsClopen (irreducibleComponent x) :=
      ⟨isClosed_of_mem_irreducibleComponents _ hmem,
       isOpen_of_mem_irreducibleComponents_of_unique X huniq hmem⟩
    have hsub : connectedComponent x ⊆ irreducibleComponent x :=
      hclopen.connectedComponent_subset mem_irreducibleComponent
    have heq : connectedComponent x = irreducibleComponent x :=
      Set.Subset.antisymm hsub irreducibleComponent_subset_connectedComponent
    rw [heq]
    exact isIrreducible_irreducibleComponent
