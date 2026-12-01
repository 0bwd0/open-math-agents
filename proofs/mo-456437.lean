import OMAStatements.S_mo_456437

namespace OMA.X_mo_456437

open Set OnePoint Topology

private lemma compact_closed {s : Set (OnePoint ℚ)} (hs : IsCompact s) : IsClosed s := by
  let e : ℚ → OnePoint ℚ := OnePoint.some
  have closed_pre : IsClosed (e ⁻¹' s) := by
    apply (CompactlyCoherentSpace.isClosed_iff _).mpr
    intro K hK
    have hi : IsCompact (K ∩ e ⁻¹' s) := by
      apply OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
      rw [image_inter_preimage]
      exact hs.inter_left (OnePoint.isClosed_image_coe.mpr ⟨hK.isClosed, hK⟩)
    have hc := hi.isClosed.preimage (continuous_subtype_val (p := (· ∈ K)))
    convert hc using 1
    ext z
    simp
  by_cases h : (∞ : OnePoint ℚ) ∈ s
  · exact (OnePoint.isClosed_iff_of_mem h).mpr closed_pre
  · apply (OnePoint.isClosed_iff_of_notMem h).mpr
    refine ⟨closed_pre, OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr ?_⟩
    have sub : s ⊆ range e := by
      intro x hx
      exact OnePoint.ne_infty_iff_exists.mp fun he => h (he ▸ hx)
    rwa [image_preimage_eq_of_subset sub]

private lemma hausdorff_image {A B : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [T1Space B] (f : A → B) (hf : Continuous f) (surj : Function.Surjective f)
    (hclosed : IsClosedMap f) : T2Space B := by
  constructor
  intro x y hxy
  have hdis : Disjoint (f ⁻¹' {x}) (f ⁻¹' {y}) := by
    exact (Set.disjoint_singleton.mpr hxy).preimage f
  obtain ⟨u,v,hu,hv,hxu,hyv,huv⟩ := normal_separation
    (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf) hdis
  refine ⟨(f '' uᶜ)ᶜ, (f '' vᶜ)ᶜ, (hclosed _ hu.isClosed_compl).isOpen_compl,
    (hclosed _ hv.isClosed_compl).isOpen_compl, ?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro ⟨a, hna, rfl⟩
    exact hna (hxu rfl)
  · rintro ⟨a, hna, rfl⟩
    exact hna (hyv rfl)
  · intro z hzu hzv
    obtain ⟨a, rfl⟩ := surj z
    refine Set.disjoint_left.mp huv (show a ∈ u from ?_) (show a ∈ v from ?_)
    · by_contra h
      exact hzu ⟨a,h,rfl⟩
    · by_contra h
      exact hzv ⟨a,h,rfl⟩

end OMA.X_mo_456437

open OMA.S_mo_456437 OMA.X_mo_456437 Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456437.main) := by
  rintro ⟨R, _⟩
  let X : Input := ⟨TopCat.of (OnePoint ℚ), inferInstance, inferInstance⟩
  let c := R X
  let f : c.source → OnePoint ℚ := c.projection
  have hf : Continuous f := c.projection.continuous
  have ht : T2Space (OnePoint ℚ) := hausdorff_image f hf c.onto
    (fun K hK => compact_closed (hK.isCompact.image hf))
  let _ := ht
  let _ : LocallyCompactSpace ℚ := (@OnePoint.isOpenEmbedding_coe ℚ _).locallyCompactSpace
  obtain ⟨K,hK,h0⟩ := exists_compact_mem_nhds (0 : ℚ)
  have hz := mem_interior_iff_mem_nhds.mpr h0
  rw [Rat.interior_compact_eq_empty hK] at hz
  exact hz

