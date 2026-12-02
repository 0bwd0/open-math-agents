import OMAStatements.S_arxiv_1901_01420
import Mathlib

open Set Filter Topology Pointwise in
theorem OMA.S_arxiv_1901_01420.aux_basis (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BaireSpace G] (N : ℕ → Set G)
    (hN : ∀ U ∈ 𝓝 (1 : G), (⋃ i : ℕ, ⋃ _ : N i ⊆ U, N i) ∈ 𝓝 (1 : G)) :
    (𝓝 (1 : G)).HasBasis (fun i : ℕ => (interior (closure (N i))).Nonempty)
      (fun i => interior (closure (N i)) * (interior (closure (N i)))⁻¹) := by
  classical
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨i, hi, hsub⟩ => ?_⟩⟩
  · -- choose W with W * W⁻¹ ⊆ t
    have hc : Tendsto (fun p : G × G => p.1 * p.2⁻¹) (𝓝 ((1 : G), (1 : G))) (𝓝 1) := by
      have : Tendsto (fun p : G × G => p.1 * p.2⁻¹) (𝓝 ((1 : G), (1 : G)))
          (𝓝 ((1 : G) * (1 : G)⁻¹)) :=
        (continuous_fst.mul continuous_snd.inv).tendsto ((1 : G), (1 : G))
      simpa only [inv_one, mul_one] using this
    have h1 := hc ht
    rw [nhds_prod_eq] at h1
    obtain ⟨W1, hW1, W2, hW2, hW⟩ := mem_prod_iff.mp h1
    obtain ⟨V, ⟨hV, hVc⟩, hVsub⟩ := (closed_nhds_basis (1 : G)).mem_iff.mp (inter_mem hW1 hW2)
    have hO := hN V hV
    obtain ⟨O, hOsub, hOopen, hO1⟩ := mem_nhds_iff.mp hO
    -- Baire on univ = O ∪ Oᶜ
    let f : Option ℕ → Set G := fun o => match o with
      | none => Oᶜ
      | some i => if N i ⊆ V then closure (N i) else ∅
    have hfc : ∀ o, IsClosed (f o) := by
      intro o
      cases o with
      | none => exact hOopen.isClosed_compl
      | some i =>
        show IsClosed (if N i ⊆ V then closure (N i) else ∅)
        split_ifs
        · exact isClosed_closure
        · exact isClosed_empty
    have hfU : ⋃ o, f o = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ O
      · have := hOsub hx
        simp only [mem_iUnion] at this
        obtain ⟨i, hi, hxi⟩ := this
        exact mem_iUnion.mpr ⟨some i, by
          show x ∈ (if N i ⊆ V then closure (N i) else ∅)
          rw [if_pos hi]; exact subset_closure hxi⟩
      · exact mem_iUnion.mpr ⟨none, hx⟩
    have hd := dense_iUnion_interior_of_closed hfc hfU
    obtain ⟨y, hyO, hy⟩ := hd.inter_open_nonempty O hOopen ⟨1, hO1⟩
    obtain ⟨o, ho⟩ := mem_iUnion.mp hy
    cases o with
    | none =>
      exact absurd hyO (interior_subset ho)
    | some i =>
      have ho' : y ∈ interior (if N i ⊆ V then closure (N i) else ∅) := ho
      by_cases hi : N i ⊆ V
      · rw [if_pos hi] at ho'
        refine ⟨i, ⟨y, ho'⟩, ?_⟩
        have hcl : closure (N i) ⊆ V := closure_minimal hi hVc
        rintro z ⟨a, ha, b, hb, rfl⟩
        have ha' : a ∈ V := hcl (interior_subset ha)
        have hb' : b⁻¹ ∈ V := hcl (interior_subset (Set.mem_inv.mp hb))
        have := hW (show (a, b⁻¹) ∈ W1 ×ˢ W2 from ⟨(hVsub ha').1, (hVsub hb').2⟩)
        simpa using this
      · rw [if_neg hi, interior_empty] at ho'
        exact absurd ho' (Set.notMem_empty y)
  · obtain ⟨x, hx⟩ := hi
    have hopen : IsOpen (interior (closure (N i)) * (interior (closure (N i)))⁻¹) :=
      isOpen_interior.mul_right
    refine mem_of_superset (hopen.mem_nhds ?_) hsub
    have := Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hx)
    simpa using this

open Set Filter Topology Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01420.main := by
  intro G _ _ _ _ _
  constructor
  · intro hM x
    let _ := TopologicalSpace.metrizableSpaceMetric G
    obtain ⟨N, hN⟩ := (𝓝 x).exists_antitone_basis
    refine ⟨N, fun U hU => ?_⟩
    obtain ⟨i, -, hi⟩ := hN.toHasBasis.mem_iff.mp hU
    exact mem_of_superset (hN.toHasBasis.mem_of_mem trivial)
      (subset_iUnion_of_subset i (subset_iUnion_of_subset hi subset_rfl))
  · intro h
    obtain ⟨N, hN⟩ := h 1
    have hb := OMA.S_arxiv_1901_01420.aux_basis G N hN
    have : (𝓝 (1 : G)).IsCountablyGenerated := hb.isCountablyGenerated
    let _ := IsTopologicalGroup.rightUniformSpace G
    have : (uniformity G).IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
    exact UniformSpace.metrizableSpace
