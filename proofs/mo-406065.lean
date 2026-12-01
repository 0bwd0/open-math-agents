import OMAStatements.S_mo_406065
import Mathlib

open Set Cardinal

private lemma fip_of_chain_inter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hchain : ∀ (𝒞 : Set (Set X)), 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
      (∀ K ∈ 𝒞, K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K) → (⋂₀ 𝒞).Nonempty)
    {ι : Type*} (A : ι → Set X)
    (hA : ∀ i, A i ⊆ C ∧ IsClosed (A i) ∧ Convex ℝ (A i))
    (hfip : ∀ s : Finset ι, (C ∩ ⋂ i ∈ s, A i).Nonempty) :
    (C ∩ ⋂ i, A i).Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  let P : Cardinal → Prop := fun κ =>
    ∃ (J : Type _) (F : J → Set X),
      #J = κ ∧
      (∀ j, F j ⊆ C ∧ IsClosed (F j) ∧ Convex ℝ (F j)) ∧
      (∀ s : Finset J, (C ∩ ⋂ j ∈ s, F j).Nonempty) ∧
      (C ∩ ⋂ j, F j) = ∅
  have hPex : ∃ κ, P κ := ⟨#ι, ι, A, rfl, hA, hfip, hEmpty⟩
  let κ := WellFounded.min (wellFounded_lt : WellFounded ((· < ·) : Cardinal → Cardinal → Prop))
    {κ | P κ} hPex
  have hPκ : P κ := WellFounded.min_mem _ {κ | P κ} hPex
  have hmin : ∀ κ', κ' < κ → ¬ P κ' := fun κ' hlt hP' =>
    WellFounded.not_lt_min (wellFounded_lt : WellFounded ((· < ·) : Cardinal → Cardinal → Prop))
      {κ | P κ} hP' hlt
  rcases hPκ with ⟨J, F, hJcard, hF, hFfip, hFempty⟩
  have hinf : Cardinal.aleph0 ≤ κ := by
    by_contra hlt
    rw [not_le, ← hJcard] at hlt
    have : Finite J := Cardinal.lt_aleph0_iff_finite.mp hlt
    have : Fintype J := Fintype.ofFinite J
    rcases hFfip Finset.univ with ⟨x, hxC, hxI⟩
    have hxAll : x ∈ C ∩ ⋂ j, F j := by
      refine ⟨hxC, Set.mem_iInter.mpr fun j => ?_⟩
      have := Set.mem_iInter.mp hxI j
      exact (Set.mem_iInter.mp this (Finset.mem_univ j))
    rw [hFempty] at hxAll
    exact hxAll
  have hκne : κ ≠ 0 := ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hinf)
  have e : κ.ord.ToType ≃ J := Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans hJcard.symm))
  let G : κ.ord.ToType → Set X := fun a => F (e a)
  let B : κ.ord.ToType → Set X := fun b => C ∩ ⋂ a : Set.Iic b, G a.1
  have hBne : ∀ b, (B b).Nonempty := by
    intro b
    by_contra hbe
    rw [Set.not_nonempty_iff_eq_empty] at hbe
    have hcard_lt : #(Set.Iic b) < κ := by
      have h1 : Set.Iic b = insert b (Set.Iio b) := by
        ext x
        simp [le_iff_eq_or_lt]
      have hIio : #(Set.Iio b) < κ := by
        have h := Cardinal.mk_Iio_lt b (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
        rwa [Cardinal.mk_ord_toType] at h
      rw [h1]
      calc #(insert b (Set.Iio b) : Set κ.ord.ToType)
          ≤ #(Set.Iio b) + 1 := Cardinal.mk_insert_le
        _ < κ := Cardinal.add_lt_of_lt hinf hIio
            (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 1)) hinf)
    apply hmin #(Set.Iic b) hcard_lt
    refine ⟨Set.Iic b, fun a => G a.1, rfl, fun a => hF (e a.1), ?_, hbe⟩
    intro s
    classical
    rcases hFfip (s.image (fun a : Set.Iic b => e a.1)) with ⟨x, hxC, hxI⟩
    refine ⟨x, hxC, Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun ha => ?_⟩
    have := Set.mem_iInter.mp hxI (e a.1)
    exact Set.mem_iInter.mp this (Finset.mem_image_of_mem _ ha)
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκne
  have h𝒞ne : (Set.range B).Nonempty := Set.range_nonempty B
  have h𝒞chain : IsChain (· ⊆ ·) (Set.range B) := by
    rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ _
    rcases le_total b₁ b₂ with hle | hle
    · right
      intro x ⟨hxC, hxI⟩
      refine ⟨hxC, Set.mem_iInter.mpr fun a => ?_⟩
      exact Set.mem_iInter.mp hxI ⟨a.1, a.2.trans hle⟩
    · left
      intro x ⟨hxC, hxI⟩
      refine ⟨hxC, Set.mem_iInter.mpr fun a => ?_⟩
      exact Set.mem_iInter.mp hxI ⟨a.1, a.2.trans hle⟩
  have h𝒞mem : ∀ K ∈ Set.range B, K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := by
    rintro _ ⟨b, rfl⟩
    refine ⟨Set.inter_subset_left, hBne b, ?_, ?_⟩
    · exact hCcl.inter (isClosed_iInter fun a => (hF (e a.1)).2.1)
    · exact hCconv.inter (convex_iInter fun a => (hF (e a.1)).2.2)
  rcases hchain (Set.range B) h𝒞ne h𝒞chain h𝒞mem with ⟨x, hx⟩
  have hxAll : x ∈ C ∩ ⋂ j, F j := by
    refine ⟨?_, Set.mem_iInter.mpr fun j => ?_⟩
    · obtain ⟨b0⟩ := ‹Nonempty κ.ord.ToType›
      exact (hx (B b0) ⟨b0, rfl⟩).1
    · have hxb := hx (B (e.symm j)) ⟨e.symm j, rfl⟩
      have := Set.mem_iInter.mp hxb.2 ⟨e.symm j, Set.mem_Iic.mpr le_rfl⟩
      simpa [G] using this
  rw [hFempty] at hxAll
  exact hxAll

private lemma isBounded_of_chain_inter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hchain : ∀ (𝒞 : Set (Set X)), 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
      (∀ K ∈ 𝒞, K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K) → (⋂₀ 𝒞).Nonempty) :
    Bornology.IsBounded C := by
  have hpt : ∀ f : StrongDual ℝ X, ∃ M : ℝ, ∀ x : C, ‖NormedSpace.inclusionInDoubleDual ℝ X x.1 f‖ ≤ M := by
    intro f
    have hupper : ∀ g : StrongDual ℝ X, ∃ M : ℝ, ∀ x ∈ C, g x ≤ M := by
      intro g
      by_contra hnot
      push Not at hnot
      let K : ℕ → Set X := fun n => {x ∈ C | (n : ℝ) ≤ g x}
      have hKne : ∀ n, (K n).Nonempty := by
        intro n
        rcases hnot (n : ℝ) with ⟨x, hxC, hgx⟩
        exact ⟨x, hxC, le_of_lt hgx⟩
      have hKchain : IsChain (· ⊆ ·) (Set.range K) := by
        rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ _
        rcases le_total n m with hle | hle
        · right
          intro x ⟨hxC, hgx⟩
          exact ⟨hxC, le_trans (Nat.cast_le.mpr hle) hgx⟩
        · left
          intro x ⟨hxC, hgx⟩
          exact ⟨hxC, le_trans (Nat.cast_le.mpr hle) hgx⟩
      have hKmem : ∀ S ∈ Set.range K, S ⊆ C ∧ S.Nonempty ∧ IsClosed S ∧ Convex ℝ S := by
        rintro _ ⟨n, rfl⟩
        refine ⟨fun _ hx => hx.1, hKne n, ?_, ?_⟩
        · exact hCcl.inter (isClosed_le continuous_const g.continuous)
        · refine hCconv.inter ?_
          intro x hx y hy a b ha hb hab
          have hx' : (n : ℝ) ≤ g x := hx
          have hy' : (n : ℝ) ≤ g y := hy
          change (n : ℝ) ≤ g (a • x + b • y)
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          nlinarith
      rcases hchain (Set.range K) (Set.range_nonempty K) hKchain hKmem with ⟨x, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (g x)
      have hxn : (n : ℝ) ≤ g x := (hx (K n) ⟨n, rfl⟩).2
      linarith
    rcases hupper f with ⟨M₁, hM₁⟩
    rcases hupper (-f) with ⟨M₂, hM₂⟩
    refine ⟨max M₁ M₂, fun x => ?_⟩
    rw [NormedSpace.dual_def, Real.norm_eq_abs, abs_le]
    constructor
    · have := hM₂ x.1 x.2
      simp only [neg_apply] at this
      linarith [le_max_right M₁ M₂]
    · linarith [hM₁ x.1 x.2, le_max_left M₁ M₂]
  rcases banach_steinhaus hpt with ⟨M, hM⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hxC => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ)).norm_map x
  rw [← hnorm]
  exact hM ⟨x, hxC⟩

theorem OMA.solution : type_of% @OMA.S_mo_406065.main := by
  intro X _ _ _ C hCne hCcl hCconv
  constructor
  · intro hcomp T _ 𝒞 h𝒞ne hchain h𝒞
    let 𝒮 : Set (Set (WeakSpace ℝ X)) := (fun K => toWeakSpace ℝ X '' K) '' 𝒞
    have : Nonempty 𝒮 := (h𝒞ne.image _).to_subtype
    have hdir : DirectedOn (· ⊇ ·) 𝒮 := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      rcases hchain.total hK₁ hK₂ with h12 | h21
      · exact ⟨toWeakSpace ℝ X '' K₁, ⟨K₁, hK₁, rfl⟩, subset_rfl, Set.image_mono h12⟩
      · exact ⟨toWeakSpace ℝ X '' K₂, ⟨K₂, hK₂, rfl⟩, Set.image_mono h21, subset_rfl⟩
    have hSne : ∀ U ∈ 𝒮, U.Nonempty := by
      rintro _ ⟨K, hK, rfl⟩
      exact (h𝒞 K hK).2.1.image _
    have hScl : ∀ U ∈ 𝒮, IsClosed U := by
      rintro _ ⟨K, hK, rfl⟩
      have hKcl : IsClosed K := (h𝒞 K hK).2.2.1
      have hKconv : Convex ℝ K := (h𝒞 K hK).2.2.2.1
      rw [← closure_eq_iff_isClosed, ← hKconv.toWeakSpace_closure (𝕜 := ℝ), hKcl.closure_eq]
    have hScomp : ∀ U ∈ 𝒮, IsCompact U := by
      rintro U hU
      rcases hU with ⟨K, hK, rfl⟩
      exact hcomp.of_isClosed_subset (hScl _ ⟨K, hK, rfl⟩) (Set.image_mono (h𝒞 K hK).1)
    rcases IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir hSne hScomp hScl with ⟨y, hy⟩
    refine ⟨(toWeakSpace ℝ X).symm y, fun K hK => ?_⟩
    have hyK : y ∈ toWeakSpace ℝ X '' K := hy _ ⟨K, hK, rfl⟩
    rcases hyK with ⟨x, hxK, hxy⟩
    have : (toWeakSpace ℝ X).symm y = x := by
      rw [← hxy]
      exact (toWeakSpace ℝ X).symm_apply_apply x
    rwa [this]
  · intro hmain
    have hchain : ∀ (𝒞 : Set (Set X)), 𝒞.Nonempty → IsChain (· ⊆ ·) 𝒞 →
        (∀ K ∈ 𝒞, K ⊆ C ∧ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K) → (⋂₀ 𝒞).Nonempty := by
      intro 𝒞 h𝒞ne hch h𝒞
      exact hmain id continuous_id 𝒞 h𝒞ne hch fun K hK =>
        let ⟨h1, h2, h3, h4⟩ := h𝒞 K hK
        ⟨h1, h2, h3, h4, fun _ hx => hx⟩
    have hCbd : Bornology.IsBounded C := isBounded_of_chain_inter hCcl hCconv hchain
    have hScl : IsClosed (toWeakSpace ℝ X '' C) := by
      rw [← closure_eq_iff_isClosed, ← hCconv.toWeakSpace_closure (𝕜 := ℝ), hCcl.closure_eq]
    rw [← hScl.closure_eq]
    apply NormedSpace.isCompact_closure_of_isBounded
    · have hpre : (toWeakSpace ℝ X) ⁻¹' (toWeakSpace ℝ X '' C) = C :=
        Set.preimage_image_eq C (toWeakSpace ℝ X).injective
      rwa [hpre]
    · intro Φ hΦ
      let ι := StrongDual ℝ X × {ε : ℝ // 0 < ε}
      let A : ι → Set X := fun p => {x ∈ C | |p.1 x - Φ p.1| ≤ p.2.1}
      have hA : ∀ p, A p ⊆ C ∧ IsClosed (A p) ∧ Convex ℝ (A p) := by
        intro p
        refine ⟨fun _ hx => hx.1, ?_, ?_⟩
        · exact hCcl.inter (isClosed_le ((p.1.continuous.sub continuous_const).abs) continuous_const)
        · refine hCconv.inter ?_
          intro x hx y hy a b ha hb hab
          have hx' : |p.1 x - Φ p.1| ≤ p.2.1 := hx
          have hy' : |p.1 y - Φ p.1| ≤ p.2.1 := hy
          change |p.1 (a • x + b • y) - Φ p.1| ≤ p.2.1
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hrew : a * p.1 x + b * p.1 y - Φ p.1 = a * (p.1 x - Φ p.1) + b * (p.1 y - Φ p.1) := by
            calc a * p.1 x + b * p.1 y - Φ p.1
                = a * p.1 x + b * p.1 y - (a + b) * Φ p.1 := by rw [hab, one_mul]
              _ = a * (p.1 x - Φ p.1) + b * (p.1 y - Φ p.1) := by ring
          rw [hrew]
          calc |a * (p.1 x - Φ p.1) + b * (p.1 y - Φ p.1)|
              ≤ |a * (p.1 x - Φ p.1)| + |b * (p.1 y - Φ p.1)| := abs_add_le _ _
            _ = a * |p.1 x - Φ p.1| + b * |p.1 y - Φ p.1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ ≤ a * p.2.1 + b * p.2.1 := by nlinarith
            _ = (a + b) * p.2.1 := by ring
            _ = p.2.1 := by rw [hab, one_mul]
      have hfip : ∀ s : Finset ι, (C ∩ ⋂ p ∈ s, A p).Nonempty := by
        intro s
        let U : Set (WeakDual ℝ (StrongDual ℝ X)) :=
          ⋂ p ∈ s, {Ψ | |Ψ p.1 - Φ p.1| < p.2.1}
        have hUopen : IsOpen U :=
          isOpen_biInter_finset fun p _ =>
            isOpen_lt (((WeakDual.eval_continuous p.1).sub continuous_const).abs) continuous_const
        have hΦU : Φ ∈ U := by
          simp [U]
          intro p _
          exact p.2.2
        rcases mem_closure_iff.mp hΦ U hUopen hΦU with ⟨Ψ, hΨU, ⟨y, ⟨x, hxC, rfl⟩, rfl⟩⟩
        refine ⟨x, hxC, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun hp => ?_⟩
        refine ⟨hxC, le_of_lt ?_⟩
        have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hΨU p) hp
        simpa [NormedSpace.inclusionInDoubleDualWeak] using hmem
      rcases fip_of_chain_inter hCcl hCconv hchain A hA hfip with ⟨x, hxC, hxI⟩
      refine ⟨toWeakSpace ℝ X x, ?_⟩
      apply DFunLike.ext
      intro f
      have heq : f x = Φ f := by
        by_contra hne
        have hpos : 0 < |f x - Φ f| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hle := (Set.mem_iInter.mp hxI ⟨f, ⟨|f x - Φ f| / 2, half_pos hpos⟩⟩).2
        linarith
      simpa [NormedSpace.inclusionInDoubleDualWeak] using heq
