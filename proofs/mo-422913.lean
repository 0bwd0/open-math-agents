import OMAStatements.S_mo_422913
import Mathlib

private lemma lie_eq_zero_of_isLieAbelian
    {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    {t : LieSubalgebra ℝ g} (ht : IsLieAbelian t)
    {a b : g} (ha : a ∈ t) (hb : b ∈ t) : ⁅a, b⁆ = 0 :=
  congrArg Subtype.val (@trivial_lie_zero t t _ _ ht ⟨a, ha⟩ ⟨b, hb⟩)

private lemma exists_maximal_abelian_of_abelian
    (g : Type*) [LieRing g] [LieAlgebra ℝ g]
    (K : LieSubalgebra ℝ g) (hK : IsLieAbelian K) :
    ∃ t : LieSubalgebra ℝ g,
      IsLieAbelian t ∧
      (∀ u : LieSubalgebra ℝ g, IsLieAbelian u → t ≤ u → u = t) ∧
      K ≤ t := by
  let A := { t : LieSubalgebra ℝ g // IsLieAbelian t ∧ K ≤ t }
  have : Nonempty A := ⟨⟨K, hK, le_rfl⟩⟩
  have hZorn : ∃ m : A, IsMax m := by
    apply zorn_le_nonempty (α := A)
    intro c hc hne
    let U : LieSubalgebra ℝ g :=
      { carrier := ⋃ t ∈ c, (t.1 : Set g)
        zero_mem' := by
          obtain ⟨t₀, ht₀⟩ := hne
          exact Set.mem_biUnion ht₀ t₀.1.zero_mem
        add_mem' := by
          intro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨t₁, ht₁, ha₁⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨t₂, ht₂, hb₂⟩
          rcases hc.total ht₁ ht₂ with h₁₂ | h₂₁
          · exact Set.mem_biUnion ht₂ (t₂.1.add_mem (h₁₂ ha₁) hb₂)
          · exact Set.mem_biUnion ht₁ (t₁.1.add_mem ha₁ (h₂₁ hb₂))
        smul_mem' := by
          intro r a ha
          rcases Set.mem_iUnion₂.mp ha with ⟨t₁, ht₁, ha₁⟩
          exact Set.mem_biUnion ht₁ (t₁.1.smul_mem r ha₁)
        lie_mem' := by
          intro a b ha hb
          rcases Set.mem_iUnion₂.mp ha with ⟨t₁, ht₁, ha₁⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨t₂, ht₂, hb₂⟩
          rcases hc.total ht₁ ht₂ with h₁₂ | h₂₁
          · exact Set.mem_biUnion ht₂ (t₂.1.lie_mem (h₁₂ ha₁) hb₂)
          · exact Set.mem_biUnion ht₁ (t₁.1.lie_mem ha₁ (h₂₁ hb₂)) }
    have hU_ab : IsLieAbelian U := by
      constructor
      intro a b
      ext
      rcases Set.mem_iUnion₂.mp a.2 with ⟨t₁, ht₁, ha₁⟩
      rcases Set.mem_iUnion₂.mp b.2 with ⟨t₂, ht₂, hb₂⟩
      rcases hc.total ht₁ ht₂ with h₁₂ | h₂₁
      · exact lie_eq_zero_of_isLieAbelian t₂.2.1 (h₁₂ ha₁) hb₂
      · exact lie_eq_zero_of_isLieAbelian t₁.2.1 ha₁ (h₂₁ hb₂)
    have hKU : K ≤ U := by
      obtain ⟨t₀, ht₀⟩ := hne
      intro x hx
      exact Set.mem_biUnion ht₀ (t₀.2.2 hx)
    refine ⟨⟨U, hU_ab, hKU⟩, ?_⟩
    intro t ht x hx
    exact Set.mem_biUnion ht hx
  obtain ⟨m, hm⟩ := hZorn
  refine ⟨m.1, m.2.1, ?_, m.2.2⟩
  intro u hu hmu
  have hle : m ≤ ⟨u, hu, m.2.2.trans hmu⟩ := hmu
  exact le_antisymm (hm hle) hmu

theorem OMA.solution : type_of% @OMA.S_mo_422913.main := by
  intro g _ _ _ _ _ x
  ext y
  simp only [Set.mem_sInter, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hx_ab : IsLieAbelian (LieSubalgebra.lieSpan ℝ g {x}) := by
      rw [LieSubalgebra.isLieAbelian_lieSpan_iff]
      intro a ha b hb
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb, lie_self]
    obtain ⟨t₀, ht₀_ab, ht₀_max, hxt₀⟩ :=
      exists_maximal_abelian_of_abelian g (LieSubalgebra.lieSpan ℝ g {x}) hx_ab
    have hx_in_t₀ : x ∈ t₀ := hxt₀ (LieSubalgebra.subset_lieSpan (Set.mem_singleton x))
    have hy_in_t₀ : y ∈ t₀ := hy t₀ ⟨t₀, ht₀_ab, ht₀_max, hx_in_t₀, rfl⟩
    have hxy : ⁅x, y⁆ = 0 := lie_eq_zero_of_isLieAbelian ht₀_ab hx_in_t₀ hy_in_t₀
    refine ⟨hxy, ?_⟩
    intro z hxz
    have hxz_ab : IsLieAbelian (LieSubalgebra.lieSpan ℝ g {x, z}) := by
      rw [LieSubalgebra.isLieAbelian_lieSpan_iff]
      intro a ha b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact lie_self _
      · exact hxz
      · rw [← lie_skew, hxz, neg_zero]
      · exact lie_self _
    obtain ⟨t, ht_ab, ht_max, hle⟩ :=
      exists_maximal_abelian_of_abelian g (LieSubalgebra.lieSpan ℝ g {x, z}) hxz_ab
    have hx_in_t : x ∈ t := hle (LieSubalgebra.subset_lieSpan (by simp))
    have hz_in_t : z ∈ t := hle (LieSubalgebra.subset_lieSpan (by simp))
    have hy_in_t : y ∈ t := hy t ⟨t, ht_ab, ht_max, hx_in_t, rfl⟩
    exact lie_eq_zero_of_isLieAbelian ht_ab hy_in_t hz_in_t
  · rintro ⟨hxy, hyz⟩ s ⟨t, ht_ab, ht_max, hxt, rfl⟩
    have hyt : ∀ a ∈ t, ⁅y, a⁆ = 0 := by
      intro a ha
      exact hyz a (lie_eq_zero_of_isLieAbelian ht_ab hxt ha)
    let u := LieSubalgebra.lieSpan ℝ g ((t : Set g) ∪ {y})
    have hu_ab : IsLieAbelian u := by
      rw [LieSubalgebra.isLieAbelian_lieSpan_iff]
      intro a ha b hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact lie_eq_zero_of_isLieAbelian ht_ab ha hb
      · rw [← lie_skew, hyt a ha, neg_zero]
      · exact hyt b hb
      · exact lie_self _
    have htu : t ≤ u := fun _ ha => LieSubalgebra.subset_lieSpan (Or.inl ha)
    have hut : u = t := ht_max u hu_ab htu
    rw [← hut]
    exact LieSubalgebra.subset_lieSpan (Or.inr (Set.mem_singleton y))
