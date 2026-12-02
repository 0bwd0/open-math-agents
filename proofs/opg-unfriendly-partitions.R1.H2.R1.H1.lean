import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1
-- Credit: @Oceanswave

/-!
# Unfriendly partitions of locally finite countably infinite graphs

Proves `opg-unfriendly-partitions.R1.H2.R1.H1` by finite cut maximization and Tychonoff
compactness on `V → Bool`:

1. For every finite set `S : Finset V`, let `T = S ∪ ⋃_{v ∈ S} N_G(v)`. Choosing a coloring
   `f : ↥T → Bool` that maximizes the number of dichromatic ordered adjacent pairs in `T ×ˢ T`
   yields a coloring `c : V → Bool` satisfying the unfriendly condition at every `v ∈ S`,
   because flipping `c v` replaces `2 * |{w ∈ N(v) | c w ≠ c v}|` cut pairs by
   `2 * |{w ∈ N(v) | c w = c v}|` cut pairs.
2. For each `v : V`, the set `good v ⊆ (V → Bool)` of colorings unfriendly at `v` depends only
   on the finite set `{v} ∪ N_G(v)`, hence is closed in the product topology on `V → Bool`.
3. By `CompactSpace.iInter_nonempty`, `⋂ v : V, good v` is nonempty, yielding an unfriendly
   partition of `G`.
-/

open OMA.S_opg_unfriendly_partitions
open scoped Topology

private lemma finite_cut_unfriendly {V : Type} (G : SimpleGraph V)
    (hG : ∀ v, (G.neighborSet v).Finite) (S : Finset V) :
    ∃ c : V → Bool, ∀ v ∈ S,
      Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} := by
  classical
  let T : Finset V := S ∪ S.biUnion (fun v => (hG v).toFinset)
  let extC : (↥T → Bool) → V → Bool := fun f x => if hx : x ∈ T then f ⟨x, hx⟩ else false
  let ET : Finset (V × V) := (T ×ˢ T).filter (fun p => G.Adj p.1 p.2)
  let cut : (↥T → Bool) → ℕ := fun f => (ET.filter (fun p => extC f p.1 ≠ extC f p.2)).card
  have hne : (Finset.univ : Finset (↥T → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨f₀, _, hf₀_max⟩ := Finset.exists_max_image Finset.univ cut hne
  let c : V → Bool := extC f₀
  refine ⟨c, fun v hvS => ?_⟩
  have hvT : v ∈ T := Finset.mem_union_left _ hvS
  let Nv : Finset V := (hG v).toFinset
  have hNv : ∀ w : V, w ∈ Nv ↔ G.Adj v w := fun w => by
    simp [Nv, SimpleGraph.mem_neighborSet]
  have hNvT : Nv ⊆ T := fun w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvS, hw⟩)
  have e1 : Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} =
      ((Nv.filter (fun w => c w = c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun w => by simp [Finset.mem_filter, hNv])
  have e2 : Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} =
      ((Nv.filter (fun w => c w ≠ c v)).card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun w => by simp [Finset.mem_filter, hNv])
  rw [e1, e2]
  suffices hle : (Nv.filter (fun w => c w = c v)).card ≤ (Nv.filter (fun w => c w ≠ c v)).card by
    exact_mod_cast hle
  by_contra hlt
  have hgt : (Nv.filter (fun w => c w ≠ c v)).card < (Nv.filter (fun w => c w = c v)).card :=
    lt_of_not_ge hlt
  let f₁ : ↥T → Bool := Function.update f₀ ⟨v, hvT⟩ (!(f₀ ⟨v, hvT⟩))
  have hc₁ : ∀ x : V, extC f₁ x = if x = v then !(c v) else c x := by
    intro x
    by_cases hx : x ∈ T
    · by_cases hxv : x = v
      · subst hxv
        simp [extC, c, f₁, hvT]
      · have hsub : (⟨x, hx⟩ : ↥T) ≠ ⟨v, hvT⟩ := fun h => hxv (congrArg Subtype.val h)
        simp [extC, c, f₁, hx, hxv, hsub]
    · have hxv : x ≠ v := fun h => hx (h ▸ hvT)
      simp [extC, c, hx, hxv]
  have hsplit : ∀ g : V → Bool,
      (ET.filter (fun p => g p.1 ≠ g p.2)).card =
        (ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ g p.1 ≠ g p.2)).card +
        2 * (Nv.filter (fun w => g w ≠ g v)).card := by
    intro g
    let A0 := ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ g p.1 ≠ g p.2)
    let A1 := ET.filter (fun p => p.1 = v ∧ g p.1 ≠ g p.2)
    let A2 := ET.filter (fun p => p.2 = v ∧ g p.1 ≠ g p.2)
    have hcov : ET.filter (fun p => g p.1 ≠ g p.2) = A0 ∪ (A1 ∪ A2) := by
      ext ⟨a, b⟩
      simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hET, hne⟩
        by_cases ha : a = v
        · exact Or.inr (Or.inl ⟨hET, ha, hne⟩)
        · by_cases hb : b = v
          · exact Or.inr (Or.inr ⟨hET, hb, hne⟩)
          · exact Or.inl ⟨hET, ha, hb, hne⟩
      · rintro (⟨hET, _, _, hne⟩ | ⟨hET, _, hne⟩ | ⟨hET, _, hne⟩) <;> exact ⟨hET, hne⟩
    have hd12 : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hET := (Finset.mem_filter.mp h1).1
      have ha : a = v := (Finset.mem_filter.mp h1).2.1
      have hb : b = v := (Finset.mem_filter.mp h2).2.1
      have hadj : G.Adj a b := (Finset.mem_filter.mp hET).2
      rw [ha, hb] at hadj
      exact G.ne_of_adj hadj rfl
    have hd0 : Disjoint A0 (A1 ∪ A2) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h0 h12
      obtain ⟨ha, hb, _⟩ := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ha (Finset.mem_filter.mp h1).2.1
      · exact hb (Finset.mem_filter.mp h2).2.1
    have hA1 : A1.card = (Nv.filter (fun w => g w ≠ g v)).card := by
      have himg : A1 = (Nv.filter (fun w => g w ≠ g v)).image (fun w => (v, w)) := by
        ext ⟨a, b⟩
        simp only [A1, ET, Finset.mem_filter, Finset.mem_image, Finset.mem_product, hNv]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hadj⟩, rfl, hne⟩
          exact ⟨b, ⟨hadj, Ne.symm hne⟩, rfl⟩
        · rintro ⟨w, ⟨hadj, hne⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hvT, hNvT ((hNv w).mpr hadj)⟩, hadj⟩, rfl, Ne.symm hne⟩
      rw [himg, Finset.card_image_of_injective _ fun w₁ w₂ h => (Prod.mk.inj h).2]
    have hA2 : A2.card = (Nv.filter (fun w => g w ≠ g v)).card := by
      have himg : A2 = (Nv.filter (fun w => g w ≠ g v)).image (fun w => (w, v)) := by
        ext ⟨a, b⟩
        simp only [A2, ET, Finset.mem_filter, Finset.mem_image, Finset.mem_product, hNv]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hadj⟩, rfl, hne⟩
          exact ⟨a, ⟨hadj.symm, hne⟩, rfl⟩
        · rintro ⟨w, ⟨hadj, hne⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hNvT ((hNv w).mpr hadj), hvT⟩, hadj.symm⟩, rfl, hne⟩
      rw [himg, Finset.card_image_of_injective _ fun w₁ w₂ h => (Prod.mk.inj h).1]
    rw [hcov, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, hA1, hA2]
    ring
  have hcut0 : cut f₀ =
      (ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ c p.1 ≠ c p.2)).card +
      2 * (Nv.filter (fun w => c w ≠ c v)).card := hsplit c
  have hcut1 : cut f₁ =
      (ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ c p.1 ≠ c p.2)).card +
      2 * (Nv.filter (fun w => c w = c v)).card := by
    have h1 := hsplit (extC f₁)
    have hother : ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ extC f₁ p.1 ≠ extC f₁ p.2) =
        ET.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ c p.1 ≠ c p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hET, ha, hb, hne⟩
        rw [hc₁ a, hc₁ b, if_neg ha, if_neg hb] at hne
        exact ⟨hET, ha, hb, hne⟩
      · rintro ⟨hET, ha, hb, hne⟩
        refine ⟨hET, ha, hb, ?_⟩
        rw [hc₁ a, hc₁ b, if_neg ha, if_neg hb]
        exact hne
    have hflip : Nv.filter (fun w => extC f₁ w ≠ extC f₁ v) = Nv.filter (fun w => c w = c v) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hw, hne⟩
        have hwv : w ≠ v := fun h => G.ne_of_adj (h ▸ (hNv w).mp hw) rfl
        rw [hc₁ w, hc₁ v, if_neg hwv, if_pos rfl] at hne
        refine ⟨hw, ?_⟩
        cases hcw : c w <;> cases hcv : c v <;> simp_all
      · rintro ⟨hw, heq⟩
        have hwv : w ≠ v := fun h => G.ne_of_adj (h ▸ (hNv w).mp hw) rfl
        refine ⟨hw, ?_⟩
        rw [hc₁ w, hc₁ v, if_neg hwv, if_pos rfl, heq]
        cases hcv : c v <;> simp
    rw [hother, hflip] at h1
    exact h1
  have hmax : cut f₁ ≤ cut f₀ := hf₀_max f₁ (Finset.mem_univ _)
  omega

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H1 := by
  classical
  intro V _ _ G hG
  let good : V → Set (V → Bool) := fun v =>
    {c | Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}}
  have hclosed : ∀ v : V, IsClosed (good v) := by
    intro v
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro c hc
    let N : Finset V := insert v (hG v).toFinset
    have hevent : ∀ᶠ d : V → Bool in 𝓝 c, ∀ w ∈ N, d w = c w := by
      refine (Filter.eventually_all_finset N).mpr fun w _ => ?_
      have ho : IsOpen {d : V → Bool | d w ∈ ({c w} : Set Bool)} :=
        (isOpen_discrete ({c w} : Set Bool)).preimage (continuous_apply w)
      have hm := ho.mem_nhds (show c w ∈ ({c w} : Set Bool) from rfl)
      exact Filter.mem_of_superset hm fun d hd => Set.mem_singleton_iff.mp hd
    filter_upwards [hevent] with d hd
    have hv : d v = c v := hd v (Finset.mem_insert_self v _)
    have hN : ∀ w : V, G.Adj v w → d w = c w := fun w hw =>
      hd w (Finset.mem_insert_of_mem ((hG v).mem_toFinset.mpr (by simpa using hw)))
    intro hd_good
    apply hc
    have hp : (fun w : V => G.Adj v w ∧ d w = d v) = (fun w : V => G.Adj v w ∧ c w = c v) := by
      funext w
      apply propext
      exact and_congr_right fun hw => by rw [hN w hw, hv]
    have hn : (fun w : V => G.Adj v w ∧ d w ≠ d v) = (fun w : V => G.Adj v w ∧ c w ≠ c v) := by
      funext w
      apply propext
      exact and_congr_right fun hw => by rw [hN w hw, hv]
    have he1 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hp
    have he2 := congrArg (fun p : V → Prop => Cardinal.mk {w : V // p w}) hn
    change Cardinal.mk {w : V // G.Adj v w ∧ d w = d v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ d w ≠ d v} at hd_good
    change Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}
    rwa [← he1, ← he2]
  have hfin : ∀ S : Finset V, (⋂ v ∈ S, good v).Nonempty := by
    intro S
    obtain ⟨c, hc⟩ := finite_cut_unfriendly G hG S
    exact ⟨c, Set.mem_iInter₂.mpr fun v hv => hc v hv⟩
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfin
  exact ⟨c, fun v => Set.mem_iInter.mp hc v⟩
