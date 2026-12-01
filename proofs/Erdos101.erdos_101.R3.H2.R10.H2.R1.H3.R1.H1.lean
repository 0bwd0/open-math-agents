import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1
-- Credit: @Oceanswave
/-! Uniform averaging over all 4-colorings of `S = F.biUnion row`: each 4-element row is rainbow on `24 * 4 ^ (|S| - 4) ≥ 4 ^ |S| / 16` colorings. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H1 := by
  classical
  intro P E _ F row hrow
  let S : Finset P := F.biUnion row
  let ext : (↥S → Fin 4) → P → Fin 4 := fun c p => if h : p ∈ S then c ⟨p, h⟩ else 0
  let good : (↥S → Fin 4) → E → Prop := fun c e =>
    ∀ i : Fin 4, ((row e).filter (fun p => ext c p = i)).card = 1
  let Ω : Finset (↥S → Fin 4) := Finset.univ
  have hΩcard : Ω.card = 4 ^ S.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hper : ∀ e ∈ F, Ω.card ≤ 16 * (Ω.filter (fun c => good c e)).card := by
    intro e he
    let T : Finset P := row e
    have hTS : T ⊆ S := Finset.subset_biUnion_of_mem row he
    have hTcard : T.card = 4 := hrow e he
    let eqv : ↥T ≃ Fin 4 := T.equivFinOfCardEq hTcard
    let φ : Equiv.Perm (Fin 4) × (↥(S \ T) → Fin 4) → (↥S → Fin 4) := fun p x =>
      if hx : x.1 ∈ T then p.1 (eqv ⟨x.1, hx⟩)
      else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hmaps : Set.MapsTo φ (Finset.univ : Finset (Equiv.Perm (Fin 4) × (↥(S \ T) → Fin 4)))
        (Ω.filter (fun c => good c e)) := by
      intro ⟨π, f⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      let x := eqv.symm (π.symm i)
      have hsing : T.filter (fun p => ext (φ (π, f)) p = i) = {x.1} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hcol⟩
          dsimp only [ext, φ] at hcol
          rw [dif_pos (hTS hp), dif_pos hp] at hcol
          have h1 : eqv ⟨p, hp⟩ = π.symm i := by
            rw [← hcol, Equiv.symm_apply_apply]
          have h2 : (⟨p, hp⟩ : ↥T) = x := by
            dsimp only [x]
            rw [← h1, Equiv.symm_apply_apply]
          exact congrArg Subtype.val h2
        · rintro rfl
          refine ⟨x.2, ?_⟩
          dsimp only [ext, φ]
          rw [dif_pos (hTS x.2), dif_pos x.2]
          change π (eqv x) = i
          dsimp only [x]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (T.filter (fun p => ext (φ (π, f)) p = i)).card = 1
      rw [hsing, Finset.card_singleton]
    have hinj : Set.InjOn φ (Finset.univ : Finset (Equiv.Perm (Fin 4) × (↥(S \ T) → Fin 4))) := by
      rintro ⟨π₁, f₁⟩ _ ⟨π₂, f₂⟩ _ hEq
      have hπ : π₁ = π₂ := Equiv.ext fun k => by
        let x := eqv.symm k
        have hk := congrFun hEq ⟨x.1, hTS x.2⟩
        dsimp only [φ] at hk
        rw [dif_pos x.2, dif_pos x.2] at hk
        change π₁ (eqv x) = π₂ (eqv x) at hk
        dsimp only [x] at hk
        rwa [Equiv.apply_symm_apply] at hk
      have hf : f₁ = f₂ := by
        funext y
        have hy := Finset.mem_sdiff.mp y.2
        have hfy := congrFun hEq ⟨y.1, hy.1⟩
        dsimp only [φ] at hfy
        rw [dif_neg hy.2, dif_neg hy.2] at hfy
        exact hfy
      exact Prod.ext hπ hf
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    have hdom : (Finset.univ : Finset (Equiv.Perm (Fin 4) × (↥(S \ T) → Fin 4))).card =
        24 * 4 ^ (S \ T).card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_coe]
      rfl
    have hsplit : (S \ T).card + 4 = S.card := by
      rw [← hTcard]
      exact Finset.card_sdiff_add_card_eq_card hTS
    calc Ω.card = 4 ^ S.card := hΩcard
      _ = 4 ^ ((S \ T).card + 4) := by rw [hsplit]
      _ = 256 * 4 ^ (S \ T).card := by rw [pow_add]; ring
      _ ≤ 16 * (24 * 4 ^ (S \ T).card) := by
          have h256 : 256 ≤ 16 * 24 := by decide
          exact (Nat.mul_le_mul_right _ h256).trans_eq (Nat.mul_assoc 16 24 _)
      _ ≤ 16 * (Ω.filter (fun c => good c e)).card :=
          Nat.mul_le_mul_left 16 (hdom ▸ hle)
  have hsum : F.card * Ω.card ≤ 16 * ∑ c ∈ Ω, (F.filter (fun e => good c e)).card := by
    calc F.card * Ω.card
        = ∑ _e ∈ F, Ω.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ e ∈ F, 16 * (Ω.filter (fun c => good c e)).card := Finset.sum_le_sum hper
      _ = 16 * ∑ e ∈ F, (Ω.filter (fun c => good c e)).card := by rw [Finset.mul_sum]
      _ = 16 * ∑ e ∈ F, ∑ c ∈ Ω, if good c e then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = 16 * ∑ c ∈ Ω, ∑ e ∈ F, if good c e then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = 16 * ∑ c ∈ Ω, (F.filter (fun e => good c e)).card := by
          simp_rw [Finset.card_filter]
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hmax⟩ :=
    Finset.exists_max_image Ω (fun c => (F.filter (fun e => good c e)).card) hΩne
  have htop : ∑ c ∈ Ω, (F.filter (fun e => good c e)).card ≤
      Ω.card * (F.filter (fun e => good c₀ e)).card := by
    calc ∑ c ∈ Ω, (F.filter (fun e => good c e)).card
        ≤ ∑ _c ∈ Ω, (F.filter (fun e => good c₀ e)).card := Finset.sum_le_sum hmax
      _ = Ω.card * (F.filter (fun e => good c₀ e)).card := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : F.card * Ω.card ≤ (16 * (F.filter (fun e => good c₀ e)).card) * Ω.card := by
    calc F.card * Ω.card
        ≤ 16 * ∑ c ∈ Ω, (F.filter (fun e => good c e)).card := hsum
      _ ≤ 16 * (Ω.card * (F.filter (fun e => good c₀ e)).card) := Nat.mul_le_mul_left 16 htop
      _ = (16 * (F.filter (fun e => good c₀ e)).card) * Ω.card := by ring
  refine ⟨ext c₀, F.filter (fun e => good c₀ e), Finset.filter_subset _ _,
    le_of_mul_le_mul_right hmul (Finset.card_pos.mpr hΩne), fun e he => (Finset.mem_filter.mp he).2⟩
