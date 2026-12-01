import OMAStatements.S_arxiv_2211_11626
-- Credit: @Oceanswave

open OMA.S_arxiv_2211_11626 (F E V summandRank sumIndependent imageRank)

private lemma finrank_span_pair_zmod2 {M : Type*} [AddCommGroup M] [Module F M]
    {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Module.finrank F (Submodule.span F ({x, y} : Set M)) = 2 := by
  have hz2 : ∀ a : F, a = 0 ∨ a = 1 := by decide
  have hli : LinearIndependent F ![x, y] :=
    (LinearIndependent.pair_iff' hx).mpr fun a => by
      rcases hz2 a with rfl | rfl
      · rw [zero_smul]; exact hy.symm
      · rw [one_smul]; exact hxy
  have hrange : Set.range ![x, y] = ({x, y} : Set M) := by
    ext z
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main := by
  classical
  intro K _ _ _ ⟨g, hg⟩
  have h2K : (1 : K) + 1 = 0 := by
    simpa using congrArg (algebraMap F K) (show (1 : F) + 1 = 0 by decide)
  have h2E : (1 : E) + 1 = 0 := by
    simpa using congrArg (algebraMap F E) (show (1 : F) + 1 = 0 by decide)
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
  have hω_ex : ∃ ω : E, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra hall
    have hsub : (Finset.univ : Finset E) ⊆ ({0, 1} : Finset E) := fun x _ => by
      by_contra hmem
      exact hall ⟨x, fun h0 => hmem (by simp [h0]), fun h1 => hmem (by simp [h1])⟩
    have hle : Fintype.card E ≤ ({0, 1} : Finset E).card := Finset.card_le_card hsub
    have hle2 : ({0, 1} : Finset E).card ≤ 2 := (Finset.card_insert_le 0 {1}).trans (by simp)
    omega
  obtain ⟨ω, hω0, hω1⟩ := hω_ex
  have hω3 : ω ^ 3 = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one ω hω0; rwa [hcardE] at h
  have hωsq : ω ^ 2 = ω + 1 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    have hsum : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
    linear_combination hsum - (ω + 1) * h2E
  have hspan_img : ∀ u₁ u₂ : V × V,
      Submodule.span K (g '' (Submodule.span F ({u₁, u₂} : Set (V × V)) : Set (V × V))) =
        Submodule.span K ({g u₁, g u₂} : Set (Fin 4 → K)) := by
    intro u₁ u₂
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, ← algebraMap_smul K a, ← algebraMap_smul K b]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rintro _ (rfl | rfl)
      · exact ⟨u₁, Submodule.subset_span (Set.mem_insert _ _), rfl⟩
      · exact ⟨u₂, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  have hle1 : ∀ v : Fin 4 → K, Module.finrank K (Submodule.span K ({v} : Set (Fin 4 → K))) ≤ 1 := by
    intro v
    have h := finrank_span_finset_le_card (R := K) ({v} : Finset (Fin 4 → K))
    dsimp only [Set.finrank] at h
    rw [Finset.coe_singleton, Finset.card_singleton] at h
    exact h
  have hle2 : ∀ v₁ v₂ : Fin 4 → K,
      Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 4 → K))) ≤ 2 := by
    intro v₁ v₂
    have h := finrank_span_finset_le_card (R := K) ({v₁, v₂} : Finset (Fin 4 → K))
    dsimp only [Set.finrank] at h
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans ((Finset.card_insert_le v₁ {v₂}).trans (by simp))
  have hdep : ∀ v₁ v₂ : Fin 4 → K, v₁ ≠ 0 →
      Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 4 → K))) ≠ 2 →
      ∃ c : K, c • v₁ = v₂ := by
    intro v₁ v₂ hv₁ hne
    have hle : Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 4 → K))) ≤
        Module.finrank K (Submodule.span K ({v₁} : Set (Fin 4 → K))) := by
      rw [finrank_span_singleton hv₁]; have h2 := hle2 v₁ v₂; omega
    have heq := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert v₁ {v₂}))) hle
    exact Submodule.mem_span_singleton.mp
      (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem v₁ rfl))
  have hindep : ∀ v₁ v₂ : Fin 4 → K,
      Module.finrank K (Submodule.span K ({v₁, v₂} : Set (Fin 4 → K))) = 2 →
      ∀ a b : K, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro v₁ v₂ heq a b hlin
    have hb : b = 0 := by
      by_contra hb0
      have hv₂ : v₂ = (-(b⁻¹ * a)) • v₁ := by
        have h1 : b⁻¹ • (a • v₁ + b • v₂) = 0 := by rw [hlin, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h1
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
      have hsub : Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) ≤
          Submodule.span K ({v₁} : Set (Fin 4 → K)) := Submodule.span_le.mpr fun _ h => by
        rcases h with rfl | rfl
        · exact Submodule.subset_span rfl
        · exact hv₂ ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hle := (Submodule.finrank_mono hsub).trans (hle1 v₁); omega
    have ha : a = 0 := by
      by_contra ha0
      rw [hb, zero_smul, add_zero] at hlin
      have hv₁ : v₁ = 0 := (smul_eq_zero.mp hlin).resolve_left ha0
      have hsub : Submodule.span K ({v₁, v₂} : Set (Fin 4 → K)) ≤
          Submodule.span K ({v₂} : Set (Fin 4 → K)) := Submodule.span_le.mpr fun _ h => by
        rcases h with rfl | rfl
        · exact hv₁ ▸ Submodule.zero_mem _
        · exact Submodule.subset_span rfl
      have hle := (Submodule.finrank_mono hsub).trans (hle1 v₂); omega
    exact ⟨ha, hb⟩
  have hsr_pos : ∀ (U : Submodule F V) (v : V), v ∈ U → v ≠ 0 → 1 ≤ summandRank U := by
    intro U v hv hv0
    have hle : Submodule.span E ({v} : Set V) ≤ Submodule.span E (U : Set V) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hv)
    have h := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hv0] at h
  have hsr_bot : summandRank ⊥ = 0 := by
    unfold summandRank
    have hbot : Submodule.span E ((⊥ : Submodule F V) : Set V) = ⊥ :=
      eq_bot_iff.mpr (Submodule.span_le.mpr fun x hx => by
        rw [SetLike.mem_coe, Submodule.mem_bot] at hx
        rw [hx]
        exact Submodule.zero_mem _)
    rw [hbot, finrank_bot]
  have hsr_line : ∀ v : V, v ≠ 0 → summandRank (Submodule.span F ({v, ω • v} : Set V)) ≤ 1 := by
    intro v hv0
    unfold summandRank
    have hsub : Submodule.span E (Submodule.span F ({v, ω • v} : Set V) : Set V) ≤
        Submodule.span E ({v} : Set V) := Submodule.span_le.mpr fun x hx => by
      rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩
      rw [← algebraMap_smul E a, ← algebraMap_smul E b, smul_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    exact (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hv0)
  have hsr_basis : ∀ a : E, a ≠ 0 →
      2 ≤ summandRank (Submodule.span F ({((a, 0) : V), ((0, 1) : V)} : Set V)) := by
    intro a ha0
    unfold summandRank
    have htop : Submodule.span E
        (Submodule.span F ({((a, 0) : V), ((0, 1) : V)} : Set V) : Set V) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, y⟩ _
      have heq : (x, y) = (x * a⁻¹) • ((a, 0) : V) + y • ((0, 1) : V) := by
        apply Prod.ext
        · simp [mul_assoc, inv_mul_cancel₀ ha0]
        · simp
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span (Set.mem_insert _ _))))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]
  let e₁ : V := (1, 0)
  let e₂ : V := (0, 1)
  have he₁0 : e₁ ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.fst h0)
  have hωe₁0 : ω • e₁ ≠ 0 := smul_ne_zero hω0 he₁0
  have he₂0 : e₂ ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have he₁ne : e₁ ≠ ω • e₁ := fun h0 => hω1 (by simpa [e₁] using (congrArg Prod.fst h0).symm)
  have hside_ind : ∀ (side : V →ₗ[F] V × V) (proj other : V × V →ₗ[F] V),
      (∀ v, proj (side v) = v) → (∀ v, other (side v) = 0) →
      (∀ W' : Submodule F (V × V),
        summandRank (W'.map (LinearMap.fst F V V)) + summandRank (W'.map (LinearMap.snd F V V)) =
        summandRank (W'.map proj) + summandRank (W'.map other)) →
      ∀ U : Submodule F V,
        sumIndependent (U.map side) ↔ ∀ W ≤ U, Module.finrank F W ≤ summandRank W := by
    intro side proj other hps hos hsum U
    have hinj : Function.Injective side := fun x y h => by
      have := congrArg proj h; rwa [hps, hps] at this
    constructor
    · intro hind W hWU
      have h1 := hind (W.map side) (Submodule.map_mono hWU)
      have hproj : (W.map side).map proj = W := by
        ext v; simp only [Submodule.mem_map]
        exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hps],
          fun hv => ⟨side v, ⟨v, hv, rfl⟩, hps v⟩⟩
      have hoth : (W.map side).map other = ⊥ := by
        ext v; simp only [Submodule.mem_map, Submodule.mem_bot]
        exact ⟨by rintro ⟨_, ⟨w, _, rfl⟩, rfl⟩; exact hos w,
          fun hv => hv ▸ ⟨side 0, ⟨0, Submodule.zero_mem W, rfl⟩, hos 0⟩⟩
      rw [hsum, hproj, hoth, hsr_bot, add_zero,
        ← (Submodule.equivMapOfInjective side hinj W).finrank_eq] at h1
      exact h1
    · intro hind W' hW'U
      let W := W'.map proj
      have hWU : W ≤ U := by
        rintro _ ⟨x, hx, rfl⟩
        rcases Submodule.mem_map.mp (hW'U hx) with ⟨v, hv, rfl⟩
        rwa [hps]
      have hW'eq : W' = W.map side := by
        ext x; simp only [Submodule.mem_map, W]
        refine ⟨fun hx => ?_, ?_⟩
        · rcases Submodule.mem_map.mp (hW'U hx) with ⟨v, _, rfl⟩
          exact ⟨v, ⟨side v, hx, hps v⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rcases Submodule.mem_map.mp (hW'U hy) with ⟨v, _, rfl⟩
          rwa [hps]
      have hfin : Module.finrank F W' = Module.finrank F W := by
        rw [hW'eq]; exact (Submodule.equivMapOfInjective side hinj W).finrank_eq.symm
      rw [hsum, hfin]
      exact (hind W hWU).trans (Nat.le_add_right _ _)
  have heigen : ∀ (side : V →ₗ[F] V × V), Function.Injective side →
      (∀ U : Submodule F V,
        sumIndependent (U.map side) ↔ ∀ W ≤ U, Module.finrank F W ≤ summandRank W) →
      ∃ c : K, c ^ 2 = c + 1 ∧ g (side (ω • e₁)) = c • g (side e₁) := by
    intro side hside_inj hside_ind
    let h : V →ₗ[F] (Fin 4 → K) := g.comp side
    have himg1 : ∀ v : V,
        imageRank K g ((Submodule.span F ({v} : Set V)).map side) =
          Module.finrank K (Submodule.span K ({h v} : Set (Fin 4 → K))) := fun v => by
      unfold imageRank; rw [Submodule.map_span, Set.image_singleton]
      have h1 := hspan_img (side v) (side v)
      rw [Set.pair_eq_singleton, Set.pair_eq_singleton] at h1
      exact congrArg (fun S : Submodule K (Fin 4 → K) => Module.finrank K S) h1
    have himg2 : ∀ v₁ v₂ : V,
        imageRank K g ((Submodule.span F ({v₁, v₂} : Set V)).map side) =
          Module.finrank K (Submodule.span K ({h v₁, h v₂} : Set (Fin 4 → K))) := fun v₁ v₂ => by
      unfold imageRank; rw [Submodule.map_span, Set.image_pair]
      exact congrArg (fun S : Submodule K (Fin 4 → K) => Module.finrank K S)
        (hspan_img (side v₁) (side v₂))
    have h_ne0 : ∀ v : V, v ≠ 0 → h v ≠ 0 := by
      intro v hv0 hzero
      let U := Submodule.span F ({v} : Set V)
      have hfinU : Module.finrank F U = 1 := finrank_span_singleton hv0
      have hindU : ∀ W ≤ U, Module.finrank F W ≤ summandRank W := fun W hWU => by
        have hWle : Module.finrank F W ≤ 1 := (Submodule.finrank_mono hWU).trans_eq hfinU
        rcases Nat.eq_zero_or_pos (Module.finrank F W) with h0 | hpos
        · omega
        · let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
          obtain ⟨⟨x, hxW⟩, hxne⟩ := exists_ne (0 : W)
          exact hWle.trans (hsr_pos W x hxW (fun h0 => hxne (Subtype.ext h0)))
      have hrank := (hg (U.map side)).mp ((hside_ind U).mpr hindU)
      rw [himg1 v, ← (Submodule.equivMapOfInjective side hside_inj U).finrank_eq, hfinU,
        hzero, Submodule.span_zero_singleton, finrank_bot] at hrank; omega
    have h_smul : ∀ v : V, v ≠ 0 → ∃ c : K, h (ω • v) = c • h v := by
      intro v hv0
      have hωv0 : ω • v ≠ 0 := smul_ne_zero hω0 hv0
      have hne : v ≠ ω • v := fun heq => by
        have hsub : (ω - 1) • v = 0 := by rw [sub_smul, one_smul, ← heq, sub_self]
        exact hv0 ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω1))
      let U := Submodule.span F ({v, ω • v} : Set V)
      have hfinU : Module.finrank F U = 2 := finrank_span_pair_zmod2 hv0 hωv0 hne
      have hnotind : ¬ sumIndependent (U.map side) := fun hindU => by
        have h1 := ((hside_ind U).mp hindU) U le_rfl
        have h2 : summandRank U ≤ 1 := hsr_line v hv0
        omega
      have hne2 : Module.finrank K (Submodule.span K ({h v, h (ω • v)} : Set (Fin 4 → K))) ≠ 2 := by
        intro h2; apply hnotind; refine (hg (U.map side)).mpr ?_
        rw [himg2 v (ω • v), ← (Submodule.equivMapOfInjective side hside_inj U).finrank_eq,
          hfinU, h2]
      obtain ⟨c, hc⟩ := hdep (h v) (h (ω • v)) (h_ne0 v hv0) hne2
      exact ⟨c, hc.symm⟩
    have h_pair : ∀ a : E, a ≠ 0 →
        Module.finrank K (Submodule.span K ({h (a, 0), h (0, 1)} : Set (Fin 4 → K))) = 2 := by
      intro a ha0
      let u₁ : V := (a, 0); let u₂ : V := (0, 1)
      let U := Submodule.span F ({u₁, u₂} : Set V)
      have hfinU : Module.finrank F U = 2 := finrank_span_pair_zmod2
        (fun h0 => ha0 (congrArg Prod.fst h0)) (fun h0 => one_ne_zero (congrArg Prod.snd h0))
        (fun h0 => ha0 (congrArg Prod.fst h0))
      have hindU : ∀ W ≤ U, Module.finrank F W ≤ summandRank W := fun W hWU => by
        have hWle : Module.finrank F W ≤ 2 := (Submodule.finrank_mono hWU).trans_eq hfinU
        rcases lt_or_eq_of_le hWle with hlt | heq2
        · rcases Nat.eq_zero_or_pos (Module.finrank F W) with h0 | hpos
          · omega
          · let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
            obtain ⟨⟨x, hxW⟩, hxne⟩ := exists_ne (0 : W)
            have h1 := hsr_pos W x hxW (fun h0 => hxne (Subtype.ext h0)); omega
        · rw [Submodule.eq_of_le_of_finrank_le hWU (by omega), hfinU]; exact hsr_basis a ha0
      have hrank := (hg (U.map side)).mp ((hside_ind U).mpr hindU)
      rwa [himg2 u₁ u₂, ← (Submodule.equivMapOfInjective side hside_inj U).finrank_eq,
        hfinU] at hrank
    have hsame : ∀ (u : V) (cu cv : K), u + e₂ ≠ 0 →
        Module.finrank K (Submodule.span K ({h u, h e₂} : Set (Fin 4 → K))) = 2 →
        h (ω • u) = cu • h u → h (ω • e₂) = cv • h e₂ → cu = cv := by
      intro u cu cv hsum0 hr2 hcu hcv
      obtain ⟨cs, hcs⟩ := h_smul (u + e₂) hsum0
      have hadd : cs • h u + cs • h e₂ = cu • h u + cv • h e₂ := by
        calc cs • h u + cs • h e₂ = cs • h (u + e₂) := by rw [map_add, smul_add]
          _ = h (ω • (u + e₂)) := hcs.symm
          _ = h (ω • u) + h (ω • e₂) := by rw [smul_add, map_add]
          _ = cu • h u + cv • h e₂ := by rw [hcu, hcv]
      have hlin : (cu - cs) • h u + (cv - cs) • h e₂ = 0 := by
        rw [sub_smul, sub_smul]
        calc cu • h u - cs • h u + (cv • h e₂ - cs • h e₂)
            = (cu • h u + cv • h e₂) - (cs • h u + cs • h e₂) := by abel
          _ = 0 := sub_eq_zero.mpr hadd.symm
      have h0 := hindep (h u) (h e₂) hr2 (cu - cs) (cv - cs) hlin
      exact (sub_eq_zero.mp h0.1).trans (sub_eq_zero.mp h0.2).symm
    obtain ⟨c₁, hc₁⟩ := h_smul e₁ he₁0
    obtain ⟨c₁', hc₁'⟩ := h_smul (ω • e₁) hωe₁0
    obtain ⟨c₂, hc₂⟩ := h_smul e₂ he₂0
    have hc12 : c₁ = c₂ := hsame e₁ c₁ c₂
      (fun h0 => (one_ne_zero : (1 : E) ≠ 0) (by simpa [e₁, e₂] using congrArg Prod.fst h0))
      (h_pair 1 one_ne_zero) hc₁ hc₂
    have hωe₁_eq : ω • e₁ = (ω, 0) := by apply Prod.ext <;> simp [e₁]
    have hc1'_eq : c₁' = c₁ := (hsame (ω • e₁) c₁' c₂
      (fun h0 => hω0 (by simpa [e₁, e₂] using congrArg Prod.fst h0))
      (by rw [hωe₁_eq]; exact h_pair ω hω0) hc₁' hc₂).trans hc12.symm
    have hωω : ω • (ω • e₁) = ω • e₁ + e₁ := by
      rw [smul_smul, ← sq, hωsq, add_smul, one_smul]
    have hquad : (c₁ ^ 2 - (c₁ + 1)) • h e₁ = 0 := by
      have heq1 : (c₁ ^ 2) • h e₁ = (c₁ + 1) • h e₁ := by
        calc (c₁ ^ 2) • h e₁ = c₁ • (c₁ • h e₁) := by rw [sq, mul_smul]
          _ = c₁' • h (ω • e₁) := by rw [hc₁, hc1'_eq]
          _ = h (ω • (ω • e₁)) := hc₁'.symm
          _ = h (ω • e₁) + h e₁ := by rw [hωω, map_add]
          _ = (c₁ + 1) • h e₁ := by rw [hc₁, add_smul, one_smul]
      rw [sub_smul, heq1, sub_self]
    exact ⟨c₁, sub_eq_zero.mp ((smul_eq_zero.mp hquad).resolve_right (h_ne0 e₁ he₁0)), hc₁⟩
  obtain ⟨c₁, hc₁sq, hc₁⟩ := heigen (LinearMap.inl F V V) (fun _ _ h => congrArg Prod.fst h)
    (hside_ind (LinearMap.inl F V V) (LinearMap.fst F V V) (LinearMap.snd F V V)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  obtain ⟨c₂, hc₂sq, hc₂⟩ := heigen (LinearMap.inr F V V) (fun _ _ h => congrArg Prod.snd h)
    (hside_ind (LinearMap.inr F V V) (LinearMap.snd F V V) (LinearMap.fst F V V)
      (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.add_comm _ _))
  have hcontra : ∀ v₂ : V, v₂ ≠ 0 → v₂ ≠ e₁ → g (ω • e₁, v₂) = c₁ • g (e₁, e₁) → False := by
    intro v₂ hv₂0 hv₂1 hgdep
    let u₁ : V × V := (e₁, e₁); let u₂ : V × V := (ω • e₁, v₂)
    let U := Submodule.span F ({u₁, u₂} : Set (V × V))
    have hfinU : Module.finrank F U = 2 := finrank_span_pair_zmod2
      (fun h0 => he₁0 (congrArg Prod.fst h0)) (fun h0 => hωe₁0 (congrArg Prod.fst h0))
      (fun h0 => he₁ne (congrArg Prod.fst h0))
    have hadd_ne0 : ∀ x y : V, x ≠ y → x + y ≠ 0 := fun x y hxy hsum => by
      apply hxy
      have h2v : x + x = 0 := by
        have h := congrArg (· • x) h2E; rw [add_smul, one_smul, zero_smul] at h; exact h
      calc x = x + (x + y) - (x + x) := by rw [hsum, h2v]; abel
        _ = y := by abel
    have hz2 : ∀ a : F, a = 0 ∨ a = 1 := by decide
    have hindU : sumIndependent U := fun W hWU => by
      have hWle : Module.finrank F W ≤ 2 := (Submodule.finrank_mono hWU).trans_eq hfinU
      rcases Nat.eq_zero_or_pos (Module.finrank F W) with h0 | hpos
      · omega
      · let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨⟨x, hxW⟩, hxne⟩ := exists_ne (0 : W)
        have hx0 : x ≠ 0 := fun h0 => hxne (Subtype.ext h0)
        rcases Submodule.mem_span_pair.mp (hWU hxW) with ⟨a, b, hab⟩
        have hboth : x.1 ≠ 0 ∧ x.2 ≠ 0 := by
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
          · rw [zero_smul, zero_smul, add_zero] at hab; exact False.elim (hx0 hab.symm)
          · rw [zero_smul, one_smul, zero_add] at hab; rw [← hab]; exact ⟨hωe₁0, hv₂0⟩
          · rw [one_smul, zero_smul, add_zero] at hab; rw [← hab]; exact ⟨he₁0, he₁0⟩
          · rw [one_smul, one_smul] at hab; rw [← hab]
            exact ⟨hadd_ne0 e₁ (ω • e₁) he₁ne, hadd_ne0 e₁ v₂ hv₂1.symm⟩
        have h1 := hsr_pos (W.map (LinearMap.fst F V V)) x.1 ⟨x, hxW, rfl⟩ hboth.1
        have h2 := hsr_pos (W.map (LinearMap.snd F V V)) x.2 ⟨x, hxW, rfl⟩ hboth.2
        omega
    have himgU : imageRank K g U ≤ 1 := by
      unfold imageRank; rw [hspan_img u₁ u₂]
      have hsub : Submodule.span K ({g u₁, g u₂} : Set (Fin 4 → K)) ≤
          Submodule.span K ({g u₁} : Set (Fin 4 → K)) := Submodule.span_le.mpr fun _ h => by
        rcases h with rfl | rfl
        · exact Submodule.subset_span rfl
        · exact hgdep ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hsub).trans (hle1 (g u₁))
    have hrank := (hg U).mp hindU; omega
  have hfac : (c₂ - c₁) * (c₂ - (c₁ + 1)) = 0 := by
    linear_combination hc₂sq + hc₁sq + (1 + c₁ - c₁ * c₂) * h2K
  rcases mul_eq_zero.mp hfac with h | h
  · have hc21 : c₂ = c₁ := sub_eq_zero.mp h
    refine hcontra (ω • e₁) hωe₁0 he₁ne.symm ?_
    have hsplit1 : (ω • e₁, ω • e₁) = (ω • e₁, (0 : V)) + ((0 : V), ω • e₁) := by
      apply Prod.ext <;> simp
    have hsplit2 : (e₁, e₁) = (e₁, (0 : V)) + ((0 : V), e₁) := by apply Prod.ext <;> simp
    rw [hsplit1, hsplit2, map_add, map_add]
    change g (LinearMap.inl F V V (ω • e₁)) + g (LinearMap.inr F V V (ω • e₁)) =
      c₁ • (g (LinearMap.inl F V V e₁) + g (LinearMap.inr F V V e₁))
    rw [hc₁, hc₂, hc21, smul_add]
  · have hc21 : c₂ = c₁ + 1 := sub_eq_zero.mp h
    have hω1' : ω + 1 ≠ 0 := fun h0 => hω1 (by linear_combination h0 - h2E)
    refine hcontra ((ω + 1) • e₁) (smul_ne_zero hω1' he₁0) (fun h0 => hω0 (by
      have h1 : ω + 1 = 1 := by simpa [e₁] using congrArg Prod.fst h0
      linear_combination h1)) ?_
    have hsplit1 : (ω • e₁, (ω + 1) • e₁) =
        (ω • e₁, (0 : V)) + ((0 : V), ω • e₁) + ((0 : V), e₁) := by
      apply Prod.ext
      · simp
      · change (ω + 1) • e₁ = (0 : V) + ω • e₁ + e₁; rw [zero_add, add_smul, one_smul]
    have hsplit2 : (e₁, e₁) = (e₁, (0 : V)) + ((0 : V), e₁) := by apply Prod.ext <;> simp
    have hcoeff : (c₁ + 1) + 1 = c₁ := by linear_combination h2K
    rw [hsplit1, hsplit2, map_add, map_add, map_add]
    change g (LinearMap.inl F V V (ω • e₁)) + g (LinearMap.inr F V V (ω • e₁)) +
        g (LinearMap.inr F V V e₁) =
      c₁ • (g (LinearMap.inl F V V e₁) + g (LinearMap.inr F V V e₁))
    rw [hc₁, hc₂, hc21, smul_add, add_assoc]
    congr 1
    calc (c₁ + 1) • g (LinearMap.inr F V V e₁) + g (LinearMap.inr F V V e₁)
        = ((c₁ + 1) + 1) • g (LinearMap.inr F V V e₁) := by rw [add_smul (c₁ + 1) 1, one_smul]
      _ = c₁ • g (LinearMap.inr F V V e₁) := by rw [hcoeff]
