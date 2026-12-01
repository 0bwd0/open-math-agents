import OMAStatements.S_mo_181754

namespace OMA.Proof_mo_181754

open OMA.S_mo_181754

private noncomputable def repLinearEquiv {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (g : G) : V ≃ₗ[k] V where
  toLinearMap := ρ g
  invFun := ρ g⁻¹
  left_inv v := by
    change (ρ g⁻¹ * ρ g) v = v
    rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  right_inv v := by
    change (ρ g * ρ g⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

private lemma iSupIndep_snoc {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {m : ℕ} (A : Fin m → Submodule k V) (B : Submodule k V)
    (hA : iSupIndep A) (hdisj : Disjoint (⨆ i, A i) B) :
    iSupIndep (Fin.snoc A B) := by
  intro j
  refine Fin.lastCases ?_ ?_ j
  · rw [Fin.snoc_last]
    refine hdisj.symm.mono_right ?_
    refine iSup₂_le fun k hk => ?_
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
    rw [Fin.snoc_castSucc]
    exact le_iSup A l
  · intro i
    rw [Fin.snoc_castSucc]
    have hsup : (⨆ k, ⨆ (_ : k ≠ i.castSucc), Fin.snoc A B k) ≤
        (⨆ l, ⨆ (_ : l ≠ i), A l) ⊔ B := by
      refine iSup₂_le ?_
      refine Fin.lastCases ?_ ?_
      · intro _
        rw [Fin.snoc_last]
        exact le_sup_right
      · intro l hk
        rw [Fin.snoc_castSucc]
        have hli : l ≠ i := fun h => hk (congrArg Fin.castSucc h)
        exact le_trans (le_iSup₂ (f := fun l _ => A l) l hli) le_sup_left
    refine Disjoint.mono_right hsup ?_
    rw [Submodule.disjoint_def]
    intro x hx hxSB
    rw [Submodule.mem_sup] at hxSB
    rcases hxSB with ⟨s, hs, b, hb, hsb⟩
    have hxU : x ∈ ⨆ l, A l := le_iSup A i hx
    have hsU : s ∈ ⨆ l, A l := by
      have hle : (⨆ l, ⨆ (_ : l ≠ i), A l) ≤ ⨆ l, A l := iSup₂_le fun l _ => le_iSup A l
      exact hle hs
    have hbU : b ∈ ⨆ l, A l := by
      have hbeq : b = x - s := by
        rw [← hsb]
        abel
      rw [hbeq]
      exact Submodule.sub_mem _ hxU hsU
    have hb0 : b = 0 := Submodule.disjoint_def.mp hdisj b hbU hb
    have hxs : x = s := by
      rw [← hsb, hb0, add_zero]
    rw [hxs] at hx ⊢
    exact Submodule.disjoint_def.mp (hA i) s hx hs

private theorem main_proved :
    ∀ (k : Type u) [Field k] (G : Type v) [Group G] (N : Subgroup G) [N.Normal]
      (V : Type w) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), ρ.IsIrreducible →
      ∃ (n : ℕ) (W : Fin n → Subrepresentation (ρ.comp N.subtype)),
        DirectSum.IsInternal (fun i => (W i).toSubmodule) ∧
        (∀ i, (W i).toRepresentation.IsIrreducible) ∧
        ∀ i j, Module.finrank k (W i).toSubmodule = Module.finrank k (W j).toSubmodule := by
  intro k _ G _ N hN V _ _ _ ρ hρ
  classical
  let ρN := ρ.comp N.subtype
  have htop_ne_bot : (⊤ : Submodule k V) ≠ ⊥ := by
    intro htop
    have hne : (⊤ : Subrepresentation ρ) ≠ ⊥ := top_ne_bot
    apply hne
    apply Subrepresentation.toSubmodule_injective
    exact htop
  have hex_nonempty : ∃ d : ℕ, ∃ W : Subrepresentation ρN,
      W ≠ ⊥ ∧ Module.finrank k W.toSubmodule = d := by
    refine ⟨Module.finrank k (⊤ : Submodule k V), ⊤, ?_, rfl⟩
    intro h
    apply htop_ne_bot
    exact congrArg Subrepresentation.toSubmodule h
  let d₀ : ℕ := Nat.find hex_nonempty
  obtain ⟨W₀, hW₀_ne, hW₀_dim⟩ := Nat.find_spec hex_nonempty
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have hdim0 : Module.finrank k W₀.toSubmodule = 0 := by omega
    have hnot : ¬ Nontrivial W₀.toSubmodule := by
      rw [← Module.finrank_pos_iff (R := k)]
      omega
    apply hW₀_ne
    apply Subrepresentation.toSubmodule_injective
    change W₀.toSubmodule = ⊥
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    apply hnot
    exact ⟨⟨⟨x, hx⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
  have hW₀_irred : W₀.toRepresentation.IsIrreducible := by
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro hbot
      have hnt : Nontrivial W₀.toSubmodule := by
        rw [← Module.finrank_pos_iff (R := k), hW₀_dim]
        exact hd₀_pos
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt.exists_pair_ne
      have htop_sub : (⊤ : Subrepresentation W₀.toRepresentation).toSubmodule = ⊤ := rfl
      have hbot_sub : (⊥ : Subrepresentation W₀.toRepresentation).toSubmodule = ⊥ := rfl
      have heq := congrArg Subrepresentation.toSubmodule hbot.symm
      rw [htop_sub, hbot_sub] at heq
      apply hxy
      have hx0 : (⟨x, hx⟩ : W₀.toSubmodule) = 0 := by
        have hmem : (⟨x, hx⟩ : W₀.toSubmodule) ∈ (⊤ : Submodule k W₀.toSubmodule) := trivial
        rwa [heq, Submodule.mem_bot] at hmem
      have hy0 : (⟨y, hy⟩ : W₀.toSubmodule) = 0 := by
        have hmem : (⟨y, hy⟩ : W₀.toSubmodule) ∈ (⊤ : Submodule k W₀.toSubmodule) := trivial
        rwa [heq, Submodule.mem_bot] at hmem
      exact hx0.trans hy0.symm
    · intro U
      let U' : Subrepresentation ρN :=
        { toSubmodule := U.toSubmodule.map W₀.toSubmodule.subtype
          apply_mem_toSubmodule := by
            rintro n _ ⟨⟨v, hv⟩, hvU, rfl⟩
            refine ⟨W₀.toRepresentation n ⟨v, hv⟩, U.apply_mem_toSubmodule n hvU, rfl⟩ }
      have hU'_le : U'.toSubmodule ≤ W₀.toSubmodule := by
        rintro _ ⟨⟨v, hv⟩, _, rfl⟩
        exact hv
      by_cases hU0 : U' = ⊥
      · left
        apply Subrepresentation.toSubmodule_injective
        change U.toSubmodule = ⊥
        rw [Submodule.eq_bot_iff]
        rintro ⟨v, hv⟩ hvU
        have hv0 : v ∈ U'.toSubmodule := ⟨⟨v, hv⟩, hvU, rfl⟩
        have hbot : U'.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hU0
        rw [hbot, Submodule.mem_bot] at hv0
        exact Subtype.ext hv0
      · right
        have hd_le : d₀ ≤ Module.finrank k U'.toSubmodule :=
          Nat.find_min' hex_nonempty ⟨U', hU0, rfl⟩
        have hdim' : Module.finrank k W₀.toSubmodule = d₀ := hW₀_dim
        rw [← hdim'] at hd_le
        have hU'_eq : U'.toSubmodule = W₀.toSubmodule :=
          Submodule.eq_of_le_of_finrank_le hU'_le hd_le
        apply Subrepresentation.toSubmodule_injective
        change U.toSubmodule = ⊤
        rw [eq_top_iff]
        rintro ⟨v, hv⟩ _
        have hvU' : v ∈ U'.toSubmodule := by rw [hU'_eq]; exact hv
        rcases hvU' with ⟨⟨w, hw⟩, hwU, hvw⟩
        have hsub : (⟨v, hv⟩ : W₀.toSubmodule) = ⟨w, hw⟩ := Subtype.ext hvw.symm
        rwa [hsub]
  let gW (g : G) : Subrepresentation ρN :=
    { toSubmodule := W₀.toSubmodule.map (ρ g)
      apply_mem_toSubmodule := by
        rintro n _ ⟨v, hv, rfl⟩
        have hn' : g⁻¹ * (n : G) * g ∈ N := hN.conj_mem' (n : G) n.2 g
        refine ⟨(ρ (g⁻¹ * (n : G) * g)) v, W₀.apply_mem_toSubmodule ⟨g⁻¹ * (n : G) * g, hn'⟩ hv, ?_⟩
        change (ρ g * ρ (g⁻¹ * (n : G) * g)) v = (ρ (n : G) * ρ g) v
        rw [← map_mul, ← map_mul]
        congr 2
        group }
  have hgW_dim : ∀ g : G, Module.finrank k (gW g).toSubmodule = d₀ := fun g => by
    dsimp [gW]
    have hdim : Module.finrank k W₀.toSubmodule = d₀ := hW₀_dim
    rw [← hdim]
    exact LinearEquiv.finrank_map_eq (repLinearEquiv ρ g) W₀.toSubmodule
  have hgW_irred : ∀ g : G, (gW g).toRepresentation.IsIrreducible := by
    intro g
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro hbot
      have hnt : Nontrivial (gW g).toSubmodule := by
        rw [← Module.finrank_pos_iff (R := k), hgW_dim g]
        exact hd₀_pos
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hnt.exists_pair_ne
      have heq := congrArg Subrepresentation.toSubmodule hbot.symm
      change (⊤ : Submodule k (gW g).toSubmodule) = ⊥ at heq
      apply hxy
      have hx0 : (⟨x, hx⟩ : (gW g).toSubmodule) = 0 := by
        have hmem : (⟨x, hx⟩ : (gW g).toSubmodule) ∈ (⊤ : Submodule k (gW g).toSubmodule) := trivial
        rwa [heq, Submodule.mem_bot] at hmem
      have hy0 : (⟨y, hy⟩ : (gW g).toSubmodule) = 0 := by
        have hmem : (⟨y, hy⟩ : (gW g).toSubmodule) ∈ (⊤ : Submodule k (gW g).toSubmodule) := trivial
        rwa [heq, Submodule.mem_bot] at hmem
      exact hx0.trans hy0.symm
    · intro U
      let U0 : Subrepresentation W₀.toRepresentation :=
        { toSubmodule :=
            { carrier := {w : W₀.toSubmodule | ∃ hw : (ρ g) w.1 ∈ (gW g).toSubmodule,
                (⟨(ρ g) w.1, hw⟩ : (gW g).toSubmodule) ∈ U.toSubmodule}
              add_mem' := by
                rintro a b ⟨ha, haU⟩ ⟨hb, hbU⟩
                have hab : (ρ g) (a + b).1 ∈ (gW g).toSubmodule := by
                  rw [Submodule.coe_add, map_add]
                  exact Submodule.add_mem _ ha hb
                refine ⟨hab, ?_⟩
                have heq : (⟨(ρ g) (a + b).1, hab⟩ : (gW g).toSubmodule) =
                    ⟨(ρ g) a.1, ha⟩ + ⟨(ρ g) b.1, hb⟩ := by
                  ext; simp [Submodule.coe_add, map_add]
                rw [heq]
                exact U.toSubmodule.add_mem haU hbU
              zero_mem' := by
                have h0 : (ρ g) (0 : W₀.toSubmodule).1 ∈ (gW g).toSubmodule := by
                  simp
                refine ⟨h0, ?_⟩
                have hz0 : (⟨(ρ g) (0 : W₀.toSubmodule).1, h0⟩ : (gW g).toSubmodule) = 0 := by
                  ext; simp
                rw [hz0]
                exact U.toSubmodule.zero_mem
              smul_mem' := by
                rintro c a ⟨ha, haU⟩
                have hca : (ρ g) (c • a).1 ∈ (gW g).toSubmodule := by
                  simpa using Submodule.smul_mem _ c ha
                refine ⟨hca, ?_⟩
                simpa using U.toSubmodule.smul_mem c haU }
          apply_mem_toSubmodule := by
            rintro n w ⟨hw, hwU⟩
            have hconj : g * (n : G) * g⁻¹ ∈ N := hN.conj_mem (n : G) n.2 g
            have hw1 : (ρ g) (W₀.toRepresentation n w).1 =
                (ρN ⟨g * (n : G) * g⁻¹, hconj⟩) ((ρ g) w.1) := by
              change (ρ g * ρ (n : G)) w.1 = (ρ (g * (n : G) * g⁻¹) * ρ g) w.1
              rw [← map_mul, ← map_mul]
              congr 2
              group
            have hmem : (ρ g) (W₀.toRepresentation n w).1 ∈ (gW g).toSubmodule := by
              rw [hw1]
              exact (gW g).apply_mem_toSubmodule ⟨_, hconj⟩ hw
            refine ⟨hmem, ?_⟩
            have hstep := U.apply_mem_toSubmodule ⟨_, hconj⟩ hwU
            have heq : (⟨(ρ g) (W₀.toRepresentation n w).1, hmem⟩ : (gW g).toSubmodule) =
                (gW g).toRepresentation ⟨_, hconj⟩ ⟨(ρ g) w.1, hw⟩ := by
              ext
              exact hw1
            rw [heq]
            exact hstep }
      rcases hW₀_irred.eq_bot_or_eq_top U0 with h0 | htop
      · left
        apply Subrepresentation.toSubmodule_injective
        change U.toSubmodule = ⊥
        rw [Submodule.eq_bot_iff]
        rintro ⟨v, hv⟩ hvU
        rcases hv with ⟨w, hw, rfl⟩
        have hw0 : (⟨w, hw⟩ : W₀.toSubmodule) ∈ U0.toSubmodule := ⟨⟨w, hw, rfl⟩, hvU⟩
        have hbot0 : U0.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h0
        rw [hbot0, Submodule.mem_bot] at hw0
        have hwz : w = 0 := congrArg Subtype.val hw0
        ext
        simp [hwz]
      · right
        apply Subrepresentation.toSubmodule_injective
        change U.toSubmodule = ⊤
        rw [eq_top_iff]
        rintro ⟨v, hv⟩ _
        rcases hv with ⟨w, hw, rfl⟩
        have htop0 : U0.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
        have hw0 : (⟨w, hw⟩ : W₀.toSubmodule) ∈ U0.toSubmodule := by
          rw [htop0]; trivial
        rcases hw0 with ⟨_, hvU⟩
        exact hvU
  have hspan_top : (⨆ g : G, (gW g).toSubmodule) = ⊤ := by
    let S : Subrepresentation ρ :=
      { toSubmodule := ⨆ g : G, (gW g).toSubmodule
        apply_mem_toSubmodule := by
          intro h v hv
          change v ∈ (⨆ g : G, (gW g).toSubmodule).comap (ρ h) at *
          have hle : (⨆ g : G, (gW g).toSubmodule) ≤
              (⨆ g : G, (gW g).toSubmodule).comap (ρ h) := by
            refine iSup_le fun g => ?_
            rw [← Submodule.map_le_iff_le_comap]
            refine le_trans ?_ (le_iSup (fun g' => (gW g').toSubmodule) (h * g))
            dsimp [gW]
            rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            refine ⟨w, hw, ?_⟩
            rw [← Module.End.mul_apply, ← map_mul]
          exact hle hv }
    have hSne : S ≠ ⊥ := by
      intro hSbot
      apply hW₀_ne
      apply Subrepresentation.toSubmodule_injective
      change W₀.toSubmodule = ⊥
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxS : x ∈ S.toSubmodule := by
        refine le_iSup (fun g => (gW g).toSubmodule) (1 : G) ?_
        dsimp [gW]
        exact ⟨x, hx, by simp⟩
      have hSbot' : S.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hSbot
      rwa [hSbot', Submodule.mem_bot] at hxS
    have hStop : S = ⊤ := (hρ.eq_bot_or_eq_top S).resolve_left hSne
    exact congrArg Subrepresentation.toSubmodule hStop
  have hbuild : ∀ (r m : ℕ) (W : Fin m → Subrepresentation ρN),
      iSupIndep (fun i => (W i).toSubmodule) →
      (∀ i, (W i).toRepresentation.IsIrreducible) →
      (∀ i, Module.finrank k (W i).toSubmodule = d₀) →
      Module.finrank k V - Module.finrank k (⨆ i, (W i).toSubmodule : Submodule k V) ≤ r →
      ∃ (n : ℕ) (W' : Fin n → Subrepresentation ρN),
        DirectSum.IsInternal (fun i => (W' i).toSubmodule) ∧
        (∀ i, (W' i).toRepresentation.IsIrreducible) ∧
        ∀ i j, Module.finrank k (W' i).toSubmodule = Module.finrank k (W' j).toSubmodule := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro m W hW_indep hW_irred hW_dim hrem
      let U : Submodule k V := ⨆ i, (W i).toSubmodule
      by_cases hU : U = ⊤
      · refine ⟨m, W, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW_indep hU,
          hW_irred, fun i j => (hW_dim i).trans (hW_dim j).symm⟩
      · have hex_g : ∃ g : G, ¬ (gW g).toSubmodule ≤ U := by
          by_contra hall
          push Not at hall
          have htop_le : (⊤ : Submodule k V) ≤ U := by
            rw [← hspan_top]
            exact iSup_le hall
          exact hU (top_le_iff.mp htop_le)
        rcases hex_g with ⟨g, hg_not⟩
        have hdisj : Disjoint U (gW g).toSubmodule := by
          let I : Subrepresentation (gW g).toRepresentation :=
            { toSubmodule := (U ⊓ (gW g).toSubmodule).comap (gW g).toSubmodule.subtype
              apply_mem_toSubmodule := by
                rintro n ⟨v, hv⟩ ⟨hvU, hvG⟩
                have hvUn : ρN n v ∈ U := by
                  have hU_stable : ∀ (n' : N) ⦃x : V⦄, x ∈ U → ρN n' x ∈ U := by
                    intro n' x hx
                    change x ∈ U.comap (ρN n') at *
                    have hle : U ≤ U.comap (ρN n') := by
                      refine iSup_le fun i => ?_
                      intro y hy
                      exact le_iSup (fun j => (W j).toSubmodule) i ((W i).apply_mem_toSubmodule n' hy)
                    exact hle hx
                  exact hU_stable n hvU
                exact ⟨hvUn, (gW g).apply_mem_toSubmodule n hv⟩ }
          rcases (hgW_irred g).eq_bot_or_eq_top I with hI0 | hItop
          · rw [Submodule.disjoint_def]
            intro x hxU hxG
            have hxI : (⟨x, hxG⟩ : (gW g).toSubmodule) ∈ I.toSubmodule := ⟨hxU, hxG⟩
            have hIbot : I.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hI0
            rw [hIbot, Submodule.mem_bot] at hxI
            exact congrArg Subtype.val hxI
          · exfalso
            apply hg_not
            intro x hxG
            have hItop' : I.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hItop
            have hxI : (⟨x, hxG⟩ : (gW g).toSubmodule) ∈ I.toSubmodule := by
              rw [hItop']; trivial
            exact hxI.1
        let W' : Fin (m + 1) → Subrepresentation ρN :=
          fun i => if h : i.val < m then W ⟨i.val, h⟩ else gW g
        have hW'_last : W' (Fin.last m) = gW g := by
          dsimp [W']
          rw [dif_neg (by simp)]
        have hW'_cast : ∀ j : Fin m, W' j.castSucc = W j := fun j => by
          simp [W', j.isLt]
        have hW'_indep : iSupIndep (fun i => (W' i).toSubmodule) := by
          have hfun : (fun i => (W' i).toSubmodule) =
              Fin.snoc (fun i => (W i).toSubmodule) (gW g).toSubmodule := by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last, hW'_last]
            · intro j; rw [Fin.snoc_castSucc, hW'_cast j]
          rw [hfun]
          exact iSupIndep_snoc _ _ hW_indep hdisj
        have hW'_irred : ∀ i, (W' i).toRepresentation.IsIrreducible := by
          refine Fin.lastCases ?_ ?_
          · rw [hW'_last]; exact hgW_irred g
          · intro j; rw [hW'_cast j]; exact hW_irred j
        have hW'_dim : ∀ i, Module.finrank k (W' i).toSubmodule = d₀ := by
          refine Fin.lastCases ?_ ?_
          · rw [hW'_last]; exact hgW_dim g
          · intro j; rw [hW'_cast j]; exact hW_dim j
        have hU'_eq : (⨆ i, (W' i).toSubmodule) = U ⊔ (gW g).toSubmodule := by
          apply le_antisymm
          · refine iSup_le ?_
            refine Fin.lastCases ?_ ?_
            · rw [hW'_last]; exact le_sup_right
            · intro j; rw [hW'_cast j]; exact le_trans (le_iSup (fun l => (W l).toSubmodule) j) le_sup_left
          · refine sup_le (iSup_le fun j => ?_) ?_
            · calc
                (W j).toSubmodule = (W' j.castSucc).toSubmodule := by rw [hW'_cast j]
                _ ≤ ⨆ i, (W' i).toSubmodule := le_iSup (fun i => (W' i).toSubmodule) j.castSucc
            · calc
                (gW g).toSubmodule = (W' (Fin.last m)).toSubmodule := by rw [hW'_last]
                _ ≤ ⨆ i, (W' i).toSubmodule := le_iSup (fun i => (W' i).toSubmodule) (Fin.last m)
        have hdim_sup : Module.finrank k ↥(U ⊔ (gW g).toSubmodule) =
            Module.finrank k U + d₀ := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq U (gW g).toSubmodule
          have hinf : Module.finrank k ↥(U ⊓ (gW g).toSubmodule) = 0 := by
            rw [hdisj.eq_bot, finrank_bot]
          rw [hinf, add_zero, hgW_dim g] at h
          exact h
        have hle_V : Module.finrank k U + d₀ ≤ Module.finrank k V := by
          rw [← hdim_sup]
          exact Submodule.finrank_le _
        have hlt_rem : Module.finrank k V - Module.finrank k ↥(⨆ i, (W' i).toSubmodule) < r := by
          rw [hU'_eq, hdim_sup]
          dsimp only [U] at hrem hle_V ⊢
          have hdpos : 1 ≤ d₀ := hd₀_pos
          omega
        exact ih _ hlt_rem (m + 1) W' hW'_indep hW'_irred hW'_dim le_rfl
  exact hbuild (Module.finrank k V) 0 Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (Nat.sub_le _ _)

end OMA.Proof_mo_181754

theorem OMA.solution : type_of% @OMA.S_mo_181754.main :=
  OMA.Proof_mo_181754.main_proved
