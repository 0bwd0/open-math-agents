import OMAStatements.S_mo_320884

open Filter Set

namespace Mo320884Proof

private noncomputable def density (n : ℕ) (a : ℕ → Fin 2) : ℝ :=
  (((Finset.Icc 1 n).filter (fun k => a k = 1)).card : ℝ) / (n : ℝ)

/-- A set of indices determined by an ultrafilter dominating `atTop` on `ℕ` is not Borel
in `ℕ → Fin 2`, proved via Baire category. -/
private theorem not_borel_ultrafilter_zero_set
    (G : Ultrafilter ℕ) (hG : (G : Filter ℕ) ≤ atTop) :
    ¬ @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {b : ℕ → Fin 2 | {k : ℕ | b k = 0} ∈ G} := by
  let S : Set (ℕ → Fin 2) := {b : ℕ → Fin 2 | {k : ℕ | b k = 0} ∈ G}
  intro hS
  let _ : MeasurableSpace (ℕ → Fin 2) := borel (ℕ → Fin 2)
  have _ : BorelSpace (ℕ → Fin 2) := ⟨rfl⟩
  obtain ⟨U, hU_open, hSU⟩ := hS.residualEq_isOpen
  -- Flipping all coordinates is a homeomorphism mapping `S` to `Sᶜ`.
  have h_fin2_inv : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  have h_fin2_zero : ∀ x : Fin 2, (x + 1 = 0) ↔ (x ≠ 0) := by decide
  let flip : (ℕ → Fin 2) ≃ₜ (ℕ → Fin 2) :=
    { toFun := fun b k => b k + 1
      invFun := fun b k => b k + 1
      left_inv := fun b => funext fun k => h_fin2_inv (b k)
      right_inv := fun b => funext fun k => h_fin2_inv (b k)
      continuous_toFun := continuous_pi fun k =>
        (continuous_of_discreteTopology (f := fun x : Fin 2 => x + 1)).comp (continuous_apply k)
      continuous_invFun := continuous_pi fun k =>
        (continuous_of_discreteTopology (f := fun x : Fin 2 => x + 1)).comp (continuous_apply k) }
  have h_flip_pre : flip ⁻¹' S = Sᶜ := by
    ext b
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, S]
    have h_eq : {k : ℕ | b k + 1 = 0} = {k : ℕ | b k = 0}ᶜ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact h_fin2_zero (b k)
    change {k : ℕ | b k + 1 = 0} ∈ G ↔ {k : ℕ | b k = 0} ∉ G
    rw [h_eq, Ultrafilter.compl_mem_iff_notMem]
  have h_flip_res : Tendsto flip (residual (ℕ → Fin 2)) (residual (ℕ → Fin 2)) :=
    tendsto_residual_of_isOpenMap flip.continuous flip.isOpenMap
  have hS_not_both : ¬ (S ∈ residual (ℕ → Fin 2) ∧ Sᶜ ∈ residual (ℕ → Fin 2)) := by
    rintro ⟨h1, h2⟩
    have h_empty : (∅ : Set (ℕ → Fin 2)) ∈ residual (ℕ → Fin 2) := by
      simpa [Set.inter_compl_self] using Filter.inter_mem h1 h2
    have h_meagre_univ : IsMeagre (Set.univ : Set (ℕ → Fin 2)) := by
      simpa [IsMeagre, Set.compl_univ] using h_empty
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty h_meagre_univ
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨x₀, hx₀⟩
  · -- If `U = ∅`, then `S` is meagre (`Sᶜ ∈ residual`), hence by `flip` `S ∈ residual` too.
    have hSc : Sᶜ ∈ residual (ℕ → Fin 2) :=
      hSU.mono fun b hb hbS => hb.mp hbS
    have hS_res : S ∈ residual (ℕ → Fin 2) := by
      have : flip ⁻¹' Sᶜ ∈ residual (ℕ → Fin 2) := h_flip_res hSc
      rwa [Set.preimage_compl, h_flip_pre, compl_compl] at this
    exact hS_not_both ⟨hS_res, hSc⟩
  · -- If `U` is nonempty, it contains a basic cylinder on a finite set `I`.
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU_open x₀ hx₀
    let xor : (I → Fin 2) → ((ℕ → Fin 2) ≃ₜ (ℕ → Fin 2)) := fun c =>
      { toFun := fun b k => if hk : k ∈ I then b k + c ⟨k, hk⟩ else b k
        invFun := fun b k => if hk : k ∈ I then b k - c ⟨k, hk⟩ else b k
        left_inv := fun b => funext fun k => by
          by_cases hk : k ∈ I <;> simp [hk]
        right_inv := fun b => funext fun k => by
          by_cases hk : k ∈ I <;> simp [hk]
        continuous_toFun := continuous_pi fun k => by
          by_cases hk : k ∈ I
          · simp only [hk, ↓reduceDIte]
            exact (continuous_apply k).add continuous_const
          · simp only [hk, ↓reduceDIte]
            exact continuous_apply k
        continuous_invFun := continuous_pi fun k => by
          by_cases hk : k ∈ I
          · simp only [hk, ↓reduceDIte]
            exact (continuous_apply k).sub continuous_const
          · simp only [hk, ↓reduceDIte]
            exact continuous_apply k }
    have h_xor_S : ∀ c : I → Fin 2, xor c ⁻¹' S = S := by
      intro c
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
      have h_cof : ({k : ℕ | k ∉ I} : Set ℕ) ∈ G := by
        apply hG
        rw [Filter.mem_atTop_sets]
        obtain ⟨M, hM⟩ := I.bddAbove
        refine ⟨M + 1, fun k hk hkI => ?_⟩
        exact absurd (hM hkI) (by omega)
      have h_sub1 : {k : ℕ | b k = 0} ∩ {k : ℕ | k ∉ I} ⊆ {k : ℕ | xor c b k = 0} := by
        rintro k ⟨hk0, hkI⟩
        rw [Set.mem_ofPred_eq] at hk0 hkI
        rw [Set.mem_ofPred_eq]
        simp [xor, hkI, hk0]
      have h_sub2 : {k : ℕ | xor c b k = 0} ∩ {k : ℕ | k ∉ I} ⊆ {k : ℕ | b k = 0} := by
        rintro k ⟨hk0, hkI⟩
        rw [Set.mem_ofPred_eq] at hk0 hkI
        rw [Set.mem_ofPred_eq]
        simpa [xor, hkI] using hk0
      constructor
      · intro h1
        exact Filter.mem_of_superset (Filter.inter_mem h1 h_cof) h_sub2
      · intro h1
        exact Filter.mem_of_superset (Filter.inter_mem h1 h_cof) h_sub1
    have h_xor_res : ∀ c : I → Fin 2, (xor c ⁻¹' U) =ᶠ[residual (ℕ → Fin 2)] S := by
      intro c
      have h_tend := tendsto_residual_of_isOpenMap (xor c).continuous (xor c).isOpenMap
      have h_eq := hSU.symm.comp_tendsto h_tend
      change (xor c ⁻¹' U) =ᶠ[residual (ℕ → Fin 2)] (xor c ⁻¹' S) at h_eq
      rwa [h_xor_S c] at h_eq
    have h_all : ∀ᶠ b in residual (ℕ → Fin 2), ∀ c : I → Fin 2, (b ∈ xor c ⁻¹' U ↔ b ∈ S) :=
      Filter.eventually_all.mpr fun c => (h_xor_res c).mono fun b hb => by
        change (xor c b ∈ U) = (b ∈ S) at hb
        simp [hb]
    have hS_res : S ∈ residual (ℕ → Fin 2) := by
      refine h_all.mono fun b hb => ?_
      let c : I → Fin 2 := fun i => x₀ i.1 - b i.1
      have h_in_cyl : xor c b ∈ (I : Set ℕ).pi u := by
        intro k hk
        have hk' : k ∈ I := hk
        have h_eq : xor c b k = x₀ k := by
          simp [xor, hk', c]
        rw [h_eq]
        exact (hu k hk').2
      exact (hb c).mp (hIu h_in_cyl)
    have hSc : Sᶜ ∈ residual (ℕ → Fin 2) := by
      rw [← h_flip_pre]
      exact h_flip_res hS_res
    exact hS_not_both ⟨hS_res, hSc⟩

private def seq : ℕ → ℕ
  | 0 => 2
  | n + 1 => (n + 2) * seq n

private theorem seq_pos (n : ℕ) : 0 < seq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [seq]
    positivity

private theorem seq_strictMono : StrictMono seq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [seq]
  have hn := seq_pos n
  nlinarith

private theorem seq_ratio (n : ℕ) :
    (seq n : ℝ) / (seq (n + 1) : ℝ) = 1 / ((n : ℝ) + 2) := by
  simp only [seq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hpos : (seq n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (seq_pos n).ne'
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private theorem not_borel_of_blocks
    (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (w l : ℕ → ℕ)
    (hw0 : w 0 = 0)
    (hw_mono : StrictMono w)
    (hl_pos : ∀ k, 0 < l k)
    (hl_le : ∀ k, w k ≤ l k)
    (h_ratio : Tendsto (fun k => (w k : ℝ) / (l k : ℝ)) atTop (nhds 0))
    (hA : (⋃ k : ℕ, Set.Ioc (l k) (w (k + 1))) ∈ F) :
    ¬ @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {a : ℕ → Fin 2 | Tendsto (fun n => density n a) (F : Filter ℕ) (nhds (0 : ℝ))} := by
  classical
  let idxOf (n : ℕ) : ℕ :=
    Nat.find (⟨n, (Nat.le_succ n).trans (hw_mono.id_le (n + 1))⟩ : ∃ k, n ≤ w (k + 1))
  have h_idx_le : ∀ n, n ≤ w (idxOf n + 1) := fun n =>
    Nat.find_spec (⟨n, (Nat.le_succ n).trans (hw_mono.id_le (n + 1))⟩ : ∃ k, n ≤ w (k + 1))
  have h_idx_gt : ∀ {n}, 0 < n → w (idxOf n) < n := by
    intro n hn
    cases h_eq : idxOf n with
    | zero => simpa [hw0] using hn
    | succ k =>
      have h_not : ¬ (n ≤ w (k + 1)) :=
        Nat.find_min (⟨n, (Nat.le_succ n).trans (hw_mono.id_le (n + 1))⟩ : ∃ m, n ≤ w (m + 1))
          (by change k < idxOf n; rw [h_eq]; exact Nat.lt_succ_self k)
      exact Nat.lt_of_not_ge h_not
  have h_idx_eq : ∀ {n m}, w m < n → n ≤ w (m + 1) → idxOf n = m := by
    intro n m hm1 hm2
    apply le_antisymm
    · exact Nat.find_min' _ hm2
    · by_contra h_lt
      have h1 : idxOf n + 1 ≤ m := Nat.lt_of_not_ge h_lt
      have h2 := hw_mono.monotone h1
      have h3 := h_idx_le n
      omega
  have h_idx_ge : ∀ {K n}, w K < n → K ≤ idxOf n := by
    intro K n hKn
    by_contra h_lt
    have h1 : idxOf n + 1 ≤ K := Nat.lt_of_not_ge h_lt
    have h2 := hw_mono.monotone h1
    have h3 := h_idx_le n
    omega
  let Ψ : (ℕ → Fin 2) → (ℕ → Fin 2) := fun b n => if n = 0 then 0 else b (idxOf n)
  have hΨ_cont : Continuous Ψ := by
    refine continuous_pi fun n => ?_
    by_cases hn : n = 0
    · simp only [Ψ, hn, ↓reduceIte]
      exact continuous_const
    · simp only [Ψ, hn, ↓reduceIte]
      exact continuous_apply (idxOf n)
  let G : Ultrafilter ℕ := F.map idxOf
  have hG_atTop : (G : Filter ℕ) ≤ atTop := by
    rw [Filter.le_def]
    intro s hs
    rw [Filter.mem_atTop_sets] at hs
    obtain ⟨K, hK⟩ := hs
    have h_tail : Set.Ioi (w K) ∈ F := hF (Filter.Ioi_mem_atTop (w K))
    change idxOf ⁻¹' s ∈ F
    refine Filter.mem_of_superset h_tail fun n hn => ?_
    exact hK _ (h_idx_ge hn)
  -- Equivalence: `Ψ b ∈ L ↔ {k | b k = 0} ∈ G`.
  have h_preimage :
      Ψ ⁻¹' {a : ℕ → Fin 2 | Tendsto (fun n => density n a) (F : Filter ℕ) (nhds (0 : ℝ))} =
      {b : ℕ → Fin 2 | {k : ℕ | b k = 0} ∈ G} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h_in_block : ∀ᶠ n in (F : Filter ℕ), n ∈ Set.Ioc (l (idxOf n)) (w (idxOf n + 1)) := by
      refine Filter.mem_of_superset hA fun n hn => ?_
      rcases Set.mem_iUnion.mp hn with ⟨m, hm1, hm2⟩
      have hm_eq : idxOf n = m := h_idx_eq ((hl_le m).trans_lt hm1) hm2
      change n ∈ Set.Ioc (l (idxOf n)) (w (idxOf n + 1))
      rw [hm_eq]
      exact ⟨hm1, hm2⟩
    have h_ratio_F : Tendsto (fun n => (w (idxOf n) : ℝ) / (l (idxOf n) : ℝ)) (F : Filter ℕ) (nhds 0) :=
      (h_ratio.mono_left hG_atTop).comp (Filter.tendsto_map : Tendsto idxOf (F : Filter ℕ) (G : Filter ℕ))
    have h_bound_0 : ∀ᶠ n in (F : Filter ℕ),
        b (idxOf n) = 0 →
        0 ≤ density n (Ψ b) ∧ density n (Ψ b) ≤ (w (idxOf n) : ℝ) / (l (idxOf n) : ℝ) := by
      refine h_in_block.mono fun n hn hb0 => ?_
      refine ⟨by unfold density; positivity, ?_⟩
      set k := idxOf n
      have hn_pos : 0 < n := (hl_pos k).trans hn.1
      have h_sub : (Finset.Icc 1 n).filter (fun j => Ψ b j = 1) ⊆ Finset.Icc 1 (w k) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        rw [Finset.mem_Icc]
        refine ⟨hj.1.1, ?_⟩
        by_contra h_gt
        have hjk : w k < j := Nat.lt_of_not_ge h_gt
        have hj_idx : idxOf j = k := h_idx_eq hjk (hj.1.2.trans hn.2)
        have hj_ne0 : j ≠ 0 := by omega
        have hj1 : Ψ b j = 1 := hj.2
        simp only [Ψ, hj_ne0, ↓reduceIte, hj_idx, hb0] at hj1
        exact absurd hj1 (by decide)
      have h_card : ((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card ≤ w k := by
        calc ((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card
            ≤ (Finset.Icc 1 (w k)).card := Finset.card_le_card h_sub
          _ = w k := by simp [Nat.card_Icc]
      have h_card_r : (((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card : ℝ) ≤ (w k : ℝ) := by
        exact_mod_cast h_card
      have hln : (l k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
      have hl_pos_r : (0 : ℝ) < (l k : ℝ) := by exact_mod_cast hl_pos k
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      calc density n (Ψ b)
          = (((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card : ℝ) / (n : ℝ) := rfl
        _ ≤ (w k : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right h_card_r hn_pos_r.le
        _ ≤ (w k : ℝ) / (l k : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl_pos_r hln
    have h_bound_1 : ∀ᶠ n in (F : Filter ℕ),
        b (idxOf n) = 1 →
        1 - (w (idxOf n) : ℝ) / (l (idxOf n) : ℝ) ≤ density n (Ψ b) := by
      refine h_in_block.mono fun n hn hb1 => ?_
      set k := idxOf n
      have hwk_lt_n : w k < n := (hl_le k).trans_lt hn.1
      have hn_pos : 0 < n := (hl_pos k).trans hn.1
      have h_sub : Finset.Ioc (w k) n ⊆ (Finset.Icc 1 n).filter (fun j => Ψ b j = 1) := by
        intro j hj
        rw [Finset.mem_Ioc] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hj_ne0 : j ≠ 0 := by omega
        have hj_idx : idxOf j = k := h_idx_eq hj.1 (hj.2.trans hn.2)
        refine ⟨⟨by omega, hj.2⟩, ?_⟩
        simp [Ψ, hj_ne0, hj_idx, hb1]
      have h_card : n - w k ≤ ((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card := by
        calc n - w k
            = (Finset.Ioc (w k) n).card := by simp [Nat.card_Ioc]
          _ ≤ ((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card := Finset.card_le_card h_sub
      have h_card_r : (n : ℝ) - (w k : ℝ) ≤
          (((Finset.Icc 1 n).filter (fun j => Ψ b j = 1)).card : ℝ) := by
        have h_cast : ((n - w k : ℕ) : ℝ) = (n : ℝ) - (w k : ℝ) := by
          rw [Nat.cast_sub hwk_lt_n.le]
        rw [← h_cast]
        exact_mod_cast h_card
      have hln : (l k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.le
      have hl_pos_r : (0 : ℝ) < (l k : ℝ) := by exact_mod_cast hl_pos k
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have h_div : (w k : ℝ) / (n : ℝ) ≤ (w k : ℝ) / (l k : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl_pos_r hln
      calc 1 - (w k : ℝ) / (l k : ℝ)
          ≤ 1 - (w k : ℝ) / (n : ℝ) := sub_le_sub_left h_div 1
        _ = ((n : ℝ) - (w k : ℝ)) / (n : ℝ) := by field_simp
        _ ≤ density n (Ψ b) := div_le_div_of_nonneg_right h_card_r hn_pos_r.le
    constructor
    · intro h_tend
      by_contra h_not_mem
      have h_compl : {k : ℕ | b k = 0}ᶜ ∈ G := Ultrafilter.compl_mem_iff_notMem.mpr h_not_mem
      have h_one_G : {k : ℕ | b k = 1} ∈ G := by
        refine Filter.mem_of_superset h_compl fun k hk => ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hk ⊢
        have h_f2 : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
        exact h_f2 (b k) hk
      have h_one_F : ∀ᶠ n in (F : Filter ℕ), b (idxOf n) = 1 := h_one_G
      have h_small_ratio : ∀ᶠ n in (F : Filter ℕ), (w (idxOf n) : ℝ) / (l (idxOf n) : ℝ) < 1 / 4 :=
        h_ratio_F (Iio_mem_nhds (by norm_num))
      have h_small_dens : ∀ᶠ n in (F : Filter ℕ), density n (Ψ b) < 1 / 4 :=
        h_tend (Iio_mem_nhds (by norm_num))
      obtain ⟨n, hn1, hnb, hnsr, hnsd⟩ :=
        (h_bound_1.and (h_one_F.and (h_small_ratio.and h_small_dens))).exists
      have h_ge := hn1 hnb
      linarith
    · intro h_mem
      have h_zero_F : ∀ᶠ n in (F : Filter ℕ), b (idxOf n) = 0 := h_mem
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ratio_F ?_ ?_
      · exact (h_bound_0.and h_zero_F).mono fun n ⟨h1, h2⟩ => (h1 h2).1
      · exact (h_bound_0.and h_zero_F).mono fun n ⟨h1, h2⟩ => (h1 h2).2
  intro hL
  have hS : @MeasurableSet (ℕ → Fin 2) (borel (ℕ → Fin 2))
      {b : ℕ → Fin 2 | {k : ℕ | b k = 0} ∈ G} := by
    rw [← h_preimage]
    let _ : MeasurableSpace (ℕ → Fin 2) := borel (ℕ → Fin 2)
    have _ : BorelSpace (ℕ → Fin 2) := ⟨rfl⟩
    exact hL.preimage hΨ_cont.measurable
  exact not_borel_ultrafilter_zero_set G hG_atTop hS

end Mo320884Proof

theorem OMA.solution : type_of% @OMA.S_mo_320884.main := by
  intro F hF
  let A₁ : Set ℕ := ⋃ k : ℕ, Set.Ioc (Mo320884Proof.seq (2 * k + 1)) (Mo320884Proof.seq (2 * k + 2))
  let A₂ : Set ℕ := ⋃ k : ℕ, Set.Ioc (Mo320884Proof.seq (2 * k + 2)) (Mo320884Proof.seq (2 * k + 3))
  have h_cover : Set.Ioi (Mo320884Proof.seq 1) ⊆ A₁ ∪ A₂ := by
    intro n hn
    rw [Set.mem_Ioi] at hn
    have h_ex : ∃ j, n ≤ Mo320884Proof.seq (j + 1) :=
      ⟨n, (Nat.le_succ n).trans (Mo320884Proof.seq_strictMono.id_le (n + 1))⟩
    let j := Nat.find h_ex
    have hj_le : n ≤ Mo320884Proof.seq (j + 1) := Nat.find_spec h_ex
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
      rw [hj0] at hj_le
      exact absurd hj_le (not_le_of_gt hn)
    have hj_gt : Mo320884Proof.seq j < n := by
      rcases Nat.exists_eq_succ_of_ne_zero hj_pos.ne' with ⟨m, hm⟩
      rw [hm]
      exact Nat.lt_of_not_ge (Nat.find_min h_ex (by omega))
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases k with _ | k
      · omega
      · right
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        rw [show 2 * k + 2 = j by omega, show 2 * k + 3 = j + 1 by omega]
        exact ⟨hj_gt, hj_le⟩
    · left
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      rw [show 2 * k + 1 = j by omega, show 2 * k + 2 = j + 1 by omega]
      exact ⟨hj_gt, hj_le⟩
  have h_union_mem : A₁ ∪ A₂ ∈ F :=
    Filter.mem_of_superset (hF (Filter.Ioi_mem_atTop (Mo320884Proof.seq 1))) h_cover
  rcases Ultrafilter.union_mem_iff.mp h_union_mem with hA₁ | hA₂
  · let w : ℕ → ℕ := fun k => if k = 0 then 0 else Mo320884Proof.seq (2 * k)
    let l : ℕ → ℕ := fun k => Mo320884Proof.seq (2 * k + 1)
    have hw_mono : StrictMono w := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      cases k with
      | zero => simp [w, Mo320884Proof.seq_pos]
      | succ k =>
        simp only [w, Nat.succ_ne_zero, ↓reduceIte]
        exact Mo320884Proof.seq_strictMono (by omega)
    have h_ratio : Filter.Tendsto (fun k => (w k : ℝ) / (l k : ℝ)) Filter.atTop (nhds 0) := by
      have h_lim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have h_inv : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine h_inv.comp ?_
        exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
      refine h_lim.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun k hk => ?_⟩
      rw [Set.mem_Ici] at hk
      have hk0 : k ≠ 0 := by omega
      simp only [w, l, hk0, ↓reduceIte]
      rw [Mo320884Proof.seq_ratio (2 * k)]
      push_cast
      ring_nf
    exact Mo320884Proof.not_borel_of_blocks F hF w l rfl hw_mono
      (fun k => Mo320884Proof.seq_pos _)
      (fun k => by
        cases k with
        | zero => simp [w]
        | succ k =>
          simp only [w, l, Nat.succ_ne_zero, ↓reduceIte]
          refine (Mo320884Proof.seq_strictMono ?_).le
          omega)
      h_ratio hA₁
  · let w : ℕ → ℕ := fun k => if k = 0 then 0 else Mo320884Proof.seq (2 * k + 1)
    let l : ℕ → ℕ := fun k => Mo320884Proof.seq (2 * k + 2)
    have hw_mono : StrictMono w := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      cases k with
      | zero => simp [w, Mo320884Proof.seq_pos]
      | succ k =>
        simp only [w, Nat.succ_ne_zero, ↓reduceIte]
        exact Mo320884Proof.seq_strictMono (by omega)
    have h_ratio : Filter.Tendsto (fun k => (w k : ℝ) / (l k : ℝ)) Filter.atTop (nhds 0) := by
      have h_lim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 3)) Filter.atTop (nhds 0) := by
        have h_inv : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine h_inv.comp ?_
        exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
      refine h_lim.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun k hk => ?_⟩
      rw [Set.mem_Ici] at hk
      have hk0 : k ≠ 0 := by omega
      simp only [w, l, hk0, ↓reduceIte]
      rw [Mo320884Proof.seq_ratio (2 * k + 1)]
      push_cast
      ring_nf
    exact Mo320884Proof.not_borel_of_blocks F hF w l rfl hw_mono
      (fun k => Mo320884Proof.seq_pos _)
      (fun k => by
        cases k with
        | zero => simp [w]
        | succ k =>
          simp only [w, l, Nat.succ_ne_zero, ↓reduceIte]
          refine (Mo320884Proof.seq_strictMono ?_).le
          omega)
      h_ratio hA₂
