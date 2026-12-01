import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
-- Credit: @Oceanswave

/-!
Partition the vertex set `U` into `B = ⌈5 / η⌉₊ + 4` consecutive rank blocks of size at most
`s = |U| / B + 1` along the injective order `h`. By hypergraph linearity, each within-block pair
determines at most one bad edge, eliminating at most `B * s ^ 2 ≤ (η / 2) * |U| ^ 2` edges.
Pigeonholing the surviving good edges by their 4-element block-index set (out of
`B.choose 4 ≤ B ^ 4` possibilities) yields a dense subfamily `D ⊆ C` with common block set
`j₀ < j₁ < j₂ < j₃`, and the minima of `h` on blocks `j₁, j₂, j₃` give the desired cuts.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H3 := by
  classical
  intro η hη
  let B : ℕ := Nat.ceil (5 / η) + 4
  have hBpos_nat : 0 < B := Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos_nat
  have hBη : 5 ≤ η * (B : ℝ) := by
    have h1 : 5 / η ≤ (B : ℝ) := by
      calc
        5 / η ≤ (Nat.ceil (5 / η) : ℝ) := Nat.le_ceil (5 / η)
        _ ≤ (B : ℝ) := by exact_mod_cast Nat.le_add_right (Nat.ceil (5 / η)) 4
    have h2 : 5 ≤ (B : ℝ) * η := (div_le_iff₀ hη).mp h1
    rwa [mul_comm] at h2
  let δ : ℝ := η / (2 * (B : ℝ) ^ 4)
  have hδ : 0 < δ := div_pos hη (mul_pos (by norm_num) (pow_pos hBpos 4))
  refine ⟨δ, hδ, 2 * B, ?_⟩
  intro α β U C inc h hM hInj h4 hLin hDense
  have hUpos_nat : 0 < U.card := by omega
  have hUpos_r : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos_nat
  let r : α → ℕ := fun u => (U.filter (fun v => h v < h u)).card
  let s : ℕ := U.card / B + 1
  have hspos : 0 < s := Nat.succ_pos _
  let b : α → ℕ := fun u => r u / s
  have hr_lt : ∀ u ∈ U, r u < U.card := by
    intro u hu
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ U)).mpr ?_)
    exact ⟨u, hu, by simp⟩
  have hr_mono : ∀ u ∈ U, ∀ v ∈ U, h u < h v → r u < r v := by
    intro u hu v _ huv
    have hsub : U.filter (fun w => h w < h u) ⊆ U.filter (fun w => h w < h v) := by
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_trans hw.2 huv⟩
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
    refine ⟨u, ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨hu, huv⟩
  have hb_lt : ∀ u ∈ U, b u < B := by
    intro u hu
    dsimp only [b]
    rw [Nat.div_lt_iff_lt_mul hspos]
    have hU_lt : U.card < s * B :=
      (Nat.div_lt_iff_lt_mul hBpos_nat).mp (Nat.lt_succ_self (U.card / B))
    rw [mul_comm B s]
    exact lt_trans (hr_lt u hu) hU_lt
  have hh_of_hb_lt : ∀ u ∈ U, ∀ v ∈ U, b u < b v → h u < h v := by
    intro u hu v hv hbuv
    by_contra hnot
    have hle : h v ≤ h u := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hrv : r v < r u := hr_mono v hv u hu hlt
      have hbv : b v ≤ b u := Nat.div_le_div_right (le_of_lt hrv)
      omega
    · have huv : v = u := hInj (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hu) heq
      subst huv
      omega
  have hblock_card : ∀ j : ℕ, (U.filter (fun u => b u = j)).card ≤ s := by
    intro j
    have hmaps : Set.MapsTo r ↑(U.filter (fun u => b u = j))
        ↑(Finset.Ico (j * s) ((j + 1) * s)) := by
      intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu
      rw [Finset.mem_coe, Finset.mem_Ico]
      have h1 : j * s ≤ r u := by
        rw [← hu.2]
        exact Nat.div_mul_le_self (r u) s
      have h2 : r u < (j + 1) * s := by
        rw [← Nat.div_lt_iff_lt_mul hspos]
        change b u < j + 1
        omega
      exact ⟨h1, h2⟩
    have hr_inj : Set.InjOn r ↑(U.filter (fun u => b u = j)) := by
      intro u hu v hv hruv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      rcases lt_trichotomy (h u) (h v) with hlt | heq | hgt
      · have := hr_mono u hu.1 v hv.1 hlt
        omega
      · exact hInj (Finset.mem_coe.mpr hu.1) (Finset.mem_coe.mpr hv.1) heq
      · have := hr_mono v hv.1 u hu.1 hgt
        omega
    calc
      (U.filter (fun u => b u = j)).card
          ≤ (Finset.Ico (j * s) ((j + 1) * s)).card :=
            Finset.card_le_card_of_injOn r hmaps hr_inj
      _ = (j + 1) * s - j * s := Nat.card_Ico _ _
      _ = s := by
          have : (j + 1) * s = j * s + s := by ring
          omega
  obtain ⟨u₀, _⟩ := Finset.card_pos.mp hUpos_nat
  let Bad : β → Prop := fun n => ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ inc n u ∧ inc n v ∧ b u = b v
  let C_bad : Finset β := C.filter Bad
  let C_good : Finset β := C.filter (fun n => ¬ Bad n)
  let pick : β → α × α := fun n =>
    if hn : Bad n then
      (Classical.choose hn, Classical.choose (Classical.choose_spec hn).2)
    else (u₀, u₀)
  have hpick : ∀ n : β, Bad n →
      (pick n).1 ∈ U ∧ (pick n).2 ∈ U ∧ (pick n).1 ≠ (pick n).2 ∧
        inc n (pick n).1 ∧ inc n (pick n).2 ∧ b (pick n).1 = b (pick n).2 := by
    intro n hn
    dsimp only [pick]
    rw [dif_pos hn]
    have hu := Classical.choose_spec hn
    have hv := Classical.choose_spec hu.2
    exact ⟨hu.1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
  let P : Finset (α × α) :=
    (Finset.range B).biUnion fun j =>
      (U.filter (fun u => b u = j)) ×ˢ (U.filter (fun u => b u = j))
  have hpick_maps : Set.MapsTo pick ↑C_bad ↑P := by
    intro n hn
    dsimp only [C_bad] at hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨huU, hvU, _, _, _, hbuv⟩ := hpick n hn.2
    dsimp only [P]
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨b (pick n).1, Finset.mem_range.mpr (hb_lt _ huU), ?_⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨huU, rfl⟩, ⟨hvU, hbuv.symm⟩⟩
  have hpick_inj : Set.InjOn pick ↑C_bad := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only [C_bad] at hn₁ hn₂
    rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    obtain ⟨hu₁, hv₁, hne₁, hi₁u, hi₁v, _⟩ := hpick n₁ hn₁.2
    obtain ⟨_, _, _, hi₂u, hi₂v, _⟩ := hpick n₂ hn₂.2
    rw [← heq] at hi₂u hi₂v
    exact hLin n₁ hn₁.1 n₂ hn₂.1 (pick n₁).1 hu₁ (pick n₁).2 hv₁ hne₁ hi₁u hi₁v hi₂u hi₂v
  have hCbad_card : C_bad.card ≤ B * (s * s) := by
    calc
      C_bad.card ≤ P.card := Finset.card_le_card_of_injOn pick hpick_maps hpick_inj
      _ ≤ ∑ j ∈ Finset.range B,
            ((U.filter (fun u => b u = j)) ×ˢ (U.filter (fun u => b u = j))).card :=
          Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range B,
            (U.filter (fun u => b u = j)).card * (U.filter (fun u => b u = j)).card :=
          Finset.sum_congr rfl fun j _ => Finset.card_product _ _
      _ ≤ ∑ _j ∈ Finset.range B, (s * s) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hblock_card j) (hblock_card j)
      _ = B * (s * s) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hBad_real : (C_bad.card : ℝ) ≤ (η / 2) * (U.card : ℝ) ^ 2 := by
    have hdiv_le : (U.card / B) * B ≤ U.card := Nat.div_mul_le_self U.card B
    have hdiv_r : ((U.card / B : ℕ) : ℝ) * (B : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hdiv_le
    have h2B : 2 * (B : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hM
    have hs_r : (s : ℝ) = ((U.card / B : ℕ) : ℝ) + 1 := by
      dsimp only [s]
      push_cast
      rfl
    have hBs : (B : ℝ) * (s : ℝ) ≤ (3 / 2 : ℝ) * (U.card : ℝ) := by
      have hmul_eq : (B : ℝ) * (s : ℝ) = ((U.card / B : ℕ) : ℝ) * (B : ℝ) + (B : ℝ) := by
        rw [hs_r]
        ring
      linarith
    have hCbad_r : (C_bad.card : ℝ) ≤ (B : ℝ) * ((s : ℝ) * (s : ℝ)) := by
      exact_mod_cast hCbad_card
    have hmul : (B : ℝ) * (C_bad.card : ℝ) ≤ (B : ℝ) * ((η / 2) * (U.card : ℝ) ^ 2) := by
      calc
        (B : ℝ) * (C_bad.card : ℝ)
            ≤ (B : ℝ) * ((B : ℝ) * ((s : ℝ) * (s : ℝ))) :=
              mul_le_mul_of_nonneg_left hCbad_r (le_of_lt hBpos)
        _ = ((B : ℝ) * (s : ℝ)) ^ 2 := by ring
        _ ≤ ((3 / 2 : ℝ) * (U.card : ℝ)) ^ 2 := by
              rw [sq, sq]
              exact mul_le_mul hBs hBs (by positivity) (by positivity)
        _ = (9 / 4 : ℝ) * (U.card : ℝ) ^ 2 := by ring
        _ ≤ ((η * (B : ℝ)) / 2) * (U.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (B : ℝ) * ((η / 2) * (U.card : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul hBpos
  have hCgood_real : (η / 2) * (U.card : ℝ) ^ 2 ≤ (C_good.card : ℝ) := by
    have hsum : C_bad.card + C_good.card = C.card :=
      Finset.card_filter_add_card_filter_not (s := C) Bad
    have hsum_r : (C_bad.card : ℝ) + (C_good.card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast hsum
    linarith
  let pat : β → Finset ℕ := fun n => (U.filter (inc n)).image b
  let S_pat : Finset (Finset ℕ) := (Finset.range B).powersetCard 4
  have hb_inj_good : ∀ n ∈ C_good, Set.InjOn b ↑(U.filter (inc n)) := by
    intro n hn u hu v hv hbuv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    dsimp only [C_good] at hn
    rw [Finset.mem_filter] at hn
    by_contra hne
    exact hn.2 ⟨u, hu.1, v, hv.1, hne, hu.2, hv.2, hbuv⟩
  have hpat_maps : Set.MapsTo pat ↑C_good ↑S_pat := by
    intro n hn
    rw [Finset.mem_coe] at hn ⊢
    dsimp only [pat, S_pat]
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter] at hu
      exact Finset.mem_range.mpr (hb_lt u hu.1)
    · rw [Finset.card_image_of_injOn (hb_inj_good n hn)]
      exact h4 n (Finset.mem_filter.mp hn).1
  have hSpat_card : (S_pat.card : ℝ) ≤ (B : ℝ) ^ 4 := by
    have hnat : S_pat.card ≤ B ^ 4 := by
      dsimp only [S_pat]
      rw [Finset.card_powersetCard, Finset.card_range]
      exact Nat.choose_le_pow B 4
    exact_mod_cast hnat
  have hCgood_ne : C_good.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (C_good.card : ℝ) := by
      have : 0 < (η / 2) * (U.card : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast hpos
  have hSpat_ne : S_pat.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hCgood_ne
    exact ⟨pat n₀, Finset.mem_coe.mp (hpat_maps (Finset.mem_coe.mpr hn₀))⟩
  have hJ_exists : ∃ J ∈ S_pat,
      δ * (U.card : ℝ) ^ 2 ≤ ((C_good.filter (fun n => pat n = J)).card : ℝ) := by
    by_contra hnone
    have hlt : ∀ J ∈ S_pat,
        ((C_good.filter (fun n => pat n = J)).card : ℝ) < δ * (U.card : ℝ) ^ 2 := by
      intro J hJ
      exact lt_of_not_ge fun hge => hnone ⟨J, hJ, hge⟩
    have hfib : C_good.card = ∑ J ∈ S_pat, (C_good.filter (fun n => pat n = J)).card :=
      Finset.card_eq_sum_card_fiberwise hpat_maps
    have hfib_r : (C_good.card : ℝ) =
        ∑ J ∈ S_pat, ((C_good.filter (fun n => pat n = J)).card : ℝ) := by
      rw [hfib, Nat.cast_sum]
    have hsum_lt : (C_good.card : ℝ) < (η / 2) * (U.card : ℝ) ^ 2 := by
      calc
        (C_good.card : ℝ)
            = ∑ J ∈ S_pat, ((C_good.filter (fun n => pat n = J)).card : ℝ) := hfib_r
        _ < ∑ _J ∈ S_pat, (δ * (U.card : ℝ) ^ 2) :=
            Finset.sum_lt_sum_of_nonempty hSpat_ne hlt
        _ = (S_pat.card : ℝ) * (δ * (U.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((B : ℝ) ^ 4) * (δ * (U.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hSpat_card (by positivity)
        _ = (η / 2) * (U.card : ℝ) ^ 2 := by
            dsimp only [δ]
            have hB4ne : (B : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hBpos)
            calc
              (B : ℝ) ^ 4 * (η / (2 * (B : ℝ) ^ 4) * (U.card : ℝ) ^ 2)
                  = ((B : ℝ) ^ 4 / (B : ℝ) ^ 4) * ((η / 2) * (U.card : ℝ) ^ 2) := by ring
              _ = 1 * ((η / 2) * (U.card : ℝ) ^ 2) := by rw [div_self hB4ne]
              _ = (η / 2) * (U.card : ℝ) ^ 2 := one_mul _
    linarith
  obtain ⟨J, hJmem, hD_large⟩ := hJ_exists
  let D : Finset β := C_good.filter (fun n => pat n = J)
  change δ * (U.card : ℝ) ^ 2 ≤ (D.card : ℝ) at hD_large
  have hJ_card : J.card = 4 := (Finset.mem_powersetCard.mp hJmem).2
  let e : Fin 4 ↪o ℕ := J.orderEmbOfFin hJ_card
  have hD_ne : D.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hpos : (0 : ℝ) < (D.card : ℝ) := by
      have : 0 < δ * (U.card : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast hpos
  obtain ⟨n₀, hn₀⟩ := hD_ne
  have hblk_ne : ∀ i : Fin 3, ((U.filter (fun u => b u = e i.succ)).image h).Nonempty := by
    intro i
    have hei : e i.succ ∈ J := Finset.orderEmbOfFin_mem J hJ_card i.succ
    have hpat0 : pat n₀ = J := (Finset.mem_filter.mp hn₀).2
    rw [← hpat0] at hei
    obtain ⟨u, hu, hbu⟩ := Finset.mem_image.mp hei
    refine ⟨h u, Finset.mem_image.mpr ⟨u, ?_, rfl⟩⟩
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hbu⟩
  let cut : Fin 3 → ℝ := fun i =>
    ((U.filter (fun u => b u = e i.succ)).image h).min' (hblk_ne i)
  have hcut_mem : ∀ i : Fin 3, ∃ v ∈ U, b v = e i.succ ∧ h v = cut i := by
    intro i
    have hm := Finset.min'_mem ((U.filter (fun u => b u = e i.succ)).image h) (hblk_ne i)
    obtain ⟨v, hv, hhv⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.1, hv.2, hhv⟩
  have hcut_mono : StrictMono cut := by
    intro i₁ i₂ hi
    obtain ⟨u₁, hu₁, hbu₁, hhu₁⟩ := hcut_mem i₁
    obtain ⟨u₂, hu₂, hbu₂, hhu₂⟩ := hcut_mem i₂
    have hsucc : i₁.succ < i₂.succ :=
      Fin.lt_def.mpr (by
        rw [Fin.val_succ, Fin.val_succ]
        exact Nat.add_lt_add_right (Fin.lt_def.mp hi) 1)
    have hblt : b u₁ < b u₂ := by
      rw [hbu₁, hbu₂]
      exact e.lt_iff_lt.mpr hsucc
    rw [← hhu₁, ← hhu₂]
    exact hh_of_hb_lt u₁ hu₁ u₂ hu₂ hblt
  have hcut_iff : ∀ i : Fin 3, ∀ u ∈ U, h u < cut i ↔ b u < e i.succ := by
    intro i u hu
    constructor
    · intro hlt
      by_contra hge
      have hle : e i.succ ≤ b u := le_of_not_gt hge
      rcases eq_or_lt_of_le hle with heq | hblt
      · have hmem : h u ∈ (U.filter (fun w => b w = e i.succ)).image h :=
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, heq.symm⟩, rfl⟩
        have hmin : cut i ≤ h u := Finset.min'_le _ (h u) hmem
        linarith
      · obtain ⟨v, hv, hbv, hhv⟩ := hcut_mem i
        have hlt' : h v < h u := hh_of_hb_lt v hv u hu (by rw [hbv]; exact hblt)
        linarith
    · intro hblt
      dsimp only [cut]
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter] at hv
      exact hh_of_hb_lt u hu v hv.1 (by rw [hv.2]; exact hblt)
  refine ⟨D, cut, ?_, hD_large, hcut_mono, ?_⟩
  · intro n hn
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  · intro n hn i
    have hn_good : n ∈ C_good := (Finset.mem_filter.mp hn).1
    have hn_pat : pat n = J := (Finset.mem_filter.mp hn).2
    let T : Finset α := U.filter (fun u => inc n u ∧ h u < cut i)
    have hT_sub : T ⊆ U.filter (inc n) := by
      intro u hu
      dsimp only [T] at hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    have hb_inj_T : Set.InjOn b ↑T :=
      (hb_inj_good n hn_good).mono (Finset.coe_subset.mpr hT_sub)
    have hT_img : T.image b = (Finset.univ.filter (fun k : Fin 4 => k < i.succ)).image e := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T]
      constructor
      · rintro ⟨u, ⟨huU, hinc, hlt⟩, rfl⟩
        have hjJ : b u ∈ J := by
          rw [← hn_pat]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hinc⟩, rfl⟩
        have hjR : b u ∈ Set.range e := by
          dsimp only [e]
          rw [Finset.range_orderEmbOfFin J hJ_card]
          exact Finset.mem_coe.mpr hjJ
        obtain ⟨k, hk⟩ := hjR
        refine ⟨k, ?_, hk⟩
        have hblt : e k < e i.succ := by
          rw [hk]
          exact (hcut_iff i u huU).mp hlt
        exact e.lt_iff_lt.mp hblt
      · rintro ⟨k, hk, rfl⟩
        have hkJ : e k ∈ J := Finset.orderEmbOfFin_mem J hJ_card k
        rw [← hn_pat] at hkJ
        obtain ⟨u, hu, hbu⟩ := Finset.mem_image.mp hkJ
        rw [Finset.mem_filter] at hu
        refine ⟨u, ⟨hu.1, hu.2, ?_⟩, hbu⟩
        exact (hcut_iff i u hu.1).mpr (by rw [hbu]; exact e.lt_iff_lt.mpr hk)
    have hK_img :
        (Finset.univ.filter (fun k : Fin 4 => k < i.succ)).image Fin.val =
          Finset.range (i.val + 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' : k.val < i.succ.val := Fin.lt_def.mp hk
        rw [Fin.val_succ] at hk'
        exact hk'
      · intro hm
        have hm4 : m < 4 := by
          have hi3 : i.val < 3 := i.isLt
          omega
        refine ⟨⟨m, hm4⟩, ?_, rfl⟩
        exact Fin.lt_def.mpr (by rw [Fin.val_succ]; exact hm)
    calc
      T.card = (T.image b).card := (Finset.card_image_of_injOn hb_inj_T).symm
      _ = ((Finset.univ.filter (fun k : Fin 4 => k < i.succ)).image e).card := by rw [hT_img]
      _ = (Finset.univ.filter (fun k : Fin 4 => k < i.succ)).card :=
          Finset.card_image_of_injective _ e.strictMono.injective
      _ = ((Finset.univ.filter (fun k : Fin 4 => k < i.succ)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ = (Finset.range (i.val + 1)).card := by rw [hK_img]
      _ = i.val + 1 := Finset.card_range (i.val + 1)
