import OMAStatements.S_mo_355252

open OMA.S_mo_355252
open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_355252.Proof

private lemma countable_of_pos_tsum_lt_top {ι : Type} {f : ι → ℝ≥0∞}
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑' i, f i < ⊤) : Countable ι := by
  have hfin : ∀ n : ℕ, {i : ι | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ f i}.Finite := by
    intro n
    by_contra hinf
    obtain ⟨M, hM⟩ := exists_nat_gt ((∑' i, f i).toReal * (n + 1 : ℕ))
    obtain ⟨s, hs⟩ := Set.Infinite.exists_subset_card_eq
      (show ({i : ι | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ f i}).Infinite from hinf) M
    have hsum_s : (M : ℝ≥0∞) * (1 / (n + 1 : ℕ)) ≤ ∑ i ∈ s, f i := by
      calc (M : ℝ≥0∞) * (1 / (n + 1 : ℕ))
          = ∑ _i ∈ s, (1 : ℝ≥0∞) / (n + 1 : ℕ) := by
              rw [Finset.sum_const, hs.2, nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum fun i hi => hs.1 hi
    have hle : ∑ i ∈ s, f i ≤ ∑' i, f i := ENNReal.sum_le_tsum s
    have hle' : (M : ℝ≥0∞) * (1 / (n + 1 : ℕ)) ≤ ∑' i, f i := hsum_s.trans hle
    have hreal : (M : ℝ) / (n + 1 : ℕ) ≤ (∑' i, f i).toReal := by
      have h1 : ENNReal.ofReal ((M : ℝ) / (n + 1 : ℕ)) = (M : ℝ≥0∞) * (1 / (n + 1 : ℕ)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, one_div]
      rw [← h1] at hle'
      exact ENNReal.ofReal_le_iff_le_toReal hf_sum.ne |>.mp hle'
    have : (M : ℝ) ≤ (∑' i, f i).toReal * (n + 1 : ℕ) := by
      rwa [div_le_iff₀ (by positivity)] at hreal
    linarith
  have huniv : (Set.univ : Set ι) = ⋃ n : ℕ, {i : ι | (1 : ℝ≥0∞) / (n + 1 : ℕ) ≤ f i} := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hf_pos i).ne'
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    refine ⟨n - 1, ?_⟩
    have hn_eq : (n - 1 + 1 : ℕ) = n := by omega
    simpa [one_div, hn_eq] using hn.le
  have hcnt_univ : (Set.univ : Set ι).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n => (hfin n).countable
  haveI : Countable (Set.univ : Set ι) := Set.countable_coe_iff.mpr hcnt_univ
  exact Countable.of_equiv (Set.univ : Set ι) (Equiv.Set.univ ι)

private lemma ordConnected_bounds {S : Set ℝ} (hord : S.OrdConnected)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) (hpos : 0 < volume S) :
    Set.Ioo (sInf S) (sSup S) ⊆ S ∧ S ⊆ Set.Icc (sInf S) (sSup S) ∧
    0 < sSup S - sInf S ∧ volume S = ENNReal.ofReal (sSup S - sInf S) := by
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  have hbddA : BddAbove S := bddAbove_Icc.mono hsub
  have hbddB : BddBelow S := bddBelow_Icc.mono hsub
  have hsubIcc : S ⊆ Set.Icc (sInf S) (sSup S) :=
    fun x hx => ⟨csInf_le hbddB hx, le_csSup hbddA hx⟩
  have hIooSub : Set.Ioo (sInf S) (sSup S) ⊆ S := by
    intro x ⟨hx1, hx2⟩
    obtain ⟨a, ha, ha_lt⟩ := exists_lt_of_csInf_lt hne hx1
    obtain ⟨b, hb, hb_gt⟩ := exists_lt_of_lt_csSup hne hx2
    exact hord.out ha hb ⟨ha_lt.le, hb_gt.le⟩
  have hlt : sInf S < sSup S := by
    by_contra hle
    push Not at hle
    have hsub_pt : S ⊆ {sInf S} := fun x hx => by
      have := hsubIcc hx
      exact Set.mem_singleton_iff.mpr (le_antisymm (this.2.trans hle) this.1)
    have hv0 : volume S = 0 := measure_mono_null hsub_pt (by simp)
    rw [hv0] at hpos
    exact lt_irrefl 0 hpos
  have hvol : volume S = ENNReal.ofReal (sSup S - sInf S) := by
    have h1 : volume (Set.Ioo (sInf S) (sSup S)) ≤ volume S := measure_mono hIooSub
    have h2 : volume S ≤ volume (Set.Icc (sInf S) (sSup S)) := measure_mono hsubIcc
    rw [Real.volume_Ioo] at h1
    rw [Real.volume_Icc] at h2
    exact le_antisymm h2 h1
  exact ⟨hIooSub, hsubIcc, sub_pos.mpr hlt, hvol⟩

private def dyad (shift : ℝ) (k : ℕ) (j : ℤ) : Set ℝ :=
  Set.Ico (shift + j * (2 : ℝ)⁻¹ ^ k) (shift + (j + 1) * (2 : ℝ)⁻¹ ^ k)

private lemma dyad_volume (shift : ℝ) (k : ℕ) (j : ℤ) :
    volume (dyad shift k j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
  rw [dyad, Real.volume_Ico]
  congr 1
  ring

private lemma dyad_parent (shift : ℝ) (k : ℕ) (j : ℤ) :
    dyad shift (k + 1) j ⊆ dyad shift k (j / 2) := by
  intro x ⟨hx1, hx2⟩
  have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k * (1 / 2) := by ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  have hj1 : 2 * (j / 2) ≤ j := Int.mul_ediv_self_le (by norm_num)
  have hj2 : j + 1 ≤ 2 * (j / 2 + 1) := by omega
  have hj1' : ((2 * (j / 2) : ℤ) : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hj1
  have hj2' : ((j + 1 : ℤ) : ℝ) ≤ ((2 * (j / 2 + 1) : ℤ) : ℝ) := Int.cast_le.mpr hj2
  push_cast at hj1' hj2'
  constructor
  · calc shift + (j / 2 : ℤ) * (2 : ℝ)⁻¹ ^ k
        = shift + (2 * (j / 2 : ℤ)) * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [hpow]; ring
      _ ≤ shift + j * (2 : ℝ)⁻¹ ^ (k + 1) := by nlinarith
      _ ≤ x := hx1
  · calc x < shift + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by exact_mod_cast hx2
      _ ≤ shift + (2 * ((j / 2 : ℤ) + 1)) * (2 : ℝ)⁻¹ ^ (k + 1) := by nlinarith
      _ = shift + ((j / 2 : ℤ) + 1) * (2 : ℝ)⁻¹ ^ k := by rw [hpow]; ring

private lemma dyad_anc {shift : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (j : ℤ) :
    dyad shift k₂ j ⊆ dyad shift k₁ (j / 2 ^ (k₂ - k₁)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hd : k₁ + d - k₁ = d := by omega
  rw [hd]
  clear hk hd
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hsub := dyad_parent shift (k₁ + d) j
    have ih' := ih (j / 2)
    have hdiv : j / 2 / 2 ^ d = j / 2 ^ (d + 1) := by
      rw [Int.ediv_ediv, if_neg (by omega), sub_zero, pow_succ']
    rw [hdiv] at ih'
    exact hsub.trans ih'

private lemma dyad_same_level_disjoint {shift : ℝ} {k : ℕ} {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (dyad shift k j₁) (dyad shift k j₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (j₁ + 1 : ℤ) ≤ j₂ := h
    have hle' : ((j₁ + 1 : ℤ) : ℝ) ≤ (j₂ : ℝ) := Int.cast_le.mpr hle
    push_cast at hle'
    have : shift + (j₁ + 1) * (2 : ℝ)⁻¹ ^ k ≤ shift + j₂ * (2 : ℝ)⁻¹ ^ k := by nlinarith
    linarith [hx1.2, hx2.1]
  · have hle : (j₂ + 1 : ℤ) ≤ j₁ := h
    have hle' : ((j₂ + 1 : ℤ) : ℝ) ≤ (j₁ : ℝ) := Int.cast_le.mpr hle
    push_cast at hle'
    have : shift + (j₂ + 1) * (2 : ℝ)⁻¹ ^ k ≤ shift + j₁ * (2 : ℝ)⁻¹ ^ k := by nlinarith
    linarith [hx2.2, hx1.1]

private lemma dyad_dichotomy {shift : ℝ} {k₁ k₂ : ℕ} {j₁ j₂ : ℤ}
    (hne : (dyad shift k₁ j₁ ∩ dyad shift k₂ j₂).Nonempty) :
    dyad shift k₁ j₁ ⊆ dyad shift k₂ j₂ ∨ dyad shift k₂ j₂ ⊆ dyad shift k₁ j₁ := by
  obtain ⟨x, hx1, hx2⟩ := hne
  rcases le_total k₁ k₂ with hk | hk
  · right
    have hanc := dyad_anc (shift := shift) hk j₂
    have hx3 := hanc hx2
    by_contra hne_sub
    have hne_j : j₁ ≠ j₂ / 2 ^ (k₂ - k₁) := by
      intro heq; subst heq; exact hne_sub hanc
    exact Set.disjoint_left.mp (dyad_same_level_disjoint hne_j) hx1 hx3
  · left
    have hanc := dyad_anc (shift := shift) hk j₁
    have hx3 := hanc hx1
    by_contra hne_sub
    have hne_j : j₂ ≠ j₁ / 2 ^ (k₁ - k₂) := by
      intro heq; subst heq; exact hne_sub hanc
    exact Set.disjoint_left.mp (dyad_same_level_disjoint hne_j) hx2 hx3

private lemma dyad_sub_level_le {shift : ℝ} {k₁ k₂ : ℕ} {j₁ j₂ : ℤ}
    (hsub : dyad shift k₁ j₁ ⊆ dyad shift k₂ j₂) : k₂ ≤ k₁ := by
  have hvol := measure_mono (μ := volume) hsub
  rw [dyad_volume, dyad_volume] at hvol
  have hle : (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ)⁻¹ ^ k₂ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  by_contra hgt
  push Not at hgt
  have : (2 : ℝ)⁻¹ ^ k₂ < (2 : ℝ)⁻¹ ^ k₁ :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
  linarith

private lemma dyad_sub_eq_anc {shift : ℝ} {k₁ k₂ : ℕ} {j₁ j₂ : ℤ}
    (hsub : dyad shift k₁ j₁ ⊆ dyad shift k₂ j₂) :
    j₂ = j₁ / 2 ^ (k₁ - k₂) := by
  have hk := dyad_sub_level_le hsub
  have hanc := dyad_anc (shift := shift) hk j₁
  have hpt : shift + j₁ * (2 : ℝ)⁻¹ ^ k₁ ∈ dyad shift k₁ j₁ := by
    refine ⟨le_rfl, ?_⟩
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k₁ := by positivity
    linarith
  have hx2 := hsub hpt
  have hx3 := hanc hpt
  by_contra hne
  exact Set.disjoint_left.mp (dyad_same_level_disjoint hne) hx2 hx3

private lemma dyad_cover_0_1 {S : Set ℝ} (hord : S.OrdConnected) (hsub : S ⊆ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < volume S) (hlt : volume S < ENNReal.ofReal (1 / 3)) :
    (∃ (k : ℕ) (j : ℤ), S ∩ Set.Ico 0 1 ⊆ dyad 0 k j ∧ dyad 0 k j ⊆ dyad 0 0 0 ∧
      (2 : ℝ)⁻¹ ^ k ≤ 6 * (volume S).toReal) ∨
    (∃ (k : ℕ) (j : ℤ), S ∩ Set.Ico 0 1 ⊆ dyad (1 / 3) k j ∧
      (dyad (1 / 3) k j ⊆ dyad (1 / 3) 0 (-1) ∨ dyad (1 / 3) k j ⊆ dyad (1 / 3) 0 0) ∧
      (2 : ℝ)⁻¹ ^ k ≤ 6 * (volume S).toReal) := by
  obtain ⟨_, hsubIcc, hL_pos, hvol⟩ := ordConnected_bounds hord hsub hpos
  let a := sInf S
  let b := sSup S
  let L := b - a
  have hL_real : L = (volume S).toReal := by
    rw [hvol, ENNReal.toReal_ofReal hL_pos.le]
  have hL_lt : L < 1 / 3 := by
    rw [hL_real]
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_lt_top.ne hlt
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] using h1
  have ha0 : 0 ≤ a := by
    have hne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
    exact le_csInf hne fun x hx => (hsub hx).1
  have hb1 : b ≤ 1 := by
    have hne : S.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos
    exact csSup_le hne fun x hx => (hsub hx).2
  -- Pick k : ℕ with 3 * L < (2:ℝ)⁻¹^k ≤ 6 * L
  have h3L_pos : 0 < 3 * L := by linarith
  have h3L_lt1 : 3 * L < 1 := by linarith
  have hex_k : ∃ k : ℕ, 3 * L < (2 : ℝ)⁻¹ ^ k ∧ (2 : ℝ)⁻¹ ^ k ≤ 6 * L := by
    have ht : Filter.Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hex_small : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ 3 * L := by
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds h3L_pos)).exists
      exact ⟨k, hk.le⟩
    let k0 := Nat.find hex_small
    have hk0_spec : (2 : ℝ)⁻¹ ^ k0 ≤ 3 * L := Nat.find_spec hex_small
    have hk0_pos : 0 < k0 := by
      by_contra hk00
      have h0 : k0 = 0 := by omega
      rw [h0, pow_zero] at hk0_spec
      linarith
    refine ⟨k0 - 1, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have : k0 ≤ k0 - 1 := Nat.find_min' hex_small hle
      omega
    · have hpow : (2 : ℝ)⁻¹ ^ (k0 - 1) = 2 * (2 : ℝ)⁻¹ ^ k0 := by
        have hk0_eq : k0 = (k0 - 1) + 1 := by omega
        nth_rw 2 [hk0_eq]
        rw [pow_succ']
        ring
      rw [hpow]
      linarith
  obtain ⟨k, hk_gt, hk_le⟩ := hex_k
  rw [← hL_real]
  rcases eq_or_ne k 0 with rfl | hk_ne
  · left
    refine ⟨0, 0, ?_, Set.Subset.rfl, hk_le⟩
    intro x ⟨_, hx0, hx1⟩
    simp only [dyad, Int.cast_zero, zero_mul, add_zero, pow_zero, zero_add, one_mul]
    exact ⟨hx0, hx1⟩
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
    let m : ℤ := ⌊a * (2 : ℝ) ^ k⌋
    have hm1 : (m : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ a := by
      have := Int.floor_le (a * (2 : ℝ) ^ k)
      have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (m : ℝ) * (2 : ℝ)⁻¹ ^ k = (m : ℝ) / (2 : ℝ) ^ k := by rw [inv_pow, div_eq_mul_inv]
        _ ≤ a := (div_le_iff₀ hp).mpr this
    have hm2 : a < ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
      have := Int.lt_floor_add_one (a * (2 : ℝ) ^ k)
      have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      push_cast
      calc a < ((m : ℝ) + 1) / (2 : ℝ) ^ k := (lt_div_iff₀ hp).mpr this
        _ = ((m : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
    by_cases hcase : b < ((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k
    · left
      have hm_ge : 0 ≤ m := by
        apply Int.floor_nonneg.mpr
        positivity
      have hm_lt : m < 2 ^ k := by
        by_contra hge
        push Not at hge
        have h1 : ((2 ^ k : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hge
        push_cast at h1
        have : 1 ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ k := by
          calc (1 : ℝ) = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]
            _ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ k := by nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ k by positivity]
        linarith [hL_pos]
      refine ⟨k, m, ?_, ?_, hk_le⟩
      · intro x ⟨hxS, _⟩
        have hxIcc := hsubIcc hxS
        simp only [dyad, zero_add]
        push_cast at hcase
        exact ⟨le_trans hm1 hxIcc.1, lt_of_le_of_lt hxIcc.2 hcase⟩
      · have hanc := dyad_anc (shift := 0) (Nat.zero_le k) m
        have hm_div : m / 2 ^ (k - 0) = m / 2 ^ k := by simp
        have hdiv0 : m / (2 ^ k : ℤ) = 0 := Int.ediv_eq_zero_of_lt hm_ge (by exact_mod_cast hm_lt)
        rw [hm_div, hdiv0] at hanc
        exact hanc
    · right
      push Not at hcase
      let m' : ℤ := ⌊(a - 1 / 3) * (2 : ℝ) ^ k⌋
      have hm'1 : 1 / 3 + (m' : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ a := by
        have := Int.floor_le ((a - 1 / 3) * (2 : ℝ) ^ k)
        have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have : (m' : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ a - 1 / 3 := by
          rw [inv_pow, ← div_eq_mul_inv]
          exact (div_le_iff₀ hp).mpr this
        linarith
      have hm'2 : a < 1 / 3 + ((m' + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        have := Int.lt_floor_add_one ((a - 1 / 3) * (2 : ℝ) ^ k)
        have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        push_cast
        have : a - 1 / 3 < ((m' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by
          rw [inv_pow, ← div_eq_mul_inv]
          exact (lt_div_iff₀ hp).mpr this
        linarith
      have hcase' : b < 1 / 3 + ((m' + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        by_contra hle'
        push Not at hle'
        have hdist : |((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k -
            (1 / 3 + ((m' + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)| ≤ b - a := by
          rw [abs_le]
          constructor <;> linarith
        have hlt_inv : b - a < (2 : ℝ)⁻¹ ^ k / 3 := by linarith
        have hmul : |((3 * (m - m' : ℤ) - 2 ^ k : ℤ) : ℝ)| < (1 : ℝ) := by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have heq : ((3 * (m - m' : ℤ) - 2 ^ k : ℤ) : ℝ) =
              3 * (2 : ℝ) ^ k * (((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k -
                (1 / 3 + ((m' + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)) := by
            push_cast
            rw [inv_pow]
            field_simp
            ring
          rw [heq, abs_mul, abs_of_pos (by positivity)]
          calc 3 * (2 : ℝ) ^ k * |((m + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k -
                (1 / 3 + ((m' + 1 : ℤ) : ℝ) * (2 : ℝ)⁻¹ ^ k)|
              ≤ 3 * (2 : ℝ) ^ k * (b - a) := by nlinarith
            _ < 3 * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k / 3) := by nlinarith
            _ = 1 := by rw [inv_pow]; field_simp
        have hint_lt : (Int.natAbs (3 * (m - m' : ℤ) - 2 ^ k) : ℝ) < 1 := by
          have heq_abs : (Int.natAbs (3 * (m - m' : ℤ) - 2 ^ k) : ℝ) =
              |((3 * (m - m' : ℤ) - 2 ^ k : ℤ) : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            simp
          rw [heq_abs]
          exact hmul
        have hzero : (3 * (m - m' : ℤ) - 2 ^ k : ℤ) = 0 := by
          have : Int.natAbs (3 * (m - m' : ℤ) - 2 ^ k) = 0 := by
            by_contra hne0
            have : (1 : ℝ) ≤ (Int.natAbs (3 * (m - m' : ℤ) - 2 ^ k) : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
            linarith
          exact Int.natAbs_eq_zero.mp this
        have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨m - m', by linarith⟩
        have hpow_dvd : (3 : ℕ) ∣ 2 ^ k := by exact_mod_cast hdvd
        have hprime := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hpow_dvd
        norm_num at hprime
      refine ⟨k, m', ?_, ?_, hk_le⟩
      · intro x ⟨hxS, _⟩
        have hxIcc := hsubIcc hxS
        simp only [dyad]
        push_cast at hcase'
        exact ⟨le_trans hm'1 hxIcc.1, lt_of_le_of_lt hxIcc.2 hcase'⟩
      · have hanc := dyad_anc (shift := 1 / 3) (Nat.zero_le k) m'
        have hm'_div : m' / 2 ^ (k - 0) = m' / 2 ^ k := by simp
        rw [hm'_div] at hanc
        have hlo : -(2 ^ k : ℤ) ≤ m' := by
          have : -(2 ^ k : ℝ) ≤ (a - 1 / 3) * (2 : ℝ) ^ k := by
            have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            nlinarith
          exact Int.le_floor.mpr (by exact_mod_cast this)
        have hhi : m' < (2 ^ k : ℤ) := by
          have : (a - 1 / 3) * (2 : ℝ) ^ k < (2 ^ k : ℝ) := by
            have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            nlinarith
          exact Int.floor_lt.mpr (by exact_mod_cast this)
        have hq : m' / (2 ^ k : ℤ) = -1 ∨ m' / (2 ^ k : ℤ) = 0 := by
          by_cases hm'_neg : m' < 0
          · left
            have hpos : (0 : ℤ) < 2 ^ k := by positivity
            have hge : -1 ≤ m' / (2 ^ k : ℤ) := Int.le_ediv_of_mul_le hpos (by linarith)
            have hlt : m' / (2 ^ k : ℤ) < 0 := Int.ediv_lt_of_lt_mul hpos (by linarith)
            omega
          · right
            have h1 : 0 ≤ m' := by omega
            exact Int.ediv_eq_zero_of_lt h1 hhi
        rcases hq with hq | hq <;> rw [hq] at hanc
        · left; exact hanc
        · right; exact hanc

private lemma sum_disjoint_dyad_le {shift : ℝ} (s : Finset (ℕ × ℤ)) (k₀ : ℕ) (j₀ : ℤ)
    (hdisj : ∀ p₁ ∈ s, ∀ p₂ ∈ s, p₁ ≠ p₂ → Disjoint (dyad shift p₁.1 p₁.2) (dyad shift p₂.1 p₂.2))
    (hsub : ∀ p ∈ s, dyad shift p.1 p.2 ⊆ dyad shift k₀ j₀) :
    ∑ p ∈ s, (2 : ℝ)⁻¹ ^ p.1 ≤ (2 : ℝ)⁻¹ ^ k₀ := by
  have hmeas : ∑ p ∈ s, volume (dyad shift p.1 p.2) ≤ volume (dyad shift k₀ j₀) := by
    rw [← measure_biUnion_finset (fun p₁ hp₁ p₂ hp₂ hne => hdisj p₁ hp₁ p₂ hp₂ hne)
      (fun p _ => by simp only [dyad]; exact measurableSet_Ico)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  simp only [dyad_volume] at hmeas
  have hsum_eq : ∑ p ∈ s, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ p.1) =
      ENNReal.ofReal (∑ p ∈ s, (2 : ℝ)⁻¹ ^ p.1) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
  rw [hsum_eq] at hmeas
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmeas

open Classical in
private lemma dyadic_packing_tail {shift : ℝ} (roots : Finset ℤ)
    {α : Type} [DecidableEq α] (F : Finset α) (idx : α → ℕ × ℤ)
    (K' : ℝ) (hK' : 0 < K')
    (hroot : ∀ a ∈ F, ∃ r₀ ∈ roots, dyad shift (idx a).1 (idx a).2 ⊆ dyad shift 0 r₀)
    (hpack : ∀ (k : ℕ) (j : ℤ),
      (∑ a ∈ F, if dyad shift (idx a).1 (idx a).2 ⊆ dyad shift k j then (2 : ℝ)⁻¹ ^ (idx a).1 else 0) ≤
        K' * (2 : ℝ)⁻¹ ^ k) (r : ℕ) :
    let S := Nat.ceil (2 * K') + Nat.ceil K' + 2
    volume {x ∈ ⋃ r₀ ∈ roots, dyad shift 0 r₀ |
      r * S ≤ (F.filter fun a => x ∈ dyad shift (idx a).1 (idx a).2).card} ≤
      ENNReal.ofReal ((roots.card : ℝ) * (1 / 2 : ℝ) ^ r) := by
  classical
  intro S
  let max_k : ℕ := (F.sup fun a => (idx a).1) + 1
  let cnt : ℕ → ℤ → ℕ := fun k j =>
    (F.filter fun a => dyad shift k j ⊆ dyad shift (idx a).1 (idx a).2).card
  let Good : ℕ → ℕ → ℤ → Prop := fun r' k j =>
    k ≤ max_k ∧ (∃ r₀ ∈ roots, dyad shift k j ⊆ dyad shift 0 r₀) ∧ r' * S ≤ cnt k j
  let Maximal : ℕ → ℕ → ℤ → Prop := fun r' k j =>
    Good r' k j ∧ ∀ k' < k, ∀ j', dyad shift k j ⊆ dyad shift k' j' → ¬ Good r' k' j'
  let allNodes : Finset (ℕ × ℤ) :=
    (Finset.range (max_k + 1)).biUnion fun k =>
      roots.biUnion fun r₀ =>
        (Finset.range (2 ^ k)).image fun (t : ℕ) => (k, r₀ * (2 ^ k : ℤ) + (t : ℤ))
  let MaxSet : ℕ → Finset (ℕ × ℤ) := fun r' =>
    allNodes.filter fun p => Maximal r' p.1 p.2
  have hmem_allNodes : ∀ k j, k ≤ max_k → (∃ r₀ ∈ roots, dyad shift k j ⊆ dyad shift 0 r₀) →
      (k, j) ∈ allNodes := by
    intro k j hk ⟨r₀, hr₀, hsub⟩
    have hanc := dyad_sub_eq_anc hsub
    simp only [Nat.sub_zero] at hanc
    have hpos : (0 : ℤ) < 2 ^ k := by positivity
    have hrem1 : 0 ≤ j % 2 ^ k := Int.emod_nonneg j hpos.ne'
    have hrem2 : j % 2 ^ k < 2 ^ k := Int.emod_lt_of_pos j hpos
    have hdiv_mod : r₀ * (2 ^ k : ℤ) + j % 2 ^ k = j := by
      rw [hanc, Int.ediv_mul_add_emod]
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨r₀, hr₀, ?_⟩
    refine Finset.mem_image.mpr ⟨Int.toNat (j % 2 ^ k), Finset.mem_range.mpr ?_, ?_⟩
    · have hlt_cast : ((Int.toNat (j % 2 ^ k) : ℤ)) < (2 ^ k : ℤ) := by
        rw [Int.toNat_of_nonneg hrem1]
        exact hrem2
      exact_mod_cast hlt_cast
    · ext
      · rfl
      · dsimp only
        rw [Int.toNat_of_nonneg hrem1, hdiv_mod]
  have hdisj : ∀ r' p₁, p₁ ∈ MaxSet r' → ∀ p₂, p₂ ∈ MaxSet r' → p₁ ≠ p₂ →
      Disjoint (dyad shift p₁.1 p₁.2) (dyad shift p₂.1 p₂.2) := by
    intro r' p₁ hp₁ p₂ hp₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hmax1 := (Finset.mem_filter.mp hp₁).2
    have hmax2 := (Finset.mem_filter.mp hp₂).2
    rcases dyad_dichotomy ⟨x, hx1, hx2⟩ with h12 | h21
    · have hk := dyad_sub_level_le h12
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hj := dyad_sub_eq_anc h12
        rw [heq, Nat.sub_self, pow_zero, Int.ediv_one] at hj
        exact hne (Prod.ext heq.symm hj.symm)
      · exact hmax1.2 p₂.1 hlt p₂.2 h12 hmax2.1
    · have hk := dyad_sub_level_le h21
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hj := dyad_sub_eq_anc h21
        rw [heq, Nat.sub_self, pow_zero, Int.ediv_one] at hj
        exact hne (Prod.ext heq hj)
      · exact hmax2.2 p₁.1 hlt p₁.2 h21 hmax1.1
  have hcover : ∀ r' x, x ∈ ⋃ r₀ ∈ roots, dyad shift 0 r₀ →
      r' * S ≤ (F.filter fun a => x ∈ dyad shift (idx a).1 (idx a).2).card →
      ∃ p ∈ MaxSet r', x ∈ dyad shift p.1 p.2 := by
    intro r' x hx_root hx_cnt
    simp only [Set.mem_iUnion, exists_prop] at hx_root
    obtain ⟨r₀, hr₀, hx_r₀⟩ := hx_root
    let j_max : ℤ := ⌊(x - shift) * (2 : ℝ) ^ max_k⌋
    have hx_max : x ∈ dyad shift max_k j_max := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ max_k := by positivity
      have h1 := Int.floor_le ((x - shift) * (2 : ℝ) ^ max_k)
      have h2 := Int.lt_floor_add_one ((x - shift) * (2 : ℝ) ^ max_k)
      simp only [dyad]
      constructor
      · have : (j_max : ℝ) * (2 : ℝ)⁻¹ ^ max_k ≤ x - shift := by
          rw [inv_pow, ← div_eq_mul_inv]
          exact (div_le_iff₀ hp).mpr h1
        linarith
      · have : x - shift < ((j_max : ℝ) + 1) * (2 : ℝ)⁻¹ ^ max_k := by
          rw [inv_pow, ← div_eq_mul_inv]
          exact (lt_div_iff₀ hp).mpr h2
        push_cast; linarith
    have hgood_max : Good r' max_k j_max := by
      refine ⟨le_rfl, ⟨r₀, hr₀, ?_⟩, hx_cnt.trans (Finset.card_le_card fun a ha => ?_)⟩
      · rcases dyad_dichotomy ⟨x, hx_max, hx_r₀⟩ with h | h
        · exact h
        · have hk := dyad_sub_level_le h
          have : max_k = 0 := by omega
          have hj := dyad_sub_eq_anc h
          rw [this, Nat.sub_zero, pow_zero, Int.ediv_one] at hj
          rw [this, hj]
      · simp only [Finset.mem_filter] at ha ⊢
        refine ⟨ha.1, ?_⟩
        have hlt : (idx a).1 < max_k := by
          have : (idx a).1 ≤ F.sup (fun b => (idx b).1) := Finset.le_sup (f := fun b => (idx b).1) ha.1
          omega
        rcases dyad_dichotomy ⟨x, hx_max, ha.2⟩ with h | h
        · exact h
        · have hk := dyad_sub_level_le h
          omega
    have hex_k : ∃ k : ℕ, k ≤ max_k ∧ ∃ j, x ∈ dyad shift k j ∧ Good r' k j :=
      ⟨max_k, le_rfl, j_max, hx_max, hgood_max⟩
    let k₀ := Nat.find hex_k
    have hk₀ := Nat.find_spec hex_k
    obtain ⟨hk₀_le, j₀, hx_j₀, hgood_j₀⟩ := hk₀
    refine ⟨(k₀, j₀), Finset.mem_filter.mpr ⟨hmem_allNodes k₀ j₀ hk₀_le hgood_j₀.2.1, ?_⟩, hx_j₀⟩
    refine ⟨hgood_j₀, fun k' hk' j' hsub hgood' => ?_⟩
    have hmin := Nat.find_min hex_k hk'
    apply hmin
    exact ⟨by omega, j', hsub hx_j₀, hgood'⟩
  have hnest : ∀ r' p', p' ∈ MaxSet (r' + 1) →
      ∃ p ∈ MaxSet r', dyad shift p'.1 p'.2 ⊆ dyad shift p.1 p.2 := by
    intro r' p' hp'
    have hmax' := (Finset.mem_filter.mp hp').2
    have hgood_r' : Good r' p'.1 p'.2 :=
      ⟨hmax'.1.1, hmax'.1.2.1, le_trans (Nat.mul_le_mul_right S (Nat.le_succ r')) hmax'.1.2.2⟩
    have hex_k : ∃ k : ℕ, k ≤ p'.1 ∧ ∃ j, dyad shift p'.1 p'.2 ⊆ dyad shift k j ∧ Good r' k j :=
      ⟨p'.1, le_rfl, p'.2, Set.Subset.rfl, hgood_r'⟩
    let k₀ := Nat.find hex_k
    obtain ⟨hk₀_le, j₀, hsub₀, hgood₀⟩ := Nat.find_spec hex_k
    refine ⟨(k₀, j₀), Finset.mem_filter.mpr ⟨hmem_allNodes k₀ j₀ (by omega) hgood₀.2.1, ?_⟩, hsub₀⟩
    refine ⟨hgood₀, fun k' hk' j' hsub' hgood' => ?_⟩
    exact Nat.find_min hex_k hk' ⟨by omega, j', hsub₀.trans hsub', hgood'⟩
  have hsum_decay : ∀ r' : ℕ, ∑ p ∈ MaxSet r', (2 : ℝ)⁻¹ ^ p.1 ≤ (roots.card : ℝ) * (1 / 2 : ℝ) ^ r' := by
    intro r'
    induction r' with
    | zero =>
      have hsub0 : MaxSet 0 ⊆ roots.image fun r₀ => (0, r₀) := by
        intro p hp
        have hmax := (Finset.mem_filter.mp hp).2
        obtain ⟨r₀, hr₀, hsub_r₀⟩ := hmax.1.2.1
        have hp0 : p.1 = 0 := by
          by_contra hne0
          have hpos : 0 < p.1 := Nat.pos_of_ne_zero hne0
          exact hmax.2 0 hpos r₀ hsub_r₀ ⟨Nat.zero_le _, ⟨r₀, hr₀, Set.Subset.rfl⟩, by simp⟩
        have hj : p.2 = r₀ := by
          have := dyad_sub_eq_anc hsub_r₀
          rw [hp0, Nat.sub_zero, pow_zero, Int.ediv_one] at this
          exact this.symm
        refine Finset.mem_image.mpr ⟨r₀, hr₀, Prod.ext hp0.symm hj.symm⟩
      calc ∑ p ∈ MaxSet 0, (2 : ℝ)⁻¹ ^ p.1
          ≤ ∑ _p ∈ MaxSet 0, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp0 : p.1 = 0 := by
                have := hsub0 hp
                rw [Finset.mem_image] at this
                obtain ⟨r₀, _, hr₀_eq⟩ := this
                rw [← hr₀_eq]
              rw [hp0, pow_zero]
        _ = ((MaxSet 0).card : ℝ) := by simp
        _ ≤ ((roots.image (fun r₀ => (0, r₀))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub0
        _ ≤ (roots.card : ℝ) * (1 / 2 : ℝ) ^ 0 := by
              have hc : (roots.image (fun r₀ => (0, r₀))).card ≤ roots.card := Finset.card_image_le
              have hc' : ((roots.image (fun r₀ => (0, r₀))).card : ℝ) ≤ (roots.card : ℝ) := by
                exact_mod_cast hc
              simpa using hc'
    | succ r' ih =>
      have hpart : ∀ p' ∈ MaxSet (r' + 1),
          ∃ p ∈ MaxSet r', dyad shift p'.1 p'.2 ⊆ dyad shift p.1 p.2 := hnest r'
      have hsum_split : ∑ p' ∈ MaxSet (r' + 1), (2 : ℝ)⁻¹ ^ p'.1 ≤
          ∑ p ∈ MaxSet r', ∑ p' ∈ (MaxSet (r' + 1)).filter (fun q => dyad shift q.1 q.2 ⊆ dyad shift p.1 p.2),
            (2 : ℝ)⁻¹ ^ p'.1 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p' hp' => ?_) fun _ _ _ => by positivity
          obtain ⟨p, hp, hsub⟩ := hpart p' hp'
          exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hp', hsub⟩⟩
        · intro p₁ hp₁ p₂ hp₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q hq1 hq2
          rw [Finset.mem_filter] at hq1 hq2
          have hne_emp : (dyad shift q.1 q.2).Nonempty :=
            ⟨shift + q.2 * (2 : ℝ)⁻¹ ^ q.1, le_rfl,
              by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ q.1 by positivity]⟩
          obtain ⟨x, hx⟩ := hne_emp
          exact Set.disjoint_left.mp (hdisj r' p₁ hp₁ p₂ hp₂ hne) (hq1.2 hx) (hq2.2 hx)
      have hstep : ∀ p ∈ MaxSet r',
          ∑ p' ∈ (MaxSet (r' + 1)).filter (fun q => dyad shift q.1 q.2 ⊆ dyad shift p.1 p.2),
            (2 : ℝ)⁻¹ ^ p'.1 ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p.1 := by
        intro p hp
        set children := (MaxSet (r' + 1)).filter (fun q => dyad shift q.1 q.2 ⊆ dyad shift p.1 p.2)
        have hmax := (Finset.mem_filter.mp hp).2
        have hcnt_upper : (cnt p.1 p.2 : ℝ) ≤ (r' : ℝ) * S + K' := by
          rcases eq_or_ne p.1 0 with hp0 | hp_ne0
          · have hsub_eq : F.filter (fun a => dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2) ⊆
                F.filter (fun a => dyad shift (idx a).1 (idx a).2 ⊆ dyad shift p.1 p.2) := by
              intro a ha
              rw [Finset.mem_filter] at ha ⊢
              refine ⟨ha.1, ?_⟩
              have hk0 := dyad_sub_level_le ha.2
              have hk_eq : (idx a).1 = 0 := by omega
              have hj_eq := dyad_sub_eq_anc ha.2
              rw [hp0, hk_eq, Nat.sub_zero, pow_zero, Int.ediv_one] at hj_eq
              rw [hp0, hk_eq, hj_eq]
            have hcard : (cnt p.1 p.2 : ℝ) * (2 : ℝ)⁻¹ ^ p.1 ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := by
              calc (cnt p.1 p.2 : ℝ) * (2 : ℝ)⁻¹ ^ p.1
                  = ∑ _a ∈ F.filter (fun a => dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2),
                      (2 : ℝ)⁻¹ ^ p.1 := by rw [Finset.sum_const, nsmul_eq_mul]
                _ = ∑ a ∈ F.filter (fun a => dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2),
                      (2 : ℝ)⁻¹ ^ (idx a).1 := by
                    refine Finset.sum_congr rfl fun a ha => ?_
                    have hk0 := dyad_sub_level_le (Finset.mem_filter.mp ha).2
                    have hk_eq : (idx a).1 = 0 := by omega
                    rw [hp0, hk_eq]
                _ ≤ ∑ a ∈ F.filter (fun a => dyad shift (idx a).1 (idx a).2 ⊆ dyad shift p.1 p.2),
                      (2 : ℝ)⁻¹ ^ (idx a).1 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_eq fun _ _ _ => by positivity
                _ ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := by
                    rw [Finset.sum_filter]
                    exact hpack p.1 p.2
            have hp_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p.1 := by positivity
            have hK_ge : (cnt p.1 p.2 : ℝ) ≤ K' := le_of_mul_le_mul_right hcard hp_pos
            linarith [show (0 : ℝ) ≤ (r' : ℝ) * S by positivity]
          · have hp_pos : 0 < p.1 := Nat.pos_of_ne_zero hp_ne0
            let k_par := p.1 - 1
            let j_par := p.2 / 2
            have hsub_par : dyad shift p.1 p.2 ⊆ dyad shift k_par j_par := by
              have hp_eq : p.1 = k_par + 1 := by omega
              rw [hp_eq]
              exact dyad_parent shift k_par p.2
            have hnot_good : ¬ Good r' k_par j_par :=
              hmax.2 k_par (by omega) j_par hsub_par
            have hpar_root : ∃ r₀ ∈ roots, dyad shift k_par j_par ⊆ dyad shift 0 r₀ := by
              obtain ⟨r₀, hr₀, hsub_r₀⟩ := hmax.1.2.1
              refine ⟨r₀, hr₀, ?_⟩
              have hj_anc := dyad_sub_eq_anc hsub_r₀
              have hdiv : j_par / 2 ^ (k_par - 0) = r₀ := by
                simp only [Nat.sub_zero] at hj_anc ⊢
                dsimp [j_par, k_par]
                rw [Int.ediv_ediv, if_neg (by omega), sub_zero, ← pow_succ']
                have hp_eq : p.1 - 1 + 1 = p.1 := by omega
                rw [hp_eq, hj_anc]
              have hanc := dyad_anc (shift := shift) (Nat.zero_le k_par) j_par
              rwa [hdiv] at hanc
            have hpar_cnt : cnt k_par j_par < r' * S := by
              by_contra hge
              push Not at hge
              exact hnot_good ⟨by omega, hpar_root, hge⟩
            let F_eq := F.filter fun a => (idx a).1 = p.1 ∧ (idx a).2 = p.2
            let F_par := F.filter fun a => dyad shift k_par j_par ⊆ dyad shift (idx a).1 (idx a).2
            have hsub_union : F.filter (fun a => dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2) ⊆
                F_par ∪ F_eq := by
              intro a ha
              rw [Finset.mem_filter] at ha
              have hk_le := dyad_sub_level_le ha.2
              rcases eq_or_lt_of_le hk_le with heq | hlt
              · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha.1, ⟨heq, ?_⟩⟩)
                have hj := dyad_sub_eq_anc ha.2
                rw [heq, Nat.sub_self, pow_zero, Int.ediv_one] at hj
                exact hj
              · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1, ?_⟩)
                have hle_par : (idx a).1 ≤ k_par := by omega
                have hne_pt : shift + p.2 * (2 : ℝ)⁻¹ ^ p.1 ∈ dyad shift p.1 p.2 := by
                  refine ⟨le_rfl, ?_⟩
                  have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p.1 := by positivity
                  linarith
                rcases dyad_dichotomy ⟨_, hsub_par (hne_pt), ha.2 hne_pt⟩ with h | h
                · exact h
                · have := dyad_sub_level_le h
                  have : (idx a).1 = k_par := by omega
                  have hj := dyad_sub_eq_anc h
                  rw [this, Nat.sub_self, pow_zero, Int.ediv_one] at hj
                  rw [this, hj]
            have hF_eq_card : (F_eq.card : ℝ) ≤ K' := by
              have hcard : (F_eq.card : ℝ) * (2 : ℝ)⁻¹ ^ p.1 ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := by
                calc (F_eq.card : ℝ) * (2 : ℝ)⁻¹ ^ p.1
                    = ∑ a ∈ F_eq, (2 : ℝ)⁻¹ ^ (idx a).1 := by
                        rw [← Finset.sum_congr rfl fun a ha => by
                          rw [(Finset.mem_filter.mp ha).2.1]]
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ a ∈ F, (if dyad shift (idx a).1 (idx a).2 ⊆ dyad shift p.1 p.2
                          then (2 : ℝ)⁻¹ ^ (idx a).1 else 0) := by
                        rw [← Finset.sum_filter]
                        refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => by positivity
                        rw [Finset.mem_filter] at ha ⊢
                        exact ⟨ha.1, by rw [ha.2.1, ha.2.2]⟩
                  _ ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := hpack p.1 p.2
              exact le_of_mul_le_mul_right hcard (by positivity)
            have hle_cards : (cnt p.1 p.2 : ℝ) ≤ (F_par.card : ℝ) + (F_eq.card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
            have hpar_le : (F_par.card : ℝ) ≤ (r' : ℝ) * S := by exact_mod_cast hpar_cnt.le
            linarith
        -- Now bound children inside p
        let F_in := F.filter fun a => dyad shift (idx a).1 (idx a).2 ⊆ dyad shift p.1 p.2
        have hchild_cnt : ∀ p' ∈ children, 2 * K' ≤
            ((F_in.filter fun a => dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2).card : ℝ) := by
          intro p' hp'
          rw [Finset.mem_filter] at hp'
          have hmax' := (Finset.mem_filter.mp hp'.1).2
          have hsub_pp' := hp'.2
          have hcnt_p' : ((r' + 1 : ℕ) * S : ℝ) ≤ (cnt p'.1 p'.2 : ℝ) := by
            exact_mod_cast hmax'.1.2.2
          have hsplit_a : F.filter (fun a => dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2) ⊆
              F.filter (fun a => dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2) ∪
              F_in.filter (fun a => dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2) := by
            intro a ha
            rw [Finset.mem_filter] at ha
            by_cases hpa : dyad shift p.1 p.2 ⊆ dyad shift (idx a).1 (idx a).2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha.1, hpa⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1, ?_⟩, ha.2⟩)
              have hne_pt : shift + p'.2 * (2 : ℝ)⁻¹ ^ p'.1 ∈ dyad shift p'.1 p'.2 := by
                refine ⟨le_rfl, ?_⟩
                have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p'.1 := by positivity
                linarith
              rcases dyad_dichotomy ⟨_, hsub_pp' hne_pt, ha.2 hne_pt⟩ with h | h
              · exact absurd h hpa
              · exact h
          have hcard_le : (cnt p'.1 p'.2 : ℝ) ≤ (cnt p.1 p.2 : ℝ) +
              ((F_in.filter fun a => dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsplit_a).trans (Finset.card_union_le _ _)
          have hS_ge : 2 * K' + K' ≤ (S : ℝ) := by
            dsimp [S]
            have h1 := Nat.le_ceil (2 * K')
            have h2 := Nat.le_ceil K'
            push_cast
            linarith
          have hmul_eq : ((r' + 1 : ℕ) * S : ℝ) = (r' : ℝ) * S + (S : ℝ) := by
            push_cast; ring
          linarith
        have hdouble : 2 * K' * ∑ p' ∈ children, (2 : ℝ)⁻¹ ^ p'.1 ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := by
          calc 2 * K' * ∑ p' ∈ children, (2 : ℝ)⁻¹ ^ p'.1
              = ∑ p' ∈ children, 2 * K' * (2 : ℝ)⁻¹ ^ p'.1 := by rw [Finset.mul_sum]
            _ ≤ ∑ p' ∈ children,
                  ((F_in.filter fun a => dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2).card : ℝ) *
                    (2 : ℝ)⁻¹ ^ p'.1 := by
                refine Finset.sum_le_sum fun p' hp' => ?_
                exact mul_le_mul_of_nonneg_right (hchild_cnt p' hp') (by positivity)
            _ = ∑ p' ∈ children, ∑ a ∈ F_in,
                  (if dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2 then (2 : ℝ)⁻¹ ^ p'.1 else 0) := by
                refine Finset.sum_congr rfl fun p' _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ = ∑ a ∈ F_in, ∑ p' ∈ children,
                  (if dyad shift p'.1 p'.2 ⊆ dyad shift (idx a).1 (idx a).2 then (2 : ℝ)⁻¹ ^ p'.1 else 0) :=
                Finset.sum_comm
            _ ≤ ∑ a ∈ F_in, (2 : ℝ)⁻¹ ^ (idx a).1 := by
                refine Finset.sum_le_sum fun a _ => ?_
                rw [← Finset.sum_filter]
                refine sum_disjoint_dyad_le _ (idx a).1 (idx a).2 (fun p₁ hp₁ p₂ hp₂ hne => ?_)
                  (fun p' hp' => (Finset.mem_filter.mp hp').2)
                rw [Finset.mem_filter] at hp₁ hp₂
                exact hdisj (r' + 1) p₁ (Finset.mem_filter.mp hp₁.1).1 p₂ (Finset.mem_filter.mp hp₂.1).1 hne
            _ ≤ K' * (2 : ℝ)⁻¹ ^ p.1 := by
                dsimp [F_in]
                rw [Finset.sum_filter]
                exact hpack p.1 p.2
        have : 2 * K' * ∑ p' ∈ children, (2 : ℝ)⁻¹ ^ p'.1 ≤ 2 * K' * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p.1) := by
          linarith
        exact le_of_mul_le_mul_left this (by linarith)
      calc ∑ p' ∈ MaxSet (r' + 1), (2 : ℝ)⁻¹ ^ p'.1
          ≤ ∑ p ∈ MaxSet r', ∑ p' ∈ (MaxSet (r' + 1)).filter
              (fun q => dyad shift q.1 q.2 ⊆ dyad shift p.1 p.2), (2 : ℝ)⁻¹ ^ p'.1 := hsum_split
        _ ≤ ∑ p ∈ MaxSet r', (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ p.1 :=
            Finset.sum_le_sum fun p hp => hstep p hp
        _ = (1 / 2 : ℝ) * ∑ p ∈ MaxSet r', (2 : ℝ)⁻¹ ^ p.1 := by rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * ((roots.card : ℝ) * (1 / 2 : ℝ) ^ r') :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (roots.card : ℝ) * (1 / 2 : ℝ) ^ (r' + 1) := by ring
  -- Finally bound the volume using MaxSet r
  have hsub_union : {x ∈ ⋃ r₀ ∈ roots, dyad shift 0 r₀ |
      r * S ≤ (F.filter fun a => x ∈ dyad shift (idx a).1 (idx a).2).card} ⊆
      ⋃ p ∈ MaxSet r, dyad shift p.1 p.2 := by
    intro x ⟨hx_root, hx_cnt⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact hcover r x hx_root hx_cnt
  calc volume {x ∈ ⋃ r₀ ∈ roots, dyad shift 0 r₀ |
        r * S ≤ (F.filter fun a => x ∈ dyad shift (idx a).1 (idx a).2).card}
      ≤ volume (⋃ p ∈ MaxSet r, dyad shift p.1 p.2) := measure_mono hsub_union
    _ = ∑ p ∈ MaxSet r, volume (dyad shift p.1 p.2) :=
        measure_biUnion_finset (fun p₁ hp₁ p₂ hp₂ hne => hdisj r p₁ hp₁ p₂ hp₂ hne)
          (fun _ _ => by simp only [dyad]; exact measurableSet_Ico)
    _ = ENNReal.ofReal (∑ p ∈ MaxSet r, (2 : ℝ)⁻¹ ^ p.1) := by
        simp only [dyad_volume]
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    _ ≤ ENNReal.ofReal ((roots.card : ℝ) * (1 / 2 : ℝ) ^ r) :=
        ENNReal.ofReal_le_ofReal (hsum_decay r)

private lemma ordConnected_Ico_sub_Icc {S : Set ℝ} (hord : S.OrdConnected)
    (hsub : S ⊆ Set.Icc (0 : ℝ) 1) (hpos : 0 < volume S) {a b : ℝ}
    (hIco : S ∩ Set.Ico 0 1 ⊆ Set.Ico a b) : S ⊆ Set.Icc a b := by
  obtain ⟨hIooSub, hsubIcc, hL_pos, _⟩ := ordConnected_bounds hord hsub hpos
  have ha_le : a ≤ sInf S := by
    by_contra hlt
    push Not at hlt
    let x := min ((sInf S + min a (sSup S)) / 2) (1 / 2)
    have hx_Ioo : (sInf S + min a (sSup S)) / 2 ∈ Set.Ioo (sInf S) (sSup S) := by
      have : sInf S < min a (sSup S) := lt_min hlt (by linarith)
      constructor <;> linarith [min_le_right a (sSup S)]
    have hx_S : (sInf S + min a (sSup S)) / 2 ∈ S := hIooSub hx_Ioo
    have hx_lt1 : (sInf S + min a (sSup S)) / 2 < 1 := by
      have hne : S.Nonempty := ⟨_, hx_S⟩
      have hle1 : sSup S ≤ 1 := csSup_le hne fun y hy => (hsub hy).2
      have : min a (sSup S) ≤ 1 := le_trans (min_le_right _ _) hle1
      have : sInf S < sSup S := by linarith
      linarith
    have hx_ge0 : 0 ≤ (sInf S + min a (sSup S)) / 2 := (hsub hx_S).1
    have hx_dyad := hIco ⟨hx_S, hx_ge0, hx_lt1⟩
    linarith [hx_dyad.1, min_le_left a (sSup S)]
  have hb_ge : sSup S ≤ b := by
    by_contra hlt
    push Not at hlt
    have : max b (sInf S) < sSup S := max_lt hlt (by linarith)
    let x := (max b (sInf S) + sSup S) / 2
    have hx_Ioo : x ∈ Set.Ioo (sInf S) (sSup S) := by
      dsimp [x]; constructor <;> linarith [le_max_right b (sInf S)]
    have hx_S : x ∈ S := hIooSub hx_Ioo
    have hx_ge0 : 0 ≤ x := (hsub hx_S).1
    have hx_lt1 : x < 1 := by
      have hne : S.Nonempty := ⟨x, hx_S⟩
      have hsup1 : sSup S ≤ 1 := csSup_le hne fun y hy => (hsub hy).2
      dsimp [x]; linarith
    have hx_dyad := hIco ⟨hx_S, hx_ge0, hx_lt1⟩
    dsimp [x] at hx_dyad
    linarith [hx_dyad.2, le_max_left b (sInf S), hlt]
  exact fun x hx => ⟨le_trans ha_le (hsubIcc hx).1, le_trans (hsubIcc hx).2 hb_ge⟩

end OMA.S_mo_355252.Proof

theorem OMA.solution : type_of% @OMA.S_mo_355252.main := by
  classical
  intro ι I hI hpack
  let overlapI : ℝ → ℝ≥0∞ := fun x => ∑' i : ι, if x ∈ I i then (1 : ℝ≥0∞) else 0
  change (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), overlapI x < ⊤) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      MemLp (fun x => (overlapI x).toReal) p (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ)))
  obtain ⟨K, hK_pos, hpack_bound⟩ := hpack
  have hsum_all : (∑' i : ι, volume (I i)) ≤ ENNReal.ofReal K := by
    have hp := hpack_bound 0 1 (by norm_num)
    have heq : (fun i => if I i ⊆ Set.Icc (0 : ℝ) 1 then volume (I i) else 0) =
        fun i => volume (I i) := by
      ext i; exact if_pos (hI i).2.1
    rw [heq] at hp
    simpa [mul_one] using hp
  have : Countable ι := Proof.countable_of_pos_tsum_lt_top (fun i => (hI i).2.2)
    (lt_of_le_of_lt hsum_all ENNReal.ofReal_lt_top)
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  have hoverlap_meas : Measurable overlapI := by
    dsimp [overlapI]
    refine Measurable.ennreal_tsum fun i => ?_
    exact Measurable.ite (hI_meas i) measurable_const measurable_const
  -- Big intervals: volume ≥ 1/3
  let bigSet : Set ι := {i : ι | ENNReal.ofReal (1 / 3) ≤ volume (I i)}
  have hbig_fin : bigSet.Finite := by
    by_contra hinf
    obtain ⟨M, hM⟩ := exists_nat_gt (3 * K)
    obtain ⟨s, hs⟩ := Set.Infinite.exists_subset_card_eq (show bigSet.Infinite from hinf) M
    have hsum_s : ENNReal.ofReal ((M : ℝ) * (1 / 3)) ≤ ∑ i ∈ s, volume (I i) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast, ← hs.2,
        ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => hs.1 hi
    have hle : ENNReal.ofReal ((M : ℝ) * (1 / 3)) ≤ ENNReal.ofReal K :=
      hsum_s.trans ((ENNReal.sum_le_tsum s).trans hsum_all)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hK_pos.le).mp hle
    linarith
  let bigF : Finset ι := hbig_fin.toFinset
  let B : ℕ := bigF.card
  -- Cover each small interval by dyad 0 or dyad (1/3)
  have hsmall_cov : ∀ i : ι, i ∉ bigF →
      (∃ (k : ℕ) (j : ℤ), I i ∩ Set.Ico 0 1 ⊆ Proof.dyad 0 k j ∧
        Proof.dyad 0 k j ⊆ Proof.dyad 0 0 0 ∧ (2 : ℝ)⁻¹ ^ k ≤ 6 * (volume (I i)).toReal) ∨
      (∃ (k : ℕ) (j : ℤ), I i ∩ Set.Ico 0 1 ⊆ Proof.dyad (1 / 3) k j ∧
        (Proof.dyad (1 / 3) k j ⊆ Proof.dyad (1 / 3) 0 (-1) ∨
          Proof.dyad (1 / 3) k j ⊆ Proof.dyad (1 / 3) 0 0) ∧
        (2 : ℝ)⁻¹ ^ k ≤ 6 * (volume (I i)).toReal) := by
    intro i hi
    have hlt : volume (I i) < ENNReal.ofReal (1 / 3) := by
      by_contra hge
      push Not at hge
      exact hi (hbig_fin.mem_toFinset.mpr hge)
    exact Proof.dyad_cover_0_1 (hI i).1 (hI i).2.1 (hI i).2.2 hlt
  let in0 : ι → Prop := fun i => ∃ hi : i ∉ bigF,
    ∃ (k : ℕ) (j : ℤ), I i ∩ Set.Ico 0 1 ⊆ Proof.dyad 0 k j ∧
      Proof.dyad 0 k j ⊆ Proof.dyad 0 0 0 ∧ (2 : ℝ)⁻¹ ^ k ≤ 6 * (volume (I i)).toReal
  let in1 : ι → Prop := fun i => i ∉ bigF ∧ ¬ in0 i
  let idx0 : ι → ℕ × ℤ := fun i =>
    if h : in0 i then (h.2.choose, h.2.choose_spec.choose) else (0, 0)
  let idx1 : ι → ℕ × ℤ := fun i =>
    if h : in1 i then
      let hcov := (hsmall_cov i h.1).resolve_left (fun hc => h.2 ⟨h.1, hc⟩)
      (hcov.choose, hcov.choose_spec.choose)
    else (0, 0)
  let K' : ℝ := 6 * K
  have hK' : 0 < K' := by positivity
  let S : ℕ := Nat.ceil (2 * K') + Nat.ceil K' + 2
  have hS_pos : 0 < S := by positivity
  -- Packing bound for any Finset in0 / in1
  have hpack_finset : ∀ (F : Finset ι) (r : ℕ),
      volume {x ∈ Set.Ico (0 : ℝ) 1 |
        B + 2 * (r * S) ≤ (F.filter fun i => x ∈ I i).card} ≤
        ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ r) := by
    intro F r
    let F0 := F.filter in0
    let F1 := F.filter in1
    have htail0 := Proof.dyadic_packing_tail ({0} : Finset ℤ) F0 idx0 K' hK'
      (fun a ha => by
        have ha0 : in0 a := (Finset.mem_filter.mp ha).2
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        dsimp [idx0]
        rw [dif_pos ha0]
        exact ha0.2.choose_spec.choose_spec.2.1)
      (fun k j => by
        let G0 := F0.filter fun a => Proof.dyad 0 (idx0 a).1 (idx0 a).2 ⊆ Proof.dyad 0 k j
        rw [← Finset.sum_filter]
        calc ∑ a ∈ G0, (2 : ℝ)⁻¹ ^ (idx0 a).1
            ≤ ∑ a ∈ G0, 6 * (volume (I a)).toReal := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha0 : in0 a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              dsimp [idx0]
              rw [dif_pos ha0]
              exact ha0.2.choose_spec.choose_spec.2.2
          _ = 6 * ∑ a ∈ G0, (volume (I a)).toReal := by rw [← Finset.mul_sum]
          _ ≤ 6 * (K * (2 : ℝ)⁻¹ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsub_G0 : ∀ a ∈ G0, I a ⊆ Set.Icc (0 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                  (0 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := fun a ha => by
                have ha_mem := Finset.mem_filter.mp ha
                have ha0 : in0 a := (Finset.mem_filter.mp ha_mem.1).2
                have hIa : I a ∩ Set.Ico 0 1 ⊆ Proof.dyad 0 (idx0 a).1 (idx0 a).2 := by
                  dsimp [idx0]; rw [dif_pos ha0]
                  exact ha0.2.choose_spec.choose_spec.1
                have hsub_dyad := hIa.trans ha_mem.2
                simp only [Proof.dyad] at hsub_dyad
                exact Proof.ordConnected_Ico_sub_Icc (hI a).1 (hI a).2.1 (hI a).2.2 hsub_dyad
              have hlt_ab : 0 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k < 0 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by
                have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
                linarith
              have hp := hpack_bound _ _ hlt_ab
              have hsum_le_tsum : ∑ a ∈ G0, volume (I a) ≤ ENNReal.ofReal (K * (2 : ℝ)⁻¹ ^ k) := by
                calc ∑ a ∈ G0, volume (I a)
                    = ∑ a ∈ G0, (if I a ⊆ Set.Icc (0 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                        (0 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) then volume (I a) else 0) := by
                      refine Finset.sum_congr rfl fun a ha => ?_
                      rw [if_pos (hsub_G0 a ha)]
                  _ ≤ ∑' a, (if I a ⊆ Set.Icc (0 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                        (0 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) then volume (I a) else 0) :=
                      ENNReal.sum_le_tsum G0
                  _ ≤ ENNReal.ofReal (K * ((0 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) -
                        (0 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k))) := hp
                  _ = ENNReal.ofReal (K * (2 : ℝ)⁻¹ ^ k) := by congr 2; ring
              have hsum_vol_eq : ∑ a ∈ G0, volume (I a) =
                  ENNReal.ofReal (∑ a ∈ G0, (volume (I a)).toReal) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
                refine Finset.sum_congr rfl fun a _ => ?_
                have hfin : volume (I a) < ⊤ :=
                  lt_of_le_of_lt (measure_mono (hI a).2.1)
                    (by change volume (Set.Icc (0 : ℝ) 1) < ⊤
                        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                exact (ENNReal.ofReal_toReal hfin.ne).symm
              rw [hsum_vol_eq] at hsum_le_tsum
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le_tsum
          _ = K' * (2 : ℝ)⁻¹ ^ k := by dsimp [K']; ring) r
    have htail1 := Proof.dyadic_packing_tail ({-1, 0} : Finset ℤ) F1 idx1 K' hK'
      (fun a ha => by
        have ha1 : in1 a := (Finset.mem_filter.mp ha).2
        let hcov := (hsmall_cov a ha1.1).resolve_left (fun hc => ha1.2 ⟨ha1.1, hc⟩)
        have hsub_or : Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2 ⊆ Proof.dyad (1 / 3) 0 (-1) ∨
            Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2 ⊆ Proof.dyad (1 / 3) 0 0 := by
          dsimp [idx1]; rw [dif_pos ha1]
          exact hcov.choose_spec.choose_spec.2.1
        rcases hsub_or with h | h
        · exact ⟨-1, by simp, h⟩
        · exact ⟨0, by simp, h⟩)
      (fun k j => by
        let G1 := F1.filter fun a =>
          Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2 ⊆ Proof.dyad (1 / 3) k j
        rw [← Finset.sum_filter]
        calc ∑ a ∈ G1, (2 : ℝ)⁻¹ ^ (idx1 a).1
            ≤ ∑ a ∈ G1, 6 * (volume (I a)).toReal := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : in1 a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              dsimp [idx1]; rw [dif_pos ha1]
              exact ((hsmall_cov a ha1.1).resolve_left
                (fun hc => ha1.2 ⟨ha1.1, hc⟩)).choose_spec.choose_spec.2.2
          _ = 6 * ∑ a ∈ G1, (volume (I a)).toReal := by rw [← Finset.mul_sum]
          _ ≤ 6 * (K * (2 : ℝ)⁻¹ ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsub_G1 : ∀ a ∈ G1, I a ⊆ Set.Icc (1 / 3 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                  (1 / 3 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := fun a ha => by
                have ha_mem := Finset.mem_filter.mp ha
                have ha1 : in1 a := (Finset.mem_filter.mp ha_mem.1).2
                have hIa : I a ∩ Set.Ico 0 1 ⊆ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2 := by
                  dsimp [idx1]; rw [dif_pos ha1]
                  exact ((hsmall_cov a ha1.1).resolve_left
                    (fun hc => ha1.2 ⟨ha1.1, hc⟩)).choose_spec.choose_spec.1
                have hsub_dyad := hIa.trans ha_mem.2
                simp only [Proof.dyad] at hsub_dyad
                exact Proof.ordConnected_Ico_sub_Icc (hI a).1 (hI a).2.1 (hI a).2.2 hsub_dyad
              have hlt_ab : 1 / 3 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k <
                  1 / 3 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by
                have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
                linarith
              have hp := hpack_bound _ _ hlt_ab
              have hsum_le_tsum : ∑ a ∈ G1, volume (I a) ≤ ENNReal.ofReal (K * (2 : ℝ)⁻¹ ^ k) := by
                calc ∑ a ∈ G1, volume (I a)
                    = ∑ a ∈ G1, (if I a ⊆ Set.Icc (1 / 3 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                        (1 / 3 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) then volume (I a) else 0) := by
                      refine Finset.sum_congr rfl fun a ha => ?_
                      rw [if_pos (hsub_G1 a ha)]
                  _ ≤ ∑' a, (if I a ⊆ Set.Icc (1 / 3 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k)
                        (1 / 3 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) then volume (I a) else 0) :=
                      ENNReal.sum_le_tsum G1
                  _ ≤ ENNReal.ofReal (K * ((1 / 3 + ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) -
                        (1 / 3 + (j : ℝ) * (2 : ℝ)⁻¹ ^ k))) := hp
                  _ = ENNReal.ofReal (K * (2 : ℝ)⁻¹ ^ k) := by congr 2; ring
              have hsum_vol_eq : ∑ a ∈ G1, volume (I a) =
                  ENNReal.ofReal (∑ a ∈ G1, (volume (I a)).toReal) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
                refine Finset.sum_congr rfl fun a _ => ?_
                have hfin : volume (I a) < ⊤ :=
                  lt_of_le_of_lt (measure_mono (hI a).2.1)
                    (by change volume (Set.Icc (0 : ℝ) 1) < ⊤
                        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
                exact (ENNReal.ofReal_toReal hfin.ne).symm
              rw [hsum_vol_eq] at hsum_le_tsum
              exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_le_tsum
          _ = K' * (2 : ℝ)⁻¹ ^ k := by dsimp [K']; ring) r
    have hroots0 : Set.Ico (0 : ℝ) 1 ⊆ ⋃ r₀ ∈ ({0} : Finset ℤ), Proof.dyad 0 0 r₀ := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left, Proof.dyad,
        Int.cast_zero, zero_mul, add_zero, pow_zero, zero_add, one_mul]
      exact hx
    have hroots1 : Set.Ico (0 : ℝ) 1 ⊆ ⋃ r₀ ∈ ({-1, 0} : Finset ℤ), Proof.dyad (1 / 3) 0 r₀ := by
      intro x ⟨hx0, hx1⟩
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
      by_cases hx_lt : x < 1 / 3
      · refine ⟨-1, Or.inl rfl, ?_⟩
        simp only [Proof.dyad, pow_zero, Int.cast_neg, Int.cast_one, mul_one]
        constructor <;> linarith
      · refine ⟨0, Or.inr rfl, ?_⟩
        simp only [Proof.dyad, pow_zero, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul]
        constructor <;> linarith
    have hsub_sets : {x ∈ Set.Ico (0 : ℝ) 1 |
        B + 2 * (r * S) ≤ (F.filter fun i => x ∈ I i).card} ⊆
        {x ∈ ⋃ r₀ ∈ ({0} : Finset ℤ), Proof.dyad 0 0 r₀ |
          r * S ≤ (F0.filter fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2).card} ∪
        {x ∈ ⋃ r₀ ∈ ({-1, 0} : Finset ℤ), Proof.dyad (1 / 3) 0 r₀ |
          r * S ≤ (F1.filter fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2).card} := by
      intro x ⟨hxIco, hx_card⟩
      have hle_sum : (F.filter fun i => x ∈ I i).card ≤ B +
          (F0.filter fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2).card +
          (F1.filter fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2).card := by
        have hsub_F : F.filter (fun i => x ∈ I i) ⊆
            bigF ∪ (F0.filter (fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2) ∪
              F1.filter (fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2)) := by
          intro a ha
          rw [Finset.mem_filter] at ha
          by_cases hab : a ∈ bigF
          · exact Finset.mem_union_left _ hab
          · refine Finset.mem_union_right _ ?_
            by_cases ha0 : in0 a
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1, ha0⟩, ?_⟩)
              dsimp [idx0]; rw [dif_pos ha0]
              exact ha0.2.choose_spec.choose_spec.1 ⟨ha.2, hxIco⟩
            · have ha1 : in1 a := ⟨hab, ha0⟩
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha.1, ha1⟩, ?_⟩)
              dsimp [idx1]; rw [dif_pos ha1]
              exact ((hsmall_cov a hab).resolve_left (fun hc => ha0 ⟨hab, hc⟩)).choose_spec.choose_spec.1
                ⟨ha.2, hxIco⟩
        calc (F.filter fun i => x ∈ I i).card
            ≤ (bigF ∪ (F0.filter (fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2) ∪
                F1.filter (fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2))).card :=
              Finset.card_le_card hsub_F
          _ ≤ B + (F0.filter (fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2) ∪
                F1.filter (fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2)).card :=
              Finset.card_union_le _ _
          _ ≤ B + ((F0.filter (fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2)).card +
                (F1.filter (fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2)).card) := by
              gcongr; exact Finset.card_union_le _ _
          _ = B + (F0.filter (fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2)).card +
                (F1.filter (fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2)).card := by ring
      by_cases h0 : r * S ≤ (F0.filter fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2).card
      · left; exact ⟨hroots0 hxIco, h0⟩
      · right; refine ⟨hroots1 hxIco, ?_⟩; omega
    calc volume {x ∈ Set.Ico (0 : ℝ) 1 |
          B + 2 * (r * S) ≤ (F.filter fun i => x ∈ I i).card}
        ≤ volume ({x ∈ ⋃ r₀ ∈ ({0} : Finset ℤ), Proof.dyad 0 0 r₀ |
            r * S ≤ (F0.filter fun a => x ∈ Proof.dyad 0 (idx0 a).1 (idx0 a).2).card} ∪
          {x ∈ ⋃ r₀ ∈ ({-1, 0} : Finset ℤ), Proof.dyad (1 / 3) 0 r₀ |
            r * S ≤ (F1.filter fun a => x ∈ Proof.dyad (1 / 3) (idx1 a).1 (idx1 a).2).card}) :=
          measure_mono hsub_sets
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((({0} : Finset ℤ).card : ℝ) * (1 / 2 : ℝ) ^ r) +
          ENNReal.ofReal ((({-1, 0} : Finset ℤ).card : ℝ) * (1 / 2 : ℝ) ^ r) := add_le_add htail0 htail1
      _ = ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ r) := by
          have hc0 : ({0} : Finset ℤ).card = 1 := by simp
          have hc1 : ({-1, 0} : Finset ℤ).card = 2 := by decide
          rw [hc0, hc1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; push_cast; ring
  -- Upgrade from Finset ι to overlapI
  have htail_r : ∀ r : ℕ,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} ≤
        ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ r) := by
    intro r
    have hsplit : {x ∈ Set.Icc (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} ⊆
        {x ∈ Set.Ico (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} ∪ {1} := by
      intro x ⟨hx_u, hx_ov⟩
      rcases eq_or_lt_of_le hx_u.2 with rfl | hx1
      · right; rfl
      · left; exact ⟨⟨hx_u.1, hx1⟩, hx_ov⟩
    have hvol_le : volume {x ∈ Set.Icc (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} ≤
        volume {x ∈ Set.Ico (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} := by
      calc volume {x ∈ Set.Icc (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x}
          ≤ volume ({x ∈ Set.Ico (0 : ℝ) 1 |
              ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} ∪ {1}) := measure_mono hsplit
        _ ≤ volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} + volume ({1} : Set ℝ) :=
            measure_union_le _ _
        _ = volume {x ∈ Set.Ico (0 : ℝ) 1 |
              ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} := by simp
    refine hvol_le.trans ?_
    by_cases hzero : B + 2 * (r * S) = 0
    · rw [hzero]
      have hsub : {x ∈ Set.Ico (0 : ℝ) 1 | ((0 : ℕ) : ℝ≥0∞) ≤ overlapI x} ⊆ Set.Ico 0 1 :=
        fun _ hx => hx.1
      have hr0 : r = 0 := by
        by_contra hr_ne
        have : 0 < 2 * (r * S) := by positivity
        omega
      rw [hr0]
      calc volume {x ∈ Set.Ico (0 : ℝ) 1 | ((0 : ℕ) : ℝ≥0∞) ≤ overlapI x}
          ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hsub
        _ = ENNReal.ofReal 1 := by rw [Real.volume_Ico]; norm_num
        _ ≤ ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ 0) := ENNReal.ofReal_le_ofReal (by norm_num)
    · have hpos_thr : 0 < B + 2 * (r * S) := Nat.pos_of_ne_zero hzero
      have : Encodable (Finset ι) := Encodable.ofCountable (Finset ι)
      let enum : ℕ → Finset ι := fun m => (Encodable.decode m).getD ∅
      let F_seq : ℕ → Finset ι := fun m => (Finset.range (m + 1)).biUnion enum
      have hF_mono : Monotone F_seq := fun m₁ m₂ hm =>
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (by omega))
      have hF_cov : ∀ F : Finset ι, ∃ m : ℕ, F ⊆ F_seq m := by
        intro F
        refine ⟨Encodable.encode F, ?_⟩
        have h1 : F ⊆ enum (Encodable.encode F) := by simp [enum, Encodable.encodek]
        exact h1.trans (Finset.subset_biUnion_of_mem enum
          (Finset.mem_range.mpr (Nat.lt_succ_self (Encodable.encode F))))
      have hUnion : {x ∈ Set.Ico (0 : ℝ) 1 |
          ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} =
          ⋃ m : ℕ, {x ∈ Set.Ico (0 : ℝ) 1 |
            B + 2 * (r * S) ≤ (F_seq m |>.filter fun i => x ∈ I i).card} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hx, hle⟩
          have hsup : ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤
              ⨆ F : Finset ι, ((F.filter fun i => x ∈ I i).card : ℝ≥0∞) := by
            refine hle.trans ?_
            dsimp [overlapI]
            rw [ENNReal.tsum_eq_iSup_sum]
            refine iSup_le fun F => ?_
            refine le_iSup_of_le F ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hexF : ∃ F : Finset ι, B + 2 * (r * S) ≤ (F.filter fun i => x ∈ I i).card := by
            by_contra hnone
            push Not at hnone
            have hle_pred : ∀ F : Finset ι,
                ((F.filter fun i => x ∈ I i).card : ℝ≥0∞) ≤ ((B + 2 * (r * S) - 1 : ℕ) : ℝ≥0∞) := by
              intro F
              exact_mod_cast Nat.le_sub_one_of_lt (hnone F)
            have hsup_le : (⨆ F : Finset ι, ((F.filter fun i => x ∈ I i).card : ℝ≥0∞)) ≤
                ((B + 2 * (r * S) - 1 : ℕ) : ℝ≥0∞) := iSup_le hle_pred
            have hlt : ((B + 2 * (r * S) - 1 : ℕ) : ℝ≥0∞) < ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) := by
              exact_mod_cast Nat.sub_lt hpos_thr zero_lt_one
            exact not_le_of_gt hlt (hsup.trans hsup_le)
          obtain ⟨F, hF⟩ := hexF
          obtain ⟨m, hm⟩ := hF_cov F
          exact ⟨m, hx, hF.trans (Finset.card_le_card (Finset.filter_subset_filter _ hm))⟩
        · rintro ⟨m, hx, hcard⟩
          refine ⟨hx, ?_⟩
          calc ((B + 2 * (r * S) : ℕ) : ℝ≥0∞)
              ≤ ((F_seq m |>.filter fun i => x ∈ I i).card : ℝ≥0∞) := by exact_mod_cast hcard
            _ = ∑ i ∈ F_seq m, if x ∈ I i then (1 : ℝ≥0∞) else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ overlapI x := ENNReal.sum_le_tsum (F_seq m)
      have hset_mono : Monotone fun m => {x ∈ Set.Ico (0 : ℝ) 1 |
          B + 2 * (r * S) ≤ (F_seq m |>.filter fun i => x ∈ I i).card} := by
        intro m₁ m₂ hm x ⟨hx, hcard⟩
        exact ⟨hx, hcard.trans (Finset.card_le_card (Finset.filter_subset_filter _ (hF_mono hm)))⟩
      rw [hUnion, hset_mono.measure_iUnion]
      exact iSup_le fun m => hpack_finset (F_seq m) r
  -- Exponential tail constants
  let c : ℝ := Real.log 2 / (2 * S)
  have hc_pos : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let C : ℝ := 3 * Real.exp (c * (B + 2 * S))
  have hC_pos : 0 < C := by positivity
  have hexp_tail : ∀ n : ℕ,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
    intro n
    let r : ℕ := (n - B) / (2 * S)
    have hn_le : (n : ℝ) ≤ (B : ℝ) + 2 * (S : ℝ) * ((r : ℝ) + 1) := by
      have h1 : n - B < 2 * S * (r + 1) := by
        have := Nat.lt_mul_div_succ (n - B) (show 0 < 2 * S by positivity)
        exact this
      have h2 : (n : ℝ) ≤ (B : ℝ) + (n - B : ℕ) := by
        have : n ≤ B + (n - B) := by omega
        exact_mod_cast this
      have h3 : ((n - B : ℕ) : ℝ) ≤ 2 * (S : ℝ) * ((r : ℝ) + 1) := by
        exact_mod_cast h1.le
      linarith
    by_cases hBn : B ≤ n
    · have hsub_n : {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} ⊆
          {x ∈ Set.Icc (0 : ℝ) 1 | ((B + 2 * (r * S) : ℕ) : ℝ≥0∞) ≤ overlapI x} := by
        intro x ⟨hx_u, hx_ov⟩
        refine ⟨hx_u, le_trans ?_ hx_ov⟩
        exact_mod_cast (calc B + 2 * (r * S)
            = B + r * (2 * S) := by ring
          _ ≤ B + (n - B) := Nat.add_le_add_left (Nat.div_mul_le_self (n - B) (2 * S)) B
          _ = n := Nat.add_sub_of_le hBn)
      have hvol_r := (measure_mono hsub_n).trans (htail_r r)
      refine hvol_r.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow_exp : (1 / 2 : ℝ) ^ r = Real.exp (-c * (2 * (S : ℝ) * (r : ℝ))) := by
        have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        rw [h12, ← Real.exp_nat_mul]
        congr 1
        dsimp [c]
        field_simp
      rw [hpow_exp]
      have hexp_le : Real.exp (-c * (2 * (S : ℝ) * (r : ℝ))) ≤
          Real.exp (c * ((B : ℝ) + 2 * (S : ℝ))) * Real.exp (-c * (n : ℝ)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [hc_pos]
      dsimp [C]
      nlinarith
    · have hn_lt : (n : ℝ) < B := by exact_mod_cast lt_of_not_ge hBn
      have hsub_u : {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} ⊆ Set.Icc (0 : ℝ) 1 :=
        fun _ hx => hx.1
      have hvol1 : volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} ≤ ENNReal.ofReal 1 := by
        calc volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x}
            ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono hsub_u
          _ = ENNReal.ofReal 1 := by rw [Real.volume_Icc]; norm_num
      refine hvol1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 1 ≤ Real.exp (c * ((B : ℝ) + 2 * (S : ℝ) - (n : ℝ))) := by
        rw [Real.one_le_exp_iff]
        have : 0 ≤ (B : ℝ) + 2 * (S : ℝ) - (n : ℝ) := by linarith [show (0 : ℝ) ≤ S by positivity]
        exact mul_nonneg hc_pos.le this
      have heq : C * Real.exp (-c * (n : ℝ)) = 3 * Real.exp (c * ((B : ℝ) + 2 * (S : ℝ) - (n : ℝ))) := by
        dsimp [C]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [heq]; linarith
  -- Part 1: almost everywhere finite
  have hae_fin : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), overlapI x < ⊤ := by
    rw [ae_iff]
    have hnull : {x | ¬ overlapI x < ⊤} ∩ Set.Icc (0 : ℝ) 1 ⊆
        ⋂ n : ℕ, {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} := by
      intro x ⟨hx_top, hx_u⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro n
      have : overlapI x = ⊤ := by
        by_contra hne
        exact hx_top (lt_top_iff_ne_top.mpr hne)
      rw [this]
      exact ⟨hx_u, le_top⟩
    rw [Measure.restrict_apply₀ (by
      have : {x | ¬ overlapI x < ⊤} = overlapI ⁻¹' {⊤} := by
        ext x; simp [lt_top_iff_ne_top]
      rw [this]
      exact (hoverlap_meas (measurableSet_singleton ⊤)).nullMeasurableSet)]
    have h0 : volume (⋂ n : ℕ, {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x}) = 0 := by
      refine le_antisymm ?_ bot_le
      have h_zero : Filter.Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => -c * (n : ℝ)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
      have h_zero_enn : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa using (ENNReal.tendsto_ofReal h_zero)
      exact le_of_tendsto_of_tendsto'
        (tendsto_const_nhds : Filter.Tendsto _ Filter.atTop (nhds (volume (⋂ n : ℕ,
          {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x}))))
        h_zero_enn fun n => (measure_mono (Set.iInter_subset _ n)).trans (hexp_tail n)
    exact measure_mono_null hnull h0
  -- Part 2: MemLp for all 1 ≤ p < ⊤
  have hmemLp : ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      MemLp (fun x => (overlapI x).toReal) p (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro p hp1 hp_top
    have haesm : AEStronglyMeasurable (fun x => (overlapI x).toReal)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (ENNReal.measurable_toReal.comp hoverlap_meas).aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    have hp0 : p ≠ 0 := by
      intro hpz; rw [hpz] at hp1; norm_num at hp1
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top.ne]
    let q : ℝ := p.toReal
    have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hp_top.ne
    have hsplit_sum : ∫⁻ x in Set.Icc (0 : ℝ) 1, (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q ∂volume ≤
        ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ q * (C * Real.exp (-c * (n : ℝ)))) := by
      let A : ℕ → Set ℝ := fun n =>
        {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x ∧ overlapI x < (n + 1 : ℕ)}
      have hA_meas : ∀ n, MeasurableSet (A n) := fun n => by
        dsimp only [A]
        exact measurableSet_Icc.inter
          ((hoverlap_meas measurableSet_Ici).inter (hoverlap_meas measurableSet_Iio))
      have hcov_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ ⋃ n : ℕ, A n := by
        filter_upwards [hae_fin, ae_restrict_mem measurableSet_Icc] with x hx_fin hx_u
        simp only [Set.mem_iUnion, A, Set.mem_setOf_eq]
        obtain ⟨N, hN⟩ := exists_nat_gt (overlapI x).toReal
        have hex : ∃ n : ℕ, overlapI x < ((n + 1 : ℕ) : ℝ≥0∞) := by
          refine ⟨N, ?_⟩
          rw [← ENNReal.ofReal_toReal hx_fin.ne, ← ENNReal.ofReal_natCast (N + 1)]
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
          push_cast; linarith
        let n₀ := Nat.find hex
        refine ⟨n₀, hx_u, ?_, Nat.find_spec hex⟩
        rcases eq_or_ne n₀ 0 with h0 | hne0
        · simp [h0]
        · by_contra hlt
          push Not at hlt
          have : n₀ ≤ n₀ - 1 := Nat.find_min' hex (by
            have heq : ((n₀ - 1 + 1 : ℕ) : ℝ≥0∞) = (n₀ : ℝ≥0∞) := by
              congr 1; omega
            rw [heq]; exact hlt)
          omega
      have h1 : ∫⁻ x in Set.Icc (0 : ℝ) 1, (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q ∂volume =
          ∫⁻ x in ⋃ n : ℕ, A n, (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q ∂volume := by
        rw [← lintegral_indicator measurableSet_Icc]
        have hAE_eq : (fun x => Set.indicator (Set.Icc (0 : ℝ) 1)
            (fun x => (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q) x) =ᵐ[volume]
            Set.indicator (⋃ n : ℕ, A n) (fun x => (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q) := by
          have hsub_u : ⋃ n : ℕ, A n ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion_subset fun n _ hx => hx.1
          filter_upwards [ae_imp_of_ae_restrict hcov_ae] with x hx
          by_cases hxu : x ∈ Set.Icc (0 : ℝ) 1
          · have hxU := hx hxu
            simp [Set.indicator_of_mem hxu, Set.indicator_of_mem hxU]
          · have hxnU : x ∉ ⋃ n : ℕ, A n := fun h => hxu (hsub_u h)
            simp [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hxnU]
        rw [lintegral_congr_ae hAE_eq, lintegral_indicator (MeasurableSet.iUnion hA_meas)]
      rw [h1]
      have hdisj_A : Pairwise fun m n => Disjoint (A m) (A n) := by
        intro m n hmn
        rw [Set.disjoint_left]
        intro x hxm hxn
        rcases lt_or_gt_of_ne hmn with h | h
        · have hle : ((m + 1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast h
          exact not_le_of_gt hxm.2.2 (hle.trans hxn.2.1)
        · have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast h
          exact not_le_of_gt hxn.2.2 (hle.trans hxm.2.1)
      rw [lintegral_iUnion hA_meas hdisj_A]
      refine ENNReal.tsum_le_tsum fun n => ?_
      have hbd_An : ∀ x ∈ A n, (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q ≤
          ENNReal.ofReal (((n : ℝ) + 1) ^ q) := by
        intro x hx
        have htoReal : (overlapI x).toReal ≤ (n : ℝ) + 1 := by
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) (by
            simpa [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one] using hx.2.2.le)
        have henorm : (‖(overlapI x).toReal‖₊ : ℝ≥0∞) = ENNReal.ofReal (overlapI x).toReal := by
          change ‖(overlapI x).toReal‖ₑ = ENNReal.ofReal (overlapI x).toReal
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        rw [henorm, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal hq_pos.le)
      calc ∫⁻ x in A n, (‖(overlapI x).toReal‖₊ : ℝ≥0∞) ^ q ∂volume
          ≤ ∫⁻ _x in A n, ENNReal.ofReal (((n : ℝ) + 1) ^ q) ∂volume :=
            setLIntegral_mono' (hA_meas n) hbd_An
        _ = ENNReal.ofReal (((n : ℝ) + 1) ^ q) * volume (A n) := by simp
        _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ q) *
              volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ overlapI x} := by
            gcongr; exact fun _ hx => ⟨hx.1, hx.2.1⟩
        _ ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ q) * ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hexp_tail n) bot_le
        _ = ENNReal.ofReal (((n : ℝ) + 1) ^ q * (C * Real.exp (-c * (n : ℝ)))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    refine lt_of_le_of_lt hsplit_sum ?_
    let m : ℕ := max (Nat.ceil q) 1
    have hm_ge : q ≤ (m : ℝ) := le_trans (Nat.le_ceil q) (by exact_mod_cast le_max_left (Nat.ceil q) 1)
    have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let α : ℝ := c / (2 * (m : ℝ))
    have hα_pos : 0 < α := by positivity
    let C_tot : ℝ := α⁻¹ ^ m * C * Real.exp (c / 2)
    have hC_tot_nn : 0 ≤ C_tot := by positivity
    let r_geo : ℝ := Real.exp (-c / 2)
    have hr_geo_nn : 0 ≤ r_geo := (Real.exp_pos _).le
    have hr_geo_lt1 : r_geo < 1 := by
      dsimp [r_geo]; rw [Real.exp_lt_one_iff]; linarith
    have hterm_le : ∀ n : ℕ,
        ENNReal.ofReal (((n : ℝ) + 1) ^ q * (C * Real.exp (-c * (n : ℝ)))) ≤
          ENNReal.ofReal C_tot * (ENNReal.ofReal r_geo) ^ n := by
      intro n
      rw [← ENNReal.ofReal_pow hr_geo_nn, ← ENNReal.ofReal_mul hC_tot_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow_le : ((n : ℝ) + 1) ^ q ≤ ((n : ℝ) + 1) ^ m := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge
      have hlin_exp : α * ((n : ℝ) + 1) ≤ Real.exp (α * ((n : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (α * ((n : ℝ) + 1))]
      have hpow_exp : (α * ((n : ℝ) + 1)) ^ m ≤ Real.exp ((c / 2) * ((n : ℝ) + 1)) := by
        calc (α * ((n : ℝ) + 1)) ^ m
            ≤ (Real.exp (α * ((n : ℝ) + 1))) ^ m :=
              pow_le_pow_left₀ (by positivity) hlin_exp m
          _ = Real.exp ((m : ℝ) * (α * ((n : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp ((c / 2) * ((n : ℝ) + 1)) := by
              congr 1; dsimp [α]; field_simp
      have hn1_le : ((n : ℝ) + 1) ^ m ≤ α⁻¹ ^ m * Real.exp ((c / 2) * ((n : ℝ) + 1)) := by
        calc ((n : ℝ) + 1) ^ m = α⁻¹ ^ m * (α * ((n : ℝ) + 1)) ^ m := by
              rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul]
          _ ≤ α⁻¹ ^ m * Real.exp ((c / 2) * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      have hexp_prod : Real.exp ((c / 2) * ((n : ℝ) + 1)) * Real.exp (-c * (n : ℝ)) =
          Real.exp (c / 2) * r_geo ^ n := by
        have hrn : r_geo ^ n = Real.exp ((-c / 2) * (n : ℝ)) := by
          dsimp [r_geo]; rw [← Real.exp_nat_mul]; ring_nf
        rw [hrn, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc ((n : ℝ) + 1) ^ q * (C * Real.exp (-c * (n : ℝ)))
          ≤ ((n : ℝ) + 1) ^ m * (C * Real.exp (-c * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ (α⁻¹ ^ m * Real.exp ((c / 2) * ((n : ℝ) + 1))) * (C * Real.exp (-c * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hn1_le (by positivity)
        _ = α⁻¹ ^ m * C * (Real.exp ((c / 2) * ((n : ℝ) + 1)) * Real.exp (-c * (n : ℝ))) := by ring
        _ = C_tot * r_geo ^ n := by rw [hexp_prod]; dsimp [C_tot]; ring
    calc ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ q * (C * Real.exp (-c * (n : ℝ))))
        ≤ ∑' n : ℕ, ENNReal.ofReal C_tot * (ENNReal.ofReal r_geo) ^ n := ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal C_tot * ∑' n : ℕ, (ENNReal.ofReal r_geo) ^ n := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_tot * (1 - ENNReal.ofReal r_geo)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          rw [ENNReal.inv_lt_top]
          refine tsub_pos_of_lt ?_
          simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_geo_lt1
  exact ⟨hae_fin, hmemLp, c, C, hc_pos, hC_pos, hexp_tail⟩
