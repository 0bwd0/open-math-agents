import OMAStatements.S_mo_473489
import Mathlib

namespace OMA.S_mo_473489

open Filter MeasureTheory
open scoped ENNReal Topology

private noncomputable def seqX (n : ℕ) : ℝ := (2 : ℝ) ^ (3 ^ n)

private lemma seqX_ge_two (n : ℕ) : (2 : ℝ) ≤ seqX n := by
  unfold seqX
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
  calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
    _ ≤ (2 : ℝ) ^ (3 ^ n) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) h1

private lemma seqX_pos (n : ℕ) : 0 < seqX n := by
  linarith [seqX_ge_two n]

private lemma seqX_succ (n : ℕ) : seqX (n + 1) = (seqX n) ^ 3 := by
  unfold seqX
  rw [pow_succ, pow_mul]

private lemma seqX_ge_nat (n : ℕ) : (n : ℝ) ≤ seqX n := by
  unfold seqX
  have h1 : n ≤ 3 ^ n := le_trans (by omega : n ≤ 3 * n) (by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      rw [pow_succ]
      omega)
  have h2 : 3 ^ n ≤ 2 ^ (3 ^ n) := le_of_lt (Nat.lt_two_pow_self)
  exact_mod_cast le_trans h1 h2

private lemma two_mul_gap_ge (n : ℕ) : (seqX n) ^ 3 ≤ 2 * (seqX (n + 1) - seqX n) := by
  rw [seqX_succ]
  have h := seqX_ge_two n
  have h2 : (4 : ℝ) ≤ (seqX n) ^ 2 := by nlinarith
  have h3 : 2 * seqX n ≤ (seqX n) ^ 3 := by
    calc 2 * seqX n ≤ 4 * seqX n := by linarith
      _ ≤ (seqX n) ^ 2 * seqX n := by nlinarith
      _ = (seqX n) ^ 3 := by ring
  linarith

private lemma gap_pos (n : ℕ) : 0 < seqX (n + 1) - seqX n := by
  have h1 := two_mul_gap_ge n
  have h2 : 0 < (seqX n) ^ 3 := pow_pos (seqX_pos n) 3
  linarith

private lemma seqX_strictMono : StrictMono seqX := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  linarith [gap_pos n]

private lemma gap_mono : Monotone (fun n => seqX (n + 1) - seqX n) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h1 := two_mul_gap_ge (n + 1)
  have h2 := seqX_ge_two (n + 1)
  have h3 := seqX_pos n
  have h4 : 2 * seqX (n + 1) ≤ (seqX (n + 1)) ^ 3 := by
    have hsq : (4 : ℝ) ≤ (seqX (n + 1)) ^ 2 := by nlinarith
    calc 2 * seqX (n + 1) ≤ 4 * seqX (n + 1) := by linarith
      _ ≤ (seqX (n + 1)) ^ 2 * seqX (n + 1) := by nlinarith
      _ = (seqX (n + 1)) ^ 3 := by ring
  linarith

private lemma exists_lt_seqX (t : ℝ) : ∃ n : ℕ, t < seqX n := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ⟨n, lt_of_lt_of_le hn (seqX_ge_nat n)⟩

private noncomputable def idx' (t : ℝ) : ℕ := Nat.find (exists_lt_seqX t)

private lemma lt_seqX_idx' (t : ℝ) : t < seqX (idx' t) :=
  Nat.find_spec (exists_lt_seqX t)

private lemma idx'_mono : Monotone idx' := by
  intro s t hst
  exact Nat.find_min' (exists_lt_seqX s) (lt_of_le_of_lt hst (lt_seqX_idx' t))

private lemma idx'_eq_succ {n : ℕ} {t : ℝ} (h1 : seqX n ≤ t) (h2 : t < seqX (n + 1)) :
    idx' t = n + 1 := by
  have hle : idx' t ≤ n + 1 := Nat.find_min' (exists_lt_seqX t) h2
  have hgt : ¬ idx' t ≤ n := by
    intro h
    have hlt := lt_seqX_idx' t
    have hle' : seqX (idx' t) ≤ seqX n := seqX_strictMono.monotone h
    linarith
  omega

private noncomputable def val : ℕ → ℝ
  | 0 => 1
  | n + 1 => (seqX (n + 1) - seqX n)⁻¹

private lemma val_pos (k : ℕ) : 0 < val k := by
  cases k with
  | zero => simp [val]
  | succ n => exact inv_pos.mpr (gap_pos n)

private lemma val_anti : Antitone val := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases n with
  | zero =>
    simp only [val, seqX]
    norm_num
  | succ k =>
    simp only [val]
    exact inv_anti₀ (gap_pos k) (gap_mono (Nat.le_succ k))

private noncomputable def fStep (t : ℝ) : ℝ := val (idx' t)

private lemma fStep_pos (t : ℝ) : 0 < fStep t := val_pos (idx' t)

private lemma fStep_anti : Antitone fStep := val_anti.comp_monotone idx'_mono

private lemma fStep_eq_on_Ico (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (seqX n) (seqX (n + 1))) :
    fStep t = (seqX (n + 1) - seqX n)⁻¹ := by
  simp only [fStep, idx'_eq_succ ht.1 ht.2, val]

private lemma fStep_lintegral_top :
    (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t)) = ⊤ := by
  rw [eq_top_iff]
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t) := by
    intro N
    have hsub : (⋃ n ∈ Finset.range N, Set.Ico (seqX n) (seqX (n + 1))) ⊆ Set.Ici (0 : ℝ) := by
      intro t ht
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at ht
      obtain ⟨n, -, h1, -⟩ := ht
      exact le_trans (le_of_lt (seqX_pos n)) h1
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun n => Set.Ico (seqX n) (seqX (n + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro t hi hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have : seqX (i + 1) ≤ seqX j := seqX_strictMono.monotone (Nat.succ_le_of_lt hlt)
        linarith [hi.2, hj.1]
      · have : seqX (j + 1) ≤ seqX i := seqX_strictMono.monotone (Nat.succ_le_of_lt hlt)
        linarith [hi.1, hj.2]
    have hmeas : ∀ n ∈ Finset.range N, MeasurableSet (Set.Ico (seqX n) (seqX (n + 1))) :=
      fun _ _ => measurableSet_Ico
    calc (N : ℝ≥0∞)
        = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ = ∑ n ∈ Finset.range N, ∫⁻ t in Set.Ico (seqX n) (seqX (n + 1)), ENNReal.ofReal (fStep t) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hcongr : ∫⁻ t in Set.Ico (seqX n) (seqX (n + 1)), ENNReal.ofReal (fStep t) =
              ∫⁻ _t in Set.Ico (seqX n) (seqX (n + 1)), ENNReal.ofReal ((seqX (n + 1) - seqX n)⁻¹) := by
            refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
            rw [fStep_eq_on_Ico n ht]
          rw [hcongr, setLIntegral_const, Real.volume_Ico]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (gap_pos n)))]
          rw [inv_mul_cancel₀ (gap_pos n).ne', ENNReal.ofReal_one]
      _ = ∫⁻ t in (⋃ n ∈ Finset.range N, Set.Ico (seqX n) (seqX (n + 1))), ENNReal.ofReal (fStep t) := by
          rw [lintegral_biUnion_finset hdisj (fun n hn => hmeas n hn)]
      _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t) :=
          lintegral_mono_set hsub
  by_contra hne
  have hlt : ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t) < ⊤ :=
    lt_top_iff_ne_top.mpr (fun h => hne (le_of_eq h.symm))
  obtain ⟨N, hN'⟩ := exists_nat_gt (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t)).toReal
  have hle := hN N
  have hle' : (N : ℝ) ≤ (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (fStep t)).toReal := by
    have := ENNReal.toReal_mono hlt.ne hle
    simpa using this
  linarith

theorem w_main :
    ¬ (∀ f : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → 0 < f t) →
      AntitoneOn f (Set.Ici 0) →
      (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t)) = ⊤ →
      ∃ h : ℝ → ℝ,
        (∀ t : ℝ, 0 ≤ t → 0 < h t) ∧
        AntitoneOn h (Set.Ici 0) ∧ ContinuousOn h (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → h t ≤ f t) ∧
        (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (h t)) = ⊤ ∧
        ∀ a : ℝ, 0 < a →
          Tendsto (fun t : ℝ => h (a * t) / h t) atTop (𝓝 (a⁻¹))) := by
  intro H
  obtain ⟨h, hh_pos, hh_anti, -, hh_le, -, hh_rv⟩ :=
    H fStep (fun t _ => fStep_pos t) (fStep_anti.antitoneOn _) fStep_lintegral_top
  have h2 := hh_rv 2 (by norm_num)
  have hev : ∀ᶠ t : ℝ in atTop, (1 / 4 : ℝ) < h (2 * t) / h t :=
    h2.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < (2 : ℝ)⁻¹))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T0, hT0⟩ := hev
  set T : ℝ := max T0 1 with hT_def
  have hT_ge_one : 1 ≤ T := le_max_right T0 1
  have hT_ge_T0 : T0 ≤ T := le_max_left T0 1
  have hT_pos : 0 < T := by linarith
  have h_dyadic : ∀ m : ℕ, (1 / 4 : ℝ) ^ m * h T ≤ h ((2 : ℝ) ^ m * T) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hkT : T ≤ (2 : ℝ) ^ k * T := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
      have hratio := hT0 ((2 : ℝ) ^ k * T) (le_trans hT_ge_T0 hkT)
      have hpos : 0 < h ((2 : ℝ) ^ k * T) := hh_pos _ (by positivity)
      have hmul : (1 / 4 : ℝ) * h ((2 : ℝ) ^ k * T) ≤ h (2 * ((2 : ℝ) ^ k * T)) := by
        have := (lt_div_iff₀ hpos).mp hratio
        linarith
      have hpow_eq : (2 : ℝ) ^ (k + 1) * T = 2 * ((2 : ℝ) ^ k * T) := by rw [pow_succ]; ring
      rw [hpow_eq, pow_succ]
      nlinarith
  have hhT_pos : 0 < h T := hh_pos T (le_of_lt hT_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / h T)
  have hxN_pos : 0 < seqX N := seqX_pos N
  have hle_T : seqX N ≤ (2 : ℝ) ^ (3 ^ N) * T := by
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 ^ N) := hxN_pos
    unfold seqX
    nlinarith
  have h_lower : (1 / 4 : ℝ) ^ (3 ^ N) * h T ≤ h (seqX N) := by
    calc (1 / 4 : ℝ) ^ (3 ^ N) * h T
        ≤ h ((2 : ℝ) ^ (3 ^ N) * T) := h_dyadic (3 ^ N)
      _ ≤ h (seqX N) := hh_anti (Set.mem_Ici.mpr (le_of_lt hxN_pos))
          (Set.mem_Ici.mpr (by positivity)) hle_T
  have h_upper : h (seqX N) ≤ (seqX (N + 1) - seqX N)⁻¹ := by
    have h1 := hh_le (seqX N) (le_of_lt hxN_pos)
    have h2 := fStep_eq_on_Ico N ⟨le_rfl, seqX_strictMono (Nat.lt_succ_self N)⟩
    linarith
  have h_comb : (1 / 4 : ℝ) ^ (3 ^ N) * h T ≤ (seqX (N + 1) - seqX N)⁻¹ :=
    le_trans h_lower h_upper
  have h4eq : (1 / 4 : ℝ) ^ (3 ^ N) = ((seqX N) ^ 2)⁻¹ := by
    unfold seqX
    rw [one_div, inv_pow, ← pow_mul, mul_comm (3 ^ N) 2, pow_mul]
    norm_num
  rw [h4eq] at h_comb
  have hmul1 : (seqX (N + 1) - seqX N) * h T ≤ (seqX N) ^ 2 := by
    have hgp := gap_pos N
    have hsq : 0 < (seqX N) ^ 2 := sq_pos_of_pos hxN_pos
    have h1 : ((seqX N) ^ 2)⁻¹ * h T * (seqX (N + 1) - seqX N) ≤
        (seqX (N + 1) - seqX N)⁻¹ * (seqX (N + 1) - seqX N) :=
      mul_le_mul_of_nonneg_right h_comb hgp.le
    rw [inv_mul_cancel₀ hgp.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hsq.le
    have h3 : (seqX N) ^ 2 * (((seqX N) ^ 2)⁻¹ * h T * (seqX (N + 1) - seqX N)) =
        (seqX (N + 1) - seqX N) * h T := by
      field_simp
    linarith
  have hgap := two_mul_gap_ge N
  have hbound : (seqX N) ^ 3 * h T ≤ 2 * (seqX N) ^ 2 := by nlinarith
  have hsq : 0 < (seqX N) ^ 2 := sq_pos_of_pos hxN_pos
  have hfinal : seqX N * h T ≤ 2 := by
    have hrew : (seqX N) ^ 2 * (seqX N * h T) ≤ (seqX N) ^ 2 * 2 := by
      calc (seqX N) ^ 2 * (seqX N * h T) = (seqX N) ^ 3 * h T := by ring
        _ ≤ 2 * (seqX N) ^ 2 := hbound
        _ = (seqX N) ^ 2 * 2 := by ring
    exact (mul_le_mul_iff_right₀ hsq).mp hrew
  have hcontra : 2 < seqX N * h T := by
    have h1 : (N : ℝ) ≤ seqX N := seqX_ge_nat N
    have h2 : 2 / h T < seqX N := lt_of_lt_of_le hN h1
    exact (div_lt_iff₀ hhT_pos).mp h2
  linarith

end OMA.S_mo_473489

theorem OMA.solution : type_of% @OMA.S_mo_473489.main := OMA.S_mo_473489.w_main
