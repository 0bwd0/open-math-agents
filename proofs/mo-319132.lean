import OMAStatements.S_mo_319132
import Mathlib

open OMA.S_mo_319132
open MeasureTheory
open scoped ENNReal

private noncomputable abbrev stepMeas : Measure Bool :=
  (PMF.uniformOfFintype Bool).toMeasure

private def consStep (p : Bool × (ℕ → Bool)) : ℕ → Bool
  | 0 => p.1
  | n + 1 => p.2 n

private lemma measurable_consStep : Measurable consStep := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma stepMeas_singleton (b : Bool) : stepMeas {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

private lemma isProb_walkMeasure : IsProbabilityMeasure walkMeasure := by
  unfold walkMeasure
  infer_instance

private lemma walkMeasure_eq_map_consStep :
    (stepMeas.prod walkMeasure).map consStep = walkMeasure := by
  unfold walkMeasure
  refine Measure.eq_infinitePi (fun _ : ℕ => stepMeas) fun s t ht => ?_
  rw [Measure.map_apply measurable_consStep (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s' : Finset ℕ := s.preimage (fun k => k + 1) (fun _ _ _ _ h => Nat.succ.inj h)
  have hmem_s' : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k => Finset.mem_preimage
  have hpre : consStep ⁻¹' (Set.pi (s : Set ℕ) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (s' : Set ℕ) (fun k => t (k + 1)) := by
    ext ⟨b, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hmem_s']
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ n hn
      cases n with
      | zero =>
        simp only [if_pos hn] at h0
        exact h0
      | succ k => exact h1 k hn
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi (fun _ : ℕ => stepMeas) (fun k _ => ht (k + 1))]
  have hprod : ∏ k ∈ s', stepMeas (t (k + 1)) = ∏ i ∈ s.erase 0, stepMeas (t i) := by
    refine Finset.prod_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, (hmem_s' k).mp hk⟩
    · intro a _ b _ h
      exact Nat.succ.inj h
    · intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
      cases i with
      | zero => exact absurd rfl hi0
      | succ k => exact ⟨k, (hmem_s' k).mpr his, rfl⟩
    · intro k _
      rfl
  rw [hprod]
  by_cases h0 : 0 ∈ s
  · rw [if_pos h0, Finset.mul_prod_erase s (fun i => stepMeas (t i)) h0]
  · rw [if_neg h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private lemma walkMeasure_one_step {S : Set (ℕ → Bool)} (hS : MeasurableSet S) :
    walkMeasure S =
      (2 : ℝ≥0∞)⁻¹ * walkMeasure {ω | consStep (true, ω) ∈ S} +
      (2 : ℝ≥0∞)⁻¹ * walkMeasure {ω | consStep (false, ω) ∈ S} := by
  have : IsProbabilityMeasure walkMeasure := isProb_walkMeasure
  have h1 : walkMeasure S = (stepMeas.prod walkMeasure) (consStep ⁻¹' S) := by
    conv_lhs => rw [← walkMeasure_eq_map_consStep]
    rw [Measure.map_apply measurable_consStep hS]
  rw [h1, Measure.prod_apply (measurable_consStep hS), lintegral_fintype]
  simp only [Fintype.sum_bool, stepMeas_singleton, mul_comm _ (2 : ℝ≥0∞)⁻¹]
  rfl

private lemma walkMeasure_toReal_one_step {S : Set (ℕ → Bool)} (hS : MeasurableSet S) :
    (walkMeasure S).toReal =
      ((walkMeasure {ω | consStep (true, ω) ∈ S}).toReal +
       (walkMeasure {ω | consStep (false, ω) ∈ S}).toReal) / 2 := by
  have : IsProbabilityMeasure walkMeasure := isProb_walkMeasure
  rw [walkMeasure_one_step hS]
  have hne1 : walkMeasure {ω | consStep (true, ω) ∈ S} ≠ ⊤ := measure_ne_top _ _
  have hne2 : walkMeasure {ω | consStep (false, ω) ∈ S} ≠ ⊤ := measure_ne_top _ _
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2 hne1) (ENNReal.mul_ne_top h2 hne2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma walk_zero (ω : ℕ → Bool) : walk ω 0 = 0 := by
  simp [walk]

private lemma walk_consStep_succ (b : Bool) (ω : ℕ → Bool) (n : ℕ) :
    walk (consStep (b, ω)) (n + 1) = (if b then (1 : ℤ) else -1) + walk ω n := by
  unfold walk
  rw [Finset.sum_range_succ']
  simp only [consStep]
  exact add_comm _ _

private lemma measurable_walk (n : ℕ) : Measurable (fun ω => walk ω n) := by
  unfold walk
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_of_countable (fun b : Bool => if b then (1 : ℤ) else -1)).comp
    (measurable_pi_apply i)

private lemma hitTime_zero (ω : ℕ → Bool) : hitTime ω 0 = 0 := by
  unfold hitTime
  apply le_antisymm
  · exact sInf_le ⟨0, rfl, walk_zero ω⟩
  · exact bot_le

private lemma hitTime_pos_of_ne_zero (ω : ℕ → Bool) {k : ℤ} (hk : k ≠ 0) :
    0 < hitTime ω k := by
  rw [pos_iff_ne_zero]
  intro h0
  unfold hitTime at h0
  have hmem : (0 : ℕ∞) ∈ {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ walk ω m = k} := by
    by_contra hnot
    have hle : (1 : ℕ∞) ≤ sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ walk ω m = k} := by
      apply le_sInf
      rintro n ⟨m, rfl, hm⟩
      cases m with
      | zero =>
        rw [walk_zero] at hm
        exact absurd hm.symm hk
      | succ m' => exact_mod_cast Nat.succ_pos m'
    rw [h0] at hle
    exact absurd hle (by decide)
  rcases hmem with ⟨m, hm, hwm⟩
  have hm0 : m = 0 := Nat.cast_eq_zero.mp hm
  rw [hm0, walk_zero] at hwm
  exact hk hwm.symm

private lemma hitTime_lt_iff (ω : ℕ → Bool) (k l : ℤ) :
    hitTime ω k < hitTime ω l ↔ ∃ n : ℕ, walk ω n = k ∧ ∀ m ≤ n, walk ω m ≠ l := by
  constructor
  · intro hlt
    have hne : hitTime ω k ≠ ⊤ := ne_top_of_lt hlt
    have hne_set : {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ walk ω m = k}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      unfold hitTime at hne
      rw [hempty, sInf_empty] at hne
      exact hne rfl
    have hmem : hitTime ω k ∈ {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ walk ω m = k} := by
      obtain ⟨_, ⟨m0, _, hm0⟩⟩ := hne_set
      have hex : ∃ m : ℕ, walk ω m = k := ⟨m0, hm0⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      apply le_antisymm
      · apply le_sInf
        rintro _ ⟨m, rfl, hm⟩
        exact_mod_cast Nat.find_min' hex hm
      · exact sInf_le ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
    rcases hmem with ⟨n, hn, hwn⟩
    refine ⟨n, hwn, fun m hm hwm => ?_⟩
    have hl_le : hitTime ω l ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hwm⟩
    have hm_le : (m : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr hm
    rw [hn] at hm_le
    exact not_lt_of_ge (hl_le.trans hm_le) hlt
  · rintro ⟨n, hwn, hno⟩
    have hk_le : hitTime ω k ≤ (n : ℕ∞) := sInf_le ⟨n, rfl, hwn⟩
    have hn_lt : (n : ℕ∞) < hitTime ω l := by
      rw [lt_iff_not_ge]
      intro hle
      have hne_set : {r : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = r ∧ walk ω m = l}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        unfold hitTime at hle
        rw [hempty, sInf_empty] at hle
        exact absurd hle (by simp)
      rcases hne_set with ⟨_, ⟨m0, _, hm0⟩⟩
      have hex : ∃ m : ℕ, walk ω m = l := ⟨m0, hm0⟩
      have hfind : hitTime ω l = (Nat.find hex : ℕ∞) := by
        apply le_antisymm
        · exact sInf_le ⟨Nat.find hex, rfl, Nat.find_spec hex⟩
        · apply le_sInf
          rintro _ ⟨m, rfl, hm⟩
          exact_mod_cast Nat.find_min' hex hm
      rw [hfind, Nat.cast_le] at hle
      exact hno (Nat.find hex) hle (Nat.find_spec hex)
    exact lt_of_le_of_lt hk_le hn_lt

private lemma measurableSet_hitTime_lt (k l : ℤ) :
    MeasurableSet {ω | hitTime ω k < hitTime ω l} := by
  have heq : {ω | hitTime ω k < hitTime ω l} =
      ⋃ n : ℕ, ({ω | walk ω n = k} ∩ ⋂ m ∈ Finset.range (n + 1), {ω | walk ω m ≠ l}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range, Nat.lt_succ_iff, hitTime_lt_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact (measurable_walk n) (measurableSet_singleton k)
  · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
    exact ((measurable_walk m) (measurableSet_singleton l)).compl

private lemma hitTime_lt_consStep {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    (b : Bool) (ω : ℕ → Bool) :
    hitTime (consStep (b, ω)) k < hitTime (consStep (b, ω)) l ↔
      hitTime ω (k - if b then 1 else -1) < hitTime ω (l - if b then 1 else -1) := by
  rw [hitTime_lt_iff, hitTime_lt_iff]
  constructor
  · rintro ⟨n, hwn, hno⟩
    cases n with
    | zero =>
      rw [walk_zero] at hwn
      exact absurd hwn.symm hk
    | succ n' =>
      rw [walk_consStep_succ] at hwn
      refine ⟨n', by omega, fun m hm hwm => ?_⟩
      have := hno (m + 1) (Nat.succ_le_succ hm)
      rw [walk_consStep_succ] at this
      omega
  · rintro ⟨n', hwn', hno'⟩
    refine ⟨n' + 1, ?_, fun m hm => ?_⟩
    · rw [walk_consStep_succ]
      omega
    · cases m with
      | zero =>
        rw [walk_zero]
        exact hl.symm
      | succ m' =>
        rw [walk_consStep_succ]
        have := hno' m' (Nat.le_of_succ_le_succ hm)
        omega

private lemma harmonic_eq (f : ℤ → ℝ) (a b : ℤ) (hab : a < b)
    (h : ∀ x : ℤ, a < x → x < b → f x = (f (x + 1) + f (x - 1)) / 2) :
    ∀ x : ℤ, a ≤ x → x ≤ b →
      f x = (((b - x : ℤ) : ℝ) * f a + ((x - a : ℤ) : ℝ) * f b) / ((b - a : ℤ) : ℝ) := by
  let d : ℝ := f (a + 1) - f a
  have hlin : ∀ n : ℕ, (n : ℤ) ≤ b - a → f (a + n) = f a + (n : ℝ) * d := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 0 => simp
      | 1 => simp [d]
      | m + 2 =>
        have h1 : f (a + (m + 1 : ℕ)) = f a + ((m + 1 : ℕ) : ℝ) * d :=
          ih (m + 1) (by omega) (by omega)
        have h0 : f (a + (m : ℕ)) = f a + (m : ℝ) * d :=
          ih m (by omega) (by omega)
        have hharm := h (a + (m + 1 : ℕ)) (by omega) (by omega)
        have heq1 : a + (m + 1 : ℕ) + 1 = a + (m + 2 : ℕ) := by omega
        have heq2 : a + (m + 1 : ℕ) - 1 = a + (m : ℕ) := by omega
        rw [heq1, heq2] at hharm
        push_cast at h1 hharm ⊢
        linarith
  have hd : d = (f b - f a) / ((b - a : ℤ) : ℝ) := by
    have hba_pos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
    have hba := hlin (b - a).toNat (by omega)
    have hba_eq : a + ((b - a).toNat : ℤ) = b := by omega
    have hcast : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ b - a)
    rw [hba_eq, hcast] at hba
    field_simp [ne_of_gt hba_pos]
    linarith
  intro x hax hxb
  have hba_pos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
  have hx := hlin (x - a).toNat (by omega)
  have hx_eq : a + ((x - a).toNat : ℤ) = x := by omega
  have hcast : (((x - a).toNat : ℕ) : ℝ) = ((x - a : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ x - a)
  rw [hx_eq, hcast, hd] at hx
  rw [hx]
  field_simp [ne_of_gt hba_pos]
  push_cast
  ring

private lemma gambler_ruin_upper (a b : ℤ) (hab : a < b) :
    ∀ x : ℤ, a ≤ x → x ≤ b →
      (walkMeasure {ω | hitTime ω (b - x) < hitTime ω (a - x)}).toReal =
        ((x - a : ℤ) : ℝ) / ((b - a : ℤ) : ℝ) := by
  let f : ℤ → ℝ := fun x => (walkMeasure {ω | hitTime ω (b - x) < hitTime ω (a - x)}).toReal
  have hfa : f a = 0 := by
    change (walkMeasure {ω | hitTime ω (b - a) < hitTime ω (a - a)}).toReal = 0
    have hempty : {ω | hitTime ω (b - a) < hitTime ω (a - a)} = ∅ := by
      ext ω
      simp [hitTime_zero]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hfb : f b = 1 := by
    change (walkMeasure {ω | hitTime ω (b - b) < hitTime ω (a - b)}).toReal = 1
    have huniv : {ω | hitTime ω (b - b) < hitTime ω (a - b)} = Set.univ := by
      ext ω
      simp only [sub_self, Set.mem_ofPred_eq, Set.mem_univ, iff_true, hitTime_zero]
      exact hitTime_pos_of_ne_zero ω (by omega)
    have : IsProbabilityMeasure walkMeasure := isProb_walkMeasure
    rw [huniv, measure_univ, ENNReal.toReal_one]
  have hharm : ∀ x : ℤ, a < x → x < b → f x = (f (x + 1) + f (x - 1)) / 2 := by
    intro x hax hxb
    change (walkMeasure {ω | hitTime ω (b - x) < hitTime ω (a - x)}).toReal = _
    rw [walkMeasure_toReal_one_step (measurableSet_hitTime_lt _ _)]
    have hsetT : {ω | consStep (true, ω) ∈ {ω' | hitTime ω' (b - x) < hitTime ω' (a - x)}} =
        {ω | hitTime ω (b - (x + 1)) < hitTime ω (a - (x + 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega)]
      have h1 : b - x - (if true then (1 : ℤ) else -1) = b - (x + 1) := by simp; omega
      have h2 : a - x - (if true then (1 : ℤ) else -1) = a - (x + 1) := by simp; omega
      rw [h1, h2]
    have hsetF : {ω | consStep (false, ω) ∈ {ω' | hitTime ω' (b - x) < hitTime ω' (a - x)}} =
        {ω | hitTime ω (b - (x - 1)) < hitTime ω (a - (x - 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega)]
      have h1 : b - x - (if false then (1 : ℤ) else -1) = b - (x - 1) := by simp; omega
      have h2 : a - x - (if false then (1 : ℤ) else -1) = a - (x - 1) := by simp; omega
      rw [h1, h2]
    rw [hsetT, hsetF]
  intro x hax hxb
  have := harmonic_eq f a b hab hharm x hax hxb
  rw [hfa, hfb] at this
  simpa using this

private lemma gambler_ruin_lower (a b : ℤ) (hab : a < b) :
    ∀ x : ℤ, a ≤ x → x ≤ b →
      (walkMeasure {ω | hitTime ω (a - x) < hitTime ω (b - x)}).toReal =
        ((b - x : ℤ) : ℝ) / ((b - a : ℤ) : ℝ) := by
  let f : ℤ → ℝ := fun x => (walkMeasure {ω | hitTime ω (a - x) < hitTime ω (b - x)}).toReal
  have hfa : f a = 1 := by
    change (walkMeasure {ω | hitTime ω (a - a) < hitTime ω (b - a)}).toReal = 1
    have huniv : {ω | hitTime ω (a - a) < hitTime ω (b - a)} = Set.univ := by
      ext ω
      simp only [sub_self, Set.mem_ofPred_eq, Set.mem_univ, iff_true, hitTime_zero]
      exact hitTime_pos_of_ne_zero ω (by omega)
    have : IsProbabilityMeasure walkMeasure := isProb_walkMeasure
    rw [huniv, measure_univ, ENNReal.toReal_one]
  have hfb : f b = 0 := by
    change (walkMeasure {ω | hitTime ω (a - b) < hitTime ω (b - b)}).toReal = 0
    have hempty : {ω | hitTime ω (a - b) < hitTime ω (b - b)} = ∅ := by
      ext ω
      simp [hitTime_zero]
    rw [hempty, measure_empty, ENNReal.toReal_zero]
  have hharm : ∀ x : ℤ, a < x → x < b → f x = (f (x + 1) + f (x - 1)) / 2 := by
    intro x hax hxb
    change (walkMeasure {ω | hitTime ω (a - x) < hitTime ω (b - x)}).toReal = _
    rw [walkMeasure_toReal_one_step (measurableSet_hitTime_lt _ _)]
    have hsetT : {ω | consStep (true, ω) ∈ {ω' | hitTime ω' (a - x) < hitTime ω' (b - x)}} =
        {ω | hitTime ω (a - (x + 1)) < hitTime ω (b - (x + 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega)]
      have h1 : a - x - (if true then (1 : ℤ) else -1) = a - (x + 1) := by simp; omega
      have h2 : b - x - (if true then (1 : ℤ) else -1) = b - (x + 1) := by simp; omega
      rw [h1, h2]
    have hsetF : {ω | consStep (false, ω) ∈ {ω' | hitTime ω' (a - x) < hitTime ω' (b - x)}} =
        {ω | hitTime ω (a - (x - 1)) < hitTime ω (b - (x - 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega)]
      have h1 : a - x - (if false then (1 : ℤ) else -1) = a - (x - 1) := by simp; omega
      have h2 : b - x - (if false then (1 : ℤ) else -1) = b - (x - 1) := by simp; omega
      rw [h1, h2]
    rw [hsetT, hsetF]
  intro x hax hxb
  have := harmonic_eq f a b hab hharm x hax hxb
  rw [hfa, hfb] at this
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_319132.main := by
  intro N hN
  let a : ℤ := -((N : ℤ) - 1)
  let b : ℤ := (N : ℤ)
  have hab : a < b := by omega
  let q : ℤ → ℝ := fun x =>
    (walkMeasure {ω | hitTime ω ((N : ℤ) - x) < hitTime ω (-(N : ℤ) - x) ∧
      hitTime ω (-((N : ℤ) - 1) - x) < hitTime ω ((N : ℤ) + 1 - x)}).toReal
  have hqa : q a = 1 / (2 * (N : ℝ)) := by
    change (walkMeasure _).toReal = _
    have hset : {ω | hitTime ω ((N : ℤ) - a) < hitTime ω (-(N : ℤ) - a) ∧
        hitTime ω (-((N : ℤ) - 1) - a) < hitTime ω ((N : ℤ) + 1 - a)} =
        {ω | hitTime ω ((N : ℤ) - a) < hitTime ω (-(N : ℤ) - a)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      have h0 : -((N : ℤ) - 1) - a = 0 := by omega
      rw [h0, hitTime_zero]
      exact hitTime_pos_of_ne_zero ω (by omega)
    rw [hset, gambler_ruin_upper (-(N : ℤ)) (N : ℤ) (by omega) a (by omega) (by omega)]
    have h1 : a - -(N : ℤ) = 1 := by omega
    have h2 : (N : ℤ) - -(N : ℤ) = 2 * (N : ℤ) := by omega
    rw [h1, h2]
    push_cast
    rfl
  have hqb : q b = 1 / (2 * (N : ℝ)) := by
    change (walkMeasure _).toReal = _
    have hset : {ω | hitTime ω ((N : ℤ) - b) < hitTime ω (-(N : ℤ) - b) ∧
        hitTime ω (-((N : ℤ) - 1) - b) < hitTime ω ((N : ℤ) + 1 - b)} =
        {ω | hitTime ω (-((N : ℤ) - 1) - b) < hitTime ω ((N : ℤ) + 1 - b)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      have h0 : (N : ℤ) - b = 0 := by omega
      rw [h0, hitTime_zero]
      exact hitTime_pos_of_ne_zero ω (by omega)
    rw [hset, gambler_ruin_lower (-((N : ℤ) - 1)) ((N : ℤ) + 1) (by omega) b (by omega) (by omega)]
    have h1 : (N : ℤ) + 1 - b = 1 := by omega
    have h2 : (N : ℤ) + 1 - -((N : ℤ) - 1) = 2 * (N : ℤ) := by omega
    rw [h1, h2]
    push_cast
    rfl
  have hqharm : ∀ x : ℤ, a < x → x < b → q x = (q (x + 1) + q (x - 1)) / 2 := by
    intro x hax hxb
    change (walkMeasure _).toReal = _
    have hmeas : MeasurableSet {ω | hitTime ω ((N : ℤ) - x) < hitTime ω (-(N : ℤ) - x) ∧
        hitTime ω (-((N : ℤ) - 1) - x) < hitTime ω ((N : ℤ) + 1 - x)} :=
      MeasurableSet.inter (measurableSet_hitTime_lt _ _) (measurableSet_hitTime_lt _ _)
    rw [walkMeasure_toReal_one_step hmeas]
    have hsetT : {ω | consStep (true, ω) ∈
          {ω' | hitTime ω' ((N : ℤ) - x) < hitTime ω' (-(N : ℤ) - x) ∧
            hitTime ω' (-((N : ℤ) - 1) - x) < hitTime ω' ((N : ℤ) + 1 - x)}} =
        {ω | hitTime ω ((N : ℤ) - (x + 1)) < hitTime ω (-(N : ℤ) - (x + 1)) ∧
          hitTime ω (-((N : ℤ) - 1) - (x + 1)) < hitTime ω ((N : ℤ) + 1 - (x + 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega),
        hitTime_lt_consStep (by omega) (by omega)]
      have h1 : (N : ℤ) - x - (if true then (1 : ℤ) else -1) = (N : ℤ) - (x + 1) := by simp; omega
      have h2 : -(N : ℤ) - x - (if true then (1 : ℤ) else -1) = -(N : ℤ) - (x + 1) := by simp; omega
      have h3 : -((N : ℤ) - 1) - x - (if true then (1 : ℤ) else -1) = -((N : ℤ) - 1) - (x + 1) := by
        simp; omega
      have h4 : (N : ℤ) + 1 - x - (if true then (1 : ℤ) else -1) = (N : ℤ) + 1 - (x + 1) := by
        simp; omega
      rw [h1, h2, h3, h4]
    have hsetF : {ω | consStep (false, ω) ∈
          {ω' | hitTime ω' ((N : ℤ) - x) < hitTime ω' (-(N : ℤ) - x) ∧
            hitTime ω' (-((N : ℤ) - 1) - x) < hitTime ω' ((N : ℤ) + 1 - x)}} =
        {ω | hitTime ω ((N : ℤ) - (x - 1)) < hitTime ω (-(N : ℤ) - (x - 1)) ∧
          hitTime ω (-((N : ℤ) - 1) - (x - 1)) < hitTime ω ((N : ℤ) + 1 - (x - 1))} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [hitTime_lt_consStep (by omega) (by omega),
        hitTime_lt_consStep (by omega) (by omega)]
      have h1 : (N : ℤ) - x - (if false then (1 : ℤ) else -1) = (N : ℤ) - (x - 1) := by simp; omega
      have h2 : -(N : ℤ) - x - (if false then (1 : ℤ) else -1) = -(N : ℤ) - (x - 1) := by
        simp; omega
      have h3 : -((N : ℤ) - 1) - x - (if false then (1 : ℤ) else -1) =
          -((N : ℤ) - 1) - (x - 1) := by simp; omega
      have h4 : (N : ℤ) + 1 - x - (if false then (1 : ℤ) else -1) = (N : ℤ) + 1 - (x - 1) := by
        simp; omega
      rw [h1, h2, h3, h4]
    rw [hsetT, hsetF]
  have hq0 : q 0 = 1 / (2 * (N : ℝ)) := by
    have h0 := harmonic_eq q a b hab hqharm 0 (by omega) (by omega)
    rw [hqa, hqb] at h0
    have hba_pos : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
    rw [h0]
    field_simp [ne_of_gt hba_pos]
    push_cast
    ring
  have : IsProbabilityMeasure walkMeasure := isProb_walkMeasure
  have hne_lhs : walkMeasure {ω | hitTime ω (N : ℤ) < hitTime ω (-(N : ℤ)) ∧
      hitTime ω (-((N : ℤ) - 1)) < hitTime ω ((N : ℤ) + 1)} ≠ ⊤ := measure_ne_top _ _
  have hne_rhs : ((2 * N : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast Nat.mul_ne_zero (by omega) (Nat.ne_of_gt hN)
  rw [← ENNReal.toReal_eq_toReal_iff' hne_lhs hne_rhs]
  have hq0' : q 0 = (walkMeasure {ω | hitTime ω (N : ℤ) < hitTime ω (-(N : ℤ)) ∧
      hitTime ω (-((N : ℤ) - 1)) < hitTime ω ((N : ℤ) + 1)}).toReal := by
    simp [q]
  rw [← hq0', hq0, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [one_div]
