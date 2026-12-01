import OMAStatements.S_mo_403420

namespace Proof_mo_403420

noncomputable section

open MeasureTheory

private def sVal (m n N : ℕ) : ℝ :=
  ((N + 1 : ℝ)) ^ (-((n : ℝ) / (m : ℝ)))

private lemma sVal_pos {m n N : ℕ} : 0 < sVal m n N := by
  dsimp [sVal]
  positivity

private lemma sVal_lt_one {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 1 ≤ N) :
    sVal m n N < 1 := by
  dsimp [sVal]
  have hbase : (1 : ℝ) < N + 1 := by exact_mod_cast (by omega : 1 < N + 1)
  have hexp : -((n : ℝ) / (m : ℝ)) < 0 := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith [div_pos hn' hm']
  exact Real.rpow_lt_one_of_one_lt_of_neg hbase hexp

private lemma sVal_pow_m {m n N : ℕ} (hm : 0 < m) :
    (sVal m n N) ^ m = ((N + 1 : ℝ) ^ n)⁻¹ := by
  dsimp [sVal]
  have hpos : (0 : ℝ) < N + 1 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [neg_mul, div_mul_cancel₀ _ hm0, Real.rpow_neg hpos.le, Real.rpow_natCast]

private def U1d (r y : ℝ) : Set ℝ :=
  { t ∈ Set.Ico (0 : ℝ) 1 | ∃ k : ℤ, |t - (y - k)| < r }

private lemma U1d_cases (r y : ℝ) (hr : 0 < r) (hr2 : 2 * r < 1) :
    let f := Int.fract y
    (r ≤ f ∧ f + r ≤ 1 → U1d r y = Set.Ioo (f - r) (f + r)) ∧
    (f < r → U1d r y = Set.Ico 0 (f + r) ∪ Set.Ioo (f + 1 - r) 1) ∧
    (1 < f + r → U1d r y = Set.Ico 0 (f + r - 1) ∪ Set.Ioo (f - r) 1) := by
  intro f
  have hf0 : 0 ≤ f := Int.fract_nonneg y
  have hf1 : f < 1 := Int.fract_lt_one y
  have hyf : ∀ k : ℤ, y - (k : ℝ) = f + ((⌊y⌋ - k : ℤ) : ℝ) := by
    intro k
    have hfl : (⌊y⌋ : ℝ) + f = y := Int.floor_add_fract y
    push_cast
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    ext t
    simp only [U1d, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, k, hk⟩
      rw [hyf k] at hk
      rw [abs_lt] at hk
      set d : ℤ := ⌊y⌋ - k
      have hd_gt : (-1 : ℤ) < d := by
        by_contra hd
        have hd' : (d : ℝ) ≤ -1 := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hd_lt : d < 1 := by
        by_contra hd
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hd0 : d = 0 := by omega
      rw [hd0, Int.cast_zero, add_zero] at hk
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      refine ⟨⟨by linarith, by linarith⟩, ⌊y⌋, ?_⟩
      rw [hyf ⌊y⌋, sub_self, Int.cast_zero, add_zero, abs_lt]
      exact ⟨by linarith, by linarith⟩
  · intro hfr
    ext t
    simp only [U1d, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, k, hk⟩
      rw [hyf k] at hk
      rw [abs_lt] at hk
      set d : ℤ := ⌊y⌋ - k
      have hd_gt : (-1 : ℤ) < d := by
        by_contra hd
        have hd' : (d : ℝ) ≤ -1 := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hd_lt : d < 2 := by
        by_contra hd
        have hd' : (2 : ℝ) ≤ d := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hcases : d = 0 ∨ d = 1 := by omega
      rcases hcases with hd0 | hd1
      · left; rw [hd0, Int.cast_zero, add_zero] at hk; exact ⟨ht0, by linarith⟩
      · right; rw [hd1, Int.cast_one] at hk; exact ⟨by linarith, ht1⟩
    · rintro (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
      · refine ⟨⟨ht0, by linarith⟩, ⌊y⌋, ?_⟩
        rw [hyf ⌊y⌋, sub_self, Int.cast_zero, add_zero, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith, ht1⟩, ⌊y⌋ - 1, ?_⟩
        rw [hyf (⌊y⌋ - 1)]
        have hsub : (⌊y⌋ - (⌊y⌋ - 1) : ℤ) = 1 := by ring
        rw [hsub, Int.cast_one, abs_lt]
        exact ⟨by linarith, by linarith⟩
  · intro hfr
    ext t
    simp only [U1d, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, k, hk⟩
      rw [hyf k] at hk
      rw [abs_lt] at hk
      set d : ℤ := ⌊y⌋ - k
      have hd_gt : (-2 : ℤ) < d := by
        by_contra hd
        have hd' : (d : ℝ) ≤ -2 := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hd_lt : d < 1 := by
        by_contra hd
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Int.not_lt.mp hd
        linarith
      have hcases : d = -1 ∨ d = 0 := by omega
      rcases hcases with hd1 | hd0
      · left; rw [hd1, Int.cast_neg, Int.cast_one] at hk; exact ⟨ht0, by linarith⟩
      · right; rw [hd0, Int.cast_zero, add_zero] at hk; exact ⟨by linarith, ht1⟩
    · rintro (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
      · refine ⟨⟨ht0, by linarith⟩, ⌊y⌋ + 1, ?_⟩
        rw [hyf (⌊y⌋ + 1)]
        have hsub : (⌊y⌋ - (⌊y⌋ + 1) : ℤ) = -1 := by ring
        rw [hsub, Int.cast_neg, Int.cast_one, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith, ht1⟩, ⌊y⌋, ?_⟩
        rw [hyf ⌊y⌋, sub_self, Int.cast_zero, add_zero, abs_lt]
        exact ⟨by linarith, by linarith⟩

private lemma measurableSet_U1d (r y : ℝ) (hr : 0 < r) (hr2 : 2 * r < 1) :
    MeasurableSet (U1d r y) := by
  have h := U1d_cases r y hr hr2
  set f := Int.fract y
  by_cases h1 : f < r
  · rw [h.2.1 h1]; exact measurableSet_Ico.union measurableSet_Ioo
  · by_cases h2 : 1 < f + r
    · rw [h.2.2 h2]; exact measurableSet_Ico.union measurableSet_Ioo
    · rw [h.1 ⟨not_lt.mp h1, not_lt.mp h2⟩]; exact measurableSet_Ioo

private lemma volume_U1d (r y : ℝ) (hr : 0 < r) (hr2 : 2 * r < 1) :
    volume (U1d r y) = ENNReal.ofReal (2 * r) := by
  have h := U1d_cases r y hr hr2
  set f := Int.fract y
  by_cases h1 : f < r
  · rw [h.2.1 h1]
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (f + r)) (Set.Ioo (f + 1 - r) 1) := by
      rw [Set.disjoint_iff]
      rintro t ⟨⟨_, ht1⟩, ⟨ht2, _⟩⟩
      linarith
    rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith [Int.fract_nonneg y]) (by linarith)]
    congr 1; ring
  · by_cases h2 : 1 < f + r
    · rw [h.2.2 h2]
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (f + r - 1)) (Set.Ioo (f - r) 1) := by
        rw [Set.disjoint_iff]
        rintro t ⟨⟨_, ht1⟩, ⟨ht2, _⟩⟩
        linarith
      rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
        ← ENNReal.ofReal_add (by linarith) (by linarith [Int.fract_lt_one y])]
      congr 1; ring
    · rw [h.1 ⟨not_lt.mp h1, not_lt.mp h2⟩, Real.volume_Ioo]
      congr 1; ring

private def Ico01 (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

private def Ubox {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : ℝ) (q : Fin n → ℤ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun i => U1d r (Matrix.mulVec A (fun j => (q j : ℝ)) i))

private lemma Ubox_subset {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : ℝ) (q : Fin n → ℤ) :
    Ubox A r q ⊆ Ico01 m := by
  intro x hx i _
  exact (hx i (Set.mem_univ i)).1

private lemma measurableSet_Ubox {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hr2 : 2 * r < 1) (q : Fin n → ℤ) :
    MeasurableSet (Ubox A r q) := by
  apply MeasurableSet.univ_pi
  intro i
  exact measurableSet_U1d r _ hr hr2

private lemma mem_Ubox_iff {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : ℝ) (q : Fin n → ℤ)
    (x : Fin m → ℝ) :
    x ∈ Ubox A r q ↔
      x ∈ Ico01 m ∧
      ∃ p : Fin m → ℤ, ∀ i, |x i - (Matrix.mulVec A (fun j => (q j : ℝ)) i - p i)| < r := by
  constructor
  · intro hx
    refine ⟨Ubox_subset A r q hx, ?_⟩
    have hch : ∀ i, ∃ k : ℤ, |x i - (Matrix.mulVec A (fun j => (q j : ℝ)) i - k)| < r :=
      fun i => (hx i (Set.mem_univ i)).2
    choose p hp using hch
    exact ⟨p, hp⟩
  · rintro ⟨hx0, p, hp⟩ i _
    exact ⟨hx0 i (Set.mem_univ i), p i, hp i⟩

private lemma volume_Ubox {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (hr2 : 2 * r < 1) (q : Fin n → ℤ) :
    volume (Ubox A r q) = ENNReal.ofReal ((2 * r) ^ m) := by
  dsimp [Ubox]
  rw [volume_pi_pi]
  simp only [volume_U1d r _ hr hr2, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]

private lemma volume_Ico01 (m : ℕ) : volume (Ico01 m) = 1 := by
  dsimp [Ico01]
  rw [volume_pi_pi]
  simp [Real.volume_Ico]

private def Qset (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) (N : ℤ))

private lemma mem_Qset {n N : ℕ} {q : Fin n → ℤ} :
    q ∈ Qset n N ↔ ∀ j : Fin n, 0 ≤ q j ∧ q j ≤ N := by
  simp [Qset]

private lemma card_Qset (n N : ℕ) : (Qset n N).card = (N + 1) ^ n := by
  dsimp [Qset]
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]

private def Hyperplane {m : ℕ} (hm : 0 < m) (n N : ℕ) (q : Fin n → ℤ) (p0 : ℤ) :
    Set (Fin m → Fin n → ℝ) :=
  { A | Matrix.mulVec A (fun j => (q j : ℝ)) ⟨0, hm⟩ = (p0 : ℝ) + sVal m n N }

private lemma volume_Hyperplane_zero {m : ℕ} (hm : 0 < m) (n N : ℕ)
    (q : Fin n → ℤ) (hq : q ≠ 0) (p0 : ℤ) :
    volume (Hyperplane hm n N q p0) = 0 := by
  have hq0 : ∃ j0 : Fin n, q j0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (funext h)
  obtain ⟨j0, hj0⟩ := hq0
  let c : ℝ := (p0 : ℝ) + sVal m n N
  let S : AffineSubspace ℝ (Fin m → Fin n → ℝ) :=
    { carrier := Hyperplane hm n N q p0
      smul_vsub_vadd_mem' := fun a A B C hA hB hC => by
        simp only [Hyperplane, Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add] at hA hB hC ⊢
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul] at hA hB hC ⊢
        simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hA, hB, hC]
        ring }
  have hSne : S ≠ ⊤ := by
    intro htop
    let A1 : Fin m → Fin n → ℝ :=
      fun i j => if i = ⟨0, hm⟩ ∧ j = j0 then (c + 1) / (q j0 : ℝ) else 0
    have hmem : A1 ∈ S := by rw [htop]; trivial
    change Matrix.mulVec A1 (fun j => (q j : ℝ)) ⟨0, hm⟩ = c at hmem
    have hval : Matrix.mulVec A1 (fun j => (q j : ℝ)) ⟨0, hm⟩ = c + 1 := by
      simp only [Matrix.mulVec, dotProduct, A1]
      rw [Finset.sum_eq_single j0]
      · simp only [true_and, ↓reduceIte]
        have hqr : (q j0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj0
        field_simp [hqr]
      · intro j _ hj
        simp [hj]
      · simp
    linarith
  exact MeasureTheory.Measure.addHaar_affineSubspace volume S hSne

private def BadAt (m n N : ℕ) (A : Fin m → Fin n → ℝ) : Prop :=
  ¬ ∃ (p : Fin m → ℤ) (q : Fin n → ℤ),
      (p, q) ≠ (0, 0) ∧
      ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m < ((N + 1 : ℝ) ^ n)⁻¹ ∧
      ‖(fun j : Fin n => (q j : ℝ))‖ ^ n < (N + 1 : ℝ) ^ n

private lemma badAt_subset_hyperplanes {m n N : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 1 ≤ N)
    (A : Fin m → Fin n → ℝ) (hA : BadAt m n N A) :
    ∃ q ∈ Qset n N, q ≠ 0 ∧ ∃ p0 : ℤ, A ∈ Hyperplane hm n N q p0 := by
  let s := sVal m n N
  let r := s / 2
  have hs0 : 0 < s := sVal_pos
  have hs1 : s < 1 := sVal_lt_one hm hn hN
  have hr0 : 0 < r := half_pos hs0
  have hr2 : 2 * r < 1 := by dsimp [r]; linarith
  have hdisj : (Qset n N : Set (Fin n → ℤ)).PairwiseDisjoint (Ubox A r) := by
    intro q hq q' hq' hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hx, hx'⟩
    rw [mem_Ubox_iff] at hx hx'
    obtain ⟨_, p, hp⟩ := hx
    obtain ⟨_, p', hp'⟩ := hx'
    apply hA
    refine ⟨p - p', q - q', ?_, ?_, ?_⟩
    · intro heq
      apply hne
      have := congrArg Prod.snd heq
      dsimp at this
      exact sub_eq_zero.mp this
    · have hnorm : ‖Matrix.mulVec A (fun j => ((q - q') j : ℝ)) - (fun i => ((p - p') i : ℝ))‖ < s := by
        rw [pi_norm_lt_iff hs0]
        intro i
        have hi1 := hp i
        have hi2 := hp' i
        have hlin : (Matrix.mulVec A (fun j => ((q - q') j : ℝ)) - (fun i => ((p - p') i : ℝ))) i =
            (Matrix.mulVec A (fun j => (q j : ℝ)) i - p i - x i) -
              (Matrix.mulVec A (fun j => (q' j : ℝ)) i - p' i - x i) := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Int.cast_sub, mul_sub,
            Finset.sum_sub_distrib]
          ring
        rw [Real.norm_eq_abs, hlin]
        have htri := abs_sub (Matrix.mulVec A (fun j => (q j : ℝ)) i - p i - x i)
          (Matrix.mulVec A (fun j => (q' j : ℝ)) i - p' i - x i)
        rw [abs_sub_comm (x i)] at hi1 hi2
        dsimp [r] at hi1 hi2
        linarith
      have hpow := pow_lt_pow_left₀ hnorm (norm_nonneg _) hm.ne'
      rwa [sVal_pow_m hm] at hpow
    · have hnorm : ‖(fun j : Fin n => ((q - q') j : ℝ))‖ ≤ (N : ℝ) := by
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
        intro j
        have hqj := (mem_Qset.mp hq) j
        have hq'j := (mem_Qset.mp hq') j
        rw [Real.norm_eq_abs, Pi.sub_apply, Int.cast_sub, abs_le]
        constructor <;> linarith [show (0 : ℝ) ≤ q j by exact_mod_cast hqj.1,
          show (q j : ℝ) ≤ N by exact_mod_cast hqj.2,
          show (0 : ℝ) ≤ q' j by exact_mod_cast hq'j.1,
          show (q' j : ℝ) ≤ N by exact_mod_cast hq'j.2]
      calc ‖(fun j : Fin n => ((q - q') j : ℝ))‖ ^ n
          ≤ (N : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm n
        _ < (N + 1 : ℝ) ^ n := pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg N) hn.ne'
  have hunion_vol : volume (⋃ q ∈ Qset n N, Ubox A r q) = 1 := by
    rw [measure_biUnion_finset hdisj (fun q _ => measurableSet_Ubox A r hr0 hr2 q)]
    simp only [volume_Ubox A r hr0 hr2, Finset.sum_const, card_Qset, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hr2m : (2 * r) ^ m = ((N + 1 : ℝ) ^ n)⁻¹ := by
      have : 2 * r = s := by dsimp [r]; ring
      rw [this, sVal_pow_m hm]
    rw [hr2m, ENNReal.ofReal_inv_of_pos (by positivity)]
    have hpow : ((N + 1 : ENNReal) ^ n) = ENNReal.ofReal ((N + 1 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hpow, ENNReal.mul_inv_cancel (by simp; positivity) ENNReal.ofReal_ne_top]
  have hdiff_zero : volume (Ico01 m \ ⋃ q ∈ Qset n N, Ubox A r q) = 0 := by
    have hsub : (⋃ q ∈ Qset n N, Ubox A r q) ⊆ Ico01 m :=
      Set.iUnion₂_subset (fun q _ => Ubox_subset A r q)
    have hm_union : MeasurableSet (⋃ q ∈ Qset n N, Ubox A r q) :=
      Finset.measurableSet_biUnion (Qset n N) (fun q _ => measurableSet_Ubox A r hr0 hr2 q)
    rw [measure_diff hsub hm_union.nullMeasurableSet (by rw [hunion_vol]; exact ENNReal.one_ne_top),
      volume_Ico01, hunion_vol, tsub_self]
  -- Pick k0 so (k0 + 1)⁻¹ < min r (1 - 2*r)
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (lt_min hr0 (by linarith : 0 < 1 - 2 * r))
  let B : ℕ → Set (Fin m → ℝ) := fun k =>
    Set.pi Set.univ (fun i =>
      if i = ⟨0, hm⟩ then Set.Ioo r (r + ((k : ℝ) + 1)⁻¹) else Set.Ioo 0 ((k : ℝ) + 1)⁻¹)
  have hB_hit : ∀ k : ℕ, k0 ≤ k → ∃ x ∈ B k, ∃ q ∈ Qset n N, x ∈ Ubox A r q := by
    intro k hk
    have hk_lt : ((k : ℝ) + 1)⁻¹ < min r (1 - 2 * r) := by
      have hk1 : (k0 : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : k0 + 1 ≤ k + 1)
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k0 + 1) hk1
      simp only [one_div] at hk0 this
      linarith
    have heps0 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have heps1 : ((k : ℝ) + 1)⁻¹ < r := lt_of_lt_of_le hk_lt (min_le_left _ _)
    have heps2 : ((k : ℝ) + 1)⁻¹ < 1 - 2 * r := lt_of_lt_of_le hk_lt (min_le_right _ _)
    have hB_sub : B k ⊆ Ico01 m := by
      intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      dsimp only at hxi
      split_ifs at hxi with hi
      · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      · exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hB_pos : 0 < volume (B k) := by
      dsimp [B]
      rw [volume_pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      split_ifs
      · rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith
      · rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    by_contra hnone
    push Not at hnone
    have hsub_diff : B k ⊆ Ico01 m \ ⋃ q ∈ Qset n N, Ubox A r q := by
      intro x hx
      refine ⟨hB_sub hx, ?_⟩
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact hnone x hx
    have hle := measure_mono (μ := volume) hsub_diff
    rw [hdiff_zero] at hle
    exact (ne_of_gt hB_pos) (le_antisymm hle zero_le')
  choose x hxB q hqQ hxU using fun k : {k : ℕ // k0 ≤ k} => hB_hit k.1 k.2
  have hqp : ∀ k : {k : ℕ // k0 ≤ k}, ∃ p : Fin m → ℤ,
      q k ∈ Qset n N ∧ q k ≠ 0 ∧
      ∀ i, |x k i - (Matrix.mulVec A (fun j => (q k j : ℝ)) i - p i)| < r := by
    intro k
    obtain ⟨_, p, hp⟩ := (mem_Ubox_iff A r (q k) (x k)).mp (hxU k)
    refine ⟨p, hqQ k, ?_, hp⟩
    intro hq0
    have h0 := hp ⟨0, hm⟩
    have hx0 := hxB k ⟨0, hm⟩ (Set.mem_univ _)
    dsimp only [B] at hx0
    simp only [↓reduceIte, Set.mem_Ioo] at hx0
    rw [hq0] at h0
    have hmv : Matrix.mulVec A (fun j => ((0 : Fin n → ℤ) j : ℝ)) = 0 := by
      rw [show (fun j : Fin n => ((0 : Fin n → ℤ) j : ℝ)) = 0 by ext; simp]
      exact Matrix.mulVec_zero A
    rw [hmv, Pi.zero_apply, zero_sub, sub_neg_eq_add] at h0
    have hk_lt : ((k.1 : ℝ) + 1)⁻¹ < min r (1 - 2 * r) := by
      have hk1 : (k0 : ℝ) + 1 ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : k0 + 1 ≤ k.1 + 1)
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k0 + 1) hk1
      simp only [one_div] at hk0 this
      linarith
    have heps2 : ((k.1 : ℝ) + 1)⁻¹ < 1 - 2 * r := lt_of_lt_of_le hk_lt (min_le_right _ _)
    rw [abs_lt] at h0
    have hlt1 : (-1 : ℤ) < p ⟨0, hm⟩ := by
      by_contra hd
      have hd' : (p ⟨0, hm⟩ : ℝ) ≤ -1 := by exact_mod_cast Int.not_lt.mp hd
      linarith
    have hlt2 : p ⟨0, hm⟩ < 0 := by
      by_contra hd
      have hd' : (0 : ℝ) ≤ p ⟨0, hm⟩ := by exact_mod_cast Int.not_lt.mp hd
      linarith
    omega
  choose p hpQ hpne hpx using hqp
  -- Bound |p k i| uniformly across k
  let S_bound : ℝ := ∑ i : Fin m, ∑ j : Fin n, |A i j| * (N : ℝ)
  let Mbound : ℕ := ⌈S_bound⌉.natAbs + 2
  have hMbound : ∀ q0 ∈ Qset n N, ∀ i : Fin m,
      |Matrix.mulVec A (fun j => (q0 j : ℝ)) i| + 2 ≤ (Mbound : ℝ) := by
    intro q0 hq0 i
    have h1 : |Matrix.mulVec A (fun j => (q0 j : ℝ)) i| ≤
        ∑ j : Fin n, |A i j| * (N : ℝ) := by
      dsimp [Matrix.mulVec, dotProduct]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hqj := (mem_Qset.mp hq0) j
      rw [abs_le]
      exact ⟨by linarith [show (0 : ℝ) ≤ q0 j by exact_mod_cast hqj.1],
        by exact_mod_cast hqj.2⟩
    have h2 : ∑ j : Fin n, |A i j| * (N : ℝ) ≤ S_bound :=
      Finset.single_le_sum (f := fun i' : Fin m => ∑ j : Fin n, |A i' j| * (N : ℝ))
        (fun i' _ => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_univ i)
    have hceil : S_bound ≤ (⌈S_bound⌉ : ℝ) := Int.le_ceil _
    have hnat : (⌈S_bound⌉ : ℝ) ≤ (⌈S_bound⌉.natAbs : ℝ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr Int.le_natAbs
    have hM : (⌈S_bound⌉.natAbs : ℝ) + 2 = (Mbound : ℝ) := by
      dsimp [Mbound]; push_cast; ring
    linarith
  let Pset : Finset (Fin m → ℤ) :=
    Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(Mbound : ℤ)) (Mbound : ℤ))
  have hp_mem : ∀ k : {k : ℕ // k0 ≤ k}, p k ∈ Pset := by
    intro k
    rw [show p k ∈ Pset ↔ ∀ i, -(Mbound : ℤ) ≤ p k i ∧ p k i ≤ (Mbound : ℤ) by simp [Pset]]
    intro i
    have hi := hpx k i
    have hxi := hxB k i (Set.mem_univ _)
    have hxi01 : 0 ≤ x k i ∧ x k i ≤ 1 := by
      have hk_lt : ((k.1 : ℝ) + 1)⁻¹ < min r (1 - 2 * r) := by
        have hk1 : (k0 : ℝ) + 1 ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : k0 + 1 ≤ k.1 + 1)
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k0 + 1) hk1
        simp only [one_div] at hk0 this
        linarith
      have heps1 : ((k.1 : ℝ) + 1)⁻¹ < r := lt_of_lt_of_le hk_lt (min_le_left _ _)
      have heps2 : ((k.1 : ℝ) + 1)⁻¹ < 1 - 2 * r := lt_of_lt_of_le hk_lt (min_le_right _ _)
      dsimp only [B] at hxi
      split_ifs at hxi <;> exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hle_real := hMbound (q k) (hpQ k) i
    rw [abs_lt] at hi
    have h1 : -(Mbound : ℝ) ≤ (p k i : ℝ) := by
      linarith [neg_abs_le (Matrix.mulVec A (fun j => (q k j : ℝ)) i)]
    have h2 : (p k i : ℝ) ≤ (Mbound : ℝ) := by
      linarith [le_abs_self (Matrix.mulVec A (fun j => (q k j : ℝ)) i)]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let g : {k : ℕ // k0 ≤ k} → ↥(Qset n N) × ↥Pset :=
    fun k => (⟨q k, hpQ k⟩, ⟨p k, hp_mem k⟩)
  obtain ⟨⟨⟨q_inf, hq_inf⟩, ⟨p_inf, hp_inf⟩⟩, hinf⟩ := Finite.exists_infinite_fiber g
  have hfreq : ∀ M : ℕ, ∃ k : {k : ℕ // k0 ≤ k}, M ≤ k.1 ∧ q k = q_inf ∧ p k = p_inf := by
    intro M
    have hset : (g ⁻¹' {(⟨q_inf, hq_inf⟩, ⟨p_inf, hp_inf⟩)}).Infinite := Set.infinite_coe_iff.mp hinf
    have hnot : ¬ (g ⁻¹' {(⟨q_inf, hq_inf⟩, ⟨p_inf, hp_inf⟩)}) ⊆ { k | k.1 < M } := by
      intro hsub
      have hfin : ({ k : {k : ℕ // k0 ≤ k} | k.1 < M }).Finite :=
        (Set.finite_lt_nat M).preimage Subtype.coe_injective.injOn
      exact hset (hfin.subset hsub)
    obtain ⟨k, hk_mem, hk_nlt⟩ := Set.not_subset.mp hnot
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Subtype.mk.injEq, g] at hk_mem
    simp only [Set.mem_setOf_eq, not_lt] at hk_nlt
    exact ⟨k, hk_nlt, hk_mem.1, hk_mem.2⟩
  obtain ⟨k_any, _, hq_eq, _⟩ := hfreq 0
  have hq_ne : q_inf ≠ 0 := hq_eq ▸ hpne k_any
  have hzero_le : 0 ≤ Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ) := by
    by_contra hneg
    push Not at hneg
    set δ := -(Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    obtain ⟨k, hkM, hqk, hpk⟩ := hfreq M
    have h0 := hpk ▸ hqk ▸ hpx k ⟨0, hm⟩
    have hx0 := hxB k ⟨0, hm⟩ (Set.mem_univ _)
    dsimp only [B] at hx0
    simp only [↓reduceIte, Set.mem_Ioo] at hx0
    rw [abs_lt] at h0
    linarith [h0.1, hx0.1]
  have hle_s : Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ) ≤ s := by
    by_contra hgt
    push Not at hgt
    set δ := (Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ)) - s
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    obtain ⟨k, hkM, hqk, hpk⟩ := hfreq M
    have hk_lt : ((k.1 : ℝ) + 1)⁻¹ < δ := by
      have hk1 : (M : ℝ) + 1 ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : M + 1 ≤ k.1 + 1)
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < M + 1) hk1
      simp only [one_div] at hM this
      linarith
    have h0 := hpk ▸ hqk ▸ hpx k ⟨0, hm⟩
    have hx0 := hxB k ⟨0, hm⟩ (Set.mem_univ _)
    dsimp only [B] at hx0
    simp only [↓reduceIte, Set.mem_Ioo] at hx0
    rw [abs_lt] at h0
    have hs2 : s = 2 * r := by dsimp [r]; ring
    linarith [h0.2, hx0.2]
  have hi_le : ∀ i : Fin m, i ≠ ⟨0, hm⟩ →
      |Matrix.mulVec A (fun j => (q_inf j : ℝ)) i - (p_inf i : ℝ)| ≤ r := by
    intro i hi
    by_contra hgt
    push Not at hgt
    set δ := |Matrix.mulVec A (fun j => (q_inf j : ℝ)) i - (p_inf i : ℝ)| - r
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    obtain ⟨k, hkM, hqk, hpk⟩ := hfreq M
    have hk_lt : ((k.1 : ℝ) + 1)⁻¹ < δ := by
      have hk1 : (M : ℝ) + 1 ≤ (k.1 : ℝ) + 1 := by exact_mod_cast (by omega : M + 1 ≤ k.1 + 1)
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < M + 1) hk1
      simp only [one_div] at hM this
      linarith
    have hi_x := hpk ▸ hqk ▸ hpx k i
    have hxi := hxB k i (Set.mem_univ _)
    dsimp only [B] at hxi
    simp only [if_neg hi, Set.mem_Ioo] at hxi
    rw [abs_lt] at hi_x
    have htri : |Matrix.mulVec A (fun j => (q_inf j : ℝ)) i - (p_inf i : ℝ)| < r + δ :=
      abs_lt.mpr ⟨by linarith [hi_x.2, hxi.1, hδ], by linarith [hi_x.1, hxi.2, hk_lt]⟩
    linarith
  have heq_s : Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ) = s := by
    by_contra hne
    have hlt_s : Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ - (p_inf ⟨0, hm⟩ : ℝ) < s :=
      lt_of_le_of_ne hle_s hne
    apply hA
    refine ⟨p_inf, q_inf, ?_, ?_, ?_⟩
    · intro heq; exact hq_ne (congrArg Prod.snd heq)
    · have hnorm : ‖Matrix.mulVec A (fun j => (q_inf j : ℝ)) - (fun i => (p_inf i : ℝ))‖ < s := by
        rw [pi_norm_lt_iff hs0]
        intro i
        rw [Real.norm_eq_abs, Pi.sub_apply]
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; rw [abs_lt]; exact ⟨by linarith, hlt_s⟩
        · exact lt_of_le_of_lt (hi_le i hi) (by dsimp [r]; linarith)
      have hpow := pow_lt_pow_left₀ hnorm (norm_nonneg _) hm.ne'
      rwa [sVal_pow_m hm] at hpow
    · have hnorm : ‖(fun j : Fin n => (q_inf j : ℝ))‖ ≤ (N : ℝ) := by
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
        intro j
        have hqj := (mem_Qset.mp hq_inf) j
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [show (0 : ℝ) ≤ q_inf j by exact_mod_cast hqj.1,
          show (q_inf j : ℝ) ≤ N by exact_mod_cast hqj.2]
      calc ‖(fun j : Fin n => (q_inf j : ℝ))‖ ^ n
          ≤ (N : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm n
        _ < (N + 1 : ℝ) ^ n := pow_lt_pow_left₀ (by linarith) (Nat.cast_nonneg N) hn.ne'
  refine ⟨q_inf, hq_inf, hq_ne, p_inf ⟨0, hm⟩, ?_⟩
  change Matrix.mulVec A (fun j => (q_inf j : ℝ)) ⟨0, hm⟩ = (p_inf ⟨0, hm⟩ : ℝ) + s
  linarith

end

end Proof_mo_403420

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_403420.main := by
  intro m n hm hn _
  let BadUnion : Set (Fin m → Fin n → ℝ) :=
    ⋃ (N : {N : ℕ // 1 ≤ N}) (q : {q : Fin n → ℤ // q ≠ 0}) (p0 : ℤ),
      Proof_mo_403420.Hyperplane hm n N.1 q.1 p0
  have hnull : volume BadUnion = 0 := by
    apply measure_iUnion_null
    intro N
    apply measure_iUnion_null
    intro q
    apply measure_iUnion_null
    intro p0
    exact Proof_mo_403420.volume_Hyperplane_zero hm n N.1 q.1 q.2 p0
  have hae : ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)), A ∉ BadUnion := by
    rw [ae_iff]
    have hset : {A : Fin m → Fin n → ℝ | ¬ A ∉ BadUnion} = BadUnion := by ext; simp
    rw [hset]
    exact hnull
  filter_upwards [hae] with A hA
  refine ⟨(2 : ℝ) ^ n, fun T hT => ?_⟩
  have hex : ∃ k : ℕ, T ≤ ((k : ℝ) + 1) ^ n := by
    obtain ⟨k, hk⟩ := exists_nat_ge T
    refine ⟨k, le_trans hk ?_⟩
    have h1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    calc (k : ℝ) ≤ (k : ℝ) + 1 := h1
      _ = ((k : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((k : ℝ) + 1) ^ n := pow_le_pow_right₀ (by linarith) hn
  classical
  let N := Nat.find hex
  have hTN : T ≤ ((N : ℝ) + 1) ^ n := Nat.find_spec hex
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero, zero_add, one_pow] at hTN
    have h2 : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    linarith
  have hNT : (N : ℝ) ^ n < T := by
    have hmin := Nat.find_min hex (Nat.sub_lt hN1 zero_lt_one)
    push Not at hmin
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      have : N - 1 + 1 = N := Nat.sub_add_cancel hN1
      exact_mod_cast this
    rwa [hcast] at hmin
  have hnotBad : ¬ Proof_mo_403420.BadAt m n N A := by
    intro hbad
    obtain ⟨q, _, hqne, p0, hmem⟩ := Proof_mo_403420.badAt_subset_hyperplanes hm hn hN1 A hbad
    apply hA
    exact Set.mem_iUnion.mpr ⟨⟨N, hN1⟩, Set.mem_iUnion.mpr ⟨⟨q, hqne⟩, Set.mem_iUnion.mpr ⟨p0, hmem⟩⟩⟩
  dsimp [Proof_mo_403420.BadAt] at hnotBad
  push Not at hnotBad
  obtain ⟨p, q, hpq, hm_lt, hn_lt⟩ := hnotBad
  refine ⟨p, q, hpq, ?_, ?_⟩
  · have hTpos : 0 < T := lt_of_le_of_lt (by positivity) hNT
    have hinv : ((N + 1 : ℝ) ^ n)⁻¹ ≤ 1 / T := by
      rw [one_div]
      exact inv_anti₀ hTpos hTN
    exact lt_of_lt_of_le hm_lt hinv
  · have hq_le : ∀ j : Fin n, |(q j : ℝ)| ≤ (N : ℝ) := by
      intro j
      by_contra hj
      push Not at hj
      have hj_int : N < (q j).natAbs := by
        by_contra hle
        have hle' : ((q j).natAbs : ℝ) ≤ (N : ℝ) := by exact_mod_cast not_lt.mp hle
        have habs : |(q j : ℝ)| = ((q j).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      have hj_succ : (N + 1 : ℝ) ≤ |(q j : ℝ)| := by
        have hnat : N + 1 ≤ (q j).natAbs := hj_int
        have hreal : ((N + 1 : ℕ) : ℝ) ≤ ((q j).natAbs : ℝ) := by exact_mod_cast hnat
        have habs : |(q j : ℝ)| = ((q j).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        push_cast at hreal
        linarith
      have hj_norm : (N + 1 : ℝ) ≤ ‖(fun j : Fin n => (q j : ℝ))‖ := by
        have := norm_le_pi_norm (fun j : Fin n => (q j : ℝ)) j
        rw [Real.norm_eq_abs] at this
        linarith
      have hj_pow : (N + 1 : ℝ) ^ n ≤ ‖(fun j : Fin n => (q j : ℝ))‖ ^ n :=
        pow_le_pow_left₀ (by positivity) hj_norm n
      linarith
    have hnorm : ‖(fun j : Fin n => (q j : ℝ))‖ ≤ (N : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
      intro j
      rw [Real.norm_eq_abs]
      exact hq_le j
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hnorm n) hNT
