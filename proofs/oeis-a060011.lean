import OMAStatements.S_oeis_a060011
import Mathlib

open OMA.S_oeis_a060011

private lemma prod_triple (m : ℕ) :
    (3 * m).factorial =
      3 ^ m * m.factorial * ∏ j ∈ Finset.range m, (3 * j + 1) * (3 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, ih, Nat.factorial_succ m]
    have h : 3 * m + 3 = 3 * (m + 1) := by ring
    rw [h, pow_succ]
    ring

private lemma prod_triple_mod_nine (m : ℕ) :
    (∏ j ∈ Finset.range m, ((3 * j + 1) * (3 * j + 2) : ZMod 9)) = (2 : ZMod 9) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    congr 1
    have h9 : (9 : ZMod 9) = 0 := by decide
    have h : ((3 * m + 1) * (3 * m + 2) : ZMod 9) = 9 * ((m : ZMod 9) * (m + 1)) + 2 := by
      ring
    rw [h, h9]
    ring

private lemma four_pow_mod_nine (k : ℕ) : (4 : ZMod 9) ^ k = (3 * k + 1 : ZMod 9) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have h9 : (9 : ZMod 9) = 0 := by decide
    have h : (3 * (k : ZMod 9) + 1) * 4 = 9 * (k : ZMod 9) + (3 * (k + 1 : ℕ) + 1) := by
      push_cast; ring
    rw [h, h9]
    ring

private lemma succ_mul_catalan (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
  rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),
    Nat.centralBinom_eq_two_mul_choose]

private lemma catalan_pos' (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan n
  have h2 := Nat.choose_pos (by omega : n ≤ 2 * n)
  nlinarith

private lemma catalan_three_mul_mod_nine (k : ℕ) :
    (catalan (3 * k) : ZMod 9) = ((2 * k).choose k * 7 ^ k : ZMod 9) := by
  have hcat := succ_mul_catalan (3 * k)
  rw [show 2 * (3 * k) = 6 * k by ring] at hcat
  have h1 : (6 * k).choose (3 * k) * (3 * k).factorial * (3 * k).factorial = (6 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * k ≤ 6 * k)
    simpa [show 6 * k - 3 * k = 3 * k by omega, mul_assoc] using this
  have h2 : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    simpa [show 2 * k - k = k by omega, mul_assoc] using this
  have h6 : (6 * k).factorial = (3 * (2 * k)).factorial := by ring_nf
  rw [h6, prod_triple (2 * k), prod_triple k] at h1
  rw [← h2] at h1
  have hmul :
      (3 * k + 1) * catalan (3 * k) * (∏ j ∈ Finset.range k, (3 * j + 1) * (3 * j + 2)) ^ 2 *
          (3 ^ (2 * k) * k.factorial ^ 2) =
        (2 * k).choose k * (∏ j ∈ Finset.range (2 * k), (3 * j + 1) * (3 * j + 2)) *
          (3 ^ (2 * k) * k.factorial ^ 2) := by
    rw [hcat]
    calc
      (6 * k).choose (3 * k) * (∏ j ∈ Finset.range k, (3 * j + 1) * (3 * j + 2)) ^ 2 *
          (3 ^ (2 * k) * k.factorial ^ 2)
      _ = (6 * k).choose (3 * k) *
            (3 ^ k * k.factorial * ∏ j ∈ Finset.range k, (3 * j + 1) * (3 * j + 2)) *
            (3 ^ k * k.factorial * ∏ j ∈ Finset.range k, (3 * j + 1) * (3 * j + 2)) := by
          rw [show 2 * k = k + k by omega, pow_add]; ring
      _ = 3 ^ (2 * k) * ((2 * k).choose k * k.factorial * k.factorial) *
            ∏ j ∈ Finset.range (2 * k), (3 * j + 1) * (3 * j + 2) := h1
      _ = (2 * k).choose k * (∏ j ∈ Finset.range (2 * k), (3 * j + 1) * (3 * j + 2)) *
            (3 ^ (2 * k) * k.factorial ^ 2) := by ring
  have hnz : 3 ^ (2 * k) * k.factorial ^ 2 ≠ 0 := by positivity
  have hnat := Nat.mul_right_cancel (Nat.pos_of_ne_zero hnz) hmul
  have hz :
      (3 * (k : ZMod 9) + 1) * (catalan (3 * k) : ZMod 9) *
          (∏ j ∈ Finset.range k, ((3 * j + 1) * (3 * j + 2) : ZMod 9)) ^ 2 =
        ((2 * k).choose k : ZMod 9) *
          (∏ j ∈ Finset.range (2 * k), ((3 * j + 1) * (3 * j + 2) : ZMod 9)) := by
    have := congrArg (Nat.cast : ℕ → ZMod 9) hnat
    push_cast at this
    exact this
  rw [prod_triple_mod_nine k, prod_triple_mod_nine (2 * k), pow_mul] at hz
  have h2sq : ((2 : ZMod 9) ^ k) ^ 2 = (4 : ZMod 9) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4k : (4 : ZMod 9) ^ k = 3 * (k : ZMod 9) + 1 := by
    simpa using four_pow_mod_nine k
  rw [h2sq, ← h4k] at hz
  have hz2 := congrArg (· * (7 : ZMod 9) ^ (2 * k)) hz
  have h47 : (4 : ZMod 9) * 7 = 1 := by decide
  have hpow47 : ∀ m : ℕ, (4 : ZMod 9) ^ m * (7 : ZMod 9) ^ m = 1 := fun m => by
    rw [← mul_pow, h47, one_pow]
  calc
    (catalan (3 * k) : ZMod 9)
      = (catalan (3 * k) : ZMod 9) * ((4 : ZMod 9) ^ k * (7 : ZMod 9) ^ k) *
          ((4 : ZMod 9) ^ k * (7 : ZMod 9) ^ k) := by rw [hpow47 k]; ring
    _ = ((4 : ZMod 9) ^ k * (catalan (3 * k) : ZMod 9) * (4 : ZMod 9) ^ k) *
          (7 : ZMod 9) ^ (2 * k) := by rw [show 2 * k = k + k by omega, pow_add]; ring
    _ = ((2 * k).choose k : ZMod 9) * (4 : ZMod 9) ^ k * (7 : ZMod 9) ^ (2 * k) := hz2
    _ = ((2 * k).choose k : ZMod 9) * ((4 : ZMod 9) ^ k * (7 : ZMod 9) ^ k) *
          (7 : ZMod 9) ^ k := by rw [show 2 * k = k + k by omega, pow_add]; ring
    _ = ((2 * k).choose k * 7 ^ k : ZMod 9) := by rw [hpow47 k]; push_cast; ring

private lemma digitalRoot_eq_of_zmod {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (a : ZMod 9) = (b : ZMod 9)) : digitalRoot a = digitalRoot b := by
  have hmod : a % 9 = b % 9 := by
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using this
  simp only [digitalRoot, ha.ne', hb.ne', ↓reduceIte]
  omega

private noncomputable def cCoeff : ℕ → ℝ
  | 0 => 1
  | m + 1 => -(catalan m : ℝ) / (2 * (4 : ℝ) ^ m)

private lemma cCoeff_neg {m : ℕ} (hm : 1 ≤ m) : cCoeff m < 0 := by
  rcases m with _ | m
  · omega
  · simp only [cCoeff]
    have hc : (0 : ℝ) < catalan m := by exact_mod_cast catalan_pos' m
    have hd : (0 : ℝ) < 2 * (4 : ℝ) ^ m := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hd

private lemma sum_cCoeff (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), cCoeff m = ((2 * k).choose k : ℝ) / (4 : ℝ) ^ k := by
  induction k with
  | zero => simp [cCoeff]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cCoeff]
    have h1 : ((k + 1 : ℕ) : ℝ) * (catalan k : ℝ) = ((2 * k).choose k : ℝ) := by
      exact_mod_cast succ_mul_catalan k
    have h2nat : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
    have h2 : ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      exact_mod_cast h2nat
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : 4 * ((2 * k).choose k : ℝ) - ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (catalan k : ℝ) := by
      apply mul_left_cancel₀ hk1
      push_cast at h1 h2 ⊢
      linarith
    rw [pow_succ]
    field_simp
    linarith

private lemma sum_abs_cCoeff_le (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), |cCoeff m| ≤ 2 := by
  rw [Finset.sum_range_succ']
  have h0 : |cCoeff 0| = 1 := by simp [cCoeff]
  rw [h0]
  have hneg : ∑ m ∈ Finset.range k, |cCoeff (m + 1)| =
      - ∑ m ∈ Finset.range k, cCoeff (m + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact abs_of_nonpos (le_of_lt (cCoeff_neg (by omega)))
  have hsplit : ∑ m ∈ Finset.range (k + 1), cCoeff m =
      1 + ∑ m ∈ Finset.range k, cCoeff (m + 1) := by
    rw [Finset.sum_range_succ']
    simp [cCoeff, add_comm]
  rw [hneg]
  have hpos : 0 ≤ ∑ m ∈ Finset.range (k + 1), cCoeff m := by
    rw [sum_cCoeff]
    positivity
  linarith

private lemma conv_cCoeff (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), cCoeff i * cCoeff (d - i) =
      if d = 0 then 1 else if d = 1 then -1 else 0 := by
  rcases d with _ | _ | m
  · simp [cCoeff]
  · simp only [cCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self]
    simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : cCoeff 0 = 1 := rfl
    simp only [Nat.sub_self, Nat.sub_zero, h0, one_mul, mul_one]
    have hsum :
        ∑ i ∈ Finset.range (m + 1), cCoeff (i + 1) * cCoeff (m + 2 - (i + 1)) =
          (catalan (m + 1) : ℝ) / ((4 : ℝ) ^ (m + 1)) := by
      have hcongr :
          ∑ i ∈ Finset.range (m + 1), cCoeff (i + 1) * cCoeff (m + 2 - (i + 1)) =
            ∑ i ∈ Finset.range (m + 1),
              ((catalan i : ℝ) * (catalan (m - i) : ℝ)) / (4 * (4 : ℝ) ^ m) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 2 - (i + 1) = (m - i) + 1 by omega]
        simp only [cCoeff]
        have hpow : (4 : ℝ) ^ i * (4 : ℝ) ^ (m - i) = (4 : ℝ) ^ m := by
          rw [← pow_add, show i + (m - i) = m by omega]
        rw [div_mul_div_comm, neg_mul_neg]
        congr 1
        calc
          2 * (4 : ℝ) ^ i * (2 * (4 : ℝ) ^ (m - i))
            = 4 * ((4 : ℝ) ^ i * (4 : ℝ) ^ (m - i)) := by ring
          _ = 4 * (4 : ℝ) ^ m := by rw [hpow]
      rw [hcongr, ← Finset.sum_div]
      have hcat_nat : ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) = catalan (m + 1) := by
        rw [catalan_succ m, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (m - i))]
      have hcat : ∑ i ∈ Finset.range (m + 1), (catalan i : ℝ) * (catalan (m - i) : ℝ) =
          (catalan (m + 1) : ℝ) := by
        exact_mod_cast hcat_nat
      rw [hcat, pow_succ]
      ring
    rw [hsum]
    simp only [cCoeff, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [if_neg (by omega)]
    ring

private noncomputable def taylorPoly (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), cCoeff m * x ^ m

private lemma taylorPoly_sq_sub_eq (k : ℕ) (x : ℝ) :
    (taylorPoly (k + 1) x) ^ 2 - (1 - x) =
      ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
        if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0 := by
  have hsq : (taylorPoly (k + 1) x) ^ 2 =
      ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
        cCoeff i * cCoeff j * x ^ (i + j) := by
    rw [taylorPoly, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hsplit :
      ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          cCoeff i * cCoeff j * x ^ (i + j) =
        (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          if i + j ≤ k + 1 then cCoeff i * cCoeff j * x ^ (i + j) else 0) +
        (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i + j ≤ k + 1
    · have h2 : ¬ k + 2 ≤ i + j := by omega
      simp [h, h2]
    · have h2 : k + 2 ≤ i + j := by omega
      simp [h, h2]
  have hlow :
      (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
        if i + j ≤ k + 1 then cCoeff i * cCoeff j * x ^ (i + j) else 0) = 1 - x := by
    have hleft :
        (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          if i + j ≤ k + 1 then cCoeff i * cCoeff j * x ^ (i + j) else 0) =
        ∑ p ∈ (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 + p.2 ≤ k + 1),
          cCoeff p.1 * cCoeff p.2 * x ^ (p.1 + p.2) := by
      rw [Finset.sum_filter, ← Finset.sum_product']
    have hright :
        (∑ d ∈ Finset.range (k + 2),
          (∑ i ∈ Finset.range (d + 1), cCoeff i * cCoeff (d - i)) * x ^ d) =
        ∑ q ∈ (Finset.range (k + 2)).sigma (fun d => Finset.range (d + 1)),
          cCoeff q.2 * cCoeff (q.1 - q.2) * x ^ q.1 := by
      simp_rw [Finset.sum_mul, Finset.sum_sigma']
    have hbij :
        ∑ p ∈ (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter (fun p => p.1 + p.2 ≤ k + 1),
          cCoeff p.1 * cCoeff p.2 * x ^ (p.1 + p.2) =
        ∑ q ∈ (Finset.range (k + 2)).sigma (fun d => Finset.range (d + 1)),
          cCoeff q.2 * cCoeff (q.1 - q.2) * x ^ q.1 := by
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · intro p1 _ p2 _ heq
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff] at heq
        have h1 : _ = _ := heq.1
        have h2 : _ = _ := eq_of_heq heq.2
        ext <;> dsimp at h1 h2 ⊢ <;> omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨(q.2, q.1 - q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · ext <;> simp <;> omega
      · intro p _
        simp only [Nat.add_sub_cancel_left]
    rw [hleft, hbij, ← hright]
    have hcongr :
        (∑ d ∈ Finset.range (k + 2),
          (∑ i ∈ Finset.range (d + 1), cCoeff i * cCoeff (d - i)) * x ^ d) =
        ∑ d ∈ Finset.range (k + 2),
          (if d = 0 then (1 : ℝ) else if d = 1 then -1 else 0) * x ^ d := by
      refine Finset.sum_congr rfl fun d _ => by rw [conv_cCoeff d]
    rw [hcongr]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero :
        ∑ d ∈ Finset.range k,
          (if d + 1 + 1 = 0 then (1 : ℝ) else if d + 1 + 1 = 1 then -1 else 0) *
            x ^ (d + 1 + 1) = 0 :=
      Finset.sum_eq_zero fun d _ => by simp
    rw [hzero]
    simp
    ring
  linarith [hsq, hsplit, hlow]

private lemma taylorPoly_sq_sub_pos {k : ℕ} {x : ℝ} (hx : 0 < x) :
    1 - x < (taylorPoly k x) ^ 2 := by
  rcases k with _ | k
  · simp [taylorPoly, cCoeff]; linarith
  · have hhi_nonneg : ∀ i ∈ Finset.range (k + 2), ∀ j ∈ Finset.range (k + 2),
        0 ≤ (if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0) := by
      intro i hi j hj
      split_ifs with h
      · have hi1 : 1 ≤ i := by
          simp only [Finset.mem_range] at hj; omega
        have hj1 : 1 ≤ j := by
          simp only [Finset.mem_range] at hi; omega
        have hci := le_of_lt (cCoeff_neg hi1)
        have hcj := le_of_lt (cCoeff_neg hj1)
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hci hcj) (pow_nonneg (le_of_lt hx) _)
      · exact le_rfl
    have hhi_pos : 0 < ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
        if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0 := by
      have hterm : 0 < cCoeff 1 * cCoeff (k + 1) * x ^ (1 + (k + 1)) := by
        have hc1 := cCoeff_neg (m := 1) le_rfl
        have hck := cCoeff_neg (m := k + 1) (by omega)
        exact mul_pos (mul_pos_of_neg_of_neg hc1 hck) (pow_pos hx _)
      have hle1 : (if k + 2 ≤ 1 + (k + 1) then cCoeff 1 * cCoeff (k + 1) * x ^ (1 + (k + 1)) else 0) ≤
          ∑ j ∈ Finset.range (k + 2),
            if k + 2 ≤ 1 + j then cCoeff 1 * cCoeff j * x ^ (1 + j) else 0 :=
        Finset.single_le_sum (fun j hj => hhi_nonneg 1 (Finset.mem_range.mpr (by omega)) j hj)
          (Finset.mem_range.mpr (by omega))
      have hle2 : (∑ j ∈ Finset.range (k + 2),
            if k + 2 ≤ 1 + j then cCoeff 1 * cCoeff j * x ^ (1 + j) else 0) ≤
          ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
            if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0 :=
        Finset.single_le_sum
          (fun i hi => Finset.sum_nonneg fun j hj => hhi_nonneg i hi j hj)
          (Finset.mem_range.mpr (by omega))
      simp only [show k + 2 ≤ 1 + (k + 1) by omega, ↓reduceIte] at hle1
      linarith
    linarith [taylorPoly_sq_sub_eq k x, hhi_pos]

private lemma taylorPoly_sq_sub_le {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (taylorPoly k x) ^ 2 - (1 - x) ≤ 4 * x ^ (k + 1) := by
  rcases k with _ | k
  · simp [taylorPoly, cCoeff]; linarith
  · rw [taylorPoly_sq_sub_eq k x]
    have hbound :
        (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          (if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0)) ≤
        ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          |cCoeff i| * |cCoeff j| * x ^ (k + 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · have hxp : x ^ (i + j) ≤ x ^ (k + 2) := pow_le_pow_of_le_one (le_of_lt hx0) hx1 h
        have habs : cCoeff i * cCoeff j ≤ |cCoeff i| * |cCoeff j| := by
          rw [← abs_mul]; exact le_abs_self _
        exact mul_le_mul habs hxp (pow_nonneg (le_of_lt hx0) _)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg (le_of_lt hx0) _)
    calc
      (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          (if k + 2 ≤ i + j then cCoeff i * cCoeff j * x ^ (i + j) else 0))
        ≤ ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
            |cCoeff i| * |cCoeff j| * x ^ (k + 2) := hbound
      _ = (∑ i ∈ Finset.range (k + 2), |cCoeff i|) ^ 2 * x ^ (k + 2) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul, sq]
      _ ≤ 2 ^ 2 * x ^ (k + 2) := by
          have hs := sum_abs_cCoeff_le (k + 1)
          have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 2), |cCoeff i| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs 2)
            (pow_nonneg (le_of_lt hx0) _)
      _ = 4 * x ^ (k + 1 + 1) := by ring

private lemma taylorPoly_ge_half {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 / 2 ≤ taylorPoly k x := by
  rw [taylorPoly, Finset.sum_range_succ']
  have h0 : cCoeff 0 * x ^ 0 = 1 := by simp [cCoeff]
  rw [h0]
  have hrest :
      - x ≤ ∑ m ∈ Finset.range k, cCoeff (m + 1) * x ^ (m + 1) := by
    have hle : ∑ m ∈ Finset.range k, (-cCoeff (m + 1)) * x ^ (m + 1) ≤
        ∑ m ∈ Finset.range k, (-cCoeff (m + 1)) * x := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hnc : 0 ≤ -cCoeff (m + 1) := neg_nonneg.mpr (le_of_lt (cCoeff_neg (by omega)))
      have hxp : x ^ (m + 1) ≤ x := by
        simpa using pow_le_pow_of_le_one hx0 (by linarith : x ≤ 1) (by omega : 1 ≤ m + 1)
      exact mul_le_mul_of_nonneg_left hxp hnc
    have hsum1 : ∑ m ∈ Finset.range k, (-cCoeff (m + 1)) ≤ 1 := by
      rw [Finset.sum_neg_distrib]
      have hsplit : ∑ m ∈ Finset.range (k + 1), cCoeff m =
          1 + ∑ m ∈ Finset.range k, cCoeff (m + 1) := by
        rw [Finset.sum_range_succ']; simp [cCoeff, add_comm]
      have hpos : 0 ≤ ∑ m ∈ Finset.range (k + 1), cCoeff m := by
        rw [sum_cCoeff]; positivity
      linarith
    calc
      - x = - (1 * x) := by ring
      _ ≤ - ((∑ m ∈ Finset.range k, -cCoeff (m + 1)) * x) := by
          linarith [mul_le_mul_of_nonneg_right hsum1 hx0]
      _ = - ∑ m ∈ Finset.range k, (-cCoeff (m + 1)) * x := by rw [Finset.sum_mul]
      _ ≤ - ∑ m ∈ Finset.range k, (-cCoeff (m + 1)) * x ^ (m + 1) := by linarith
      _ = ∑ m ∈ Finset.range k, cCoeff (m + 1) * x ^ (m + 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
  linarith

private def cInt (k m : ℕ) : ℤ :=
  if m = 0 then (4 : ℤ) ^ (k + 1) else -(catalan (m - 1) : ℤ) * 2 * (4 : ℤ) ^ (k + 1 - m)

private lemma cInt_cast {k m : ℕ} (hm : m ≤ k) :
    (cInt k m : ℝ) = (4 : ℝ) ^ (k + 1) * cCoeff m := by
  rcases m with _ | m
  · simp [cInt, cCoeff]
  · simp only [cInt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, cCoeff]
    push_cast
    have hpow : (4 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k - m) * 4 * (4 : ℝ) ^ m := by
      have : k + 1 = (k - m) + 1 + m := by omega
      rw [this, pow_add, pow_add, pow_one]
    field_simp
    rw [hpow]
    ring

private lemma repeatsInBlock_of_blockDigit (k : ℕ) :
    repeatsInBlock k (blockDigit k) := by
  intro q hq
  refine ⟨q * (2 * k + 4), fun n hn r hr1 hr2 => ?_⟩
  have hq0 : 0 < q := by omega
  have hrn : r ≤ n := by nlinarith
  have hr_ge : 2 * k + 4 ≤ r := by
    have : q * (2 * k + 4) ≤ q * r := hn.trans hr1
    exact Nat.le_of_mul_le_mul_left this hq0
  have hnr_ge : 2 * k + 4 ≤ n - r := by
    have hmul : q * (2 * k + 4) ≤ q * (n - r) := by
      have hadd : q * r + q * (n - r) = q * n := by
        rw [← mul_add, Nat.add_sub_cancel' hrn]
      have h1 : q * r + q * (2 * k + 4) ≤ q * n := by
        calc
          q * r + q * (2 * k + 4) ≤ q * r + n := by omega
          _ ≤ q * n := hr2
      omega
    exact Nat.le_of_mul_le_mul_left hmul hq0
  have hn_pos : 1 ≤ n := by omega
  set x : ℝ := (10 : ℝ)⁻¹ ^ n
  have hx0 : 0 < x := by positivity
  have hx12 : x ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ (10 : ℝ) ^ n := by
      have : (2 : ℝ) ≤ (10 : ℝ) := by norm_num
      exact le_trans this (le_self_pow₀ (by norm_num) (by omega))
    rw [show x = 1 / (10 : ℝ) ^ n by simp [x, one_div]]
    exact one_div_le_one_div_of_le (by norm_num) this
  have hx1 : x ≤ 1 := by linarith
  have hsq_pos : 1 - x < (taylorPoly k x) ^ 2 := taylorPoly_sq_sub_pos hx0
  have hsq_le : (taylorPoly k x) ^ 2 - (1 - x) ≤ 4 * x ^ (k + 1) :=
    taylorPoly_sq_sub_le hx0 hx1
  have hhalf : 1 / 2 ≤ taylorPoly k x := taylorPoly_ge_half (le_of_lt hx0) hx12
  have h1x_pos : 0 < 1 - x := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1x_pos
  have hsqrt_lt : Real.sqrt (1 - x) < taylorPoly k x := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ taylorPoly k x)]
    exact Real.sqrt_lt_sqrt (le_of_lt h1x_pos) hsq_pos
  have hdiff_le : taylorPoly k x - Real.sqrt (1 - x) ≤ 8 * x ^ (k + 1) := by
    have hsum_pos : 1 / 2 ≤ taylorPoly k x + Real.sqrt (1 - x) := by linarith
    have hsq_eq : (taylorPoly k x - Real.sqrt (1 - x)) * (taylorPoly k x + Real.sqrt (1 - x)) =
        (taylorPoly k x) ^ 2 - (1 - x) := by
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (le_of_lt h1x_pos)]
    nlinarith
  have hdiv4 : ∀ m ∈ Finset.range (k + 1), 4 ^ (k + 1) * 10 ∣ 10 ^ ((k - m) * n + r) := by
    intro m _
    have hexp : 2 * (k + 1) + 1 ≤ (k - m) * n + r := by omega
    have h1 : 4 ^ (k + 1) * 10 ∣ 10 ^ (2 * (k + 1) + 1) := by
      rw [show (10 : ℕ) ^ (2 * (k + 1) + 1) = (2 * 5) ^ (2 * (k + 1) + 1) by norm_num, mul_pow]
      rw [show (4 : ℕ) ^ (k + 1) * 10 = 2 ^ (2 * (k + 1) + 1) * 5 by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring]
      exact mul_dvd_mul_left _ (dvd_pow_self 5 (by omega))
    exact dvd_trans h1 (Nat.pow_dvd_pow 10 hexp)
  let M : ℕ → ℕ := fun m => 10 ^ ((k - m) * n + r) / 4 ^ (k + 1)
  have hM_mul : ∀ m ∈ Finset.range (k + 1), 4 ^ (k + 1) * M m = 10 ^ ((k - m) * n + r) := by
    intro m hm
    exact Nat.mul_div_cancel' (dvd_trans (dvd_mul_right _ 10) (hdiv4 m hm))
  have hM_dvd10 : ∀ m ∈ Finset.range (k + 1), 10 ∣ M m := by
    intro m hm
    rcases hdiv4 m hm with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h4nz : 4 ^ (k + 1) ≠ 0 := by positivity
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero h4nz)
    rw [hM_mul m hm, ht]
    ring
  let A : ℤ := ∑ m ∈ Finset.range (k + 1), cInt k m * (M m : ℤ)
  have hA_dvd10 : (10 : ℤ) ∣ A := by
    refine Finset.dvd_sum fun m hm => ?_
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hM_dvd10 m hm)) _
  have hA_real : (A : ℝ) = (10 : ℝ) ^ (k * n + r) * taylorPoly k x := by
    simp only [A, Int.cast_sum, Int.cast_mul, Int.cast_natCast, taylorPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hMr : (M m : ℝ) = (10 : ℝ) ^ ((k - m) * n + r) / (4 : ℝ) ^ (k + 1) := by
      have : (4 : ℝ) ^ (k + 1) * (M m : ℝ) = (10 : ℝ) ^ ((k - m) * n + r) := by
        exact_mod_cast hM_mul m hm
      rw [← this]; field_simp
    rw [cInt_cast hmk, hMr]
    have hpow10 : (10 : ℝ) ^ ((k - m) * n + r) = (10 : ℝ) ^ (k * n + r) * x ^ m := by
      have hkmn : (k - m) * n + r + m * n = k * n + r := by
        calc
          (k - m) * n + r + m * n = ((k - m) + m) * n + r := by ring
          _ = k * n + r := by rw [Nat.sub_add_cancel hmk]
      have hx_eq : x ^ m = ((10 : ℝ) ^ (m * n))⁻¹ := by
        simp only [x, ← inv_pow, ← pow_mul, mul_comm m n]
      rw [hx_eq, ← hkmn, pow_add (10 : ℝ) ((k - m) * n + r) (m * n), mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]
    rw [hpow10]
    field_simp
  have hA_pos : 0 < A := by
    have hr_pos : (0 : ℝ) < (A : ℝ) := by
      rw [hA_real]
      exact mul_pos (by positivity) (by linarith)
    exact_mod_cast hr_pos
  have hA_zmod : (A : ZMod 9) = ((2 * k).choose k * 7 ^ k : ZMod 9) := by
    have hM_zmod : ∀ m ∈ Finset.range (k + 1), (M m : ZMod 9) = (7 : ZMod 9) ^ (k + 1) := by
      intro m hm
      have h1 : ((4 : ZMod 9) ^ (k + 1)) * (M m : ZMod 9) = (10 : ZMod 9) ^ ((k - m) * n + r) := by
        have := congrArg (Nat.cast : ℕ → ZMod 9) (hM_mul m hm)
        push_cast at this
        exact this
      have h10 : (10 : ZMod 9) = 1 := by decide
      rw [h10, one_pow] at h1
      calc
        (M m : ZMod 9)
          = ((7 : ZMod 9) ^ (k + 1) * (4 : ZMod 9) ^ (k + 1)) * (M m : ZMod 9) := by
              rw [← mul_pow, show (7 : ZMod 9) * 4 = 1 by decide, one_pow, one_mul]
        _ = (7 : ZMod 9) ^ (k + 1) * ((4 : ZMod 9) ^ (k + 1) * (M m : ZMod 9)) := by ring
        _ = (7 : ZMod 9) ^ (k + 1) := by rw [h1, mul_one]
    have hcInt_sum : ∑ m ∈ Finset.range (k + 1), cInt k m = 4 * ((2 * k).choose k : ℤ) := by
      have hr : ((∑ m ∈ Finset.range (k + 1), cInt k m : ℤ) : ℝ) =
          ((4 * ((2 * k).choose k : ℤ) : ℤ) : ℝ) := by
        push_cast
        have hcongr : ∑ m ∈ Finset.range (k + 1), (cInt k m : ℝ) =
            ∑ m ∈ Finset.range (k + 1), (4 : ℝ) ^ (k + 1) * cCoeff m :=
          Finset.sum_congr rfl fun m hm => cInt_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        rw [hcongr, ← Finset.mul_sum, sum_cCoeff, pow_succ]
        field_simp
      exact Int.cast_injective hr
    have hcz : ((∑ m ∈ Finset.range (k + 1), cInt k m : ℤ) : ZMod 9) =
        ((4 * ((2 * k).choose k : ℤ) : ℤ) : ZMod 9) := by
      rw [hcInt_sum]
    calc
      (A : ZMod 9)
        = ∑ m ∈ Finset.range (k + 1), (cInt k m : ZMod 9) * (M m : ZMod 9) := by
            simp only [A, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      _ = ∑ m ∈ Finset.range (k + 1), (cInt k m : ZMod 9) * (7 : ZMod 9) ^ (k + 1) := by
            refine Finset.sum_congr rfl fun m hm => by rw [hM_zmod m hm]
      _ = (∑ m ∈ Finset.range (k + 1), (cInt k m : ZMod 9)) * (7 : ZMod 9) ^ (k + 1) := by
            rw [← Finset.sum_mul]
      _ = ((4 * ((2 * k).choose k : ℤ) : ℤ) : ZMod 9) * (7 : ZMod 9) ^ (k + 1) := by
            rw [← Int.cast_sum]; congr 1
      _ = ((2 * k).choose k : ZMod 9) * ((4 : ZMod 9) * 7) * (7 : ZMod 9) ^ k := by
            push_cast; rw [pow_succ]; ring
      _ = ((2 * k).choose k * 7 ^ k : ZMod 9) := by
            rw [show (4 : ZMod 9) * 7 = 1 by decide]; push_cast; ring
  set E : ℝ := (10 : ℝ) ^ (k * n + r) * (Real.sqrt (1 - x) - taylorPoly k x) / 9
  have hval : (10 : ℝ) ^ (k * n + r) * bala n = (A : ℝ) / 9 + E := by
    have hx_inv : 1 / (10 : ℝ) ^ n = x := by simp [x, one_div]
    simp only [bala, hx_inv, E]
    rw [hA_real]
    ring
  have hE_neg : E < 0 := by
    simp only [E]
    have : Real.sqrt (1 - x) - taylorPoly k x < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) this) (by norm_num)
  have hE_gt : -1 / 9 < E := by
    have hpow : (10 : ℝ) ^ (k * n + r) * x ^ (k + 1) = ((10 : ℝ) ^ (n - r))⁻¹ := by
      have h1 : (10 : ℝ) ^ (k * n + r) * x ^ (k + 1) * (10 : ℝ) ^ (n - r) = 1 := by
        simp only [x, ← pow_mul]
        have heq : k * n + r + (n - r) = (k + 1) * n := by
          rw [add_assoc, Nat.add_sub_cancel' hrn, Nat.succ_mul]
        rw [mul_right_comm, ← pow_add, heq, mul_comm (k + 1) n, ← mul_pow,
          mul_inv_cancel₀ (by norm_num), one_pow]
      exact eq_inv_of_mul_eq_one_left h1
    have h10nr : (8 : ℝ) < (10 : ℝ) ^ (n - r) := by
      have h104 : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ (n - r) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (8 : ℝ) < (10 : ℝ) ^ 4 by norm_num]
    have hbound : taylorPoly k x - Real.sqrt (1 - x) ≤ 8 * x ^ (k + 1) := hdiff_le
    have hE_abs : -E ≤ 8 * ((10 : ℝ) ^ (n - r))⁻¹ / 9 := by
      have : -E = (10 : ℝ) ^ (k * n + r) * (taylorPoly k x - Real.sqrt (1 - x)) / 9 := by
        simp only [E]; ring
      rw [this, ← hpow]
      have hmul : (10 : ℝ) ^ (k * n + r) * (taylorPoly k x - Real.sqrt (1 - x)) ≤
          (10 : ℝ) ^ (k * n + r) * (8 * x ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      linarith
    have h8lt : 8 * ((10 : ℝ) ^ (n - r))⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      linarith
    linarith
  set d := blockDigit k
  have hd_range : 1 ≤ d ∧ d ≤ 9 := by
    simp only [d, blockDigit, digitalRoot]
    have hpos : (2 * k).choose k * 7 ^ k ≠ 0 :=
      mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))) (by positivity)
    simp only [hpos, ↓reduceIte]
    omega
  have hd_zmod : (d : ZMod 9) = (A : ZMod 9) := by
    rw [hA_zmod]
    simp only [d, blockDigit, digitalRoot]
    have hpos : 0 < (2 * k).choose k * 7 ^ k :=
      mul_pos (Nat.choose_pos (by omega)) (by positivity)
    simp only [hpos.ne', ↓reduceIte]
    set B := (2 * k).choose k * 7 ^ k
    have hmod : (B - 1) % 9 + 1 ≡ B [MOD 9] := by
      rw [Nat.ModEq]
      omega
    have hz : (((B - 1) % 9 + 1 : ℕ) : ZMod 9) = (B : ZMod 9) :=
      (ZMod.natCast_eq_natCast_iff _ _ 9).mpr hmod
    simpa [B] using hz
  have hdvd9 : (9 : ℤ) ∣ A - (d : ℤ) := by
    change ((9 : ℕ) : ℤ) ∣ A - (d : ℤ)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hd_zmod, sub_self]
  rcases hdvd9 with ⟨Q, hQ⟩
  have hA_eq : A = 9 * Q + (d : ℤ) := by omega
  have hA_ge10 : 10 ≤ A := by
    rcases hA_dvd10 with ⟨m, hm⟩
    omega
  have hQ_pos : 1 ≤ Q := by omega
  simp only [decimalDigit, hval]
  by_cases hd9 : d < 9
  · have hfloor : ⌊(A : ℝ) / 9 + E⌋₊ = Q.toNat := by
      have hAr : (A : ℝ) / 9 + E = (Q.toNat : ℝ) + ((d : ℝ) / 9 + E) := by
        have hQnat : (Q.toNat : ℝ) = (Q : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hQnat]
        have : (A : ℝ) = 9 * (Q : ℝ) + (d : ℝ) := by exact_mod_cast hA_eq
        rw [this]; ring
      rw [hAr, Nat.floor_eq_iff (by
        have : 0 ≤ (Q.toNat : ℝ) := Nat.cast_nonneg _
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_range.1
        linarith)]
      constructor
      · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_range.1
        linarith
      · have : (d : ℝ) ≤ 8 := by exact_mod_cast (by omega : d ≤ 8)
        linarith
    rw [hfloor]
    have hQmod : Q % 10 = (d : ℤ) := by
      have h1 : A % 10 = 0 := Int.emod_eq_zero_of_dvd hA_dvd10
      omega
    have hQnat : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg (by omega)
    omega
  · have hd_eq9 : d = 9 := by omega
    have hA_eq9 : A = 9 * (Q + 1) := by omega
    have hQ1_dvd10 : (10 : ℤ) ∣ Q + 1 := by
      have hcop : IsCoprime (9 : ℤ) 10 := by decide
      have : (10 : ℤ) ∣ 9 * (Q + 1) := by rw [← hA_eq9]; exact hA_dvd10
      exact hcop.symm.dvd_of_dvd_mul_left this
    have hQ1_ge10 : 10 ≤ Q + 1 := by
      rcases hQ1_dvd10 with ⟨m, hm⟩
      omega
    have hfloor : ⌊(A : ℝ) / 9 + E⌋₊ = Q.toNat := by
      have hAr : (A : ℝ) / 9 + E = (Q.toNat : ℝ) + (1 + E) := by
        have hQnat : (Q.toNat : ℝ) = (Q : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hQnat]
        have : (A : ℝ) = 9 * ((Q : ℝ) + 1) := by exact_mod_cast hA_eq9
        rw [this]; ring
      rw [hAr, Nat.floor_eq_iff (by
        have : 0 ≤ (Q.toNat : ℝ) := Nat.cast_nonneg _
        linarith)]
      constructor <;> linarith
    rw [hfloor]
    have hQmod : Q % 10 = 9 := by
      have : (Q + 1) % 10 = 0 := Int.emod_eq_zero_of_dvd hQ1_dvd10
      omega
    have hQnat : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a060011.main := by
  intro k
  refine ⟨repeatsInBlock_of_blockDigit k, ?_⟩
  apply digitalRoot_eq_of_zmod
  · exact mul_pos (Nat.choose_pos (by omega)) (by positivity)
  · exact catalan_pos' (3 * k)
  · simpa using (catalan_three_mul_mod_nine k).symm
