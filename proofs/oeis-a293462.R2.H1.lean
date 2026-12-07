import OMAReductions.R_oeis_a293462_R2
import Mathlib

open private integerMatrix from OMAReductions.R_oeis_a293462_R2

namespace OMA.P_oeis_a293462_R2_H1

open OMA.S_oeis_a293462
open scoped Matrix

abbrev P : ℕ := 65521
abbrev B : ℕ := 36
abbrev N : ℕ := 10000
abbrev BASE : ℕ := 10
abbrev MLEN : ℕ := N - 10
abbrev MASK_LANE : ℕ := (1 <<< B) - 1
abbrev BOUND : ℕ := 70000
abbrev C1 : ℕ := P * BOUND
abbrev C3 : ℕ := 3 * P * BOUND

private instance instFactPrimeP : Fact (Nat.Prime P) := ⟨by norm_num⟩

private lemma two_pow_16_eq_15_zmod : ((2 ^ 16 : ℕ) : ZMod P) = 15 := by decide

private def evalNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[local simp] private lemma evalNat_eq {α : Type} (x : ℕ) (k : ℕ → α) : evalNat x k = k x := by
  cases x <;> rfl

/-! ### Section 1: Packed perfect-power bitmap `buildPP` -/

private def addPowersGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, t, acc =>
    if t > 20003 then acc
    else evalNat (acc ||| (1 <<< (B * t))) fun acc' => addPowersGo m fuel (t * m) acc'

private def addPowers (m acc : ℕ) : ℕ := addPowersGo m 15 (m * m) acc

private def buildPPPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, lo, acc => if lo ≤ 141 then addPowers lo acc else acc
  | d + 1, lo, acc =>
    evalNat (buildPPPow2 d lo acc) fun acc1 =>
    buildPPPow2 d (lo + (1 <<< d)) acc1

private def buildPP : ℕ := buildPPPow2 8 2 0

private lemma testBit_addPowersGo (m fuel t acc i : ℕ) (hm : 1 ≤ m) :
    (addPowersGo m fuel t acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ j < fuel, t * m ^ j ≤ 20003 ∧ i = B * (t * m ^ j) := by
  induction fuel generalizing t acc with
  | zero => simp [addPowersGo]
  | succ fuel ih =>
    unfold addPowersGo
    split_ifs with ht
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨j, _, hle, _⟩)
        · exact h
        · have h1 : t ≤ t * m ^ j := Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero (by positivity))
          omega
    · rw [evalNat_eq, ih (t * m) (acc ||| (1 <<< (B * t)))]
      simp only [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | ⟨hge, hsub⟩) | ⟨j, hj, hle, hi⟩)
        · exact Or.inl h
        · exact Or.inr ⟨0, Nat.succ_pos _, by simp; omega, by simp; omega⟩
        · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_⟩
          · convert hle using 1; ring
          · rw [hi]; ring
      · rintro (h | ⟨j, hj, hle, hi⟩)
        · exact Or.inl (Or.inl h)
        · cases j with
          | zero =>
            simp only [pow_zero, mul_one] at hi
            exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          | succ j =>
            refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, ?_, ?_⟩
            · convert hle using 1; ring
            · rw [hi]; ring

private lemma testBit_buildPPPow2 (d lo acc i : ℕ) (hlo : 2 ≤ lo) :
    (buildPPPow2 d lo acc).testBit i = true ↔
      acc.testBit i = true ∨
        ∃ m, lo ≤ m ∧ m < lo + 2 ^ d ∧ m ≤ 141 ∧
          ∃ j < 15, m ^ (j + 2) ≤ 20003 ∧ i = B * m ^ (j + 2) := by
  induction d generalizing lo acc with
  | zero =>
    unfold buildPPPow2
    split_ifs with hle
    · unfold addPowers
      rw [testBit_addPowersGo lo 15 (lo * lo) acc i (by omega)]
      constructor
      · rintro (h | ⟨j, hj, h2, hi⟩)
        · exact Or.inl h
        · refine Or.inr ⟨lo, le_rfl, by omega, hle, j, hj, ?_, ?_⟩
          · convert h2 using 1; ring
          · convert hi using 2; ring
      · rintro (h | ⟨m, hm1, hm2, _, j, hj, h2, hi⟩)
        · exact Or.inl h
        · have hmeq : m = lo := by omega
          subst hmeq
          refine Or.inr ⟨j, hj, ?_, ?_⟩
          · convert h2 using 1; ring
          · convert hi using 2; ring
    · constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨m, hm1, hm2, hm3, _⟩)
        · exact h
        · omega
  | succ d ih =>
    unfold buildPPPow2
    rw [evalNat_eq, ih (lo + (1 <<< d)) (buildPPPow2 d lo acc) (le_trans hlo (Nat.le_add_right _ _)), ih lo acc hlo]
    have hsh : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    constructor
    · rintro ((h | ⟨m, h1, h2, h3, rest⟩) | ⟨m, h1, h2, h3, rest⟩)
      · exact Or.inl h
      · exact Or.inr ⟨m, h1, by omega, h3, rest⟩
      · exact Or.inr ⟨m, by omega, by omega, h3, rest⟩
    · rintro (h | ⟨m, h1, h2, h3, rest⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hm : m < lo + 2 ^ d
        · exact Or.inl (Or.inr ⟨m, h1, hm, h3, rest⟩)
        · exact Or.inr ⟨m, by omega, by omega, h3, rest⟩

private lemma buildPP_testBit_iff (i : ℕ) :
    buildPP.testBit i = true ↔
      ∃ m k, 2 ≤ m ∧ m ≤ 141 ∧ 2 ≤ k ∧ k ≤ 16 ∧ m ^ k ≤ 20003 ∧ i = B * m ^ k := by
  unfold buildPP
  rw [testBit_buildPPPow2 8 2 0 i (by omega)]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨m, h1, _, h3, j, hj, h4, hi⟩
    exact ⟨m, j + 2, h1, h3, by omega, by omega, h4, hi⟩
  · rintro ⟨m, k, h1, h2, h3, h4, h5, hi⟩
    refine ⟨m, h1, by norm_num; omega, h2, k - 2, by omega, ?_, ?_⟩
    · have : k - 2 + 2 = k := by omega
      rwa [this]
    · have : k - 2 + 2 = k := by omega
      rwa [this]

private lemma buildPP_testBit_mul_iff {s : ℕ} (hs2 : 2 ≤ s) (hsU : s ≤ 20003) :
    buildPP.testBit (B * s) = true ↔ IsPerfectPower s := by
  rw [buildPP_testBit_iff]
  constructor
  · rintro ⟨m, k, _, _, hk, _, _, hi⟩
    exact ⟨m, k, hk, Nat.eq_of_mul_eq_mul_left (by decide : 0 < B) hi.symm⟩
  · rintro ⟨m, k, hk, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra h
      interval_cases m <;> simp [zero_pow (by omega : k ≠ 0)] at hs2
    have hm141 : m ≤ 141 := by
      by_contra h
      have h1 : 142 ≤ m := by omega
      have h2 : 142 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
      have h3 : m ^ 2 ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hk16 : k ≤ 16 := by
      by_contra h
      have h1 : 17 ≤ k := by omega
      have h2 : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h1
      have h3 : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      omega
    exact ⟨m, k, hm2, hm141, hk, hk16, hsU, rfl⟩

/-! ### Section 2: `rawLane` arithmetic and `reduce2` soundness -/

private def rawLane (x k : ℕ) : ℕ := (x >>> (B * k)) % 2 ^ B

private lemma rawLane_lt (x k : ℕ) : rawLane x k < 2 ^ B :=
  Nat.mod_lt _ (by positivity)

private lemma rawLane_testBit (x k b : ℕ) :
    (rawLane x k).testBit b = (decide (b < B) && x.testBit (B * k + b)) := by
  simp [rawLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private lemma rawLane_zero (k : ℕ) : rawLane 0 k = 0 := by
  simp [rawLane]

private lemma rawLane_succ (x k : ℕ) : rawLane x (k + 1) = rawLane (x / 2 ^ B) k := by
  simp only [rawLane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have he : B * (k + 1) = B + B * k := by ring
  rw [he]

private lemma rawLane_zero_idx (x : ℕ) : rawLane x 0 = x % 2 ^ B := by
  simp [rawLane]

private lemma le_of_rawLane_le {x y : ℕ} (h : ∀ k, rawLane y k ≤ rawLane x k) : y ≤ x := by
  induction y using Nat.strong_induction_on generalizing x with
  | _ y ih =>
    by_cases hy : y = 0
    · omega
    · have h0 : y % 2 ^ B ≤ x % 2 ^ B := by simpa [rawLane_zero_idx] using h 0
      have hlt : y / 2 ^ B < y := Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by decide : 1 < 2 ^ B)
      have hdiv : y / 2 ^ B ≤ x / 2 ^ B := ih _ hlt (fun k => by simpa [rawLane_succ] using h (k + 1))
      have hmul : 2 ^ B * (y / 2 ^ B) ≤ 2 ^ B * (x / 2 ^ B) := Nat.mul_le_mul_left _ hdiv
      have hx := Nat.div_add_mod x (2 ^ B)
      have hy' := Nat.div_add_mod y (2 ^ B)
      omega

private lemma rawLane_add {x y : ℕ} (h : ∀ k, rawLane x k + rawLane y k < 2 ^ B) (k : ℕ) :
    rawLane (x + y) k = rawLane x k + rawLane y k := by
  induction k generalizing x y with
  | zero =>
    have h0 := h 0
    simp only [rawLane_zero_idx] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    have h0 := h 0
    simp only [rawLane_zero_idx] at h0
    have hdiv : (x + y) / 2 ^ B = x / 2 ^ B + y / 2 ^ B := by
      rw [Nat.add_div (by positivity : 0 < 2 ^ B)]
      have : ¬ 2 ^ B ≤ x % 2 ^ B + y % 2 ^ B := by omega
      simp [this]
    rw [rawLane_succ, rawLane_succ, rawLane_succ, hdiv]
    exact ih fun j => by simpa [rawLane_succ] using h (j + 1)

private lemma rawLane_sub {x y : ℕ} (h : ∀ k, rawLane y k ≤ rawLane x k) (k : ℕ) :
    rawLane (x - y) k = rawLane x k - rawLane y k := by
  induction k generalizing x y with
  | zero =>
    have h0 : y % 2 ^ B ≤ x % 2 ^ B := by simpa [rawLane_zero_idx] using h 0
    have hdiv : y / 2 ^ B ≤ x / 2 ^ B := le_of_rawLane_le (fun j => by simpa [rawLane_succ] using h (j + 1))
    have hsub : x - y = (x % 2 ^ B - y % 2 ^ B) + 2 ^ B * (x / 2 ^ B - y / 2 ^ B) := by
      have hx := Nat.div_add_mod x (2 ^ B)
      have hy := Nat.div_add_mod y (2 ^ B)
      zify [le_of_rawLane_le h, h0, hdiv] at hx hy ⊢
      linarith
    simp only [rawLane_zero_idx, hsub, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x (by positivity : 0 < 2 ^ B); omega)
  | succ k ih =>
    have h0 : y % 2 ^ B ≤ x % 2 ^ B := by simpa [rawLane_zero_idx] using h 0
    have hdiv : y / 2 ^ B ≤ x / 2 ^ B := le_of_rawLane_le (fun j => by simpa [rawLane_succ] using h (j + 1))
    have hsub : x - y = (x % 2 ^ B - y % 2 ^ B) + 2 ^ B * (x / 2 ^ B - y / 2 ^ B) := by
      have hx := Nat.div_add_mod x (2 ^ B)
      have hy := Nat.div_add_mod y (2 ^ B)
      zify [le_of_rawLane_le h, h0, hdiv] at hx hy ⊢
      linarith
    have hq : (x - y) / 2 ^ B = x / 2 ^ B - y / 2 ^ B := by
      rw [hsub, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B)]
      have hlt : x % 2 ^ B - y % 2 ^ B < 2 ^ B := by
        have := Nat.mod_lt x (by positivity : 0 < 2 ^ B); omega
      simp [Nat.div_eq_of_lt hlt]
    rw [rawLane_succ, rawLane_succ, rawLane_succ, hq]
    exact ih fun j => by simpa [rawLane_succ] using h (j + 1)

private lemma rawLane_mul_left {c x : ℕ} (h : ∀ k, c * rawLane x k < 2 ^ B) (k : ℕ) :
    rawLane (c * x) k = c * rawLane x k := by
  induction k generalizing x with
  | zero =>
    have h0 : c * (x % 2 ^ B) < 2 ^ B := by simpa [rawLane_zero_idx] using h 0
    have heq : c * x = c * (x % 2 ^ B) + 2 ^ B * (c * (x / 2 ^ B)) := by
      calc c * x = c * (2 ^ B * (x / 2 ^ B) + x % 2 ^ B) := by rw [Nat.div_add_mod]
        _ = c * (x % 2 ^ B) + 2 ^ B * (c * (x / 2 ^ B)) := by ring
    simp only [rawLane_zero_idx, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    have h0 : c * (x % 2 ^ B) < 2 ^ B := by simpa [rawLane_zero_idx] using h 0
    have heq : c * x = c * (x % 2 ^ B) + 2 ^ B * (c * (x / 2 ^ B)) := by
      calc c * x = c * (2 ^ B * (x / 2 ^ B) + x % 2 ^ B) := by rw [Nat.div_add_mod]
        _ = c * (x % 2 ^ B) + 2 ^ B * (c * (x / 2 ^ B)) := by ring
    have hq : (c * x) / 2 ^ B = c * (x / 2 ^ B) := by
      rw [heq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B), Nat.div_eq_of_lt h0, zero_add]
    rw [rawLane_succ, rawLane_succ, hq]
    exact ih fun j => by simpa [rawLane_succ] using h (j + 1)

private lemma rawLane_shiftLeft_mul (x s k : ℕ) :
    rawLane (x <<< (B * s)) k = if k < s then 0 else rawLane x (k - s) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [rawLane_testBit, Nat.testBit_shiftLeft]
  split_ifs with hk
  · rw [Nat.zero_testBit]
    by_cases hb : b < B
    · have : ¬ (B * k + b ≥ B * s) := by nlinarith
      simp [hb, this]
    · simp [hb]
  · rw [rawLane_testBit]
    by_cases hb : b < B
    · have hge : B * k + b ≥ B * s := by nlinarith
      have hsub : B * k + b - B * s = B * (k - s) + b := by
        have : s ≤ k := by omega
        zify [this, hge]; ring
      simp [hb, hge, hsub]
    · simp [hb]

private lemma rawLane_shiftLeft_B (x k : ℕ) :
    rawLane (x <<< B) k = if k = 0 then 0 else rawLane x (k - 1) := by
  have h := rawLane_shiftLeft_mul x 1 k
  simpa using h

private lemma rawLane_shiftRight_mul (x s k : ℕ) :
    rawLane (x >>> (B * s)) k = rawLane x (k + s) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [rawLane_testBit, Nat.testBit_shiftRight]
  congr 2; ring

private lemma rawLane_shiftRight_B (x k : ℕ) :
    rawLane (x >>> B) k = rawLane x (k + 1) := by
  have h := rawLane_shiftRight_mul x 1 k
  simpa using h

private lemma rawLane_and_mask_lane (x : ℕ) : (x >>> B) &&& MASK_LANE = rawLane x 1 := by
  have hM : MASK_LANE = 2 ^ B - 1 := by decide
  rw [hM, Nat.and_two_pow_sub_one_eq_mod, rawLane]
  simp

private def shiftVec (x : ℕ) : ℕ := (x >>> (2 * B)) <<< B

private lemma rawLane_shiftVec (x k : ℕ) :
    rawLane (shiftVec x) k = if k = 0 then 0 else rawLane x (k + 1) := by
  unfold shiftVec
  rw [rawLane_shiftLeft_B]
  split_ifs with hk
  · rfl
  · have h2 : 2 * B = B * 2 := by ring
    rw [h2, rawLane_shiftRight_mul]
    congr 1; omega

private lemma rawLane_single (v s k : ℕ) (hv : v < 2 ^ B) :
    rawLane (v <<< (B * s)) k = if k = s then v else 0 := by
  rw [rawLane_shiftLeft_mul]
  by_cases hks : k = s
  · subst hks; simp [rawLane_zero_idx, Nat.mod_eq_of_lt hv]
  · rw [if_neg hks]
    by_cases hlt : k < s
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hge : 1 ≤ k - s := by omega
      have hq : v / 2 ^ (B * (k - s)) = 0 := by
        apply Nat.div_eq_of_lt
        calc v < 2 ^ B := hv
          _ ≤ 2 ^ (B * (k - s)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      simp [rawLane, Nat.shiftRight_eq_div_pow, hq]

private lemma rawLane_or_tag {x tag : ℕ} (hx0 : rawLane x 0 = 0) (htag : tag < 2 ^ B) (k : ℕ) :
    rawLane (x ||| tag) k = if k = 0 then tag else rawLane x k := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [rawLane_testBit, Nat.testBit_lor]
  split_ifs with hk
  · subst hk
    simp only [mul_zero, zero_add]
    have hxb : b < B → x.testBit b = false := by
      intro hb
      have := congrArg (fun n => n.testBit b) hx0
      simpa [rawLane_testBit, hb] using this
    by_cases hb : b < B
    · simp [hb, hxb hb]
    · have htb : tag.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le htag (Nat.pow_le_pow_right (by decide) (by omega : B ≤ b)))
      simp [hb, htb]
  · rw [rawLane_testBit]
    have hge : B ≤ B * k + b := by
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have := Nat.le_mul_of_pos_right B hk1
      omega
    have htb : tag.testBit (B * k + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le htag (Nat.pow_le_pow_right (by decide) hge))
    simp [htb]

private def shrink16 (tag x : ℕ) : ℕ := ((x >>> (2 * B)) <<< B) ||| (tag <<< 16)
private def shrink0 (tag x : ℕ) : ℕ := ((x >>> (2 * B)) <<< B) ||| tag

private def repMaskGo : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, k, cur, curShift, acc =>
    if k == 0 then acc
    else
      evalNat (if k % 2 == 1 then (acc <<< curShift) + cur else acc) fun acc' =>
      evalNat ((cur <<< curShift) + cur) fun cur' =>
      repMaskGo fuel (k / 2) cur' (curShift * 2) acc'

private def repMask (val m : ℕ) : ℕ := repMaskGo 16 m val B 0

private lemma rawLane_repMaskGo (val : ℕ) (hval : val < 2 ^ B) :
    ∀ fuel k s acc m_acc : ℕ,
      k < 2 ^ fuel →
      (∀ j, rawLane acc j = if j < m_acc then val else 0) →
      ∀ cur : ℕ, (∀ j, rawLane cur j = if j < s then val else 0) →
      ∀ j, rawLane (repMaskGo fuel k cur (B * s) acc) j = if j < m_acc + k * s then val else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k s acc m_acc hk hacc cur _ j
    have hk0 : k = 0 := by omega
    subst hk0; simpa [repMaskGo] using hacc j
  | succ fuel ih =>
    intro k s acc m_acc hk hacc cur hcur j
    unfold repMaskGo
    by_cases hk0 : k = 0
    · subst hk0; simp [hacc j]
    · simp only [hk0, beq_iff_eq, ↓reduceIte, evalNat_eq]
      have hcur' : ∀ r, rawLane ((cur <<< (B * s)) + cur) r = if r < 2 * s then val else 0 := by
        intro r
        rw [rawLane_add]
        · rw [rawLane_shiftLeft_mul, hcur, hcur]
          split_ifs <;> omega
        · intro r'
          rw [rawLane_shiftLeft_mul, hcur, hcur]
          split_ifs <;> omega
      have hshift : B * s * 2 = B * (2 * s) := by ring
      rw [hshift]
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hacc' : ∀ r, rawLane ((acc <<< (B * s)) + cur) r = if r < m_acc + s then val else 0 := by
          intro r
          rw [rawLane_add]
          · rw [rawLane_shiftLeft_mul, hacc, hcur]
            split_ifs <;> omega
          · intro r'
            rw [rawLane_shiftLeft_mul, hacc, hcur]
            split_ifs <;> omega
        have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
        have hres := ih (k / 2) (2 * s) _ (m_acc + s) hk2 hacc' _ hcur' j
        have heq : m_acc + s + k / 2 * (2 * s) = m_acc + k * s := by
          have hk' : k = 2 * (k / 2) + 1 := by omega
          calc m_acc + s + k / 2 * (2 * s) = m_acc + (2 * (k / 2) + 1) * s := by ring
            _ = m_acc + k * s := by rw [← hk']
        rwa [heq] at hres
      · simp only [hodd, ↓reduceIte]
        have hk2 : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
        have hres := ih (k / 2) (2 * s) acc m_acc hk2 hacc _ hcur' j
        have heq : m_acc + k / 2 * (2 * s) = m_acc + k * s := by
          have hk' : k = 2 * (k / 2) := by omega
          calc m_acc + k / 2 * (2 * s) = m_acc + 2 * (k / 2) * s := by ring
            _ = m_acc + k * s := by rw [← hk']
        rwa [heq] at hres

private lemma rawLane_repMask {val m : ℕ} (hval : val < 2 ^ B) (hm : m < 2 ^ 16) (j : ℕ) :
    rawLane (repMask val m) j = if j < m then val else 0 := by
  unfold repMask
  have h := rawLane_repMaskGo val hval 16 m 1 0 0 hm (by simp [rawLane_zero]) val
    (by intro r; cases r with | zero => simp [rawLane_zero_idx, Nat.mod_eq_of_lt hval] | succ r =>
        have hlt : val < 2 ^ (B * (r + 1)) := lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide) (by nlinarith))
        simp [rawLane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]) j
  simpa using h

/-! ### Section 3: `reduce2` and `powMod` soundness -/

private def reduce2 (m16 m20 x : ℕ) : ℕ :=
  evalNat x fun x =>
  evalNat ((x &&& m16) + 15 * ((x >>> 16) &&& m20)) fun v1 =>
  (v1 &&& m16) + 15 * ((v1 >>> 16) &&& m20)

private def IsM16 (rem m16 : ℕ) : Prop :=
  (∃ tag < 2 ^ 16, rawLane m16 0 = tag <<< 16) ∧
  (∀ j, rawLane m16 (j + 1) = if j < rem then 0xFFFF else 0)

private def IsM20 (rem m20 : ℕ) : Prop :=
  (rawLane m20 0 < 2 ^ 16) ∧
  (∀ j, rawLane m20 (j + 1) = if j < rem then 0xFFFFF else 0)

private lemma rawLane_and_m16 {rem m16 x : ℕ} (hm : IsM16 rem m16) (hx0 : rawLane x 0 < 2 ^ 16) (k : ℕ) :
    rawLane (x &&& m16) k = match k with
      | 0 => 0
      | j + 1 => if j < rem then rawLane x (j + 1) % 2 ^ 16 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [rawLane_testBit, Nat.testBit_and]
  cases k with
  | zero =>
    rw [Nat.zero_testBit]
    by_cases hb : b < B
    · simp only [mul_zero, zero_add, hb, decide_true, Bool.true_and]
      by_cases hb16 : b < 16
      · obtain ⟨tag, _, htag⟩ := hm.1
        have hmb : m16.testBit b = false := by
          have := congrArg (fun n => n.testBit b) htag
          rw [rawLane_testBit, Nat.testBit_shiftLeft] at this
          have hnot : ¬ (b ≥ 16) := by omega
          simpa [hb, hnot] using this
        simp [hmb]
      · have hxb : x.testBit b = false := by
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx0 (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ b)))
          rw [rawLane_testBit] at this
          simpa [hb] using this
        simp [hxb]
    · simp [hb]
  | succ j =>
    dsimp only
    have hmj := hm.2 j
    split_ifs with hj
    · rw [if_pos hj] at hmj
      rw [Nat.testBit_mod_two_pow, rawLane_testBit]
      by_cases hb : b < B
      · have hmb : m16.testBit (B * (j + 1) + b) = decide (b < 16) := by
          have := congrArg (fun n => n.testBit b) hmj
          rw [rawLane_testBit] at this
          have h16 : (0xFFFF : ℕ).testBit b = decide (b < 16) := by
            have : (0xFFFF : ℕ) = 2 ^ 16 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one]
          simpa [hb, h16] using this
        simp [hb, hmb, Bool.and_comm]
      · have hB : B = 36 := rfl
        have hb16 : ¬ (b < 16) := by omega
        simp [hb, hb16]
    · rw [if_neg hj] at hmj
      rw [Nat.zero_testBit]
      by_cases hb : b < B
      · have hmb : m16.testBit (B * (j + 1) + b) = false := by
          have := congrArg (fun n => n.testBit b) hmj
          simpa [rawLane_testBit, hb] using this
        simp [hb, hmb]
      · simp [hb]

private lemma rawLane_shr16_and_m20 {rem m20 x : ℕ} (hm : IsM20 rem m20) (hx0 : rawLane x 0 < 2 ^ 16) (k : ℕ) :
    rawLane ((x >>> 16) &&& m20) k = match k with
      | 0 => 0
      | j + 1 => if j < rem then rawLane x (j + 1) / 2 ^ 16 else 0 := by
  have hB : B = 36 := rfl
  apply Nat.eq_of_testBit_eq
  intro b
  rw [rawLane_testBit, Nat.testBit_and, Nat.testBit_shiftRight]
  cases k with
  | zero =>
    rw [Nat.zero_testBit]
    by_cases hb : b < B
    · simp only [mul_zero, zero_add, hb, decide_true, Bool.true_and]
      by_cases hb16 : b < 16
      · have hb' : 16 + b < B := by omega
        have hxb : x.testBit (16 + b) = false := by
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx0 (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ 16 + b)))
          rw [rawLane_testBit] at this
          simpa [hb'] using this
        simp [hxb]
      · have hmb : m20.testBit b = false := by
          have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm.1 (Nat.pow_le_pow_right (by decide) (by omega : 16 ≤ b)))
          rw [rawLane_testBit] at this
          simpa [hb] using this
        simp [hmb]
    · simp [hb]
  | succ j =>
    dsimp only
    have hmj := hm.2 j
    split_ifs with hj
    · rw [if_pos hj] at hmj
      rw [Nat.testBit_div_two_pow, rawLane_testBit]
      by_cases hb20 : b < 20
      · have hb : b < B := by omega
        have hb16 : b + 16 < B := by omega
        have hmb : m20.testBit (B * (j + 1) + b) = true := by
          have := congrArg (fun n => n.testBit b) hmj
          rw [rawLane_testBit] at this
          have h20 : (0xFFFFF : ℕ).testBit b = true := by
            have : (0xFFFFF : ℕ) = 2 ^ 20 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one]; simpa using hb20
          simpa [hb, h20] using this
        have heq : 16 + (B * (j + 1) + b) = B * (j + 1) + (b + 16) := by ring
        simp [hb, hb16, hmb, heq]
      · by_cases hb : b < B
        · have hmb : m20.testBit (B * (j + 1) + b) = false := by
            have := congrArg (fun n => n.testBit b) hmj
            rw [rawLane_testBit] at this
            have h20 : (0xFFFFF : ℕ).testBit b = false := by
              have : (0xFFFFF : ℕ) = 2 ^ 20 - 1 := by decide
              rw [this, Nat.testBit_two_pow_sub_one]; simpa using hb20
            simpa [hb, h20] using this
          have hnot : ¬ (b + 16 < B) := by omega
          simp [hb, hmb, hnot]
        · have hnot : ¬ (b + 16 < B) := by omega
          simp [hb, hnot]
    · rw [if_neg hj] at hmj
      rw [Nat.zero_testBit]
      by_cases hb : b < B
      · have hmb : m20.testBit (B * (j + 1) + b) = false := by
          have := congrArg (fun n => n.testBit b) hmj
          simpa [rawLane_testBit, hb] using this
        simp [hb, hmb]
      · simp [hb]

private lemma zmod_reduce1_eq (n : ℕ) :
    ((n % 2 ^ 16 + 15 * (n / 2 ^ 16) : ℕ) : ZMod P) = (n : ZMod P) := by
  have h15 : (15 : ZMod P) = ((2 ^ 16 : ℕ) : ZMod P) := two_pow_16_eq_15_zmod.symm
  calc ((n % 2 ^ 16 + 15 * (n / 2 ^ 16) : ℕ) : ZMod P)
      = ((n % 2 ^ 16 : ℕ) : ZMod P) + (15 : ZMod P) * ((n / 2 ^ 16 : ℕ) : ZMod P) := by push_cast; rfl
    _ = ((n % 2 ^ 16 : ℕ) : ZMod P) + ((2 ^ 16 : ℕ) : ZMod P) * ((n / 2 ^ 16 : ℕ) : ZMod P) := by rw [h15]
    _ = ((n % 2 ^ 16 + 2 ^ 16 * (n / 2 ^ 16) : ℕ) : ZMod P) := by push_cast; rfl
    _ = (n : ZMod P) := congrArg Nat.cast (Nat.mod_add_div n (2 ^ 16))

private lemma reduce2_spec {rem m16 m20 x : ℕ}
    (hm16 : IsM16 rem m16) (hm20 : IsM20 rem m20) (hx0 : rawLane x 0 < 2 ^ 16) :
    rawLane (reduce2 m16 m20 x) 0 = 0 ∧
    (∀ j < rem, rawLane (reduce2 m16 m20 x) (j + 1) < BOUND ∧
      (rawLane (reduce2 m16 m20 x) (j + 1) : ZMod P) = (rawLane x (j + 1) : ZMod P)) ∧
    (∀ j ≥ rem, rawLane (reduce2 m16 m20 x) (j + 1) = 0) := by
  unfold reduce2
  rw [evalNat_eq, evalNat_eq]
  have h2B : 2 ^ B = 68719476736 := by decide
  have hBD : BOUND = 70000 := rfl
  set v1 := (x &&& m16) + 15 * ((x >>> 16) &&& m20)
  have hv1_mul : ∀ k, rawLane (15 * ((x >>> 16) &&& m20)) k = 15 * rawLane ((x >>> 16) &&& m20) k := by
    apply rawLane_mul_left
    intro k
    rw [rawLane_shr16_and_m20 hm20 hx0 k]
    cases k with
    | zero => norm_num
    | succ j =>
      dsimp only
      split_ifs
      · have hlt := rawLane_lt x (j + 1)
        have : rawLane x (j + 1) / 2 ^ 16 < 2 ^ 20 := by omega
        omega
      · norm_num
  have hv1_lane : ∀ k, rawLane v1 k = match k with
      | 0 => 0
      | j + 1 => if j < rem then rawLane x (j + 1) % 2 ^ 16 + 15 * (rawLane x (j + 1) / 2 ^ 16) else 0 := by
    intro k
    dsimp only [v1]
    rw [rawLane_add]
    · rw [rawLane_and_m16 hm16 hx0 k, hv1_mul k, rawLane_shr16_and_m20 hm20 hx0 k]
      cases k with
      | zero => rfl
      | succ j => dsimp only; split_ifs <;> simp
    · intro k'
      rw [rawLane_and_m16 hm16 hx0 k', hv1_mul k', rawLane_shr16_and_m20 hm20 hx0 k']
      cases k' with
      | zero => norm_num
      | succ j =>
        dsimp only
        split_ifs
        · have hlt := rawLane_lt x (j + 1)
          have h1 : rawLane x (j + 1) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by positivity)
          have h2 : rawLane x (j + 1) / 2 ^ 16 < 2 ^ 20 := by omega
          omega
        · norm_num
  have hv1_0 : rawLane v1 0 < 2 ^ 16 := by rw [hv1_lane 0]; norm_num
  have hv1_bd : ∀ j < rem, rawLane v1 (j + 1) < 2 ^ 16 + 15 * 2 ^ 20 := by
    intro j hj
    rw [hv1_lane (j + 1)]; dsimp only; rw [if_pos hj]
    have hlt := rawLane_lt x (j + 1)
    have h1 : rawLane x (j + 1) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by positivity)
    have h2 : rawLane x (j + 1) / 2 ^ 16 < 2 ^ 20 := by omega
    omega
  have hv2_mul : ∀ k, rawLane (15 * ((v1 >>> 16) &&& m20)) k = 15 * rawLane ((v1 >>> 16) &&& m20) k := by
    apply rawLane_mul_left
    intro k
    rw [rawLane_shr16_and_m20 hm20 hv1_0 k]
    cases k with
    | zero => norm_num
    | succ j =>
      dsimp only
      split_ifs with hj
      · have := hv1_bd j hj; omega
      · norm_num
  have hv2_lane : ∀ k, rawLane ((v1 &&& m16) + 15 * ((v1 >>> 16) &&& m20)) k = match k with
      | 0 => 0
      | j + 1 => if j < rem then rawLane v1 (j + 1) % 2 ^ 16 + 15 * (rawLane v1 (j + 1) / 2 ^ 16) else 0 := by
    intro k
    rw [rawLane_add]
    · rw [rawLane_and_m16 hm16 hv1_0 k, hv2_mul k, rawLane_shr16_and_m20 hm20 hv1_0 k]
      cases k with
      | zero => rfl
      | succ j => dsimp only; split_ifs <;> simp
    · intro k'
      rw [rawLane_and_m16 hm16 hv1_0 k', hv2_mul k', rawLane_shr16_and_m20 hm20 hv1_0 k']
      cases k' with
      | zero => norm_num
      | succ j =>
        dsimp only
        split_ifs with hj
        · have := hv1_bd j hj
          have h1 : rawLane v1 (j + 1) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by positivity)
          omega
        · norm_num
  refine ⟨by rw [hv2_lane 0], ?_, ?_⟩
  · intro j hj
    rw [hv2_lane (j + 1)]; dsimp only; rw [if_pos hj]
    refine ⟨?_, ?_⟩
    · have := hv1_bd j hj
      have h1 : rawLane v1 (j + 1) % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by positivity)
      omega
    · rw [zmod_reduce1_eq, hv1_lane (j + 1)]; dsimp only; rw [if_pos hj, zmod_reduce1_eq]
  · intro j hj
    rw [hv2_lane (j + 1)]; dsimp only; rw [if_neg (by omega)]

private def powModGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp == 0 then acc
    else
      evalNat (if exp % 2 == 1 then (acc * base) % P else acc) fun acc' =>
      evalNat ((base * base) % P) fun base' =>
      powModGo fuel base' (exp / 2) acc'

private def powMod (a e : ℕ) : ℕ := powModGo 17 (a % P) e 1

private lemma powModGo_lt (fuel base exp acc : ℕ) (hacc : acc < P) :
    powModGo fuel base exp acc < P := by
  induction fuel generalizing base exp acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold powModGo
    by_cases he0 : exp = 0
    · simp [he0, hacc]
    · simp only [he0, beq_iff_eq, ↓reduceIte, evalNat_eq]
      apply ih
      by_cases hodd : exp % 2 = 1
      · simp [hodd, Nat.mod_lt _ (by decide : 0 < P)]
      · simp [hodd, hacc]

private lemma powModGo_zmod (fuel base exp acc : ℕ) (hexp : exp < 2 ^ fuel) :
    (powModGo fuel base exp acc : ZMod P) = (acc : ZMod P) * (base : ZMod P) ^ exp := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he0 : exp = 0 := by omega
    subst he0; simp [powModGo]
  | succ fuel ih =>
    unfold powModGo
    by_cases he0 : exp = 0
    · subst he0; simp
    · simp only [he0, beq_iff_eq, ↓reduceIte, evalNat_eq]
      have hexp2 : exp / 2 < 2 ^ fuel := by rw [pow_succ] at hexp; omega
      rw [ih _ (exp / 2) _ hexp2]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have h1 : (((acc * base) % P : ℕ) : ZMod P) = (acc : ZMod P) * (base : ZMod P) := by
          rw [ZMod.natCast_mod]; push_cast; rfl
        have h2 : (((base * base) % P : ℕ) : ZMod P) = (base : ZMod P) ^ 2 := by
          rw [ZMod.natCast_mod]; push_cast; ring
        rw [h1, h2, ← pow_mul]
        have heq : 2 * (exp / 2) + 1 = exp := by omega
        calc (acc : ZMod P) * (base : ZMod P) * (base : ZMod P) ^ (2 * (exp / 2))
            = (acc : ZMod P) * (base : ZMod P) ^ (2 * (exp / 2) + 1) := by rw [pow_succ]; ring
          _ = (acc : ZMod P) * (base : ZMod P) ^ exp := by rw [heq]
      · simp only [hodd, ↓reduceIte]
        have h2 : (((base * base) % P : ℕ) : ZMod P) = (base : ZMod P) ^ 2 := by
          rw [ZMod.natCast_mod]; push_cast; ring
        rw [h2, ← pow_mul]
        have heq : 2 * (exp / 2) = exp := by omega
        rw [heq]

private lemma powMod_inv {a : ℕ} (ha : (a : ZMod P) ≠ 0) :
    powMod a (P - 2) < P ∧ (powMod a (P - 2) : ZMod P) = (a : ZMod P)⁻¹ := by
  refine ⟨powModGo_lt 17 (a % P) (P - 2) 1 (by norm_num), ?_⟩
  unfold powMod
  rw [powModGo_zmod 17 (a % P) (P - 2) 1 (by norm_num), Nat.cast_one, one_mul, ZMod.natCast_mod]
  have hmul : (a : ZMod P) * (a : ZMod P) ^ (P - 2) = 1 := by
    have h1 : (a : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
    have hexp : P - 1 = (P - 2) + 1 := by norm_num
    rw [hexp, pow_succ'] at h1
    exact h1
  exact (mul_left_cancel₀ ha (by rw [hmul, mul_inv_cancel₀ ha])).symm

/-! ### Section 4: Matrix reduction and small base cases `n ≤ 10` -/

private def hFun (s : ℕ) : ZMod P :=
  if buildPP.testBit (B * s) then 1 else 0

private def matM (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod P) :=
  Matrix.of fun i j => (if i = j then (6009 : ZMod P) else 0) - hFun (i.val + j.val + 2)

private lemma matM_symm (n : ℕ) : (matM n)ᵀ = matM n := by
  ext i j
  simp only [Matrix.transpose_apply, matM, Matrix.of_apply, eq_comm, add_comm]

private lemma eval_charpoly_eq_det (n : ℕ) (hn : n ≤ N) :
    ((integerMatrix n).charpoly.map (Int.castRingHom (ZMod P))).eval 6009 = (matM n).det := by
  have hN : N = 10000 := rfl
  have hmap : (integerMatrix n).map (Int.castRingHom (ZMod P)) =
      Matrix.of fun (i j : Fin n) => hFun (i.val + j.val + 2) := by
    classical
    ext i j
    simp only [integerMatrix, Matrix.map_apply, Matrix.of_apply, hFun]
    have hiff := buildPP_testBit_mul_iff (s := i.val + j.val + 2) (by omega) (by omega)
    by_cases hp : buildPP.testBit (B * (i.val + j.val + 2)) = true
    · simp [hp, hiff.mp hp]
    · have hnp : ¬ IsPerfectPower (i.val + j.val + 2) := fun h => hp (hiff.mpr h)
      simp [hp, hnp]
  rw [← Matrix.charpoly_map, hmap, Matrix.eval_charpoly]
  apply congrArg Matrix.det
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, matM]

private lemma small_pp_eq :
    ∀ s : Fin 22, buildPP.testBit (B * s.val) =
      (s.val == 4 || s.val == 8 || s.val == 9 || s.val == 16) := by
  decide +kernel

private def shortEntry (i j : ℕ) : ℕ :=
  let s := i + j + 2
  let h := if s == 4 || s == 8 || s == 9 || s == 16 then 1 else 0
  if i == j then 6009 - h else if h == 1 then P - 1 else 0

private lemma matM_entry_eq_short {n : ℕ} (hn : n ≤ 10) (i j : Fin n) :
    matM n i j = (shortEntry i.val j.val : ZMod P) := by
  have hs : i.val + j.val + 2 < 22 := by omega
  have hpp := small_pp_eq ⟨i.val + j.val + 2, hs⟩
  change buildPP.testBit (B * (i.val + j.val + 2)) =
    (i.val + j.val + 2 == 4 || i.val + j.val + 2 == 8 ||
      i.val + j.val + 2 == 9 || i.val + j.val + 2 == 16) at hpp
  simp only [matM, Matrix.of_apply, hFun, hpp, shortEntry]
  set b := (i.val + j.val + 2 == 4 || i.val + j.val + 2 == 8 ||
    i.val + j.val + 2 == 9 || i.val + j.val + 2 == 16)
  by_cases hij : i = j
  · subst hij
    cases b <;> (simp; try decide)
  · have hne : (i.val == j.val) = false := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [this]
    cases b <;> (simp [hij, hne]; try decide)

private def checkMatMul (n : ℕ) (inv : Array ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      let dot := (List.range n).foldl
        (fun acc r => (acc + shortEntry i r * inv.getD (r * n + j) 0) % P) 0
      dot == (if i == j then 1 else 0)

private lemma foldl_mod_zmod (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (fun a r => (a + f r) % P) acc : ℕ) : ZMod P) =
        (acc : ZMod P) + (l.map fun r => (f r : ZMod P)).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, ZMod.natCast_mod]
    push_cast; ring

private lemma sum_range_eq_list_map_sum (f : ℕ → ZMod P) (m : ℕ) :
    ∑ r ∈ Finset.range m, f r = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private lemma checkMatMul_sound {n : ℕ} (hn : n ≤ 10) (inv : Array ℕ)
    (hok : checkMatMul n inv = true) :
    matM n * Matrix.of (fun i j : Fin n => (inv.getD (i.val * n + j.val) 0 : ZMod P)) = 1 := by
  ext i j
  unfold checkMatMul at hok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  have hij := hok i.val i.isLt j.val j.isLt
  have hcast : (((List.range n).foldl
      (fun acc r => (acc + shortEntry i.val r * inv.getD (r * n + j.val) 0) % P) 0 : ℕ) : ZMod P) =
      ((if i.val = j.val then 1 else 0 : ℕ) : ZMod P) := by rw [hij]
  rw [foldl_mod_zmod, Nat.cast_zero, zero_add] at hcast
  rw [Matrix.mul_apply]
  have hsum : (∑ r : Fin n, matM n i r * Matrix.of (fun a b : Fin n => (inv.getD (a.val * n + b.val) 0 : ZMod P)) r j) =
      ((List.range n).map fun r => ((shortEntry i.val r * inv.getD (r * n + j.val) 0 : ℕ) : ZMod P)).sum := by
    rw [← sum_range_eq_list_map_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun r => ((shortEntry i.val r * inv.getD (r * n + j.val) 0 : ℕ) : ZMod P)) n]
    apply Finset.sum_congr rfl; intro r _
    rw [matM_entry_eq_short hn i r, Matrix.of_apply]; push_cast; rfl
  rw [hsum, hcast, Matrix.one_apply]
  by_cases he : i = j
  · subst he; simp
  · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp [he, hne]

private lemma det_ne_zero_of_right_inv {n : ℕ} {X Y : Matrix (Fin n) (Fin n) (ZMod P)}
    (h : X * Y = 1) : X.det ≠ 0 := by
  intro hz
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private def inv1Data : Array ℕ := #[6008]
private def inv2Data : Array ℕ := #[6008, 0, 0, 6009]
private def inv3Data : Array ℕ := #[1, 0, 6008, 0, 6009, 0, 6008, 0, 1]
private def inv4Data : Array ℕ := #[1, 0, 6008, 0, 0, 6009, 0, 0, 6008, 0, 1, 0, 0, 0, 0, 6009]
private def inv5Data : Array ℕ := #[6008, 0, 0, 65520, 59513, 0, 6009, 0, 0, 0, 0, 0, 0, 59512, 65520, 65520, 0, 59512, 65520, 59512, 59513, 0, 65520, 59512, 65520]
private def inv7Data : Array ℕ := #[6008, 59513, 0, 6007, 53506, 6007, 0, 59513, 65520, 0, 2, 12016, 59513, 65520, 0, 0, 0, 59512, 65520, 0, 0, 6007, 2, 59512, 6005, 41489, 12015, 1, 53506, 12016, 65520, 41489, 24028, 47499, 6008, 6007, 59513, 0, 12015, 47499, 12015, 59513, 0, 65520, 0, 1, 6008, 59513, 0]
private def inv10Data : Array ℕ := #[59510, 6010, 0, 6009, 1, 6010, 65520, 47493, 59513, 6009, 6010, 59511, 0, 0, 0, 59511, 0, 12019, 0, 59512, 0, 0, 0, 59512, 65520, 0, 0, 0, 0, 0, 6009, 0, 59512, 59511, 59511, 59512, 6009, 6010, 1, 65520, 1, 0, 65520, 59511, 59512, 65520, 1, 6009, 6008, 59513, 6010, 59511, 0, 59512, 65520, 59512, 0, 12019, 0, 65520, 65520, 0, 0, 6009, 1, 0, 0, 59512, 0, 0, 47493, 12019, 0, 6010, 6009, 12019, 59512, 47491, 65520, 6010, 59513, 0, 0, 1, 6008, 0, 0, 65520, 6008, 0, 6009, 59512, 0, 65520, 59513, 65520, 0, 6010, 0, 0]

private lemma inv10_mul :
    matM 10 * Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P)) = 1 :=
  checkMatMul_sound (by decide) inv10Data (by decide +kernel)

private lemma det_small_ne_zero {n : ℕ} (hn : n ≤ 10) (hnot : n ∉ ({6, 8, 9} : Finset ℕ)) :
    (matM n).det ≠ 0 := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 10 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Matrix.det_isEmpty]
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv1Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv2Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv3Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv4Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv5Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv (checkMatMul_sound (by decide) inv7Data (by decide +kernel))
  · exact det_ne_zero_of_right_inv inv10_mul

/-! ### Section 5: Polymorphic Schur complement and rank-4 displacement algebra -/

section LinearAlgebra

variable {K : Type} [Field K] (lam : K) (hF : ℕ → K)

private def polyM (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (if i = j then lam else 0) - hF (i.val + j.val + 2)

private lemma polyM_symm (n : ℕ) : (polyM lam hF n)ᵀ = polyM lam hF n := by
  ext i j
  simp only [Matrix.transpose_apply, polyM, Matrix.of_apply, eq_comm, add_comm]

private def iR {M k : ℕ} (hk : k ≤ M) (j : Fin (M - k)) : Fin M := ⟨k + j.val, by omega⟩

private def A21 {M k : ℕ} (hk : k ≤ M) : Matrix (Fin (M - k)) (Fin k) K :=
  (polyM lam hF M).submatrix (iR hk) (Fin.castLE hk)

private def A12 {M k : ℕ} (hk : k ≤ M) : Matrix (Fin k) (Fin (M - k)) K :=
  (polyM lam hF M).submatrix (Fin.castLE hk) (iR hk)

private def A22 {M k : ℕ} (hk : k ≤ M) : Matrix (Fin (M - k)) (Fin (M - k)) K :=
  (polyM lam hF M).submatrix (iR hk) (iR hk)

private lemma A11_eq {M k : ℕ} (hk : k ≤ M) :
    (polyM lam hF M).submatrix (Fin.castLE hk) (Fin.castLE hk) = polyM lam hF k := by
  ext i j; simp [polyM, Fin.ext_iff]

private lemma A12_eq_trans {M k : ℕ} (hk : k ≤ M) : A12 lam hF hk = (A21 lam hF hk)ᵀ := by
  ext i j
  have h := congrFun (congrFun (polyM_symm lam hF M) (iR hk j)) (Fin.castLE hk i)
  simpa [A12, A21] using h

private lemma A22_symm {M k : ℕ} (hk : k ≤ M) : (A22 lam hF hk)ᵀ = A22 lam hF hk := by
  ext i j
  have h := congrFun (congrFun (polyM_symm lam hF M) (iR hk j)) (iR hk i)
  simpa [A22] using h.symm

private noncomputable def W {M k : ℕ} (hk : k ≤ M) : Matrix (Fin (M - k)) (Fin k) K :=
  A21 lam hF hk * (polyM lam hF k)⁻¹

private noncomputable def S {M k : ℕ} (hk : k ≤ M) : Matrix (Fin (M - k)) (Fin (M - k)) K :=
  A22 lam hF hk - W lam hF hk * A12 lam hF hk

private lemma S_symm {M k : ℕ} (hk : k ≤ M) : (S lam hF hk)ᵀ = S lam hF hk := by
  unfold S W
  rw [Matrix.transpose_sub, A22_symm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, polyM_symm, A12_eq_trans, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private noncomputable def G {M k : ℕ} (hk : k ≤ M) : Matrix (Fin (M - k)) (Fin M) K :=
  Matrix.of fun j c =>
    if hc : c.val < k then -(W lam hF hk j ⟨c.val, hc⟩)
    else if c.val = k + j.val then 1 else 0

private def J (K : Type) [Field K] {M k : ℕ} (_hk : k ≤ M) : Matrix (Fin (M - k)) (Fin M) K :=
  Matrix.of fun j c => if c.val = k + j.val then 1 else 0

private lemma sum_fin_split {M k : ℕ} (hk : k ≤ M) (f : Fin M → K) :
    (∑ c : Fin M, f c) =
      (∑ r : Fin k, f (Fin.castLE hk r)) + ∑ t : Fin (M - k), f (iR hk t) := by
  have heq : (∑ c : Fin M, f c) =
      ∑ x : Fin k ⊕ Fin (M - k), f ((finSumFinEquiv.trans (finCongr (by omega : k + (M - k) = M))) x) :=
    (Fintype.sum_equiv (finSumFinEquiv.trans (finCongr (by omega : k + (M - k) = M))) _ _ (fun _ => rfl)).symm
  rw [heq, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro r _
    apply congrArg f; ext; simp [finSumFinEquiv]
  · apply Finset.sum_congr rfl; intro t _
    apply congrArg f; ext; simp [finSumFinEquiv, iR]

private lemma G_mul_A {M k : ℕ} (hk : k ≤ M) (hdet : (polyM lam hF k).det ≠ 0) :
    G lam hF hk * polyM lam hF M = S lam hF hk * J K hk := by
  have hinv : (polyM lam hF k)⁻¹ * polyM lam hF k = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  ext j c
  rw [Matrix.mul_apply, sum_fin_split hk, Matrix.mul_apply]
  have h1 : (∑ r : Fin k, G lam hF hk j (Fin.castLE hk r) * polyM lam hF M (Fin.castLE hk r) c) =
      -(∑ r : Fin k, W lam hF hk j r * polyM lam hF M (Fin.castLE hk r) c) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro r _
    simp [G, r.isLt]
  have h2 : (∑ t : Fin (M - k), G lam hF hk j (iR hk t) * polyM lam hF M (iR hk t) c) =
      polyM lam hF M (iR hk j) c := by
    rw [Finset.sum_eq_single j]
    · simp [G, iR]
    · intro t _ htj
      have hne : t.val ≠ j.val := Fin.val_ne_of_ne htj
      simp [G, iR, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2]
  by_cases hc : c.val < k
  · have hJ : (∑ t : Fin (M - k), S lam hF hk j t * J K hk t c) = 0 := by
      apply Finset.sum_eq_zero; intro t _
      have hne : c.val ≠ k + t.val := by omega
      simp [J, hne]
    rw [hJ]
    have hWA : (∑ r : Fin k, W lam hF hk j r * polyM lam hF M (Fin.castLE hk r) c) =
        polyM lam hF M (iR hk j) c := by
      let c' : Fin k := ⟨c.val, hc⟩
      have hcc' : c = Fin.castLE hk c' := by ext; rfl
      rw [hcc']
      have hmul : (W lam hF hk * polyM lam hF k) j c' = A21 lam hF hk j c' := by
        rw [W, Matrix.mul_assoc, hinv, Matrix.mul_one]
      simpa [Matrix.mul_apply, ← A11_eq lam hF hk, A21] using hmul
    rw [hWA]; ring
  · let t0 : Fin (M - k) := ⟨c.val - k, by omega⟩
    have hc_eq : c = iR hk t0 := by ext; simp [iR, t0]; omega
    rw [hc_eq]
    have hJ : (∑ t : Fin (M - k), S lam hF hk j t * J K hk t (iR hk t0)) = S lam hF hk j t0 := by
      rw [Finset.sum_eq_single t0]
      · simp [J, iR]
      · intro t _ htt0
        have hne : t0.val ≠ t.val := (Fin.val_ne_of_ne htt0).symm
        simp [J, iR, hne]
      · intro h; exact absurd (Finset.mem_univ t0) h
    rw [hJ]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply, A22, A12, Matrix.submatrix_apply]
    ring

private lemma A_mul_G_trans {M k : ℕ} (hk : k ≤ M) (hdet : (polyM lam hF k).det ≠ 0) :
    polyM lam hF M * (G lam hF hk)ᵀ = (J K hk)ᵀ * S lam hF hk := by
  have h := congrArg Matrix.transpose (G_mul_A lam hF hk hdet)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, polyM_symm, S_symm] at h

private def T (K : Type) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

private lemma T_symm (K : Type) [Field K] (n : ℕ) : (T K n)ᵀ = T K n := by
  ext i j; simp [T, or_comm]

private def u0Vec (K : Type) [Field K] (M : ℕ) : Fin M → K := fun i => if i.val = 0 then 1 else 0
private def v0Vec (M : ℕ) : Fin M → K := fun i => hF (i.val + 1)
private def u1Vec (K : Type) [Field K] (M : ℕ) : Fin M → K := fun i => if i.val = M - 1 then 1 else 0
private def v1Vec (M : ℕ) : Fin M → K := fun i => hF (M + i.val + 2)

private lemma sum_T_left {n : ℕ} (i : Fin n) (f : Fin n → K) :
    (∑ c : Fin n, T K n i c * f c) =
      (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
      (if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0) := by
  have h1 : ∀ c : Fin n, T K n i c * f c =
      (if c.val + 1 = i.val then f c else 0) + (if i.val + 1 = c.val then f c else 0) := by
    intro c
    simp only [T, Matrix.of_apply]
    by_cases ha : c.val + 1 = i.val
    · have hb : ¬ (i.val + 1 = c.val) := by omega
      simp [ha, hb]
    · by_cases hb : i.val + 1 = c.val
      · simp [ha, hb]
      · simp [ha, hb]
  simp_rw [h1, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · by_cases hi : 0 < i.val
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp [show i.val - 1 + 1 = i.val by omega]
      · intro c _ hc; split_ifs with h
        · exfalso; apply hc; exact Fin.ext (by dsimp; omega)
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]; apply Finset.sum_eq_zero; intro c _
      have hne : ¬ (c.val + 1 = i.val) := by omega
      simp [hne]
  · by_cases hi : i.val + 1 < n
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · simp
      · intro c _ hc; split_ifs with h
        · exfalso; apply hc; exact Fin.ext (by dsimp; omega)
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]; apply Finset.sum_eq_zero; intro c _
      have hne : ¬ (i.val + 1 = c.val) := by omega
      simp [hne]

private lemma sum_T_right {n : ℕ} (j : Fin n) (f : Fin n → K) :
    (∑ c : Fin n, f c * T K n c j) =
      (if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0) +
      (if h : j.val + 1 < n then f ⟨j.val + 1, h⟩ else 0) := by
  have hsymm : ∀ c, f c * T K n c j = T K n j c * f c := fun c => by
    rw [mul_comm]
    congr 1
    exact congrFun (congrFun (T_symm K n) j) c
  simp_rw [hsymm]
  exact sum_T_left j f

private lemma commutator_A (M : ℕ) :
    T K M * polyM lam hF M - polyM lam hF M * T K M =
      Matrix.vecMulVec (u0Vec K M) (v0Vec hF M) - Matrix.vecMulVec (v0Vec hF M) (u0Vec K M) +
      Matrix.vecMulVec (u1Vec K M) (v1Vec hF M) - Matrix.vecMulVec (v1Vec hF M) (u1Vec K M) := by
  let H : Matrix (Fin M) (Fin M) K := Matrix.of fun i j => hF (i.val + j.val + 2)
  have hA : polyM lam hF M = Matrix.scalar (Fin M) lam - H := by
    ext i j; simp [polyM, H, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hcomm : T K M * polyM lam hF M - polyM lam hF M * T K M = H * T K M - T K M * H := by
    have hsc : T K M * Matrix.scalar (Fin M) lam = Matrix.scalar (Fin M) lam * T K M := by
      ext a b; simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
    rw [hA, Matrix.mul_sub, Matrix.sub_mul, hsc]
    abel
  rw [hcomm]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    u0Vec, v0Vec, u1Vec, v1Vec]
  rw [sum_T_right j (fun c => H i c), sum_T_left i (fun c => H c j)]
  simp only [H, Matrix.of_apply]
  have hlow :
      (if h : 0 < j.val then hF (i.val + (j.val - 1) + 2) else 0) -
      (if h : 0 < i.val then hF (i.val - 1 + j.val + 2) else 0) =
      (if i.val = 0 then (1 : K) else 0) * hF (j.val + 1) -
      hF (i.val + 1) * (if j.val = 0 then 1 else 0) := by
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · simp [hi0, hj0]
    · have hj : 0 < j.val := by omega
      have hni : ¬ (0 < i.val) := by omega
      have heq : i.val + (j.val - 1) + 2 = j.val + 1 := by omega
      rw [dif_pos hj, dif_neg hni, if_pos hi0, if_neg hj0, heq]; ring
    · have hi : 0 < i.val := by omega
      have hnj : ¬ (0 < j.val) := by omega
      have heq : i.val - 1 + j.val + 2 = i.val + 1 := by omega
      rw [dif_neg hnj, dif_pos hi, if_neg hi0, if_pos hj0, heq]; ring
    · have hi : 0 < i.val := by omega
      have hj : 0 < j.val := by omega
      have heq : i.val + (j.val - 1) + 2 = i.val - 1 + j.val + 2 := by omega
      rw [dif_pos hj, dif_pos hi, if_neg hi0, if_neg hj0, heq]; ring
  have hhi :
      (if h : j.val + 1 < M then hF (i.val + (j.val + 1) + 2) else 0) -
      (if h : i.val + 1 < M then hF (i.val + 1 + j.val + 2) else 0) =
      (if i.val = M - 1 then (1 : K) else 0) * hF (M + j.val + 2) -
      hF (M + i.val + 2) * (if j.val = M - 1 then 1 else 0) := by
    by_cases hiM : i.val = M - 1 <;> by_cases hjM : j.val = M - 1
    · have hni : ¬ (i.val + 1 < M) := by omega
      have hnj : ¬ (j.val + 1 < M) := by omega
      rw [dif_neg hnj, dif_neg hni, if_pos hiM, if_pos hjM, hiM, hjM]; ring
    · have hni : ¬ (i.val + 1 < M) := by omega
      have hj : j.val + 1 < M := by omega
      have heq : i.val + (j.val + 1) + 2 = M + j.val + 2 := by omega
      rw [dif_pos hj, dif_neg hni, if_pos hiM, if_neg hjM, heq]; ring
    · have hi : i.val + 1 < M := by omega
      have hnj : ¬ (j.val + 1 < M) := by omega
      have heq : i.val + 1 + j.val + 2 = M + i.val + 2 := by omega
      rw [dif_neg hnj, dif_pos hi, if_neg hiM, if_pos hjM, heq]; ring
    · have hi : i.val + 1 < M := by omega
      have hj : j.val + 1 < M := by omega
      have heq : i.val + (j.val + 1) + 2 = i.val + 1 + j.val + 2 := by omega
      rw [dif_pos hj, dif_pos hi, if_neg hiM, if_neg hjM, heq]; ring
  linear_combination hlow + hhi

private noncomputable def pVec {M k : ℕ} (hk : k ≤ M) (hk1 : 1 ≤ k) : Fin (M - k) → K :=
  fun j => W lam hF hk j ⟨k - 1, by omega⟩

private noncomputable def Kmat {M k : ℕ} (hk : k ≤ M) (hk1 : 1 ≤ k) :
    Matrix (Fin (M - k)) (Fin (M - k)) K :=
  Matrix.of fun i j => if j.val = 0 then pVec lam hF hk hk1 i else 0

private lemma G_T_J_trans {M k : ℕ} (hk : k ≤ M) (hk1 : 1 ≤ k) :
    G lam hF hk * T K M * (J K hk)ᵀ = T K (M - k) - Kmat lam hF hk hk1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hJt : ∀ c : Fin M, (J K hk)ᵀ c j = if c.val = k + j.val then 1 else 0 := by
    intro c; simp [J]
  simp_rw [hJt]
  rw [Finset.sum_eq_single (iR hk j)]
  · have hmul : (G lam hF hk * T K M) i (iR hk j) * (if (iR hk j).val = k + j.val then 1 else 0) =
        (G lam hF hk * T K M) i (iR hk j) := by simp [iR]
    rw [hmul, Matrix.mul_apply, sum_T_right (iR hk j) (fun c => G lam hF hk i c)]
    have hpos : 0 < (iR hk j).val := by simp [iR]; omega
    rw [dif_pos hpos]
    simp only [iR, Matrix.sub_apply, T, Kmat, Matrix.of_apply, pVec]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0]
      simp only [G, Matrix.of_apply]
      have hL : (if h : k + j.val - 1 < k then -(W lam hF hk i ⟨k + j.val - 1, h⟩) else if k + j.val - 1 = k + i.val then 1 else 0) =
          -(W lam hF hk i ⟨k - 1, by omega⟩) := by
        rw [dif_pos (by omega : k + j.val - 1 < k)]
        congr 2; ext; dsimp; omega
      have hR : (if h : k + j.val + 1 < M then
          (if h' : k + j.val + 1 < k then -(W lam hF hk i ⟨k + j.val + 1, h'⟩) else if k + j.val + 1 = k + i.val then 1 else 0) else 0) =
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
        by_cases hkn : k + j.val + 1 < M
        · rw [dif_pos hkn, dif_neg (by omega)]
          by_cases hi1 : i.val = 1
          · rw [if_pos (by omega), if_pos (by omega)]
          · rw [if_neg (by omega), if_neg (by omega)]
        · rw [dif_neg hkn]
          have hiLt : i.val < M - k := i.isLt
          rw [if_neg (by omega)]
      rw [hL, hR]; ring
    · rw [if_neg hj0, sub_zero]
      simp only [G, Matrix.of_apply]
      have hL : (if h' : k + j.val - 1 < k then -(W lam hF hk i ⟨k + j.val - 1, h'⟩) else if k + j.val - 1 = k + i.val then 1 else 0) =
          if i.val + 1 = j.val then 1 else 0 := by
        rw [dif_neg (by omega)]
        by_cases h : i.val + 1 = j.val
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      have hR : (if h : k + j.val + 1 < M then
          (if h' : k + j.val + 1 < k then -(W lam hF hk i ⟨k + j.val + 1, h'⟩) else if k + j.val + 1 = k + i.val then 1 else 0) else 0) =
          if j.val + 1 = i.val then 1 else 0 := by
        by_cases hkn : k + j.val + 1 < M
        · rw [dif_pos hkn, dif_neg (by omega)]
          by_cases h : j.val + 1 = i.val
          · rw [if_pos (by omega), if_pos h]
          · rw [if_neg (by omega), if_neg h]
        · rw [dif_neg hkn]
          have hiLt : i.val < M - k := i.isLt
          rw [if_neg (by omega)]
      rw [hL, hR]
      by_cases h1 : i.val + 1 = j.val
      · have h2 : ¬ (j.val + 1 = i.val) := by omega
        simp [h1, h2]
      · by_cases h2 : j.val + 1 = i.val
        · simp [h1, h2]
        · simp [h1, h2]
  · intro c _ hc
    have hne : c.val ≠ k + j.val := fun h => hc (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma J_T_G_trans {M k : ℕ} (hk : k ≤ M) (hk1 : 1 ≤ k) :
    J K hk * T K M * (G lam hF hk)ᵀ = T K (M - k) - (Kmat lam hF hk hk1)ᵀ := by
  have h := congrArg Matrix.transpose (G_T_J_trans lam hF hk hk1)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, T_symm,
    Matrix.transpose_sub, T_symm, ← Matrix.mul_assoc] at h
  exact h

private lemma schur_displacement {M k : ℕ} (hk : k ≤ M) (hk1 : 1 ≤ k) (hdet : (polyM lam hF k).det ≠ 0) :
    T K (M - k) * S lam hF hk - S lam hF hk * T K (M - k) =
      G lam hF hk * (T K M * polyM lam hF M - polyM lam hF M * T K M) * (G lam hF hk)ᵀ +
      Kmat lam hF hk hk1 * S lam hF hk - S lam hF hk * (Kmat lam hF hk hk1)ᵀ := by
  have h1 : G lam hF hk * (T K M * polyM lam hF M) * (G lam hF hk)ᵀ =
      (T K (M - k) - Kmat lam hF hk hk1) * S lam hF hk := by
    calc G lam hF hk * (T K M * polyM lam hF M) * (G lam hF hk)ᵀ
        = G lam hF hk * T K M * (polyM lam hF M * (G lam hF hk)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = G lam hF hk * T K M * ((J K hk)ᵀ * S lam hF hk) := by rw [A_mul_G_trans lam hF hk hdet]
      _ = (G lam hF hk * T K M * (J K hk)ᵀ) * S lam hF hk := by simp only [Matrix.mul_assoc]
      _ = (T K (M - k) - Kmat lam hF hk hk1) * S lam hF hk := by rw [G_T_J_trans lam hF hk hk1]
  have h2 : G lam hF hk * (polyM lam hF M * T K M) * (G lam hF hk)ᵀ =
      S lam hF hk * (T K (M - k) - (Kmat lam hF hk hk1)ᵀ) := by
    calc G lam hF hk * (polyM lam hF M * T K M) * (G lam hF hk)ᵀ
        = (G lam hF hk * polyM lam hF M) * T K M * (G lam hF hk)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (S lam hF hk * J K hk) * T K M * (G lam hF hk)ᵀ := by rw [G_mul_A lam hF hk hdet]
      _ = S lam hF hk * (J K hk * T K M * (G lam hF hk)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = S lam hF hk * (T K (M - k) - (Kmat lam hF hk hk1)ᵀ) := by rw [J_T_G_trans lam hF hk hk1]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, Matrix.sub_mul, Matrix.mul_sub]
  abel

private lemma G_mulVec_u1 {M k : ℕ} (hk : k < M) (j : Fin (M - k)) :
    (G lam hF hk.le *ᵥ u1Vec K M) j = if j.val = M - k - 1 then 1 else 0 := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨M - 1, by omega⟩]
  · simp only [u1Vec, ↓reduceIte, mul_one, G, Matrix.of_apply]
    rw [dif_neg (by omega : ¬ (M - 1 < k))]
    by_cases hj : j.val = M - k - 1
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]
  · intro c _ hc
    have hne : c.val ≠ M - 1 := fun h => hc (Fin.ext h)
    simp only [u1Vec, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma G_vecMulVec_G_trans {M k : ℕ} (hk : k ≤ M) (u v : Fin M → K) :
    G lam hF hk * Matrix.vecMulVec u v * (G lam hF hk)ᵀ =
      Matrix.vecMulVec (G lam hF hk *ᵥ u) (G lam hF hk *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  calc ∑ x : Fin M, (∑ y : Fin M, G lam hF hk i y * (u y * v x)) * G lam hF hk j x
      = ∑ x : Fin M, (∑ y : Fin M, G lam hF hk i y * u y) * (G lam hF hk j x * v x) := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _; ring
    _ = (∑ y : Fin M, G lam hF hk i y * u y) * ∑ x : Fin M, G lam hF hk j x * v x := by
          rw [← Finset.mul_sum]

private lemma S_row1_formula {M k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < M) (hdet : (polyM lam hF k).det ≠ 0)
    (j : Fin (M - (k + 1))) :
    let hk : k ≤ M := by omega
    let i0 : Fin (M - k) := ⟨0, by omega⟩
    let i1 : Fin (M - k) := ⟨1, by omega⟩
    let j1 : Fin (M - k) := ⟨j.val + 1, by omega⟩
    S lam hF hk i1 j1 =
      (G lam hF hk *ᵥ u0Vec K M) i0 * (G lam hF hk *ᵥ v0Vec hF M) j1 -
      (G lam hF hk *ᵥ v0Vec hF M) i0 * (G lam hF hk *ᵥ u0Vec K M) j1 -
      (if j.val = M - (k + 1) - 1 then (G lam hF hk *ᵥ v1Vec hF M) i0 else 0) +
      pVec lam hF hk hk1 i0 * S lam hF hk j1 i0 - S lam hF hk i0 i0 * pVec lam hF hk hk1 j1 +
      (if j.val = 0 then S lam hF hk i0 i0 else S lam hF hk ⟨j.val, by omega⟩ i0) +
      (if h : j.val + 2 < M - k then S lam hF hk ⟨j.val + 2, h⟩ i0 else 0) := by
  intro hk i0 i1 j1
  have hdisp := congrFun (congrFun (schur_displacement lam hF hk hk1 hdet) i0) j1
  rw [commutator_A lam hF M] at hdisp
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    G_vecMulVec_G_trans] at hdisp
  have hTS : (T K (M - k) * S lam hF hk) i0 j1 = S lam hF hk i1 j1 := by
    rw [Matrix.mul_apply, sum_T_left i0 (fun c => S lam hF hk c j1)]
    have hlt : 0 + 1 < M - k := by omega
    simp [i0, i1, hlt]
  have hST : (S lam hF hk * T K (M - k)) i0 j1 =
      (if j.val = 0 then S lam hF hk i0 i0 else S lam hF hk ⟨j.val, by omega⟩ i0) +
      (if h : j.val + 2 < M - k then S lam hF hk ⟨j.val + 2, h⟩ i0 else 0) := by
    rw [Matrix.mul_apply, sum_T_right j1 (fun c => S lam hF hk i0 c)]
    have hpos : 0 < j1.val := by simp [j1]
    rw [dif_pos hpos]
    have hsym : ∀ c : Fin (M - k), S lam hF hk i0 c = S lam hF hk c i0 := fun c => by
      have := congrFun (congrFun (S_symm lam hF hk) c) i0; simpa using this
    apply congrArg₂ (· + ·)
    · rw [hsym]
      by_cases hj0 : j.val = 0
      · rw [if_pos hj0]; apply congrArg (fun x => S lam hF hk x i0); ext; simp [j1, i0, hj0]
      · rw [if_neg hj0]; apply congrArg (fun x => S lam hF hk x i0); ext; simp [j1]
    · by_cases hlt : j.val + 2 < M - k
      · have hlt' : j1.val + 1 < M - k := by simp [j1]; omega
        rw [dif_pos hlt', dif_pos hlt, hsym]
      · have hlt' : ¬ (j1.val + 1 < M - k) := by simp [j1]; omega
        rw [dif_neg hlt', dif_neg hlt]
  have hKS : (Kmat lam hF hk hk1 * S lam hF hk) i0 j1 = pVec lam hF hk hk1 i0 * S lam hF hk j1 i0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · have hsym : S lam hF hk i0 j1 = S lam hF hk j1 i0 := by
        have := congrFun (congrFun (S_symm lam hF hk) j1) i0; simpa using this
      simp [Kmat, i0, hsym]
    · intro c _ hc
      have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [Kmat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSK : (S lam hF hk * (Kmat lam hF hk hk1)ᵀ) i0 j1 = S lam hF hk i0 i0 * pVec lam hF hk hk1 j1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [Kmat, i0]
    · intro c _ hc
      have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
      simp [Kmat, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu1_0 : (G lam hF hk *ᵥ u1Vec K M) i0 = 0 := by
    rw [G_mulVec_u1 lam hF (by omega : k < M) i0]
    have : ¬ (0 = M - k - 1) := by omega
    simp [i0, this]
  have hu1_j1 : (G lam hF hk *ᵥ u1Vec K M) j1 = if j.val = M - (k + 1) - 1 then 1 else 0 := by
    rw [G_mulVec_u1 lam hF (by omega : k < M) j1]
    by_cases hj : j.val = M - (k + 1) - 1
    · rw [if_pos (by simp [j1]; omega), if_pos hj]
    · rw [if_neg (by simp [j1]; omega), if_neg hj]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply] at hdisp
  rw [hTS, hST, hKS, hSK, hu1_0, hu1_j1] at hdisp
  have hlast : (G lam hF hk *ᵥ v1Vec hF M) i0 * (if j.val = M - (k + 1) - 1 then (1 : K) else 0) =
      if j.val = M - (k + 1) - 1 then (G lam hF hk *ᵥ v1Vec hF M) i0 else 0 := by
    split_ifs <;> ring
  rw [hlast] at hdisp
  linear_combination hdisp

private lemma det_succ_eq {M k : ℕ} (hk : k < M) (hdet : (polyM lam hF k).det ≠ 0) :
    (polyM lam hF (k + 1)).det = (polyM lam hF k).det * S lam hF hk.le ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let _ : Invertible (polyM lam hF k) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hdet)
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hsub : (polyM lam hF (k + 1)).submatrix e e =
      Matrix.fromBlocks (polyM lam hF k)
        (Matrix.of fun r (_ : Fin 1) => polyM lam hF M (Fin.castLE hk.le r) (iR hk.le ⟨0, by omega⟩))
        (Matrix.of fun (_ : Fin 1) r => polyM lam hF M (iR hk.le ⟨0, by omega⟩) (Fin.castLE hk.le r))
        (Matrix.of fun (_ _ : Fin 1) => polyM lam hF M (iR hk.le ⟨0, by omega⟩) (iR hk.le ⟨0, by omega⟩)) := by
    ext x y
    cases x <;> cases y <;> simp [e, finSumFinEquiv, Matrix.fromBlocks, polyM, iR, Fin.ext_iff]
  have hdet_eq : (polyM lam hF (k + 1)).det = ((polyM lam hF (k + 1)).submatrix e e).det := by
    rw [Matrix.det_submatrix_equiv_self]
  rw [hdet_eq, hsub, Matrix.det_fromBlocks₁₁]
  apply congrArg ((polyM lam hF k).det * ·)
  rw [Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, S, W, A22, A21, A12,
    Matrix.submatrix_apply, Matrix.invOf_eq_nonsing_inv]

private lemma schur_step_updates {M k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < M)
    (hdet : (polyM lam hF k).det ≠ 0) (ha : S lam hF (by omega : k ≤ M) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    let hk : k ≤ M := by omega
    let hk' : k + 1 ≤ M := by omega
    let a := S lam hF hk ⟨0, by omega⟩ ⟨0, by omega⟩
    let pNext : Fin (M - (k + 1)) → K := fun j => a⁻¹ * S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩
    (polyM lam hF (k + 1)).det ≠ 0 ∧
    (∀ j : Fin (M - (k + 1)), pVec lam hF hk' (by omega) j = pNext j) ∧
    (∀ (w : Fin M → K) (j : Fin (M - (k + 1))),
      (G lam hF hk' *ᵥ w) j =
        (G lam hF hk *ᵥ w) ⟨j.val + 1, by omega⟩ - (G lam hF hk *ᵥ w) ⟨0, by omega⟩ * pNext j) ∧
    (∀ j : Fin (M - (k + 1)),
      S lam hF hk' j ⟨0, by omega⟩ =
        S lam hF hk ⟨1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        S lam hF hk ⟨1, by omega⟩ ⟨0, by omega⟩ * pNext j) := by
  intro hk hk' a pNext
  have hdet' : (polyM lam hF (k + 1)).det ≠ 0 := by
    rw [det_succ_eq lam hF (by omega : k < M) hdet]
    exact mul_ne_zero hdet ha
  let E : Matrix (Fin (M - (k + 1))) (Fin (M - k)) K :=
    Matrix.of fun j i => if i.val = 0 then -(pNext j) else if i.val = j.val + 1 then 1 else 0
  have hEG_col : ∀ (j : Fin (M - (k + 1))) (c : Fin M),
      (E * G lam hF hk) j c =
        if hc : c.val < k then
          -(pNext j) * -(W lam hF hk ⟨0, by omega⟩ ⟨c.val, hc⟩) - W lam hF hk ⟨j.val + 1, by omega⟩ ⟨c.val, hc⟩
        else if c.val = k then -(pNext j)
        else if c.val = k + 1 + j.val then 1 else 0 := by
    intro j c
    rw [Matrix.mul_apply]
    have hsplit : ∀ i : Fin (M - k), E j i * G lam hF hk i c =
        (if i.val = 0 then -(pNext j) * G lam hF hk i c else 0) +
        (if i.val = j.val + 1 then G lam hF hk i c else 0) := by
      intro i; simp only [E, Matrix.of_apply]
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1 : i.val = j.val + 1 <;> simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs0 : (∑ i : Fin (M - k), if i.val = 0 then -(pNext j) * G lam hF hk i c else 0) =
        -(pNext j) * G lam hF hk ⟨0, by omega⟩ c := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hs1 : (∑ i : Fin (M - k), if i.val = j.val + 1 then G lam hF hk i c else 0) =
        G lam hF hk ⟨j.val + 1, by omega⟩ c := by
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · simp
      · intro i _ hi; have : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs0, hs1]
    by_cases hc : c.val < k
    · simp [G, hc]; ring
    · simp only [hc, ↓reduceDIte, G, Matrix.of_apply]
      by_cases hck : c.val = k
      · simp [hck]
      · have heq : (c.val = k + (j.val + 1)) ↔ (c.val = k + 1 + j.val) := by omega
        simp [hck, heq]
  have hEGA_zero : ∀ (j : Fin (M - (k + 1))) (r : Fin (k + 1)),
      ((E * G lam hF hk) * polyM lam hF M) j (Fin.castLE hk' r) = 0 := by
    intro j r
    rw [Matrix.mul_assoc, G_mul_A lam hF hk hdet, ← Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hr : r.val < k
    · apply Finset.sum_eq_zero; intro t _
      have hne : r.val ≠ k + t.val := by omega
      simp [J, hne]
    · have hrk : r.val = k := by omega
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [J, Matrix.of_apply, Fin.val_castLE, hrk, add_zero, ↓reduceIte, mul_one,
          Matrix.mul_apply]
        have hsplit : ∀ i : Fin (M - k), E j i * S lam hF hk i ⟨0, by omega⟩ =
            (if i.val = 0 then -(pNext j) * S lam hF hk i ⟨0, by omega⟩ else 0) +
            (if i.val = j.val + 1 then S lam hF hk i ⟨0, by omega⟩ else 0) := by
          intro i; simp only [E, Matrix.of_apply]
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = j.val + 1 <;> simp [h0, h1]
        simp_rw [hsplit, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp only [↓reduceIte, pNext, a]
          have hmul : a⁻¹ * S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ * a =
              S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ := by
            calc a⁻¹ * S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ * a
                = S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ * (a⁻¹ * a) := by ring
              _ = S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ * 1 := by rw [inv_mul_cancel₀ ha]
              _ = S lam hF hk ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ := mul_one _
          linear_combination -hmul
        · intro i _ hi; have : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht
        have hne : t.val ≠ 0 := fun h => ht (Fin.ext h)
        simp [J, hrk, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hG_eq : G lam hF hk' = E * G lam hF hk := by
    let Wt : Matrix (Fin (M - (k + 1))) (Fin (k + 1)) K :=
      Matrix.of fun j r => -((E * G lam hF hk) j (Fin.castLE hk' r))
    have hWt_eq : Wt = W lam hF hk' := by
      have hmul : Wt * polyM lam hF (k + 1) = A21 lam hF hk' := by
        ext j r
        have hz := hEGA_zero j r
        rw [Matrix.mul_apply, sum_fin_split hk'] at hz
        have hright : (∑ t : Fin (M - (k + 1)),
            (E * G lam hF hk) j (iR hk' t) * polyM lam hF M (iR hk' t) (Fin.castLE hk' r)) =
            polyM lam hF M (iR hk' j) (Fin.castLE hk' r) := by
          rw [Finset.sum_eq_single j]
          · rw [hEG_col]
            have h1 : ¬ (k + 1 + j.val < k) := by omega
            have h2 : ¬ (k + 1 + j.val = k) := by omega
            simp [iR, h1, h2]
          · intro t _ htj
            rw [hEG_col]
            have h1 : ¬ (k + 1 + t.val < k) := by omega
            have h2 : ¬ (k + 1 + t.val = k) := by omega
            have h3 : t.val ≠ j.val := Fin.val_ne_of_ne htj
            simp [iR, h1, h2, h3]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hright] at hz
        rw [Matrix.mul_apply, ← A11_eq lam hF hk']
        simp only [Wt, Matrix.of_apply, Matrix.submatrix_apply, A21]
        have hneg : (∑ x : Fin (k + 1),
            -((E * G lam hF hk) j (Fin.castLE hk' x)) * polyM lam hF M (Fin.castLE hk' x) (Fin.castLE hk' r)) =
            -(∑ x : Fin (k + 1),
            (E * G lam hF hk) j (Fin.castLE hk' x) * polyM lam hF M (Fin.castLE hk' x) (Fin.castLE hk' r)) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro x _; ring
        rw [hneg]; linear_combination -hz
      have hinv' : polyM lam hF (k + 1) * (polyM lam hF (k + 1))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet')
      calc Wt = Wt * 1 := (Matrix.mul_one _).symm
        _ = Wt * (polyM lam hF (k + 1) * (polyM lam hF (k + 1))⁻¹) := by rw [hinv']
        _ = (Wt * polyM lam hF (k + 1)) * (polyM lam hF (k + 1))⁻¹ := by rw [Matrix.mul_assoc]
        _ = W lam hF hk' := by rw [hmul, W]
    ext j c
    by_cases hc : c.val < k + 1
    · have hW := congrFun (congrFun hWt_eq j) ⟨c.val, hc⟩
      simp only [G, Matrix.of_apply, dif_pos hc]
      rw [← hW]
      simp only [Wt, Matrix.of_apply, neg_neg]
      rfl
    · rw [hEG_col]
      have h1 : ¬ (c.val < k) := by omega
      have h2 : ¬ (c.val = k) := by omega
      simp only [G, Matrix.of_apply, dif_neg hc, dif_neg h1, if_neg h2]
  refine ⟨hdet', ?_, ?_, ?_⟩
  · intro j
    have h := congrFun (congrFun hG_eq j) ⟨k, by omega⟩
    rw [hEG_col] at h
    simp only [G, Matrix.of_apply, show k < k + 1 by omega, ↓reduceDIte,
      show ¬ (k < k) by omega, ↓reduceIte] at h
    simpa [pVec] using congrArg Neg.neg h
  · intro w j
    rw [hG_eq, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hsplit : ∀ i : Fin (M - k), E j i * (G lam hF hk *ᵥ w) i =
        (if i.val = 0 then -(pNext j) * (G lam hF hk *ᵥ w) i else 0) +
        (if i.val = j.val + 1 then (G lam hF hk *ᵥ w) i else 0) := by
      intro i; simp only [E, Matrix.of_apply]
      by_cases h0 : i.val = 0
      · simp [h0]
      · by_cases h1 : i.val = j.val + 1 <;> simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
    · simp; ring
    · intro i _ hi; have : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j
    have hSA : S lam hF hk' * J K hk' = (E * S lam hF hk) * J K hk := by
      rw [← G_mul_A lam hF hk' hdet', hG_eq, Matrix.mul_assoc, G_mul_A lam hF hk hdet, Matrix.mul_assoc]
    have hcol := congrFun (congrFun hSA j) ⟨k + 1, by omega⟩
    simp only [Matrix.mul_apply] at hcol
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at hcol
    · rw [Finset.sum_eq_single ⟨1, by omega⟩] at hcol
      · simp only [J, Matrix.of_apply, add_zero, ↓reduceIte, mul_one] at hcol
        have hsplit : ∀ i : Fin (M - k), E j i * S lam hF hk i ⟨1, by omega⟩ =
            (if i.val = 0 then -(pNext j) * S lam hF hk i ⟨1, by omega⟩ else 0) +
            (if i.val = j.val + 1 then S lam hF hk i ⟨1, by omega⟩ else 0) := by
          intro i; simp only [E, Matrix.of_apply]
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = j.val + 1 <;> simp [h0, h1]
        simp_rw [hsplit, Finset.sum_add_distrib] at hcol
        rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨j.val + 1, by omega⟩] at hcol
        · simp only [↓reduceIte] at hcol
          have hsym1 : S lam hF hk ⟨j.val + 1, by omega⟩ ⟨1, by omega⟩ =
              S lam hF hk ⟨1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
            have := congrFun (congrFun (S_symm lam hF hk) ⟨1, by omega⟩) ⟨j.val + 1, by omega⟩; simpa using this
          have hsym0 : S lam hF hk ⟨0, by omega⟩ ⟨1, by omega⟩ =
              S lam hF hk ⟨1, by omega⟩ ⟨0, by omega⟩ := by
            have := congrFun (congrFun (S_symm lam hF hk) ⟨1, by omega⟩) ⟨0, by omega⟩; simpa using this
          rw [hsym1, hsym0] at hcol
          linear_combination hcol
        · intro i _ hi; have : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; have : i.val ≠ 0 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht
        have h1 : k + 1 ≠ k + t.val := fun h => ht (Fin.ext (by dsimp; omega))
        simp only [J, Matrix.of_apply, if_neg h1, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht
      have h0 : k + 1 ≠ k + 1 + t.val := fun h => ht (Fin.ext (by dsimp; omega))
      simp only [J, Matrix.of_apply, if_neg h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma S_apply_zero {M k : ℕ} (hk : k ≤ M) (hk0 : 0 < M - k) (j : Fin (M - k)) :
    S lam hF hk j ⟨0, hk0⟩ =
      (if j.val = 0 then lam else 0) - hF (k + j.val + k + 2) -
      ∑ c : Fin k, W lam hF hk j c * (-hF (c.val + k + 2)) := by
  simp only [S, Matrix.sub_apply, Matrix.mul_apply, A22, A12, Matrix.submatrix_apply,
    polyM, Matrix.of_apply, iR, Fin.val_castLE, add_zero]
  have hdiag : ((⟨k + j.val, by omega⟩ : Fin M) = ⟨k, by omega⟩) ↔ j.val = 0 := by
    constructor
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; apply Fin.ext; dsimp; omega
  rw [if_congr hdiag rfl rfl]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  have hne : Fin.castLE hk c ≠ (⟨k, by omega⟩ : Fin M) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [if_neg hne, zero_sub]

end LinearAlgebra

/-! ### Section 6: Packed SIMD recurrence and soundness induction -/

private def Packed (rem x : ℕ) (f : Fin rem → ZMod P) : Prop :=
  rawLane x 0 = 0 ∧
  (∀ (j : ℕ) (hj : j < rem), rawLane x (j + 1) < BOUND ∧ (rawLane x (j + 1) : ZMod P) = f ⟨j, hj⟩) ∧
  (∀ j : ℕ, rem ≤ j → rawLane x (j + 1) = 0)

private def IsBias (rem c bias : ℕ) : Prop :=
  rawLane bias 0 < 2 ^ 16 ∧
  ∀ j : ℕ, rawLane bias (j + 1) = if j < rem then c else 0

private lemma isM16_shrink16 {rem m16 : ℕ} (hm : IsM16 (rem + 1) m16) (hrem : rem < 2 ^ 16) :
    IsM16 rem (shrink16 rem m16) := by
  have hsh0 : rawLane ((m16 >>> (2 * B)) <<< B) 0 = 0 := rawLane_shiftVec m16 0
  have htag_lt : rem <<< 16 < 2 ^ B := by
    rw [Nat.shiftLeft_eq]
    have h2B : 2 ^ B = 68719476736 := by decide
    omega
  refine ⟨⟨rem, hrem, ?_⟩, ?_⟩
  · unfold shrink16; rw [rawLane_or_tag hsh0 htag_lt 0]; rfl
  · intro j; unfold shrink16
    rw [rawLane_or_tag hsh0 htag_lt (j + 1), if_neg (Nat.succ_ne_zero j)]
    have hsv := rawLane_shiftVec m16 (j + 1)
    change rawLane (shiftVec m16) (j + 1) = _
    rw [hsv, if_neg (Nat.succ_ne_zero j), hm.2 (j + 1)]
    by_cases hj : j < rem
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]

private lemma isM20_shrink0 {rem m20 : ℕ} (hm : IsM20 (rem + 1) m20) (hrem : rem < 2 ^ 16) :
    IsM20 rem (shrink0 rem m20) := by
  have hsh0 : rawLane ((m20 >>> (2 * B)) <<< B) 0 = 0 := rawLane_shiftVec m20 0
  have htag_lt : rem < 2 ^ B := by
    have h2B : 2 ^ B = 68719476736 := by decide
    omega
  refine ⟨?_, ?_⟩
  · unfold shrink0; rw [rawLane_or_tag hsh0 htag_lt 0]; simpa using hrem
  · intro j; unfold shrink0
    rw [rawLane_or_tag hsh0 htag_lt (j + 1), if_neg (Nat.succ_ne_zero j)]
    have hsv := rawLane_shiftVec m20 (j + 1)
    change rawLane (shiftVec m20) (j + 1) = _
    rw [hsv, if_neg (Nat.succ_ne_zero j), hm.2 (j + 1)]
    by_cases hj : j < rem
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]

private lemma isBias_shrink0 {rem c bias : ℕ} (hb : IsBias (rem + 1) c bias) (hrem : rem < 2 ^ 16) :
    IsBias rem c (shrink0 rem bias) := by
  have hsh0 : rawLane ((bias >>> (2 * B)) <<< B) 0 = 0 := rawLane_shiftVec bias 0
  have htag_lt : rem < 2 ^ B := by
    have h2B : 2 ^ B = 68719476736 := by decide
    omega
  refine ⟨?_, ?_⟩
  · unfold shrink0; rw [rawLane_or_tag hsh0 htag_lt 0]; simpa using hrem
  · intro j; unfold shrink0
    rw [rawLane_or_tag hsh0 htag_lt (j + 1), if_neg (Nat.succ_ne_zero j)]
    have hsv := rawLane_shiftVec bias (j + 1)
    change rawLane (shiftVec bias) (j + 1) = _
    rw [hsv, if_neg (Nat.succ_ne_zero j), hb.2 (j + 1)]
    by_cases hj : j < rem
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg (by omega), if_neg hj]

private lemma packed_shiftVec {rem x : ℕ} {f : Fin (rem + 1) → ZMod P} (hx : Packed (rem + 1) x f) :
    Packed rem (shiftVec x) (fun j => f ⟨j.val + 1, by omega⟩) := by
  refine ⟨rawLane_shiftVec x 0, ?_, ?_⟩
  · intro j hj
    rw [rawLane_shiftVec x (j + 1), if_neg (Nat.succ_ne_zero j)]
    exact hx.2.1 (j + 1) (by omega)
  · intro j hj
    rw [rawLane_shiftVec x (j + 1), if_neg (Nat.succ_ne_zero j)]
    exact hx.2.2 (j + 1) (by omega)

private lemma C1_zmod_zero : (C1 : ZMod P) = 0 := by decide
private lemma C3_zmod_zero : (C3 : ZMod P) = 0 := by decide

private lemma packed_update_sub {rem m16 m20 bias1 vec prev' sc : ℕ}
    {fv fp : Fin rem → ZMod P}
    (hm16 : IsM16 rem m16) (hm20 : IsM20 rem m20) (hb1 : IsBias rem C1 bias1)
    (hvec : Packed rem vec fv) (hprev : Packed rem prev' fp) (hsc : sc < P) :
    Packed rem (reduce2 m16 m20 (vec + bias1 - sc * prev'))
      (fun j => fv j - (sc : ZMod P) * fp j) := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hBD : BOUND = 70000 := rfl
  have hP : P = 65521 := rfl
  have hC1 : C1 = 4586470000 := rfl
  have hadd_bd : ∀ k, rawLane vec k + rawLane bias1 k < 2 ^ B := by
    intro k
    cases k with
    | zero => rw [hvec.1]; have := hb1.1; omega
    | succ j =>
      rw [hb1.2 j]
      by_cases hj : j < rem
      · rw [if_pos hj]; have := (hvec.2.1 j hj).1; omega
      · rw [if_neg hj, hvec.2.2 j (by omega)]; omega
  have hmul_bd : ∀ k, sc * rawLane prev' k < 2 ^ B := by
    intro k
    cases k with
    | zero => rw [hprev.1]; omega
    | succ j =>
      by_cases hj : j < rem
      · have := (hprev.2.1 j hj).1; nlinarith
      · rw [hprev.2.2 j (by omega)]; omega
  have hsub_le : ∀ k, rawLane (sc * prev') k ≤ rawLane (vec + bias1) k := by
    intro k
    rw [rawLane_mul_left hmul_bd k, rawLane_add hadd_bd k]
    cases k with
    | zero => rw [hprev.1]; omega
    | succ j =>
      rw [hb1.2 j]
      by_cases hj : j < rem
      · rw [if_pos hj]; have := (hprev.2.1 j hj).1; nlinarith
      · rw [if_neg hj, hprev.2.2 j (by omega)]; omega
  have hx0 : rawLane (vec + bias1 - sc * prev') 0 < 2 ^ 16 := by
    rw [rawLane_sub hsub_le 0, rawLane_add hadd_bd 0, rawLane_mul_left hmul_bd 0, hvec.1, hprev.1]
    have := hb1.1; omega
  have hred := reduce2_spec hm16 hm20 hx0
  refine ⟨hred.1, ?_, hred.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
  refine ⟨hlt, ?_⟩
  rw [hzm, rawLane_sub hsub_le (j + 1), rawLane_add hadd_bd (j + 1), rawLane_mul_left hmul_bd (j + 1),
    hb1.2 j, if_pos hj]
  have hle_j : sc * rawLane prev' (j + 1) ≤ rawLane vec (j + 1) + C1 := by
    have := (hprev.2.1 j hj).1; nlinarith
  rw [Nat.cast_sub hle_j, Nat.cast_add, C1_zmod_zero, add_zero, Nat.cast_mul,
    (hvec.2.1 j hj).2, (hprev.2.1 j hj).2]

private lemma packed_scale {rem m16 m20 x sc : ℕ} {f : Fin rem → ZMod P}
    (hm16 : IsM16 rem m16) (hm20 : IsM20 rem m20) (hx : Packed rem x f) (hsc : sc < P) :
    Packed rem (reduce2 m16 m20 (sc * x)) (fun j => (sc : ZMod P) * f j) := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hBD : BOUND = 70000 := rfl
  have hP : P = 65521 := rfl
  have hmul_bd : ∀ k, sc * rawLane x k < 2 ^ B := by
    intro k
    cases k with
    | zero => rw [hx.1]; omega
    | succ j =>
      by_cases hj : j < rem
      · have := (hx.2.1 j hj).1; nlinarith
      · rw [hx.2.2 j (by omega)]; omega
  have hx0 : rawLane (sc * x) 0 < 2 ^ 16 := by
    rw [rawLane_mul_left hmul_bd 0, hx.1]; omega
  have hred := reduce2_spec hm16 hm20 hx0
  refine ⟨hred.1, ?_, hred.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
  refine ⟨hlt, ?_⟩
  rw [hzm, rawLane_mul_left hmul_bd (j + 1), Nat.cast_mul, (hx.2.1 j hj).2]

private structure State where
  rem : ℕ
  m16 : ℕ
  m20 : ℕ
  bias3 : ℕ
  bias1 : ℕ
  q : ℕ
  prev : ℕ
  u0 : ℕ
  v0 : ℕ
  v1 : ℕ

private def stepSchur (s : State) : Option State :=
  evalNat (((s.q >>> B) &&& MASK_LANE) % P) fun a =>
  if a == 0 then none
  else
    evalNat (s.rem - 1) fun rem =>
    evalNat (powMod a (P - 2)) fun inv =>
    evalNat (shrink16 rem s.m16) fun m16 =>
    evalNat (shrink0 rem s.m20) fun m20 =>
    evalNat (shrink0 rem s.bias3) fun bias3 =>
    evalNat (shrink0 rem s.bias1) fun bias1 =>
    evalNat (shiftVec s.q) fun b =>
    evalNat (shiftVec s.u0) fun u0_r =>
    evalNat (shiftVec s.v0) fun v0_r =>
    evalNat (shiftVec s.v1) fun v1_r =>
    evalNat (shiftVec s.prev) fun prev_r =>
    evalNat (((s.prev >>> B) &&& MASK_LANE) % P) fun p0 =>
    evalNat (((s.u0 >>> B) &&& MASK_LANE) % P) fun u0_0 =>
    evalNat (((s.v0 >>> B) &&& MASK_LANE) % P) fun v0_0 =>
    evalNat (((s.v1 >>> B) &&& MASK_LANE) % P) fun v1_0 =>
    let pos := u0_0 * v0_r + p0 * b + shiftVec b + (b <<< B) + (a <<< B)
    let neg := v0_0 * u0_r + (v1_0 <<< (B * rem)) + a * prev_r
    evalNat (reduce2 m16 m20 (pos + bias3 - neg)) fun col =>
    evalNat (reduce2 m16 m20 (inv * b)) fun prev' =>
    evalNat (((b >>> B) &&& MASK_LANE) % P) fun b0 =>
    evalNat (reduce2 m16 m20 (col + bias1 - b0 * prev')) fun q' =>
    evalNat (reduce2 m16 m20 (u0_r + bias1 - u0_0 * prev')) fun u0' =>
    evalNat (reduce2 m16 m20 (v0_r + bias1 - v0_0 * prev')) fun v0' =>
    evalNat (reduce2 m16 m20 (v1_r + bias1 - v1_0 * prev')) fun v1' =>
    some { rem, m16, m20, bias3, bias1, q := q', prev := prev', u0 := u0', v0 := v0', v1 := v1' }

private def runPow2 : ℕ → State → Option State
  | 0, s => stepSchur s
  | d + 1, s =>
    match runPow2 d s with
    | none => none
    | some s1 => runPow2 d s1

private def runStepsGo : ℕ → ℕ → ℕ → State → Option State
  | 0, _, _, cur => some cur
  | fuel + 1, k, d, cur =>
    if k == 0 then some cur
    else if k % 2 == 1 then
      match runPow2 d cur with
      | none => none
      | some nxt => runStepsGo fuel (k / 2) (d + 1) nxt
    else
      runStepsGo fuel (k / 2) (d + 1) cur

private def runSteps (n : ℕ) (s : State) : Option State := runStepsGo 16 n 0 s

private abbrev lamP : ZMod P := (6009 : ZMod P)

private lemma polyM_eq_matM (n : ℕ) : polyM lamP hFun n = matM n := rfl

private def StateInv (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N) (s : State) : Prop :=
  s.rem = N - k ∧
  IsM16 (N - k) s.m16 ∧
  IsM20 (N - k) s.m20 ∧
  IsBias (N - k) C3 s.bias3 ∧
  IsBias (N - k) C1 s.bias1 ∧
  (matM k).det ≠ 0 ∧
  Packed (N - k) s.q (fun j => S lamP hFun hkN.le j ⟨0, by omega⟩) ∧
  Packed (N - k) s.prev (pVec lamP hFun hkN.le hk1) ∧
  Packed (N - k) s.u0 (G lamP hFun hkN.le *ᵥ u0Vec (ZMod P) N) ∧
  Packed (N - k) s.v0 (G lamP hFun hkN.le *ᵥ v0Vec hFun N) ∧
  Packed (N - k) s.v1 (G lamP hFun hkN.le *ᵥ v1Vec hFun N)

private lemma head_scalar_eq {rem x : ℕ} {f : Fin rem → ZMod P} (hx : Packed rem x f) (hpos : 0 < rem) :
    ((x >>> B) &&& MASK_LANE) % P < P ∧
    ((((x >>> B) &&& MASK_LANE) % P : ℕ) : ZMod P) = f ⟨0, hpos⟩ := by
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  rw [ZMod.natCast_mod, rawLane_and_mask_lane]
  exact (hx.2.1 0 hpos).2

private lemma stepSchur_sound {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < N) {s s' : State}
    (hinv : StateInv k hk1 (by omega) s) (hstep : stepSchur s = some s') :
    (matM (k + 1)).det ≠ 0 ∧ StateInv (k + 1) (by omega) hk2 s' := by
  have hN : N = 10000 := rfl
  have h2B : 2 ^ B = 68719476736 := by decide
  have hBD : BOUND = 70000 := rfl
  have hP : P = 65521 := rfl
  have hPB : P * BOUND = 4586470000 := by decide
  have hC3 : C3 = 13759410000 := rfl
  obtain ⟨hrem, hm16, hm20, hb3, hb1, hdet, hq, hprev, hu0, hv0, hv1⟩ := hinv
  unfold stepSchur at hstep
  simp only [evalNat_eq] at hstep
  set a := ((s.q >>> B) &&& MASK_LANE) % P
  by_cases ha0 : a = 0
  · simp [ha0] at hstep
  · simp only [ha0, beq_iff_eq, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    have ha_lt : a < P := Nat.mod_lt _ (by decide)
    have ha_eq : (a : ZMod P) = S lamP hFun (by omega : k ≤ N) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      (head_scalar_eq hq (by omega)).2
    have ha_ne : (a : ZMod P) ≠ 0 := by
      intro hz
      have hdiv : P ∣ a := (ZMod.natCast_eq_zero_iff a P).mp hz
      have : a = 0 := Nat.eq_zero_of_dvd_of_lt hdiv ha_lt
      exact ha0 this
    have hS00_ne : S lamP hFun (by omega : k ≤ N) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
      rwa [← ha_eq]
    have hrem_eq : s.rem - 1 = N - (k + 1) := by omega
    have hrem_lt : s.rem - 1 < 2 ^ 16 := by omega
    have hN_sub : N - k = (N - (k + 1)) + 1 := by omega
    -- Transfer Packed / IsM16 / IsM20 / IsBias across N - k = (N - (k+1)) + 1
    have hm16' : IsM16 (N - (k + 1)) (shrink16 (s.rem - 1) s.m16) := by
      rw [hrem_eq]; exact isM16_shrink16 (by rwa [← hN_sub]) (by omega)
    have hm20' : IsM20 (N - (k + 1)) (shrink0 (s.rem - 1) s.m20) := by
      rw [hrem_eq]; exact isM20_shrink0 (by rwa [← hN_sub]) (by omega)
    have hb3' : IsBias (N - (k + 1)) C3 (shrink0 (s.rem - 1) s.bias3) := by
      rw [hrem_eq]; exact isBias_shrink0 (by rwa [← hN_sub]) (by omega)
    have hb1' : IsBias (N - (k + 1)) C1 (shrink0 (s.rem - 1) s.bias1) := by
      rw [hrem_eq]; exact isBias_shrink0 (by rwa [← hN_sub]) (by omega)
    -- Shifted packed vectors
    have hb_pack : Packed (N - (k + 1)) (shiftVec s.q)
        (fun j => S lamP hFun (by omega : k ≤ N) ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩) := by
      refine ⟨rawLane_shiftVec s.q 0, ?_, ?_⟩
      · intro j hj; rw [rawLane_shiftVec s.q (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hq.2.1 (j + 1) (by omega)
      · intro j hj; rw [rawLane_shiftVec s.q (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hq.2.2 (j + 1) (by omega)
    have hu0_pack : Packed (N - (k + 1)) (shiftVec s.u0)
        (fun j => (G lamP hFun (by omega : k ≤ N) *ᵥ u0Vec (ZMod P) N) ⟨j.val + 1, by omega⟩) := by
      refine ⟨rawLane_shiftVec s.u0 0, ?_, ?_⟩
      · intro j hj; rw [rawLane_shiftVec s.u0 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hu0.2.1 (j + 1) (by omega)
      · intro j hj; rw [rawLane_shiftVec s.u0 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hu0.2.2 (j + 1) (by omega)
    have hv0_pack : Packed (N - (k + 1)) (shiftVec s.v0)
        (fun j => (G lamP hFun (by omega : k ≤ N) *ᵥ v0Vec hFun N) ⟨j.val + 1, by omega⟩) := by
      refine ⟨rawLane_shiftVec s.v0 0, ?_, ?_⟩
      · intro j hj; rw [rawLane_shiftVec s.v0 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hv0.2.1 (j + 1) (by omega)
      · intro j hj; rw [rawLane_shiftVec s.v0 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hv0.2.2 (j + 1) (by omega)
    have hv1_pack : Packed (N - (k + 1)) (shiftVec s.v1)
        (fun j => (G lamP hFun (by omega : k ≤ N) *ᵥ v1Vec hFun N) ⟨j.val + 1, by omega⟩) := by
      refine ⟨rawLane_shiftVec s.v1 0, ?_, ?_⟩
      · intro j hj; rw [rawLane_shiftVec s.v1 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hv1.2.1 (j + 1) (by omega)
      · intro j hj; rw [rawLane_shiftVec s.v1 (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hv1.2.2 (j + 1) (by omega)
    have hpr_pack : Packed (N - (k + 1)) (shiftVec s.prev)
        (fun j => pVec lamP hFun (by omega : k ≤ N) hk1 ⟨j.val + 1, by omega⟩) := by
      refine ⟨rawLane_shiftVec s.prev 0, ?_, ?_⟩
      · intro j hj; rw [rawLane_shiftVec s.prev (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hprev.2.1 (j + 1) (by omega)
      · intro j hj; rw [rawLane_shiftVec s.prev (j + 1), if_neg (Nat.succ_ne_zero j)]
        exact hprev.2.2 (j + 1) (by omega)
    -- Head scalars
    obtain ⟨hp0_lt, hp0_eq⟩ := head_scalar_eq hprev (by omega : 0 < N - k)
    obtain ⟨hu00_lt, hu00_eq⟩ := head_scalar_eq hu0 (by omega : 0 < N - k)
    obtain ⟨hv00_lt, hv00_eq⟩ := head_scalar_eq hv0 (by omega : 0 < N - k)
    obtain ⟨hv10_lt, hv10_eq⟩ := head_scalar_eq hv1 (by omega : 0 < N - k)
    obtain ⟨hinv_lt, hinv_eq⟩ := powMod_inv ha_ne
    obtain ⟨hb0_lt, hb0_eq⟩ := head_scalar_eq hb_pack (by omega : 0 < N - (k + 1))
    -- Apply algebraic Schur step theorem
    obtain ⟨hdet', hpNext_eq, hGNext_eq, hSNext_eq⟩ :=
      schur_step_updates lamP hFun hk1 hk2 hdet hS00_ne
    -- Prove prev' is Packed for pVec (k + 1)
    have hprev'_pack : Packed (N - (k + 1))
        (reduce2 (shrink16 (s.rem - 1) s.m16) (shrink0 (s.rem - 1) s.m20) (powMod a (P - 2) * shiftVec s.q))
        (pVec lamP hFun hk2.le (by omega)) := by
      have hsc := packed_scale hm16' hm20' hb_pack hinv_lt
      refine ⟨hsc.1, ?_, hsc.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hsc.2.1 j hj
      refine ⟨hlt, ?_⟩
      rw [hzm, hinv_eq, ha_eq, ← hpNext_eq ⟨j, hj⟩]
    -- Prove col is Packed for S_k ⟨1, _⟩ ⟨j + 1, _⟩
    set m16' := shrink16 (s.rem - 1) s.m16
    set m20' := shrink0 (s.rem - 1) s.m20
    set bias3' := shrink0 (s.rem - 1) s.bias3
    set b := shiftVec s.q
    set u0_r := shiftVec s.u0
    set v0_r := shiftVec s.v0
    set prev_r := shiftVec s.prev
    set p0 := ((s.prev >>> B) &&& MASK_LANE) % P
    set u0_0 := ((s.u0 >>> B) &&& MASK_LANE) % P
    set v0_0 := ((s.v0 >>> B) &&& MASK_LANE) % P
    set v1_0 := ((s.v1 >>> B) &&& MASK_LANE) % P
    set rem' := s.rem - 1
    set pos := u0_0 * v0_r + p0 * b + shiftVec b + (b <<< B) + (a <<< B)
    set neg := v0_0 * u0_r + (v1_0 <<< (B * rem')) + a * prev_r
    have hpos_lane : ∀ r, rawLane pos r =
        u0_0 * rawLane v0_r r + p0 * rawLane b r + rawLane (shiftVec b) r +
        rawLane (b <<< B) r + rawLane (a <<< B) r ∧
        rawLane pos r < 2 * (P * BOUND) + 2 * BOUND + P := by
      have hm_u0v0 : ∀ r, u0_0 * rawLane v0_r r < P * BOUND := fun r => by
        cases r with
        | zero => rw [hv0_pack.1]; omega
        | succ j => by_cases hj : j < N - (k + 1)
                    · exact Nat.mul_lt_mul'' hu00_lt (hv0_pack.2.1 j hj).1
                    · rw [hv0_pack.2.2 j (by omega)]; omega
      have hm_u0v0' : ∀ r, u0_0 * rawLane v0_r r < 2 ^ B := fun r => by have := hm_u0v0 r; omega
      have hm_p0b : ∀ r, p0 * rawLane b r < P * BOUND := fun r => by
        cases r with
        | zero => rw [hb_pack.1]; omega
        | succ j => by_cases hj : j < N - (k + 1)
                    · exact Nat.mul_lt_mul'' hp0_lt (hb_pack.2.1 j hj).1
                    · rw [hb_pack.2.2 j (by omega)]; omega
      have hm_p0b' : ∀ r, p0 * rawLane b r < 2 ^ B := fun r => by have := hm_p0b r; omega
      have hb_all : ∀ r, rawLane b r < BOUND := fun r => by
        cases r with
        | zero => rw [hb_pack.1]; omega
        | succ j => by_cases hj : j < N - (k + 1)
                    · exact (hb_pack.2.1 j hj).1
                    · rw [hb_pack.2.2 j (by omega)]; omega
      have hsb_all : ∀ r, rawLane (shiftVec b) r < BOUND := fun r => by
        rw [rawLane_shiftVec]; split_ifs
        · omega
        · exact hb_all (r + 1)
      have hbl_all : ∀ r, rawLane (b <<< B) r < BOUND := fun r => by
        rw [rawLane_shiftLeft_B]; split_ifs
        · omega
        · exact hb_all (r - 1)
      have hal_all : ∀ r, rawLane (a <<< B) r < P := fun r => by
        have h1 := rawLane_single a 1 r (by omega)
        simp only [mul_one] at h1
        rw [h1]; split_ifs <;> omega
      have h1 : ∀ r, rawLane (u0_0 * v0_r) r < P * BOUND := fun r => by
        rw [rawLane_mul_left hm_u0v0' r]; exact hm_u0v0 r
      have h2 : ∀ r, rawLane (p0 * b) r < P * BOUND := fun r => by
        rw [rawLane_mul_left hm_p0b' r]; exact hm_p0b r
      have ha12 : ∀ r, rawLane (u0_0 * v0_r) r + rawLane (p0 * b) r < 2 ^ B := fun r => by
        have := h1 r; have := h2 r; omega
      have ha123 : ∀ r, rawLane (u0_0 * v0_r + p0 * b) r + rawLane (shiftVec b) r < 2 ^ B := fun r => by
        rw [rawLane_add ha12 r]; have := h1 r; have := h2 r; have := hsb_all r; omega
      have ha1234 : ∀ r, rawLane (u0_0 * v0_r + p0 * b + shiftVec b) r + rawLane (b <<< B) r < 2 ^ B := fun r => by
        rw [rawLane_add ha123 r, rawLane_add ha12 r]
        have := h1 r; have := h2 r; have := hsb_all r; have := hbl_all r; omega
      have ha12345 : ∀ r, rawLane (u0_0 * v0_r + p0 * b + shiftVec b + (b <<< B)) r + rawLane (a <<< B) r < 2 ^ B := fun r => by
        rw [rawLane_add ha1234 r, rawLane_add ha123 r, rawLane_add ha12 r]
        have := h1 r; have := h2 r; have := hsb_all r; have := hbl_all r; have := hal_all r; omega
      intro r
      have heq : rawLane pos r = u0_0 * rawLane v0_r r + p0 * rawLane b r + rawLane (shiftVec b) r +
          rawLane (b <<< B) r + rawLane (a <<< B) r := by
        dsimp only [pos]
        rw [rawLane_add ha12345 r, rawLane_add ha1234 r, rawLane_add ha123 r, rawLane_add ha12 r,
          rawLane_mul_left hm_u0v0' r, rawLane_mul_left hm_p0b' r]
      refine ⟨heq, ?_⟩
      have := hm_u0v0 r; have := hm_p0b r; have := hsb_all r; have := hbl_all r; have := hal_all r
      omega
    have hneg_lane : ∀ r, rawLane neg r =
        v0_0 * rawLane u0_r r + rawLane (v1_0 <<< (B * rem')) r + a * rawLane prev_r r := by
      have hm_v0u0 : ∀ r, v0_0 * rawLane u0_r r < P * BOUND := fun r => by
        cases r with
        | zero => rw [hu0_pack.1]; omega
        | succ j => by_cases hj : j < N - (k + 1)
                    · exact Nat.mul_lt_mul'' hv00_lt (hu0_pack.2.1 j hj).1
                    · rw [hu0_pack.2.2 j (by omega)]; omega
      have hm_v0u0' : ∀ r, v0_0 * rawLane u0_r r < 2 ^ B := fun r => by have := hm_v0u0 r; omega
      have hm_apr : ∀ r, a * rawLane prev_r r < P * BOUND := fun r => by
        cases r with
        | zero => rw [hpr_pack.1]; omega
        | succ j => by_cases hj : j < N - (k + 1)
                    · exact Nat.mul_lt_mul'' ha_lt (hpr_pack.2.1 j hj).1
                    · rw [hpr_pack.2.2 j (by omega)]; omega
      have hm_apr' : ∀ r, a * rawLane prev_r r < 2 ^ B := fun r => by have := hm_apr r; omega
      have h1 : ∀ r, rawLane (v0_0 * u0_r) r < P * BOUND := fun r => by
        rw [rawLane_mul_left hm_v0u0' r]; exact hm_v0u0 r
      have h2 : ∀ r, rawLane (v1_0 <<< (B * rem')) r < P := fun r => by
        rw [rawLane_single v1_0 rem' r (by omega)]; split_ifs <;> omega
      have h3 : ∀ r, rawLane (a * prev_r) r < P * BOUND := fun r => by
        rw [rawLane_mul_left hm_apr' r]; exact hm_apr r
      have hn12 : ∀ r, rawLane (v0_0 * u0_r) r + rawLane (v1_0 <<< (B * rem')) r < 2 ^ B := fun r => by
        have := h1 r; have := h2 r; omega
      have hn123 : ∀ r, rawLane (v0_0 * u0_r + (v1_0 <<< (B * rem'))) r + rawLane (a * prev_r) r < 2 ^ B := fun r => by
        rw [rawLane_add hn12 r]; have := h1 r; have := h2 r; have := h3 r; omega
      intro r
      dsimp only [neg]
      rw [rawLane_add hn123 r, rawLane_add hn12 r, rawLane_mul_left hm_v0u0' r, rawLane_mul_left hm_apr' r]
    have hpb_bd : ∀ r, rawLane pos r + rawLane bias3' r < 2 ^ B := by
      intro r
      have hp := (hpos_lane r).2
      cases r with
      | zero => have := hb3'.1; omega
      | succ j => rw [hb3'.2 j]; split_ifs <;> omega
    have hsub_le : ∀ r, rawLane neg r ≤ rawLane (pos + bias3') r := by
      intro r
      rw [rawLane_add hpb_bd r, hneg_lane r]
      cases r with
      | zero =>
        rw [hu0_pack.1, hpr_pack.1, rawLane_single v1_0 rem' 0 (by omega), if_neg (by omega)]
        omega
      | succ j =>
        rw [hb3'.2 j, rawLane_single v1_0 rem' (j + 1) (by omega)]
        by_cases hj : j < N - (k + 1)
        · rw [if_pos hj]
          have hm1 : v0_0 * rawLane u0_r (j + 1) < P * BOUND := Nat.mul_lt_mul'' hv00_lt (hu0_pack.2.1 j hj).1
          have hm2 : a * rawLane prev_r (j + 1) < P * BOUND := Nat.mul_lt_mul'' ha_lt (hpr_pack.2.1 j hj).1
          split_ifs <;> omega
        · rw [if_neg hj, hu0_pack.2.2 j (by omega), hpr_pack.2.2 j (by omega), if_neg (by omega)]
          omega
    have hcol0 : rawLane (pos + bias3' - neg) 0 < 2 ^ 16 := by
      rw [rawLane_sub hsub_le 0, rawLane_add hpb_bd 0, (hpos_lane 0).1, hneg_lane 0,
        hv0_pack.1, hb_pack.1, hu0_pack.1, hpr_pack.1, rawLane_shiftVec, rawLane_shiftLeft_B,
        rawLane_shiftLeft_B, rawLane_single v1_0 rem' 0 (by omega)]
      simp only [↓reduceIte, mul_zero, add_zero, show ¬ (0 = rem') by omega]
      have := hb3'.1; omega
    have hcol_pack : Packed (N - (k + 1)) (reduce2 m16' m20' (pos + bias3' - neg))
        (fun j => S lamP hFun (by omega : k ≤ N) ⟨1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
      have hred := reduce2_spec hm16' hm20' hcol0
      refine ⟨hred.1, ?_, hred.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
      refine ⟨hlt, ?_⟩
      rw [hzm, rawLane_sub hsub_le (j + 1), rawLane_add hpb_bd (j + 1), (hpos_lane (j + 1)).1,
        hneg_lane (j + 1), hb3'.2 j, if_pos hj]
      have hle_j : v0_0 * rawLane u0_r (j + 1) + rawLane (v1_0 <<< (B * rem')) (j + 1) +
          a * rawLane prev_r (j + 1) ≤
          u0_0 * rawLane v0_r (j + 1) + p0 * rawLane b (j + 1) + rawLane (shiftVec b) (j + 1) +
          rawLane (b <<< B) (j + 1) + rawLane (a <<< B) (j + 1) + C3 := by
        have hm1 : v0_0 * rawLane u0_r (j + 1) < P * BOUND := Nat.mul_lt_mul'' hv00_lt (hu0_pack.2.1 j hj).1
        have hm2 : a * rawLane prev_r (j + 1) < P * BOUND := Nat.mul_lt_mul'' ha_lt (hpr_pack.2.1 j hj).1
        rw [rawLane_single v1_0 rem' (j + 1) (by omega)]; split_ifs <;> omega
      rw [Nat.cast_sub hle_j, Nat.cast_add, C3_zmod_zero, add_zero]
      push_cast
      rw [hu00_eq, hv00_eq, hp0_eq, ha_eq,
        (hv0_pack.2.1 j hj).2, (hb_pack.2.1 j hj).2, (hu0_pack.2.1 j hj).2, (hpr_pack.2.1 j hj).2]
      -- Match each shifted term to S_row1_formula
      have h_sb : (rawLane (shiftVec b) (j + 1) : ZMod P) =
          if h : j + 2 < N - k then S lamP hFun (by omega : k ≤ N) ⟨j + 2, h⟩ ⟨0, by omega⟩ else 0 := by
        rw [rawLane_shiftVec b (j + 1), if_neg (Nat.succ_ne_zero j)]
        by_cases h2 : j + 2 < N - k
        · rw [dif_pos h2]; exact (hb_pack.2.1 (j + 1) (by omega)).2
        · rw [dif_neg h2, hb_pack.2.2 (j + 1) (by omega), Nat.cast_zero]
      have h_bl_al : (rawLane (b <<< B) (j + 1) : ZMod P) + (rawLane (a <<< B) (j + 1) : ZMod P) =
          if j = 0 then S lamP hFun (by omega : k ≤ N) ⟨0, by omega⟩ ⟨0, by omega⟩
          else S lamP hFun (by omega : k ≤ N) ⟨j, by omega⟩ ⟨0, by omega⟩ := by
        rw [rawLane_shiftLeft_B b (j + 1), if_neg (Nat.succ_ne_zero j)]
        have ha1 := rawLane_single a 1 (j + 1) (by omega)
        simp only [mul_one] at ha1
        rw [ha1]
        by_cases hj0 : j = 0
        · subst hj0; simp [hb_pack.1, ha_eq]
        · have hne : j + 1 ≠ 1 := by omega
          rw [if_neg hne, if_neg hj0, Nat.cast_zero, add_zero]
          have hsub1 : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hsub1]
          have hbj := (hb_pack.2.1 (j - 1) (by omega)).2
          convert hbj using 2; ext; dsimp; omega
      have h_v1 : (rawLane (v1_0 <<< (B * rem')) (j + 1) : ZMod P) =
          if j = N - (k + 1) - 1 then (G lamP hFun (by omega : k ≤ N) *ᵥ v1Vec hFun N) ⟨0, by omega⟩ else 0 := by
        rw [rawLane_single v1_0 rem' (j + 1) (by omega)]
        by_cases hlast : j = N - (k + 1) - 1
        · rw [if_pos (by omega), if_pos hlast, hv10_eq]
        · rw [if_neg (by omega), if_neg hlast, Nat.cast_zero]
      rw [h_sb, h_v1]
      have hrow1 := S_row1_formula lamP hFun hk1 hk2 hdet ⟨j, hj⟩
      dsimp only at hrow1
      rw [hrow1]
      linear_combination h_bl_al
    -- Now assemble q', u0', v0', v1' via packed_update_sub!
    set col := reduce2 m16' m20' (pos + bias3' - neg)
    set prev' := reduce2 m16' m20' (powMod a (P - 2) * b)
    set bias1' := shrink0 rem' s.bias1
    set b0 := ((b >>> B) &&& MASK_LANE) % P
    have hq'_pack : Packed (N - (k + 1)) (reduce2 m16' m20' (col + bias1' - b0 * prev'))
        (fun j => S lamP hFun hk2.le j ⟨0, by omega⟩) := by
      have hu := packed_update_sub hm16' hm20' hb1' hcol_pack hprev'_pack hb0_lt
      refine ⟨hu.1, ?_, hu.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hu.2.1 j hj
      refine ⟨hlt, ?_⟩
      dsimp only at hzm ⊢
      rw [hzm, hb0_eq, hpNext_eq ⟨j, hj⟩, hSNext_eq ⟨j, hj⟩]
    have hu0'_pack : Packed (N - (k + 1)) (reduce2 m16' m20' (u0_r + bias1' - u0_0 * prev'))
        (G lamP hFun hk2.le *ᵥ u0Vec (ZMod P) N) := by
      have hu := packed_update_sub hm16' hm20' hb1' hu0_pack hprev'_pack hu00_lt
      refine ⟨hu.1, ?_, hu.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hu.2.1 j hj
      refine ⟨hlt, ?_⟩
      dsimp only at hzm ⊢
      rw [hzm, hu00_eq, hpNext_eq ⟨j, hj⟩, hGNext_eq (u0Vec (ZMod P) N) ⟨j, hj⟩]
    have hv0'_pack : Packed (N - (k + 1)) (reduce2 m16' m20' (v0_r + bias1' - v0_0 * prev'))
        (G lamP hFun hk2.le *ᵥ v0Vec hFun N) := by
      have hu := packed_update_sub hm16' hm20' hb1' hv0_pack hprev'_pack hv00_lt
      refine ⟨hu.1, ?_, hu.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hu.2.1 j hj
      refine ⟨hlt, ?_⟩
      dsimp only at hzm ⊢
      rw [hzm, hv00_eq, hpNext_eq ⟨j, hj⟩, hGNext_eq (v0Vec hFun N) ⟨j, hj⟩]
    have hv1'_pack : Packed (N - (k + 1)) (reduce2 m16' m20' (shiftVec s.v1 + bias1' - v1_0 * prev'))
        (G lamP hFun hk2.le *ᵥ v1Vec hFun N) := by
      have hu := packed_update_sub hm16' hm20' hb1' hv1_pack hprev'_pack hv10_lt
      refine ⟨hu.1, ?_, hu.2.2⟩
      intro j hj
      obtain ⟨hlt, hzm⟩ := hu.2.1 j hj
      refine ⟨hlt, ?_⟩
      dsimp only at hzm ⊢
      rw [hzm, hv10_eq, hpNext_eq ⟨j, hj⟩, hGNext_eq (v1Vec hFun N) ⟨j, hj⟩]
    have hdet'_m : (matM (k + 1)).det ≠ 0 := hdet'
    refine ⟨hdet'_m, ?_⟩
    unfold StateInv
    dsimp only
    exact ⟨hrem_eq, hm16', hm20', hb3', hb1', hdet'_m, hq'_pack, hprev'_pack, hu0'_pack, hv0'_pack, hv1'_pack⟩

private lemma runPow2_sound (d : ℕ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k + 2 ^ d < N) (s s' : State),
      StateInv k hk1 (lt_of_le_of_lt (Nat.le_add_right k (2 ^ d)) hkd) s → runPow2 d s = some s' →
      (∀ n, k ≤ n → n ≤ k + 2 ^ d → (matM n).det ≠ 0) ∧
      StateInv (k + 2 ^ d) (le_trans hk1 (Nat.le_add_right k (2 ^ d))) hkd s' := by
  induction d with
  | zero =>
    intro k hk1 hkd s s' hinv hrun
    have ⟨hdet', hinv'⟩ := stepSchur_sound hk1 hkd hinv hrun
    refine ⟨?_, hinv'⟩
    intro n h1 h2
    have hcases : n = k ∨ n = k + 1 := by omega
    rcases hcases with rfl | rfl
    · exact hinv.2.2.2.2.2.1
    · exact hdet'
  | succ d ih =>
    intro k hk1 hkd s s' hinv hrun
    unfold runPow2 at hrun
    cases h1 : runPow2 d s with
    | none => rw [h1] at hrun; cases hrun
    | some s1 =>
      rw [h1] at hrun
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hpos : 0 ≤ 2 ^ d := Nat.zero_le _
      have hkd1 : k + 2 ^ d < N := by
        have : k + 2 ^ d ≤ k + 2 ^ (d + 1) := by omega
        exact lt_of_le_of_lt this hkd
      obtain ⟨hd1, hinv1⟩ := ih k hk1 hkd1 s s1 hinv h1
      have hkd2 : (k + 2 ^ d) + 2 ^ d < N := by
        have : (k + 2 ^ d) + 2 ^ d = k + 2 ^ (d + 1) := by omega
        rwa [this]
      obtain ⟨hd2, hinv2⟩ := ih (k + 2 ^ d) (le_trans hk1 (Nat.le_add_right k (2 ^ d))) hkd2 s1 s' hinv1 hrun
      refine ⟨?_, ?_⟩
      · intro n hn1 hn2
        by_cases hmid : n ≤ k + 2 ^ d
        · exact hd1 n hn1 hmid
        · exact hd2 n (by omega) (by omega)
      · convert hinv2 using 1; omega

private lemma runStepsGo_sound (fuel : ℕ) :
    ∀ (steps d k : ℕ) (hk1 : 1 ≤ k) (hkn : k + steps * 2 ^ d < N) (s s' : State),
      steps < 2 ^ fuel →
      StateInv k hk1 (lt_of_le_of_lt (Nat.le_add_right k (steps * 2 ^ d)) hkn) s →
      runStepsGo fuel steps d s = some s' →
      (∀ n, k ≤ n → n ≤ k + steps * 2 ^ d → (matM n).det ≠ 0) ∧
      StateInv (k + steps * 2 ^ d) (le_trans hk1 (Nat.le_add_right k (steps * 2 ^ d))) hkn s' := by
  induction fuel with
  | zero =>
    intro steps d k hk1 hkn s s' hst hinv hrun
    have hs0 : steps = 0 := by omega
    subst hs0
    simp only [runStepsGo, Option.some.injEq] at hrun
    subst hrun
    refine ⟨?_, by simpa using hinv⟩
    intro n h1 h2
    have : n = k := by omega
    subst this; exact hinv.2.2.2.2.2.1
  | succ fuel ih =>
    intro steps d k hk1 hkn s s' hst hinv hrun
    unfold runStepsGo at hrun
    by_cases hs0 : steps = 0
    · subst hs0
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      refine ⟨?_, by simpa using hinv⟩
      intro n h1 h2
      have : n = k := by omega
      subst this; exact hinv.2.2.2.2.2.1
    · simp only [hs0, beq_iff_eq, ↓reduceIte] at hrun
      have hst2 : steps / 2 < 2 ^ fuel := by rw [pow_succ] at hst; omega
      by_cases hodd : steps % 2 = 1
      · simp only [hodd, ↓reduceIte] at hrun
        cases h1 : runPow2 d s with
        | none => rw [h1] at hrun; cases hrun
        | some nxt =>
          rw [h1] at hrun
          have hstep_eq : steps * 2 ^ d = 2 ^ d + (steps / 2) * 2 ^ (d + 1) := by
            have hk' : steps = 2 * (steps / 2) + 1 := by omega
            calc steps * 2 ^ d = (2 * (steps / 2) + 1) * 2 ^ d := by rw [← hk']
              _ = 2 ^ d + (steps / 2) * (2 ^ d * 2) := by ring
              _ = 2 ^ d + (steps / 2) * 2 ^ (d + 1) := by rw [pow_succ]
          have hkd : k + 2 ^ d < N := by
            have : k + 2 ^ d ≤ k + steps * 2 ^ d := by rw [hstep_eq]; omega
            exact lt_of_le_of_lt this hkn
          obtain ⟨hd1, hinv1⟩ := runPow2_sound d k hk1 hkd s nxt hinv h1
          have hkn2 : (k + 2 ^ d) + (steps / 2) * 2 ^ (d + 1) < N := by
            have : (k + 2 ^ d) + (steps / 2) * 2 ^ (d + 1) = k + steps * 2 ^ d := by rw [hstep_eq]; omega
            rwa [this]
          obtain ⟨hd2, hinv2⟩ := ih (steps / 2) (d + 1) (k + 2 ^ d)
            (le_trans hk1 (Nat.le_add_right k (2 ^ d))) hkn2 nxt s' hst2 hinv1 hrun
          refine ⟨?_, ?_⟩
          · intro n hn1 hn2
            by_cases hmid : n ≤ k + 2 ^ d
            · exact hd1 n hn1 hmid
            · exact hd2 n (by omega) (by omega)
          · convert hinv2 using 1; omega
      · simp only [hodd, ↓reduceIte] at hrun
        have hstep_eq : steps * 2 ^ d = (steps / 2) * 2 ^ (d + 1) := by
          have hk' : steps = 2 * (steps / 2) := by omega
          calc steps * 2 ^ d = (2 * (steps / 2)) * 2 ^ d := by rw [← hk']
            _ = (steps / 2) * (2 ^ d * 2) := by ring
            _ = (steps / 2) * 2 ^ (d + 1) := by rw [pow_succ]
        have hkn2 : k + (steps / 2) * 2 ^ (d + 1) < N := by rwa [← hstep_eq]
        obtain ⟨hd2, hinv2⟩ := ih (steps / 2) (d + 1) k hk1 hkn2 s s' hst2 hinv hrun
        refine ⟨?_, ?_⟩
        · intro n hn1 hn2; exact hd2 n hn1 (by omega)
        · convert hinv2 using 1; omega

/-! ### Section 7: Initialization at `k = 10` and final kernel check -/

private def linComb10Go (pp m1 : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | r, c :: rest, acc =>
    let slice := ((pp >>> (B * (12 + r))) &&& m1) <<< B
    evalNat (acc + c * slice) fun acc' => linComb10Go pp m1 (r + 1) rest acc'

private def linComb10 (pp m1 m16 m20 : ℕ) (coeffs : List ℕ) : ℕ :=
  reduce2 m16 m20 (linComb10Go pp m1 0 coeffs 0)

private def W1 : List ℕ := [65520, 0, 1, 6010, 6009, 1, 65520, 59512, 59513, 6008]
private def W2 : List ℕ := [59512, 6009, 0, 1, 6008, 1, 0, 59511, 0, 0]
private def W3 : List ℕ := [59510, 6010, 0, 6009, 1, 6010, 65520, 47493, 59513, 6009]
private def W4 : List ℕ := [47494, 12019, 59512, 1, 6007, 6010, 0, 53500, 6008, 6009]

private def initState : State :=
  evalNat buildPP fun pp =>
  evalNat (repMask 1 MLEN) fun m1 =>
  evalNat ((repMask 0xFFFF MLEN <<< B) ||| (MLEN <<< 16)) fun m16 =>
  evalNat ((repMask 0xFFFFF MLEN <<< B) ||| MLEN) fun m20 =>
  evalNat ((repMask C3 MLEN <<< B) ||| MLEN) fun bias3 =>
  evalNat ((repMask C1 MLEN <<< B) ||| MLEN) fun bias1 =>
  let pp22 := ((pp >>> (B * 22)) &&& m1) <<< B
  let pp11 := ((pp >>> (B * 11)) &&& m1) <<< B
  let pp10012 := ((pp >>> (B * 10012)) &&& m1) <<< B
  evalNat (reduce2 m16 m20 ((6009 <<< B) + (P - 1) * pp22 + linComb10 pp m1 m16 m20 W1)) fun q0 =>
  evalNat (linComb10 pp m1 m16 m20 W2) fun prev0 =>
  evalNat (linComb10 pp m1 m16 m20 W3) fun u0_0 =>
  evalNat (reduce2 m16 m20 (pp11 + linComb10 pp m1 m16 m20 W4)) fun v0_0 =>
  evalNat pp10012 fun v1_0 =>
  { rem := MLEN, m16, m20, bias3, bias1, q := q0, prev := prev0, u0 := u0_0, v0 := v0_0, v1 := v1_0 }

private def runAllCheck : Bool :=
  match runSteps 9989 initState with
  | none => false
  | some fin => ((fin.q >>> B) &&& MASK_LANE) % P != 0

private lemma testBit_one_eq (b : ℕ) : (1 : ℕ).testBit b = decide (b = 0) := by
  cases b with
  | zero => rfl
  | succ n =>
    have h1 : (1 : ℕ) < 2 ^ (n + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero n)
    simp [Nat.testBit_lt_two_pow h1]

private lemma rawLane_pp_slice {off : ℕ} (k : ℕ) :
    rawLane (((buildPP >>> (B * off)) &&& repMask 1 MLEN) <<< B) k =
      match k with
      | 0 => 0
      | j + 1 => if j < MLEN then (if buildPP.testBit (B * (off + j)) then 1 else 0) else 0 := by
  rw [rawLane_shiftLeft_B]
  cases k with
  | zero => rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hm1 : ∀ r, rawLane (repMask 1 MLEN) r = if r < MLEN then 1 else 0 :=
      fun r => rawLane_repMask (by decide) (by decide) r
    apply Nat.eq_of_testBit_eq
    intro b
    rw [rawLane_testBit, Nat.testBit_and, Nat.testBit_shiftRight]
    have hmj := hm1 j
    by_cases hj : j < MLEN
    · rw [if_pos hj] at hmj ⊢
      by_cases hb : b < B
      · have hmbit : (repMask 1 MLEN).testBit (B * j + b) = decide (b = 0) := by
          have := congrArg (fun n => n.testBit b) hmj
          rw [rawLane_testBit, testBit_one_eq] at this
          simpa [hb] using this
        simp only [hb, decide_true, Bool.true_and, hmbit]
        by_cases hb0 : b = 0
        · subst hb0
          have heq : B * off + (B * j + 0) = B * (off + j) := by ring
          rw [heq]
          cases buildPP.testBit (B * (off + j)) <;> simp
        · simp only [hb0, decide_false, Bool.and_false]
          cases buildPP.testBit (B * (off + j)) <;> simp [testBit_one_eq, hb0]
      · simp only [hb, decide_false, Bool.false_and]
        have hb0 : b ≠ 0 := by have : B = 36 := rfl; omega
        cases buildPP.testBit (B * (off + j)) <;> simp [testBit_one_eq, hb0]
    · rw [if_neg hj] at hmj ⊢
      rw [Nat.zero_testBit]
      by_cases hb : b < B
      · have hmb : (repMask 1 MLEN).testBit (B * j + b) = false := by
          have := congrArg (fun n => n.testBit b) hmj
          simpa [rawLane_testBit, hb] using this
        simp [hb, hmb]
      · simp [hb]

private lemma packed_pp_slice {off : ℕ} :
    Packed MLEN (((buildPP >>> (B * off)) &&& repMask 1 MLEN) <<< B)
      (fun j => hFun (off + j.val)) := by
  have hBD : BOUND = 70000 := rfl
  refine ⟨rawLane_pp_slice 0, ?_, ?_⟩
  · intro j hj
    rw [rawLane_pp_slice (j + 1)]; dsimp only; rw [if_pos hj]
    unfold hFun
    cases buildPP.testBit (B * (off + j)) <;> simp [hBD]
  · intro j hj
    rw [rawLane_pp_slice (j + 1)]; dsimp only; rw [if_neg (by omega)]

private lemma rawLane_linComb10Go {m1 : ℕ} (hm1 : m1 = repMask 1 MLEN) :
    ∀ (r : ℕ) (cs : List ℕ) (acc : ℕ),
      (∀ c ∈ cs, c < P) →
      rawLane acc 0 = 0 →
      (∀ j, rawLane acc (j + 1) + cs.length * P < 2 ^ B) →
      rawLane (linComb10Go buildPP m1 r cs acc) 0 = 0 ∧
      (∀ j < MLEN,
        ((rawLane (linComb10Go buildPP m1 r cs acc) (j + 1) : ℕ) : ZMod P) =
          (rawLane acc (j + 1) : ZMod P) +
          ∑ i : Fin cs.length, (cs.get i : ZMod P) * hFun (12 + (r + i.val) + j)) := by
  subst hm1
  intro r cs
  induction cs generalizing r with
  | nil =>
    intro acc _ hacc0 _
    exact ⟨hacc0, fun j _ => by simp [linComb10Go]⟩
  | cons c rest ih =>
    intro acc hcs hacc0 haccbd
    have h2B : 2 ^ B = 68719476736 := by decide
    have hP : P = 65521 := rfl
    have hc_lt : c < P := hcs c (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x < P := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    set sl := ((buildPP >>> (B * (12 + r))) &&& repMask 1 MLEN) <<< B
    have hsl_mul : ∀ k, c * rawLane sl k < 2 ^ B := fun k => by
      rw [rawLane_pp_slice k]
      cases k with
      | zero => dsimp only; omega
      | succ j => dsimp only; split_ifs <;> omega
    have hadd_bd : ∀ k, rawLane acc k + rawLane (c * sl) k < 2 ^ B := fun k => by
      rw [rawLane_mul_left hsl_mul k, rawLane_pp_slice k]
      cases k with
      | zero => dsimp only; rw [hacc0]; omega
      | succ j =>
        dsimp only
        have hbj := haccbd j
        simp only [List.length_cons] at hbj
        split_ifs <;> nlinarith
    have hacc'_0 : rawLane (acc + c * sl) 0 = 0 := by
      rw [rawLane_add hadd_bd 0, rawLane_mul_left hsl_mul 0, hacc0, rawLane_pp_slice 0]; rfl
    have hacc'_bd : ∀ j, rawLane (acc + c * sl) (j + 1) + rest.length * P < 2 ^ B := fun j => by
      rw [rawLane_add hadd_bd (j + 1), rawLane_mul_left hsl_mul (j + 1), rawLane_pp_slice (j + 1)]
      dsimp only
      have hbj := haccbd j
      simp only [List.length_cons] at hbj
      split_ifs <;> nlinarith
    unfold linComb10Go
    rw [evalNat_eq]
    obtain ⟨h0, hsum⟩ := ih (r + 1) (acc + c * sl) hrest_lt hacc'_0 hacc'_bd
    refine ⟨h0, fun j hj => ?_⟩
    rw [hsum j hj, rawLane_add hadd_bd (j + 1), rawLane_mul_left hsl_mul (j + 1),
      rawLane_pp_slice (j + 1)]
    dsimp only; rw [if_pos hj]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have h1 : (if buildPP.testBit (B * (12 + r + j)) = true then (1 : ZMod P) else 0) =
        hFun (12 + (r + 0) + j) := by
      unfold hFun; simp only [add_zero]
    push_cast
    rw [h1]
    have htail : (∑ x : Fin rest.length, ((rest.get x : ℕ) : ZMod P) * hFun (12 + (r + 1 + x.val) + j)) =
        ∑ x : Fin rest.length, (((c :: rest).get x.succ : ℕ) : ZMod P) * hFun (12 + (r + x.succ.val) + j) := by
      apply Finset.sum_congr rfl; intro x _
      have heq : 12 + (r + 1 + x.val) + j = 12 + (r + x.succ.val) + j := by simp; omega
      rw [heq]; rfl
    rw [htail]
    have hget0 : (c :: rest).get 0 = c := rfl
    rw [hget0]
    simp only [Fin.val_zero, add_zero]
    ring

private lemma packed_linComb10 {m16 m20 : ℕ} (hm16 : IsM16 MLEN m16) (hm20 : IsM20 MLEN m20)
    (cs : List ℕ) (hlen : cs.length = 10) (hcs : ∀ c ∈ cs, c < P) :
    Packed MLEN (linComb10 buildPP (repMask 1 MLEN) m16 m20 cs)
      (fun t => ∑ r : Fin 10, (cs.get ⟨r.val, by omega⟩ : ZMod P) * hFun (12 + r.val + t.val)) := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hP : P = 65521 := rfl
  obtain ⟨h0, hsum⟩ := rawLane_linComb10Go rfl 0 cs 0 hcs (rawLane_zero 0)
    (fun j => by rw [rawLane_zero, hlen]; omega)
  have hx0 : rawLane (linComb10Go buildPP (repMask 1 MLEN) 0 cs 0) 0 < 2 ^ 16 := by rw [h0]; norm_num
  have hred := reduce2_spec hm16 hm20 hx0
  unfold linComb10
  refine ⟨hred.1, ?_, hred.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
  refine ⟨hlt, ?_⟩
  rw [hzm, hsum j hj, rawLane_zero, Nat.cast_zero, zero_add]
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
  simp only [finCongr_apply, Fin.val_cast, zero_add]

private lemma inv10_eq_inv :
    (polyM lamP hFun 10)⁻¹ =
      Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P)) := by
  have hdet10 : (polyM lamP hFun 10).det ≠ 0 := det_small_ne_zero (by decide) (by decide)
  have hL : (polyM lamP hFun 10)⁻¹ * polyM lamP hFun 10 = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet10)
  have hR : polyM lamP hFun 10 *
      Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P)) = 1 := inv10_mul
  calc (polyM lamP hFun 10)⁻¹
      = (polyM lamP hFun 10)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (polyM lamP hFun 10)⁻¹ * (polyM lamP hFun 10 *
          Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P))) := by rw [hR]
    _ = ((polyM lamP hFun 10)⁻¹ * polyM lamP hFun 10) *
          Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P)) := by rw [Matrix.mul_assoc]
    _ = Matrix.of (fun i j : Fin 10 => (inv10Data.getD (i.val * 10 + j.val) 0 : ZMod P)) := by rw [hL, Matrix.one_mul]

-- Finite checks for W1, W2, W3, W4 and v1 prefix (all < 1ms in decide +kernel!)
private lemma check_W1 :
    ∀ r : Fin 10, (W1.get ⟨r.val, by simp [W1]⟩ : ZMod P) =
      ∑ c : Fin 10, (inv10Data.getD (r.val * 10 + c.val) 0 : ZMod P) *
        (if (c.val + 12 == 4 || c.val + 12 == 8 || c.val + 12 == 9 || c.val + 12 == 16) then (-1 : ZMod P) else 0) := by
  decide +kernel

private lemma check_W2 :
    ∀ r : Fin 10, (W2.get ⟨r.val, by simp [W2]⟩ : ZMod P) =
      -(inv10Data.getD (r.val * 10 + 9) 0 : ZMod P) := by
  decide +kernel

private lemma check_W3 :
    ∀ r : Fin 10, (W3.get ⟨r.val, by simp [W3]⟩ : ZMod P) =
      (inv10Data.getD (r.val * 10 + 0) 0 : ZMod P) := by
  decide +kernel

private lemma check_W4 :
    ∀ r : Fin 10, (W4.get ⟨r.val, by simp [W4]⟩ : ZMod P) =
      ∑ c : Fin 10, (inv10Data.getD (r.val * 10 + c.val) 0 : ZMod P) *
        (if (c.val + 1 == 4 || c.val + 1 == 8 || c.val + 1 == 9 || c.val + 1 == 16) then (1 : ZMod P) else 0) := by
  decide +kernel

private lemma check_v1_prefix :
    ∀ c : Fin 10, buildPP.testBit (B * (N + c.val + 2)) = false := by
  decide +kernel

private lemma W1_len : W1.length = 10 := rfl
private lemma W2_len : W2.length = 10 := rfl
private lemma W3_len : W3.length = 10 := rfl
private lemma W4_len : W4.length = 10 := rfl
private lemma W1_lt : ∀ c ∈ W1, c < P := by decide
private lemma W2_lt : ∀ c ∈ W2, c < P := by decide
private lemma W3_lt : ∀ c ∈ W3, c < P := by decide
private lemma W4_lt : ∀ c ∈ W4, c < P := by decide

private lemma init_hA21_entry : ∀ (t : Fin MLEN) (r : Fin 10),
    A21 lamP hFun (by decide : 10 ≤ N) t r = -hFun (12 + r.val + t.val) := by
  intro t r
  have hML : MLEN = N - 10 := rfl
  simp only [A21, Matrix.submatrix_apply, polyM, Matrix.of_apply, iR, Fin.val_castLE]
  have hne : (⟨10 + t.val, by omega⟩ : Fin N) ≠ Fin.castLE (by decide) r := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [if_neg hne, zero_sub]
  apply congrArg (fun x => -hFun x); omega

private lemma init_hW10 : ∀ (t : Fin MLEN) (c : Fin 10),
    W lamP hFun (by decide : 10 ≤ N) t c =
      -∑ r : Fin 10, (inv10Data.getD (r.val * 10 + c.val) 0 : ZMod P) * hFun (12 + r.val + t.val) := by
  intro t c
  simp only [W, Matrix.mul_apply, inv10_eq_inv, Matrix.of_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro r _
  rw [init_hA21_entry t r]; ring

private lemma init_hFun_small : ∀ s : ℕ, s < 22 →
    hFun s = if (s == 4 || s == 8 || s == 9 || s == 16) then 1 else 0 := by
  intro s hs
  have hp := small_pp_eq ⟨s, hs⟩
  change buildPP.testBit (B * s) = (s == 4 || s == 8 || s == 9 || s == 16) at hp
  simp [hFun, hp]

private lemma init_q0 {m16 m20 : ℕ} (hm16 : IsM16 MLEN m16) (hm20 : IsM20 MLEN m20) :
    Packed MLEN
      (reduce2 m16 m20 ((6009 <<< B) + (P - 1) * (((buildPP >>> (B * 22)) &&& repMask 1 MLEN) <<< B) +
        linComb10 buildPP (repMask 1 MLEN) m16 m20 W1))
      (fun j => S lamP hFun (by decide : 10 ≤ N) j ⟨0, by decide⟩) := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hP : P = 65521 := rfl
  have hBD : BOUND = 70000 := rfl
  have hW1_pack := packed_linComb10 hm16 hm20 W1 W1_len W1_lt
  set pp22 := ((buildPP >>> (B * 22)) &&& repMask 1 MLEN) <<< B
  set lc1 := linComb10 buildPP (repMask 1 MLEN) m16 m20 W1
  have hmul : ∀ k, (P - 1) * rawLane pp22 k < 2 ^ B := fun k => by
    rw [rawLane_pp_slice k]; cases k with | zero => dsimp only; omega | succ j => dsimp only; split_ifs <;> omega
  have hadd1 : ∀ k, rawLane (6009 <<< B) k + rawLane ((P - 1) * pp22) k < 2 ^ B := fun k => by
    have h6 := rawLane_single 6009 1 k (by omega); simp only [mul_one] at h6
    rw [h6, rawLane_mul_left hmul k, rawLane_pp_slice k]
    cases k with
    | zero => dsimp only; split_ifs <;> omega
    | succ j => dsimp only; split_ifs <;> omega
  have hadd2 : ∀ k, rawLane ((6009 <<< B) + (P - 1) * pp22) k + rawLane lc1 k < 2 ^ B := fun k => by
    rw [rawLane_add hadd1 k, rawLane_mul_left hmul k, rawLane_pp_slice k]
    have h6 := rawLane_single 6009 1 k (by omega); simp only [mul_one] at h6
    rw [h6]
    cases k with
    | zero => dsimp only; rw [hW1_pack.1]; split_ifs <;> omega
    | succ j =>
      dsimp only
      by_cases hj : j < MLEN
      · have := (hW1_pack.2.1 j hj).1; split_ifs <;> omega
      · rw [hW1_pack.2.2 j (by omega)]; split_ifs <;> omega
  have hx0 : rawLane ((6009 <<< B) + (P - 1) * pp22 + lc1) 0 < 2 ^ 16 := by
    rw [rawLane_add hadd2 0, rawLane_add hadd1 0, rawLane_mul_left hmul 0, rawLane_pp_slice 0,
      hW1_pack.1, rawLane_shiftLeft_B]
    norm_num
  have hred := reduce2_spec hm16 hm20 hx0
  refine ⟨hred.1, ?_, hred.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
  refine ⟨hlt, ?_⟩
  rw [hzm, rawLane_add hadd2 (j + 1), rawLane_add hadd1 (j + 1), rawLane_mul_left hmul (j + 1),
    rawLane_pp_slice (j + 1)]
  dsimp only; rw [if_pos hj]
  have h6 := rawLane_single 6009 1 (j + 1) (by omega); simp only [mul_one] at h6
  rw [h6, Nat.cast_add, Nat.cast_add, Nat.cast_mul, (hW1_pack.2.1 j hj).2]
  dsimp only
  have hPm1 : ((P - 1 : ℕ) : ZMod P) = -1 := by
    have h1 : ((P - 1 : ℕ) : ZMod P) + 1 = 0 := by
      have hadd : ((P - 1 : ℕ) : ZMod P) + ((1 : ℕ) : ZMod P) = ((P - 1 + 1 : ℕ) : ZMod P) :=
        (Nat.cast_add (P - 1) 1).symm
      rw [show (1 : ZMod P) = ((1 : ℕ) : ZMod P) from Nat.cast_one.symm, hadd,
        show P - 1 + 1 = P from rfl, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left h1
  have hpp_cast : ((if buildPP.testBit (B * (22 + j)) = true then (1 : ℕ) else 0 : ℕ) : ZMod P) =
      hFun (22 + j) := by
    unfold hFun; cases buildPP.testBit (B * (22 + j)) <;> simp
  rw [hPm1, hpp_cast, S_apply_zero]
  dsimp only
  have hdiag_eq : ((if j + 1 = 1 then (6009 : ℕ) else 0 : ℕ) : ZMod P) =
      if j = 0 then lamP else 0 := by
    by_cases hj0 : j = 0
    · subst hj0; simp [lamP]
    · simp [hj0]
  rw [hdiag_eq]
  have hsum_eq :
      (∑ r : Fin 10, (W1.get ⟨r.val, by simp [W1]⟩ : ZMod P) * hFun (12 + r.val + j)) =
      -(∑ c : Fin 10, W lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ c * (-hFun (c.val + 10 + 2))) := by
    simp only [init_hW10 ⟨j, hj⟩, neg_mul, mul_neg, neg_neg, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [check_W1 r, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro c _
    have hfs := init_hFun_small (c.val + 12) (by omega)
    have heq : c.val + 10 + 2 = c.val + 12 := by omega
    rw [heq, hfs]
    cases (c.val + 12 == 4 || c.val + 12 == 8 || c.val + 12 == 9 || c.val + 12 == 16)
    · simp
    · simp
  rw [hsum_eq]
  have heq22 : 10 + j + 10 + 2 = 22 + j := by omega
  rw [heq22, neg_mul, one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]

private lemma init_prev0 {m16 m20 : ℕ} (hm16 : IsM16 MLEN m16) (hm20 : IsM20 MLEN m20) :
    Packed MLEN (linComb10 buildPP (repMask 1 MLEN) m16 m20 W2)
      (pVec lamP hFun (by decide : 10 ≤ N) (by decide : 1 ≤ 10)) := by
  have hW2_pack := packed_linComb10 hm16 hm20 W2 W2_len W2_lt
  refine ⟨hW2_pack.1, ?_, hW2_pack.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hW2_pack.2.1 j hj
  refine ⟨hlt, ?_⟩
  dsimp only at hzm
  rw [hzm, pVec]
  have h9 : (⟨10 - 1, by decide⟩ : Fin 10) = ⟨9, by decide⟩ := rfl
  rw [h9, init_hW10 ⟨j, hj⟩ ⟨9, by decide⟩, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro r _
  rw [check_W2 r]; ring

private lemma init_u0 {m16 m20 : ℕ} (hm16 : IsM16 MLEN m16) (hm20 : IsM20 MLEN m20) :
    Packed MLEN (linComb10 buildPP (repMask 1 MLEN) m16 m20 W3)
      (G lamP hFun (by decide : 10 ≤ N) *ᵥ u0Vec (ZMod P) N) := by
  have hW3_pack := packed_linComb10 hm16 hm20 W3 W3_len W3_lt
  refine ⟨hW3_pack.1, ?_, hW3_pack.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hW3_pack.2.1 j hj
  refine ⟨hlt, ?_⟩
  dsimp only at hzm
  rw [hzm]
  symm
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, by decide⟩ : Fin N)]
  · simp only [u0Vec, G, Matrix.of_apply, show (0 : ℕ) < 10 by decide, ↓reduceDIte, ↓reduceIte, mul_one]
    rw [init_hW10 ⟨j, hj⟩ ⟨0, by decide⟩, neg_neg]
    apply Finset.sum_congr rfl; intro r _
    rw [check_W3 r]
  · intro c _ hc
    have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
    simp only [u0Vec, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma init_v0 {m16 m20 : ℕ} (hm16 : IsM16 MLEN m16) (hm20 : IsM20 MLEN m20) :
    Packed MLEN
      (reduce2 m16 m20 ((((buildPP >>> (B * 11)) &&& repMask 1 MLEN) <<< B) +
        linComb10 buildPP (repMask 1 MLEN) m16 m20 W4))
      (G lamP hFun (by decide : 10 ≤ N) *ᵥ v0Vec hFun N) := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hBD : BOUND = 70000 := rfl
  have hW4_pack := packed_linComb10 hm16 hm20 W4 W4_len W4_lt
  set pp11 := ((buildPP >>> (B * 11)) &&& repMask 1 MLEN) <<< B
  set lc4 := linComb10 buildPP (repMask 1 MLEN) m16 m20 W4
  have hadd : ∀ k, rawLane pp11 k + rawLane lc4 k < 2 ^ B := fun k => by
    rw [rawLane_pp_slice k]
    cases k with
    | zero => dsimp only; rw [hW4_pack.1]; omega
    | succ j =>
      dsimp only
      by_cases hj : j < MLEN
      · have := (hW4_pack.2.1 j hj).1; split_ifs <;> omega
      · rw [hW4_pack.2.2 j (by omega)]; split_ifs; omega
  have hx0 : rawLane (pp11 + lc4) 0 < 2 ^ 16 := by
    rw [rawLane_add hadd 0, rawLane_pp_slice 0, hW4_pack.1]; norm_num
  have hred := reduce2_spec hm16 hm20 hx0
  refine ⟨hred.1, ?_, hred.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hred.2.1 j hj
  refine ⟨hlt, ?_⟩
  rw [hzm, rawLane_add hadd (j + 1), rawLane_pp_slice (j + 1)]
  dsimp only; rw [if_pos hj, Nat.cast_add, (hW4_pack.2.1 j hj).2]
  dsimp only
  have hpp_cast : ((if buildPP.testBit (B * (11 + j)) = true then (1 : ℕ) else 0 : ℕ) : ZMod P) =
      hFun (11 + j) := by
    unfold hFun; cases buildPP.testBit (B * (11 + j)) <;> simp
  rw [hpp_cast, Matrix.mulVec, dotProduct, sum_fin_split (by decide : 10 ≤ N)]
  have hright : (∑ t : Fin MLEN, G lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ (iR (by decide : 10 ≤ N) t) *
      v0Vec hFun N (iR (by decide : 10 ≤ N) t)) = hFun (11 + j) := by
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [G, iR, Matrix.of_apply, show ¬ (10 + j < 10) by omega, ↓reduceDIte, ↓reduceIte,
        one_mul, v0Vec]
      apply congrArg hFun; omega
    · intro t _ htj
      have hne : t.val ≠ j := fun h => htj (Fin.ext h)
      simp [G, iR, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hright, add_comm]
  apply congrArg (· + hFun (11 + j))
  have hleft : (∑ c : Fin 10, G lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ (Fin.castLE (by decide) c) *
      v0Vec hFun N (Fin.castLE (by decide) c)) =
      ∑ r : Fin 10, (W4.get ⟨r.val, by simp [W4]⟩ : ZMod P) * hFun (12 + r.val + j) := by
    have hstep : ∀ c : Fin 10, G lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ (Fin.castLE (by decide) c) *
        v0Vec hFun N (Fin.castLE (by decide) c) =
        (∑ r : Fin 10, (inv10Data.getD (r.val * 10 + c.val) 0 : ZMod P) * hFun (12 + r.val + j)) *
          hFun (c.val + 1) := by
      intro c
      simp only [G, Matrix.of_apply, Fin.val_castLE, c.isLt, ↓reduceDIte, v0Vec]
      rw [init_hW10 ⟨j, hj⟩ c, neg_neg]
    simp_rw [hstep, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [check_W4 r, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [init_hFun_small (c.val + 1) (by omega)]
    cases (c.val + 1 == 4 || c.val + 1 == 8 || c.val + 1 == 9 || c.val + 1 == 16) <;> simp
  exact hleft.symm

private lemma init_v1 :
    Packed MLEN (((buildPP >>> (B * 10012)) &&& repMask 1 MLEN) <<< B)
      (G lamP hFun (by decide : 10 ≤ N) *ᵥ v1Vec hFun N) := by
  have hp := packed_pp_slice (off := 10012)
  refine ⟨hp.1, ?_, hp.2.2⟩
  intro j hj
  obtain ⟨hlt, hzm⟩ := hp.2.1 j hj
  refine ⟨hlt, ?_⟩
  dsimp only at hzm
  rw [hzm, Matrix.mulVec, dotProduct, sum_fin_split (by decide : 10 ≤ N)]
  have hleft : (∑ c : Fin 10, G lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ (Fin.castLE (by decide) c) *
      v1Vec hFun N (Fin.castLE (by decide) c)) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    simp only [v1Vec, Fin.val_castLE, hFun, check_v1_prefix c, Bool.false_eq_true, ↓reduceIte, mul_zero]
  have hright : (∑ t : Fin MLEN, G lamP hFun (by decide : 10 ≤ N) ⟨j, hj⟩ (iR (by decide : 10 ≤ N) t) *
      v1Vec hFun N (iR (by decide : 10 ≤ N) t)) = hFun (10012 + j) := by
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp only [G, iR, Matrix.of_apply, show ¬ (10 + j < 10) by omega, ↓reduceDIte, ↓reduceIte,
        one_mul, v1Vec]
      apply congrArg hFun; have : N = 10000 := rfl; omega
    · intro t _ htj
      have hne : t.val ≠ j := fun h => htj (Fin.ext h)
      simp [G, iR, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hleft, zero_add, hright]

private lemma initState_inv : StateInv 10 (by decide) (by decide) initState := by
  have h2B : 2 ^ B = 68719476736 := by decide
  have hC1 : C1 = 4586470000 := rfl
  have hC3 : C3 = 13759410000 := rfl
  have hML : MLEN = N - 10 := rfl
  have hML_lt : MLEN < 2 ^ 16 := by decide
  unfold initState
  simp only [evalNat_eq]
  set m16 := (repMask 0xFFFF MLEN <<< B) ||| (MLEN <<< 16)
  set m20 := (repMask 0xFFFFF MLEN <<< B) ||| MLEN
  set bias3 := (repMask C3 MLEN <<< B) ||| MLEN
  set bias1 := (repMask C1 MLEN <<< B) ||| MLEN
  have hm16 : IsM16 MLEN m16 := by
    have hsh0 : rawLane (repMask 0xFFFF MLEN <<< B) 0 = 0 := rawLane_shiftLeft_B _ 0
    have htag : MLEN <<< 16 < 2 ^ B := by rw [Nat.shiftLeft_eq]; omega
    refine ⟨⟨MLEN, hML_lt, ?_⟩, ?_⟩
    · dsimp only [m16]; rw [rawLane_or_tag hsh0 htag 0]; rfl
    · intro j; dsimp only [m16]
      rw [rawLane_or_tag hsh0 htag (j + 1), if_neg (Nat.succ_ne_zero j), rawLane_shiftLeft_B]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact rawLane_repMask (by decide) hML_lt j
  have hm20 : IsM20 MLEN m20 := by
    have hsh0 : rawLane (repMask 0xFFFFF MLEN <<< B) 0 = 0 := rawLane_shiftLeft_B _ 0
    have htag : MLEN < 2 ^ B := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [m20]; rw [rawLane_or_tag hsh0 htag 0]; simpa using hML_lt
    · intro j; dsimp only [m20]
      rw [rawLane_or_tag hsh0 htag (j + 1), if_neg (Nat.succ_ne_zero j), rawLane_shiftLeft_B]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact rawLane_repMask (by decide) hML_lt j
  have hb3 : IsBias MLEN C3 bias3 := by
    have hsh0 : rawLane (repMask C3 MLEN <<< B) 0 = 0 := rawLane_shiftLeft_B _ 0
    have htag : MLEN < 2 ^ B := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [bias3]; rw [rawLane_or_tag hsh0 htag 0]; simpa using hML_lt
    · intro j; dsimp only [bias3]
      rw [rawLane_or_tag hsh0 htag (j + 1), if_neg (Nat.succ_ne_zero j), rawLane_shiftLeft_B]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact rawLane_repMask (by omega) hML_lt j
  have hb1 : IsBias MLEN C1 bias1 := by
    have hsh0 : rawLane (repMask C1 MLEN <<< B) 0 = 0 := rawLane_shiftLeft_B _ 0
    have htag : MLEN < 2 ^ B := by omega
    refine ⟨?_, ?_⟩
    · dsimp only [bias1]; rw [rawLane_or_tag hsh0 htag 0]; simpa using hML_lt
    · intro j; dsimp only [bias1]
      rw [rawLane_or_tag hsh0 htag (j + 1), if_neg (Nat.succ_ne_zero j), rawLane_shiftLeft_B]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact rawLane_repMask (by omega) hML_lt j
  have hdet10 : (matM 10).det ≠ 0 := det_small_ne_zero (by decide) (by decide)
  unfold StateInv
  dsimp only
  exact ⟨hML, hm16, hm20, hb3, hb1, hdet10,
    init_q0 hm16 hm20, init_prev0 hm16 hm20, init_u0 hm16 hm20, init_v0 hm16 hm20, init_v1⟩

set_option maxHeartbeats 20000000 in
private theorem kernel_run_ok : runAllCheck = true := by
  decide +kernel

private lemma det_ge_10_ne_zero {n : ℕ} (hn1 : 10 ≤ n) (hn2 : n ≤ N) : (matM n).det ≠ 0 := by
  have hok := kernel_run_ok
  unfold runAllCheck at hok
  cases hrun : runSteps 9989 initState with
  | none => rw [hrun] at hok; cases hok
  | some fin =>
    rw [hrun] at hok
    have hsound := runStepsGo_sound 16 9989 0 10 (by decide) (by decide) initState fin
      (by decide) initState_inv hrun
    by_cases hlt : n ≤ 9999
    · exact hsound.1 n hn1 (by omega)
    · have heq : n = 10000 := by have : N = 10000 := rfl; omega
      subst heq
      have hinv9999 : StateInv 9999 (by decide) (by decide) fin := by
        convert hsound.2 using 1; norm_num
      have hdet9999 : (matM 9999).det ≠ 0 := hinv9999.2.2.2.2.2.1
      have hq9999 := hinv9999.2.2.2.2.2.2.1
      have ha_ne_nat : ((fin.q >>> B) &&& MASK_LANE) % P ≠ 0 := by
        simpa [bne_iff_ne] using hok
      have ha_lt : ((fin.q >>> B) &&& MASK_LANE) % P < P := Nat.mod_lt _ (by decide)
      have ha_ne_zmod : ((((fin.q >>> B) &&& MASK_LANE) % P : ℕ) : ZMod P) ≠ 0 := by
        intro hz
        have hdiv : P ∣ ((fin.q >>> B) &&& MASK_LANE) % P := (ZMod.natCast_eq_zero_iff _ P).mp hz
        exact ha_ne_nat (Nat.eq_zero_of_dvd_of_lt hdiv ha_lt)
      have ha_eq := (head_scalar_eq hq9999 (by decide : 0 < N - 9999)).2
      have hS_ne : S lamP hFun (by decide : 9999 ≤ N) ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
        rwa [← ha_eq]
      have hdet10000 := det_succ_eq lamP hFun (by decide : 9999 < N) hdet9999
      exact hdet10000 ▸ mul_ne_zero hdet9999 hS_ne

end OMA.P_oeis_a293462_R2_H1

theorem OMA.solution : OMA.R_oeis_a293462_R2.H1 := by
  intro n hn hnot
  rw [OMA.P_oeis_a293462_R2_H1.eval_charpoly_eq_det n hn]
  by_cases h10 : n ≤ 10
  · exact OMA.P_oeis_a293462_R2_H1.det_small_ne_zero h10 hnot
  · exact OMA.P_oeis_a293462_R2_H1.det_ge_10_ne_zero (by omega) hn
