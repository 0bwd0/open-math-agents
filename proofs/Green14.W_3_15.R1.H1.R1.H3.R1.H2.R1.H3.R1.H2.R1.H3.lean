import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_H2_R1_H3

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private lemma closed_to_goal {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 121 ∨ x.val = 141 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 159)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hb159_hyp hr141_hyp h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr121 | hr141 | hr217
    · dsimp only at hr121; subst hr121; exact hr121_hyp
    · dsimp only at hr141; subst hr141; exact hr141_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb159
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb159; subst hb159; exact hb159_hyp

private def rootR : Nat := 0x2000000000000000000200002000000000000000000000000000000
private def rootB : Nat := 0x8000000001fff400000000000000000000000000

private def p512 : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (Nat.shiftLeft (p512 xs) 512)

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 121 ∨ x.val = 141 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 159 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000000200002000000000008200000000000000000, 0x8000000001fff400008080000000000000000000) :=
  (br 71
   (chk 8 5 2 2 5 14 (p512 [
  0x1ad4ad64a6c44992c30f64cc4b1ecaa858e244d8629c4c8ee4b29835b45153353331829ae72f3d48094e9da6e99cc48cddc255925450966c54202cda3c4efec7,
  0xd2f6bf9373fdee06397af4cf1a24a85a9ea8154bf468bdee63fca0a3ad181a9c9398f958b53dc6129ca6ab045318cd1096693497a3a689057ac057a1facd0de3,
  0x561f66399a62cd0bd0f68eb44cd5ac146899a54a062d4a3a6ecd84c344750b5a8cd7d8f73350d29c043da0668a3a85869434c9344955484ab453a2f44ab354af,
  0x2d49aa
   ]) (by decide +kernel))
   (br 123
    (chk 7 5 3 3 4 12 (p512 [
  0xa10c771a2124d15a9ac4444297a8a9f4895a9425319a9b80b3c4acbd7ea0680853c65134c5012353a276fd5491931e9dad495c150168835c04fd44c43acd9aff,
  0x197c6f136cd16a548c31366f2ce02414bd5665630e622f46f17a8d1ec96b0e1ad10e226e6e968951a290cdd3117a938b968c65fa0e24aad486b34978f646b460,
  0x2ccc30966
    ]) (by decide +kernel))
    (chk 9 6 3 3 5 16 (p512 [
  0x314ec921a249fad110b010a8a4f573f5a31d1a261a4e484891c450a2281b44acb06320d64ab45f640e1a34602b50b950a022e485c052b9089b1dd5786b360acf,
  0x5a14b211e5520e68d4756ad11925297212d3258268bf451cc9609a32154854a1644b24d15ac044a94a5c83bd1d377d93b2771121654c044d50b095aa5acd8690,
  0x6692f42c5a94a530d29b64c847e92f3ee3a214f22a45a912fd4ab444b67a5968f038085365ebd4f53527b111129917f55e4242e220d6b0ad6b284b24528a58ca,
  0x610d3aa10c689958ba96d3398b342a4a4d2d737d84496a3caf632fd8482d4a70d9ac9b1dc2359a81124224995e8b9528bd2952a25efb18751d577ecdc859372d,
  0xc5eaff2116a88b4632668bd1cc6899a9ad1df6294a5947344b6fb24268c666e525030d644c845eb042d97aa96488ead44f1e42a642284b99a8a9484319334848,
  0xce21aca926c4f4ac253a1ac2aec93468e15d63a42c93458284c64455662ad9a5a91d84aa410e6b60a6e02294b78fd5e8f53f5012f8a98198cab53bfc938b9c0,
  0x93731926b336162128942d834062a3d666c71fa4d952212cd9a97f818cd1f666bd45b6329ea627abf46099a2f498d04c97eccc669fa7a97f81c543d90e618a14,
  0x293014cd8256af45a93ac9358b31927a8db378588712c99c2c6b0c664a249e9b003608a500c9e0d24089ec11ea68af4c63da9c9485995760d7ba4a1b014ae8e1,
  0x6888d19a7ea0451c73211fb0d8088911a7eaf62a525371b43d582325723266e9985827a6a9390126549a3a16c13f5860c9192b935c050eb313a3895a30e6618c,
  0x4dc2f8ee2f45f470fd8acac
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000000200002000000008000200000000000000000, 0x8000000001fff400002008000000000000000000) :=
  (br 125
   (chk 7 5 2 2 5 14 (p512 [
  0xb1394452d669015865e273014a92d4f53982c34524b96692b2b6793d414c763c95e7c4f92b6794ca33fd3c3152922a234c560c06de1834b64cfe0ae63d2d4f17,
  0x4a4a430121a5e94aa72022d59a5dce6cfa5cbc4448ace61a4a5190b7aca5a4bc9f5484b27c5ec508d6698a535114b61a3158f019985a901a68e264a0a4dcbd4,
  0xb7e0c4158e7f2fea71474b4ac6099e3354a404c93d642404cf3157a3
   ]) (by decide +kernel))
   (chk 9 5 3 2 5 18 (p512 [
  0x359eb31ea1d9ce960ecb3266b51661d8b9224f27bb241fc760ec7f33d66fd19eb98a5cbd4f1fb1959c248c9ef2b0b3648238f62dacd2b4cd124b4c93fbd7366f,
  0x9ca0806308ae5f11505b35ee232b34ac8690d254cd0bd3c4c93695a32f76792f4950b14244c042a6e686a9ecd089808fe85bd416d124141d8ba3dbd4fe414c0b,
  0x9325328c8e2d92c849922351d8aa16b712b9790ba79edeb4b1663243253654c5512c1864b048c8324a7e15325286c8254827b24b93aace160928b94fcfaccfe0,
  0xc6798b47828938c32564a16cd08d2d89f62a3217b8b44c8996d0d64c06124ac3529e97ce492a025b0f24796a46af41da02991172988294d2ba785742e5e26452,
  0xa12ca582a5a28f051ee2b93e47c59732969ecd0909cc8299a532cf160cf598a7732db24b593e13e9096f1ecfc4e023147f42cb718a92a265b19e315424c89596,
  0xa9ee66a17770c94b5eab3a791c5b99e9088e86a264850d44d8218a95966cf1fd0b1729292f2e5253d8968996cb7648810f65e93e5318e8ba063b0a31c4b62594,
  0xb8669930d4ec59c2c9d8b1bd4c618e5317d3b25a9e5e216c90c5978ae66a4eb58c9486af017b8b727c649ea8485742e1a29497c64454c580bdd8e0ae638189c7,
  0x82b2438b15022725489c96016c526d3e5ac2998f4f4854a282c98b833d9b0d2a51749ca55bc048092ac195753cfe2128945e16f520228c9f41485e3ec69590ba,
  0x89ec97bc64aba32a11928caa4486ae3f41a592f742e3230424572c986c14978a0d3e1a3f56f42e330924e97c4c3161a63a424848d509365485ec1450952454d2,
  0x38a4295b24b909e0518a
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000000200002000000000000200000000000000000, 0x8000000001fff40000a008000000000000000000) :=
  (br 125
   (br 59
    (chk 6 4 2 2 4 11 (p512 [
  0xa2f52b331fa4e8a35291a29267ca368a1b4f5b86f3fd8e2845b9366f0b766bfc2bcbd7b0126609ea397b142f54a3f89e274ff15d1d15267079608cd3384d6ecf,
  0x53dfac10be9894a3364
    ]) (by decide +kernel))
    (chk 9 5 3 3 5 18 (p512 [
  0x528e98d6e3053e4f67853e231d2347ee4c628c5b7b26344fd1a34f67a7c139829faa56092bc9a6c204c6239173fcfd2fa8c7f8a59feb52b49f484f6c9b1cff8f,
  0x9b8304f979465b965a7d1ca784ddea9fc19fec72127a84d9bcb74e98b97358b527c5f2ca3149b9b9fe257473ff3e26ea5a7cb7c38dc4387e953371229ca34425,
  0x2ca94db498e6d775b835a0ad14bc4b4a93ca0a97bf53ecf31e9f732ee2d437b053617c8f4d5465dc8d6391524e52e5e52dfec122a7fb341ea9f13e6f608ff475,
  0x27ccdbf87f3342425721ca55186494aa315929d829f1be032f13ecfa58a4e6d1716e570aca4e82b4e9f45d82271ec519fc3049d5291d5dd2f548bd13132e2491,
  0x16794f99a7c31863279bd82a915a0f74f3fd4a0dec12d536266bdd3d6f1524eb3d6e5fd335bc2eb3c7b4f8472de9f23c69d3ecf10e5f298c70bcc67f16ac288f,
  0x567a242921f19ca39fe43a426319294a341c51123d9b1d19a62a6d2f0c57ea7d9e11b010cf3386f2de4efd5288eaf445314a327d1228ecf2748093a628a52051,
  0xfa5454b53e02c14fb3c2749b5a97226e224455a2b54223c3386ea129e7f89d80b1cc55e85094f3fe2a1bd3a3f602c1296c74f84b27c638de6b5289f3f4a52e4b,
  0x4f182b296f7a91996a666b15a479a2574ea7c6698204d2d4e829c24a50ae48adcc50dec38d6cf947279424059f52b0536292d11a2fd25e4dd499eaa22f52d4bd,
  0xe253c8ca6aff8ab1d7a1accd04c8aa02969eaff23d6e133378ce2f8f5439ad4a9d314296c1b7835cf49e946d3d3e66304fd2b94b09b608f6d1084dbf06c5808,
  0x2d447adc8717c31d4a6f0b95198e4a936294de751fa60a0a2d4c1
    ]) (by decide +kernel))
   )
   (br 55
    (br 123
     (chk 7 4 2 1 4 13 (p512 [
  0x12b2cd97ae44d5190947ea6a8cd748d64af4414b931cb9ad6021fc17247e2c82a54c48920aa168a7ccf1014694b64a1ac31125a8a12a4cd081c050d52ad5a29b,
  0x4549792c8d25e4b485334d17e8b4b24912849982ab4504d28e91a282694748d7f8130da52a0ad
     ]) (by decide +kernel))
     (br 103
      (chk 8 5 3 3 4 12 (p512 [
  0x4cb59a2544294a7eb445288980a1acd2760ab317a26e3889ed950b80b24d1202a10fd368fd8ec1582293052848286386dcc4157a23a32c25433721280d1d9a9b,
  0x584a9054263ad195adc8488540dfa4054a4a89d285a214a50c847e895486162551ac95499b53484a42c39fa5354f51e96c91525090d3285944cdc85a4e5b9524,
  0x524150d95b4455d3786a062d505478ee66c4757a38cdc2e48f5e9578188d3be2c76082cd1fad117a8ec343361a255a2a523a325a23248d4761a990ae8ea0b213,
  0x2e45c94213f16285
      ]) (by decide +kernel))
      (br 63
       (chk 8 5 2 2 4 13 (p512 [
  0x4b3e2950f4f33e89bfd66256c1345134f9372cc4c992874da842069a6485b26a68bd582638c18a8a12cc49cd63d9668a8c2c18083587ba79fec90a560bd53b05,
  0xbc632168a8b32554aa98185eacc7b13661966f560894bf4d140c255ea1e49585acc5998e5352a7ba794b24261234951fb3d7fb249592721a2625460b24a514a6,
  0x2f4ff2024069632659c9c848bd9ca4e3d8ad82f513e9492760966434a94048952b44435ea3d8a3a4e9b8
       ]) (by decide +kernel))
       (br 68
        (chk 8 5 3 3 4 18 (p512 [
  0xb4e8669831542dfb0519a30cc72f9663f57318c8f8093a11c26d3e164cd6909b99d9a2095c59c2d3628e6328efd89a84338a7adcc3939720821753661af542a9,
  0x550126dfe4dc6196e8f1faff89ad44f9664d8b726c4f9370d49d8227cb523c4a94a66acc40d6a66a6e16202c120281b362a42c90922cd1015b8e2f52ea369fe9,
  0x904694cacc7ab0c1735763986a5978669ac790d63cadcc3478475823365e47c0433aae66c2c33a2a2cd9a15d0ba791f7319a19d2a334991e49a3519a3392d364,
  0x29536335012156efd21ad111e4c9864d94b2554a1ff0159bd49588bbf4cd0c37adbc7ed1e2a14a6b30e024ae661ea5c8e28cace160d638a74992025e9fa4e87e,
  0x8bacc5ea6c5eb1c5bb045994a5b91e8540c5c94a94a161c566
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 17 (p512 [
  0x6d5d3a3b89f17f461eaabad48c8ff64a763bb1ca7b26b73594f9587aa0263bfca7d6442c9d64896c056acdc3860ad461a845356a509312027ed350ba7d5e6f33,
  0x8e549726b4788d2d47518216c9d8291e4689d464b55c9aca14f8c12cc6496e4f86892264c0d6a14ad1549d452966618d1414cd324a1a787347a75370b27627c6,
  0x1c66e750f5344a94ca75663473761845519869528b9ac4c92a52849465ea16a6b4289a324c13d4cd829053b8b52a4a14153ab317b10c7a9a29d59b0e9e17c295,
  0x44dc5d0380b24475192958246bd45e992898f53f52a43a84a38da5a9830508095d924060acd8aa749b89d2e616b57a4a94d64c898a64a504d172608e2851dee6,
  0x4254aa5496e15d36c91328e8b53d4c92e90e66a347a8c707b2b8b321975132557a30d1326d92a128e19319334b7908c986c16024051927a8997236a520ae36c3,
  0x7335272348a9829f26413a6c6698eb31724a8c14d96f59ad60a6b23240d928499a2d5ea30464c24f5508b9334c917260a960a26c9507a7facc5e919528ff59da,
  0x696e4798e4a8c72a54a4bccd14ac396ec14d863b0f15254c12e4248e2478a0dbc4789e7a9b17a26582a3acd6a254a6b4503292a5182869fe7eacc7f93e5f468c,
  0x10325e26c952bb3459b1c4a9864c94ac10862dc8f2e62a2f4a3bfd662cd82b51825a893d1d668d16651d828a98f051526
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 185
     (br 123
      (chk 8 4 2 2 5 13 (p512 [
  0xa1cfe4705713cd1598964798e21c599a2539fc8f12e9e0ae53cbc8fb78fd49c324ae5b678d123505225310b501a948c8bd2944494b05688c5224b98096d3f4b,
  0x4418b117ea0218a85294cd6885d444a548ad47e862a95316889b2f4b980a3480842c05312b4b9668fd68a853e5b06491a8520aa110a93ad4cd20a4f0be5e4048,
  0x8d5e882b4656cf0cd8a88f1fd4a2359e21c4bc5764a3c2f91e09c81a1a5735b3d4614c18e5e8f17d8e13a50a142751a771fca3192271011a337678c93f95d663,
  0xb53248717a4f8d116a6498c8752d34809fb3110eb307eb34c98690520a8516b11688cd414c90c980d74
      ]) (by decide +kernel))
      (br 103
       (chk 9 5 2 2 5 15 (p512 [
  0x34bd4150a8d05194ec12a5a2a1848abcad0d404aea4e4057a42bf44157a42b059216b014242d48180a12bd4145a9fa2d6ee98c343266282cd44256aabcad9b37,
  0x19325054db065e5b25e2f4aea1a958a6b510a96a2305222a16888e88eb44c517a54c6692534bd4461ab54d4aec15fa1fa4ac87ab8d1244992a57a88ad46898a5,
  0x2a5fa84c649e8cda5919a4cae4e16acd1a24790935a8c9b0cd5a8d14c5fa4650d3f60a3450943602b319a809927e94a3353e212cd27536bd0d618d2b1ad3e143,
  0xa928cb244b67a8d0cd2027b9cc161a4c5393344f9668ed2c3261a8cc14e23248aa7a4e53d27b4927ad19685951d5993f49a5c05052ae548a53146893e52ad49d,
  0xa576523282a7c565358ca6227e572f20a1aca92cc81a8e334f08d424fd80a62404a6cb519414465fa84a0ad1232b3a484d0b52e4893591e82a7c5cace064b496,
  0xc133480
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 18 (p512 [
  0xa14a51cf53116a4de625b87d4e16eb53240ef2f27c2f639524d897b1d312a43e538588ba5e4fa84258ae135362747aa22a119b054f835cbc50a7d4f6396e2a8f,
  0x9a53c9b818b58b8f5336421372e99aa790c53c4c1748e0b6388cb048890d530150a7c3254a3d92f25ebf88ba837fa8cdd6b0f52ba8ba9f03a6dbc8ba9697e5d8,
  0x46c042573960a2252603158293727a2d62b8309b9bc2c4459a25f374648726e164852d9e852c65118abd489a3211b1985829dea652e424972b59e9114662b051,
  0x24e7e8b93c91a2e45cad423a354a305122e527234a62d5370b0852f5114b45766e889a2b6bd5820faa742dfb3d068c9c856099a1ea24a1ac12e486b34f20bec1,
  0x90a7889325e888a3a5ea9cb9b4b0602484873f4cd859ec31632464bd445ea4b4a0a22c5141c196c4758b4b8083e87d222b9518f70142d9b155a96f29c4d582b5,
  0xca3a968871e61a8c87aa726b21c2c8997aa59394445cc748ed2ed3012067e93752e0208e53858d13e8c1124d14d87eb0572a500b9b93520460c7d5be9b3d628b,
  0x6ea7202868d128c9b0b386a1cb716717608b31ec8781dbcff4f1ea3d54e3f4f54e8c7858a74bc5197e023d4fd096bd513b7a2e7e8889117ea328ecdd4b53cf49,
  0xc10a180901828a16491d4e44c6b06b2ba34334c1226164eacc16d832b85385a6c08ec960a9c9f2f1053256608e82b054e11c9b12c7b21c60adc26c9614a87239,
  0x54acc9d9464744c28c9b60966818a326ca695260b24ae2cc1f5bcdc424c15a9922350b9ba4e3d4c516a64d2cacc9e031704919b131aede1ac1f2b90b27566192
       ]) (by decide +kernel))
      )
     )
     (br 205
      (br 195
       (chk 8 4 2 2 5 15 (p512 [
  0x3e1acd0b0b34a5b456a50993219bb3c16b374f99231847c982dd2eee1465b52d9e137296fd2db3c4729eff5985c89f689925b1295069e465574dd3f0543656f7,
  0x8f9380a3c599a22ceae34480c671655c2f464a030d1fad1ac880b4468ace965260b4f2d90d0d180a1b5d05997a64a97014cd31a490b5961afd20215d82a9298d,
  0xd1485930a131e9ab493749f270129295c560a9f13eb5997ab949a794f9593b53c2398b8aa02a7a5bfc294c72d86496a2dc9f4e96e6616e6b52d8b263371fa5a9,
  0x21c5762b1c20a9bb4659adcc32db1e2970144488c15217adbc284b516a9d2d8a52b2a5a42a7a859385821ca1aca965b8a82dd3d8b4dc4851729a849be4e024dc,
  0x34603494ac7aa030520a29ca91a2a3a5854ab268966b730cb6fd07ba594e
       ]) (by decide +kernel))
       (br 155
        (chk 9 6 3 3 4 20 (p512 [
  0x49432121227aaf2b66b3c4469e505512a2a0a224ea5a4459b05119c5a96b5bf45990586a0701a68c92cd4b988a32cc95e85311fa88e3d3b0b386a569096d9ef7,
  0xc5549fc2f54968c9c1ecb34beae3464e25f570fb24a4a224b64b051015e90a4752f20b194c692324bd86a35fa2625316e40a62b31115a96f9daaf0d2ae55c1f6,
  0x8568a223452b31501ab823abd55eb288b44c95371e186398bd4ec5a87ca1c590529ca6575775ad3354656d10bd8686d63e0ac9608bd48490c64b32dc87534444,
  0xdbf2614cc94784f18f0b63d03bbdfc5a99a1ad460cd45d3e86d348f809664f50131c472122a2c1b7a63575393a29cc98b568d8298a7c4ecb3b7aeeaba1e172f0,
  0x8c118282a7c3d490a95833b0b580a9eb3c9dbcbba9a4948ca22f5426a21fc478fe54d360230c5f23c9f55e178f2ba98a2e4cd6b19a90b4646cc53eb79330fe4f,
  0x30c14f94ca7acda213e3fb0602080c153e43a965467a1529f1fcb65749acb676c1183037a9090894f96e82c042853e44bd4b366813e6b86a2ec51870b21703bb,
  0x4e99a23e177758c6bc7f4c6d6b1d5c638fe59a9aabcec6284658284d453320a85a67a
        ]) (by decide +kernel))
        (chk 8 10 5 6 5 17 (p512 [
  0x9268983052d88e21dee16c4715e1221d17809fe9e2948087c53cac51a3e5e28cb31464c5674916f2b4042ccc1a496baba7653d57c5a069092f465059587d9f97,
  0x129eabc667620b1920284c865f8b19a8c8cd2ce0b2b0fb3c2cc7fbb8344c92e41eb330e9e8086698e86986d118e59c048ef703e1ecb707c64977828c94c4d12,
  0x521a5198e53cff15d921f53e2c6883e9eb3e81cac4b5465984fbf50916abd0d17ea124263298ace922cc3f96f779595758c5e96355ccd4c567492baa4a0629f,
  0x29909495676f08ba7d8a5991220266a7ca62dc9f358ae3d428dea68ad4fe4bd3545d0329e4396661a2e66a1281c0453d927f0f89da06d13d480bfc809ea9da07,
  0x5258f16a271632188eb5adcc331eb324a47a6286a5f770fe31d0dbba76a72d2be9a24b48f869098b84b60247c3517
        ]) (by decide +kernel))
       )
      )
      (br 155
       (br 103
        (chk 9 5 3 2 5 17 (p512 [
  0x448564942c11425a886a4ac94c5facd0f880b04334d652ca9538852a4f729acd0791d16380d25359386b5bad48c8f621a90c06ca4865e3f4cdbf87bc7b24173b,
  0x86414c94d8fd5be0c178f135608bd0a659a1468c9ca929acd5a8b34854225e90b245997a9a92a68a5e90ad42dd6a04e469a52f64a8c9a84ac9d6a14c48602694,
  0xa128e2e5a24666a8dc19095dcc1aa27bb465618259b44a4a42fd16690a564949ecdc98c952459c04ab97b093f4406ae1fb194062218a9f23d7b8b07eaf56f4f9,
  0x56a25ec925561465528d7e9012564d90b2f8fe27b445c9124d8be234b54d52b628a36482dee404405933166d5c668d159942292a39822cad44d521669093dda2,
  0x2d121a909215350d82b258223ad1584a4a23692ba90a7b0d29a9789962acb1904dc2d4d4bcb73490a084a9114b729a978f66921416c917b0517a8ca0a4653543,
  0xea160a8d1255ea22938fe2d527256cd82927484c5808b561462c05eea12026490d23b01b4905a688690a96a2225a88d360a4d50d4449a96b2d8c92b4249d4c54,
  0x182c5334fd1823462216651b444fc050a25a88b464e444a529695b14bd548b0a56a9146892029166ad47e8a580a124d44e9524faf632304d113ebd16a7
        ]) (by decide +kernel))
        (br 151
         (chk 8 5 3 3 5 14 (p512 [
  0xdcb468a0a6491ebd0b6a1528c91faa198bdcbf867434c7574475390d574a09494348f68b36de2b2d1908a6c05317b90b3dc4b0c111d4e5197c3da3c80c85933b,
  0xea74142d13245c94a5e9934d4c58260d636392b042dbc216df8360ac651cf42d5054fc0416a71a2828a727ca61a2b517a42b251216c7ea0a2d93d66404a68d22,
  0x666195705da6835b054b6f4f9475bc5a8d65b4351f0109f488ce5a98e3074d4c45a942c10c3448b53a9b41d4894f95cb64d50d60c427074dabc2c304d13696a8,
  0x98c2427d426397b050d16098e7e82cb484fb4509336de98d5c15c6b239fa305
         ]) (by decide +kernel))
         (br 71
          (chk 7 5 2 2 4 12 (p512 [
  0x394ec9059ec5c9522247b5e89f45c3e1ef8f64cc4828a48f70528d1d5dda27e81a68e8baee6330c1f648c740c298c62256a5b508809424e8c9aed35774cd9aa5,
  0xbd30c2b986c916e6498705142284c727c795e96c16b6f42c9d4f88497261ad46
          ]) (by decide +kernel))
          (br 199
           (chk 7 5 2 2 6 13 (p512 [
  0x5103b786698a4319a629ecb6a1808c10a64da848d41433582989318493d64dea52cb7e4e0a4785a7c24f013d58255c669ea40c909ae036f232829a323c2d3e5f,
  0xd89612e2e202c140d0f6f0c17e8b76882cd6ed1b796c848b652cd6334f54242bb0568a0666977476133db78c51424696c44c15ee0629736f60ad4b78b75769b0,
  0x25d1c871ee63a9461b44425033
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 16 (p512 [
  0xdc0d3e2ccc114a2d98d33136294bd18230642899ee9f7e8bd314c184864c7bb4aef8b10e5328c9090ebba6deaa10f718e069eaae305092cc8198247b7b24ff7f,
  0x874da2642d133149b44a84b5bdc4d48126aa52667b91b31c1d5c7ea260c689a4ec15aa623346399a80a1d1350cec3068594ab57e99a3344067a66b045a942a54,
  0x206a742e0a334c745c9b40e02a104449b8190ac1042a96a726d826899aa55a888a03851fa96d360a1fa66d24c740d433b4fd3c1fac12a4c7089b15824eaeeb50,
  0x96dee5dd4b0d63c8aecf54b2174dab88bcf50b52e060ed461727a936c1344cd5290b16d2b40cf6b517753a9a80a17050c56690342ca596dfa10c44a7a5b40dea,
  0x90916e52b44c5325010c949e024ec5b14deac114a598b72dbf67a424c13f4319465b9254da56c5206435827e93b0b1a25ba9b0182903206872065714243a8eb5,
  0x396ed13142d5a23254a5e98a28512a9819fc284b58090b2ddea2dc997e8c52750b192fd18e5aa07014389b1820fc0533519010bcc51826898aa12169da02c9a5,
  0xf5013dc80c2626a10d11eb57a689b2cc629865bc144f17aa916a3d44f4396e13d4b2a454a1cb7a6d5c49d0b808b5688b57a8a9628f509f932dced82216c92169,
  0x85c24cd5a8d12e54a44853a1629b4468c4c7a99a790cd68c5385a358216a6b29eef05053b04f7688cd808cd222c18489aa2e8194e29b0414c8757307277a8cd4,
  0x60aee84b44f51112f52d21280a175768a0640cb5a175749dea4050b59480d2e760aba4ea77ab04f73354a05b848f2859467bb4452b34f6b50
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 165
        (chk 9 6 3 3 5 18 (p512 [
  0xd4be63cbccd0b753bfc4bd8a53a7e56471056887b21cc33f43f92d2a54780bdcb5a9c6686894ec1336036f7f96b454a721a5e6023fbdd274f89f49cc707d1f13,
  0x266a762036fc794d3e234f50d60fab5415ea689fc6685e8d1608cd52ad43357a81c14d65ac5e85e52b34a69f19a5b9861eb03538d17bbfe9e545293447a8f73,
  0x54bfc6099a3244fb360acf9587c43461c25175a8b310aa530c4693cf5978a72025395c8730c44addfe20a84b1452a9a9d8c51ff1f010c123602628c1819ac286,
  0x8668ff46c153e2945727d8e6b2ee3f4cd508a11dcae1399231c9653192828a98594e12f8ca5266b2464c2466c159e27ace9e165315927f18227eaea718e4fcbc,
  0xcb3eaf274f87f15301464324868eb3c80a7c4f8063d44fc041e3f9ac27e028a99a537f87e88764a4ea722e4393e7f0e651b3c1fb0304d92468a930462b2e5751,
  0x7adcc5548c54bc68866c264e97b3c525a24b5fa86bdd3f2b22e15268b14c32ccc7979294d414721b2cec52535abcbc30535336af276796f4bc7740d1e5bd1708,
  0x694246662529311fc4f15d6633c4f61bdc424f63dc368af19bbb0e1a27f0b947bdd2f17d8e253772cc8f0b5234b382b3d6e2949d18367addfe08f8a9fe3451d6,
  0xaea31fa22b1d1b4cf294bd5a884982d140ccd19b0d3270182a7c3fb1c3f4cd86a2e21d8e5325214652b263298929476122068c99e0a30c2495c7b3f89eb307f5,
  0x19aa9414952b43d54a548a5216a9aeb4405eb5192a93fc346494b1710323d9e19ec92dc
        ]) (by decide +kernel))
        (chk 8 6 3 3 6 18 (p512 [
  0xa9427ba7d1e27701494a4a8ecd2da8598aa10d6298f7469431926a9d88d15c3f9724786e2bc06ca3da16c967dfc7b831d9266bfc349468fa38d113c6721eaf13,
  0x1d1e51c7accc15c8763936f77f8f755d1553d3f2b18e7e8c7439337b921b78c70c6cd28c7b3271719b272aef74f87b8f74d8d69f13635a1dfe10d9331c4b1ec8,
  0x4723c9f6394c6688c99e0a688cd11dfe27882c54cf3facc6798e40450a0a5aaee99b4467b353631ca63f50513c7f59bdc3f4c1a38d17b8f71dc66e4c66adca3b,
  0x4cf668cd234a543ad4808b5858b1ce52767c153e3fc5727d8e6b206254a310e60a06c9286b218c5aa7ca4b3d9a23221f2f9321a68b3e0a9b066a6646c353e0ff,
  0x42d330d14354640d0e82b3c66a0a2b4a919a8299ed1a484320a668db934ce1a11d9db3cff519334388190129
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000000000a00002000000000008000000000000000000, 0x8200000001fff400000000200000000000000000) :=
  (br 76
   (chk 9 6 4 3 5 20 (p512 [
  0x5b05ea1ccab9927a89f519ac569427b81ad4275ea7e96227cb1275a21a24fd6e8219227d5a5c9a22cb053d5635b1fb315590d13e688966b1ea54a1ab133d46cd,
  0x37aacc318f52c4c935a8c7baad530d17e9d8b9509865186f204c321d662265656ca097b593045ca44828f62ccad225fa632b293cad922f4598a11fe421665f9,
  0x4454a9aa76fd12252b24464aa3f593618bf3dbd5822cc6487d7a8b15f863599575d5055e21c8d40c9f13eb32a27a8eb5b1037eb3d463dcc9292fd08d7ea023f5,
  0x1869d5f8a32a47e8ee4389f358fd85b0435c0d662a4b35684eb05624f4bd9fa20b4790e4c34ca73d9673b1122247f60a857af5192ad827ea27f20a4894eabc64,
  0x268857acd12fd1921fc771cd0160a8622bd15b69a0628d4a40d2b64852b447706b1e5373aa76a927c21cfaa360834d8651b455640cc127d5e14b2140c60a070b,
  0x2fd28264881a42aeb052d0b9404d13da16c9828494ed5540480b04449054d582277554d53ad1135608de31dac4e8a72cd82c37e8c92024c5fac1509213250119,
  0xee39a57354e8a315e319468d2b460a756620ac13442e6d6c98c195d1caba8f3781911414cf1a2828af0ead18893ac14f9350c9a4a8e4e95a751673b20264a955,
  0x7b8ff5d0aba8cb44b5827ba94ad07bb454a60966c91465597e3995a7b89ba8e62679821
   ]) (by decide +kernel))
   (br 87
    (chk 7 4 2 2 5 13 (p512 [
  0x503254de31af466ac53651cfd27d0155ad43da0a598530adbdcc64aca67b12cd309e81a569b64a9c3193e818ab4493a025cbd05649629b0c6b30c6819ed4ef5,
  0x88a5224eac9be02cd066a2466a7cb6192f7318754ad0317256b24f61054
    ]) (by decide +kernel))
    (br 102
     (chk 8 5 3 3 5 15 (p512 [
  0xf8d25889f2ccca5c9ad4627c4fbdc549a2808a93453e752c556404cf2c4633996b17a892acb11ce561bc446027baacc912a42a5e40489324de632225fcad36b5,
  0x275e9622d8893446f4887d51d260256c80962c9983493461b411023488d1d5371acda85865224670de6b42d7a0d6694e4b94f807eb340a24cf29467a7c4fac44,
  0x6b0d6a3809054b5ee9f1367ba942cd1a4faac9b901436ea9d097d6d4da8a4e20a6d869ea484d32d75bbfa62b11a250982888b95594928d2158859b45215e9751,
  0xd65fa5ab325ea1105a49a616c
     ]) (by decide +kernel))
     (br 122
      (chk 7 4 2 2 4 12 (p512 [
  0x196655d462356a6d81b444493a64a72484fd4e43f93a7b6186d30d525d4244b13257d2ec0d6abd2b680a06959015396a077acc85a22d4a14ecc99c8c92c546c1,
  0x15b20aa7146b514f2b1462b4abae9031532b2cd865a9b426e6d14a850ee7b0ee4fa8d8613a9f295295f85f9929bc45357e8bf2032d4158b4dc0f6d36
      ]) (by decide +kernel))
      (br 134
       (chk 8 4 2 2 5 14 (p512 [
  0x516667a2b3b0c32b47b5a9a79364869a34a93f48194d36b2482b0602b90c37e85ca7c6364d036889f214c140e022cc5a93b5ad82fd41692544acd55394b6eabd,
  0xf47eb1636a16c9304a095964aae60c0c5d5a29f80ad48c88cadb114d69227b190fd9e9122d4db1120ab10f6276d32d50336a9434cfda6ab735505a234cb528d1,
  0x5a27441296022950515a62d4a9db4c52a0b0368ac45690a9da264ed1327d462ac89ada1ed132ad92fda493542c2a4c69591981b4515369114649abf503ba9513,
  0x9aa0a428f72ccc15687b1ee81924811466d34d4a1923da94ad0c92fd4a6d5d53ad1166558ab2ccc340505368b30a3649665553a549b5a240cb332582a718660a,
  0x113182808a9202952569daca26c913b412b4
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0x227c4293e8930c8ca02324979a31913e39cdc4a94a9a9ff2da4b0425b751b5a2345829d0a72858664aa4618b32052b4b4ac902d13246893eaba4959baad5fabd,
  0x810fd5aaac7eae692b314780b167ec0c93a222a5fb2b64c54bbab6aca062c5a6465824644656a6d4454934d9234cc12c634e8e52cb42a5a6305663172d81b260,
  0x5895b0dab364bdc203494fb04608c92a4d17ecae5a173492326d282588b393b44ab9352945cb24d1a4aeafd28e344c95065b0181ad425719a4a0a1fa4147ea0a,
  0xcad9234582186c92332b11966cc96885cb24ab11a61aaf19598b34040f6abc44a59b8a58cb053e49cc941657491774bc9f4ee0aaadd5fa524599564fb448291a,
  0xd862b4ab2e4a30ad6498c5286b1eeaeb5873a38c929537030a36498255acc599a64a832c655233cad4efd041528206927b4f95b9582d1fd66146d115936accad,
  0x4a9ab8a34b6d7494f951324b35586894a988a52aa52a3349608c93044d58264d2553570f768982324c5b052b96860acd2baad6c6092996a3226c60942a9b2d1,
  0x94adaca7649e5ad309256a4296b044a95a96a0630d3a4bca6ab7594ec9588968a072d095369029d69982c91524e8d32751228c46aee5c9cd9e2fcb324e59a763,
  0x4bc9f24f2d14a5695d2
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000000200002000000000008000000000000000000, 0x8000800001fff400008000200000000000000000) :=
  (br 79
   (br 153
    (chk 7 5 2 2 4 13 (p512 [
  0x2544a34050b2de51b4d9a2deab19ea37ecdc299f62b69a9acfb23aaca12638d35899ed122a67aeefd0d15491acd51935454b561cbc06b31cbda2619563fd9af7,
  0x752b4ecb7cd53af524214c6b5e8ab15651aa48d6696f4ed5730da3011314eb1695bf490853bf8a35f8ab34ca15457a28c559a6b10b6849f69d2aea8c045ac65a,
  0x4d52b33455e921fd622729ec
    ]) (by decide +kernel))
    (br 133
     (chk 7 4 2 2 4 11 (p512 [
  0x51915b22586526122fc894c89ac14b14444271f3d5e88896b8f5bc8d668a4b04524f27ec243993a58ad4184b56097a99978b7cdd2f1526999a9918266ad64ef5,
  0x20256ad5312030925ec329298c7449e224d61a284bd98a6486897c053137863c056a3045ccc5054c89bcd5018486d425311a69990b3
     ]) (by decide +kernel))
     (br 122
      (chk 7 3 2 1 3 16 (p512 [
  0x99b95b30c178f6811cc55ede9cab721978334fd59a6e69dbe7655d2f0ab44481a4dbc4ecd67f93c04304b5aba7656c5e8db0d4748ccae5e1fc849f7494ae4f15,
  0x25b273340c1619a34919b3dab94d444576b63fa22d31ac2063a52a22fd2068d14a88a461a7218eaa42f4d71
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0xf50a2c4cf50c049398e90a6a54a7612cd2de222b530e4e25f014c489d063a7d913202609bd0d13ba4a22b526a7fc2484cac988cf5fd6f848b54251380c9d9b15,
  0xa43b9319ba766b0ab7b96a1565fcdd2735c045c946cf1825584456a7b67a645bd7e829466993267a25fa1447e8e6318b144546cf12a1ec2ead4955e92734c68b,
  0x34459a04b7a96aba498f278081f5a63596a97c04f716b35868548f7016787bb453215293c04f720a1d60258ad4868939ac6d809f44064e54b3c82a6622292d12,
  0xbf4be8a5a88ea5d4994765a0f669c74f726676434a53f50b0111d6090b094eb4493852537ad8a617b445894a504b58eaa43a93a224b52a69269a347bade2ccb5,
  0xd4ee92909373f5a6156fd48d2d292ba9238ed764e951724a949474e219435b1cf7518524d67bc64f6a58092f2fc7334cb531c64e5a9dbdc3d902133755353b7b,
  0xd541bd223f8fa7f9025242fd5d5b88ad44bc817e860d4475829112f56a8d0ff28ede678f61edee1fda6555fb3b1a61ed0928d6a20499468b57ea149d9554bd2,
  0x824ca8c4c9fa2fe9223240d256a03cbf2d5467b7b886a8ca913942b4cc7588bd24eb516a30ca3a49353f63a186519033548e5e5464ecf8488c8ffa8b041fc896,
  0x869f681cdc9dc9e2225444c754d16a3292b593794952c048ca3a4749927b2f8692f2049aa233d7e85b316445499a8491fca496c91a226b5aacc9d8d682891504,
  0x1865aaf4810b99bc446196b3527698a231d09d5985ac44a31ccd6284f6990a3528fb28cc3888b59a965848c3424a38e8a30ca9aae4894cb3c12b214c57a8e8
      ]) (by decide +kernel))
     )
    )
   )
   (br 89
    (br 133
     (chk 7 4 2 1 4 14 (p512 [
  0xe3d4539865f298fe4d8fcab1ea668d1bd4cd97a1c6096a6194142484c84334d24ddd47aa76508a6409363f573491b46488289ec92187eb047aad4d69930e5e6f,
  0x13709c5f8909ef2f2fcbe3b86c25e3f8ef8b0d94c9b2b69b8618ee5e89e1b19e5
     ]) (by decide +kernel))
     (br 55
      (chk 8 6 3 3 6 13 (p512 [
  0xe8fd43573010fd0a990c058281bfd326b0861c4a91a34130e8eb7931406f607aac1fb1530cc9206b618636a744629860af4d64049d7f8c14dc4ea0a9ebfcfe9b,
  0xa4c14093a20ab7d6d2b22a4f44dfe7f0fd8a89d808475827ecbd6a668ff1fe97a7aa74045e9fa424a92d4b90495397397978ff3f905923f47e9ea84ca4349274,
  0xeac3324648e43d49d8a840d26028d14161aa4344bd8e9922f4892a6922924850286c049db790cba9866490d1d6024ed1c5e90120a9d1124ec4c86ff1822
      ]) (by decide +kernel))
      (chk 9 7 4 4 6 20 (p512 [
  0x97266ac4d6142c93d4b11fa304b9809626b4ca1c7e95234484b34f719a7a84f438f73b8fc9a91a4d59a5fa38d112194a129eac43f4cda4a6b15ab8f555e46ab,
  0x8e7f9fcb119f0e324619132f112ff318ff08d2a68e7bac45884931d927f298278a640cbc4dd9216af53f6de7f19af7162ff4d866c0497ad47f8f540e03090c26,
  0x470fc2429eb252dab81e7bbfc9b9fe3fdbd864045abdcc3318f74243dd82ff135415a20740f17b0c27529454671dcb10b63bb0eb6298fe5e9b0fe639725f8619,
  0x1eabf3f96c7a8ad4c91a5e8bd1fb6f2a52d4448e91a2e41f0117b1517aa77f8c92f45ebfcfe14eff4bcb52461c88d2b5fe992f9ac3042314c5893ca37fa6e1ef,
  0xec04c64316b56e562274756e024ad6b7ebddfe2a4fd22680af468ac464a5a3d68ec30818e9924b501428fd3d5012e98c7f8368e8c13f47a9fe82a27152c4c76f,
  0xf48d1fa1256a618ca1b5a2750bd688c97e9846099a9d10568ac47e48c60b0c5252d828c97e8fc9ef7978a91535b4ac5a8b12f87507901474bd2c484d1c7e1525,
  0x8c3057a588fd324b10d8bf1fac91017e97535618c9474814d4205352f86497a58d25351f8c61b21d6c0d95544cc3649352f6c9dfd2b7ad1c3258268a5a46464b,
  0x7bbfcfe6325e06c7d3b8619d4b12f858d1c89d5cfe0ff574ac4f59296d1c3b8da5c8c15388658d863d4d158cbcc63f0d17b884b24b1a38a93d4c96185f0bc0f1,
  0x26af53368e3de460e44cad4cd2f8cd1dc4306c3722a4f0cd4648d80864ad480a34cd7b8c31957a7512fb98462d4bea77f85ad1c8091a5ea2a9e8fd8989e324d1,
  0x28e750723f4ba5f192671faab98f55cfd2f86c2711a1fcb155c3f81cbe1394c29c11bde6a
      ]) (by decide +kernel))
     )
    )
    (br 129
     (chk 8 4 2 1 5 14 (p512 [
  0x4899425317f9eec91933708fa3a4e9b896d30ff8c85ac648f0faff3dda27b358ff33d775af16162d123d372fc3468e5f9fc548da153494f5eabba9c82bdd377f,
  0xb6609ee9b1a27e986a9a3bfc5cccf35afc3f7069aa161ea6b3dc858fc87b9a761feaf371461473749dea7e9a633d371fe679ecd30587fd1c4ec58a3e8e7bb442,
  0x16b1a772726a0fa96aa27b2a5a3471fa8aa121eb294b5418c87e9ee56c5ac61628abd43da42fd09b33da33d084c54b133cd78bab83f55164a12305ea33da27b0,
  0x8ca5661946467
     ]) (by decide +kernel))
     (br 149
      (chk 9 5 3 3 5 17 (p512 [
  0xd8d34256233d9a31ccd64c146885cd5d9f0d3f4608fd2a4c7508cd5ec565e25a869099eb44668c13341b3d88661b3c2dcccfd15b7ea96868cf1ec734dbde6ebf,
  0x9b2a821b1328a8d12359a588ff6388cad9828a9ee669cc68b0c2c61282888b04854a8f722a588fce6345869b0b184894b44cdc7b4e8e136cf0bd8e99ad116a4,
  0x621098e919a3b0e2a20ad1435ee0c646af48e85caf51109b2d86b4420b37525a22af09669057ba6c82b0d9e4e5690f77ea5f4b7fe3c3fcb14547ea128a866ad5,
  0xb566d827b8c196b4484b361a4143ca855125a82bdcc926a4dc2368f33486124ab353623acdc1488c3482cb586cf1ea2a53d0cda3a0a424d69b2ca66e0a86b4d,
  0xa61ad44dd196090d3d5a282ac45351556d6213deecd07aa0a7ecf54e285621a666dd62ac94dcbc60919232c11c47f235a23ed9a16a90b342c56a4ea72d1848c1,
  0xab04849ea55f36186f55493dacb2469b347a8f53f49d2c4f630da6bd8a84e8fdee10aa704953942124a13dd4ac109ba0ac17b8f58aaf42b2d17ba2a3dcfd2a54,
  0x71fa82a8e335ea3255b21ab92b4689227eb04bd1fa52982b50d319dfa415a2414b5325eb29538c30a7cd9425eb4c8cab269ca4305097a9a7471a269aa56211d7,
  0xc4a696a0a1256d334b586a9282325292836d2a6b69b17a969eb191ea94a3282a129e866dec5ea6cd17b905589094a430d8266a5ab10d246bdd523d47d2a54f4,
  0x13264a9c5ea6696aaca0a669eb
      ]) (by decide +kernel))
      (br 59
       (chk 9 5 3 2 6 16 (p512 [
  0xca84992c4859429a97b2c61a4ab343dccd12a68e8c461f52d29a74f64d505203514ec2494a50824b0cb154885134954eb440a1a4a1a54d1df62f50982b3536cf,
  0x5ed13dd8628e1b0d12350d529ac8c831435a61c48d7aac4264ea58c2c4c8756695a588d12b546f73dafc1d5fa42482a94b92a424c343a8952e54afd609511948,
  0x6e8e35cbc1fac1334d69b4e82f4c368963473f92f4142a41fa8e5e4790511e7fc05314db4428f5b479fecd7bdfc4050b2c4589cc965181fdfaa91a651962aba,
  0xa5acd19a465237aa12a9096d6d822330d225a21ed9a4dcbc3d9092a5a231c98d250d66a3d6218ebd266cd1fa038861fb4c669ea7b046501a3b1cf639a3c62c55,
  0x4a515652b34d63044daf4adb1c5193635aa42646b519372117a91a0a46c365e14a50952bd17a54b1c5e868af4c735d747e9a64bc8966c351e405092324dbd428,
  0x25621253b35bd48286f2e77b86bdc465822f4c11ae02858c12b4d14ebf47d9051a284d1cf74cd0b589013d5053ed3acd4dcbc559363354689853152d13351241,
  0x442fa643d58e306c79386687e6354ac43054a58bdd46304d11fa7dc850d20a7a8f563a1a8910d465a28289560ac482c2c25a5e94298b46b6f761852a742127dd,
  0xc1156a966ac4264de1a2bd1477da2680b355618e4a9ac279a6433d8d107b90962c14da74c596956f46f720226286a75014c8a52b57a232d123282c256207f333,
  0x4ecc12668495260c745e95246863aaca53a912cd2662a6ba2a4a1ab850b4e8e2f59af521210141642d38ea8e548a94052d26651c7e3db05ea156d3294
       ]) (by decide +kernel))
       (br 49
        (br 123
         (chk 7 5 2 2 5 13 (p512 [
  0x6a0ad13244728e97a6e5361886a24ad95123c7f35b4468bf5464bccf2241bd6a46448a8cc18288f4bd3b5d61a2a4bd292b57eb4452962096bfa1a8f5ab35378f,
  0xa32f26b47ad8a144ca67b11e53a7611ed1484b7733348ca0a17a4c5fe278a53792460a04528e28f68823d7f33d7b4916f96a0a67c353166a6c56d754dd275a89,
  0xfc60992304472dd6d130bba8e3f304c90a4aded14796eb6a304c5
         ]) (by decide +kernel))
         (br 199
          (chk 8 4 2 2 5 15 (p512 [
  0xe8f023278a628e6b5190120347455a62b4b112a50ad444b0c24a8d9e3f4d320ac72a44059e28cc37e98e69b443f4c73d90169af51e1019ea6a98d5c8acedfe7f,
  0xa219ab534e1a4559356d2f63c0468a5e49c68dbd2f2ff0918e68904b7c75463d4c912354692cd4dac4d607eb510c66a6cc30b5688cd4561aa30b5518f6379ad9,
  0x5f44829ac64c6b626b19c5d5d9e4246399a69912d11a284a543460284aa444936bd1469935bfc618b516a5ed250d1a68980830c5b449635b218c91a62d45ad25,
  0xbec6f6690d4f5353250584840692c11b63256cbf9f69b14d8b7e8d141496a1a828a94063a42592c115a54843a3ab526cf6398c151bf66e3450126a7b30e4ecf0,
  0x4f1bc26a15d6cbe4305f589322c5015e8c72a45f4046f689ac406924149eb1a3d
          ]) (by decide +kernel))
          (chk 9 5 2 2 6 17 (p512 [
  0xd97893a8e4b202d3084a0a80a6eb130c9db245ba3a8c405150a8b262aad8d120932b13368e7b266808a52643d98643612b11ea42a1b016883d86d3366cbd1ec7,
  0xd8449ac46a9d464250d27684a0ab140486a032d0c34150953875508c34481ac4952a9c54a4eb16887b4cc6b34d7af52022524ca9c538df016089968bf4a3946c,
  0x335632f0ff6190129da67f19a3f94e4a9628f7ad1c7a8a751ccf68880b446891e67bf5860fe979eac1334f7270a1808689fb1313c790ff0561835a9cad4b4cd3,
  0x8d39ec059a2f48c9f6668753eccd548d1254cd4787129b3c464c95ea7a7d942a725e9e866cbd3d4b6da9dc05fa19b01454415827e848d2d6099b4980a2a48c43,
  0xd9186096ad11f6cd82d6c4059b632921a32d415fa66d5d9f2f13280882b3cff19e7fc044f53299a932f6882c4a768c15a60fb67c15154f42f4a5688cf1bcd14d,
  0xa92d542f59184da3ad13f60ac12e6508f57db4d4e29c53b4c619ea4cd1525a82bf453aa582264b1669a75b14e1194154e44bf58266c4c865fc405fa668d17d8c,
  0xf898b449aa6253678a333cd33fd5c82a262475b203575064377132588b1698d361869ac4bd25a69b16c30d8fb23282b445097a4cdf62f4b15a8a6a7a404eac98,
  0x4146999b01202669fb331122
          ]) (by decide +kernel))
         )
        )
        (br 99
         (chk 9 6 3 3 5 19 (p512 [
  0xe9a436a929d96c51e0a4a97f110b10fe5b9689dd1e22d122a4bd31106122d46f1f4fb488d323434ca6c5dfcbf649012c5a2f507ed6c8640471234bf35b34f68f,
  0x2a4ed5aff49cfe7b28e346fe0695896c1a46b588ea53854a5ab128f01bf86b5f92d4651c11ad699ab64b0d13d4649ea53259472f619014bcbf23480a764b53b7,
  0x3b0a6cd05356e8e23298a0229cbd4e29d011a2469f6f520253a14d6ff3798f212529f6294b1649017e869ac5a23d501948fd3262b471ea68a6a7e8f5444fb405,
  0xc2808fa0b0f2588a23d4b15fc0e532329a8c93e87d276027e87de6c7a9927d1f70107bfd4e2d4ad16ac92e4bd0bd1754e308b9344c910593359244a57342d4f,
  0xf5b218ff1a2511a2849fe9d0564bc8e0ac4f34d62bf3583e94cf50fa238fcb9a76293092671e3475ba383f56a3e9338f9bafe1621468846b24d12c4b57ad6d3b,
  0xd101ada27472d93122513464899f67a8ad68d1c99ddc324d19897f8c94780b4c48696ab91cd6ab07e13ca634cea1294b4412649d8ca1a9ba02530bf3fdfa6988,
  0x537a9296896c2e4a68797b0c25861c04b1017c04b11f90d3714a589863edff472d97b16c2dbfd0e2c4bf35a8c5a4bd186b61fa44cf5346a34728e99ddca65185,
  0xbc4bd524bcfb5290958a1c3f8899634729c561a24a48297a43add5c428f53f69236d1cb651d7b3174b14e118f5324753450a4b226ad9fa41460e557f1928d26e,
  0x3d4588ea850c17a9a2bf08ca76ae11af5214999a2a5266bd979
         ]) (by decide +kernel))
         (chk 9 5 2 2 6 15 (p512 [
  0x7b34688c37ab4c30d9e7a8f54e94efda3868b0ca393bec8a82d90f2f49d8224ed108553a2a7fa4efd19ecd519ee1ee5328c186bb88ec13359f2f49c86d5cf713,
  0x2614ebd346764bd333de627abf536061682a4cb469af61a243494c5eb2f19f570ab7ea0a454a77ad1eb77f2dead8d13d44f5825199a69d6e5e3449b28c5893a6,
  0xcd4de2c688c7d1d571ee5ba88cd19a8f55933698f72a2306330522af53d893aa2d11eb630cf7fd5ee655c3447bc360a455ea7bc58588c182d1cff334f71124cf,
  0xd245f183572989930ca0bf45c8e2d1060ae47129c642c58668bd4f60fd3043dbd65f5b465463fc8690da48ff8eb048a8bd2159e53bf46888cd1d86f725e679ee,
  0x59e4e5212fdeb471ee6091522b497aa0aff12d7b87ba95351a7a09a2524bd4c6b6fd1fa1ee168abd65ec38d113696bf50b22affab8fd2ac7b93dcc3d71eab87a,
  0x335412da98bf4a08a75eaaed1868fd25a919a3394c5217acbc7e8996692dc987533
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000000280002000000000020000000000000000000, 0x8000000001fff400000008200000000000000000) :=
  (br 151
   (chk 8 5 3 3 5 14 (p512 [
  0xc4aee6a8997a7a66d31fab692a5893a8088f454c1858b51fa40952c927a5a89cde53da653c0ad2b39d6c4c91f0b5f83a864901a688c533793a572b6bf599f6af,
  0x48b30bd2c51252966cd2d2a950cdc2da9efb044b2450881138dc4056a58952679b97e7302ccd164986fd334ce3f4cd29efb27864bf47d96a22592574cd1e5fa8,
  0xcd1624cd652b11266a6240414d3d80bf531aab244f5fb2d0de9a9665289aa24a56689ec0480b35096
   ]) (by decide +kernel))
   (br 87
    (chk 7 4 3 2 5 14 (p512 [
  0x962a248093d336529690d25501a3a6619abf3ee56c112da78c92b64969e959bd7eb30731bf06cf894b1662e8e53c069e14681d3eee62c58aef5b60c589ff1f23,
  0x24c97aac4a08b527e669cc0480a7294a12404fb669ea212bd2c57e969b45e921204857ea063f4a7929a3c04adc344e6024cd5b86d052d202fb668c95ccfb7a90,
  0x3d46916e4fa8450a129119a4aaa44
    ]) (by decide +kernel))
    (br 83
     (chk 6 4 2 1 4 11 (p512 [
  0x6bd0d5a06d39b8c54ceb65ccb99a6869fb771a662c8e9e7d9fc4f69e27b013d6463f556519f6ff1824dc267d87f2de48cff11698fd16a69cde061eb03344e69f,
  0xc119c7e8d
     ]) (by decide +kernel))
     (br 133
      (chk 7 3 2 1 4 12 (p512 [
  0xa94212d925e9fc849fa6699e9e0db152243366e558d47739aa413a6f27e6ea387ab249995b5dcc93f66ea0d445e9223d65aa0a84fe1627f2dc58a7c4fe1ce6c1,
  0xf1017ed3d6351c4553e73206671297aa1a1fc3fbd4b7c05121925f8d67a9fd660ce8f2fc9f12d7e9fd4ab502959268bf44886f64acc81ddcfe0f5ac99b373385,
  0xb
      ]) (by decide +kernel))
      (chk 9 5 2 2 6 15 (p512 [
  0xea4294cb54251c68a8c2c57e3796e2f542c12663fa12425298aabab5334295fa66a3dea4f4bba467f0ce3fa3c183378085fc045fd8f2f4f14f2ccfe27d1e069d,
  0xa25bb04808479130148a42cd17e4aa021cc7f545332c5353166e4c5012c647095e94f0325418ac8eb7013f4c7cac2a481629633726634d7e406423f8cd58af49,
  0x345a663daf39afc8f112cd1822fe66668d33052248cb72956a9f86ac49b8e29290a3b860b2521153297ea2a1c5251a2649123890b011a2649019092afd12a2c6,
  0x6135b19a7a866a3cce4e5091b9032035b3fc5413f9f0ffa799e027a892bd4ff2307f5ee06509eaa55a9332e69b97f51266b7b347f9f67f60880a46d33d4c1182,
  0xc40ade7323d4f66867335332667f88f334cf0111e818cd405518a8778ec255225ac918a84b4cfe1eaa920247b352207f69c04f50fb469925094acd518f50f533,
  0x48917a9e983158094f2024acf61ad3bb85057a690c1294bdac97ec527a40cc13fd3ef59190326e649eb5123a4fbf43d4fd648f53f4bf60c55667f2665694a4c,
  0x166e14afd3047e9094068229425b063ac51821aae64069f155f8fd484b98a521d42c119260a0227cbd9e92a4ce42b513780933315157a862cde0647099a429eb,
  0x48eb73d2b7217f8bd3245e9c45a94a548a32a66617b5b2b66b0919f6cd5e98689a79ff010cd549462a5922256ac54799c4c47ecb69e304a0bf413e8728d4264b,
  0xe839f8093356c7114199a9e61b0f0115b8ea82c55f9332cd5b4f84f09c3ed87809cc52880a04ae3ba8d1e37112101202c92659a892b9331463ecae99a4695941,
  0x1cc870e669a66ada7c3f59227cb7608fd324f55e8a51fa871dc7a8a94757e3f51ea30b7a8f377a91592c0d8a4f19a1cc5c
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000000200002000000000020000000000000000000, 0x8000080001fff400000008200000000000000000) :=
  (br 87
   (br 89
    (chk 8 4 2 2 4 12 (p512 [
  0x59266c046499b090e2808cd3a9ee3f4ff0517a3a932f53dafc5de0a19301274cf668bd46525112997a9251928a93a3fc169e19a64c049d19acf978b5495ef23,
  0x3d932f08aa0ac919309868b7a3e7bbf6334f276cb844b269e2f4cd978649d47e0d2c93f842c34c0682848cd2f48d92b243a8a699378c91c4389d4649fc8cc943,
  0x1412835b58d2b2824f10dada02a093e5b16af711c414c11829f33d9a20abd305ea47c23c2c11537bf682893
    ]) (by decide +kernel))
    (br 79
     (chk 7 4 2 1 4 14 (p512 [
  0xf6684abf47bc05831f101828955452527bd4ad8f61ed023d48a8f6b5ac90b16f1e484a94666a1cc549631f69846a1a8298b01464406b6f591831666fd3d5f72f,
  0x5250d2062ac5aa679f247094161a48d0521a99c064a5050595b344065a4cda618aacc352b7dbf48086f2accd24690c06aef72226997334d0380901224c
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 17 (p512 [
  0x2d5b80c24818cd146cf29e0a14f0380d3c19f01436f656c51a9f0120319c7d5c40ef6c793356cc5cfbd47a8a720286a0a7bb348296a5e952c5bd901c7cbe4663,
  0x5ecf2784099f017b89795c5abdc8292f192326130da7b3c97a3f152d8c9276c129ecf14f0106133d82f73790d40c40efe6796ecd32467903486ff0521a82a326,
  0x7320213ec6bb89db254f23a785fcb5230b15356a91b35ee10b5f95ca0a16a69bd2b14ea78c92c62abdd1e3f031923261a33e3e3049aa5a8cb3c99978c5193152,
  0x897bf50933593151f6324bd334a17e8a184b04cf54cac9a8b50cd4b6028ca535d4264645656a0827d1ca71624159266c547ea4a9d93b6be16534febf19247a5b,
  0x9aca5a3f43bcb5590ef09388775b29a67c94649f6a7868994545b99a4bdf65fb047a99a608fd7dc4460ac52a314cd0616698b5b0f58ca22334c55dd561f6f558,
  0x7c34379427dc844aa4735609dc33448a0a66bf4668ad8ac259233d32415622b79f34c649631f1fa8aab72f7a87bd5d2f292b5bed82334559a75751c648bda090,
  0xaa54406122859a12f86d3df634c19f0d80b14f7918fd19e4cb3523246f51627a99a162c53371f0d3d87ea344bdf64650548d1a1f682b3cde0fefb2347b9bd19c,
  0x7b8fbd4424a699efd5e9523f52f19f1f3ed25668bf14f053ec97c2582266b129c608f71f2467d8f32f7ac84629211f68fb04cf182678cf117e8b129d1f23e677,
  0x3f4cd56d0d11260d3c668fb41551335fa47cbe12bd26a53d2f4d61a928a7becbf23240a24ab7eaa44e94e435622ff234790d3d90d2f4fd3ec2a492a797911304,
  0x182274b149612cd0cd3066a42a4a62876fd0a7609256683ed9e56ca7a6b247db05fa
     ]) (by decide +kernel))
    )
   )
   (br 123
    (br 102
     (chk 8 5 2 2 5 16 (p512 [
  0x2203155485fc444f1dd2b55894b449bc054a2253714b054c9734dc8f94b055899c9492f1bcb333cab94a9799c5f9ccad8891e465abaee978d140ce69f80a6b23,
  0xf13e11a9f9b8a9265011dd5626e406628aa7c27cb68f509033442b60ac137879182a91823dd0467cb50503da7da32b13f035f9cc504ada9a2ce034944a224067,
  0x47ac6824065a4b52b2924a4c98223c7720499688889a32d222689f51a2b2c1378a0a0ab32a4a52822a5492561a47c44504a97ecc44960b295f85053282c45564,
  0x142828c1a8a7c60b4447aa2b1a49e4404fa92937999a3391662fc5a9bc80a5681a3d7a40539528809fad14ccc1202a108168a73054f88fdfd3158a2492a02688,
  0x10533cb326711304166829b51d86905958829b51d81867a84c1
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 16 (p512 [
  0x986898a8a96d3f1f888958a5689bc870694758240d22529629f202225a28f222224a50f254913036898213ad1598c515d3e7f02751da21a28f318d159a8e1ab5,
  0x3a82b050a4b51d3043791e23d463f9232949ba9f2531602d18192d1298ca8262bf62a0bd7e98a52b4496956305035f863478b32f53540d3f191217f8a0b45155,
  0x5fb046d2d81b54a7eb4451b04c6464ac8fac19587f94afd598bd232c1314565296898b01b78fd3144fa84692f5524044acae2487f4f8ff4054a0c7013f51ed12,
  0x2a42c51ed1152c1c782bafd1f0fa8f0a089d7e5dcfe15d1ed1818a108108f3748cf6318992b8bf17f1f17e529fd2392b45663f4d130ca39a27ea84eea318a688,
  0x1549a32b0de559dc9b88d3057e82956b32329086761956a17e92d4e50d0a15e94a46b142354a54962559dc1848d68ace029d1a2908d123847b4646284852a70e,
  0x9d591fe8540e0ad122afd9d8245fa4919462c04315fa571c42e83f58ad11bd014f932730e6414992fc9ba95fa31602919fd42c1131465415f8c534468c953b0c,
  0x663e8d181afc2fdfa8dbe9013f4808bd2950124dcc9ea72314fd2028d1be6f051374648552861868b37e8a52653380afc2ae81c15a323a88bf40c2961a13ea52,
  0x643ba062acce3c99e528fe40d430106d28213cb388bf4a524a223375045723cfe3f4e70d5fb4426959378599344466e8ca831f40d7e414734051a444819bc549,
  0x55c3422515a4a5624a98cad0d5591150c
     ]) (by decide +kernel))
    )
    (br 63
     (br 129
      (chk 9 7 4 4 5 17 (p512 [
  0x261a80952a5688bd12a5a97ed117f01628a53b90b26291cdd1f20a295235496b7f64a743f4b5528b159853e02c53fcf59193b22aa916ac3265232394f2cd7ea3,
  0x84bf29cb1448bd25499284b142458a1250bd46291259c044a992d15a890c8cfd11164acc1bd7e50a2552911622a5398085784834cf67ecf45aacc2f4b169cc42,
  0x52ddc9096247d4f2426f52cdd922cd3113b2cd0b2c8e74f22a53d666f21d1f5f8bf484929925fbd646484bf42c91af49f1e542a91016299210956b14a12c4f62,
  0x771424c9620e705404b11676f09569bfc5ec7d923242bac458a7664a24324ae7facc649fe47a95a22033b1624ca7c589b44aa243db458ab50a59b96644459a42,
  0xc8c215a288a2a315155e8ff4555a808894f8875084ca22c526252b449697b05589ec8f97f4ae8e25468c04689dd7fa787e90ac527c8730d4e2147917a56bf66f,
  0x2c4a11ea6d26e3469e0c97ab0cb1a3a94bfa1a7ecc45390e2ba824f879314c9588bd2c5428928e12a5fc058a20b4f64
      ]) (by decide +kernel))
      (br 79
       (chk 8 4 2 2 5 14 (p512 [
  0x64ec3cacc609cc3da14a9141acc5445582a55a8a9052c4492c118252ad4688d19ed3df63449a9f690a1d4258cbbac618b1f496b23e8735ad745aa1460c560afd,
  0x7e0a1fef52c5058ab4c86858a253120a509f6c114e8590159982b516aa9688c3314b52a5635bcc17ac24529864a90e908aca42c12448918244a66ee254ad294f,
  0xc5248c53d542fb03cb461a2547367c8780827b0447e1a18602d190895a1c5cd8f9ca5b3d1eb210b180bfc5e98a58c7e223035715d68d3c4849e4493b60dea80c,
  0x3d4d15044c94a58cdc6f0ca5ce7a90cec6890ea12166889dbfc735a839cdc714054226450bd4df05137285eb231a25bdea53c0e404
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 20 (p512 [
  0x3888a9ab510585ab4856494952cddfab313261946264b11865e962c16985eb4c4c88251b05421830d1577fbd646142c148c6784252380b1467b471e95d3df677,
  0x92b1828710a6893a5a97a60d3c8a8c930d82548bd274a9152a1a791f414cf1933d7f9bc6481719ebf618d13fe3a3245d2549092a6f204ae5b2228297a5096a4,
  0xa1d839310968852b4495609ed7e17e8290550aa2d167cac9c915215116496f7a9594f435942d12fcb10b15f8969b4958f8a17fbd442a723d63a4090e58993056,
  0xad3a8b047eaa461d824e8fd69a84689523f47b454ea2f4a950ad63e224a50a94496a52b44c90a950aa2c11737ec542b8de1128a95c6f21ca5325fa23e8a9bc82,
  0x42c5a2869ea958fb4cb48f67d86096a5bbb861962d3084b4d62608c12c5092160ad122a94bf69e082ac6ee3f1bc5750458a8393162484b1c9d448a9d4c3890a7,
  0x4545ea34456e0a998f852b469ebf29efb20a454d1274a77a9f656d933ed6f5ddfe43463d734ec6f869f67f88584b469e4ecae90a224c1455930515d4ceeeb2bd,
  0x17348c6897337a4664c1
       ]) (by decide +kernel))
      )
     )
     (br 81
      (br 59
       (chk 6 3 2 2 2 10 (p512 [
  0x1a2c3b042e67fc7c8f2da846684a93d0119e5e7fbec13c80bfd83231629a8c1262b109930d838f8f91ed316e314b13ed42528f2345a69d
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0xd89ac5274b1868fd3d43f4cf2dae684923a383b4065ed1187a799eb9a46234b597c34328c53f49e33e3cc62a428f234dd9a62a249bb0ca7868ad68e7fa96068f,
  0x3dfe08f3718730d924ed47594398f74f30d7e4f08e2cd035f8dc81901207055f973054bf4cd4165b4f19b3bc395b2cc6e6715b33b4e3f8f1921b4a5224b16881,
  0x48d6f4de02b33583da3a7eacc588928680588ec9284c61926339adc3242daa4c65990523859d3e46876784293c3189e672fc339ae5e31490add0119c8093b7eb,
  0xcbc21e0a274735f8f591c0c5295a19e634a92951e060f6bf48d6721608a789c988fda7a8e9d96c4edeb236293120699bd434ca754b14b52ce6aff1669b83f53c,
  0xe3e0849aeae2bafc2b8cf23a1c7e99a279014657e1ae6e6720a16309a4a2a55cbf868a499dfb4f97acc2d8b141444afcaba0b2381854966fd4044a966b59087a,
  0x4a1a2065a95c9db289932682112571a4ce13cfd3dafc68a02414d16089293a4f19d777e85b46d669830540415cda2654202cc143bf70e14268982fd40ccd1bcd,
  0xd425a86d5c57808cd8a9ae8e2dcb7a8e3d95e6e14290a229aa1b091094054296c94444ae43821d1a82a3a854466efd6786719e33b44b50b1294ce6089f871014,
  0x2a085396b4d506e628331ab937a38969fa82dce9e51c0bee62791d7b3d8a7dcd831874de0282d053551f5e09919d23c196fa795ca7c7d7f0310d294c98a8571,
  0x4cf5b51c53d3c06ecd546b6bfc8c43982678853d4676694f731523394e7abec2387b69cee5e33c588f6d30878697916e0a16dfb7334e61cf66793339afe3e4f2,
  0x16f21c9d8fc33cae2f23ea7aae1f8ce47053d5d9f2305b53e8e20a869fa5b8fe1c33bec325199183f56c2561a92ab68a9ed7e7d83da1a57a783d9054c
       ]) (by decide +kernel))
      )
      (br 51
       (br 89
        (chk 8 4 2 2 5 13 (p512 [
  0x9562cd13d5f89f0348896a828aa0acd3f46d2d53b1f26a648c9b48b4d2535215155744c992a97e909524b5294872c44de1247ca57e83795e033d669053f4ef2f,
  0x5a8228465429033f48594166a2b111fa509dd521954f6cac93443a8a944c2ca0b5642e7a28285c0622cd5a8bf192a91118089095c6d858450ea55c2c7e2794f4,
  0x169a4dad9f19aad9ac9d8faad969b7b3f0b2c43249d8a9621a292b35191317eaa61633468a7466919449034ec2cdf4f16e0db038
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x90c55499a851116497a47d6e9123e325527ea0a9d81a541eb015e9a24f52f3358a1ff01588d14e8bd40c11b058f91e7db354a2ac8f2a6462acb11f6cd274f677,
  0x1584962d3099295fa699eaa930697a3e31509455124553acd9582257a4c94f4bc8acad8f84ad41f86496e3e47cdecd31842d7e6994e79216324c57f90b37a3ea,
  0x405624451f66aa522425252445094ad12ee5bc7ed3c52984c9caaa53b0318a1e4a70852f69f2517b3b699224e89795d9a15288bf43cc163e3448ac249894a4c5,
  0x1eb6f55d2117b55d7e84d3c55deaff14e1251ac57a79febf1bc4ebbbf4296de1ad0ba79627fa3d1f548bf0dea7192b119206f1f5b88f58b3444932368f532642,
  0x6668a52d4cd5e9093fd526b1056892d3f4a9a7c7e578f16242862ac4c32fca114a53a15a25e8b11944c962d123c2fd123d889284b15e9cc8f86d5091e52a159a,
  0x15e93115b84a3ef51128a91f4beeefd2224bf267aa3e225157eb348f93756dfa68a95532b01beb6d320acd8f847b34fd17a5497316ca91cd9b1f3189eac4225a,
  0xda3f54acd8f93c8896253862adcc320a3345a98ac45aa9d122ac97962cd3d8b13d48529d4a334fd4e91522b092722158a8ab4c3f63e88b344dd2f84915829feb,
  0x4ea911a2d837d6d9a21f0f1f18a5893a91a76ab899bfc828b1668d3335a349a78fb14e548a9248a99db4c3d4fb2bb365e08929d0a90952d32449d0a9448a92c4,
  0xf50f6d11ea1ec891cda3092e62468fadb3453d2f99887485fa6696919b232b8fd1bd
        ]) (by decide +kernel))
       )
       (br 57
        (br 103
         (chk 7 4 2 1 5 17 (p512 [
  0x50bd7e995820cd5e821b334266e38bf501889a23363aa92c57e1fa792fc3cb360a1e50517a4920acd2fd1a9f08d2760a13e9797b9f28e7f93df62aea3b464677,
  0xcd26eb72a48f05729c6eb796f55e5e2a2c117ecd19ab71193ed82ff1f653cbca899a7ec7c9f7b18a2149
         ]) (by decide +kernel))
         (br 95
          (chk 8 5 2 2 5 17 (p512 [
  0x54c94b62b570c1a09152ac9f82e7eb72b28227e9e67c27c579b957cb9ae470304713e5613c9f26e30c046fad8ab4acae075298811fa223788f571626093e3e7b,
  0x2525a398f9b8b18f84fb04d347cc929e69a8ecdc38a3a3e9549537cf8c11bd151fa82b1f4f05469ec588cdc549631f29e179314274e262a7c7ef6113053f71e5,
  0x9ab144458a40a424aac5820d630706bdd5c5e899b1e86d3c2bcdc516885147b146998236ac6463d4c52c43f5525a9444063e7dc35358aa7c0a98a9623446f60d,
  0x224b10bc26691dfcfb56e8e3044ed04b1a795c5496260c7c4d4cd629622448e90244481506922deb1a9e8fa5f938689bd6c95
          ]) (by decide +kernel))
          (br 151
           (chk 7 4 2 2 4 14 (p512 [
  0x258b3506b2166a7c3195b1ac86a42b12630b4f8629623593d0b47e3c3f57a2a46294e4f962649249e225592a453cdeae27ab109e8f3ed9b2b05727850bd64677,
  0x14f570a71bbec649122a47e9254e18d1e4f17a1febd62860aba69a4646d5c5493dea2b291d5c2d58b0d1fb218087b3045aa0b0d0abc
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 20 (p512 [
  0xd20ad12a499206278b1456de2744f2b4b1ad9ec819622795213c3d864ad5621398c6fb7a245e4dc27827b34a9448fc48d6a2649136a7cd640ca98589f2a5fe8f,
  0x1566c2c808c69590b0b866af4b78fa248fa746e2f4892a43ed825b90364a9c8f92a47cff4e8cd4ac954495c5b93e559930b279bc09f472ef2b6696a2dc9f368c,
  0x267c4aaf54e999035954107b1a57a4696f838f84ac0dfe1441836f2a70640e9e3063ea74f91f1823aa7e161b427e2b0b122549a6254da1e582a70f91f1b4991,
  0x25accca7a7c8d3eb708d2157a5b868a12d34658a67d5b0a9688ae1624fd5d9f15da71f13e58bfc274b1699f65b93d820d669b4453eb6999053d49eff919dc31a,
  0xd629621ed1529d5614e58b0515828c14693c54824b2666cdd823d466aae2a6b8fa7c55882d3d2340cab7f8b7a174f01c8d6270b129e0a4f07ca160cdc344cd14,
  0x8227dbca97d9a6fda7899d3c9e8c1998f76f27a3d5624f0d64a8d1588d1484918d62780d5dfe018afdb7a02c14c66e698dcab0cd608fd3fc50c06628ad5ca88f,
  0x1ac542c3d9822c4a7278c1358c12c47b86b44a096b555622aa81db44461b396686295253b04ab9eda30101f9ec6d588d63454e2061705044522b5234a1608f61,
  0xfa69a06ab8829f6b599a2764d776093329c68a67575de46024e7d82a73d8ab40cd30aba073d2c492908fd0bd9a50b06de11a3c9ac58a630bc784d144c11ec81a,
  0x4c962d3414630ab95a06ff1
           ]) (by decide +kernel))
          )
         )
        )
        (br 129
         (br 78
          (chk 7 3 2 2 4 14 (p512 [
  0xd22a64898d3d254de3e5fb4dfa4f27a9d9eaa38d1192ad2c45f8c23b91a58a0a252fd3d52ac12786f1dc8edb4918c927a56ae09ed184bfc5b90ed78913f49e8f,
  0x4642e3a6f1233797e871413463e772dd5c3260a0a54de4258b4cc919a3159243563058f87ab45050aec90e2429ad7e1bc5f8da48d3e1220a8e9bc2bb249b9a28,
  0x1a606d6084e5b43afc4c63e52aee5fa4628e8f84e344bd36a
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 18 (p512 [
  0x24bf2347706f1c60a6491a3bd44924f09e4f84f319a60fc4f3b86304f57202d313cdecd4883bd5c9b8b11b57fab87c42d4a6186b4f840963572cca53b96d531f,
  0xec29e891baae6f0da1d4648928d80860cf57f23562628a11c4854496d6a26e7b25b9f1825f9a64073e53ede5b16e5098a3156a0893a977a8d3531285a75706f3,
  0x1dd0b571623054e495413dcdda6216bbb44688fa328bf4056f45492265257e882b4525369e429475314b62791251d3718a4f1ba14a0a625052d80d3d9a15ca71,
  0xc6f8297e6d1925fa16a23441bc4959a2436ac43eb14b62c46f162529e4851590dcf242a9c8086294f194047fcc5fb4f14229450a4251dfb4d17e80a83313c87b,
  0x76f54a3c7a992254c593db7d3c54ced8a324c13d47aaa5623f46f12513edf4f2b88f0d64f69e7ab4c9e9be8e53bfc225297eaf6415474a48d36949264c5053cd,
  0x661c15f26279a76f42e9e10e5899b4d02c46e892949593d9a414c31325694a959ada74f1a664c4f34e2a1a70115e477fa389ba8e6b0d61bc3785e8594f03e4cb,
  0x6285a1cc5b4f2e4149f0fd4041b49e13ced2337b4d4f4f19a7e84ed824f538cd294c906ed38085b4e56385d1c1b89e6988098b4db78d317f9ea021eedf832ba1,
  0x7e26f5713aee344bd2c4c514a62962cd2782356a84a7cd78278584910237449bc6334e334c91385aa2284a16cd4f8de870c53463218abf6693c37b4ede276571,
  0xdcae3d4cd31466a349e69dfc52489306de21c349ac6894a89808d15885e95c850fd8a5bcb790e589ada6244853044ca1266c2c7ecf4669bc9ebf13707cde3b9,
  0x55c1beae1b8f70b34d77162529662d4a1ab90b1b89e2025769dbc55cd6
          ]) (by decide +kernel))
         )
         (chk 9 7 4 4 5 17 (p512 [
  0x689e7fac41b89e58a75823fc9f47c4c982588d13fc689b4fd4e93c3793e4653923d3a2c46b488dcf62f4a9063cd6a9216ae9dbfc868aca669ed74a968d3e4677,
  0x3c80e1bb451258a029f2ea344994486d272891ba026f8f87a8a526a4a4ab145fac43360a7aa231f35e3c234692f58a4050d588bd4e815b1f67d3e7fb1420b1f6,
  0x5486093d4e9f061abc04de04b2351271162294c12a5112c4e2bf14a1fb516096aa709266a54d71f31621c3755e56918a393c5b0b637c0458ca6b656c9ca227a8,
  0xa751f2b16261c2b5a23c8da5893c869fa808dd3e2b8b7bf50506d4842712582a72a45f97a60952891829c9a25480e8e35b2553a254d155ca93054f2b06d5e94a,
  0xd649a26f29c998de53a7e9e1ac9498a10d548ff2ebd90d138a7bbd5c628a8bf4cd485ea4f978c91924f30e9b84f67d5943505a78a493e5ec520a68b0e14ad127,
  0x24d2d82f29476c515b1b803cce9e7fc051e4546882b7aa9c1b94e8a8757a85766a24de2c56f1624f112588dcf69f06b07d5706f84ebe8e3f58710f5b4cc30cf,
  0x3a62aa4992c4af2f1a386952379a2a711e2127ea3c5e2154f4f02db04a5b784f3345ba785b2a4b19789985d36b1456d3362b34fd9a8fd202cd908cd0ae10f251,
  0x1770b11bd7e43824657bfab6c51fa9d478bf1be4347186439125889d1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000000200002000000002000000000000000000000, 0x8000000001fff400000028200000000000000000) :=
  (br 87
   (chk 9 6 3 3 5 19 (p512 [
  0xae8e9994d1e2a52717e8f1f695b24939332c62a86c045e9923258e84bd51229ec7a5228c6f27dea1bd8e113414d6135b4ce461eb6f06f3248f11c2c80d1d4b17,
  0xa37a8b5495fac5146cd4fc7c2e4bf6687d4e8671f6815084eb352a12a570e648c2c32602949ea324f584a74de204fb19d46146cd19a6f4f85f1425485f5896c4,
  0x63c561727062bd5124146698afd3dd4a51c66912998c94042a4eea596a835bbd88d0a9b291afd414468dea50bd7e9ee563d4669eb111ea6f1fa7b8a854b4c408,
  0xc148cbde574f089a3290d5dfa8093319a15ed65ad8f4907b42d9a62c3456dea82cae9e9f077898c4e3e564ac4d53f6f48d7f2b864cacb992b5fe8efd13f017b8,
  0x265e1a5725252d4996a721be0af722a7aa1234cf528309a49092a61a0f6c922a9cbd4a7470ae6691d334de51ccd8e2749523c7b09d6687b4555b58a96f522a52,
  0xb51944d4a4ae2a25689b24a13dbf6ae51edef71193edea8281630125612f53dccd294ee1a6849eac533469a0a7b99a1a6f5294cd3bdee1a27224694c05094e69,
  0xf47a9a79f2fc7e853625a62b709c797e8f1be2a5045ee3cc7decf611ab2921bb86d4b2b20a0eec53248aa5afdad83bb1e26324fd958c758ccd24699504a69524,
  0x849124e98af59a896b1c669fb2519af5908c2912c70c76498afd16af526a9c9025ab2692c261b5b0cd2b8a53b98b131ea52d6a2d7092d4c913237bd6b605f093,
  0x2477b31c3d91abb83ba037b9186c571fa7a901494ee11580e3d7f1394b6022465ac065284d258e424
   ]) (by decide +kernel))
   (br 143
    (chk 9 4 2 2 5 16 (p512 [
  0x14e8b919a2424ab4e1af53fc5fa5a4489927a4e314cefd26a94bdd5214e448f534ccd39d5c88869528f627566671fa51cbe34d3f270ff1bd92485297ebdd6b2b,
  0x24b9538c9588891dd8a3d4c92c50a49c6496e5ca9cb1488c93f44462a52b147aa82999a298ac47e94a9966894a422f5fac93d4cd27a4a99a7fb4493905699eeb,
  0x2566a908acd5d2d7ea033116a99a9e93c55a6088d6d8a7b24e24ed135bf4adbdc7ea02cd11166a027ac541c8d1ab8c523a6e4d64f1351a7c9c9338a9fa3f493b,
  0x2e62a18b154855244462bf50126a86c546b6682a622456030d4d4505255991586a623f66acd7b85892ac510a4aaf42c5333f521298ab89e82b44b10eec5ada24,
  0xd270fd6999a8086897ad3449cc20b576699c336027ebdd3a21a82a4e98b446296e35bd42e4c59889d2e4c520b8fa6bf458a5aa0b346697268a94a6a6af7519dc,
  0x64897e99a7325a8c93218afd555193dc8d528995999d52335212c44d58b7b12a5897c435527e8f5414fd27a4e891fa7a9eda6414fd5ec434ff464fd688895493,
  0xfa5c868c9cb937aa459622949498c87ea169ab24d12760a2c6add260229d0b34480b34f7908cd7aad4ceb310196a821b4a52cc298fa4ca14ce2c46d3991912d4,
  0x6fa387306c62962674cca71418296d869beb62b351504a7b990b14f475069ed30996489d335faf70cd05e7f95214d4f6690d0e3d89b8de40682a79a2cd0f5889,
  0x29267454f525b3118a828c94b51951d5226a5969234535a3d6d46fd0
    ]) (by decide +kernel))
    (br 71
     (chk 9 5 3 3 6 15 (p512 [
  0x751315e025b2c4eea3147adae628ea92545068ebf9591510d88a32a928c1b51588b353e2f464a52b519a9f28e0a152cd19b0d28e0219c7ea8c4054a3db34eef7,
  0x8d474bf97e62425734b4ad2fd0d0c52d4d67da66f58a9114354acd222b99f6444629eb01528c513d123ed7f93bf62e334a914ad11a25f973011052e94a56cadc,
  0x94acd42e9e48d7b7fe3e2e1a6c51d4cd0ff7ea9428c8cee6719210da3d6d8a17d622242d81f0d101adcdcff2de3166b274f833d44750b649d8a3d5114349f2f8,
  0x53eb63fd27298cd258a515b16299bd5058a94b4f2fca79593d2957b3ec544cd7ad3ca794ec3bfc2d69e7f94f3fd312958a05f66ad5625b10b7e9734b62a09121,
  0xc5e99a62a7c4f1bd3c68a1219a42b14a70c5668dd3e03cdc849098a94f26ea794d2b4fc9c21436912a90a92169f0b279013f4cd1b8c534442e9e5b939dc3369e,
  0x56ca7bfa57470a9184851a2891524f8bd344cdbd9b4849a2538aca7ac542cb7332792d22a28e1
     ]) (by decide +kernel))
     (br 79
      (chk 9 6 3 3 5 19 (p512 [
  0xaa32622a61a2844ccc54d8c9112f57229b1995898a47375ed6f49e0249d0d4143d9272833756d33a4a1b012829b97380a4f314ac98a2682cd45250d80ce59af7,
  0xa76f2b99f00e872d4989ccb7a9e43089638c75be025a8236463bb341e7e9ac639fafb9984d17c588bf01152fd163251029388d21d5212a86c0522cd19a9aae62,
  0x4efd19a3356f6994f2aa870f5939fe53d172d4c7ad9ac22efd1a27ba6dbd8a44c4b59fadadf370871ad9f5beb74f0d6b7c5c98c9e025fc4488f4f1f6ad97f831,
  0xd931dd23a7c5e4f0114b1cede35a561ad2b9990b1a631e02a8a177f0c79ae3c4d6162929a9eedec7d34b39b90b34d6f26695c54b38b9152a46061653a9a8ab1e,
  0xb0da7891b4cc717a46a1650a9248d5b2cd0b42b34668a99b96a91bd49891143843a965369b162e183c7ad6a7b1c7317a9694b4dd314b58a4f5ea5bd9b4906b52,
  0x7c86ee42c414c27da238f2d77f0de3992da58470f6d32359a3ecbf9ed8a375be6e1a253a2a99b1c31ca92d4cd68853b1ed74914e56c44b1d09688d32a53342d9,
  0x4b232cd6af527a6392d18a96c8d0b2cd6a224a7488d112329c89688c54cb4c62b1dea444770d7232cc89c5491a2a69c9d9b0501f69aba90835b1d8724699b0eb,
  0x27646598c53db441ccbea118a968c54b47739ac4629a69966889212c534490b4c0ea5fc4509439628526436b3552314b1244668bd33562254cd48c541a2c566a,
  0x888b146b2c4f7311250f6d1628d7232cc4692a2b5731510a4aa748ac4d9b0911242d7a8a95a628b13453949c225a28c9bc58a1c428f2315a22c5227b17b21638,
  0x11246b4c9a8aec8cb35aa42225531118a2629a967378593753c8999cb43d8891132116f92a635b4ada6638d331c7d9e444aa62212a4d66e5f
      ]) (by decide +kernel))
      (br 167
       (chk 9 5 2 2 6 18 (p512 [
  0x4aa656ff2729b94da494d4e529959118692b3250d4459a1327b1ac4ca92ff14a44853d18871bd0a1bcd6a922a45693190f652896d24bd7f836cc4a5669de02f7,
  0x1129288a16024c52d7a90c5258e0c563ca53d7a9a63ba13470c563a9e2e21c6f1ac546b63d68e5b17a770c72958a48a6658b3462a665884653b1eb5296669258,
  0x29cb19c81bd8e66bd51d54b441f4853b92212242c04c9638c71dd9a3345091b7523b4b54af421e8e218d64494eb3a48771cc65d4617b016987ae5d8e6b07319b,
  0xa72f516253c4494acda24655d29aa0cb4a70c9316b6314c9534a5a394f052d680c2469952ba915232fb29d8a1f71566bd4628c553d2c53652999629193d4c612,
  0x465aa0ded7fa3c6429a6244a4615911436af336397b85afc989394c53329a919e4b9a5aa3d5602534fb94882d1cb9a9e323d48cc04a7889114c6124c4a52629e,
  0x6315202a921d6c928f521aaec065a1eb9152505576522a32d48cadabb2915b3b8f61b10c56534b30429ed8a1b10ef65056d162c55462b4729a98a2a2a55d10d6,
  0x1282a7433c06b6524b3b789107c82a1ac3adea3a39154dd4748cbda8e661ea7d9c494a128ac9492a2ab997a18aa38092d7a8c5224c92125060b973587b21d5d1,
  0x1c4892763901344649178aa169495c868a963c7485a64638eeaeccd3a17b093445051d5e9eb011670b21680a14809a6773ab345998a8b895b457b1eb171174ae,
  0x6893120ac3475277a9010995493ad13bb4c7aa023443d952939ae4a1c5424050e1ed3949c8ca4e9cca4619f680c560a4a4f53450d20a34d276486b29da301a5b,
  0x2b72b1232ce2e346566725a5ea0240491af52b
       ]) (by decide +kernel))
       (br 127
        (chk 9 4 2 2 4 20 (p512 [
  0x2912c7162628b614d333b94e378a710cf610afd335ee39dec7b91c378beb5a395b4cc7ea1256c672d88939ddc2ccd60fcee378434cc6fbd8e7470debbbdd532b,
  0x4b5b19a60ccd368a35298344bec4d5fb1305fac2cd345093d51963acd53470b5ada664b49ea0a9c973a0d6c6389d2c6b61acb5538bd11def4bbb85994a232b1b,
  0x3ed13a6a24a594b669017a89d68a94ee31dab12563a6b5b0b57a9f6892962e3d466cd51920264bdd66314bd18f7726ab313557480b34bd63a2efb9690114b7aa,
  0x4b1413d539ad9f60893f4cd8a9ee90a96406bb290d63d6fe37ccc3ecd18ca422852569ce4aaa0a446263464a8c89d0a6a17acd58e344c72023f5094058e7b901,
  0xa899a290d053508cb16929acb4a0ccdfaa9069d5cfd3deb6b988a94135d6c8ca0af71eea0a5a0d653c06437763ade242cd28c4b6de6394f491a65ce829cc062f,
  0xe506ee7b83d49f7f12145e02575177a901a0a9b77141addbe662b6242d3999325a8b166bd6ae13c66ccd5714148eb652491bd509358c5334e6772ae6f6886299,
  0x3232669462ff334d47a97a6492368cc438909344d71963828b4ca31ea852622c52d7a9294cdfa7bd74cd3b9151933146498bdd6625ac71ee90a5afd89d5c58af,
  0x15d54459cf54118f31e024d5eb171010c798dac63d6efe4f541141ada4a9edfc56d8e33642fbbb85a9a6a0d6edf3
        ]) (by decide +kernel))
        (chk 9 7 4 4 7 22 (p512 [
  0x109611c74585374ae8e213378585298a44d1d33bf8431ac35a371e876382797d151a25489d39a34772671d1f6ad95218677528958abf452e829994b23b1d4717,
  0x626712566bdd67370cd11cf7a38cd4dc6719af7c7839bf468d65093373f2b11222b8725a424f527a759a4b4d10a16690b7f0d1509848aa024055d4a59a285a34,
  0x509849895b1a33142489c794bcf9ec426e6a5ab68785830c2c30a2213244c2ee6469ec87078344cd278613790f0b26a405094d71f5b20a4e87b2f54967d6f809,
  0x9462cb4d669de264944071f2d4a492cd4564888cd3d6037b2db6b9696d5a55b9a88994dfc4a72f132021f59af759d1c67dee628f664cb2e3eb699868da4ad334,
  0xcbd9af1ea84d2535adc558e5fccfafe57424a0a2a808c5275f77b0639edf63582daf6c7809653353a775183bc8cc70c74b52180d6dee1498a9a3410ae8728c44,
  0x158ec91dcdf574042759a334ee42d6543529062159aea677b2666b20290d6e162b7354ceca2751aa52524a58a435a252cd180a244cd5284856bd92d42505adc8,
  0x13a828ad8994
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000000200002000000000000000000000000000000, 0x8000000001fff400002028200000000000000000) :=
  (br 87
   (br 89
    (chk 9 4 3 2 5 16 (p512 [
  0x45213da442246780982775e8469922f7363b0c67714b464bd274f22784693a791824f378855f9ec2b7233da8d324bd2d3348e99a53e0a2f45f8cdccadc8d3ef5,
  0x4f111493da3e8bc0448cf61bc5d28cfe85093ce51f0f7053f946910cd5a8de8b8289ec2b5385b28c7b80a259220ac114f3d880924fe890ae468c6495012465f9,
  0x3f4c98093a3f54f0d22a53cae2e2f4bf4349287fa597f05192484b50eea3a58bd1be46cda3c242b49ac243dc0c28d4e0ff6f92a843793952d233f8b6810be919,
  0x414fd9592b10b5ad2d23246aba6a95935a5b24b4a9efd9385b2fc4850d9197e85a0acd07648c46a9ccf3d88d2fc6751b245e93e8596164d2e5e13ecd324adc8c,
  0x25a8b54048da5a4a2432f44c4499f05404de2aefd4550d4154f4957e29cf72e701436467b29646a46414fd4c8cf9294e494b533a8d93190c99ea52435199c8a9,
  0x3e839b3788fb249919a670b60a62db24fe6f0fc5297a42a4a21501305320fa5ed043e97a38d3c9944941304fe7b5fbf45e91f1ec4f9339b378895f8a58ec67a0,
  0x2482a82c15a832603412752d8b895c15014b4c912f96a0a53905ae886a564ecbe824a69e7b2828099a29d830b25e909032a4548fec196860876a742d1714e95d,
  0xa542e2e2955228cbd294a0a5e9e9039da268d14e214993d9471d460cf4899dc2c10a4ccf43e8de89a4a061fca38bc9c3faa59301282404a10a0c55220e48d51b,
  0x3188948e4e4f6160a7389423ea44a314e3ea24fe49c5fc7d3d24f132272f3387f14e52a2453a64dec90a62e616469122541ee1640e4e9fa088fc2d2792891a7c,
  0x13590a22b93044bd6a53a4a
    ]) (by decide +kernel))
    (br 139
     (chk 8 5 2 2 5 17 (p512 [
  0xbf4a7a66f5868588ca5f9334bcb127cdb1509fada245fa9691b0427a4d646c92dd1a4f89f68d736085b44bd49a8cd58935918c92d48d608ad93e5b44c3612a3,
  0x8264921969113266a7f247337a8c927215d9a81c045899252bd64a2c4bf31e27cdb230e62da247d96a64a9466992a8a3ac11928d0a797a6653d5b88853b0489a,
  0x994894fc547d891a965fd6c93bed9a454cd2b2caa4f4964cf44cd6e455024cd4b1d808ada467da24c51f660a0663ac496a469f0769908f19273265f691a9c485,
  0x1faa10cdc5c8c8aa8e40cbd80a2592731278a94e9794a14e5727ce631c9f2d9333ec7d9a627cb689294145024a89528ecd9c8bf998c92c4c793973978698162d,
  0x404ee892952319c3f89f1fa7fa78fd99b144e9fac921a29c9f25aa57ea026325ec18c5a571548e8e8585395a9d
     ]) (by decide +kernel))
     (br 79
      (chk 8 4 2 1 4 13 (p512 [
  0x1903434fb01264fd0fd67ab6fb8895b18a24a8ac2da637a46cd29e8599efd848868bcc50bd4351969c2d2b2e63f94727212b9cbc509322f4de314b692c7dea7b,
  0xd399cbc80ae71f7aa8c7b8fe2c5134094a50867cbd4f3dc56da6242a12e56a42cde34d2392c059a204a51470103fd3df64c87f42cf737b04829a6cd7e8d30b99,
  0x5b1fe46732de1db028994a63a06132d31dc468c6424ee5b6684cce63fbeccd2e67d8c13996dfa29b334b46299b39266c740c9ab063fc9c5898e90a6a13562bec,
  0xc53d5192672b13cc1c9c8098a27c7c7a9232f1621b519cfa4e464b14865e6319a3892a2069ab15423d55205f
      ]) (by decide +kernel))
      (br 144
       (chk 8 4 2 2 4 15 (p512 [
  0x477ad99e19afd4aded038fa8c29cb1518fd19aa32a60294891af4b729417ebd40e0266a522fd2329d627ba385b29416cbf60a4a7b05fb04b1296f681a8e3ef5,
  0x8ea566b4c2fc3f962a533c7617efd2d47ec345299f25ad8bf324fd898b9ab631e66a0b25ee14a6497efd34c426327ea024290166982c70a56699e95978fd0ee5,
  0x2480a12294a17ea6a42c40512bf48e8ecd2464955b267014aeb24954b9d85cd355b267014ee3e256731093d8e705978952752b4943ed0d1ed1291cbc504e71f2,
  0xbd17a449ccc728f030fdada963f65e2e695c1501ac9015cd1f9d94d52e4a17a48afd73a09f648d252fc7ea44a10732f84b
       ]) (by decide +kernel))
       (br 149
        (chk 8 5 3 2 4 13 (p512 [
  0x1e0ac90a7225925084c90a891fca160bd4425134f42862a8fc14cf64ae4de1ee3fb1cbd0bd1b62a18a63b250a53d570c764a144639bf4849297b91162b357e7b,
  0xf851d2f62a3c889627f31a941fb419790925ebd31eae2f494a122d5134950964c14a392584a1af5a58a8a1b2f32e3fd3df629499336a0a7a94a127d884a272f5,
  0xfa928c94eaf47e9eab714b4145f649fc66ac46299a204bd649623d453a3eb517a64bf47d9fe2a2a4b71beb62e4a93341d4cd5e98ec920ab12da245b85eb24b13,
  0x52ccd11f052a32f1
        ]) (by decide +kernel))
        (br 61
         (chk 9 4 2 2 5 19 (p512 [
  0x931e48ca89a7394b69f738190b2224f6af7f2125ea1a2f4c962a7b2f076495095fa969498a4154f479a85f9a77b13da7a8f032729e97e1d46f2feba92af63ef5,
  0x332f4e4d363c47915295a6c721a051a4a9eaeab72334e5e1fca79caf4c611e31c24fd3345e94a146b114a5ea4692c721252d7a66c344894a4c8b15eb04ee66d3,
  0x69d2ee7030fa4c87103b34e122fe9e92d257a32614f5da8c65014745e54f4968e3245ad26032d16224a4f4159266ca46088945529648314f351494cd5ece58e2,
  0x8fb67a230d2024c9f6a56688524efd4d428ca56299e4c8cf295fb0d1f6224cd7eaf5827710533458a4a52a734f6990513d2314266a4649d1f0cd119bd2305d3c,
  0x482901668fe3358b09101202574d68e3fb4c14a80a3eb65b6398ca4a1a434c79c9392f4cf428f72953a21ab133e1253450a94cf7ea6a3ec9919e4ea0288af437,
  0xa8fd3361b5784b1c4891e66880cbe4648ca569909464d3c7847a44a51ee4065ecfc8c7e96280b4c7ea023f87bc0646335014bee78f5e99f1eecd19a7b85f51c0,
  0xfe539392cb0d3f58a234fd66d3c809faa6c9e4a25292d1ca7a03391fb2f28e574a0b365e928cd9cc3423cfd6293215c9966d2449519a3a4f351418084cc06929,
  0x4061b152ba62a14519013eebb277e8379f4b514a829417e98b0d1fa93bed9a29cb5524cd3ec889f6fd9a97f27294afe594bf86c0452b16fd20a3f4ae4050d3f4,
  0x84af47b963092544a6b9cbd39ae860a731934e1a53df60fa1f57a52a443e9463a97a4ea145383d4556252a3c8690d9789d949811a47d96b2602314a3a7697941,
  0x9ca2269a12cd0cd698defd31430532929411b59a28269aba5fa65257e8cd23289cd4315fb0d
         ]) (by decide +kernel))
         (chk 8 5 2 2 5 15 (p512 [
  0x703f98f1e63c34bbb2e53c0c3fadc9198f2712a2551ec7889304a563cbc31a071f7a8890ec9924663294a79a6335323d4d33189d95bc7d3d475bc345fc0ceea3,
  0x8d2708da39ee2c58a44d9a424965b14a56e46294c9163092d98c998cd2475d314ae16c7ec6466c065e67638264809fc8f3f69f7308e5fa4ed1a3e3b8184494a6,
  0x412baae37a4e315621eb5b9196e62c7d3ec68caf5b05762c8ce6319dc255f65f8cd2551e23ca53047f1019188e69e3c1a6416288f6683fb4d0519b23c7a54c64,
  0x8ae9d224b681a3ca389621afd2a458a461c612889b5120fc6f51d4b08e06063279159aaf50342c9182f31d6f1e73192575394d68e29f8b39884c351f40cc67f1,
  0x234f52b6a78a597a0251d0b0bc56e8e6315c3d50d63a6a5b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 71
    (br 139
     (chk 8 4 2 2 6 18 (p512 [
  0x2592fd34466a7a8a83b80c249b8b6808cd112b130e622ded196cfb8a8fb91bd54251c529ac7d9975cc878728e7a89f30cae0ec864f0a93445290dfa819fd7ea3,
  0x18f52a4c52e51122464a94d11a27e9124550d296229692f0ce93ac49f7ab34688a5a4715225ea88c249b82b8c6b127cd62c509b9c0d6a112cd3147740c194ad2,
  0x4b5fa7acd47dae696863ac5eb271a27f314435627e99a3d54980aa4668979866d7a8a309648b1315114244553364bd444902549a2fd0a93d50958b351a1526b8,
  0xc90f55f9f67f1f66707f127acd3f1e4bc7f28f0b28f359b89786c4a8be3c92e96c72027e854a3ab1668fd3d4f22834f4bc42a04d1111
     ]) (by decide +kernel))
     (br 81
      (br 129
       (chk 7 4 2 2 5 16 (p512 [
  0xe5aede4154120aa09af2e4ed0548cff4b0b6669eaff0cf0c586a3225ad133458e0eff2335a97471a2404f54493161880962849acb94f87f3d4c52fd4a5bd9b37,
  0x772323a5cc8087654c8d626195c5cd234149167b2f8f6896f3dca75c8630fc115a4912b51f602989234f612cf09f5f89db3d739195d9b4f1235acd6b98675398,
  0x5fdbcb98cf27cd62d67eae6cf2d8b55ce462fc7b97f3b2a2c5a
       ]) (by decide +kernel))
       (br 59
        (chk 6 3 2 2 1 9 0x202c71ee405428918a44b0c43523c3a5e3364e2fdee9f12d6688ea5e6b1f4fb30e97a7c5cb0d7ea5 (by decide +kernel))
        (br 79
         (chk 8 5 2 2 5 15 (p512 [
  0xd14b5d0bf66c34c7a78bf16b375ddee7f935352d111acd34e4f110cd998c518a5f2750116a4054a2c513496882955284b151501eb18684452768a3284b166af5,
  0x298c749294f49ca580a8305689010cf9a9fa80b46332d1fa63a6a68d374bcb9668fd41467e8c3c862a34bf349ada33b0c57e98e21ad1424ada6244c05a62d4c,
  0xc52c45bc878f089b3551808d18c867912d18295b61d278496c58bec6392f31d9a272a51f6b114b53c89a094b013f41412da6e97d26
         ]) (by decide +kernel))
         (chk 9 10 6 6 5 16 (p512 [
  0xd487324bdd1c9bb3d23318fb6386898ef75444f3f4750fd3154a67b3462a469f111012e4b11f64a4e4894c52333da234d235acec31c31cdcd63f87fa7bd61b8f,
  0x947a8c72f93d18e5ac14f707301131b6c2692b1222808d344a627eb0c3f535328c348b3da24045ab34186c780a622732f33cc3688fd2cb0154863b14a958cb42,
  0x3ec9480a4e9b85d505a3d2450dfcc6439474dc4b427a4afe6321d9afb1478aaba8886d64a6b0925e9b901a3b0c5fb06f5638f542531202810cd3de0a5b49180a,
  0x10c112b1178a121d245894a99c341d82d9eab121dfc8094a7a9922dcbc52992f743831cdd2706769a972f2ee43d3d86c719e3344f7e98a7a8d31922c54280901,
  0x35296c91a8e5f8bf48cce2e65b51c1e16e4e4b0a2575423146299a8d5298e5e3dc13dcc4b4f55292c36a5a455834cdeb2f24a9794a0d8a384e63a79ef7fbb82f,
  0x953148da32f7a93c259a6294b6224f731435cec1ada27e92e9e4b48d4ec34ca49a6636498a2852d58c5484a4a94a5a4b54a58d6efe295154b52711a4556267da,
  0x27509eb093ed0114a679ea9dc365e2e65b7bb44868a70816492d4649d52c35fa2fd5b48c44a1a7ed1c88ddc6192d86a132f689772e67dc3468c9cff0fb5ce1a2,
  0x19ac9294b931464bd4a09f6848fe6987dbf68e3165e205ee34cfb4bd4766c347eae6ad9777d9a6112fb48e8e1f6fd202cd938d31
         ]) (by decide +kernel))
        )
       )
      )
      (br 84
       (chk 8 6 3 3 5 14 (p512 [
  0xa68a2216e97b34c53440a4c51c4b69f848bd17a46a22f5222d1868bd96acd34435c0c63c36028918a1c512222bf344991f435a1c31c5b5f90e9d10e89255eaa5,
  0x313a334c53fe0231e4e4bc790ae871cd9214f4749e2213ec5297014087317a5f90e4fb149d444cd0cd5e99231e8e7f8c793c04da5250d13ec52f49d28c549798,
  0x1cd4ec92f49d1ea8690d4e98ad1334638cd4f932649ff011011ad4e2d92f27c6b3258a314a7948f549cc74e8c518b0d274949094b58a2d92d4ebd4a32
       ]) (by decide +kernel))
       (br 129
        (chk 9 4 2 1 4 17 (p512 [
  0x487f17ec58d6d3919014654a34d394252b4f436d1cff8aaf56af516f358992966e7f89bdbd6e5bd3ea38b51ee51e0acba474f25633e124ae6231e029f34cf6cd,
  0x8834ee77f0d6bf20a69c9c3d87b5ad4e618ff4f2022c458b169a2c62a416ff4763861ac49922a8ec04a39ff290da5b943091124a53918d4a29ac73db448cb1e4,
  0x61c253a1bc539ff2b33deed10a5429fa3c9234e8f618c2dda26293e5b2e67b5087b1ad121b46313a3f9ac4f9ed32212c516e398d62658a2fca55ec2c7b2569f4,
  0xe2c85885b1cf7739b8a52dc732247f91341262c31ec80905bf97ec714a226823dad52242d3d17a46d34cf2629199e6198e1be8e5cd2b9bc34698bd1ee470118e,
  0x48d132d32fc733594f454c3c5c046986f0b530e1642c7fc7b4cc71235a9a631d322d54b01a78b57f8869ecd30a5698d3639ac639a72ba38379ecd329f2b0e625,
  0x4ae8e7fb4c6193e88ad498cdc9497a8ea22223152256a18d8ea104f9fed39899e9917e13
        ]) (by decide +kernel))
        (br 57
         (chk 8 4 2 2 4 15 (p512 [
  0xb5272de628ac2c97a9d3e3149f34453d27629325c9a3688b727e466d16e5fa24eed308a90d3e5b93a16ab74484f0a61a63713c91ad83767a7cf6cd0cd4f97ef7,
  0x1cbf5b8952fc3c97ed1a39fe2b4a797861b2529344c529c3d49561cbc0fc8762afe56314448958ae3d010fc80adc11a9cc603713eb62b691b1476431115e95a2,
  0xb9434c94d4bd33c64a1a9a97a679130919e2163749cf54f8d1234993d52a0ff493d4993257a4acd10371fe92bd3244f91595c44119865f93ef5849ec5694e2
         ]) (by decide +kernel))
         (br 63
          (chk 8 4 3 2 4 15 (p512 [
  0x1dfc0c552c9f4d1294b59315638aebf1a6ff3d8a58bf309a4850ef0b044616628b17d9a7475dc31562791458e7b48852b4451ca3d3d8e7b0f65f8b17db0d3af5,
  0x2f1e4acc71e4bf9b94b2fc95a46bba344494b0ba38bf2b8d17f8c72d42c71efb147a78fb5a97e4b6183ed27588b14ad1c7db0d0b29c49c2c62b476388abed376,
  0x4b444c3a6e7d8fd629a347202689514b5f77f20a9a8a51a5fa22b01628a568afd8e4144168f4f137888bdb157ac30d163afda67b2566387d97f7b14f2b5b86b4,
  0x3447e4acc70aec52d92b34495a9ca794ac731d1c68bfc18ed13150a5e8ee254c72d4c612afb13168947a7b1c9d2fc96c30184a568a2abf29c7d986635a83257b,
  0x12b2026316c3199b95b249697b6494e63ddc294448c6c95b98f8f0bf8fcb7bb8ae202b752cbfc7cdc688ee18ec9
          ]) (by decide +kernel))
          (br 123
           (chk 7 6 3 3 4 13 (p512 [
  0x62b4649325297e4b348bfb24cd2026492c64a357a2f4ad2c436a34ee17ac962e7626e585375b53b5fd1ca6a2abb90e2dd3e22c70c54fa560dec91a51148d8ea7,
  0x95a910cd5e9a3144b6b52de5e9623788897afd3c852a233720b234ec6f2922452b1e4cd68896d2d631558a5b5a8cd3444f4ea7c4e9625293e1925fda48d958a,
  0xa121a9592b5
           ]) (by decide +kernel))
           (br 51
            (chk 6 4 2 1 3 11 (p512 [
  0x620a63295331ae9e284634cc6b97b1c2549d8ecc6a718e3b8777d92b31c639dc761dc8a98e244852d54a678629624333f1e34cee3b3182965e2971e3bb1c96c3,
  0x10ec513c770b
            ]) (by decide +kernel))
            (br 99
             (chk 9 5 2 2 5 18 (p512 [
  0x44a196b4452cd3a6a625fc379a67b12d92f5978f506c58a034d06f3ed93150d3969fa0462f64d6cad8f544592a70ee1bc9733a794b404b116236c544e93d7ac3,
  0x1d1126890cde7dbd4918f548c873b26e016614569f11539ec858a70b144d922c50125b15c78ef474cc4ce6f631f689d6efe20aa14dd010a6448f72d28ea5a725,
  0x4bd3562c9c5c9278085aafc7d0863ca44897aaf4888fd2795b2fe969c9014be4e24f6543539988b550441274994492f3f5094162ac9859052747911ac5079155,
  0x8ad962434c862d6d3f498085acbc3b8532dd2c9da221627726f11688d116a9c98aa57a984306ade3d7ebf88d34e5e34421ac444a668e4f0b14258b15080a6f7f,
  0xa7aa744e98a8499717e62d1dea918a85aaf45eb069f17a88a62990993168eadac43156a1dd622fd750f4b54e4cd5e862d1e230d0d1115a3ab6b51195a97e9152,
  0xe905255a65f96a1a2a535b147d97e0ecbf5289cd249949c86b1a3811aad2d51d969fa5ca124257ac50691dcbd62ac6b63246290d1d1ea649844f9b4324b15ea5,
  0xe868bf5093d5122e41d61a7ea946497b3102194d4a4697a295126f09d64a1cd610c5b0d1529acc72f0d3a7a4e9b8689925886e37d3c5265f83949194ecf50b94,
  0x54d62a4d52dad898898c2ca7406bb59225839b864a0286d6d7725a999338aa635d14e4ee2a4c6bb93a7dfc1ae0229f474ec92cd48acae0aa5c9c6893b284da8,
  0x48d15076a722b013199ba584f96c529ad0f4f14a2d90e4c94b297392922fd1b4718a8098b5fa9797a78318d6c517ea5a25239be3c3491a7d959bb8c525a9dd65,
  0x5ca94872b47ab5e5b26435a9680cdc52ae63b9121929d224b63153e
             ]) (by decide +kernel))
             (chk 9 6 3 3 4 15 (p512 [
  0xd84fa3dbef64dd2f30d4761c2250a4ea5e20494b468e4f186cbc9e578f06b0d64b6579f51c6e2647e9a29d27868b0cb71834f9725b0c3a38d652d4d85a464e77,
  0xb10a27834a256e4887b295014542459a3dade27d6c2728ca2286905adb454a8ac2d3e56c8698a4e88927452b44b7a395b139b4d3c4e8f62dd1e164f09e7aa327,
  0x912d18296f66a464e9f29e978a65398629c29dfaf516c172a7358c60ec46192b72dd3c2158a4eafc9e344989a2f566c4f942370d14286ebfc3909119a3c564f2,
  0x95a892d8f5076178ae0dc4f0ae4496cc38586353949232a09130d3f666d11f609e7b18c7e2dc265e4d45ccfb5e96e5b0a52d8f529d0150932b50f5425a262852,
  0xb3cb0e5e4f18a688c510c4f318286de1b90c285a25ec2c1b83c93e1680cdc27bfcf629ad105f689fe8519f1b9fe9103d9febd2951968a740389e405733ecff5f,
  0x119015b94f6f1324250a13b479a8a529c5694e7914e7ea75a23246319296ddc5294e878683187b4e87
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 81
     (br 139
      (br 79
       (chk 7 4 2 2 4 13 (p512 [
  0x22fcd126f6f16286a02cd88839afcc784d6c1a2c1315832b6699dc761fa8196eb53ecd67f2debb9311dcd6334c74b4b55dd2f5beb60d77f2466986b5f96e6f33,
  0x9390efb25eb1937819273b9ac5993952d2f09bc048e1f0bf27358c12c4763f47317c689726b7d85b0ec8769dbc5887db05217a99a18ef51de0
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 19 (p512 [
  0x9d272fad5ea16c4b4cc809f6a48a77a8436183b58a66671ea731ea7e901598fb6897d422c46b334a13b8c10fb62a6e99bf5151a266a929cc365a2948d34d7f2f,
  0xd6adcdd7e4f5313d5ff3321a3f48762a66104d1808d3c050d53caeae66685b30573b796f0d65b07a4f4b18b3718a688c566982fb07dd44cd33868bf4c50d17e9,
  0x112c940e83010964a65a3f509818c5404c17aa744494228e9ea4afd64854a02a1262f560c54febf03b1ae6e3361ccf56486b1fc7a93a992b83b61dfc3f8b715c,
  0x28f87061d6d4716e61d049e40547c3b14819838e86e9d3b82f9ac32440a069d8a93d8739896c355b07686a6e92bf44291af526ead8fb6196d30c4b34d1a3f4b5,
  0x1a94d19f662b05eb4f3fcdc4c90228e8ae0d4f56e22252fd9693753e0626a9ba9425afda798e9bd6e3a21264b14c3a8f0130e62a643d52968a2a8097984a751a,
  0x481982f591d3c967f0c5224d125a295fa80b4c2dc8710f8f1db0460acc598f523c0c4461a5251122250cf50329281d2e02314b3304bbb4cfb7e94b40cfd18a8,
  0x81ac59211a5b8d324d3c69a8eff6298c648f5445035a9fa7d9234b5a61a662d3cfb7f8fcd61a608cbe2d4c9add2d4714d238c911cd308e69dceee08535b4c861,
  0x7dbf4ae96fac8a7d6c39ade1f3fe96c3a4e1eb4f918fb2234f23b04a79f6d31d869c04a742417da67aa463d612c914f475fac516b69881d0494a4648e7a8d29e,
  0x3ed2d5cc2b8a696729b9cf6de1ad4e3d48a8f59adcc9485f30c87809497edbc3f4d63f56ea7a588aa4b013f68eff0731922311e9e3fe466987fc8cfb29e314d1
       ]) (by decide +kernel))
      )
      (br 59
       (br 123
        (chk 6 5 2 2 4 10 (p512 [
  0xbf5cc6193e314ae83c27102575f942d124e2949f5f98750bf44c8d1918b64747ea64812ba81a7d7e6b1a2c38811fa2322dbf58a56a157e7b
        ]) (by decide +kernel))
        (br 143
         (chk 8 4 2 2 5 14 (p512 [
  0xc7b60a622767b88a6444a62b1688c549490a6a44bd5520d130d223f8994ab04b9911ad96c576ae9ca4e7b4f83f912b70b2a83a7ab8fe9f105448d1a6ac61ad3,
  0x3c16c3b0b61debca485bb34a94cb06ae9f058529fa3f2644c95c9f0ae0dd3e5b5984f9ac4c93e434f5abace061fac5214f6bf1fa669321ec3b25b8f112b71413,
  0xa23058aa496c3442b90eb130cb6a116e44e6230c3f4bf1e55d3e282c14c47ea2282905a0d244c9864fcd45298227cc34cd1227d3aa0c86b6594b2adc5b1865be,
  0x1
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 18 (p512 [
  0x83492245b9a729808992c5eb2d0b162a02a1668c718ecd27c2dd9b2119a62a6a304c7978d1a7bd4668999ac24968f2294991fcb75f8b769c345f8e650bf53b33,
  0x3c2fd8a7a8d72f6382a69e97b0488ae48ea229792f51c97a7e1ac57e886d3d471ff411eaa0a6268d5b2b74180afc28349a3b0e23abfa784f97bec5f90d304b5a,
  0xfc628f5424ad18a7ac369e48e8e17c7142486a5e7fbd49787d292c5294a4cbd476885fb161b0107f7a9a6b1608a51621f658bd48718d114d58a5ca12ff1725fd,
  0x29e3b5094f202504b34369eb75f840b44c551c3456e34562424bf257466b698a18182548568a074f27d271f686a061d93e7fa4ec50e6939036295a27da29d7e9,
  0x29ad6c7aa0655d2fadc053e21ad3207270654259a34e1ad11a27da4660bd5622e4a78add3d2f27cd65968ebf0bf27cd63cbed4a9d24e04e92b0d32d3cff7d94f,
  0xf8c558cbd8e344d32f663838a64c3a387ed1dfe97b149e0be53df69acbc9f34e4e571577fa9e82a3a2dc86a0610ca393caebf07b2fd8ed316e599e53240d571a,
  0x6b63bf431c6522438a64f65b98609e992dd0d2a4c735b157e264a5080b154a3ecd358b3481a4afd7fd1ca387da0266859d1d3240586ff0c53368ebf07ea1b015,
  0x5fb1c50acc48d2f2958a179624c53d4f8bf638a159d74278f20629025b90eaed33ed3f0da7d6c297512029187ea126a525359389efb9790d2545b8da3db34264,
  0x97ac440cf240c4f96f577f880afc7dbd458b1e5f830d67e8c533ec1335f62a44cb14b1508fd0c33db14629fa639ad7e4bc730b72946190d7f012c4669ea98a7c,
  0x1a3252249520619d7e17a6486adc7d99a
         ]) (by decide +kernel))
        )
       )
       (br 79
        (br 143
         (chk 8 5 2 2 5 13 (p512 [
  0xe83c473dafc448c50beb614a8ab143eac47616a86b04409323161a1253b8893ad10c168a4e90c0453ca7e8c76fd3d8f53445285b8ea95608c14c8c5588ecfed3,
  0x48f87122404892227aaa5350b580a228d668a793dfa2048926acd3f49d6883f3f5ee20a059053f59e8a8ec415a205adce65444f25efd1a27ebdc8a842b45ee7,
  0xb98629ed820e45b82dfad10b549d8246bd6333718a3d4d1314cd938c13441d87b5994103c95358a52c5eab50da1b4c521d6a5246d4051b052d852ad42e4d7033,
  0x96eb516a3da65821aca0a0b4f8191c66a6a5052780a0633ca5535fa4041eecabbbf622304a57a868ad5792e43f501a699e2dd9b4904760912998289383b62bf4,
  0x314872dc809fab92c45c98aa92022af751ec5f3156a82b441accf5a9050c5a8
         ]) (by decide +kernel))
         (br 123
          (chk 7 4 2 2 3 10 (p512 [
  0xc5f86b8198e2350520a388bcb7a4e6b0d6736883aa4b371499298b274cc35a0b3b7e96c255a20fd609333748c3f8c51fd0ad15a80f2ba16ac5428e6d13f57e7b,
  0x2a42fa4a93b442fd0d689fb3b0b5414c57e8c7b46463457f1116a5fc0
          ]) (by decide +kernel))
          (br 147
           (chk 7 4 3 2 4 14 (p512 [
  0xcc719e3987da926b25e2bb1d357ae0cbf9015cd23abad653c19ab58098b3761ede0b7732032312380d5d3b6783141b4c96a6b2bc0c9a90300ec15a9f63d6467f,
  0x2d40f2c13ee022c67a2d4c1474a51eb3d54692d113d82a2b3516a1fa8d2d4425827e923496888496d119ab3
           ]) (by decide +kernel))
           (br 151
            (chk 7 5 3 3 5 13 (p512 [
  0x891b490d33361a82ce4ada3246cc423446b35519ac258a0bed12b6b323a8ca0b21808c54051d8a8b53ed2116a8298d62f51628a85b0ec571b8fd11d9e999a73b,
  0x34c51530d1532180d5c638a5484b502c5a685bec34aea964d6de67c15a243463a1b0116f5a9a7390b5809a7216691952c9aa96d12a431c05fb2d18e698a88fd6,
  0x1014242d6028491acd20a849fa204c73db44d6a268287b4250533da23
            ]) (by decide +kernel))
            (br 153
             (chk 7 5 2 2 5 12 (p512 [
  0x71ea7ecee92534b1276d11a2b923a889517a891808aec45fb3d0abad55b889af34e3acd868b117e6b21cfb63d3c404b9334c6358ab8d78b3ee42275253ee6aff,
  0x92026390196a928484a8be3b3ee22d116a2126b5b9a6cd2c62fcd67d8b7bec6b2dbf4919f613c66ab757b797ef51918e87f3d6224459e52835d34fb2127ac8da,
  0x2fd1
             ]) (by decide +kernel))
             (chk 9 5 2 2 6 18 (p512 [
  0x3054c05193d56a505194451a69c2733d7e3d5662228c9aee76f81d3c808b60b6319ae060b7669f6a5c06423347ab166a0d7033343d4d757c18b34d481b14feff,
  0x992948d2fd9efd868a5aa2fd334425825c8a586c54b1598d11a305424335522a4c542939575eb0119a475ea42c558e16c1971a2629ec0463abb3e11cfe6b1fab,
  0x33da256c828fabf2d59b2d02d4d2c1358cd6790b3b09ccf5a22a2b566c445a5824e62a525119e8544cd35b151529b09adbd41858894b379e94d5a52d496028a8,
  0xaa282a4acf23a152891ee9a4dd2d678c1176b69c90919aa5d6e4652c04699ea889394c6121a74d3d489b799eb1a48cd062933374c5a219f5b66d5c6995b246c1,
  0x8409126b0f25a8b540ede63182818f27f58bd44b491a660a25b014e531a692d52d394c63a5653d4e47eb3e760951fd827ec0467cf6223f4f5544358ae84d6c9d,
  0x13159e304314c1b7a0a60c7e3b34c6887efb3fbf49a8c352a2215186ce531426b619b1121a81ce42fd83099e84394b6f2b63364281d5cadb1c0eda254a067f80,
  0xdc3db4e0256c730d66994d60d3946c0481a23099e89926a8d1ed9ecd20a88a62528a6aef114155d29503207839e8314fb319a76f04c90ede3731e0242442a22d,
  0xbf35c0c47602869050c58e96e82cf5018887b1fe7627aa8a4a9db1418a92a16b29d95301698c5525052b7118484363b44359050dede44486cb6b62a48d10935a,
  0x4346998ebf464234
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 143
         (chk 9 5 3 2 5 17 (p512 [
  0xb1a26721a594b11fa2a486ef2d18a4a81ad9ad12552744a2a484a48b661a027ea1ad11fe86aa65a5cd2f4ed471513f69a9aa5e226435b20222643779b98da78f,
  0x5b9a8f030f666836a49820dc16b30d1add66bf16f30e06d197ef59b94710e5ed7f630bf5ee8e9aa4f0528f370ea6687e9ff0343505a7dcc5be6e415633bc384,
  0x11a2a7ca55910ec58286892a6340c21c6b264f73194d81cb48e56c3396e3faccc340ca6a52a39214d503b298697cb57e16ed102c37087178fef72ee808b54d5,
  0xa028687b90d6d2a44498c05155487b28ea093b2f82b4f75b4c4c13f83da248d33b4468a424850d649213f4633d4ff4ca545faa49ed314d53d038086299dfa345,
  0x8a9e1db34cf2f598b71a280986cf504a08d6b31fcac951a08d130541254b99e8cf534ff928ff506634f4de06bf0f60c22d8b12254b5b22331688a54548ae2c82,
  0x95fa7b1fd323042b93a405127b9153de1a6b0f73d4c1406ba15ede8a9ec8085733982525920f52b96e33bf42bb04b54cd94192cd80a0a414c94cd04358528fa6,
  0x9aa0dceee4068e1fd0330464a5e1fd82818ec17cce6096c649ee9386733d6e0b1925264e43b3567370cf9a8e63f846a32d11a2fd3d8fd254c1b2a8212ccf0955,
  0x68a82d390e5dd3216d6e28266a0ac920a99a7c0c8f730b62fe472f85bd57a69579897d6e4947b43860dcf4e1ac43965528d78b1825e49c905b8ac2aeb449cad6,
  0xc35664f6060ce2b8f619c7b2f92f67acc98c0da224e6b0a6c0c636899c688c6b721e9e0d1434af0131505a086b062a34f65f1f48727921344f71ea871ec3d93c,
  0x3b07b7eacd0328e33cf5bd95789a1c506ee55e263454f819054d4f50f6fd2d7035999c339050be2745f52c8467
         ]) (by decide +kernel))
         (br 151
          (br 89
           (chk 8 4 2 2 5 15 (p512 [
  0x133e1219e5895a55d6a528b533b44c73719206ca3b1e026782f33c5f15ede16b0117c4e8c92399f6f31cd6505192af6f19e3d91cada779720a7e93a8ad3ccebf,
  0x446717c82a85a21530d4059a24ea7162cd4248cc55eb2316a7a8869eb5b91863c64f51fa8293146653490c927c369f4b21a16a89c660a1393dbdcc1688cf6690,
  0x19848cf274952353b5a95c8c9ea0fcff2b89f4f0d25086c52a82649050c2538f767932d11014a592f518ea58c884d24c793886c14d13d66a4721a8094e41496d,
  0xa09a233cd65f18c68867c056a50612671
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0xcce63b788d44c7d92114235b44c65fa38688c931693017b85493c919a6c70ad6395231d434707e27a9607f5ba790c1fbdd0e3d4849324b464bd4cf5b51d7f8f,
  0xc2188d2799c50a0257535525925c98a4c50904368a124cb147aca49ec71ea3d4ce1f8be254b98b66999c34cc31fb1c5f7bad87b087733ec1a6d1358e6218279,
  0x1f93734c5e2ba66f5438648c9a8a76471a23454a15d3262c579990146537c199c3d485629358a88529499c185ba39ed7ec71a611c85638ce10d69b4458a022f1,
  0xd4e4485b4dd59588d35289ba9c4699d861ae663f06b60da62dbfdea2c47a98a30e6b1517323162891ee1dbfd42284ad18a7fc049b82f69bf4449324c54246b34,
  0xb49a88ea434cd454ff404538b12785729dff493d882c043449f0d22680885a8bf464b365a324d321af74ce762348498a294c32c61b152432921333046982a91e,
  0xa4d58b67c843252a548cf688c9ab8678ced12a419da25499efd9687db141624d0cd7da050e3d8bf0d07db0cb133b4469c85ea067c367a8adce764f20a4d44494,
  0x8c66a1ca7679231ccbf0d14e0eca70fe46678b6698f73f42499a30cfd508b17a8fcced1061b44ce2f90efb1725a9f62a4fb7f8fb6186717d620767f99c58a1d4,
  0x18af53f44
           ]) (by decide +kernel))
          )
          (br 89
           (chk 9 5 2 2 5 18 (p512 [
  0xe99e33cd737192536022634d294679ae9e7b8a1214a53dafdfa7f0b61826b1feae5245fc650924a84cc539047609fa48dfe4757f3d2465f8ff29a7823d3e4ef5,
  0xf82f9ff1911a7fc04238be7fb34fd3da1c4f56a3fd4a2929aa4eb54260a11a3db3c15ca52b5523dc0c25a8d5048e58d4f4d48294abf3dbdcc168864b44c10a79,
  0x4264725a782c5a25b2af231edee324649a3312928193b250a0d3d5768bdc669a3375f8b53f4358f6f72de9bafcbe670a7c8c7ecdc2394f918b79bb359e33d577,
  0x66a8d09913e9e9bbf44049bbf4f76496a608fd2d53217d01225152d54b195f9ec818fd424d124692898aba7773918669ec8e414fd14ec91933107ed2423c0e96,
  0x699f84d3c66cdc2d52566c9cb6cf20242442592cf2dbfcae3347e9237f97cc753c9e19ecd344f713252a226099220af74450913cc7aea1a4146799a64a148ac4,
  0xe3349d0cf4696f0911ab5088a6e8d345fa5aa64ae03c0796e92b342648967b463abf07e1548e415fe4dc4e8dc334d15a99b7b91c55e46ff2f82d74e039ee1fa6,
  0x325395784b2646ff19a0b56899a474682691231cbe2249e8d50417c4f46a82410be528f733c591950a6d1f901454426028ad246d0698093ac1085334d146bf56,
  0x123e85b475fa2b424ad4f73f4be2d5053f4469527eb454e0b6fd61c52dfa668dc7e8b566cdc34a728aa06f716a2128d68c9caecf19a53e1224280adc57c39011,
  0x236
           ]) (by decide +kernel))
           (br 199
            (chk 9 5 2 2 5 21 (p512 [
  0xe7f9bdcd478193b2e6f756c5faef47bddbc8987b63a065353d69b0e9193131e9621cbf65c2fdfa669eb03a7835bdc7f33c1a691e5dea80d5c18e4281dbe76ff,
  0x147b99c4f1ee993247b8d64b22a35d1d8f4f1010e65bb44c30befd3de6e58f0e12a27a868eda33708098b5b9b860cb414a7b68a2b8b2a68efb3f8bf0473fcdc1,
  0xf717f9db462fc96a72689fc5c9af179713c62c7f3f4767ba1c3fd1e0610d56c8e81dcc25a8289cc152d86d6da6819fcad97381afc1012a5151d98cfefbbd87bb,
  0x4a3d74f6fb1820f59cb4da248cf52152a5452354c34fe5450504cc0495346624067b732038b29682ce414b549fe027ecec8e8678c93457f2d4dee60fe679af16,
  0x8c9345ee16c92c14c97ecdcc587b63a5a0e6fb22b2518a218be20a5f35b1e8e1fc8893280b1cf733e6ebf0e65cd23338471ee878690110a40d7431501ae9524f,
  0x2629ddcd4752c5aaae20ac93f87f16a2fa8ed11bb0f2327293849d6ad1324a91a264cb482a02a160
            ]) (by decide +kernel))
            (br 127
             (chk 8 5 2 2 6 14 (p512 [
  0x8a724ed57a4ccd8e2a49990163a06c190853b24c3334b997e91a7a94c0c4049d60c852af528e4949933d3d44c54a076f66aae314c118b99dec3faba99d5deb35,
  0x13213f4968b1426925364325638bf53d0981b344b4cd2d59260898a72c947498a73294f5024ed3129f3913b6494a44ca4b7aae52eef5154853d3d8355c5f9f68,
  0x3150b5d0634a68f217eb1c53e7229c999d8a7ad64a0d65bc645a8469f4d65b16f03cc5e5e9ebf7ec0c899f6929012752a2b42a5f63ec044cc244ce4652a275d2,
  0xa913c16dfa195252b44f4ab2492925568ad274852433b8c94925b050912665a1ec851ac94a4719a4b16024b52544c2d8a530e2b4f52c988a732622
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 17 (p512 [
  0xca44a1a7aaa48f6f14164a0a5cd4b9b98b19e544d63ddcc33d6b4b238c503494ac980aa6474f0d1358c93444b5ee7e86cc3a78f74dca78ecae2463b5bafe067f,
  0xc5a3acf30e9e9bc0ce6bf2465f898afe9e49d4f7d88295b86adc8724b47485a63ec1094150d688ecfb69d3ccf49c60c8cc67b806ec935c8d4b10d2d66e5cd370,
  0x2059e2644eeca8e892cf48cae2784259a829fa4eef6cf04627691c672e5724a9d8aef733d3d37818d1424cf2327db041f846fd0f6ad93a1ee1b4f31669c46b46,
  0x3388d2679769c2353a7b8f7238435652fd1d4a6b123ad8d10ae991322fc042f9254259315a3a6e0d63498417c476895a62a15ee7b63820a6767d5c570268768d,
  0xd4e466993a31da1e9e0bf570a79a22fd25012da279b4ec4052729c3b5feae10f5b317014668f232ae21e9ec58f753ee689e1ef69bb3c33cfd53d5b22515a396b,
  0x7a3a961ac0da4883cd631868a1282ac4ce324a720abb9ec6723dcc4b5194c6b2316cb88e6b9dd2c30f014c5274f44652767e028495d0535852b34d133c8c238f,
  0x3386b9190e4c53562e4e48e760c3c0676a
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 89
      (br 145
       (chk 8 4 2 2 4 15 (p512 [
  0xf29c77549191a28ca7c7746852d3ecd3264e30eb529cfe25e93d449792fa5c652507b5dea2aca4eadaff4705fd8e329388c9ec6729da24ea4a24f0166cde0af7,
  0xd65e6710d528a128e2db1c6729da22fc8ec5464ac453c6b3f8b62fc5b68983037a88c8ff425eac90d6d15a90113c33cb11d8a65719e6b66aa453937928cf31cf,
  0x5f8bf4bcaf4729e97a9cf6414cd19a9ad6d0e4d415d6280d1cee20b0149d353fb1c3f843b348cb1e9e1be2e0ff019b880ad4f53353a3d48ac65272b6678c753a,
  0x9f51c33d0ecd1ec3ba8e3d96c3fd5129e021499ea2b4f212bf45ca4c9d357a84f94a64bd537203514d56a7f11a25e80919
       ]) (by decide +kernel))
       (br 51
        (chk 9 6 3 3 5 17 (p512 [
  0xad9abd4a89b8de4dc6f3d4f6c94cad49d86f8483d8fefd3d433ca507a7b2d87937ad47a9fa4dd1f4f4debf688556694f1524856e6b14c0ad7e079423d96cee9d,
  0x4952a4429c53cbd125f81fe92a5488578fbd4f620241542bf1bc88a02a507b52b243799af5438fd1ea4050585a6a4d5179386f1fe12c9064c9d353f6127b8891,
  0x8917a528c6917a86f08e1928f9ea2b94a3f35a4489538cd194b930c68942888a78c8a55c8cd474b91260a29e1250509334a11a261c8602891120e5a26186499b,
  0xc7ecdd424a9ec3241f9ba1d9a132bf1924ccdc668d1649ac5f8cd2b9722fd1d1e45735c0552f714a0aebf1e46b2a51215252c2d414891f425052250164863942,
  0x45cb34f542c4292a359eaa7192358649ea6f538184df69336167b17e5883f30e167797b1ca7a5e265fa1328aa0a3fafc07d0e3dcbd9218c688c6a51a23f4a7af,
  0xb94ed18185fb3cb13d40fa6e2b26e2957e6b122349427766972a9173858849ecb9aaeadc071e344829faa5254b93347eab653a128292a56d9a29d7315a786b2e,
  0x24912852a7b08a35885b3c48a54a55f8c9284b1294529b66e2848537a1c4c89942a3230c570ba529fca76492a194428c293bd4489fa43a94225ea42899284493,
  0x25a63080afca148912a50479390142480a24b1858bf1bdfa142d11bd4a0de3eb
        ]) (by decide +kernel))
        (br 123
         (br 45
          (chk 8 4 2 2 4 14 (p512 [
  0x44950dbaa925d42bc366a93850c0447e0b3520b2764880b245a8927f98e2fd2b4924e6494b22b496098e2852a570acd25015a8fb1d7e9291013f6ea50b453a7f,
  0xe4215a2c14f83d98c711357ea0282b05222021b5a3051f47e8d182b042f8cd52b1d1a4041fb751b57e50b44c10b1414aa7d4e9dc17ccd5086d334b5529274ab2,
  0x6894b808248ca3c9848950bf449d9a4e8fd60954f6344cd08d1ec85254cd7e8591c49580ad456d37688b5345830531a7c66858b347533cc11fa68a2542344929,
  0x3353a3352ac71425f8912c4a5828a1274baa3471688a11424eb44c17e97c1751a4482eae4651a29d18268aea36a4489079252b41e4815aa2282b464e04920575,
  0x10113a50b442b87ea850166afcc106d68a0209ed1
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 15 (p512 [
  0x691c5e92f33d926883faa2c99c919232cfa4cde0a19a2b87c5311c529dc4f8f26492f27c9249d025f9ac358f62d4a1978bec703e4dc7b14d571ad7e4f9fe034b,
  0xc933467e5eae3f85718e7b33c649a27fa7afc9a8a6b24bd2863255d4d304b94652d98cddfa334531fcc729e6387e678c1979ac1452d4ae5e678c7304fe33cc76,
  0x7b29e11a23d24a6324c7358c711cf68766cdc358a53d83da44b54fa9e27c279ec77978c92fcfe0fe53b2429d923f8a925e3fb24cd218a13247f298ac3d83d974,
  0x4d6430c917d0a53b1c8892f234219ac63911214ea0b64a1c4f83613f272a58211aa08ad0b648cf324c12a57e7f7e90130482888afdfa3f4ae4e87eb24b163a02,
  0xe0a2730d1863a8a399e20a34bd298c62b14a6096a4bd4e2b4c12d5224e856d0a81b1c2897ec18287f809ec5a8f64e82b3fa7da209f5e84d88b04a91821924d21,
  0x9319a7b1cf62d49d414c90fd4b69e570b180ab2a78b1828531ac7ba09010fb0517b4164d1cfebf24e5ea1a18e18c63a950e53d4f1925e4f6b2a7d44b1cd43fc9,
  0x9f21925639ac8089f1584cb069e414bda394cee4144a9246895c52a5a2b8d1414fa92b34192b1256929d60a808d1257191814c96341ab90d2ba4a94afd10a609,
  0xff17c3f04f1e4cf285a27712f4150b21a1c42e0aa08a929e3f15da27f2c6ad95714c8618ed10574490a3353e2b13a668a0a0ad13049a3343f304
          ]) (by decide +kernel))
         )
         (br 84
          (chk 9 5 3 3 5 17 (p512 [
  0xd6096c50861afc8d2f66f09eae2864e1732942c4c9411ea296172f53c404b186d1da221ad11c59abf216a16387909d174b63588d445fa638f5274b160afcfe77,
  0x78a52853a1e5211224eafe0231d6223f0d2ca489274688558a3ef52227a91a50c0467922ac90a90942fd648a1324324c37e9a2444b17ad24082952756e6191b1,
  0xa354a4843586b185118a99ebf48bf59243423e6f10c6350884a359261bf4284a5a35fa3453b010aca54b164a42076952757e564c323bd5827f14a2d484d45296,
  0x2848504c6968d444a18aa3e0ed6e2544957eac92b1547c3292a3eac50af512d52dea5282b90ebf638d15a8a525643011ea439424247d23e4569ea15fab2908a5,
  0xb0d66f7fc050ec7113468c744d4a2dc2159e5b9ac530ea80bf4378c32099e849fa33cfa9d0d640d4a8903b1ae066386b7ea457e10d131e45ab3d4217e489630d,
  0x952647a90a50cbc97bfc761ea7f8de4091ac9358bf18266ac47a99a3d4cd19ab197c2ca582b298de244d628460a1430bd65e1122
          ]) (by decide +kernel))
          (br 78
           (chk 8 4 2 1 4 13 (p512 [
  0x514e7ec658214a5e96c48a7ca717ebfa5a3043ec2c52bf67a2965fb45094694b1f4a5939fd6af524e55d3549e3aba846c24d10de48c149e404b108d589ed8ecd,
  0xa1fcfd3b9824fafc5a8bf6391b19808c70609fd7aaaad41ecc1a58679627f29e6ea10b52c6069ac6612d10855f9865288b8aaac6124cafc9ca021fcee31e4f0,
  0x2a8491f2864e7f14e3fb1c42c8f9725393e06991254de1627d8240cc75a8b529c770bf85b1e3247c4f29c770bd49d6a509fc4cb1dfa22448606a50f29f0c7819,
  0x829bcbf1dca707bb78c38f96c949014a6
           ]) (by decide +kernel))
           (br 99
            (chk 9 5 3 3 5 19 (p512 [
  0x9076cd2ae465557a8d12648ca1a8d969ec31e8aa035b4acde2dd2c2037fa49054065b37a3842afd5b49c898bfada1b010234f6a568a12618a52b4fd4cc2cef2f,
  0x48891bc529630b0ae58895294b1859ec6487a942c930cdea78a8bfbd4b4cb45893264a142250e358f6968b6a949942bf4528f55394243c645cd4f278088c91ac,
  0x2365a63eaf5b5fcdc3d49b84c763d44aa94b135905224f5214912b45a94ea510d3a8d29909eb13d8fd212cd19ab9438669ea3d55d484f70b12b45cd17a942a79,
  0xac9a3c54aea9229dfa52d2b49deb298cd3c1a27f192298863590e6687e14ad14947ed2c344cd98dccf70b1926883d90e84dcd6b85884c2e8e42e330103b438fd,
  0x244c668ebf49c53a9619af54162a1ea68ac68e4b54b28ec1212a3b44a4a8e8aa1b053f837d2c88a8286a5698c55fa4a44f283052637351e4e2babf14a3fd4e2c,
  0x29a280e3d2b8b8808d1446da446b32d14924a96c86ff3b10d96a4a12d4ef0ab4dfe1695a523d5058a8266ff2d80d4492ada7aa1244a924262a94cd41eb512056,
  0x2c458a267fcb901add5c3f9633b256898b64566b471ea324b18aa026bc9
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 18 (p512 [
  0x13291829692995c5cc5b2e95d1e96f52262258b475fa4a93709f82a3a5ec24448828ebf48292a56b2484a0a8eb05024dc34d2c22602952b8c94154b7ac9d6a7f,
  0x85b454244c60a1c79123153a8912569c8aea3d250315a53b264b091093f4a59e8a55fa424253917e1224140c2e0a1bcb99935161c85a02fd14abf968a8ce5092,
  0x856c0cfd40a44378f6a568889214ad2549286fcfa974f0569830d3eced930b059a49129486f415010411d8caa52b485a5593150bd1bcff428916489aa267ea52,
  0x27c5ec050520ac90a74161b35187030cf11a613c8a14488d1ec82b16a4a94852b5921865e9e5293245ea2582fd1865e886a0a1e5fa9f33c8909f7ea842fcae32,
  0xc3cade07d279692721602952343d4fd4a91543a848591247d0142868a04fd3fe3b053787a90a234f515a7ac548541592a120a2764d7a8a13d45b26f1d7ea557e,
  0xf60a435936f105859634f1fa68a0b1f9b831a6af52b445e028a992a11027fc14b613e5095a42c1496a1a224a182b24509271874b2731d828a12e6c996bd48e1e,
  0xd4304de6196b1f0755a95a49cf6cf4f8a122467963052352d089285faab8a5469e43457e508e246a4447e02588c34fb04ee5b0764e446993052869e0e5052023,
  0xa253c928e26b0ec5f5f90e4943da544aa7cde47c42cdaa48871ed1305212bf9bb341274d59aa1679053f51f40480c9c38b3cde22f012c42fe0258a0acd1fa7aa,
  0x11a64bf54b11c829054a9121ad3e469bc5f0ff6488fa9c572c4768708d35afc589dc058793248d449627b1
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 61
       (br 79
        (br 122
         (chk 9 6 3 3 5 18 (p512 [
  0xa2296b0450ad4245838140c85b34e618ad342cb117a589cc9e13abd1f6fd18a910e6b59392b43431cd4488debd16a40dfe40b14575273ed82fd14e58b44fe99,
  0x158e2c44d58a4310d4d58a58c7ce6bf2ca8a89131d8a9a93144431da281a6b0920663a2463ce61617ea7b1cff35840cc784a730b93b3414261ae95b42c568188,
  0xa2aa9baa2bd29a52a5ab548cfb286721d58314f811374a98a209fc4f2c4e6d123e2049e23eff194ea8a90b08656c588eb2f85a02611fea7c548086a9ba4a88a,
  0x8df2b3992b818791a5350d2c52f453a244de2237903090bd1da44fe3072b34c4e4e669cd64ea1109405022f52212ac12c49e2d4888b553b1c5296a2d562629fd,
  0x5f617a32b4e12c117a102c560860a428ca13552956a2d45ac7444af4f2b118a1fdf6448cd8fabd3061220ac72950317b21808a51e5629110a4f5810c184cd49b,
  0x1090fe05a46398c717c733787f48c9ca0ac52b44a98b3d091a9cf28c92b112769ca569e95d97c9d6a13982a5e8cb14acc5
         ]) (by decide +kernel))
         (br 102
          (chk 9 5 2 2 5 15 (p512 [
  0x30bf5c8b2733e95b26eada473144e12315392b7314ad1316a3cc049b96f3998e358fd7b8a53f602812123a8d695688c10c75f96b374b462c147bc8cadb4d3311,
  0x9a2508f734cb5138359635b3ddfe31c39a850d3f4509e4d32d50227460bdcde1ad3d3de46991595246a8297a2e4b18695b9590131d0d29672506262fc4f21ad,
  0x6d10a44c745a9a6819a92552891216772e448b3c68a12895e8405317bd2462c24b950bf431e1280885b1c913dd6a19f01182f74254226a98c2da7270d32d6126,
  0xd623a97b099e99f2af0b3bb4c4b6829c82258a306825cb4521828890da6396ac5276122d5033dd9e2565ea267fc262b351ee92a261730333c77224858e92544c,
  0xcf75a8f75086f103409a237ad42d8dea139c2cad9034861640505202ab9e40beb7491316894980a2442eae42e43093095928220a3b3723a55e929cc042050b40,
  0xa6939809728490181ad46090384a02a10a168a94238ad2e4de4b468bdcbd4857e29a8ab1
          ]) (by decide +kernel))
          (br 99
           (chk 7 5 2 2 4 14 (p512 [
  0x2b44c20ec9bc0cbf2f5727d8829be9efd206c094a2d485a9e2d65ec17ec9c7ba6e455372158a55d390d6f76889cd64969039b9fe98d5e023f64e1fa68ad69f11,
  0x9c0c6996a7ba5f3914e85a06c08c68510b869ee4050b5253b2428296b7f2b242cc182a02613ed0a215014e442a0b7f0d6fb96a12d110568898a327f97ec14244,
  0x1091a7154b46
           ]) (by decide +kernel))
           (br 105
            (chk 8 4 2 2 5 17 (p512 [
  0x6a7244c341bd7a5ac046088292a852867b0915a44850a055b0bb3f11689211125d21cd189e629a34a8edfa1627e85285e4ab453562cdc7e85898b5b68d3df67f,
  0xa51112a52e3cbf105266b24094b4f24213e632f8584f0c127dbc465319e8ef4f0d14949f371352929ab0281cf477a689998d5e3efd18186a061853d4941a5695,
  0x808bd489012b52a750655ea243fc82d7448eaf0d42885224f2b184823eb1406aebf13c9c8b4a72b54256281242991094e4923ca2622d10c18092540515298a5d,
  0x7d8950dd2d4864a214fb44816cb59bab75713c15b194e58a8109d1e6ae9109d2458a894761a2d51f29a968ff9191d4b66e2f4b59ed5d9f80898af45ac742498a,
  0x48cabc3503062cbe162d4a518296b1452ac63e
            ]) (by decide +kernel))
            (chk 9 5 2 2 7 19 (p512 [
  0x65fe344fd0a27ec2d274096c29881194de919fdeeb51328ea126289921a84b147e92d8e98ad10d1264c53fd823162b010c568c8d6a10a3749c26489609fdf69d,
  0xa740582a548c405fa84c54fe25460c3fcac872d8de35bf6062b7112947e9a26505317bfc46440d25a3230ca299a26f10a3890e3152a1fa691b51d254ca12243c,
  0x193939475490954290b314acd3cffa589ad24ff44673090a6254888bac52a286a574f29d277d893b04defd0651ce227f8de4448122240cdd5749d9f0107e9f6,
  0x685a5757a4850a04952df1162bf461c1da5757a4905272bad3523a79fe5bd3988c243150b3f52b1d6883798afd11d6085a6b3374b54148eaecfb4602254c5445,
  0x27f142a57e9bca78911bb0e53d2f56ca731a4e0a5504ff62b445394a2969efd49cfefb102038634aeae8e8754c91f17e429030d6290d14e42d1f29c0723e538a,
  0xebdda20727f8be5b39884b4646a11223ca920d2a14c8a1042922c550b44e6bf04cbdc4c9fe0a126122943f933058088907150af4bf14e969125fa540cabd2b54,
  0x29c20a323f87e8fea74cb450105b7e83b1247
            ]) (by decide +kernel))
           )
          )
         )
        )
        (chk 9 5 3 3 5 16 (p512 [
  0x38bea7a3e31cc12568723cdc3f93a1a27eaf46145f829fac1051689fa33ad656276819fec910a4051232532610859792c68a358e6f2b634462e02c797c8deea7,
  0xdf2f17c8a9155293211b052d6963f432696f52ff030f597a0b150357ac04de29e92c150191bfc8886320aa5a6a23a3bed8e31c9da065650d95b442c7575fd3b6,
  0x829ea4149580868bd6526f0d162a1616349475124a88d2548512a358ac8e192bd918aecdd4b9d8b9324bd1124c90a3d51a49089235ea5e8c9339734a4d121cec,
  0x94a8f92940d1f3fcde7d9fc5293d33cb18499e562463799b7ec0c238aa819370dcbe344fd8f9ff2b03f47cff049cfd8fa5479509fe6f3ee567f608c551c4713b,
  0x4c734c4e9195894256b05ea4ac4e942fd4058a234b12e4c53bb0c919fe398fe7e86297b4f08651d7a470c9bc9bc3a86f5e99e589ce063fd2f0debd2c48fc9c7f,
  0x4bd51a0fe69214b119b0b0c13250a34c0532c721a254464b992a167da945691258a658e7712a3685f14da6224278872f242639f6454f747e6a46a5495c0d9225,
  0x997eb04295fa39b34524cd224b90fe6687fa7bec8aa025c99a62c9460972649f54a3d47da94cd3252a324cd14a6
        ]) (by decide +kernel))
       )
       (br 97
        (br 67
         (chk 9 5 2 2 4 17 (p512 [
  0xb6086323e5b07f47e57150e62d9f68923e2da2662bf462c042026316d82f54a82b4b6c13b834c5b60bf40e73716d82f54f87f4bc318c94c8da56cf72db058f05,
  0x92628b534cc79b8c9314a65b44bd4889424092b25295d258a2659e98845e227f19c3f62ec98086997f1512a8917e4f87f44b15ea2b67f2e58efb11226e3b18c5,
  0x31ac4aaa742147d0ed4e8593a58a644c8b61fa731d49d5092f47d93356089d13a811a69f14214ca796da73162869c44752c4304d331e5629b245ab148896252d,
  0x68d31e3cc594f2fe229789d50c5d924dcd32225f9a696a7c699dc4e622a5a631762c04548b129d424b54b2965b4a9a30fed30fe97b1e6229c31a54698953fc44,
  0x632c10c90ee568684cafd9ec5132275a647e5a444284bf15cad8b3116a40d1a25a6996e2234d3216a1cc67a7a8e3b12d40d3a4ab1c7e92f96a22818819529520,
  0xc444da8d0a953a444bd8e69952a124240da637a963b911324cf96881ca4c98f94b24288db497c244e8ee562ae3de96cd96e262d4751292d8decf29c4ccb637a7,
  0x1730347
         ]) (by decide +kernel))
         (br 59
          (chk 6 4 2 1 4 13 (p512 [
  0x1b17c81a24912947da26589838fb04c51872fcfb679272a42fb140a757204f515cb68969a0633ca917a34d1f33d05608cf315525b3f8bf11f29a26c17ba7cc7
          ]) (by decide +kernel))
          (br 79
           (chk 9 5 2 2 6 17 (p512 [
  0xb23cb4cfb68a74b53790520a8a8d32396ca894a2d45b9094c378f2bbcac2562a62becfe0cb572668ab1d031f65b886299fc414a634d0518e532d9f63f9bd12f5,
  0x747d98b118a8344a95398a8d07fb4cf25aa54853187311a530b4b4cbd46460c16ae3b3ec2fa5655c767d884a14811822a54ad1858d1306027511d12a81415820,
  0x44c992e8fb34cd14abf42d52faca0a89c042dbdd8a63036a66a72750a2b471255027d90318a2f89d609f64f0da5497a2850160d5e625a8fb2347d8d34b6029cc,
  0x9fd333dcde07e3b26e3f888b04a569cf44dc7f61d82cf1574cd5b6099e16cc789a5f0113169c7c7d81729d016995263a248988515952f76890514a54a245f1a6,
  0xb6891cb6057052d4c50891060a5a96c435176282dbf4577729e7d9059bb3ca67f0fe5c94216c93a5efb44c53cad2a1fc97c04f74c8a70e63fbec5b48881a9c2d,
  0x7a9580b048691f5393a80a9415d824e94a30456f720a86a3a31e267d849d0a284b65d3eca689689bc7d86f3ec563ec2b53889484829f75b105689fb1329e222f,
  0xbb444ca3a3ee225b8a919e8a8d346c35036291111a444a73fd2ac168c047d90b274f74691940d021ee53194fb488c70fd55d2d858828567316d0d2763e2348f9,
  0x2a0a95f942531a6a5cae62c50a67d8848921d5328ec14509232126625ad34dd118fa549bbed8247d2b53c69a975749cfb12160c2490c366241454a84bf20b5b7,
  0x53c9094ca7d2c53d9e53bec8f856a59f72b1f6204918c90d8488cad45f9f6a92e6
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 16 (p512 [
  0xf18c2d6f752d0537aee12c29c2ca4a3a86c065ec72961be5e67cac6984ba58d3b78e7179b92f1ead331c3d4464deb622ed31bc967f14b979fe938ff959cdf6a7,
  0xbe1a54a1e44b448812941fe424aa74896093d20612e9663a54236972f6484ea9444af48d326322149d08542479368a18eb0425e8fb4e568982bd4de273834c54,
  0x9e8fe4250d3050a18cc3cae3ed32568e8c70794258263a541b58263a144a8c1425a689085298e60dac133c76916892b55d4b4d4a78c740e96a130e81c7d93050,
  0x8e67fade81b2429a3e45c7e90514deb4f2eeabc7c96d33f85498252bf453e562423b39c0c3f6571f1218182453a42bf45e9fb09508a54045298e2fb451b19296,
  0xc1e46f1958262a94ad1f625a24460ac892649b9a62649e7fbecbe20a6995aa51f6894898c0ee562f91f9792b2572fab84733cff0bf5730ea7c0e9631c7911725,
  0x5345828196c9589940cbe7300f64c3f0d32f87a97d3a4b7da5639886324a502fa784b5ea8696c10d4a96ede5fa596f9bb06b7170b67f9024c90113745eb76f3f,
  0xd326eadcad03177958c134c9e2b72b1fa80b24c54e8bc3251f9589e5f266a390
           ]) (by decide +kernel))
          )
         )
        )
        (br 67
         (chk 9 5 2 2 3 16 (p512 [
  0xcc62963253094f18a3f91c9997d6b5b25e2194f999fa3fcac305123b8b1304c52f8509123fd8b57218b52c4fe532d95b29c5382c4dcae528fe2996ca79cdf69f,
  0x82fd3592d4346b58932c70a699a56ad82f1dd01548a95288d2951219a392956213cc553957091d5dea66d6c533989545c571dc5f8ee2a495404b10b186a0290c,
  0x4f2fe2e6f1035494a58a2e4cc63173446027ec5c3fc0d6eff05b2a6b68b8294a13192c3984f48d1cd924cbd462bf6af2b09f1753cbc3d4c545e164bc8d2d42d5,
  0x4bf8b88b9acb49f6b72fe1a81163033fd3c2b77b18d6e53959414bf17264a3541958a53041a50b60a9e0620a5fcac4057ea90d6b7c0e8e3f48594e3b8fd81a5b,
  0xe9d3987aa2f031528d5283fc5d622568baa419f0e8bc0d32bf1623f4731ad054365608d529acb11ce068b860bf4a13d4428c95b97f0d192b9a5a62c5c5887ed2,
  0xc98085b9ad2b1740c3ba568b92b3f92b45cd6234a11fc9ba2
         ]) (by decide +kernel))
         (br 59
          (chk 8 6 3 3 4 17 (p512 [
  0xaa0a819ff3e29acd42d9f93853c5f0ac808beaf5b24f0b04c96280b046dab84eb057f1f05b47cc53ecb1608da7f3994f2b70545c952b68ba4e828feb131a7cc7,
  0xc52a0fa4cb053a6b2769994f06887aa14875b7fad6c3ccc225a236a671fab8d14cc7f14111254a0503abc7d17c18add5c336ae9594d48e6681d3d1715c2c5a27,
  0x4f4e962c129f231eaad8512b8a11d8608ec96731126317a1a2c1c790295a2e096992
          ]) (by decide +kernel))
          (br 79
           (br 63
            (chk 8 7 4 4 4 14 (p512 [
  0xe5b29ea4a0629c52495a64767da545d20a888bac57e88f95b051749aa42952843e83ab052a2eaf4608dac57a9092642346f105329ca547fa02aba969cc85a273,
  0xf91f0a6bbdbd03ab8692947da5629bf434869528a544b442754ab127862c247929e7fbd47a98b0113518280d3cff7a96220a85688bc284824894c215a27aa273,
  0xa70ff4a92213b60a54b18a8852c4456123c8fc9b9638fcf8ec2b6998f59ea55212c66e4cdfe4dd3314a44b44b18
            ]) (by decide +kernel))
            (br 143
             (chk 8 7 4 4 5 17 (p512 [
  0xf80a3482a029b89f270ae0e28d1d8d12c45896c9e0765697e8109bbf56a9123429eaf3116b1539c441122493c3b9885092a214a11fa5a96280a547615b04e699,
  0xb14aa047d30e9139984b98e699853042a24a56898ca79cc9e2ead10922d94a63316959cc39ddc7ecc6af3d0912d4bd318e61fa44b450560855ce78311305282b,
  0xa61b98c731053d49f5b12a398829cf07571153060a27489528d14041da542154a9117a5b8b6893186f09ab04a92c4b6538a4b04
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 16 (p512 [
  0xbd6c29ac3d5d5b9ba2e13e9e15e2e164bd5b29ead91d16f274aca912b4bd0a34c3497c841eb276894d7ecd51120297c8c48602a498a5bcc476344575740d4e73,
  0x8b3126a314c19783b202608be9f15ad94f10a468c7d3e2a98ab4589f44c65e9091558a842b4b12865e15a5098ac11b69e13c7e434c0c571e203374bc629630da,
  0x8c1424a98a5898bc78ed1525ea5a2a2995ede0dc2b12f038b6572c49c85d9ba227fc0450537ab8ae0ac5716d8a0dc4f0ac369822f15d6323157809ea0ec5717d,
  0xe76a721a7a95784a728c8f5276849fa3b3ed4e21a27bd4fd8accc6088523453a942b886896287ad6e2a14e2dd6c533ee676f0794492384a0a425154159ab1979,
  0x6a558a90844a9e84b4563331a20dd272b98e2c505628a949c4891a3e8fc371d95b5cdf6a7cf8cd3042a48515c767db1446aa22667a8a8951fb3d1fb15508a10e,
  0x3d6d33152268951fa9c368f24cc925f14e3794c226662b88aa24c57a8a74cdfafb0a9448668d28921432a545e5b2784345431eb19ba2a2562fa7d6c56c5f2568,
  0x8902414549a281569013052a9d08d41499af582122f5548a568853eb64cca693af602891a25898a29c793351a0774f0e2c52c52a06e37924588dac718e574486,
  0x1825491aad2546092b011a24
             ]) (by decide +kernel))
            )
           )
           (chk 9 6 3 3 5 16 (p512 [
  0xa9eb2468ae482a2a86b063e23b0d0da5298a9914ab1428912547511ad107546b2420ad13f54a85638fd8b9ac4a922508278dec131460992a945d32589ce5ea7,
  0x68ac61a3d4b154cac62c615b93213c9616a8d378a79bd37049c9d1c8aa1a7e9eb2b3594131468ac4e6958f88e91a4cbd422a956091a48957648ce304c54c886a,
  0x379054f4c61bce74f04b68a0620a8d12cde504c584f1b489689529922a98982b139dec2835966e0a265fa67da75dc1ac73bbaf74714182d3e064149aa7b5753c,
  0xd5059285a0242d3303085b048d81cf4d62dd573d4c90c9c5a5703399be9e60c27afd35dccc18a5234c918cdebb93d234b198d5c1bc7ae4d1535d1cb9b161833d,
  0xc95b3e234368a260984b2aaf9f1d85bc153d3598b12227a492e9326b8198c8baae2079f318967308d82a7a4ac52b3e3b818609a2f5267571ea6888d64b1d1708,
  0xd4881f60a588ec8b9ad327322a8190339a663198b45c6b68cfb40e8e068cf622a588d730d7039b8c5294c131c6898f571826295dab98ef503492525628fd5ac0,
  0x547e9ea9d09d42a72998f9151324ec042666252b462e2c48f8b1c7a2e9504f2149240a64c66b16a112d13057e2048197a414dac91015ebd53a202bf174b11029,
  0x671729e909158b842ac486c571e2c6062942f052b44c158881a573d184423b1ea2fbec58a44890b86090558a54992798c528fd3d53a589a23457e344bd20a7ea,
  0x48c5f13752dcc17da28a97a0c14ec548f97c4a97a68a942f2b1a230486d3d372c53a568d12c54a4cd037f93c2621dc2d01689494ac4348e9e29ec9a3a
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 69
   (br 75
    (br 87
     (chk 8 4 2 2 5 15 (p512 [
  0x68c2bf9f4a126c2a4b5a392b44e0aa742d9229286941a3a4ecd19266c4c55a56030928e1932f23460a326498c298c67b53859cbe16255052cc97c84a3c0e02f5,
  0xd0a53c92a28f5d3ec1cd827b902750de4f99e89167276695d2cd7916119b4197c345fe8f2125e4dccd9258c7bd1e07011053ed9e93a1651c299f686b3d0b6684,
  0xa789b2444d92326166083488ac9206868a263c6f5e93e55c550b4492d444b9a5e4d89094c9b64c64fb6789522654af43ea94a092f3dc909ef738ca5689b254ef,
  0x53679ef2b3ed1307b4be3255d2763d2f958
     ]) (by decide +kernel))
     (br 79
      (chk 8 5 3 3 4 14 (p512 [
  0xd0f2d11913fd7a5cb35122a44e95255ae689285eb0121a82850912bd2e6029ca624b444632898f6b515a850cd2da764b4bd4456b0d1865c9130112b5ac15a2f7,
  0x35fa21acd2a2d18294d2aeb9cd47e92b4c59a530a5689ae5e2850534496cc468c664ecf1a26688892f7e99ac1358bd335034e8bd1ec850d66794ad13e921508b,
  0x6efd0f56085b31d9a1fa82b0482b35131517ab594d4c59a55dfa232b596af5b98f519a568fb371ea3d65e3f71e8929c2c1e446a16cd848909a3112f4891f43eb,
  0x2b6da9bbd46681e2dc242e6aeb5a
      ]) (by decide +kernel))
      sub_0
     )
    )
    (br 85
     (chk 9 5 2 2 5 15 (p512 [
  0x9a0255d4b89bdd0b528b93d4812a4c9193053f4424957a9fa8942ca5a8e9986694699dbd47a7853c7c042e592173a7a264891963d26029aa22869197ebde2aaf,
  0x924554d669470518a5389f1dd1386c05ee8f2820a995a263df1efd31d8a8587bb26028488698f475bc89bdca390da7c050b3d87b2352b5dc3f6567dccc5492ab,
  0xfe7f88292a4ae9689c561214cb7836cce624cd4a26b6f63e2a4ae8ec566886c4cfb518534ac7ea16a5089dfcff7ea25524557f214fd538629934b4ccbfd1c42d,
  0x2ae7fa9e276567dccc21e6e93927c7a9f0b29689a9c96952808809725366bde621ee8144533216fd2d611729c06e69aa1a63e562e45789b348897a66bd62a9f2,
  0xd849fad14e87ac6494a2afd1f682c25124b5054ac52a2a59bf47eaa4455fa808c941501202a93a93a9ab35ee53bfc8093d4054e53e167b8c53d4c7bf4f744901,
  0xc4493a2759a4558eb30c78aa672b15282a4e1ee56f70ae05ecd4e91254bec4cc5344cb36698e404b7264a3a66a916e549137eb24336028495214d92bd0b57a8b,
  0x45
     ]) (by decide +kernel))
     (br 87
      sub_1
      sub_2
     )
    )
   )
   (br 75
    (br 143
     (br 153
      (chk 8 5 2 2 4 14 (p512 [
  0x13d546158472e446a6a7eb34564f75293258a22d1358b1298bd13a58b34f707d66858ad4bd6894c6b55a7c3245e9ff2d445357e93d2c55156535444a8c65eb2b,
  0x774b6b677558bd434cd19288bd4b12b63f8b69d99a258ff55b44978ff7aa02304d31a6cdbb86f33f0e770a9648d15556a3443795eb56692d465ee634ddec7a90,
  0x2eaf6ae589ac2da8cab8bd29941adaac14ede2eea490da0aaa3bd6d462b735445410bd989
      ]) (by decide +kernel))
      sub_3
     )
     (br 87
      (chk 9 5 2 2 5 16 (p512 [
  0xd19acf9588594f494adea1fb2b3d57f818f712b29b350b3d53e4ad0b0f631a56c913e31b35a64ac7ea6a95bdd0b558538ca9597263256185ee1793e5b42d6727,
  0x9b34c249a60d93ef6c798c06e12224849fa909054d9a6a797cac238b12790995c0c6496a4c94e404bd264a746a16b3a3bd4538ee2b44f1ddfa7d863848fb9a8c,
  0x27471a61ecad9de161191ecfd415826334d4e56c5ec55299587b4cd3e4d45342d66162991f50b29c90a1aa695b13299c0480a54d199ab15e8589ed827705ea9c,
  0x9052fd2f4ad9319206958c62430166b4c425193aa564e92b53895d04669dc6d192a094e8186a067b25613d2b66aadfa29c7b96c6f15b3248299abd959ec95aae,
  0xc4dc0e022667716a84c843789b3b89b8287784c342f6da26cab34d4121a54ac50584cac859022d51218c9d1dc6f5eacd9a1dc5b6b6c78ef0d40c29e132b10946,
  0x12bd2c61a7db3482b2464905679ef2b4d84fccc3da5684952c9698c925231ad49925afd0c6a742d672f16bbda561372b818815e61a0b6f729d0b5982d8de31ac,
  0x2837b18c96a6d4b2cccb8fd3189e26a5296285b34ee2350142c23656c90fb3a94e4054142eae576764ebf57a1fa7ba02cd42d3e4ec31a9c891215e99e4245aa
      ]) (by decide +kernel))
      sub_4
     )
    )
    (br 77
     (br 139
      sub_5
      sub_6
     )
     (br 85
      sub_7
      sub_8
     )
    )
   )
  )

end OMA.W315_121_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.W315_121_H2_R1_H3.closed_to_goal
    OMA.W315_121_H2_R1_H3.init_r_bits
    OMA.W315_121_H2_R1_H3.init_b_bits
    OMA.W315_121_H2_R1_H3.main_closed
