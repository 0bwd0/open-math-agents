import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_H2_R1_H4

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 121 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 159 ∨ x.val = 141)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hb159_hyp hb141_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr121 | hr217
    · dsimp only at hr121; subst hr121; exact hr121_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb159 | hb141
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb159; subst hb159; exact hb159_hyp
    · dsimp only at hb141; subst hb141; exact hb141_hyp

private def rootR : Nat := 0x2000000000000000000000002000000000000000000000000000000
private def rootB : Nat := 0x8000200001fff400000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 121 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 159 ∨ x.val = 141 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000808000002000000000000000000000000000000, 0x8020200001fff400020000000000000000000000) :=
  (br 99
   (br 167
    (chk 7 3 2 1 4 12 (p512 [
  0x9a469f55891be60a0cd7c855f178f5aeca27d4e64f071da5c043ef065acb5b35592d67a9f6c1c7455c8c5a6cac1c64df2911d6699b4f8f57d8f548d9627e9733,
  0x262cd48c48e1288aac91bed4b1f24d496dad237d88ea46cd1f2b
    ]) (by decide +kernel))
    (br 63
     (chk 8 5 3 3 4 16 (p512 [
  0x33ecaeccd83b5a775f20214265bed3bafc8c7aa0262d6b17b014fabe998c93e4f55894952c4063a88ccc80ca642226828d1a59f29f16f89a42a5c0449ca5fac1,
  0x18296a9d58f263450530ca92c4970b9c2d9a99b2c6289f3b2184c922589124ed8352d7b0b16ac5212fb3da7c94a0216ee68f26684a9211140d9b3365b16b999,
  0xd3b1164986b9d90c49906b190b44d17931f2a69254059a5e93b629ec7c8d652d9a21665bd66668866c2c6b3ee024050b3ec80e3cc1a423352182a4aa5d44909,
  0x85b
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 14 (p512 [
  0xf8bfdad3337b1e272f931eaca937fb9c24344de1ac37ccc7ae0ede1a37f2ce58a82f5b9c0cccafe84882ace65ced83b792d1f36f5fd3b2ff41b9983a5bf51f0b,
  0x6bbfcc59a4945899af91514c6ce2f5032b6de3d51dbf8a72d54b83159ae866d76fe14a65226df730c57c8b5314f97e8fd66d2cf62cea5a5499ad620af91eedec,
  0x8b2264ed2d2f4f2559274b7e858a8484cd484d342f51634456bd5015590196be4113849974d50a24428f9404b545996a52126289717a8b32d3226751425055cd,
  0x9677a8794ba5429af52f70705848f90c3b9aaf050d783818c9a06cf9ac55e0aac905b98f93457389aac4b85e96e26cfa4c5e96ac1aaeb996555557c795555e0a,
  0xcb7a96f94c488a074d92ccc7c9f629c53b2cfbbfa960a784bec931ec8ecec50c5b7d9199ddbd4b37ca468a6218ab17c9ea2f480cb4689f2929837aac4126c168,
  0xcacf93b586899b050d61a28b61569636ba92c7697011f6658cb10a499425857b012de84c653e2af01464de40ca4a43091213353f1110958a974d11190c75ea57,
  0xf555a7c8f7c93598c24669825bcc1a469f57d2db09a2505194742189ac4cfb7ca62344fb91a7d565055723c9ce0ca093e7c91e9322227dfa3e5391f2893597c9,
  0x1111a23e52324b1166c148ca06f50a70
     ]) (by decide +kernel))
    )
   )
   (br 129
    (chk 9 6 3 3 4 15 (p512 [
  0xb2829092125d5f2df4116f63ccd90ad4d6f50d32a4ad314f57c93d3d54d52c9450582548b52d92e1fa5ea9c9f190b93360218735c658a41497499017ba8d3f3b,
  0x2c419114669aa548d1e1836f24d67af86b16227b6929b6f5aa3cf7538f53342956f6f58d5f69864be480c449748c2792257c44dbd628f5192d484b79219e9126,
  0x3f91ecd12e99b05fa2629994d48d197a9114f50b7ea3cc3a78859a73123e85c14848b7b04b19ea1619b2399bd429e329695247d9a2a4cd50bf53ecb14320d4a2,
  0xb987c9572d56220d2b738face970b110b5a952bd84a3211298a4636c251166899a3c3361264d3454a5d2510566cc4fe2be97334a78f8a51934d0fe98a3ea6aa4,
  0xe6097349b98b4dcc20ee6c5a848d0b160834e03733dad4a8b164c551b9c169e294a119a8f8618f6c15ab178323e3d59a60da6304d360d424f535b4dceae9f151,
  0xa5a706b99738f983a785a9ac55c8b60dccf6a70d6544b547a3e3f87f09c8fb9a66c30ad5ab1616acd56666334f54144e5ea80a634107c8cd80d7579aca833d2f,
  0x15960d730d3504b541b071f16a6993d2c6e6828b516ab1416de8f16
    ]) (by decide +kernel))
    (br 144
     (chk 9 5 2 2 4 16 (p512 [
  0xac7980a22a909d5aa827d89d688c15ca8c919424743f60288c7d824451f68bdc519ee8f91f889258cb4c8f9f29e99e1a654c949d5754a475234f51f68b36769f,
  0xf2424b56689d68c74ac8ab052264263b3d18f1b5257eaa2848bd284cb2030544e6a14acd3f63acfa590147ccf13dc993db493d13a971fd1167ad45aa3e0fb609,
  0x69a7a8ea0a3f4d37aaf44c5fa25da6d11233e5622f53a8f8b140736cd55833ca723282a2ca147dfac111f508414f544d329d1f52e45b34336127db4d965ccd11,
  0x4f9509926353d346333b1824f59223288bf6ca61a3acb458fd3d4f708b53986c1182a931b3c67c7c4f5ea68a0248c6093ad15a91d183011833d7e8a7405a61fa,
  0x51d18254b2e12669134edee23b0914ecb192cd8cd27676a31d8c3ad46899223aa13250635c24848b92dca5668c13f5463d4d13f56b05213190f74a4b94463a3d,
  0xc58d3347516126c10cd2de028b7d9672de763f4f52f4c99465b923659947314e998609f3014467661898cccf765a2cff5f196129a5b048ca269d4b96e2a5464a,
  0x1091f665b046584044324d827cadccb66a2
     ]) (by decide +kernel))
     (br 154
      (br 96
       (chk 8 5 2 2 5 15 (p512 [
  0x3ed6a6c2e620f69734e7bb163f8d15cf1e9f89d2c27d5f2f8a16794f27dea5445670afd34c80a0af516a68c7e7631261b3c9ea7c2859f130b5e14f980c7696a3,
  0x6a2627ab3d5f32dfa7b9ccafb4ecf6b07ea1295415163dc96916254f75adfa62e14f94f905284a520b674747cd3dea1ec9f3dc949ef9b13ec31fa3f59ecfa9e5,
  0x857e8f769a0a3f4f919a82b45ea2236334e3f3b1fa7c8cd5666219acf7aa26216849695746b32e7a95131699fa50b3485bdc5a56a4bc4d3e2baa6bf498d5c649,
  0x2842e60a4bb343f4bd829015ae0d167b8a50f6953dd81699052d4372b280af254bf4d33dce69f27a334fd45884b34b1bf6623f63e3f4b3d8d2319b057ab2c16b,
  0x1571a6c3334970a730d2a698cf6687ea9cc382dcd1309730ccd458fd39d9c44e1224484d5cfe4152d
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 16 (p512 [
  0xb8d325c7f1b4995ecc53e1936728c227095a9f227435cc482a2d729f2a23d62242d6598af45198942cf93f6624264aa96793118a55a63113e4cb0aa4eae63ecd,
  0x834ed51c78c5378cb1eb3b58edeafa3ece292689f2ab212b5212a14b4919f3052a27b8d162c445e885aaca95352362bd452c945c95621248b1482942b9859117,
  0x4b60234cf7444934b6123dd0182b1484a7af54fa8c35a9e324534f747aac5eb2cae1fc3f91e4255665b16be314f715a68c4d1d42cde16332e2251a3a2f61248d,
  0xdeed122289a127b8833faa4928837b8d17eb3d1622c89827b7bf55f2a2d3297090fd5a880bf6762970944ed6cfb3957212b1922a0bf4d323ec3276f7152888f7,
  0x2424b58ea554b1166587ef74783a926bd20236922c52972d202b52465685aa0d8a5ebdd3e3d63ed327616a8eceda27a911424f73f4b59fa7f0a753da6405fa4e,
  0xf7b9ab2f41567ca2d925ebf45598a29ad140516b58987abf498a028e97a3e5013459e4c4cf32e9ef707b94ed13e53f13a5aa41f2a6c24b51f21f85367b5f0fe1,
  0x245348aa4972524b9459131ee8b3ed2e558f79194ad14fad4918cf4051f3d5fa2ac33d6fc7a2c17a9332d176b092c451d45cec55c8c67a13631125696b6897a9,
  0x84af4d11fa9698a226c95e8a730da28b0d14065a7ea7c39ad2a691d212426027ba263dd251171341a9c25ca545aada24
       ]) (by decide +kernel))
      )
      (br 179
       (chk 9 4 2 2 5 17 (p512 [
  0x5e0a5193299be59acf1110ec7bc4f1654482c4d3d7d8fb44d962835d3dd11604c0aba1d9f6f9b594124b5d13d3e63a8cda67623aab4443d541848defb32e675f,
  0xd2d3d4f932414951bd2e8b6883da77197cb043057a42844d6a83214f5689969d119458f7255a27caa44ed925b98252d1d09f595069eceda2a37e9014f4f54245,
  0x47546d15a8bd464a596a9d942d114b465f31d2527c91d808f985cf441a17057b9633dd0912e27ce64150958c7ba2282a7a9f2929745b44a59ee408f72328e840,
  0x5334c546d112e12f0bc79191197b8e6c1334f619af714d7b92ea9558c55ad4b4ed46f97ea7cb59a222cf962aaa3460a14952d3e4b94b0b727cf2b1c15161eb4d,
  0x59a25c629eb4d282a6cc4a59eec127ac9a664f47de4d063dc459eec12ac97a68a0b04971164b912a59f68312eabb4855c2c3159a2e5ee5b55c85e3e6225cf74f,
  0x4a72272f91073168c95a63e451916d114168c1468a3aa4a133d2829cc4c406af310d385956588d34251eb582d4a78b26488a86b7ccca3688d153509a4bd452c9,
  0x44ee4a2d96b4ed4699b15051824ec2f9f34d9294b4ed0b9eb442a4c1b4a66494c16896a31692bd7b919182535a229b094a895216a6ad70948e7af518a52cc58,
  0x6ed315d8994dcd8f91ee5baac970d13ded28b1f27e8ee163dc2ba8cb70a55a99ad39d8b765dbc80a662f4f98e99f828f92b2b5b44a39e82268b28d824bb456a4,
  0xa4d35231a2146f9344aef7113c5898b44f72acf98585ea2e763453b51996fd088a0a89e2c7bdad569d996cd1097c87cc94cd9e8d12f4cb7a8f9216f524a84b35
       ]) (by decide +kernel))
       (br 79
        (br 102
         (chk 8 4 2 2 5 19 (p512 [
  0x1968f74051d0a17ececcb19ef5a4a4b11055c455d265a2315f2344f91a27cc7e3a18a5a94ad12028495af94465a2c4558ad3c89d2c50147a5af9307497aa4aa9,
  0x7af97e94d5265b130b96094a9187aab2b9acb394b464d16acb174123a98a274b2b25048540a46ab0f596a833b7cc145e96567d569191f8e94363dfa53c2decb3,
  0x622ca52be4a491e554922c50a60c7496c7e0292855d2531496121579f1332761655a468fbe5497a897304449ea8fd24f97eaf4a0a46284b584860941a4b448f9,
  0x47c4c9628ea030b18309294476027aa3f492028e899345621eab2cf5311332d2c4a50b77ac245bc75a68f8d12e49718a216b17aa05564ee46f92
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 15 (p512 [
  0xf58a8e93b8ca95f218291b44f916312f5d689f32d18a2d6c57ca0296cf413d30c953ded299af5f32584885af4c10c7ce4b54b55d85a3e63d5d84a5484a8dead3,
  0x8230d094ce96b5a16f9226d160bdc14b8eb049711d9192d60d25a21624ad95334944a933244c34c64b0b12558c65110d160a7253ca7ce511928fb9eb147ba224,
  0x91844af5232b4b155be53a12588a3eab1fb3b16a2228347e76d1518ab2328090a19f195864a5285ae3252ac644bf51d2b58af9111265fa9294a84b4552101aea,
  0x3d51f4ec628c555a76a5d245b91947d336089d3049dc158a31556f951bf429288b3ca514e4f52da4a0da252d3b42c80b3e4ed1f6283daf51f8c892a32bd2b65a,
  0xa7a8419cc974a94b8988ea625351d4ad2d3d14d8ca830510145c4ebad1093266969986b1e462a852d9e96b276509fc858f6978f8574a19ea830b52e26f960897,
  0x663d49575a28098f5756b7a8aedac8eb45473d13d33c9999e9723aad68ad41fd5d27a82a2c4aaba976888599ef95250114d505a2275097cc4d5252c5e95a5aaa,
  0x1ea82a26f90f53f922d11eb3305ec74f568c0420b575262
         ]) (by decide +kernel))
        )
        (chk 9 5 3 3 5 18 (p512 [
  0x92d129af9608205a27928d6b09047af6920c94255d5cbe53a29546324b98a65950b7ea4ad11264b8c9a4af552f72228484eb245cc14326128e952a37cb359e8b,
  0xbe2f55f37bdcfe344445a2954f50529640885d2d3d0954154e4cd75a229c9d7cb043e5334a632808b54aaa48ca0a8885498319445f2a30c916ed1519725e8b1a,
  0x669faa330c7da928998d21901445135193342d0120a4326680a8c64cf95ba9dfa30cc984b4480a162750b32d9a32ca7334f62faf44198665828e76f9524c332e,
  0x2de415131a2c12d45ac2c9dc98fd0cd859574f57c5482ad070b60e9ed121adc4953310542e9e68a75ee5ab0cde32509226648f5829137e8c952c86b70fb15c93,
  0x4c047dad7830b2aeccd9b5f4784e926f934494a025ea671d127130fb7cae70b05768ad44b94a3d4b94b4fd44df253c7c95d7aa929a44c830fdb9a26a9275f2f7,
  0x6b7acf485a334b698a529689aa49d7e9312951d44c7cc14b50ab7c8b54151352c0448a759ab716980853c251127afd7c901266a316a698f98ecf47ec15a23e4b,
  0x97699fb0b1ea8499a53ccd989734449898a80b3462912a91a69da9c5cd5640a8cc37c8669faa193d146cdb7b3ea79eef91fa4459a7bcc5a2571014242f5f2808,
  0xb6399f6fd212f51faac9ee18291c06ba1fcb4bf4d37db441565a9a76f0a7be4
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000008000002000000002000000000000000000000, 0x8800a00001fff400000000000000000000000000) :=
  (br 123
   (chk 9 6 3 3 5 19 (p512 [
  0x514764c14c1a3285be4b2a5a505911a6a7524b4a67612128aae5f26f17a6499a426923e47ce26c220af945572afa785969aa893123298d343361335a5e3d3f2b,
  0xa5a4692acebe5eec74924a4b62691925526c644d31a5cd483a624966a58d8ba4ccd9a4e5412829caa3634ce429f26a5a68e2f4fd51ccd9291541d194856a23b1,
  0x1fa51d86625ac92d8e72f92d669a465a46bb1a9616b5f80cd415f7f7cb3e2bea5be5062925263291dfcd733629134c44f4b650522989fb5f58c9e94d2267eaf4,
  0x96945692133458ee40bf50b9eb255f212cc44d7d62ca7afac62a4d60d53944c8cd8e2244d4129e46276662a491c04b78bd946b5c66c6a583dabcd328e7a28549,
  0x8489fb731fb1314189b16710467b04689a3c0e247be501b98913e6264658b2bf137ed240268b1de27355eabc66cee2cecdbf5156492358d33135809414ce3283,
  0x59bc66b1ebe87b428c92156f26aa0c4d175f09d7e88ca836f27a9cdcd8a31454c059a5712d3d862c649eb12321c92211715594919e8cd14666c552541682b97c,
  0x74f2d619af92f69e5cede570865cd7b4745a3cbd8c922e02b4922325fa3341933d316d248d2c278629ed15b49234f31e3169292a266687e9ed413b805d3d334,
  0x7a25ac9284c512698901a496b96cd4a4b161dcd6bd54d3c6297b2667d5e9f22663719c5b28e9e2637b19249513193355ebf50515269ade2f4cdbdbe49e025be5,
  0x5e96c7c8cda48b9a26bd2d96769df450e2c334bd1525e91e2629296a0ef95cd068b0853b9161168a95aa14b53a22c3ca53494b59a62ca4c64a498b36a667722d,
  0x3e5492ced310946513
   ]) (by decide +kernel))
   (br 79
    (br 83
     (chk 7 4 2 2 4 12 (p512 [
  0xb1518a4a884ac62a688fb7e9334053534642f5226588c72cda222ac73f48b166917aad45893a828b127495808997a8f509562a0af90f5446c3311eaa5c8da2d3,
  0x34492ac485c15132ae344f9c78f680bf499a164448968c845894220288a846b254b11f289c258
     ]) (by decide +kernel))
     (br 153
      (chk 9 5 3 3 5 15 (p512 [
  0x45352fb1145dea8395ec50a7a7b7d57d557aa3a57e430103cc25ea2be0e80890c251db0a759a4653526b4f6393d0d6ae9013d4fbb098f4f27aa7a327de7e2b23,
  0x5463349d173153e48ac65014b87c92a51ac268d04fb29a484a3336c35f98bf43d4f22c2d13d56a4d53d3d432dea7caf432cc53e4d1bfa9f616990710665bd43,
  0x8bdadea50462be45ec566a2c263abf15474a0b56c5b3e51b4c4bc6623011525c8fb464a0d7d5e3151615e62c65257c8cf9ea8ad048abee9a222c50f567ecf154,
  0x9590967e0e1165892eafb34a34566214695d24a4a2aafaa325125afcc5a62c633110c74859a22a8e9f2c5347024f57d5fd4fa491d0cd37d0450d197c9a24563a,
  0x26694cc8909a494f67ec32b7c8cb2d6f519725988b7c2d2ed31253786b20458946f56297212b69a83092d695be59a19af941e6b15162658f925c90dbe922c35f,
  0xf53143d481588d12bd46565351ead190b1ccf9094851752484a5dea27b7d57e62cd1a2243417aa3234484a3285bd52eb51ea24b0b45d1916
      ]) (by decide +kernel))
      (br 53
       (chk 8 4 2 2 4 16 (p512 [
  0xa99b6f85821a96c72d458952cd19ab98a9a242c52f075f80a5c3e9723d52e3686896a345630b12a46902c5212a5a17016383e6c6bfc2c8aa2240b14a5c05fa73,
  0xf91f361346622b4d192dfc526638f18389a0f574ac5ed2e1616240c243ed0b4aeaa26bd4fd09a7ea6a89be62a454fb44c2ea6a7ae0d0b80b1c668c5c24fb2d47,
  0x3450112d3d5231f28bad7111ea96cf58a1522aac49d8a8f55be02cd0f58aa9680bf47c8f988913226832361259cf91a27c8
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 19 (p512 [
  0xc94f16dea1eaf941d8a2462a18a5497602cd18a334d37ac8d3a33492a3a98c0484bd462a7a334af8a9097a9014256a69c8c3d5018a9664548f2248388dbd6257,
  0xbc2f501344f56394b455017eaa42a4fd22b6f62972a31154857a5195a62b4d12404a94d480be50b16f4c8f95bd018992ac5216202d33f57a3150b7ab44214ad7,
  0x20c2aa12b52bce6950ee405ea5794f58cfbb7a8c2be9a8588b2bc952348f48cb6a591551c4d8a1064f1e4d11168abf490bd47a9f24c9430117a4547c8defdb9a,
  0x1eb23123669a67edccb30d15eb0c5ea16336fb318094f31caf1677c9a692a3a91a0f835bc468fa4d4f941c541fa92a5a5a5052daea63010fa4191548d5e45509,
  0x3d8af92f4f6d30929eb152ce1268a025c8d3c5ad48887c8f6cd2f4f21f25e9e70610166a0d61a5abe9f0b0b7b44cdb1a9619a68c269e106cd15e957a8cd48535,
  0xf2ccac25f561bcb0f01b99153e4669525aa2c7cabe278fa585b55c809065c97b0518655cd12f4e6152c52f51e404cd2f448aaf611254d48f7cdbc95c544e3142,
  0xa2cda5b3d1a28a98366c1c628de6392e1a359b993d504585fa82dcd1713ab9612730534c34cb59ed9e56544839a689869d86e666c89e0f1f575bf3e26a989051,
  0x7acf44588b7d9ea484f59ea26fe292334b17a8c722df77fc18f95f511222f51497cdfc1f27ad364aa4cd490a0a484c765b1f311216996b3db38fd424d34b4849,
  0x31c2bdfa63d9c8ab125cdcc4b98ecb29a454c5888c544716c1d0c3e5f67a949b7866d846697c38a924abe47a9ec34e62
       ]) (by decide +kernel))
      )
     )
    )
    (br 83
     (chk 8 4 2 1 4 12 (p512 [
  0x79f280c162a45d3331c415f268cac4251545cd63e54195e4c7ac8da618e42d094a8d39e90982bd431e12bd5a94d192257094e50b68a024f484a45337cb4d1f4f,
  0x24f96391d3e62e2aa3d52f0945c5f95b4c95c4c2542690b5f459154cc63e9a3d62a8b848475ea88a0a8b2665cd1682b1e27be45cdf268a232b69a3c4ae0a424b,
  0x344c922b671f24cd8b4ad9268c841e60295d2c958f55be3226ac98a8b7bf48ba5709a08849fad12e63ab511d34490c
     ]) (by decide +kernel))
     (br 87
      (br 149
       (chk 8 6 3 3 5 13 (p512 [
  0xbc5442dfa84a2a494b12d59b61a3e3c455928c9a618ea0a334742e0a5f54b18ebeb34aaa3305216a3d86121090cd6299361a4a4a11eb5b3572810cd85c15f34f,
  0x50fdbdb0e1fa92b14c967557b08b94b9412bbe42556755df22a59a648c933572296b8aa2abbe5656291755d093d492c156256434d2d7c895525358ac26162c48,
  0x1eac50f5849fa972fa6989ea8ec57ed344eaca5a92514da4a4ac77a8aea8e8ec848d445fa4957d12aa4bd4b9585631
       ]) (by decide +kernel))
       (br 126
        (chk 8 4 3 2 5 18 (p512 [
  0xc9ea82506be31450a433d2f54d4b48a8a341513629335ed063223296d24bd2bf4192be47a89366a265356f63e422ba90d349d40459d132b92610f1f1563a2f43,
  0x829495c8d8cc54469418a94a85864c5442d92a590cf41d5926688aa9ac92658e314b7a6b154049aa5aa55e9eca3ade57e024d6522432942e9a4cc498ea8b8aa5,
  0x8a45e5a495499aa524b466a84c9a6a9444866b25ea0fb14e2eafd8d3522f338090b5acfb2d6b1d7c101a0e2e2eafcceaa4054189947202b0d064a0c762d0431e,
  0x3244aa0ac52329d44c7ac2c809
        ]) (by decide +kernel))
        (br 144
         (chk 7 4 2 2 4 13 (p512 [
  0x79ca96494f5a088b63d09a187ac64cd163434968f0526a1eb3344d39b08a5abe8b8d31253948e52cd226bd19aa54567a504f54153d8c9050e233a12bd2e64af9,
  0xd1629a90748d1745652f51334f5394559a4041e56254b1c58b35ea84883a469aa2acd89883b348394af54254d92af45892324b132959b110cd85aae48d4d2175,
  0x16a52c942e5622853a5364a4993316f42cf4296c283c553914a64c9602c
         ]) (by decide +kernel))
         (br 139
          (chk 8 4 2 2 4 15 (p512 [
  0xd3151d25a8ec645aca7256985cd49809eb3d44d23668a0b344318e31d39316b49f7492e59a16d2a2f52234d62930cd456d248c2e9e2549190247d24afc4e12f9,
  0x1f012128098ecd1f729589415848916350e82f588863d04444cba093d50d630192c5451a021f68151d9a69a94668f53347a99a5744d6262e8299c8c5cebe998b,
  0x27a2f48d17b3d7a884bd52a284c933b0166880b1480a12c9518c9254cd3ed721430912628481339612f9
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 18 (p512 [
  0x52c49994b4cc761bc94d052d638073bb4e3208b9ec149ea829313d8498f4b15c335175f89862934629628294ca78c5322b19ea67090a68490228d1363c564af9,
  0xb992d58bd48963c569e0ae999dc83880a72812c43cd84b92baa0ca61691b345852a57d063ed07224930eeb1478fb2c4832e653091f61d8c923cb933517159e90,
  0x8590bb0a82888cd3d49c9552b35080a66cd7d9a71d2be9cac42acb43d49cc75262026d14aa8cd54116cbf9730934e17052664cd57669731b5332667ac2516404,
  0x48ece5ba96c78b1a469ac451d053224c7a08c759e671515d88a168ece4458936695d3ed7b2d2ba9995d25c8126662a3dea83c26922829ca9a94b34b9a9a95246,
  0xf0719266c9513888c9192cd424669934d222a57a94b3d447a529290748deacd11580c4d522224abd4b499a91a2a33573051ea8299b0911584a228098b135ecd4,
  0x8dea10766c5525aa92589c2494a168c83f42d478089342ca3ad6132d1ea7d926a1ade52e171da4b1c454415a6c9808a1406123350152e261430920a5ac065207,
  0x27474ce4610a05a26b12542a5095ad624abd47aa0292926214a550b262a2c41fa0ecd1935d146668cd52c4d25466ca499a8e2a28c955288aaf421b360ef50b12,
  0x1730b522e22cd4643b8a92047aa4cb166c04498b12a5ea0455bccd27a0f7b1528099a8b478cd1de270928e62a52216c923288bd54a096e2d4380a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 71
       (chk 9 5 3 3 5 15 (p512 [
  0xcb34cc8ca80a52fd3b899be49e8f5998f580df4a7a8248ca402d2929689d358a80bf47e8a7d064652ad4202f53e43d6037d2e4a4a6329668fb4cd4b7ec562ea3,
  0xce4f10542461e3c5b62a2c98a02fd689152347d0ae8b2fe0ae99b151627b3452d3302d2962926fd7c84151d4452968899d7df2c531f0118a25d07295a21635f7,
  0xf1733232b58ad3e56d31927c9522e48b44ebe334699727e9ac6697f0da2e0207ea38b49acee1ad3395b356251c69952c93e616970d68489e325fa315ea0c584a,
  0xb62174f2de57b3a6622ab54cd16c51ea3d5a25493d7ca249e4cd471ea7cc44b541cb291d7a9867cc544ccb551e120b582e2e1652d3151d0b0f95f7265b07aa4,
  0x62d95c2f87ca0a79174a6890ce224d12987cc2c7675458f512db0a52d11ea82cd41273da7abef9196918f65b04e83b1625488b353957ecf333b87722c42916f5,
  0x425a432d84ac54a53354719b7f44dfa8396a44c89bf512a90b5465ea48d914e4378b7332679f7c8c52a5113344294288be466a72f59a96751c09ca70b06c2d6e,
  0x716ac5ba446d1a2fd1115bcf57c8fd3d8a7a6a5b8a94782a5ac50f64ce0e3350715e0263c30d92c51fa898a87ac547b14afd85ad
       ]) (by decide +kernel))
       (br 55
        (br 167
         (chk 9 6 3 3 5 16 (p512 [
  0x71a240515335226b63c146299a2474730e0227b09335ea2f4d1203171eb2b2126696b4cd152945b8089182b1cd64ad4919a828c9406fa29666c5d4994bd616b5,
  0xa609b4147693178ac04a09259a8b1c2d15a68368d6f93445b0b92736967df268d9caba2c1b616a39232b698233078094b9487cdae3a335918aa569333e4ae834,
  0x99b4c8b96792a3ac722e84a3b492927ca0e48cb59a48c5e9ea911ea5eccc3e5072959a14b69a67072952ac735822da663be462ca563879b0d2469cd422d1d669,
  0x4c52ddea5ca0f3d1697c99a5a54114ab77ac947ac748ba56524f53687ad853199c5616d32463e47a88cc50c97a8f54aa7a79698a541d330b62988b8ec8b49522,
  0x8bd3451224d6f31d1712624cda63c5445692465732918e958818accdf23d5152447ca1208ed69318f6f14d246a54a5f261cce0e19a935244ac892dd2abfbd43e,
  0x28585ca922f426937dccc8e9093d441d233eace5068e48e66c51097aa468e8c583ca59a59c29a3dbd5f24a8c5426924264acd8ab1c7a94198a2a45834a3b1549,
  0x48bec8590b4a5077c90b315ea3e44998af58ad34649f7671f
         ]) (by decide +kernel))
         (chk 8 6 3 3 5 15 (p512 [
  0x4458a6c18d6cd8b2b4cb53344b9a6f5296405a65a99a52deb7d1ea619f2c7b3845d157cb4c7ead4629924a9a65ad84c79588b2424047e62b1c849f27ab35f733,
  0x2868b1dea31d9a14da62a4d122a9ea5cd335835b176bb790105e9a3014aa42c72929ea4a7db346899a2ca6b5ce02d349c74699facfa260b6c731463b4cd621be,
  0xb4c043357b1528e4d6d6b98733358a8abd6c231c80a0e7ddac3eee763b7d047e915a4850d868e5cede1a6c55e863bf4d322b475bc862cf0131cd6c3080a553d6,
  0x4d48932463b14f70128e9294d4c5ea4b535668c94d4cd7ec54628b5809511f6b3a0e8cc04556d690a971514b80a1229715a394b5ad2bc1e2d8e29afd1098392d,
  0x13148ccd24683a32f513da6bf4a3af67d891b34a3b4f165a507b790744c98d1d232b8b9
         ]) (by decide +kernel))
        )
        (chk 0 3 0 0 0 0 0x0 (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000018000002000000000000000000000000000000, 0x8800200001fff400002000000000000000000000) :=
  (br 143
   (chk 7 4 2 2 3 12 (p512 [
  0x19dec63e4932bcb3a7c2c81ad628f6b2cca3b1651d66c93352e15e4bc0d4f29da6cb13d7c844a86f94860a3d448901485a25ac147cd059a0ef8f505ee345a73b,
  0x9d34e7ac998b27b6b5ce824154daa8506077320697598c124ca703e539559c95d4e6a3731ea9692e82e8c34d6e578976
   ]) (by decide +kernel))
   (br 89
    (chk 9 5 2 2 5 16 (p512 [
  0xca933110991a0a3f53552592425a2f519650a0a68909415eab5a5850a7a579eb050cd3f5eac920a16b057ae0c07e0a59d1764dac69e0a2d47ea9d497ad2e174f,
  0x5b659aa32475198b830e0a96cd517639694f4f7335f219ea19492bd192628bdad432ddcc67a864d549b1c8d961f2499bcaf18e8ba0ac9344415a2414c39a8a17,
  0x414cf63e0220265a4ccf7ad0c20af9326e6a4cc69620f43554f51797e9ea4854166d24668a532593858f546696d12267ed7442ee61eb011eb19a5c5d6b2f0c32,
  0x6e64bb3596484a4a43410a566b44a49ea80bf55d9d87cd747ac5cd11ee15e5a648f73359f490cd80a3355141a49f284949465a2555198be2c8b9f28aa0a484f9,
  0x4a0a162df412ce9ec2e92415a242e2ec90cf326068a9faa5051c0c652050967a65eab527a5053d1ea8aa0b83648969eb7344eae121b3e0d054b726404f50aec1,
  0xee4252c81a4b3c40a7a82a959a6145265aa0a24968c9a0cf5fa3245718d092022060a5663acf689054747ea0ac90fd31d0550592af8c901484a5d2446a0a90b4,
  0x6a82c247bb44b1a86c996905524b11eed13e47ebd63215ca32a4b93453b26acd91b3c9e95e67aae41d4344cc382907202828b94babc4f52d8093d4166a2274b4,
  0x9693545ca3849faf54c8a3a9d5d45c8ba02cd52abc216cd28e12909524262a455132127b9fb0b19ab1a584c543092127a8f553abcae9ea9d14b8494ea33460a2,
  0xb1ad6a1c1c688d665a1661a5ca194782c4c4ba0a3f4974154e334adae87e95acb2033b2027e9eb7fa08b9a2d9317283ced6b0774b8589329c8c92efd1fa80b24,
  0x304296d2c92826898f0519a6b2e6a30de31ca132461e86a4d0464a9e7632596f5192
    ]) (by decide +kernel))
    (br 126
     (chk 9 5 2 2 5 21 (p512 [
  0x3485ea57467d2d3b50457d942e483498ee5096b5796b52d46c57ccf430d9ebfa5e20b038c95d7d95740d1130428df2658a132d8f19629ea40cc71f281a659b31,
  0xb64ca3206d24e8c38ca5aa50fb3fd2e2e33e6a3ecc35045796952a6a30e9a10b57b05354050317649175059a2979313b192d6a5d346098650c0d8a2de84d350,
  0x5e2f2a69971909e3bbed5e48467b434915e4554d63c65921ed4b4bdea50cc714ba4bd50566a5c32d3b12e41abe3210957bee4229a266eafb081a798642d32b51,
  0x50c66a974964a42464c94b4954d59e40d17276a5a5e67b254a40ca944497a96c9192a5b3464cd69af50a1b1df618c51c0ca5a3301678a4c04a1a7685b1c9dbe6,
  0xd47185a4ac25f1695365f19183018b857a976118a2562b4914953e9719243016394119e1b58264c66062925cd2d0509652d054593b53b05f34314a2856aa0b34,
  0xeec190a95f645c692347331c97c645965f4b2c72d11731df64be9696e4e024653552d21678a358ca799ec1182b2a833b7cd24535150afb0a02c17d8b0a4ccb30,
  0x3e9652d961867158f0a8aa9a3154b2baa3b054d2964bca360a9a810c551b1c50c8446592314a34bd2160912a90891dd8295122a6a2a42ca729651b14c963a6a0,
  0x9a23d2f52e2e51d4b4ed8ec91f610162bec8c847dcdf6a30c142df72f22a8c99696d2e2e182b38aeda515b9bec9adac5753560a5b4b6390525ec8d2df34f18e5,
  0x4bc5093b57be4b52b2a3c0c9d850d2d3b3ed4ac711e678f931d067d8fb52e2ea31173e6969d86320b036789d9c452a0cfb25f4d1334157b0433d67c9a
     ]) (by decide +kernel))
     (br 139
      (chk 8 3 1 1 4 14 (p512 [
  0x2ac9202a5138870b23a7d865c24fb7a9692134d45616b110680c4460a027a8d366be47cc669e3d45a9ea64c2463a87151ea66c7ad2d92425015ab34d33ee5eaf,
  0x95830c14e4d39ec051544485a46f5668cd1a65ce163fcf5392268cd1df20f5a4c2d1359d471a6a3b2c969eafbb791d1416498ef50cb405ea8eb343d56a3d5012,
  0x8e84a0223aa4be52d4058a8a97319290d2ccb7a8f509385b24cb34c80a8d9a1698ec052d212f5212a1c556b2f2468e90b4f48aa075516a4552328eaac57a8969,
  0x44c7a9f3191eafbb7a3c98a2a32c1f34b7ac558e5ad0b197231967ccb59a4b4658b729c4b6969ea3c7f7ac2491880d2d0b32deacd5a8c71dc68a332d69d3ca59,
  0x5ac808c77dd8d331f689a7b931ea9690c8c99a4c96e649152ceb1ad52d8587adcd9651e463e5f640ccd1973d1f301
      ]) (by decide +kernel))
      (br 122
       (chk 9 5 2 2 4 19 (p512 [
  0xbc57d5c47a45a648d9240d6a40e92cd15f2129ea35b8b52463f95f034242be06c912381a9e97b44a4a0625d2623d9632d4b9196f4bd4b51b343ee5e57c8562a9,
  0x18c918e3c9922bd2a31546d318f51c0d215290323a9aa06c52bc4b94657a22cd48453b453228c518a352cfe97b252111e90a6468a06a75a81bd1db3b443e5032,
  0x3ed7554692a368ad4584ada58cb2d4f9445322d5413e56e5047cc8c63ad56231d3b4bc84b3da32108f404a5d259a3354b14e27a22ad4a88cd265e296572932f5,
  0xa86282a1c253b42ee22033d50d2aa4b3606116a52c48089dc0d0640d16b70cf45a9266a5c1a70948e7a63a3a2169dcf606a4a9c9d909445033349d1f73d476ce,
  0xf4aab4a492a88a649da06918d1a5add9aa322a8094ea68a399288c5562528912846d4053d2c4c728650a0258e1549204a192d58a925a6ce2c69a5bd2d51b2480,
  0x16690918e8087d4cc99819a2cd4eac41165bb44af69a0620496ab464a12819a24e94940e5ab1292809333ed9268a958e3e5030c7a59033e4d144676b1282a58c,
  0x318594191c0c4aa46d16690319a57a448a8e757a4adc31462cb6061f7092072d085c2606c925ad163971404cb0c9498c9569427d123819f3331497ca645092ed,
  0x9220a33e06c9444f94aab481882c0e128a88a932d310557c0c9ca2ac762a9c23a9d425a6d1027a96a569e9168836c24c95794f265092d248b4d230daab8fe4f5,
  0x69a9467a02cd27a6490b4047b32d23668994ac0c8a9f28194b66d2484992818c73e54932d9a2652b35109828af31d9666845592c740e
       ]) (by decide +kernel))
       (br 102
        (chk 8 5 2 2 4 16 (p512 [
  0x93466a324326127ca824056aaf14b84a467cb3e433d081c153d6596b55d1152452da2a4a8ccb20a4569652ed6c7a7903081ae51384c15236795d3e54932e5f31,
  0x6f0116f137cd0c69aba31c83982cb9692d41d137ca2a88d242be0e33ca541e5aa0a4641ca094f83a12d348df2898b14b4b548d0b25f136887cc4d1da4853e46f,
  0x458c15055a1eeceaf48e26f915e26af9859056595d4752d08b578af4ce3a91be420b61a599265b1e034f20a0b7c1cc133e5b0181a263451d41d1390896dac679,
  0x51e072d1a225ed19da662bd579a8cba692d454b5c1432eae3460b35aac1c52e6ab096590a022469ad85072b60a51d2f59da31326a91a0a20b3baba9a25f57202,
  0x1a74b5044bd4768a8267c152324667963
        ]) (by decide +kernel))
        (br 90
         (chk 7 5 2 2 4 12 (p512 [
  0x710141606a4adc53d2f525a6a0a06a396864cd69a44ca5a76699f689c15012066990382a132d9e88499e82ac44659e504d383adc4b5f74d20a9698e69a963ad1,
  0x3d32c720663aba8eaa4ae84b94651d3b7bc0c85a96c71eea596a429e880d0c8ca2a5866a90b1caec0d3d82b244d4a3a822869e89d760a405130b14791634d4ac,
  0x4752d2c4812769527283a3a53a0a42482aba8ea
         ]) (by decide +kernel))
         (br 142
          (chk 8 5 2 2 5 14 (p512 [
  0xa9449893839058cab52e29ed30a12b52d7da0f09107405099799f21518d333c80a9c3e5f68c94269ab441d0369a0290a953a2ca96bec8399e4b52152c0552d1,
  0xe52b1c4e9a6f920696a12a487ca64a563a5ea980b148390731505638c70997ccbc24d5a8294f0921703608ad14a50d074060ac120ed390853b052d4843e5396,
  0x7dcbc7b9fd3aa528653c46666b9abd4328650d4fb0a32a17d8a7a32fba58a6c66924e45889d60a736915784a72a39e949103a8c653d41e76274d34b4a4b2658a,
  0x404452e450a029d1a65ca5484a733d16250d3b41d3d828fb4aab4a7a931512153a9229f194f549408d39ef2f5c89ea0e
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 17 (p512 [
  0x992f19e39c2582d11a2ae87db4501a7b1d0382869942b12024069e9ea26d14651514328e028cc0c69a474914f2ea61a8d034160253c839f709688c789cd58b2d,
  0x2a53d7f369f62862709688d364903276aea0e53da63fbe4595f630ca36991341d5e5fcfb44da264c24608abc25f281ce58a90cf45fd2f8c9012764f52329f096,
  0x89d7444c98c25032467da8df2ad09d848c1142b7b4d3baeb447dd358b3512342ed244d6584aae53da6284f7404d39c93b8189340c45a070b11a52a7650a075d1,
  0x94f61a06c91f63e94a89855eeb093055ad182848d828a9f6f90a8d3df2818d333cc94a8c73e54631d6928e6233e269d24628e124e5617d891c06aa2ff4f3e662,
  0x1aeb258e324cf1923e67665b0450d9331819213048ca9d13286aa8fb90e3444e8e2847bc65134044be8e6d608fb90a775d68c142ba89c04ad20e2d35544d8e98,
  0xdd424e42de82a3c649ca8f4fae94328e57a76a0e755ac17c8c1093286268394b34d3b8ca022647d94ba7a1289d744ca2aad62be5211073eeaa51caaa32fb2550,
  0x4a94849a69190944cc15ac9e3eca344d09186d3459193ed3b212a1113579134991350a958ec5272a18d380883a032f33d2a5845784ec6501aea76d3212b288b1,
  0xfb19e97c653b0636796291ab42e5f618eaf4eca18c87da275da
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000000008000002000000000000000000000000000000, 0x8810200001fff400002000000000000000000000) :=
  (br 99
   (br 153
    (br 145
     (chk 6 4 2 2 1 8 0x45480d55310afb2a8c4055e6691e13eaf51d3c8ea5e9a8f257d0723d3129e2bf218ec059acb22b3b (by decide +kernel))
     (chk 9 5 3 2 5 17 (p512 [
  0xaced922830910985d1ca5a16a522a83a1258b243262a92ab29aa722bcbd32cf54e8f54663b011069094184864c856752602cd12142d097aa325051d80b456b2f,
  0xe6f6424aec556941d96565079d8a4bd458e4b69554292f583d2d3b109466fe30519b7b2da645440c04578a77b2aa0dea5a4c8b2986f0ef170b1155764a455197,
  0x95ac4959093d5f6cd10334d6266b2ebe454c932614a9abd5014f8c6fb518b8c04fb2028abd4193578aa0e7c9a335a5d3c7ca4a3e55d1f2aea2e2a3d4d5c54d11,
  0x6765753baac56cf5f25651cb3cada623a47547628772bc8b32d3b090ad5799611e52abdf298c548ac05f620caf15c69a229f8c91123a88d9c8a864a8ef97a8f5,
  0xb317d892b45314544a9a665a9660c88d352152efaf595868c04cd3e44edf298c948496b8ea2232d1d23afb23b4bccafa465119dbd44ae2284cd42c319a0a6a66,
  0x58de12e7cc5525424ff477ddbc66ad649451bd67633596c1866b2c51ceefa48451d3984a324654a5357f121a6d862b2530a90a9a4d47aa037dbfd548aa8e92a9,
  0x27cabc629f280a7c539a659ccd2f55e9d9bc46525134bd475f2689614951d80d648a93b908b4cedf247602292b3cecd337a9449515458fe334de64e76c92326,
  0x61a3bec45eaac1ab2336afbd84f09fb389f58b4c698fe41d269785a3209734e2a8ec6490a06233494948cc871613e6bb3bd67627c27d2eb39a6f512ecd6587aa,
  0xcdabca6925649214066a16223d46f511ecd406fa1f225d5280e2caadf43e501a4a949da82a8aaaafb3840c54f9404485ea80c754da188a9f280dd58310166947,
  0x32c668b3c66760fd96970df9b2ced30d64ed2e116975eccb8c8a342c4990c971ea27b2da69f19632d0142da65ad4950d3b
     ]) (by decide +kernel))
    )
    (br 63
     (br 145
      (chk 7 4 2 2 5 10 (p512 [
  0x90a6cfc0498d1df6276fb8ad7c8487b3edf233f5757c65d9b4b8087dbe4cd67c80d7e2a9f14713f9f808c7b169f29d31a5a0e28eb1454a4b24c1a7cb1abdf74f,
  0x13b3ec4cb2c730c6b3143a59637d9ec8299f51d9a41e969d8f
      ]) (by decide +kernel))
      (br 98
       (chk 8 4 2 2 4 13 (p512 [
  0x24487cc5525424910e29922b011815353eb53783ca9c4ad824892a58a7c849fa99139b890129a95f63ec29ad4609225e9014c9345e94e499e48a9f646a948e7b,
  0x6ee6a588f101a4a639327643418a111220284c148683a7d161a4bd21258a0f0523593498b114ba7c15f2415494c51119a82be48925aa49529352c542354b2d56,
  0x96414f540444e0e82c24fd2274737a2c32ccd52e0232d932bb0141e0aa3a4c4ca1252d7f44c4ca12fb7c92d3ec37d1d1222d1320684a270552e6283326848219,
  0x21280a7c9a9fac151c848b6890964045b52e0b311052d59a284fb8092d2027ead44b59a2ea7cbd2b94b44c8094ba3c140fad483a8253bec
       ]) (by decide +kernel))
       (br 138
        (chk 9 4 2 2 4 16 (p512 [
  0x993c5994b282cd7aa0e832027c95a7ea764ac9282968972943ec975261280cb450c159a142c1414f52f5fa2b2829864155d58d3c5069f4b1ea4ad17a7d0d9331,
  0xba4b5ea32c05624d5554acad82949147a1c045899aa1908f5257090a523dea4f06541c898095a9d116a59ea66a0c486ab054a8cd2129512a32acc7aa9c7d94e5,
  0xcd2845e99b2da4a4af904f7a94b15e54966f980a6a2862bca17d9a44f20f3ba4825c11c5b33494d506958539ec93276830be538f53493aad08329deaa4a84a4a,
  0xc153e0b54b6870152b34526bea78a3d2513a08c12855e2fa40c8422cd24ea948d30df682bf47da964042f52d2853580d2e9e4047aa7656ac2fb284bda18a515e,
  0x16a484c6b11347da5a54a9429741448d254a12bd212a595e525019690182943444cc8fbbd9474760288d2449c5c5aa264ec850558911404a10f641ad44254280,
  0xfb
        ]) (by decide +kernel))
        (br 83
         (chk 6 4 2 1 4 11 (p512 [
  0x520d627e90b40642c92de44d3166c978590680c14af95f80a164f935504973250b415477ed2c85839b3e9f23b0130dfa474f57c90511222e169dc847ac2592fb,
  0x25c92b3f0b16701116858809ed2
         ]) (by decide +kernel))
         (br 78
          (chk 7 4 2 2 4 13 (p512 [
  0x268859b44c18588914b5ea0af51629694a81b4602b50de808954072642e0e4b8fb1f7014ed0620285a5d861f76f14a5099b0145841e0a9511e7dc0485a24f6c9,
  0xc5f2116fb6887ca845092a7ac157a3ed4b41cbfcc52b60c2c2c59a9aa067c9a2294fd19acb14aaf7d8972827da9ef917a60c860a1954f19a7c92182af5430121,
  0x143090fa29a1289c1425e128bbec1634d2cd31849134
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 20 (p512 [
  0x6226c1334b306934516c90b3ae883d2cd190c1424305a59967b8099f07e8b8532d90541e2616f3f730b344f1f4b858835bd13099425963dc0444d07b7c2d2e93,
  0xf665a5c8590b3ed4fb987cb34c9a1e7c5290b3eee625c6f5e9ac3492d4c547af9fa3e53ea7d2c44996598cb2ccd23ee724c60ac13dc0457e569d890b2d0657e9,
  0x22ccb6688eabe977ed2c5ea629c97352d5f66a9f054f825a3c27e968e9f666c84648b6379f6fd17a0fac17ea06c30de488c6b3528b12f4c914a4796c6592afb1,
  0xcb47dcd62616264a5ca127298a8e273072cd474c4fbb9c860a484b331662cfd584fbd5d7c8bd3e961632d42c5abec335494d65a7dc4c22d6a7d8fba79ac5a86b,
  0xc66a424b4c9a3a2c2dc2c2d516fb2b88f25d8f1f90b3ed216195703a8af2d66a424cb2c324cd4aa428b0834799261916fbcf85aac4b30c637a5cd63ec2f59aa4,
  0x7f3658d0751df68b0af27ec6a3921126e67b20e57accde1fb7355c5553b7d94983896d5cc31be276f4b88983dc855e47e3e970b01c96acd969924b8b525df62c,
  0x2d47459861221fabc8f2feb7a7cf623c3ed5eb78ae239ecc3182989863d4af3f4ae3f4f58ba2c2bacc989828391a5a9f616c90becf69fb98fb2d4958d6839076,
  0xc945d4b4b4fb12d4bad695a630919a446763ecf644e96f911e226972bcf91f47d9965798d06599615bcfb3dc143f58213e33495bfb1f631
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 133
      (br 165
       (chk 7 4 2 2 4 12 (p512 [
  0x27e8fd4152d335612d298d56021f2aecc4ccb4eb2ac2abd25ea2e68aa42c9ac7414948adec68941b0a4b9f83cbc66949585f22027cbed139085260283dce5eaf,
  0x92be5212027ce64d11493e5f73b185b9a268acb4454fdb9905968d12e7059acc414ebd82a9
       ]) (by decide +kernel))
       (br 75
        (chk 8 4 2 1 5 15 (p512 [
  0xea0ea4be4838a7a0aaaf569907169b9a0f49574aec4c576aebdbe65b2f1497aa02326263d6c62c6765ccae931455ea525fac910598a0e89be4425927cc065e8f,
  0x92f5b18b1565219ddbc292b0a0f35454f540aa21827ad256a15a839ea80a436114db3a82a3cc55d82935574f51faa4a424c6bac92027a880bf4f557592b5aa85,
  0x15534d2d2ca7ca0e66d8c1ea7cbee92aacec7da5aa4cc434d2d56521a48acd85498982c6
        ]) (by decide +kernel))
        (chk 9 7 4 4 5 22 (p512 [
  0xb8398d9c14c6b3db26504f5838a0bd4cbb3c9492ceda62d483cb4b3a76d3092d3551b3915b99079dd547c8df13084cd4fdb98d348676202b4dceaf4962f372f,
  0x211fb6782cc4a3a2683c549890141c8b2cccb669318abd6aa2c33125a7aaaa3e5411417ad849ca83a751e636355cb99492436364d83838a6a82f5283730f55cf,
  0x591f2838f9bf8b9314c9346df051f6b19da3c4c6c2b2aaeaea76405614159f61445592cfb0b312d507a0a5a4847e9eab50f93d6af2da48688b341d9b054b4fd1,
  0x94a3169b7dbf9251a2fb105689bc7dc5ede59e0e565035456b64c82e2cbf97b5258b5d5637d8a4beee76f24aaf1161416490c30d9262a2ee713a3a56504fd1f7,
  0xa2e829cc4eae958c91f6958d3929ecb309934df62d90734d263ec7d95d16179d8c5c952b0b60c52f9bd165a99713a3abc7d95e4e549989015cc52a9b052c4a0,
  0x9b3cec3e4f532cfd7d87c94a710eecb2d8a4e3c391a6219dc34d3a3b3d864932fb24d731f68b0570fdf615da67b0b890d2535c180bb4c60cde13cf522edf730b,
  0x48a0dcd8f838aad053989d5d2b0909fafb0f223aba5a97dbfdcd575bcf6257732423d905484b109bec09916b5358d31a641e0a7eb449299a95c844869aa4a0ef,
  0x46fb125be8a4be4c1b785be9a7cc95499a9053e4d198d9cb2ad266531a48f54b511416a22a27b1ac504b198df6fe3e6df7331e9299acdc1c2d4b125a529f301a,
  0x278f65332c2d296ab2a0cd55d5560a2930958898b04d1908486ab6f1eb8f60f2e1ea7b0f67e9af
        ]) (by decide +kernel))
       )
      )
      (br 183
       (chk 9 4 2 2 6 17 (p512 [
  0x4d4e96dfb432a22b2a8b04c9908b2a82a6c86cf058a90323297d24bd9725e535574a0dd559a482695af992c54b292d2e6c5c64a4bd51e20d5f4702e97d0d8b3b,
  0xacaa2391faa190975464616ea48712fba4dcc22cc17a8c2d04b11fa7ac847e96a2bdf7498c84ebd4b93347db264b6728e88a5e11e4f9265996c97a2ccd7c87d9,
  0x53d5efb25a698f5ae9019ab2e72226fb10160ca3c4ccd7d9175d40e876b2064655e9094d564bdb0a66cf590dfc3ed926095f7a965546ea2837facd24a0aa2588,
  0x454809eac524acd22a5199a83be55da09754154f20aac99a84a0eae9a3417d90319aa38fbaed051720e8aa0289cd59634d5555c92a034f44c51d4f969ea2c701,
  0xe57a5f47b194151ca6a8e669ec66b1e23e8e2830197dcc1118a90d3e47a5e86cb2aabfa9e3e4648f9455076991384c04969ea829252fa2624caf55e0ec59a909,
  0x5473d92ea7a1bec9aa82a39350cda0a6b010be57d1ca09494e69eb388fa3beee64b4c5292a3c549791c2032f51d9a973ee26534cd41d0912f15c995791f0129,
  0x32c4e147ad440bd1f2d29e47ce68e2f4cd20a92a049298296c0460c9729cde4253947d1ec62862647457864c851345e0c44c3362a618bd1f471478a87cd35835,
  0x524969498ad5cac915b09079c8454f95793f4107b4f941479ae9e105c6b2ac4c5482a
       ]) (by decide +kernel))
       (br 197
        (br 163
         (chk 8 4 2 2 8 13 (p512 [
  0x325651a46af0d66fba9152bef93ec2c541699f72b04051659dadf2bddcc65c8e0a3d4f92cd2b2e669946fbc1d3c2c22037358643194969633455e9691c85972f,
  0xb12433b5aef2a4c95f35f1f623c69a32c52beaac548cbee763ecaed5459a2a7ca2725b596b32e877f21288a9a3edf23e6025ce465acb98963dbec4054665c8cd,
  0x96c051e22284cac2c3158cd2ca59ea8090137c84a59668097b424fb8a94991b36ca2968334c598fb52e2a52f266f15db5a968fa08fb4ed2d18366d24b8ad6484,
  0x34cb0d2c7c8cb8ba137348d83246a5dec9593b4acf665866c14fb246a6c24
         ]) (by decide +kernel))
         (br 193
          (chk 7 3 2 2 5 12 (p512 [
  0x1454ae414465f282c545a9a2a0897d26be26aa522a6692fc7a3e9f012829a98a9f358a0a6aa7a87015385ccbc9791f5f29e9797550ed22332fc294fa0c05fb4b,
  0x344c4647aa0a8cc56bf2b22a4553953ee6899154056b5188ad25a64052b53bec828d34652120a668c169a2e0212f474df4f45c2c4fa95a3e2a464af9a64bd9b0,
  0x414cd20af52cd4
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 19 (p512 [
  0x591540d0719152528c2849a2d34794b1827ca964954b4652b8ad3f2e1fb1512e59c0425d6b65a069da57051358a962d312f8a8a5504b127c5cc14d380d2d4e6b,
  0xfda5ad7014fa2a2271542454a764fa068317a29ea53362a294528c533572688d160d2e0259c145292d4bd4180a5c5491552b4cde1fa8ad2c8a9a26f01864b15a,
  0x22d3b92a9f6b24b43bf83262a9084fa0c9745d2c84b2c193174760282bd53b0afa9e68a6b01166fda58fd9dc94454cb45c4e5ea720a20d4b25e19b054b44b52e,
  0x4c9a08fd456d6bd8ad9dc94849575454d1fb4952e2b2baf88323ca091f4b50c82a7cb5a9691b2c26aa1c5602459967b0d358a9682cae9e24a2be8f7ac5503202,
  0x66f4bc540f701a58829fb159d9233f6863d525246aba863edf3014f89aa736b22a9096b4d54d4eca8ce6ce31546fb1613d5f69d89ac04fda593b40643492024d,
  0x927166a2cb992a8c95d5548cced2b829ecde276417026f418a7cad3b1055284ae0a3b29683b39bda612532c96830c6d31bc4145d578c94e9627b47909166528f,
  0x3c97a9ef908b4f91ecb41e8657c899bc9f34c6991ecbb5c04a588b1f23360a2e72b4ed9247578f5121254a5509923252f89871164a10a57c9749582905173415,
  0xa3af909c7dcc135d38ecde8b9960df4f5a48f46517c794949517af864c94d1474689f264cd6422cd2132517668465829f23dfa59c96d2c25d4b4f91ecb89a065,
  0x103465111a29d91166a2681c15092321c5138294b34d02f9196a58
          ]) (by decide +kernel))
         )
        )
        (br 138
         (br 157
          (chk 7 5 2 2 4 13 (p512 [
  0x795a8eaaa0e554fb4b59341e335f11955507a097b929251fa82a854f2f1195399a628c90cdcb94b2114f2b7a8f54844ad4f190c990c94929253d65eaed05fb7d,
  0xfb494aea4a9351c7d8fd538cd3d6a21f2fb41ccd3d47da0f1db3af692a7c88882a42a
          ]) (by decide +kernel))
          (br 161
           (chk 7 6 3 3 5 13 (p512 [
  0xf4246594ba0a132f4ba4c5ac7d99773a7a5e2d74f4bec3472d67d88caf49dbe838ac4951167dc5d4962827e3d412bcc915da6b3f1316a954bdfa2e6bfbedf2a7,
  0xcaf10144cba4aa9e8b7ddfd2f14da49f295895a2658abc7ccbc49517a5ad68f16b4acb12ba95a7a5f9964913282b11028994f58d8452d734f91ecb4ae324658,
  0x7e9314449a58d3c3
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 21 (p512 [
  0x1488a82f560905628f553d7f415933153895aab731f6959867ce159f0cb4aeea5cd9a28df74f29f25169bfabe988f920b319a8b12be56615515c583a7d868f6b,
  0x821928b4ad2a45d9a17469992951f29599305a78cd59d13bf9bc9aa964d47cc14d34ae9ebfabc1ae9e8395e20b35959175fd968f498b0d7d7f53c95a2662cd44,
  0x8f283932ce9e4d53114b419a657946fb26a45cd398a268b1f72b09aa973129b2baf8a0bd5112ccd2b1abab32839677355e9e6bc18f9335132fe971ea7c946d32,
  0x547306cd88f114855e415834fb36be3f4fb42455e62888c364c14a4a8e5966223d2d414c511e22cd2fa7d8c93ed315f54b7a93151e0ab1a7cac22c95d5ccb28c,
  0xc4c53df632d832bd5f5852f5ed4ba385258b0131efb11ecb53c8c204a48c14aa42f5121a3a92fd242a8935a6df48b98b610c94d50584a2252525415624463a55,
  0x388f5893152bd4554a5546025560a5cd414d47acc6fac953d2ca59352baa6aae65cbc97abd4e3ef062bc4ba96cb025c4dbdd5d4b4f95e8b4983e5f697dcd4ba3,
  0xa8a5af95253519a7ad04fa31ab3be4fd9287d4960e3262e8f498586832f262fb65e8e2bf3151c54df49794914ccb31f67478fb5292f4c5497eb1450502498fba,
  0x4c41925e9eb75a7bf6facc95f0625e8bc04aec1455d617c93506f32602a49eaf91f35d45837c062e41d6792a948c9924658241561b9bf43e4bd3d519a7905b38,
  0x5726a26b41546c2bea9ca0aa27ab322bd3c619f2c48336a35f2d6c3471f24d59b2f2bed5e9e55c3e4cda79617ea0e4c54a586921f2892b572bd20eb9a62a0bd4,
  0x1412829aa7c66a3c269815d5fa
           ]) (by decide +kernel))
          )
         )
         (br 163
          (chk 8 5 2 2 5 13 (p512 [
  0xb23224a65c155e49482c658b3bbf880a9247d8cb148c7da46a1b2caf19628df6699175898545f2659dac6096bb291158cae9e15d486c705203132627cd2e5f61,
  0x49fa484cb44d632f24a48d96a588cad6f932c9dc8c60aca3356b345632b26a65a9234c2ba2ccd6294658beebe116478c56595f7326a7d8fb629623d5012bd976,
  0x29cd182ac65652c6b10182a96a7232849fa9aa3df75f19a3ed197e8fb7c8fb2d647a8c988c9294f996a4acd808b5c2517464f9146af58d3c6699692a6a96af68,
  0x4062e7ca13731971318a4c59681a460de65cc6d648676304a50c9
          ]) (by decide +kernel))
          (chk 9 4 2 1 5 16 (p512 [
  0x9a7ea634b19a7e88eb357afb479173f54f9788292e838b53f5195ed2c98a0a9abed3f831a611e97414d3658b99418cd7df62cc7ea0b2f1673522731a5a9cd701,
  0xa724c60decc58ba262cd434b6c298bf69627c7ea821bc9f13ea7b360a29468a827ea7d2f4b5ac54b4c3460a255a68f14b14afb14a304714644345d3cde1bc839,
  0x4f98ea332d69943345170c98ba4a8392f4c6be6f22e929a266a7c9a8c94965eafabe429312e91a624d52f49497897dcd7af534642a716960b0a9692618259996,
  0x551beac21fa89b597b918505fa90a6aaf1128ca3ec65047cc747cc9686a77d8b5315975958150c90cd4324f226bd45752d50e3a8b8f95f4a920e51a0b354c452,
  0x192a6a89a0a4bc90a5d0534dea7ea9d960aac934cafa0a53c8ed7d9b41cde4f9a69308f6993ea71a6418d347858b4d4ecbb594f50498bf462a627ccd4ba89ad2,
  0x523a34c999a89f35e0c8ca26a1a9df650cab8da88a47619dbe4464c9414974989753853bf5051317ea5b57898a10fa972260a68b4b906829a69f53c41a3c9793,
  0x1868c8c935a5113d4bdb0c2429d6b4ee0648d4dae92f9a866b2c98a9c4ee3283a623464b8f2ba9a99b9fcc89dabb1942449a22aeb36fb0506f8288bb4d05a58f,
  0xbd18251a5b0345ccd41c5399b1119acb9264d6629
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 183
    (br 125
     (br 144
      (chk 8 5 2 2 6 17 (p512 [
  0xf95e286aad04a54ee66196c19e909a8af5ea304a3324a56884947f24c4f5ba5e8b09332c4f1ed63b3abc22c93afac71706f27a5c4a93313d3b3f90197a8d9a9d,
  0x244f9555851350e2a85a0227c959ebf582133279334055f6710560a2c3e5015eb0265a7e1232f414ecfd2947e81266594e9faad053bbe94b332aa529fb3d544a,
  0x7a29a83abe12c9182858c92c612d116e305431163d9d43e516932c445c5d5e45499c0480cbd46404b112658abd2ecd1638a849abd7a295522051357ca51553fb,
  0x11350e2a42c82ced332929912653a944ee2a80d0dfac11
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 17 (p512 [
  0x341464a59ea724e5192338fa6bf4a7b468084ccb4bd7eb4427af9555828cbd45799616e8b4888b3f89ebe50151b353a14afd21680cbc7cd04aaa92c0c557317,
  0xf8b112f4255e66bf416315475a6226c134d8a15e51a27156689d97a8ea871552be47eb45734910ba6a2a17a96be4494da488a55198a3253950602d30954be822,
  0x499fa52a7d4f21634d7a7e93350e76b9b3b4439a32648b16884068715574c93d4a719a64be48ea16d14583e6e668cf50119a34613332174fbd8d33f45a9fad14,
  0xa874166ae482a1214656a2d0930ca7a129ea269f4e8cd29aa8c75095c90b1f30111942da625b014bd3d3d5094f8cdbda74fd26623ad35ea76b9ae89334cc3109,
  0x6a1a170104f57c4c22d675b90164a559a9d0a3a2d672be4a424c131f2f50c60cee9a4245192a27caf53d8284c5525a08b150d13276a1c76a250c99a871d4ec48,
  0x8a8c8c9194957a910c15191d4965e495019e96758ccda61ec49b145fdeab094e9e8bd89b061227b7b4cc97a66a6a9e23d16d30a7b089357c259253d430b725d1,
  0x5ec255e6987f4ccaf5ba2c5e88b24d9b7b22a54a029f29e24e6659cafded334888991a6924ca151852942c114a3cb144a9424f58a5b0f26094a5
      ]) (by decide +kernel))
     )
     (br 157
      (br 143
       (chk 8 5 3 2 4 14 (p512 [
  0x5121a0a4acd82901698305fa24292a6a6f1f59b05598f5192f9202a082f566649261ecb34f947057cd66f614b2128c999337cbf4d38c851c64c934c69c2da29d,
  0xc290d354382a338f2c6418b61328929c9e3f49f2c44f60a5496a6b32d0b4b864b348ca824860a831194153e9751acc3d4528b65052651be43f582202c52f5ef3,
  0x86305419e9430510113d8257c644f60a8ca8c1ec23b98cb8a8a30f6659464f60dec6989f42c7ca
       ]) (by decide +kernel))
       (chk 9 5 3 2 6 17 (p512 [
  0x4eb5acd5e2a2f9525a659cf92c505818b35cd4719648b340422b052e6d33357a45582f9060c65257cb144f51949503335f2c915d4f6023e64a4f5018eb4682b9,
  0x5a64b4d24b5d82e1e8615e9ea73432423f5a319b993d55ca38c2cf6d6c3c642932545a06d323373af87ea433d20242d4750d4d4460a5250328d2fafc941ecf91,
  0x13e6b5acd37cb044186b7c8fda48a3b058f53481a37160de69a9c8d535332d6cec52066988b0971bdfa45d9d4e40ca9469032068b60b46322fa8cc147c9621fa,
  0x63282bf480a2acd03b829fac913eab9257e9012559a495eef9232d12a27aa4a80c0e869d22a455019296b2d23dcf93169a9e97fa3c960aa48af40cd310399ad6,
  0xec90b329c214b353a5c4cf0ea3abea37e9a623c2d92efd34c55ece90a7e02d18c890c5468abb011a27e95961682504b519280abe9ea8efd908d1406cf19b9830,
  0x35062f4c1b39254146298259e0283116d3c5c0c5092e5957d455ea3d44bafe80a7ab0bf43e666c3a9583211827ca063f4d329ab0c0f162a50529b0314ef9406c,
  0x55217a896a0b3d282699f254bd44e49eb4df2c5242cd0b5969a65063a90b447c99e5854157e4225b47574ad8ab264a2ae9718a5fd2e51bf4519820f2c529b4c5,
  0x7f5cda696c74505a62bc5352daea72d392c2caf9a67e880c0cf93f420e0669a8d8a0a37ebe593191336095e1f5a66695f5f66a2d469c163a9095116ad328269c,
  0xa39eb4d33cf957c4f8f540682afd24a0a5ab9d0c4b9013e4fd8287ca23695047b1f288a83
       ]) (by decide +kernel))
      )
      (br 181
       (chk 9 6 3 3 5 17 (p512 [
  0x18a67ba753e28e4cd41bfc942bdf2405553d66a9c8af5c845c151f4f11f078590753cc12ba80a333d51c808bf1717a406be8b92e83a9f3526a53c4f4ea7d96d3,
  0x1d721f25cabd1e3e5412b51f10764d548fbd6161fcc312ccf2264f27d96970d625f1630c5baff0362c5316d1e2ae454b9619266b2064184e83a3c53a791514c8,
  0x7185a3c4eaa26ab91fc47d259ad8d074cefe0f74cdf24ce069d2e481a0c5796c8f93e67b2e8787083bf94e83896a7e26192539eeaf27c7b8f77cc644ccf737c,
  0x5556485eb2cc35560b355ce6c998839aa163dc82a166f20d33c58595668ba33474b6264cc82ab27b95999ac7415460e5354745c37c1499a6a85c7c33482cd53b,
  0xa8289f66a0c41a0a7bd7c5a8d641c1d1664ccf2ae20f5f9aa9e27e2e83658829f2bdaba40e2e2bf1765cf4b8a02aaa4abfa9e5c60e40e1641d974121222c83d0,
  0xd11f415cc1c3f95e4f8b619b4151d335c91e24c5b23cb91065c91ec327e6a20666ac62ecb19227c8f618c913e8bd3c4fd5d06142cd16a6b3dc08181b05461bd2,
  0x20caf20a669ee4a90341a748aa024d462c0e7a13f256693d7bae4969112bb3d465f21fd9361c4cd5986103aaa275724c66a0d3a2073
       ]) (by decide +kernel))
       (br 189
        (chk 9 6 3 3 4 14 (p512 [
  0xb917a0abf3341890a06b5272a08b5284a564c04afa8e5ab348e1fa80b24f53344f9013f5927a99b210fd6499a828b530d413266a30d3327e92b90f627a3d2ecb,
  0x5e4f96945ae4af89d7a9038ca3ee615ec94b50530cd78cd908af5c902b329e3fa5a9f0957e9eb17169a091ea69215ce2e45c85ebe9e33c9f2deae1ef73a3c0c8,
  0xa091526aa0b24a0c16aab9cd9412baa6a835720f3329a47e82999414ceaab92668f293474bc2c3dc6299b3d13e459ee66ae4a699e8f898af206899fc8b11a9f1,
  0xd079c880d05555cd5c8f1a34068220305326724154147d075cd3c4069e47a9347b991f5544ce4a89d3480a3e7aa0a2aac9107059aa674f29ab98f91f31f5cd01,
  0xacd29ebe8f1ea35e2e55e8357e122e440572c93049d66ccc80a3e7a915554c36487ac25014e60a186a09eb5524ccf9990116657ae4aa93acf69cb7ab94920244,
  0x13d2d4a92024e60acd2122f2b9cf501344cd82b0464bdc689924f5151f29760901203053259a25b4d7ba7457480ab
        ]) (by decide +kernel))
        (br 133
         (chk 9 5 2 2 5 19 (p512 [
  0xcea0a55ea9d69ccc64a6a4cd411a75583880aab054b626306b9ac69f8f933504af52451e6b1319290a93551414fc7d721727acbc52602b98f98394789a2d1e97,
  0xdca4a9e979ee8b8388aa0b4789a3c83a923d5071037e9a2b494a80a0e7ad55922ba9795b6722d5919a97892d254f556ce8bae45964a47602a0aaa554b4a82cd2,
  0xb9c7e8232682b3d1520a5994a4554d9285b22e268fa3437a2aa6a3e73aaae47a8f58a99e808f727267c7aad682b48b780b4f062c44a9a258d3d2fb98914d52f3,
  0x4e525173a3cd60a96c4c92a0249492a1283d3d570f969cbd01107a7a42a6ce4b9889dcd1681d1e0a25f07334689513060ef94246696622e0f011a29caae53d07,
  0x9573e507a08d32c755496722d355a38818a55bb068b18234d41b9a7cb4a0e81abe9f012829ca0e13f01a794f206698b368b0341c18931f29f34c69ce6c71f116,
  0x1032c2f9344416fe65cd43e60b3907c993414e69e59c7c992aa8af15e6fa0a8e9ca5b871ea7cb4ec72512664d6629f7f1f28a99b6345c1c41cf935
         ]) (by decide +kernel))
         (chk 9 6 3 3 4 16 (p512 [
  0xab2682254495630110958a42f5334c9a0e504fd3d5923d427d3b218ca0f0e33449a0266a2c609729f4b89f536be4949e9729ac04f52d28c972425019aa3da733,
  0x732112f7aa03491ea334f5173498a88cae45060a9db496c51d038091ee613c59a12b927c505ea6491f6684660a7eb248fa82cd5cc852f432027e9862bc8f2027,
  0x8ab4d5f26a27a5ec61ec4f0a99a93e5b45e268f11f909ee1ec5cacc3dc0e8e4651f2067ed1f1e3dc81a427a9fb4712151e338f418a3a8319424325168192f505,
  0xd8b013044950747e425ab36c612ec9414324cf27e0266dce2619ab318a9f1cc8ca0c8cace59a5dfab907ab3e322064fc149aa827ad9d7f22a8cdcc7aa0a26abd,
  0xe5b97ab5698b51056488cbd5827b91f66c852e15ec927c8cb15fb63066a128b59c4f9a88b19321c5c4c2830334d15b9c5c4f602828585ef2140c9ea069a8af40,
  0x17ccf16683abc67a7c314cd4870a5b20ed3081adcaf6487f4b59a242cf465157a8a694
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 92
     (br 143
      (chk 9 4 2 2 4 20 (p512 [
  0xf15e4f866c84b5419a70519282921324fa5abf423282b3d07818fd4fa5d9615ef9404a717afd27c2d4a77ea82415a6973d84153e5ab1e23264bf4f669ced478b,
  0x6df413da60cf27cf78299a9705bb469a8ab4c21a667bcecd65c5252c28326aa6aaf214044859a5849160492c860a88903808994056b418589aabc6696e5798c9,
  0x8a8959f26f7eabc9da8c51aa47e92b4060aa0ad58a48490a550320618a7785a2a9dc05a612b9aa2a8089da16fdaa9013e6bec9242d326a485015a9073e533056,
  0x414548f69795a16a0849b2c277054cc85265fa9e84f4cc9920b039a880bf539929334954f3dccb8aabc3d8579ee831bd663dd035390b4bad4598f6a36489f272,
  0x4d3958fd414a88f77e90564caed64ac51cccd350677190952cc20a835992ec9314cd65901414b2c848cd267628cd36888cd351513261a3a3453ea099b0595ad4,
  0x1d3676415934ed1580b4c3e4972cc47492c128e0a19af940cd34c6ba9c9015ae2b412821336096efd32586325324154d1eec5061a666f25dfa3194af915e4bb2,
  0x89a56690750d4d7bcec7cae6aa8aaa35662168195883c84b18189dd5495e1c975cc99a7692d7d9a287a709d65d7dee2be01ced46c912ba390b3272b988bd888b,
  0xfd65d1c1f2cd30e4aebefd4566255c9140480abca3146889f2cd9ad3c51cd17e9ee196b5e1ec625735aed34abad68092b8894755ccb90d0c57a9a8ea4a576428,
  0x5ac60a4ab5ac6fd57416b539a3032ce1625caf3345b19a7d5665655c
      ]) (by decide +kernel))
      (br 61
       (br 126
        (chk 8 5 3 3 5 16 (p512 [
  0xe08329e6d8a92eaf5e86b32d2a62c732c25294f526172b23284a02c54fbeca387e598a722cfb2655e404f9314599f38b0b641932af2f8c560c7d99a62a4d3ea3,
  0x1e2c27c631098296b1967a5619e4ea2e2a20a8ab24c12d54e17ac947464cd60208164a9cb511680b351e4145d2d498a325096a4ab0495a16bd39a5c499964bd4,
  0x3264c7319e85a7af920aafda48ca274d08923d5e50b35921666f23c9f29c325664193eaf1660b6cf27d07030b664a06474cba59cd6b610a742d13bd885be49f2,
  0x2261e51353a4aaf334b53783b41c548ca066299a2869dc853564c046695f578af4191533caf4784fa06c52ca57b04e611562c1513057c554782915508af41b06,
  0x50d3b2432552d1315eb9b0e494c944e96334b5326ab0b19a399257ca2298a3246531
        ]) (by decide +kernel))
        (br 197
         (chk 8 5 2 2 5 16 (p512 [
  0x2a7a51b151d7c94733caacad0113323216fb668125f29094f052d62a11651be54ac118318c51e0a7732e31be55e0ee7cabc8b379014244590142ed2912d51ed3,
  0x3c84941425232d55e65c542d6f633f270b116848c67da16505233edf3014b87c8e231b249914b13c3fa39272f1667c83f9797c9d9269f51b340cf9ec4d813ec8,
  0x132f60a18e024846d7c92141c2d4c51d8ee4fd2c09b2621c2cde2425ad1e4624c2b7d89f20a579092750564c54318af7c93f012424896acf4594727c414f995b,
  0x48a42bd2cc6290527436af4a3aaeaeb1626244934788b31be45993e90c044ad2142c90c0592b52425a93e2cd
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 18 (p512 [
  0xa8a314e6798df23c9cd8212b0324259606698af2cc92c0e02c924240ca18492b62864af70332e02cd084a02cf66c54809a6849052eb0166884c0d2b62c456b61,
  0x3cabcde3e51522b354e69f016992f41428ca18aa942be2a67c4c6798c4c8638492389a567db3433d9a818f9629059a89128caf33cc38a94b0118a619156795c9,
  0x40c9147c059a40cb12722bd9b0b4f442d7a23d9a334b142d3da8be423df28199623ca6abc9785c244590b3ed7a2bd21284b166c54b49031228f1e4635783b1dc,
  0x99e314da27d228f30e3e51e90857af4a37d90917afb91c5482a4648c5f33cae2452347c444848b244a382851a0d23649217d87cbec40e4ac9162a32b969504fb,
  0xd2313a92b24c57ca022027ccec7ca3c599972319297818579474b1213155e51a0c82a1220d4b3e616c911662bed232ca819f68ea8262a4633c919f7137c95c58,
  0xb6993506d28d8a56a0a33cc6f9609cc648a724df25a8cb1097c9b442c6b5ea44b5698af20a69be4b581836be46593e6b1092d52e81b3c4fa4d9a8f0635e9663e,
  0xe43f13c7c9825f519354645f14eaf8190110157a5ebd1514570231a16f91f3036995c18df2aa9218089ab25238190324232607014556a06f45d2d0360c4b95f0,
  0x6f578c50f9579830919298b3516cf166314fb6089ac056a2ccb548cfb2f4334c190c04b29f650a4648d9a608c527a91b3597604c12849a22cc6f957890c0431b,
  0x8dac54adf20fb34d26a340e026b29e3ed874f87769a06414419a67da4c80b2246a755f0b1f222c7ca02af18ab584a06a70ceaf882c0c6713d1920a8099366982,
  0xf928ccd1f35115e17c6f69881b16124f54f40d1d66c0428df228cfb668a3698bd19a9f53d5f1513e28c7d
         ]) (by decide +kernel))
        )
       )
       (br 81
        (chk 9 5 2 2 4 15 (p512 [
  0xa92e82c0c90c5499a022790525d224d62afd20e53523c7bdd3e19afb19a7be2c4862a41dee454f753c143ddf26893366c043ef1e3ecc55299249549bebf65f3b,
  0x7c2dd06c39a77f08895e838ca7ca79014fbef176b05720c765987c96e3b2ccb60be8b3e5f63ec931267bb443e5a620ad3bfa94bf95e7b9f6b14785accc932025,
  0xb50bec98187d8f950dcc64c0c4fc462e30d1129450bed030c18c9f69f52cc389f14f2522f19af88ad7df6a5abc9aa228ba0659a974fb090323cd3083578d347d,
  0x93ef906999af90fd924fcd46051953e024d62a3e4fd26b15b0c5d5efb0abcf533af9515cefe57c28532af1115aa7c3ed3ea9192a793eb39a8a7285411ef05334,
  0x88cbe4d114aa9c583b1a25f1fa7c98a9f0654fd3c6993e8f03929cc57e9a21a68f27df3494988b9523f5053e4bf2f0f964a3d42455011329527cafa9622d1e5b,
  0x4ccd479a6af7c90153c2132f909f227c69a2c5baba4c1f91ea107e4993e53abe0a4cd735244998a99a937d0be4787e5296e4fa0c2d8a7a4942977ed2c4cd8a53,
  0x158324d3e4709389a0e2d53e41e5e27d17478b11928b19361688d107e2d66a8bcbc9f0b68e8c59aa2eaf8092f1194fa5c2ba0c6194924e5e4fa2c47a465b1262,
  0x27c5f60cf74ccc3ae607647d7d5789a677d1024c8be233334f96e82a0c3187ba047ba655e5cc41cccbe3
        ]) (by decide +kernel))
        (br 90
         (chk 9 4 2 1 4 18 (p512 [
  0x793264c6432ca750d9e53d4359c9447b0e0611914257c8489cd582fd24292a024850640566cd1ee85b44314a7959ee3dd159dc444ad82928b320d2366c0d3f05,
  0x7257d9267cacd14a86794b6109d454897e8fa4555a0df2f30d0b598c325d014ab244be76b0a22d10c94b9424cb364222cb31ee2d8679ef614b98c4f539584c56,
  0x3153222d4aa10d12cc5b678de2853e32c37a2cb327d2e7bcee96fd165574c364899608a12b280b24c19a852a9c8ca833b0a533d4f110a533e2361688c9222b0a,
  0x1064494e37acc3ed1681b054a0a55095ec13443de3a888a5316c3193353e204a92cc5f18664a3c649662f91ea514e5985765aae324b8d5525316fa850c130e3a,
  0x4379a29d20659885acc631ccd1378d140c3f18c32d12afdf56140a5d921664bb24c108f649827dd8586324a106364a5cfb19e4cdf77d4c86942cc311253c5d03,
  0x51bc81a3c81b24b325cc16189511e8bb14c14c9213dd613251552857c2491c0c85c5c9188b8bb352119ad14fc048e845b3c8908d11e44c2d06959177da9c8aab,
  0x15257b3c33c8f57a644ad9e64a5ca594b1b497419669f23a888b36493ed10c5539423451a2330388902206c59a847abd031a2458de9d06767a544862a976493
         ]) (by decide +kernel))
         (br 125
          (chk 9 4 2 1 4 16 (p512 [
  0xaa6b01b0837a5eaf25ec12164cd4742c85a64b1978afbfb34d129268a7f162342456162e422570bc788caab8b3465ec123ccd22a84a024c89092a9f60abdfa97,
  0x9869c6549608630de1bd1631a56bd23a996688aa0ad31654ecaf90b05352fe176163581f23d3a25f0b4c857c148f58b3442666d11a24bcaf27e0a5284f95ef98,
  0x3e52f52e6685abc80a12535414bdf2a718268a7e4220282d554926a2a6324ee43152422cab5abe1651d39629153054e22a9ac15474ed3427d82a57ee2c5fd2f6,
  0x99b0b13569a1260a4b012929a9054af1a24d9a39983154883e55f671671a6b17ca034f15a60cbca399645547a494f32eaf7c8d180b36660c1113669831541d26,
  0x6a24c19998a2f44860ac14ed34859a2608c139cc4405310ad4fc8582a57ed848598251d9a8a8609a6f919a68a02b9c2c5390685e0ed219a69d1c698a6418e660,
  0xd46d5ec45ccdf21f2938290b455133e642af2ce1bd3b45860a4c3e4a95b91e8b578af65c059a15f213151910b90890c54c52669da0ab730e3ac108b448cd8a86,
  0x9795ebd90be49a85f2bc8f7cc05a64749086d4cd429d90557be58241447a024863a5891d61b4d356884ec550b0be934ec4ea169d9268b26a90b2c2671d506564,
  0x9f12689609592ff4353d3522a4aa424c90b82b0460a2a8cd355e4546594382a92a6b048ab2482cc4e6fd036da5214cdf280845c845895e1ac57ac484c14a9b48,
  0xdcc8098a82d95497cb044860262955998c54c8c55887ca02af182849f35f22e7ca3e2a42cc54544bd7acb9a8bd0afcb88baac8485a460acd12a22ab766a9a09e,
  0x1072b64a31692f918b0118a48a2a25682af4c52429ac5447b02a4ccc2c58a5ed45f25548bc648f1517ca2a99d3c325f28980b4c8e84594157
          ]) (by decide +kernel))
          (br 75
           (br 53
            (chk 8 4 2 2 5 15 (p512 [
  0xac834753e1968b5293b978a54cb060afd0995fcde95915131a5afa7ba56c596285a7c2969f20c8b84b3c3453e67c04489fa8f8289f202cbb2c3e99659cee46cd,
  0x69f828a533c8ca7e3ac12122b521608d34ec8299f2b8e92b9a90540c80afed3202a9242f7c5b444e8909f2cf2025fd1d44666849329f212becbd82215a211a4,
  0x2352325627459234de49b4c0ced38aa06a90a55853e6792123453b3ca52824248349a
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 17 (p512 [
  0xde6587c7367b254114ed31921cece20af93360e51cbd87e264150980cbc678d32bd928fb0867bf459a02cd19a8ad049aa0e59d4741f1e4ad9e80c14c1b4f170b,
  0x9856a564acad82b3c3e59a7b88b699fa59d0782cbc3e324c119e64c04b3b3f2b1f307398cf0d32be5e6199ec9478af256898af33d1341df280b0407e12cd0458,
  0x2c6be17af93453e73b087ba2b0915e3f449a9d098ad7c84a064253923a7cc860a1f30520a7cc7632cf19e2f8829f2cf4ce329fc5cac80a0e6192f69a0a187058,
  0xdfac919e69996cd4790534c7c92a65b04307154d55ec9398378a6cf19ea71f2669a71515e67b2c1bc66952cf3f4af458cf659868f0fd3261229c4157b1516ccb,
  0x4a93989f1eec32329320666b2c82a2d3b0cb40c7e19e8b318de8f0d14f8af659cec25b15e6788c8f964b3c578be59882b053e65c5467a9d1616c9ea6a2460a50,
  0x380884a67153dc4fc059a2cd2140c30d094cd3e40a228e91b19081a355ec92f498b35facb09f32d9a5493b8c84fc24c389829b3c318f98ca0c66b2d1e15ea5b2,
  0x6266bdcab9fa8996bb0d1e2a34c4f8d33dda261c86021f2bd14b49a772f23d4e5ac81a0c88a43432430114340cd17ea431967c142bb21979860af34d17212cd0,
  0x809ee8ad7d2f578c34ec4c608af5550ab080db04f73254a10af93463a1fa13d82f91ee84b262b190c630e6630d3b978ded313a9094b98a0e0f319504cd4247ca,
  0x14b84b3442a6a4f5152259a30d3b0125e51c
            ]) (by decide +kernel))
           )
           (br 145
            (chk 7 3 1 1 4 12 (p512 [
  0xd599ac6989aabd0318ba394f22f152073d99b344555ec98088ac2457a660acb1034d50526b7d2d996415155ccbfccd419e8f7a182dc0cd31a741414d18ca0f3b,
  0xb70f78487ca0309344a9b0a7c3b13e15cc957acc538d38b8ee4f8b
            ]) (by decide +kernel))
            (br 197
             (br 105
              (chk 8 5 3 3 5 12 (p512 [
  0xc5453e170701be56731dbe55e16ef94042ddf29147e3c3ba9e5785791f016587359ca79af0632c57ccc32e9e99c1ed614e8b116b593c5a6aaaba4a8cd9e777f,
  0x8b47adcaf51df280ccc32e0e414cd7c82a52657a9ccb908629ef0945d0116214e8bc19ee6d06b2bd4e65c86d229ca6abd07abd7c1ac8b09135a762fa9cde2428,
  0x2bc2bdf280cf440e0e19b65575f220707292c10c18299af9b4a444ad4e458cb42d5f5724a839a20
              ]) (by decide +kernel))
              (br 165
               (chk 8 9 8 5 4 13 (p512 [
  0x913ef7065cf632649cebe4d53d4647bb269e126a3c650132422e8d8c9ae5e0d6658a5a6b0431e9f24c865b966a919a65b24668c1284bd3453b32e3289c1506fd,
  0xf94059a344cd2bd3e8b22a734888094a68b04c90cf4bc92a56afaa9a2cd908d14ac9db1a669adef0519664832d83193251618254c64c9398cf09db3ca160c64c,
  0x32e5285093abd2d2999adeef90bd7bb44205f23984f1e44062af7344899334861223602cd458f765b24848e6809a2256f95799a4243e4455f2c1848
               ]) (by decide +kernel))
               (chk 9 5 2 2 6 17 (p512 [
  0x882bccd9eaaa4262b5d20eaacd6ae12a66a26f94749f7edad1620a9aabc9cbdc334f792a833b0e63266a66a076b20a2cd9251cf76691d961f23e58254c26575f,
  0xc99ea2aa73dc9e9559293d15551d9b253dd921e4a91fa82b463240cc129e825455783cecc19ee44d9220309334a91f2f722acd83594f415360a5090344d93694,
  0x9098aa2e3233d1522a84a06831beaaaf20245490a2b014eeaa83a56cd6488b5eccb1158ca0ebd90385996912161098c99291485172fa0dcc599ee0de66cf5150,
  0xe267ba0ef651c4d516913f45e6f72fd5a0645c2a5ee9095d8a89edad3b35be4b58f74853d65a76fd20640cfd41516d18c88b2328326a55e5690a0e808831f223,
  0xc6794353e0af7c388b4ac40516cd3dc3c9ee22af995a7719cd9bc609474bd4f29f690e357489fa2ba65c05079090b29f0744c5795751d4f2dccf459666f11659,
  0xbaf117bd890bf596182cf2c676162cb44c89c2c89a169db348abdd93870cd579ee55d132c292a9e91828cf19e53d92cd19a9594753e16af25612b49b0305609c,
  0xa1aed68b2428ab2d822666b26721549ef19045ceeaea7ad61023cabcf7648a73dcb59ce0b0144c55d4f7ea0615f0b6692f53d03a097b4ec97a170140c45c4e0,
  0x20acd2a413e3ca422fb3d162
               ]) (by decide +kernel))
              )
             )
             (br 176
              (br 138
               (chk 8 3 2 2 4 14 (p512 [
  0x595ea7a97331f32180b4c829214154d275fa22ca7cada62052125650a9424ca14592135a66f96092b1a67e93a578d315f8d0851e5b982f90764faf660c058b19,
  0x99b21121131ab95e90bf4cb1f2c5608aba2c98d059b352ca082bd606d2908a71bcaf16257ca48db4f4ccf7b4a42bd3065613323e57094842dd1e45be59a5046,
  0x2f4a11faaf05babc04af8c15654d27aaf7c845cc4f9668af88cac57832d86aebf5016
               ]) (by decide +kernel))
               (br 140
                (chk 7 3 2 1 4 12 (p512 [
  0x28484eb2451d93394260a12f4ed52f98eb4c55490aba9d1f280a360a3f47eb147eaaa97a763a474b2be55a2433333d01196f725ed3528f733c6794b7bbe69ac1,
  0xd206909f28490318a84c04f7206f99289d3e63a40d3b484928c524b2b45a76f928641abf4d0f75ea02b37eabc40cf79294a1f2fd1037ba5e8362aa4242bd7ca2,
  0x49498be4a1c847ca4a7ecac6598a5ed343e58b1
                ]) (by decide +kernel))
                (chk 9 7 4 4 5 19 (p512 [
  0xa648c2d9a9cc15333243258a3e49182a9b0920b1d13b7c9229c8cb5cd3b225a64959301b485e98313202d140c57e0e32e62d314966b2482883c2da666cd6af41,
  0x3c5f0bd1a27ca3e122f6421be2f5f0bd32e16a58a732e128b9f32f9889141451df283abe22d30acb3460ce488d760a8499225664a0f09404325f335476662060,
  0xa5958afa0a8b4ac82afeafa12b732c65cbc39a5665a12af8393b24266cf54f20a335059ea6707276a7b04829055ae0e67d21c2cd60215309169828de9a9f2abd,
  0x26f4c507b28cd5547980c858305242284a72bc9795f2125e7b90962aa5f2544f7133afcf45495e82c9457c8466cd43b9262fb0457d4f7cd349085e9266f23df2,
  0x35652331405390cf13e6f49a8607e9bca195a069325e6750e62a6a7309202278fd4d5014e55f130fd3dcde83a031d0cd2551220d5f3353a42ccf52e563de0e21,
  0x593d4d5f283abeae20e95b2459c67a96accad92a1a0eaf14740e62a18a3b3caaac433c7e9d9292baeb342953a0fb252759a48c0480a06d19097341c819965950,
  0x1615ef9536cb471422855e68cf5fa162619fac90c545a96cd256989fa4c59b0320e42e6288a033509f98966a6a6ad1488a3b3d1d4e53508b67a1703052c3ecd9,
  0xb4a0f01928f94ac9d42e6acd0817c9a217b31475013e498cd59a3de72426060b74f9428b135a7a7689abc9891d4ee56225a2f717f9d913a1d9492a9a898cd2be,
  0x406befd27658a5e2268b7c8fd598fda6a6a19e90989a6bf503aa87cc9696af242484a3cae12809132b4a17e895d95032d2fd444
                ]) (by decide +kernel))
               )
              )
              (chk 9 6 3 3 5 18 (p512 [
  0xbd81a693d3154f9abe5825544566a97d2c3de634d11517a7ba2afd45ad227d932cc7d2cb5f2ae48b4c989eeb2d2e568393180d3c8992180aab5d26248a659b05,
  0x4b64c8452d097ca0262890b250144a44aa87cac67a484f980d5da629e4ed313787bd0d3b0cb98d2e42819754566afd23aac915488aca2e86212bccf65e42489c,
  0x90c24f721224b094e5019acbcb111264a969ab1442ca18492129aa5c24fd978fd3166af9173648f742d352ccf94f507035789ecc509212f94045548ad3485a5f,
  0xc852b19e80a16314f94adee22aa6d55193e642405134ed5542e5eaf52c9590b33eaa80b3592fd1255e8fd508b98decf2cb4f958c9818a6a6280b26424844566a,
  0x19090944657150cf9884ca0c9d9e8af2cd31525f33564b348ba061167ba9511265825adf245452aaa89b051a274445ee2753b97b1465a769788b37b054214d8c,
  0x1cc4af15f2b11e4255ef9182aaa2e9cc045fd5557c867a3e4bd9a90b504f92424adf2b72563c9424eac62a595170a0cac97d951742aab0940422e028590b8b91,
  0x152b67a9aa0692860b14a7c55a70b135a7cae8230c56902455eeaf1255ba2e536be9790b2055e314c33066a2dc8f4bcaf8eb4e96f920231501838c5405f240c8,
  0x2a52123def19bd854c0d1517a175652bc60a9ebe455513de9ed316290890b4d03579eec99594f24a8acf52f5248acd61634caf1831312292a66f714f7b9837b1,
  0x11d2c51720e8a8de8b8be57962d32229e94f23c8a962af928d340e6ac902f51f4f5fc8aa55a66493350ca1b034d7b884abcc18988abdc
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
     (br 71
      (br 105
       (chk 9 5 2 2 5 18 (p512 [
  0xac0cc94ae325fc3d59a829019ab2c99a8e7bcec8294f2b88ad4459f61f6af2a5f222cfb9a87b98c3f528831523456a8b3ed3e29d05404fb14af90c97dcd586a3,
  0x96bd27665b1488b343457a6299a61c1c2a57a66a5d23012124491d4148eced4b0f69f109819a2a5bd646528404a15ea0a9ab34f58a98340cf72075f4bcaf8387,
  0xcc2bca73467a2f4af25ac99d8bd06d2259aa91a29d1f65eabcb62bc92adc5395eaf8ec63196539075ba2c6592a7be8c6897a668cb919491e4954d62a9f9989d9,
  0x986c5095334f519ac5a7d244ad6e081a4a4c895e8bd30d8b094c62a59ca59ea7dd3c61a5f9f257158385795d4565ef9324f78c8cb1ea7c95a57b148ca62f788c,
  0x2769a94f9caa23e44bc957c9a2a927b397aa3a17af910b18b857c92553692f52964bda267e565fe92a6cf40aac53353d3edf31d848a592b254f54127acd27ac0,
  0xc8599a9185ec2d23345922dcc520aa70b759c7725e163160ec97a8a4b14a718a7b92e4f86197a6d2249f82b4441c9768b2612206f58c8a394f0519af742e2291,
  0x258acd192c296e568b7498c5668f94e9524450596b4484952689154653a4489d2243464aad2a58a1ea82af5962a47c9eb150c97ca756e12a334c57c984535796,
  0x284c52a5110a950a222138d1d58af91b184931548a99a8f596b247c9120e2bd7b8f94
       ]) (by decide +kernel))
       (br 81
        (chk 8 4 2 1 4 12 (p512 [
  0xa20f0144505332f90bfc8c83668f92250762c0d6211ac5246b54f86696a29ccd7ac0cf90a75abf59e246f91478cbf5922f68325c8298a6492f074bcb3c95ef3b,
  0x4882bd54948c50926fd30ca0a12af7c845b24c3226c78c5a7862a949f41bf62f4b19a6487cabe024254e4050509e31be562324b5618af4d62afb0af2d44f2459,
  0xcf5cd1314a61d9eb98be4fdac4f9525795f898cd26a8ba06b52bed683105849098e88ea4698c2466c1ece41d09a
        ]) (by decide +kernel))
        (br 102
         (chk 9 4 2 2 5 17 (p512 [
  0xd69283cecd1918f733d1515a68ad4ace7c67a5668c242d60701968af3dc9da4c579ec57ad62de763da0d236487b9ec8b1317bb2c95a6289b3c919f268c052f11,
  0xa9fa9299125436a0a2b5fb131094155f237c889bdc44d2ecf9a9053e449531b2a824ac244bc1e56c905b3d8d11a309103166eb592626789f68a6a8382898c0c3,
  0x8399e4a95f03116d12066892d505169f5a8f91495293a8b0f957516af32df6294b15046d2243e60e91926d18288b3eccb1dc8ecb4414fb57be4d14bc04a89527,
  0x226f9458a1414f948e069f1255060a4ed4b15e16e7f8293e930af3f9edf2b11424c8c51ee7b2260613ea1105afcc49795b2c3da9640d964f8cf29559254af2c4,
  0x4bd16e958e931a0cac2bd1628657031057b87123461528955e89e95b1517f62c1462c8d6e2b59ef923aa3a465ab44838bd24d0520e127c87bc1482a5a33ebf09,
  0x1ea992842857a1f696d2
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 21 (p512 [
  0x18a1324cb21683a3a96324af4f0b9af4b116c82b25f2325239acbd5e41d23133353f47e90744e6a2a48cc1656c920e5294e4b90316d2541c6794a9f41b456af7,
  0x92a9aa0be5038c8a740c9f8090913f2d48da2bd13e29c9f3d926ad0d15e992b14e8bd40442502c915d6299252e13471738590365851df31948e6615cfdb1dfc4,
  0x4b4b4a5b197a9a2b181ad49aa96196c512625d96c99688aa5ccb0c57eb26329182853e2799628606c54187eb2c40e0a6494265a9c7c9923e67a83a263e64a3f4,
  0x5162967d8acd2cfb41af511a4b4441d6968a2a7ecac658196515e93ef58a91268c5e122f5592b265c8d2d2129c9426288ea2da33d0cb84a2222da30523a96941,
  0xabc8097a688c94d452d058eb44899a2a914b39a7d9e44d19297331a33da68958a9192a4c91118aa7b1734488a0acf6294b13267cf4a6cbc97a9c474c94bd1141,
  0xc94555224aa9972341d8a22d0b23241a4654be465905197231227b41b1606414415929720a4a97b4d11962c542f4c92768597b25829158cbe42ff0b40593137e,
  0x2a549198a12d7aa349758c0c0a93cbe5017a969829053e45053d1647d7a9123e60a22e7cbd505978f9898f94a9447a9f38912b012027cc1d7a0f6f92022a2c97,
  0x1093d4b73249f1a2cf24af91016499e3fc4c6
         ]) (by decide +kernel))
        )
       )
      )
      (br 104
       (chk 8 5 2 2 5 17 (p512 [
  0x1b349ebdcb62cca70a383a7ccf9dc8c5a4588f3013d45a602bfbf42f4a941a03094f84057a9f61852be4f516249b3480bf427d0680c2546286afbf4cd2c626fb,
  0x9e61a0e4bb261257460dc602504489923ec04cd9a90147c80a3ebd4ae3a166bd4c9072cd6252846dacd0ad71d19b35295eb2d1078ea2647517425ea45e5a44c5,
  0x39d8b1142a749656d3166698b353e068f91d494c2ad3012ca8ec84a0ce5fa20e51e8252ce5ea20289a4abd12e81b2612b523e27298af4c99590b8b92f45d0b1,
  0x28dfa5ec948ba0290852848cc53f0b485ea0a57caaa90939556030b9a8a316985be4f592883d5cbaa2e85ae683d2c858dea7dae3a13e52bd49291f42d82b4c05,
  0x4e5354050314e226cf5a5522b546fd22653af4
       ]) (by decide +kernel))
       (br 102
        (chk 9 6 3 3 4 19 (p512 [
  0xf10899c1d3147c7dc554a4c4f5262b592af93266a4ec64a1222c175581880a5e92d2cfb0e23251259a96421927d8c92352691a3ef90c957aae8fc8490a8626a3,
  0x64c903fab55e4aa628fbe66b13101426be40522c6a660afb3d152d9f70995a6a4050347c9ca1298d952f07eaea02b10c980a947dc4d153d643252768f9014c51,
  0xf64f45553d7d9930152c847d853226829884ca4caf568fb5a5579e848cfb50e82a8c049515e8fab62a15eaf93967c1515958aaacafb325159090b22a67c165a2,
  0x10559506a5255f24153125593350cf84962809014ad0b18298d75a620281a133313599a644c53e59d2e4642484c1535649012f4a6dfc3f95e95d7c82a667acbd,
  0x6c948cf232ed6c693d2833b12384b2c919238098264d56ae40421488cb284c999c0c3f89728457abf2d849a63244b993094acac23f0540eaa52a3a8a8829f683,
  0x614b1dc14fbbd91d454c9998fb4153b5ced36b1234f9661f71d47d3d6291d2033d13d80a0b8b44832a7b0147e2a1c662a51922f4d316cc93ca54648a13e50127,
  0x931ac7b2cd3b07f4ecfb7a912628c53d722830b68fa3a629ea1d87d4f967010c54c4ad829f
        ]) (by decide +kernel))
        (br 122
         (chk 8 5 2 2 5 17 (p512 [
  0xc9f669d951d554a53f4af93ea1c543f4d3afc051f23e0fe3f53f5f47cd6c1908ab841d1590dfc90c957a60b4c62c265e4aaa4549193e47cc5d4a152579e606b1,
  0x2a822f705485178c92184a6ac10b29ec9f3ee421e62e22f194063a46a6afd1197c89f20e8f9263ec844194e3e83b1f532314a71f502f969890b05faa50bd7c88,
  0x993ecf934ca111740ca184ad434d428ad543e5193ee126150745d6a454f9285a76b10b7ca024145e9e555848bd27c9ec0c4e52d10cd5a60a182a03035ab14b
         ]) (by decide +kernel))
         (br 126
          (chk 9 7 4 4 5 19 (p512 [
  0xcc7c22c898c95ac95a89da7a81a6a96b06029722a152bd4ecaf5389da0a6f29ab293dafafe9da7c6194d57b264212128ebea7b045498b151928cd362e5366afb,
  0x19578fea113d82a328913d4e51950b171f648a0a6a9f0f91bd3f19242958a77cad2c956919505094d45097a81b265a2f49f2247b8cf27e4319256bf99e9ac4c8,
  0x1fc77458f60ed014b6768351b24c2a623e444c7398a247ca1249a845387b474f9226a92959e24c6b3dcb48ad1d1ef334f8cb1ad334ec53a667362e3f19608af1,
  0xa56f722e2630e99c852b14ea7a424ed2bafa32f92568198a8cd363e204a115f47e4289aa49a9f22b56990a26cf07d90a964a11f90b05034d602116a5c4d0105f,
  0xd3d44c8cc7e425551d2869dd2c514b602284a6a2b2b212465831d4058ab514a0f83d9bd4e19e7cd94a6a56f71ee3e59e5793ba6c863255d2b32c5e9ec13d5e67,
  0x62a4959f289946c1468629827b8a724cb32de9e6f16e629053dd7b1f2bd431920a81a028b901464a5cac9ec5d829acb41be564146f03f2b45e32286cf27c37ca,
  0xd4657a8448afe2f4c17b8c5578409463e926f93c847e9aa3d0d334ec44d0545a3e28e764993b57be44849360a021f240a0ac14054654c0c28e667c8a362c5d0,
  0x2fe41a3e12b3794eaf40b143e58a8490947d314a861c7efe00d1222461c7d134191ac112142444a0c8d60a4434a3a2169ecad21848834492523ec324dee3
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 22 (p512 [
  0x3246a544c918aaa7cf92aa60a544c922a3698c12a62a51c27da76b48cb57b87ba5a5ec14fb52b14076bd40c824a94622cb5b4d2540df24ed033dcfb91b266b01,
  0x7b25166294ee3ec4ae05595ea06b17c87bcf5251819d88b7ba7a84c8485a8303141839832d648302d35ea06f91f24552a608c1979034554652a46c58b8c0c152,
  0x514b5438e8bd47c449134b92127739609054e51d62bdc4f8b9af53bb58993cb4c3cc0c4b8aa69852cec24e2a7d9a64aa7d2f60a073d1ee69a2a40d522a51d295,
  0xb1427d1741a4c95a333b13138af4b591947c45dfd06316a1c154e89bdc5e89315e81232a962841b15131526234d197b8aeb4d214557a649632552be4919234ed,
  0xda6314a12b2849ee315077f1a6999eea72763f99e8fa8c3e8a36292b2b5192f54f81608c92b42b67ac10cf1fd428f8c13dcc2c657b1520b350f75ec962610653,
  0x2c9450a9c1925898b311a4c2a9e0a2d38540e4a22499284a92c4fa2849517a61b163a2b28eaf62a791634ed7a16c215789dda53317ab9c56be2a35f3273ea7da,
  0x217ba624152557416a3af78c90752e467d9e42970592a46538dd7a20c954c43c9062f8795ad4e14e7957c143dc9528ed7350f25e93315ea09e607256493b6446,
  0x5681881d54a590851b4cf724359989072429cd652d61cd47d9092dc933c93e4943cabc4c93ea73031948dee4550348cfb549433ec90a128a81c532589427f1b5,
  0xce54d4ee4b0309325d9e40e9e25c938f95e0f7032ca85af4c353867c0caac264a89cac48e9e92a868f8a79830b2ab0947e56102d34242d55a929e64289a547ba,
  0x224a13dc6996a465ee8b047d2e5bb2c5f19e8fa9e6214365906bfd94c38c898
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000000020002000000000000200000000000000000, 0x8008200001fff400008000000000000000000000) :=
  (br 75
   (chk 9 5 3 3 6 17 (p512 [
  0x57fcbc8087b2ad9a2630145507af8a7335fe2cf0b5fc4a4cdb78c933464aba66dbe5e83c547c99242d014c987096388c992f92d43d94e55c0455dfc21bfdee8f,
  0xb566bfdee9f1413361656501434829965edbe12056e2c8236b2456966cd8a915424cd252d196909096b04cd266ae55e130b0bd7c92d107412d59b154f8669931,
  0xcd41cf98a92d8590d1a2668f9858c73712d6891d66d2c25ab56899b4325a468a990af61ac40a1ad15a8d161915295735f25a4b66e55af77f05ecddfa868fd2e4,
  0x1ab1dd92ab7e855bdc1725e98dee63cec3f4f768a4d4e5ed4b11252df62a682cd1218ca1a4651231e0a224ad4f5fac98abfc3ee6e7f893334afc24fda584996a,
  0xd6a83c541590d0a566cdc8626e7cb24fd61851d37c8b24cd24d56284a91dda2f70a52d5ee0ab689925a98261d2c326965998b1bd56f780a0a242c926e95acccd,
  0x1867ca6b211fb3119b07186848a14e
   ]) (by decide +kernel))
   (br 151
    (chk 7 5 2 2 5 14 (p512 [
  0xb21695a02fd26286a5a668c912612aba46af4cd8a92b1ac777edcc9da0c60e168089dc2dfa05e25b392d48513c2c62a72305025ac56e61fb734ed069f3feaec7,
  0x5cc4994266be453c244b4aca82aec54379158594f67b990b32d5d186ae935245614793e2baf94044e83c552d0f9224de4152d4f88f5e92965b1737b78c1b2d2
    ]) (by decide +kernel))
    (br 71
     (chk 8 4 2 2 6 15 (p512 [
  0x2a7d065bcff5396f3fc3dcdd2b2964045ead4f65317f7ec2d4755bdc51c7f349422774721a53bfc9f7e8a727e1219261a0f6f27d8e204c527c4f8fe832adeea3,
  0xe8325412189747638b926e7ea02cd18ab54f8404f921a13372d50719241c4380937848549925a90d963e484b34a919ab54fdbc2d4864fbfcde3257f142464b56,
  0x41c949294d632252c9334bd82a0252e0e24a8bbe48ca5261c550784dbc7c8a1a52619929abe5018aaf77f095b35426487b4
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 17 (p512 [
  0x8cb562883a2ab52a59a831121fac52929cc750b485f259e622deaf95257c7d7ea5ac525a7c92d98b343e5931ed076294d3e54166c04ffa58f9334ff95aadee9f,
  0xad02c6f2f5a226f21404cd528fd1525cb362a57e0eb51a20df377c8a5808fd669155a82049baf58e7f96a5c96ca653a846197241d6a8692d1322e94a5c93b192,
  0xb36af374ae12414b5202cd286a5c1cf94ae2a4dc4987f55d8fa598f0918e3350a49a7652dfa52e13010a0d2d9a65cc52149383c554618b013f47e9522f62af90,
  0x87b21d4a5ba6e405fefb519fc7c8c14b4f26683ca5b4b21ccd80993574cdbfa2e7f96f55c688c13450a285172d59b01909570f9435053088966880a166121680,
  0x85ea423eda30141444bf5fe0d1a5c346899b372969686f5e9864cbfc184a99b899295017fa85ee424f720c12d067b9a486ade83a6e7f937456af051027fa84b7,
  0xd12b515661a3a192fdbb9194b4c92d44ea9d6630d1d44896b262abd7bbfc2f4d180866c05425cc6196b62eee59cdc6197b43848a3c04f98a91764c8ba12997d,
  0x951faa546c3430ca75295a2cca542a2a2a4718091111b0166aac808455fb2118e43c352b19680a22a709e3f62a9d6494d294b36694b435153343dc043db451d3,
  0x6698e4660b5751834b24454b329592324a51665f5096c6199619aad1dd4231ca933493469bc638a9294a7a5a0c4859268c0452d4a66a2a186a52551554915404,
  0x23b4d08f6b9baac9a919414cd4d48d4362a55d0d4d460a9c4648d60a4c53a8255a25fa07790b3451ca18a92666bf5052024d59a4664214e4999b4b7eb1c2d515,
  0x33432552496d6434b921a4e95c9291b6fa585f55cb9a1852cb464b2cb59bb0c55c98d25f252464a6b2d24e1a5752d5e89ea63013f68e
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000000080002000000000000200000000000000000, 0x8008220001fff400000000000000000000000000) :=
  (br 87
   (br 85
    (chk 7 4 3 2 5 15 (p512 [
  0x728d8e283072d715999151f241c2c9322503090b532666a3880a13433e4fb85828e027db2509202f5448c91464f59afd444669faf90f966bd47a99266c252721,
  0x903e511628ea711743e4e22e9f45052d62a3c3d4fda0a5aa1668f91f6fd2d4c7283014a84f1927ea0c3b2c6fb51c54406528ca563e6ba1ea66d050ba392b5bd4,
  0x286a3d65674f44992d8591a4663aa5256f
    ]) (by decide +kernel))
    (br 125
     (chk 7 6 3 3 3 12 (p512 [
  0x327c668751fdf22f5eb21a5af653dfac7135809ea404909eb4157d358a91522a839bc9f0be7f15ca7a18fd29b35a7d8c4a431d297cc56967e852df3153f6c72d,
  0x3e448616629463fa027a8c5172f93d59b151013e452a54a
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 17 (p512 [
  0xa3e5072befd17a5ac0c14d224aadc4a98d1e32462a8c9522a8c8c151d0b29e06fd0fd519424abe572454b512abd1424a9bc6308cbe497bd666484fe9f3f58e83,
  0x396c8088d1ea37cbc908f30b64812d4a5b9e45ba8d8a304278be378c6c914637add020fac9234e63e5011ea2dc6f64a33090a3c26de3f484b2519b390983cce1,
  0x849fd1e216c93e486a0242d01bdce4b9a565cedf0929f151014a4f9669014a8c951d2c9c9fb192165cc28d9260d2e2a42d7b256128d14b80a321eb4b46687216,
  0xa66a31022049f8a852966c93a8cd0f4953f8bd204a544ad45a885d8dfa8c90126cb5466128d868fd1fa51b245bad48688112dfa84a244a592509337e840aef4b,
  0xd4b5b84262af5405213f451a025094ab51531940892a66fd4850914151c04ae4e497ccc112814994a4d89b202813c8c14f65f15196808cb4066709084d2ee64d,
  0xea5456932488755ac857217ccb404812d4405327f3147aa0233502a514a3082591a4cb34613f830acd12c7192b9509bc3a96d4993331921454f518d4a3d4fd5c,
  0x9340465a033384b244cd3d7ec661a2d47f196629c46697c89132294990f2669844b64838982932651ab317a4498a956390d2644cad47e96a648424e2c9499e47,
  0x3d4959a908fd4ad254065e19a3fbd52b1924cc24c119a4ac056a314fd4be32112c131480b348595a234fe62a549993366a7a52c206d29eb34489829ecbe2a1fc,
  0x2a603211f25195a2a6527a91e28c59bd6123258f1922ac59f224e9e22a85a86e6092c34c78aa1662b24469f24c93ea156915197292bec7a3cb4c3a029e880bd5,
  0x4f0d481a12f921281a53010c74362a2e6124adf211e8151d2980b347aa6a234cb8acbc1fcaea307f
     ]) (by decide +kernel))
    )
   )
   (br 63
    (br 125
     (chk 7 3 2 2 4 12 (p512 [
  0x307096b797c23dea95943334c6264ae438130a527d6a294d35696ca5852bd4de43e3f2627c4fdce0ec729e3bae6a394f404f965cb7ae65f41c3062a7ebd696a3,
  0x96be4b53250125711121314b69f12b88a9c4858
     ]) (by decide +kernel))
     (br 80
      (chk 8 4 2 2 6 18 (p512 [
  0x59a6a521281a64669a69e94a4cbf69e16c9318e53a35fe64c815cc406e614cb6c70b6ff40d3e871012069cd2d7b2b97326d7b438ad4085a9fe572053231926a3,
  0x1246bd48a90b528c14cbf58e9511a318f2a715a4c9fe34cff31d823f5251824c4f562cdcff2627fc059a9f1ea809015ecb55284dad57b4c8b340cd31437ca068,
  0xfac734c5289b93a6f598a583a6c426625298226e1649a6463a9e47a2a6289b18e378c6ad24cb35292d48466bf4478de9b4c9e4274ff15d9a5a8b30cb012422f6,
  0x14f2523486a3893a6f3fc570d2859095691a4848f11f093d57a4554a42c85a0262d2d
      ]) (by decide +kernel))
      (br 70
       (chk 7 4 2 1 5 13 (p512 [
  0xf3e8f559b346284e966a7dbcff6687cb24294b3649f2f514e599330141e9615ab5192bbd3c9f85c0c324628fa69134d61a465222c131462bd50629634b2566a3,
  0x93f413e53b4df27a8d3305fb3307d2556e1a54a18f15424b364885cb49325a216afd261ac115a32af5fa14ed32d60222a7cb1d097ad2c5a8a524cc74a93e1a69,
  0x17cb79924f94ef
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x39e44496e63936950995a94e528fd40d6e2d53ea3629434dd6f0f290b1c4a8172dc7edcd8f8a8fd29c9ed314b809ea99a7227ad43b9413e49f51e9699a8d8283,
  0xa47aca452deaff81886a02b52a53a20669d3cff274ee3d4808911c5eb0316e0ef0d0d64aa75f2d3080c8592a92027c8f54a8f2c75e8f93d46994e5a87aa467a6,
  0x5eb4c5e932256c1425a6fd4a8c9064da6023e60ebd4b460bd449507b792669c2e42c70c7426969990d23cc71a663e3cd251c859365bccd4b31cb652d0b1b43e9,
  0xdec8ea317a7a96a96859912a511e4eab4809012661fb492b25856b249988ad59a18212cfab518227592ad0f952acd0e222c9282a5a3b011326184b2cd1164c24,
  0x6b5af7118094b09f9ba56bf91e4d96c5fd7a62885af4c59e8874f43e42d4b53c97037aad453c6ba584cc1d730ee2e663b59ada627c3b2cc4d9035a93764dac1d,
  0xe96e64a431153b4c41c9b27e2a8596643495c45252172d1a62dcff2fe9ea230d2dccc12ca564c0dfa4550719317cb73325238894da4b7649156293216d1f0316,
  0xee564ad014f88742d860c66b1152749643a6c4dbf44461a84ab49309bab487628ff182718aa7eee42c305254e89d52be4ad14a9b838fd4acad2f89f2b4b70c59,
  0x6e1dd323f55243182c9b0c9b29c8a9fa484fd4d92653ddca7a02226522ddfe26d3a3f4b308625a049d4a4ff14b7f93b150b39ba527fa9553032f64c501359295,
  0x5b4ac96a
       ]) (by decide +kernel))
      )
     )
    )
    (br 81
     (chk 8 6 3 3 4 14 (p512 [
  0xdc550106b336d655b57337a880acebd919359f65b5cd4f8894f1834b13360a341ae9e304cd06f01a5ad6063ec8915207d3a1b92d424fd86b14c708ecd2e5269f,
  0x64dccc55d1d4a26f4b2adf23d44f09655b343f59261b1c2959255cce2a334b530cab2e6319364f17261b1e1216ac381a3c848e28099a14a6b3e5150d6cd9687,
  0xfd0c14994e99906672fbfc156f5424305154cdfa7aa75fe5bcf518296884b14c129e83c55eb4b12921e96fb979494ccf508635a94fb18a997c93ca59566394b1,
  0x20e6637077419661dc6735860bf460bd441c0c9bacd3a2e47abed2621cb7538b36ac4d86496cd6671dc33a9c53b0f330790d11acd2671111a8ca0620e669bbd4,
  0x83af71525ad3064d2e2a2e5a61f0b91ad26538c129c498d6fd698839999cb18ad2de5730e96
     ]) (by decide +kernel))
     (br 129
      (chk 8 4 2 1 6 15 (p512 [
  0xd31465b353a304658878ca84a58c1808cd84ad43e58262a0d729f13e31462a83372759a3d47a8cd07e031511d66a944f936a5c1d6a18af51ea7c8c54aaa5068f,
  0xaa2284bfc7aa5a3f6964054b908a74050e2169e9a680be4f50a77c9ea859cd7a628c524d0b081628e649a16a12d59a3d49329dfe50cb7cf456a1c106f93d642b,
  0x964f4cd58daf1fab324ccba78b35bc7324c60d3649a664099c5989b5a92249d3d3a949bc2d5829299a26ca9284649853d17a5aa329d24c07d4fa58c1324cea77,
  0x2de495
      ]) (by decide +kernel))
      (br 99
       (chk 9 5 3 3 4 17 (p512 [
  0x648d5abd48a98a809724cc0b4ad6acd4f87ab14f91f230b2452e169a98a2174b4ccd63d4c54ac5412c6ba5af64047129a8aad4378f24aa8616fd0b599b351f2f,
  0x42998587c9ea8ad2cd30b546543a5921af9a6cb9991521613792a668eaf6426290d84892b4e2af91254ae16186c1809818abf441a66909214552d17a7921d424,
  0xcd064acd93a5ac6f5c18389353162a2e5a62cd834ddfb4b1732b358368baa12545092aad1fa455637a8c93065a2e4cd1fac522542a5296297739687ea4d01225,
  0xc543798698a0f094aa3c4042abf5394b408ea52cca1b9abf15a5895c548cb1665c06f619269a42484c5242f549d2ede52d7b4842dac6bd9635ed26fd101a5af6,
  0x5b9c2c3d4a5a9f1510ee63ed964dcfb52c041d869508d65b43a7c7cb1ea78b550d351f214a4fd2cd6fd063a389d27cd7092124fccd9a284859117e8b5324c380,
  0x94ad44485a027960be432e66b18fb60bd6426287cdbd33172a0ad4b18a18496a90cdc8a9127a90b7ccb59a2e4cd06b7ea120d621d3d438a96f99b14b79434dcf,
  0x827a9293d62afd26b011197a9fa83c869652cfd51d414d54314a4b5264eca501668c9297434ac3d65a69a4e66ff2169690b45485a3a7e94342e4a1ae2a454fd2,
  0x7cdec8aa5a1665510f154b5263f464a02950a4c55294b5928735d2c2ad8aa18ab50d358a880c554d129a5c74f97e97b1425994b153f51acda79bc2345089d29d,
  0x29a336129ca3a6091d7c92b1f2cd2029520e989f3094b58a23a7cd2d731fa64a54a59f28ea86cd8a90919b154690112a90a5acb9996b21cc190e
       ]) (by decide +kernel))
       (chk 9 6 3 3 4 16 (p512 [
  0xc8658dc6764b044b6c6af89b83827c35297eb4c4e89309f6741da6405493d592cd09e69869dbd5f0bd6499a7ad9d4313f4b2d81f23cf50d352e124f65ad65f33,
  0x2a2ad2d3fd9a23295bf4cd5a848552fd15696b346e4ac5aa3c673feee43515444335977fc9e1c404f9849a76faf88352d9f22a20d8b292e47a8634042e4cefd8,
  0x94db7c24325932dc559b7f19a5a89d278cd3bbfd1e48466a6e7fb2f0131466e6f2d10164c794853f11196969fe1f24d9962764c64bfd2a358be09535bf51e672,
  0xd9b0119a7ea56192fd4c65a304cd7a8849faab26cf519cee9d26ea714210c80e1d6f668a72adea937f82dc550714abda6e28596cd02951527cf56a1eb4d3e44e,
  0x919a89278cd1bcdc8aa42334f5bd886b369767109465f24059a7ab2c3ca32335ea93b78fd3d5632ac13c677aa129896c2fe84983154859261c2853e55a865b1d,
  0xf0cd122077cdbc2b52b1be1d269f22a3d507668d305f69b2c628a94e8bec996c9e25acd1e4699724f1f2669372ac83cf90c55e4c6e42c8c9a666a74ab212698f,
  0x8af94f65e62d976ad732a25ce033714b8aa7b2fc194b4dd2b0377ea5a3e441af53a1f32f5bd125f8591527488bf50b4047e8f91f24f43b154e2570b404a58e65,
  0x4999ebe0fd17d9a937f96309eaf9ff474ac3e56fa3a57074d9bc5bcc5455f25bd634d9734ac6721c64a2a6b6192113c2589efd53cbc1b491668917c8cb4b66e1,
  0x52e2a90836a4c949414e62a2ae43016694732c8cac69309e3264a9ec55faff2028a8fd2a65207e93cd683c550142d6e2172b558b72acc99075b8b7cfa5a370ab,
  0x5e947
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000000000002000000000000200000000000000000, 0x80082a0001fff400000000000000000000000000) :=
  (br 87
   (br 85
    (chk 8 5 2 2 4 14 (p512 [
  0x368e27cfb4b90d62c247a901669ef2119a6288d27d4742e9f159990920a7cbdc2d6f97b9ea6394765e139f9585097280b3416b0166c8466947628cd90c268707,
  0x3b9bc577cd3c629f266842e0ac93344f6aef95c848a82f94844bc252b9f7bcac22666088b159a8091251926aeccc85d8e2afb2427b89751c32a0c949f68c87bb,
  0xc56134bc7894a053310233495445ea335f23349359cc765d4b82c569e2e5511155c8c984ad42330bb0a53471594960b670b917250b260a02c734a42988f770bd,
  0x46525b094d8688cccc4f64231e3343cf91963e96434f929a4566a7cc269e464325f34f21a90a33477bc2c84a82222a0a3285db47ac8509cf8c542494e7c252b0,
  0x15f306bbd3ebaf967d4720266a327ca5c8091d62c6499b4f7c866be50152a0c7a866cce12
    ]) (by decide +kernel))
    (br 75
     (br 71
      (chk 6 3 1 1 4 11 (p512 [
  0xa64c047b839cbd921cdeaa70a57b9726119221af740dfa2f4aa4d9d47e94a5e858c86c93aa0e42c712f47eb35ee7b0c21eec915264bd54e14eb1cbd033de0263,
  0xbd0d22aae47e97c1a4a92657
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 20 (p512 [
  0xfb579799f2b20a7ebee170d1722e5191366f0f766a3242cf5464de990f219af7c5a7d124044c902cd3d45293e82841aa57a5ac34ea4245ca12bd21694bd52707,
  0x966591a4dae633ca79587c6595f959cc9d93582a12f7818908c9ae86f3dd6b2f4ec324c15043d62aa59eeb5978a5a3a0cbba8e3799e9b1031fa0ea4273a38909,
  0x33deecb0f92373e256664665e4d51922a7bcbc97d7f162327bcbce72b11a5488d5a87ba5f352a65a8cd2e1223acd3e53b060b3d01b3bf484a5253d2df65fd332,
  0x4c9608fd7b89e972c94b59a13367b04cd6592d10140b248ca76bd4d9013d48c96a9adce972f1921fb2f52cf7aea5a192f55a8f599cae2a3251933cf719e53a32,
  0xd80ccc7ca5e3e52f39cadee0bd539ef4112964a322033b3d438a02532528cace9b97ccc2d519539ee29cf739cac62cafaaa557172f99a572d7e87c8a55ccb340,
  0x9c25f64bc3dd2f485fa82b24f90b33e65e99b36024bc8aa5e7ea047ca8233cc912b524ba658f6811965ecd7aca45490123a9b978b54842d8db4b23a3253b3e51,
  0xf666fb1fa4bd8752e0a81852c144bd72c98a89316a64b3c3260a416972f0f8859eecd2d47e8b5115498eacd90952c93990325697a66fd25e99a062ce0ac98c89,
  0xf739cac0c6f74260a3dca9304569823dcaa3dcc142c55f2317211e44ad0950c8d64bdc9da567b93b427172f7ec644d6166784d1e4a74061210190b349095a8cb,
  0x1123a326429aad49aa1705126648cfa5866b3c3f60a93a3864bf4a940c828f919282c268e3247cc265f15c590b45414290b262b8b14e4559229e972f07cc860a,
  0x1032350b4d5
      ]) (by decide +kernel))
     )
     (br 151
      (br 125
       (chk 7 5 3 3 4 14 (p512 [
  0x9334968f1ea3255a30440a954d149548a564973217eca455437859521830b41e1a4cc485195cc2c60c0460a9c668f224d0b82b3c64a9a2a52167aba86ca6134b,
  0x5395a3cc24486825299e9aa9afd14128c3a913214954f7e9097ab248ea9ef91495364284c0480a0e868cd196ad406124654f3048ed35fab91f2424b
       ]) (by decide +kernel))
       (br 165
        (chk 8 4 2 1 4 17 (p512 [
  0x1436521f2751eca915c3daf49947c240eebd639524952118a64a530d848c1151648a1ca9848697a3254a8d25231d4aa319acf8a83db2499129435925ec551ef5,
  0xe53508cb15f21852128d4ac72e6a79355ac34c7a6a86a3e2b0123a90a4a24a268f28096695b356a8c981484f96488099a7914720602b54661a0a93159a7ccad0,
  0x2508299357a7cae2a455193241d9258ab1d2990be45e839648cf31683ccc49c959a5b47ccb54d12d18f49a7c75253573518a9a8b35a9930d7b8f919a6496b551,
  0x5462a96886c2e4292b244759a48a5a94a16928834b6324e54221a4b48f54c6592304b0a82435292856119341b9849b04f72e4c92f49ab3e9f1917a32462d3d8f,
  0x92c2c67ca490a0e86b045b632465514ee52
        ]) (by decide +kernel))
        (br 45
         (chk 9 5 3 3 6 13 (p512 [
  0xb2132b21a4067695bdc2d54f3d50b8ad8ee64244f6135f0ec4569eafcec213734ed070b11542ee76310d26e1695bdc9d909b78ae0dc509923b8ec57a7ccf36cf,
  0x4294b342947923d2b7c93b50d2b82b2486a32324ae47bf43e5219da6701cdbdcb18c9576762d596828cb958f917b38b24cb22b051f21dcad72435192525cc549,
  0x449722fa0f370b14a294a327685a5693196d398e6f11e6595d9242c6391f2b1fa9c89e4adf3195e943484f9808571934327cbd26c4059a455933baf882a345a9,
  0x5ec8ac060a93282a7aba0eb0d5dd362b24dd054f42427d06959d493ab9814ed6d58cbdcacbdaae7723d8e10917d27571eb432ee9b05f0ec44a6d925096a6f0cd,
  0x89ddbd4732c361eca332c9f2b8b520c309339db24cb26637a948698e2ba7d130113e5c97a4ad090797ca5651c545481f9d947016494f435250c931d2984a9f2b,
  0x1fb334141eb63b9b2d2b20a5a8772cd464a
         ]) (by decide +kernel))
         (br 65
          (chk 8 9 6 6 5 14 (p512 [
  0xd484652de325fa4297a1f59a2db15485830d0cf25ae48aa4254a025ca7eae1cc2b17c399dc56666234ee1b19a10e667b90d2054a6f0e2838b54161a9fcd91f0b,
  0x55d9988120aa55394f1fa83ccd9e485413e43259a282a7c35fa812f6b7b1c7e9155060b57af915b98f94847ca429f33c9087c9bccf86b25ef3b252424cdb795,
  0x505652c28edfd2d53c5299267b3eaeb2c3e5293250257d093f43dcf5426334f23307bde6c09cc533480ccc99b1d9743202294c90c13163264a
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 14 (p512 [
  0x68c94b493639410aa934ce5228462b24b55cbf464856a6e66a192b286c72e6170918a3152946542504c55a9011025692b38c347eca4238ee2fb26b964bdf366f,
  0xc995c54a1a761925acee1a3253350ca1c5572f7af8c93d4a1064b34f985926c70c9126f58697280880ad49ea525cb259a4352b32c66be4954058f150714096a4,
  0x336523e5722525cbe515a0866a256a5f10d669f2a7a83077b8a92e4c7306998819dbf499c248e9f2958b5868c184b1424d3324a99b1c4cc8126d925ac3676464,
  0x26121a0f1521624e570910585a0232612334857e880b262ab318a134c585b06776387ca86bd2d4498f93b996c929e5aa946495d6299a2648919ac919aa13b90c,
  0x515a3a16334cb2de49a16a511542ccb86b265216a36b348ca9ea3bf50b5c8a93169313e6294a2cd2622a848995cacedf0b24265a2a85d8eae42d010c655d4f10,
  0x4a0602829199d9058a866c16560c17ca0215d014d83dc96f940502c91ef051634ce023de0ab58698158c649673b18a7b992cb20a80c55735f064b362a1352648,
  0xb535202649432166d8caea1207e5224c4d4ac4f1de16b1d5c9dac6bd84d1a9635ee724ad4329901134ee15d4f14c964ec62ad42741dab55d7b58cc6c724a50c6,
  0x9b2024558a85cec66d0c90a1242d737b14382eac4fa42858b51
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 131
       (chk 8 4 2 2 4 14 (p512 [
  0x856a82bd686830b3cad9aa19ea49890d8d4b3045045297ac7608cd54bd62a2dc9f454cd1f27aa522229ab362a3d5268112652d9ecdb1f2b18a53cfe49d0e12fb,
  0x1c242629ef05669057cae5426f28e13e44972cd3056a7c9218c92d1ee3de6b0543466ac27bbe6761824a6027cb34a4bd616404425432d296b5a9f0519a31d294,
  0xc12564ca1666ad45ec661a224c533453df295c14485f31925a8cc258e3e48a99a496430510113f0566ad5721ec7aa949919a811127326622b6fa58cd2649f7bb,
  0x9fc964650542c8ca174f4f8f9414cd6783b053a38f95b9273350c49b1c8196e27c5399935a1d3c8f4b2028c8f53356a3047ba42cd409191ea82d0d2b398c5334,
  0x1477bcec80b1e63ade8490b7ad0d2b22a8c9032f4b74144560a7522a50
       ]) (by decide +kernel))
       (br 123
        (chk 9 6 3 3 5 17 (p512 [
  0xb24f99492114f7cc644359eb507717dfa1522b9dc8c9925f7ccad7229ec95bd1920a66841db5496491954c347ea56c72860be67a9f2b6499a4347341ae6166f,
  0x29062732b8299a32c15a4680d96a4a02772568925671266836484dc04fd42467a03335a82fb2484ace29441be69f334558e4350126695846cac5721333b2915a,
  0x965b18a253016494b4b4f967853e3290be44365a64827b2632cf2ee019024788f3199ea5998f921ac9234416de254e6cf8585aa33331f30b21a434bacd4fa0c6,
  0xa334320a94a6e1621a7ca3d398090967c9f15ccf28e4a5364668651c2195d1f0b406e649465992a195ebe1f25728f8f172cf0cf3e4c984a33334ec8cc2c47c06,
  0x94352ccc3e61aa1a77734ac4650b4987f132572859a62831e324056abd10280a94974b0cb648c97c896c555d4668e13f05cf947c78fd283399999f31c4ad7288,
  0x43453df24c
        ]) (by decide +kernel))
        (br 163
         (chk 8 5 2 2 4 14 (p512 [
  0xb20d731f31920a4264b6f09b4ac734498a2d82cede6f16d4fb98fd152a5136549823054a469bd070d10341a3c9e504b9282849bc2e64296a0c31d6a84e3e970b,
  0xf25760b151f2cf94e494a79490531f1529d1e33c8aa52869125b0412b4571959a4860a8ca4ca95cc26972b24216390b1d0d206b326c4ce1a831434ad9a5bc385,
  0x96254130e48509b2a830d378fd48466a828c9653e61b5f9985b105848b773242436bf9fab8a54a5214553363867c149086f64919435ea585417cc0c6795f495,
  0x161106f5445190b7334861b95f61cde23b2c5b57786a334b24294a5a18ab3d7c41ca48f8c92d61c7b2fe4ce324860a80d961a20d05a5cecaf9
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 16 (p512 [
  0xc91f058a8791f6ad50cabcac4ca56192a93e6672913d256668f8489988f4323d0d08592a324ee0a52d41465058691e83203730fdc3afe8c94b46666959be070b,
  0x251d58e8223b2b4960a08120e667ad2cb93f40e493285f6929353e6525c493256fb2d45ca4aad5ce1acd2823d5113e499ab5f69506f959660df2b58d3d277195,
  0xc0676959bd7318a7a9334ec669bd928cd2c9ea5705119326962ca4fb3ca70cd388a364c05059da0e1a083294963dd7c572651f030172fb95a4a94b353d99aae3,
  0x43c992817c85eae309172c10c15c8e647be463972349f2c982c56972b1f28288ac14798c8c9466023e4455113e64a8cb2480a3a8c9fab5999339592b4ec3244d,
  0x2235f22fa86c552964886c565acd99859ccd6294e414b70471fe0a6f8ae1eae475052aaf90a799c348f18255cf54994e4759f292523255a2b51d7a88e9e4b925,
  0x74341399f3529a9aab62a4565acd1ea5688d475fa45612952327ea5a4b6028ecf453460c242b6ca05b37158685763a8c3f4c54b4f90c523d0d7e977474ad84a7,
  0x1013d47ca930931c569fa5256
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 63
    (br 125
     (chk 9 5 2 2 6 17 (p512 [
  0x325bb4d0949cce0e4dc7f8ec6495c9b8a59998c64880a94993190eb510ea72f9354848699a7ad2c58c80b34acdbe76474c3a1a9abfc90dbc49a7e973741cf6a3,
  0x4ba3c54304b584bfd9e3d4c54549d8ee65b3443ad60ea91291824fc561a1fb3b111d595ca7a1c52cae09a4e6e2973757c57cee4f8af0d7f89288727d8a90a2a1,
  0x964a55921a02942cd2d42793e3356527d5932c7250bf487a78f5334d17f91d4d54743468531292816690f0923a7ca2321262869f2434f94087cb34fd2344aec3,
  0xa7d4714db7885b3482a12614866e21dfe1fef595b1cf624ac516e4f42c3191e4d886cccff5b92552b3463882c861642d266114a305094adeb1583ab4809117ea,
  0x9473244ce8e633fc872f82fd1c9f3fc633da9c948d331ede29caebf6bea589d16d25a7aa54cb99c5461e56d319a4dda693a78cd25299bd44eb45fe2642d6167f,
  0x3b0d40666b75288ea16438c530532c75084c95c87277074d915344c74ac86b3c509ec13d82284f667cdc285823dbfcbf92168c1d3eb509f6995f52dfa438c77f,
  0x6692737202ffc9837907094560ec113a52b4e66b70c94cccf41d6e638693d4cb0c742d9b0723c34996cf4c90557ca3a2a7d3fc358f2890f2871826892b83866a,
  0xc718f478abf40958aa932b4069eaf864a74aac066e5be164552b83838c94953e440c2cc51924b5f280a743fd063e60e67a94448e21faa54182b3b84a61a95c54,
  0x13a9b27c9b937669fe69c848292a285928084350650d3cff4f92627d9e3fccf51d074dc544d8a5c3494b1cc2434
     ]) (by decide +kernel))
     (br 131
      (chk 9 4 2 1 6 17 (p512 [
  0x3b0676274f71156693a7bad50521ad32e68f85884982479a2cd17af916663bd49090ba5896c0cbd6898252cf7296d18489098e849fe88955477aad447c168683,
  0x7c6697b5191f471ac509327aa7d6a13e37ad55245480901688d6b53e56e4a4c7222a7a2ad31a2b560905404948f521a4eb456b0331c31c8f4344fb456af721a6,
  0x6790d53d435ea6c4da869f7b812d2d416deafc8480c548aacca194a23890d0ebe4fbdc5a9961a54a1a7334ad7a6b639bc1a6cd23c7950867c44a53fc6f1a27ae,
  0x2dcc795b4c26dea2f5358090127699a96cd19a80b149493ad181880ccd2b1575e9f252a569b24da632c9f26cb7ae6a08b326d3b035088acae0a32c62886b154a,
  0xc5f212f54144251549b1c518f752ca463abeff4691c4853a5bc4dade4789d5bd7f4c95c518ad53d96930d66314a51926871fe1acee499013e596b79982ba2a9b,
  0xa5ebfc4ad8f051ee2649b17a9f22a7ba956a3dca3948b57f83c9ee40a848a8452027b142f9afa94414a17ba0233480ad4ae7fa64a1a16414b58a92184a7d8e40,
  0x4b23c8ab1c8a99
      ]) (by decide +kernel))
      (br 123
       (chk 9 6 3 3 5 18 (p512 [
  0x19661dd52fd036574c79da96d109927d3732d6a59b35fe192a919e27ccf669a23449923d4a29d92b52ce062cc619365703886d6661b3c424a59b9869f23e1683,
  0x1cf64a456b344fa2a8094ab52be23a84649a22b93724d9b3d18e4b16acf219bc48592292888cd86b3d6a3f46996b0d096318de4fc054a2775f538614549dc146,
  0x9a85362f4c926ec32769598d961c44d996af93ef9c58d320665b24d11374ce0663d7c82a7cd6202b507f826bd509869b24d9e30c3fe86619962f18e698cb619,
  0x2b91c0a5469f2c93fd265a8932d4a108aff438c92592b2250145451cec511920970304c432266f5f1928a912ff2baa43469e18d3e498bd1a454ad495b4c4dcff,
  0xa59a0486a22404f981e2c568c9204995a9a6ff438cd404b516a8aa03a318f3b1664c94499a8c32d254ee6e324b599d7c59a2a344c915864932cd19269b4436ff,
  0xe5b1925a98b32e6e8592b2775f62cc70cb4ac5b285924c93b4ac80a854aff42cf662d5f32cc7109405424c87b31da2ff28d2626f5f31c9609a62a66650866196,
  0x3663d7c408f62ba3c6497a659372b569470a25733ca3bfc2b8cd3459e57e0642501142d17fcdd6616a43101204ff509ec29a564d8638bc9aad07b1782f279c53,
  0xcb9d8bfa7e16819ec4149564a026887c9fe8a86363af54257d1d3146b0d61acce3db0ccf5282194ca54986196aa50aea1142cf4d86996ac326cc7035a8733619,
  0xa772127d2b8694f27e1631485a770388a2410ea7a791e12d332be7ce4d362f892a22c312b319a44d21cd6a514f4d8be1f298942324a1bbd3e5653e1715196192,
  0x634ac9b24cc9a7c64d3ea728c57d3e2564b0962bddc204936497d5b3113b4ae063249b
       ]) (by decide +kernel))
       (br 127
        (chk 9 5 2 2 5 17 (p512 [
  0x933e35854c76965b0c35a9bd9e2cc1f296a95384eb34678ad9bb045385399ea990a7a33d9ac90a7345fa67a12608a5274cf305ea66ad666192fd06190ccd8f2b,
  0x480929506424cdfa3453d4063a236069d69cdc9a9358a90e4d67a52cd157535669155dd5f52d3122337818934253b63894ced313d60b4320a2d4a10eec94e8a,
  0x9d163929ea20e5252e662cd52a78189dad4c940c4ecbfa319e0d93e6b2aeb5acc9986715d929b0675b8ae4ed4b4049d66a0d4630460adca50c1908c32f8b53dc,
  0xbf43d50521d8e5e83b20c299ee1ad321a14ba0c551141592435a303a7cec274a733e964467a3244359eb523a90b061227d0133c679fb6b668b70689930d94a42,
  0xc304a95a91564bd5013790d21a4fa8c4f09e4198c57d92b79a25f2025361a57d6f8a9eda61ea9f59441a6aa320ac7192234a1111869a2b599a0a14f4b4151163,
  0xf843a594ef628d361268ad2c8adeda74f1152347aa52b733d924f5012dea393c4ca8c2cd4a4a52d147155b84f31b2444712a122ac74192929696992f54048e33,
  0xfa4e99f0dab92533ceec90d386867a930d668d3445ea33c6992d7ad5d933d126a084364cc9dac9bab85f34d93b7c049aa0629cf522b015a9156493522ac92d4a,
  0x52d2d14babd548ac943f48a93b7786a4ad30f534e4aa12969288e5b6de1
        ]) (by decide +kernel))
        (br 133
         (chk 9 6 3 3 6 19 (p512 [
  0xad1d6a324a716a64a55528f080c84498572ddfcd352ca48ae28721379a773b78870b360d592d672264bd44c24358862d61269887335053da7c41612bfa3e6ec7,
  0x352b1599bccc3db4e9f4728eb78ad474a5bf515a797fc983714a2b8be1b6191164d4e405090f652b44c933c3d93b998cf848cf81899b25118ad3c3d9055290d8,
  0x4aca5b24d181a12c36990d5248125292b2450854a04c395a930967cdc52515968436e6a1c848d4e9599b866e1d4b24b37106a19039bad4c9a86660f725455a64,
  0x548529949d1365392abd2226898634486b345ea02fd52982b50c32de0624e9ec999852d0394a3b0d2d29ea134f5fd930a12248729b269f296b9a064fa9c4393e,
  0x512256b3a79092853e2d24695b2518664d3c292d1326528885d4fa9ea519a6493e1794e7b1a264a22a7a256a294f924a2054a44512b5112a1132336574f16a9f,
  0xb70fd5b94e8499e1a3291fb0d5ad2c999050f992a036f1929da0b0da5ae7032128a909b484550955c76b721e560ecf6d30b382a223261a32
         ]) (by decide +kernel))
         (br 149
          (chk 9 4 2 2 5 16 (p512 [
  0x6a232951dfa99894ce4a3ded333361234c52dfa848c382b24414c394992c120b118a87b0df474dc4450924da3331053f59260933888c934c6b52cc3a3c56bec7,
  0x1329434ee21a335091f2a6eaebf33213299b98726681d868e2ef1110d94a5a8188928486b244ea1ac18a8c1284c9a3d3f26096a72fb4c52c21a649843d316966,
  0xd10a57e99a84983371297a9690f58aa1b294d696192b0a5a86c559b4f0cb8490932c50a7cb637b3d6b3322a4561a30ca124c1db2e5214b4162b2914e82c351a2,
  0xe9e5b11d9a28e4a4a7a792167c349084733d2932c44a7a53156085e99243be4f522aafa424abf488884b3ca59b8a0a6d92cd056c466e8a947475154eb0542424,
  0xaa5d3e1a2966e948f928ecf4552950aa48894e454c35048aa2257e1acfa39154e466a0b0d10d8ad2d37a798930e52b5052a75f2869ea1bd4f7e89badc6789b2d,
  0xc501f2e91286b3c969928688e3448f1930d11e974f1425ba533724222b5f12
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 16 (p512 [
  0xf99a8e51c5aa6aafa8f334ea52132cb22480a7c496deafc144493bafb24222a52ccc59289f2ce02b50c97c96a27d4a315291ea8916aa5bb888a430159aa66f43,
  0xf2bd508a7454bd5048d2b51d14a948b32966e4dd479d88ec35297a994a78899b9659d95c53e1a9b89dc353764866d2d8a454a52cdea810832b8cf8ea3d6aa915,
  0x252772914b80a533726e67a53213294f20262cdcae53c425f33721a909f33b4093b53d3718a61a944699f154e8c5282202b34c4519b8ad4eb2462a7c47a6e4b4,
  0xa226486891f614359e23b0d405134f2233708aaeacd8088313a5d265922dc9b475a2a599ad4107474dcea528cf469152cc5e946a090e694eca5a34924cc8099f,
  0x864a024fa9f4b5289922a4a5424088144b3450932c525a2beb35366e67a9e5363ad126e94867c8515c4b3645529a0b2459a9a624fd57e9e1ee8f119d95f40450,
  0xa9c3d911529f3299bb4cafae611c4eace9e13a59b24c525224e0ab79b90d51c57d9282a973726e28246c3529275922cd42837ea8c5fd2586a2240453af4c359,
  0x4d3c4ea52434ad6496f331325e94a59884912bd8092d1f259ca60a1119da970116650ca593372de27ca71924fa790e2f8f64c49d8ae4fc941ed3e5bc049e8be9,
  0x3248aa5a2830d6
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 71
     (br 131
      (chk 8 4 2 2 4 15 (p512 [
  0xb4b89f31ccf1726913aa118e18d3ecd4190b4ad56f713e26d4b13e4ec647a8cd4a54152e028c9a2b5378cf0cd2554b5aadca115f5aa329f418b54b947455a703,
  0x13331acc7c062a4bd1585b1c3b8c6518f64ad431a65090aad19a25e63829a6bd1325ead495868a837397a7ccf0ad10dc8af480ad46e25a6cde0a72f4cc8094a9,
  0xeed326680a1613326d7a55b362a33499a74a588955c06129705ab3c9fa59f6404f5344c5106cf0cd53da6779990d9da8c1de669584bcef330ad5e9ac99a7e122,
  0xa7a5eb3ade2796a425018ab34c3a8e256c397919444a3cbd15858ff26cab2dd87998ab2dcc329e4ebfd2b42c
      ]) (by decide +kernel))
      (br 81
       (chk 8 5 2 2 4 16 (p512 [
  0xa294c98aa3a464834444b25e21897a0c96a516acf13b41a7cab998ad20dfef71862da6e52cc35281d5655ab3d062e45493b3fd9a9b9eab51e419ab99dc153f03,
  0xb961d2c64cec41a7d8f151f23d4693a9471f2bbabf15529331dcb9a05372b888ae4b53d53e1dd56fb19e4f9ea25ac933c42e1c3d666186c93d53a4f86bfc9ca7,
  0x61c6427c3427a7e9634d37090c54ccb52e4b6a6a53a7699c0440c15fa5cc3bccc8129e131d19266854bd4325ea6693e1a284a714a4493e50ae466ab5f21065cc,
  0xf94149893713eb97c8a5d1ca76389f1f242a750133ccfa533d2026d86bf47c9638c85ab3cc30ea
       ]) (by decide +kernel))
       (br 123
        (br 85
         (chk 6 5 2 2 4 13 (p512 [
  0x25486166bfc8ca127fa7c51cff1f29f959332562f56a894dc3e4d317984b625f561ec973b94c8cdccb3905a79475dca6ad4970fd62992a929c2c3157785a6683,
  0x5dc572a61a8abe42d4de3ba8f0523
         ]) (by decide +kernel))
         (br 37
          (chk 7 4 2 2 4 13 (p512 [
  0xc1e45e998ee532022a63240485b44809528ca94995a8f2628fd4bc5eddc9733e0a9b064cb5379d8c95dd472d8b9cee5e29b1c348b563952832de2a4c72165ea7,
  0x1fa98c64b5a77112931516a668263e4cd31ca
          ]) (by decide +kernel))
          (br 86
           (chk 8 4 2 2 4 13 (p512 [
  0x52f54e7b1f2494f966972142f95e8859f23db1c5729d922a2c93e45eae54b152ee2d481a1699aeed31a65a8b5818d32d6665b4f90b29c9d9fac3d0cf629d2f11,
  0x25425a8b4a7a5e9bc4cb4c7e96a9b82852b44f92e4465a25c96b051f29897230c24b69f0b9989f23e5366495c3b877668e63085097ad1142f917a30c253e4b8c,
  0x16c726c4b96c358bd2d5363717cbd8a1324c23990c529528197a46454be47cc
           ]) (by decide +kernel))
           (br 138
            (chk 8 5 3 3 5 18 (p512 [
  0x29f00cea15458ad34b5f29499a335258885ccac4ad968197af98c8c74a44152231d431944531648b932430902f9868b53fcc94142e47b27ccfa58b54bcbe02a5,
  0x4ea96485ca163ead45aaa59e1a682af53681080b4d4248880826a12029594f055e8c510962a856a2d4d31bd522031d1f31912bac8334b550a06c5409fe88c157,
  0x25ca75c98ea118e19e37be6c2869c65626b2f7f8912d47ccae0615e16bd06f5c99e2252e4d8bd539d4222cbb08c917aa125d6a2d54e7b18e5385ea9c5398aa11,
  0x66a849593ab531467aa452d43050d669719297257c9439a93b8687e9bc5a5f27e86f
            ]) (by decide +kernel))
            (br 136
             (chk 7 3 1 1 4 12 (p512 [
  0x7a866e1a7339d8d35dcc52d5365716a2bc2c33c408d7372da762e4b5335fe4ed6b8187ead4529527ca0c5eb4e169f27634e1613e81ceca1c2c65a5d6a25d4e7b,
  0x11d16a2a4712d52e4dccc6789b2da9e9d8689a4b52f5fe5ad3b19aff33e0613681ccd3b8e98c66952698448f967aa46
             ]) (by decide +kernel))
             (chk 9 5 3 3 4 18 (p512 [
  0x6be45e98a52c042f5424b99afd5483e49d37ae4a72164bd2b2d8f99da7c0b98ccad0b2029d6290a2859aa56389f33d010f64d59e4da5ca51fa4d53ea6b156b1d,
  0xcf3dc142243da94cf6889733d930d5ac2c7f9a6202cd3e542408f91f2cd2754a17a4ea942b93a66a848089d66a5c828834ea7d7214a4e8f6c55388c9a61c57a6,
  0x6792e5354c3467840b3d7a20ca13f44bc3f66a5369af44186f4eae53e2f4974d9931ed4e2329f12b0ee6b37ae4a7638cf22484a52fd14d33cde2953e0f50325c,
  0x8b941a7d4a14b2f3fc4ada65aa7c5252e7b14b4f992835385293e15d22d30c5809a2b50cb254a795b245a8914057a25cf94c8c93e50234cb54fc244ecb54f936,
  0xe4c8c94bb2cc75a86f06fb9d34cf19ab920c4d59eb54f882b4cb525c9d4d834901245f26312f349f26f0c5325fa4150ab90c6b518e5a9a64b8da7b1a65a8b55c,
  0x15fa48be55207b2852f4c58a4fcac508bd649a30540c338fa6393a4bcc7968fd4a552f92863e4b2d0e5eb58f99989d2d6070152c641d6621bd2e2f58e1ec5319,
  0x7aa11ecb56381bdf23db4cc718a3f59e80ad42058a5a9a2b94f8ff27abd1316296a5e9129f26e309ed4e2f4c92024d9bc1156a972244b6060cf658ee2f696c52,
  0xa733d7a31c315f26f3fd3e29d02a102e96c834fad433d3ea690227d4d5a94e7b18a33c4bbe53a1846492e37a757225ebd1144d2850319e81b2c4ca6d6a1f24b5,
  0x13e2f49fc9be42f53e4d8bd53c144144da74
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 129
         (chk 9 5 2 2 4 15 (p512 [
  0x29f24b4d388a1b470d3529f337668cf14e67adca54a937142913f44ca54ce33c954baa47a82552eb53359e425314553309568a5c6699d3a1064b92a54b454eff,
  0x6ea54d869be4f54950d19e2866709172509a70125699907110b9424f96293b52d0980cdd3ecd1a23468e9b8bd7c82714e4fa843e3d49d2224da5699ad4d31025,
  0x2dc97689730505ea5cb768c443d65a994aad480838ccd375e89d294f94c90520a5aa83150cf95a77110892ba827ccdd6e22ab514223a57449f2bd1f2991f269a,
  0x4a51533d6f1a227c9b86d3c3da673711d678965ca1a32c69a9cad2668e2f66f4b3c8cf136d12c286bd44ae1667a83470d19ecdc8ca8f15828cf4743c89784bd4,
  0x93b4b6de94d1c15cc362a0229dea4e4cfadef91fa9729e4fd2cf3371721c8de5b8671d86b2d8a7d1d3742c85dfc5ba9dfa19d229513234d0b315ea42c4dd3da2,
  0xa721686c1427d4f3b2fe29efd3465620b199d
         ]) (by decide +kernel))
         (br 99
          (chk 9 3 2 2 4 16 (p512 [
  0x521264cacfb14e998b9529924b14fa3864a74c5294a7979ec7aa02c34a8bd3f48cc14a094e38925224a75e8d31bcb5628c327cf5359314ae0a3d4fd4acbe1715,
  0xa7698a738b246492c5694a3d5863f4b9b145aa7cc3af8cb319ac5ea0252871275336490d4d65acd9794b19266d3c3344d662c93e453e6b01a5cbe0a324f5294c,
  0x4f9ac4c54d978f925d6bb7c161228f6f4bc629a2bfbf4222c94b9314dd4d264f7094ac2c9a94a2963dd3e5628e352fa40bd4205691a8a7113194f96a52b14224,
  0xa5229a629be66cb978a3866d1e6694cc657090f93d50597852e627c8989eb7350caed8e52bd93995cbc69af77f7ea661a34d252f91926898a449f2791924097a,
  0x93e0a512e32a7007b174b58d0d8cd1e5e4bc4665e991924bd2e9d17228592a7948669aca723260c53c3519a5cbe02fd12e3249d66a0a314a74ccf90de58ca780,
  0x1ad29255051052d5a2c526f012962334ba8
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 2 2 4 15 (p512 [
  0xf3348ea1a33cab5499b4b252d37e867b352f19b1d19b1119e4d49ac750d5a8b529cab54d2c47666d384834eef334d434ccf202fb30e66a5c344d69286aa62aff,
  0x332d59acf95899b4e162f4b917a568bd3190b3d84ab2586d30b92970d4ad92b5172569099a909958989023aaf4cf869332b49d52b365f152664c59f1ae0223b2,
  0x9792f9bc36964dc9928f2b4bda65252b2664acf997b4c978c95a9a6a985c24202cd255095e95a5a956334b567852be541bf8cd1ec2e5a686a96f91fac302e4b7,
  0x193294745ca572f51e16fd16a668b567911474fd2d44ad9b477d919119649a2b5334a1a5a8cc765e0aa6889e35952b504b4d59e2a4f919ecd97c74958b533501,
  0xc98585e9a2a52b53a6d0cda3afe1421756b193348ec065e4f4cd9583de1c6797b4ce0261cbc6487b688cf1e553190a797a029bc369618733192bfa5ea7405a6,
  0x4bcfb25f0b21701
           ]) (by decide +kernel))
           (br 153
            (chk 9 5 3 3 5 15 (p512 [
  0xda79414043f49ea58fd9aad4205f23d45caef7fa097f4d542d319286ace9a886a6a52b4cc927b365e09e80b346752c5049f668c93d4669ea9d27c3455cd5ff15,
  0x3c9521a4a895a5ad49d8f5142f94052a19c86beccb9eb4c65a0212b77262cb69c243e49d0fa223e4f5444cb278b732c1f2ac15d3665a768edbc325125593df6c,
  0x4a61242e5af91fa212c52e5f31d6999f19e3e4cf94c3469a5a435014d90965c759b2f29619e9b32d3b6696a33c4ea025a87c37c393b5fc9e33e560b5b7a56161,
  0xdbc6767c24669a619e7eb34d3cf82d54e95338954b50927bfc19d9e4054a284c97c94d33d0b1129d93c32d9e278cf095a90d129465ea4354d7ea950913ba7827,
  0xc528b534cfbbf93d2afd256859373393a2a4cd19a4a511a793c6727a66d351242d5914ba78772537785862b2d4ed32740b6659fa4f95b35f209b7db3466a1665,
  0x10142c7cd6417c898094f95b343e622a7cf4868f53166e5356a09f4f1f267a1627aa4b508927a625acf4f259480c744f1963e4a588cad9a404cf2d4958cba799
            ]) (by decide +kernel))
            (chk 8 5 2 2 5 14 (p512 [
  0x25a34d13e558ab3a94e52d2f94a22f98492b1ed630b96193e4a4b95a8b72f14b7ed1ca3a5e435054d56a414db6f8a88117a95a6e48a94b529cab25637a54cf0b,
  0x2f51e56f91f2b9aae12a72961ed2b0a56193f2f297472523ea3b3727814a618f655dbe6e95091869fa448c32d4f54fcbc61a8f05968a90fd4493c2784f9ec88a,
  0x5a8b53f49e338b519d831ad36572327ca57478acbc4158a5c956324b9528d10f30d4495161df209f829ea4ad3c1b482a7d8a64cbcfb8a8f506e339b45b972891,
  0x52df70131461993c381f0f91baf68ca134fa3cac4546f3fc7fadecb22ab7a3cec5292d619962c66b253472962ba8f2d28e13f4b7cc258a3d4b91eacb3e49b4ac,
  0x1fb0d464968b7
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 123
      (br 79
       (br 149
        (chk 8 5 2 2 5 15 (p512 [
  0xeb1492b35578f16aa58852b8b943438d9d2e3350d2e4f927466933485a2971a23e4cd8482c3457a5cc166ecf0b522416b0d20a66a520b3120a5263290a5da2ff,
  0x14c7a48d39287ca72d15051d4966ecd1675dd3b9294e424409cc4c9052d4d66f16d722135760d732122e5f2a6b44416323f63a55e12c52127cb366e302548817,
  0x429bd649d94ea516a2d48d294a7638bd2d53a11ab516a4eaf66e4367a414b55cb445496a82853dcc53a93574eda63455126c8ee4c1bc877360e6ec51a22b5724,
  0x13734d4b5b4699
        ]) (by decide +kernel))
        (br 157
         (chk 8 4 2 2 4 14 (p512 [
  0x7a9a4cece11b4b9b95b0d25b11928a91528125e63a847ead498a1681afb050a58296ab98e9113e4988f9a1cbc5cc0e2ac509b5060a5a9a22845ab1d062d52f07,
  0x88653448ac34b4bfd9ab5141295a28192526f0b1a266a344959a5aa034382882b3542b9066be4d11a2b5358b7c2d152d68611ad12d506c72069990526ef92e46,
  0x12f4747c99a35a0b2519a23a92be51569a0b0d2029294d66a2aff1154ba1a8294e9d19e52867c3505909014947b8
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 18 (p512 [
  0xa5ac2d6668c9094c4b5466165b19e7f85aa33375856f85a0c66ad62d5195c9fe978885cc94ff444538d15c98a4950342d02b52627fa0683896b14bd85a760b43,
  0x1cfd2824266a3fe7a96b456a202a54c48cbe47c96a8c84dcde0303212152bd3342f8df0b50a4e4a4245aa12d11a29b908cd25af923266a627ec2c2d59a67c1e2,
  0x698fd414a126a52a0eb52e506d112d86a129888cbe62a5be4ac5172ab883d2e4acd85cbc629a280a127f9723446294e8d0a562972834e89bbf52d2125ec2d8e4,
  0xa1ab7a025055db690d41662d1b98d3dcc5aa5c54972838399b0a4b148698ed18ca4a24e0f4b5fd5f9989734d0916a4ea664657f3593606b8cdcd0737959204b5,
  0x90d1a27c9731949506172f92843e63a972985e71ecdc645e8a531ed14192629dbc132d13371e4658f41b4e6e283194045263280824aa47d505f2c516aa0b3463,
  0x11070716acf04e931562d66ecb9573e4494b6d75771389f6b2bf7bbf85e8b9b5cdd9e2e4b57f96ca633c1bc92a3acd508c56996b3724aff4dccc6889131cb537,
  0xcb4baf9fe09ecb94d3f51d42617575dd7b0f9336ae5fef6a5a075f042a9603ad4b9689f22e59acf20255bfc629725199a14a50cb5015a96d062ac426fef91ff3,
  0x6f08caf4da8e96c66a5ca616ac9dbccf4ddac9a97a82a3a969570d6cdb5bfc7c85ec6525858f90d72520298a122d3594264b8f3fe970316a41d374b8b5232972,
  0x2f4a49324d854cb4a141b44aca6a5e8831acbd2d853498f91f25b14abdc1c9484a331d1a209eb44c586d653196a3b111095aa322f3
         ]) (by decide +kernel))
        )
       )
       (br 85
        (chk 7 4 2 1 3 12 (p512 [
  0xba524645e8ee6d247261936917a774e8c5284914b4b92f552f90ee5ca0aff9585f5717c8cd7f88ce06be1af80a134f19aff41cef335cc335f286a9264c2d066f,
  0x30538697a90a6641cdc4dca724286a8e69505fb2b087534a595a6625d3319294897498c32b07859a570d12d4dd668aa66612129d27906cd16542c930f72d0e63,
  0x3f48
        ]) (by decide +kernel))
        (br 55
         (br 86
          (chk 8 4 2 1 5 15 (p512 [
  0x8907a1d3c524a9429965ecbd8620a66b4ca94987c99acb1f26686b4ada72f4bae435a32a191532dfa4b884cc52b1ac9326c4da5c69a95a24247ea86c725d9aff,
  0x2b50cee1a296d5cd72f2e6a1d7dfa41c85a4a8eb343e4cd659431844b2348e731926299b1584b1c65a561f2bd0a57e9dca23f48d2d44696b09a187cccc4cd926,
  0x662144cce65a8cacb26c9b9a2bd97a5c428ee46490b0c990254b65e85b244bf563b91aa1828c519a8590a649427712c5298a3aa35f2324d119212a0bb99a2d19,
  0xa3a66d307b41c5fa1885135691926135a74509526996a68854be47cb44b561868b354a1a2d35ea6c7e99a7c87caa66e33466a0b2f86a4ca1a762760e17af9336,
  0x1ddf2c92f4d123482ad4
          ]) (by decide +kernel))
          (br 77
           (chk 7 4 2 2 5 15 (p512 [
  0x350561c85a2a50fd47481628d13f4404ba68c65050897c901485252e8e224af95499a334f98ecdcff5e93252a84808a521c8693257668a5174716885d1c5feb5,
  0xcd30c272642f4c57ca030709d4dc7eb357a9708962a0c8c8650c39bcc44ec8465986817c8a90cd7c98a672660225e85a06c3334a9069c
           ]) (by decide +kernel))
           (chk 9 4 3 2 8 18 (p512 [
  0x54c95ea1a68c842f4cd658cd3259e4de16958d197bf552086c04513593ab9172959c4659fa67a2497a2a9493367b344de56d15a9430b9549acb534c3bb0dfe97,
  0x7308c93b91a0c93b8f235be4358ee8d67af4d154a4c97a5626f2b42d9e50d86316b784ccbccf19d3ab91dc4ab354a21c8caf4cd32ca550852992bd2e4cd0754,
  0xd33fc69a3232505193193b891324d6c733d4a192668ee83b1c3e4fd648c9214790d14050a6b1dd8ea533cae91a388ee0e21b97d9e9d5c8668d67e8f921a7fc55,
  0xcf62d48d1dc5f83d0c2d827a1986b9809af4ee20f43af89c9a32b4cdfe0b1865a8772e50a2f4e26b1923259a3596a834eb1c0eec77c9a24759a1f2c717c9d8a8,
  0x5234b9429ad4a17a65a2a4aa622e4773a8d12e4cb3587eb24d144a944559268a624c50146512a17f8671a22719268cbc09bfc649dc6897c7c94a1faff2f8a51d,
  0xf933a8680c54795cb1496a6a8ea1619319808f94061a2574f57dfa89256839864b4cb2665e428952f4851b48e324ee750255e96a2e4922f4d1314b52e8c3344b,
  0x564cc95c548aa6a46c1cc2bd2d41862a8396a89508d14ccc30b9bcc1c5092a668955ecbc6590a18d7a472669b92a5f1864157a77105809f22562a2e695a64670,
  0x5bca5325f29097e861747112a2e48d548d152a1506314832a4b514f7ca422956b42dfa2e60a850895c96a7135a744259a125475f22fb1466b24c322a958fd18c,
  0xccc5d142bd325f2425a234d013e4bd2347c877234ba38b261a1f2c923452af72f42c7c98aa17eaa4205527e8831fe9aa061ee1aa5255925ead448499a5e5b21c,
  0x3e52f40d0742c42a0c33cb962869
           ]) (by decide +kernel))
          )
         )
         (br 39
          (chk 9 6 3 3 5 16 (p512 [
  0x534c99a6e9da56fd14152d319996b5844351e6e4dccf4c676274b32a656d113b25a82b3cb386b3416cfd8c99b434bbfc096853143e59625b245aa66b9af65ea7,
  0x613248e8708e4199d665cc3ba0c20dfa7361d3c17a94b469614a64b466616b32d434383099a87238cf2dcdc83598872245290e5999f371a65a96c5aa0d36256b,
  0xd2c5c8cb2b68ad44192e9b941414cb95b343b92e5aaae5e99a3452b334b69d20a42ccb8482e56a4eb46974359cbc20cae25852ad4ad438833b8c9106571ec658,
  0xab5360ef0d2de276322534b26d2e82b444cf16294694547732e1a42e62c9119415a343618849fb19122908857e8fd8ab244b9062d9794260a20c35a1a16e4a94,
  0x27ccdc9ddbd2e5b17a9b8b9a569dcddfa99886b4498bf45e9dc3356a5e96c2d6df3b6787cb247c99a8716a569ed9634c46552698aebd0bd15da24c98ab509643,
  0xd619368322a2e5a26491910b5c90b40c1446692468f6d15a90b1478ca578b21b6f1a2438f641cdd3a3f53316b2d16b0566a5c9598615d472cd374e8a54d9471a,
  0x15a1c9b0b5336162166e10a9
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 2 1 4 14 (p512 [
  0x330c861a2b530cf61abb5a86271064d8c998ccd032068a867468f73b1525a99a23a279b853bbcad9e1a64710c4493ac30a63356687053b5a8666af69598cbeff,
  0x55c92b671295a8954d5f225ab58293513b09eceb99370d415a33795b3c66933238b616d430ee59a862db458616aa734c671861c42f65e9b5a9a6d1334c60e26,
  0xa1a66388f681b445c8b94a5a281c04cd216829294551d669a21ac5b12c7b11185b3435b445e4cc8d0e25cb4432b350f0d5a85ad2d3b115426322d52182d1c345,
  0x868a5c650d152d11f3095c94b6190d819194ec2e66343232848bd4c5fb378582e5fad10fac90d1424f94d6328e8c31f2bd5361a9d0b986b366625f2117a81c14,
  0x57224cc35e82992d5ad31f22b4b30cba5cad338690d4cd018eb344e97f4ac30dfaae94a9d6493166c542571943486a5b594ec949fb156497a3199ab50a5c666e,
  0x2594ed1324cb282435a25eb0c65a1c4e8c31fa82b2
           ]) (by decide +kernel))
           (chk 9 6 3 3 4 16 (p512 [
  0x3157528855a866a7566518d131499132b5236764b16a630d1979861a2fd3e485a06b33253a1fa46ced46194329746766b3c8698e21ac32d5a25199a59bfcbe83,
  0xe8a16685ab15864d93b2cd461a2a52cc2b986b5276a3056cd3387e885a948d66accc33b93b0b533592b318a285fa2e4a1699335a8508fd5990262a7462ad436c,
  0xb0cc79ab44688d1569522d468a12ad2a69a196c34ac930a961926771268752c348099230ccd62d434d65f1510e4348e4997aa720a638c780a1b1da5bfc8a9a24,
  0x11acd26e216f6a08536499b330a72f0c928d72298772d5373b24a26e76658cd21c5f9bd0c33e120cf36d9d6b688bd21f0f2b2d82da6280b1c5a93133dfa9e882,
  0x916a9b30da266cdc31d926692114ab5998672a4214a953986d115ccd9b8c70774d98ed1335a60f18e6894399881a9cb5b349330e6e4cd3b4dda65f238c32cc9d,
  0xa828b52a4196cf54accc328d9221c3ca4d9a26ec34bd3b21aa314a4342fa944dcc666818539db44cd6997b1933b334b4a763d8c3136d1a799ad34ac42952698a,
  0x9c42d3bb78c32d451b14cd9b8b5a58b528c8626c968713a771a22d459b3462c045e972f95088ea2a8c96ab34699225eb3314c95195cb6cf20654922434cf2f56,
  0x98c66862d67614c5717cc928c51ad66623254ae4a5a1a03d0eb3959012942966e61ad45bd7261996599052850b2d66e9d133b5a76a30c95c9865188ccbd0bb79,
  0x839661214045cacd4ad11018cb250a10a5e9194ada6c98a99ab516a6994b50ede9b9431ac689721857a61cdd6627452a84c9499335196c2f99a3d8ae17c57158,
  0x3246d59a664708a99af95c95a142c532c5293b62996454fd32d5ac95384dd4a6b28586d311a99a8c429423f4d161996499469d18652a3a
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 79
       (br 129
        (chk 9 5 3 3 5 17 (p512 [
  0x7e4b4b27a858fda5a5e033707aad582668f52d49089726d82a1a0a4459b3b8a93752d054f4070dd4eff046ae5f23d4505eb0d19ab95a8c53e54247486bd52f07,
  0x217accd4e0d61b921ab89d9312566a7a494d34646e4f6af0b29e5655db793d28c6e4f6ae19ab528450a4c5a8b943a9e433b1f29d8fd4d4b531632868cd50cb78,
  0x9ec647c9194c70e4c469be45ac249f25197214e8a1086b060aa5c2c3c942698c12e47d24dfa3e64a7a8fd496573d050bd4fd609a72124a3048ca42837e92b495,
  0x5f2b92227c9594961235a321ea5ac64b7c360ac519fa7882c657f44686119abc149735a4c445196095266a261642442df27e96a2e50e4cd4620d2d34c5aa66fd,
  0xf8aa7ab982cecb791a8890d213254b59a425110fd24d8269c64446df2d29a7cc967a0fd6696b11998b520c4652535ced335190d0f5418e2c1182668f59eaf423,
  0x64f42e4b641b3d1a2a4bd3348cae49d08da58cd9e941465722bac14ec04c391986bd56a40443c654220c85a56439370d6990b1f292dbcb6c34a1444b792b4656,
  0xfb0510b055e0a934696a6b0f8ae5b5ccac2daee5183e4793f696c128d063351d57d4d4443366a528fd8cae4a590e51a756a21cf933543330b78f286b069609d4,
  0x1192d47921ccd16f335069d0f93351a679053f525222cd868fd1
        ]) (by decide +kernel))
        (br 81
         (chk 8 5 3 3 5 16 (p512 [
  0xb4f5609732153b549195cc565e0d3448894146b2762acd7f8f5414a58d13f53a86ad59e8318e4bc88d9d631152f8c765c6299a85a5d5c63a4e6621af54067707,
  0x360222b0535856c55f6ff0b97e98e69884c35154d4b6306fd42413d6f2d95e6e05f7ab04b921a828fd4d498c263263e4ac519a31dfa4c55920612336df01035c,
  0xc516acf8688ebf4cf4860a4dcb91f3252671d21acf1337d91a9d84884d2c2d613575bcc7808639734b11a5a847629ea6b34c57cc7998c79dae7a38acbc0fad1b,
  0x8e9158896f31c4f01182bf8c5a4bd47a96f425264d41f3094b6671d1f3256292d425211fa84b14548c2c180cdc7c89993cc77e99e1f292a42d33f49b97292a3a,
  0x424fd2e43463a9d454
         ]) (by decide +kernel))
         (br 75
          (chk 9 5 3 3 5 15 (p512 [
  0x54f466a763ee2a336130135bfc688cb1c4ab8090585882c2c5aa0a68c059a2249787142e66c12021d56acd8a8d14ad1911225f337ac5459d9724e9655c061307,
  0xf1f6484cd8e8cd1825e97243298fd24c3d58266d0c49bee2a3d48ea2b090f243bec3d4cd4994e022150119a7ea2a25afd31d019d90d0615ac142484bec7a99b1,
  0x9589d4052b5ebe4a0a02969a61d56a99b342f4c29696a6691a2a4ad2d460a94fd4ebd419eb7a95064487aa0d015e8cb3045e94b2d66871568f53356a5cc362b2,
  0x1c50b15231b348591923a8cbed41a5a6652d3386bf44cdea5c9a2093668f5359434cc63acaf47aa664216a7e88d669734b31ccb8ec26021737d0b92b45ca7632,
  0x47da1a1fb855a632434fb32e3b090f99090e4648cae61232c9dbf4cd86b3e661971e612f52d4b90fd52895c145cbf58234d2b66c84304b99092195c361632c63,
  0xf5bc679f71d17b1984c2c476120f2fd19a8cc271e3f59e4f5050d15bcf9a598e99c842f5a7117dc04306326691d4661214a9bbf4cdb28fd31c3354a9a8d38ec3,
  0x8694b212132b464c7982223214f426b2184d2dfa2aa3093d546970995b3c43860a231d3e50d4adfa25ac
          ]) (by decide +kernel))
          (br 138
           (chk 9 5 3 2 5 17 (p512 [
  0xccc76088d5490d84bd462a0a67b34bd93548667015acbc9aa22aa89e2f4aba5a50b04cd7a9214d4a4a6b578090b1ad4b041a779b99a972f1eb2121680c158f07,
  0x4e4255a43b1da62aef93d4a11f25dd4f998dad314a5e9ea404f52b4d62b50e66b1e5a5bcff17262828527314859a2c34f7c862a9602c78288ca1ac109d31490c,
  0xbd14ef90a5be4fdbba344091a142355e94a2355a5d18a50a1d8e3d442ca7486ea62921a5c34ff1ea205f333276424305f37f5de66284db6f06a30c9a4754a305,
  0x25a66d2e1b2b24231d0d4d52166850b3521608bd4f5f6504b3d2d050999a6bd50642f5036dbd4f205336996a82b3676ff08d869570927e9025c9868328582182,
  0x793d6326691d2df694f5a63e4b9101869573d0c713d8a877dccc7e99a335563354bb094b26a888fd4253a8707d6289366c158e25a4f10ec7216c7aada61a6cd,
  0x1351fb0d
           ]) (by decide +kernel))
           (br 132
            (chk 9 5 3 3 5 20 (p512 [
  0xb464689f266a745fe4301ab89cccd2113a80b358f070817d871222813144ea1a40bd56a435074dc90a053160895a96b546416d6afb43895cdc2e93740ad59acf,
  0x8e9e8fd3d4fb2666b8caf48d13a5a98a9e8bd55cb531cd626ca166c758229630531859ff374bcf633555215353d4308fb3d4d64299ac114d9998f3144c045a92,
  0xb985a4c7ca9a3d4408dc2b48d9787e91b5735c64876084bc6b21ce7575a92b668f90cb97a4266ccc345254cccd4766e7dc2d8e9d18e668f5909191ac3fd37999,
  0xbd6660a99bb4cc71ad05032cbb3d415a6639055c8d11b4cd46cbc9b8ad133b7cf582fb6292b1bc336de2672b3ec47657931eda629d0563cdc7d8f266882cdd8e,
  0xb37699ec508d67da0a18282c6499c765e34431d7a3f5822f497b05eb334154e305214bccd1199bb4c4665ec785a24215824dc5697b2f0a97e9e47d9ac9793763,
  0xbd210852d5033d86b04868f94c505629b5a61f232e5f334158e13760d5c25e7cd5e6ed312f9bb1c639579be4e16a714e19ac1919abb2695cde163461f735444e,
  0x2b4766f110f9474ad4c6670d608f926288cad051355cc2c5084b6232b4650560a633720a34d2b7ca632f36b145bd5728487608af94b97d5d6a266c524221e664,
  0x68a0aad9b972c117a4d8c12655a1567dc45726d0fb9998e132cd10ed323ac79b899c952b97895cdc2f65ec72194f27a99cdcb91726393397c7463834eae63a0b,
  0xcd0cd53e22bd19a5eae4334d323a
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 16 (p512 [
  0x3486a75a22c2bd7c854c359b2117a10dae9865696a7aa76323e43a93b194399a3e63a24cc725a498c17a9257ca744761a7da9e4214a294f98ca4b0d7ecce5ed3,
  0x61e7699a4e43017f88ca4c284833e4a5929830b27a3ea9626f3d31e321a35192a9d1d23a8c87ca769bb442f61a6195a5a9ea3ed0f1985cb486a967d90517a52c,
  0x50656c7616cd0f92964ac7a228ca1c4ce162bade2670d0ad86a623464a95a3b0b66cb4a590118f5f86a222ef3363e57219b8a6a832115790c744359a2fe9bccc,
  0x6162325acccaba67438092b1a27aa85270790b1c95919438cd19b2b4f51916a52a1e1a6384ea02bb99b33968929f30b435194ad331ea8ca4b3d23a53c80c9431,
  0x1ccc8c9257e919a1ae74b97898a4a8e8a77dd2cab4ce6f012ae95a962e4de18299a4c89508829729cb456a2d50566c2c7f996214f92f4cd1f266a247c92f82a7,
  0x99793b0c15aa74937fbf466882a5a95c2c327870c159cf266c7616a7a574b58e6e1bcb5334870a54c53792c2c6ad354950da5a1701979fe3ed113fc4be329d04,
  0x32cf060a9e22a095795c8452895d5d833d25616ac52e4c12d996872224ad5d2acb533e16cd9b8c519e68c6455e32c1334a0a6ab51f6568a13ed82668a12956ab,
  0x9bc0441e027a99eb5216ab20ef91a242e1a4050b9e87d87c464cb2b4535ca1a5b4399a2ef1d2
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 39
        (br 81
         (chk 8 4 2 1 4 16 (p512 [
  0xf4f1337d869324ce1ecbe558a3cb50323456a0e8a9034851520d930522a9d9364189b60d82fd23af54e8c92aea5a665b0cd848954d6962d667370b32ba0d9eff,
  0x7434a2aa72ae52dfa4353366b3e761830d14f2118b092120e5827c862b04b94ea65f72f28e2127eb466615d47186abccd8a1fa7ac34b319e2a1fa60a4af54554,
  0x435eafd069609fa505054c5091eb0d3f6e7150d63e467bd5492e6e63bc1e96314b91aca599b5705f69a8e526cea596c419de6633433b242b883574812b66635a,
  0x52c3e506a5ced7303891ab52cd07074dc018a74b5a651d2913767a52435eab516f94a8e53b4c678ee3149bb3e5a33d29
         ]) (by decide +kernel))
         (br 127
          (chk 8 5 2 2 4 13 (p512 [
  0x79865990c4d9666b4e89092d889378ebf47d8b52a59a235930919254c54958549adfa8a96a344c341d2d9e1864d9a641d1c4ed4a5ab3c2d68f1513667cce0697,
  0xe87eccd03207438a8a52dc3796f330c62a481294de5bc54cf4d86f33cb7a0b9b3372b4dd661a6848f58accd568913b6989b64886599560c399a6d2b1dcb30a6c,
  0x6f0f534696464a5ade76cf1365999a7ac5606172cf41c8498681b4467881c54cf64bf42ada68199a5abd4424d15a8c9345a69b99a74669fa8187eccd2b1a7034,
  0x16a2656f4b09950d6a5ba973b04c8eecd848997e9873326c7a94b1eb374ee42435fa52ca3cee2a4dc9b95c4d99a699874730b
          ]) (by decide +kernel))
          (br 75
           (chk 8 5 2 2 4 16 (p512 [
  0xd19ba8e12d06fb26a61cad6a13797a1694bf4585297e96b2d1fa7cc7553091eabaa667e8c94c4f52627abf45ac265f15a58538c90e48d9d863234c35a87e06cf,
  0x642168ec256b2b1facb0875a8b5214716696e6e3d48c86555d12d071942e6e3e6532f10b2a66eb3a8e23a85cdd4741bec1254e1fa4092196996a48fd525eb2f0,
  0x25b2513150f5698b55e8a5b04d11a6998813f5eac925a9c3356a0b52e62a95b347ea55f63447db4e242324d1b3cec5b5abf48e921869eacd0fd8ca5b15978f54,
  0x8773d53a1f4ddfa13a5e87c2e53afd69883192c32ced399c2c40825a0c958686999b0512d34d826696af513369966f910a7a97afd4e8b92cccb1a663172408b3,
  0x50ca3bf43d68eb7b4c5e9963eccb698f55a87dd34f92ced37eccc2d5ea7c9313d494
           ]) (by decide +kernel))
           (chk 9 7 4 4 4 16 (p512 [
  0x787733d7a948c95690d34d4a3156acd999672f2568384cd4a0fd4845d52c2d334ad3ad39781217ab047ea42f9344b78cb1587ebd496c969cbd035383b599565f,
  0x365388a9366794f0d648a77d8b91069b085678c68a97aa713a4499e5b1ea5e9f6455373b5abf430c359bcb6538872249d0f964a9d96192a729ecdade279db4c6,
  0x8d22a4a6423d5fa8716342c3b4de42192f5215faa5538c54ac62a0e456de5856fc79492dc2c3f58a5c99c849fa85a1d86136fb5046f52d49484296cf53b44419,
  0x25a8e8b6292b5336123340fa4e94c9b5b96ca7177475facb7d894a228ea8ea71095bb36573799b3ca3a427e851ef77332d2b628cb51d2b4ee2a16af50fd7a95c,
  0x5456c34b0b352d6e53cec8ab0f430a72367683a382dcee5ca76cd0d184986b51925af0e3e4bd136298954689b00c777cadca77d87a9a2345724acfb94ad69747,
  0xb4392a193152948393a44996f55a89b4eccb18a7ac1da64247c95a9d25285a3a8921a324d37c8fb7eadc8a9f6ab66ccc9d84ad6e6f20ca5d0d6a0b61f16a538c,
  0x1b256558f70b41c4d8c120e95a6cc34e8b3b072b5bc5ab0ccb628830cd3061a2653ab30b53061ab7b0e170310
           ]) (by decide +kernel))
          )
         )
        )
        (br 127
         (br 83
          (chk 8 4 2 2 5 14 (p512 [
  0x187c19da24f57a47a591d2949591abb8e633b3cb518b4ae425af3e9e98c2d41ecf9ed2e1462ba8246bf509286cfa964b87954b442a56f2b8a3338cf4bbd50703,
  0x341f20d2f4cd8ea30e64ed9252864942fd18264c14a31ba669e864b04a34cd3d3399f2326706b069b2a827364882c754150821e1c6719e8a9eb215487a99e6b5,
  0x2a24ccf25e19f192d4c9a5bf55225f335bc31da29363c3f5825a98f1fa932ad7a19ec1a4d2e12972028493d24e6e3d506142c90ce19e6b0f8f541bf464c26962,
  0x978849f6c131d262a501097ad506fd242c79dccc38a324dc88cecab24c2e92a4ed332924aca50d60d2cc77e8f54f5053f4649ea28eafe2e774b142465ea64cbe,
  0x484831677aa5ebd850a4e963d5213f48394ced090ab7ecac54a025dd7bb1833b050931e969e8fb
          ]) (by decide +kernel))
          (br 129
           (chk 9 5 2 2 5 18 (p512 [
  0xd42446b44f514a6f0a120e424a883235ea84aa430c8d2769b7e906849eaa314611b294560a64b34ce20ac13246b21c5992b2ce3aa08f66190c0d6b32197d2e9d,
  0xcc8ca8246bd464a4b05b78a5d1d830cd34527579b8c12ce5626ccf1bc50bd4cd34435936870c9689252d6136f1ea68846d5592988a6d2e6f5799822b0546992f,
  0x95a5d9e1eacf25d2733166569ea66895acc3ca8d4a4c5434acb34156f3719e2cc9b3786b4387b07b506424aa7a34662fd334a589ba38d6f50cd49a8f05ab89b2,
  0x1422ccdea592e7b6791919ed128c8ca0ab50d32d57a5716e5bcb715e2b410713f56651a967b44cec4ba6214b6d50dea8492d0b617d06a324abfa8695adc88906,
  0xab30b6a35284aa0ac12cd6e182fd3d425d1abd0f58c9a6b78a8599a228cca5cb242f8deb51525aa5c3d56a5718b20ca34f5fa49531142f58a84aa7afd3461a8d,
  0x5ba8f05147af91d142f510550b3466aa4ce0a990b04b54bb3c5995a7a99a19
           ]) (by decide +kernel))
           (br 81
            (chk 8 5 2 2 5 15 (p512 [
  0x999dfa0d7652dc2cd92948ae26cb3468f65b06766a0d9f3b0f519e49bf43ecf83b26c318b7572cd0e10199926d32f90118226654b04a580880b34fd4ec84cf37,
  0xf2964cda64f48a94a3bc3441acd9a13a80a9480a648891a4a532cd0ce80b25ea43451da652653210fb909664853566c560a24c4ea1ca59a64194b24e2ac729e4,
  0x86c75824550d33d92274cd3255a4549d18267c84a95abd41d864c25217d87741ac63f46999c57077498fd1722b35e2c334c990b3eb7bec264d67dc1c3ba0e972,
  0x4a5414f65a88c35210572353a8a99e3ed0e4854131c8d80b3408367c370e9e8ce48662fd11a223154b4a12233522b4124253e6a
            ]) (by decide +kernel))
            (br 75
             (chk 9 4 2 2 5 16 (p512 [
  0xcd52f549c544b5437e8fb0ba3c94d3d26c83848079157a906cd34464bf7062349b4392b0cd95c25434ecfd1fa6691501f374ad526b172832660b6fd13ad696cf,
  0x9b0d4e84d8d62f86090a339a496a0a4ccb71d3791961af421a6626c4de2d43378c6c90c914e66ab448bd4cc8e8a6869f69e8ad528a955b344057a66966558bd2,
  0x6392b59a76129314a5596624232b34f519d523ecb36089b2cc63a94d64c53d46501061c05054c5924f59b2113d4ee035d0a5475292a642f50f52f58264a02555,
  0xa97da96439326b84c0431dea1a663bd47d99a7a9659a8f554ca45e94a9d919299f659c064234c34d4a4cd0d669117aca5fa2b45cb34993045955566c041a2ab,
  0x4689867ec76133319a0dd52558712acfb1ea6194b63e6e839339db4c50956475074bd52cd908cd3ec2daa49b2cc2e90e42ad45e89098f2d6498566a743c99a89,
  0x6b45eb210c996c244b532618359dca1649eafd0c130e42688c134535264c37e8558d23abf50d1a67e974609accd8e82a4c37ac860e262694bcc3192669a242c3,
  0x3d44b61a18e6
             ]) (by decide +kernel))
             (br 103
              (chk 5 4 2 1 3 10 0xb7b34f5037a6e43c259a68a8421edeab9a213a5b14a834c5fab7096bd56a9bb0c3d4fd325829b (by decide +kernel))
              (br 68
               (chk 8 4 2 2 5 14 (p512 [
  0xb090d34c94a8ca0a559ea31c35a0ac92a4f51569a8be5b8b71bccd3a29ea0898a6b4f5065ec706e2b8bf338a8a52dc9996e9ea74a7931999355053349c54cefd,
  0x4a8f2d350d7a50d33608c92cca966d244a852b4c9b2dd9255d530d7a835a8f214d60b1513318263c7529808bd4ea0a0f21f65accd524eadc6f2ccc726683a659,
  0x24ac348af33475191ea4be0e5aa3a2a4b766a770118e9487d2a49b688d331e030d277054ec84639a621a5ea433321b2f64869c05112a47da8288b045bb34698,
  0x7a8c10aecd86ca5110c7334a3c35a230507828fb21b3741c86ccc83a3a97a32c72666596663b345b96634cf28289b3ecb34aad6
               ]) (by decide +kernel))
               (chk 9 4 2 2 4 16 (p512 [
  0xb8fd1b433add330bd3d58266b1d2680cec499291fb350c77aad6af9fb5d99d0c3d45e99aa5202a1b2435850d3d4349a8efd638832666717d431eb0161cbe2b4b,
  0x61a0ed354c8602334d115643c052f202275434ac7d8fd4e96ab7608d14060f338489d404c71822ad5246bd4c5a9ec91ea1930d4ea62fd1ea465556268e999335,
  0x7e9ea98ccc31e423f4f599adf1d1217e9ea435054c56e55860bf4f59984144750530d3d4352b04cd256d163a4e5231d354347aa6647460cdd074eda620eab668,
  0xc9369dec6988334d3680cec689a6fb97ccc1b83755d37186d1334a0bd6422acc70ba4abf4cd1376996f0d8e8549a3218387ea8f374ec868565552b9094796b1c,
  0x731e0e4852b609013d480c85358aa759a0558a315649a301139908f58aa743253a49a2a20f0117a90c556ecd14a838f53453ab508ab24d14e99afd9e95713653,
  0x19318eb44619316095a3ec995e9574956af50fd6096a63cac49aae3ee623d4c93450130d4b374e8c121a435433ee1231deb152922a4ab4563aa098f01106276b,
  0xf534ede3368e90ca4909663f4609a3393354a082bf69ec133450972bd8aa4e7695b1c14b0d689ea156f58a9372f79f1acabadf1d808aa8bbc9592fd192a09076,
  0xa90c3b1c053d14a9351cab9eabdcbc4396e4550117a4855256bd4fd0c1a0aceb749815d3687a3cec8a99a4d52934d43978529197eb04cd1fa568f6c90c98a8
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 55
          (br 103
           (chk 8 4 3 2 4 14 (p512 [
  0x6253439d93307cd7c5e35c0c3c8d64dc2426e662e54984e2e560956099b337d87c9ac8284b5be3a12e8630616fb0a95acac8e8cb2e61a50cfb858f595cce6e97,
  0x8efd5490d4952942c9b1216057a297473d449c2521b7bed0721a5488326b0d4a6127acb59a3f4126cd84bed2b9b884af44e94ac1206fd10319dfab75accc5ae8,
  0x59e1c2cd6a5494f96abf6f86cec3ed724c93622a86d1c43a056e3ec42e2aabc34a17a90b3ec9514a7dd1dfa21c9551c90c241c4954ec0c464fba58ce4a8c93ee,
  0x464b516a8aca4a7955ab8659a7b9d5d079494f20ab9b3654d5e1b2b2570b1f2968f92d4a1a068e484872cccd0955a99af52dcb0a9efd4e883d7d9b2dc43887
           ]) (by decide +kernel))
           (br 129
            (chk 8 4 2 2 5 14 (p512 [
  0x592b7e99b0d5986b0f295876338a992cdd0d00fad4d69590c6099266899a5737618e614b0541a6c7b0b5928b53348986899344cd4eacc2653a5fd4b86a4e174f,
  0xa4dda24cd4b8b1a613cad3a13b9341c80d051d2661ac879da56a913aad1054051a4ad338ea961a52c4aa0b2b41c80a8e99cdcaca0a4dedf0d61926182bd3349,
  0x42a1816f65b792721436764644149332e32c149492aa4a6b358b37242668cd1154bd9d2b86ade534fd29acb9bccc8082054ac108760c04a98c86714b6f4dc66a,
  0x1152433b5bc62a2a2cd2666895336df0721283a2a5756741e770d2
            ]) (by decide +kernel))
            (br 75
             (chk 9 5 3 3 5 15 (p512 [
  0x39a7078090d31cab30c255fa4cd097ca747ea4c808cd296c234d335c84ae96934ce1a30d8e20299be41369d868954058e0a572c92665aa94d72f28e35c1e2b5f,
  0x9a2690a5ebf45ca828ac141ac7149883a1654a4d325ec2486b455ad312b8484aa6e64cac6b7e99a4cccb18c52992cd29699bf41e5964dc242e4ab66943287096,
  0x4d8f53f5073356b0d5ec54294bd5c849a94be092a912aa50e65f9588917d961f27e8f9869a20ca68a4cbd4eae42550b90896926dea935838a74a54d90b4549d1,
  0xb243abf43f64286ccc5c8c93f566c7618c32027a84d2061b330aa324d6c709b8ca0afd13a3aad45ab354a4d56125454ae48c91a2346335b1c5ca045c902268cb,
  0xda1bf586324bd32c80942f50c638a16f9077a19970963ccc4a8b55c93a1c4c12b44096a36acc6b6386b32e661fa8d216ad2249d0f563996b52061a2b4734d860,
  0xa519599053d65709858fd28301424969fa9583d559abbf6923f54a83c2c6335b1c398c9849fa32652202fd0e6c911d8095abd868930f5336030965886a52f509,
  0x4b2c8593a3d4895a9012e70b7eb0c46a424244d1c5fa126fd4253a2cd435057b32c38c26021f2599593d6af295ec308ee264c92e4cd59a572116a5c9311eaabc,
  0xfd3d4d10812030d84a5a2d4b9205fac911d7e91abd1798087a99b018
             ]) (by decide +kernel))
             (br 153
              (chk 9 6 3 3 5 19 (p512 [
  0xacb77e98f2bafcdc4b52a13a84a52d331df21a48d404f9668698d3a4c550b19a96c9494a1aa6ad5ea30c930cb569863e63252d3b5a909172f969b1c4999e5f07,
  0x4cab9294748e93ac32de96fd2ce5a855d5d8619d9632260c5460b4d8ef5a7cac3e6560ceb72acb6498f96592b6389b3eccb4ac95a4dfa19a5b926bd1facb07ca,
  0x62b2d3b5a8f5699153264b6762f4996588d2b821d018aa94ad35d3df60f5a1a137f52cd359e16c730eab98755e1a2dd21565f26388d3ec7dc252d22a43529a5b,
  0x698fd43861956f9858c1314849fa9d1a62eb0cb924e5e670c518ccd808797c8bd3150908d4ea1ac95c84718c4053950a1a64c554a232c51929d56890c0433602,
  0xb0d49cbc359260a535cbd962acbe21b4fc98d319a69a6c4d855a1a5ec559a69d3c4d8f94ed25464d3a3d7c16d365b886c252f57c5589c5597d9a37b7bec3e582,
  0x7336afe4cc591d28eb52b435a961abdab8cb2fe658dd0b21b57cf8c12c23d567908b95ed5c3d582afdbcb3ade55cbed36190123269be434df266ae4469676999,
  0x55936f922a3d5017ca1a465375710a4d8dc6187ec356a432fe66b262d9a6af996404af8370d1522a480b04cb529322
              ]) (by decide +kernel))
              (br 105
               (chk 8 5 3 3 5 17 (p512 [
  0x2dea51d7b2b619251fa83a429d454959ac06ecbb1a56574dcbc8a8272a294b2cc3d1e9e2ba1625b5707621a8a88e952254a64d738591542c932bb1c2ea6e5f3b,
  0x4a4c9093f4993458a2653a224c52762aad638c7886a2a7ea42a52a49541c2c63909414fd486ae4541f55ede31c1f115172c50f97c63d3e966b2ae84a1a18e6b4,
  0x2165a42c185722e90a6b042e969331582957e8d29ac64a562a12afd4b512a512a2e47153c7a85ca4e979341cd607e9926b255729318abd3d6565cd0741a74225,
  0xac78aa4c426af0b3174718a8a8a0a6329052d3963a94ad94bf52d18ec38c77ec552662cb4e1d29a3e4e9f2b172424849ea9ca44abc86528a90b0c12f52617a95,
  0x30cab22a4f5474560e2f896b151510e2ac8ead6fd948ab23
               ]) (by decide +kernel))
               (chk 9 6 3 3 7 19 (p512 [
  0x141494ce47328695a32466722574130266d0f369bb245c95a1a493399299c92566a66121ea9512a9d15a5caaf752aa5c9b4649193264a5aa94256e683b0e2b0b,
  0x35922650766907575257c8ad1829915a6b2744495a4a98a4e89535ad42770a968b3275270512a1ecb31853a295268d0abacc95ae526335251dd8a1dd12a17e8a,
  0x4b35915197358ef4f4dc454af7b95bec62a968a92f57c43a18a150d290c580c548cacf094988aac684a572f4ecd70712b2ccadb996a50896c14ad1a2308e6a5c,
  0x4954968e8ed7c51d29416325aa4a86cbc8c98309628c125f09182142c514a5eb063224a49cbc97a1d92fd0952f52613152ae4c16296b1fa9d64c162b2b0a7d8d,
  0xc7e93530d5d828b96496a464c916a82dbe766b52c5432464b0f4f7e864e96a51ccc94243f54a59cbeae0c13d4c34b4255d1397ea12a1cbd3a17235a8f0543441,
  0xd0e289568892d42630515e764169652d573e5997ea8482ab57a29e6b50d862333b12c234fda58a5c145d404f57cace868954345869f05ae89d92a4c30d73a5d1,
  0x2a124cb2c184cd0f6a08ac8ed0c55ccd5296964cedfa84ca41d86b14b291271d16b0da5866c16760c13e5425ab2e12c513a4492a23438912a15989d234915a8f,
  0x3f459c944e97a7a92d238b516b253898324b0d465fb4b0a19
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 103
           (br 81
            (chk 7 4 2 1 5 12 (p512 [
  0xe839074bd022672f2670705652d86cec94a970781e1c3e524f9484909f33b41d0316f609664a505252f93f65e0ee0e9d3396f4bc553f48d2fa0c19b4b4eeaf37,
  0x50c650532460ae659dbcb995d5252197ca44950d21cb390f479d9014cca79492934f94d2c7ca023e4afc859a7ecee5e5b25
            ]) (by decide +kernel))
            (br 75
             (chk 9 5 3 3 5 18 (p512 [
  0xcb34318a6424cdc5cac869ea1f27ea53191f25544b57c4a83e8364c342a5f32d608f92d61225b0d66cbe2b3319620c2e47caa48d959ac9598c3e0dd6b52ce703,
  0x532f2aa7910d2e5524d5491eaa3cad421431d2e47aca497a3b0d5ab34275423ea1a1424dcdc71548932147d92f29b34cb1523ec35728784860a548721a3896a5,
  0xf285a1a4b5292328d0b58c94d14ec910e7c8a55496b198685353b60c34f9948b98ecbc2b2b54b6424863a8691a25b0d2f51d85a33377e8bd325472c2152c186a,
  0x25249844bf4d180a33378ec244c47e9f294c647cbd65f150689ea60c64cd0b55c94e8d1378ea5aa9848f93d4cd0ce3599a1f0d629484ae45aca717478acac2e5,
  0x6f994bf4549294d4658ac16a53bf4a919a49996548ae6eb0882972fda4cbca4c2e4228485a9cb0a164d5491a22b42e6e5cad42d49d2e65e85aa6324d51940529,
  0x137173051f70b080d0d73121525f6bce2e5e14e68921524bb8ad435a8969ad4354c650125a398d158468c760afb1319ac2e6e2028299a649eb2121
             ]) (by decide +kernel))
             (chk 9 5 2 2 6 16 (p512 [
  0x49eb2d2168e8fd94ad59a3d43354b594d28e94b1bbf426ccb2b8bf6f2529886e7c88ea9cc9ab85aa1ccd14930cb75c5a27cd5e130b040a1cc38486e2fcae6f33,
  0x1a4a5572af477eadd6a2dd4b0b7032af2b043cacb641d1c2d8419dc874dcbc3b9365b94f16e5722a83a8e37c387cadc7c97edefb252869520dc8329241c35298,
  0xf24de7cee2e5291732f33bf41867715e5e81852994b925e573c90316f4b3ed0e5b5489dadea3bec4bcce832069498a868a142490dbc41c3443ca5eac31f64f6,
  0xdf70d16e575f650ca65a17a2849d8abe4a3a5e4bc9b2d9064bc9799df6fd0bb0946890bf56f25497906484955b8831dc8752c344be1b296490d475151e49525e,
  0xa33a9e76264a7166674347785a0c5290d3e6422645f14a819dcf214e5ebe4f55084a65e6751c3c8dc3c895a390d83c542065e98c25f63e441a94b714a978a54b,
  0xba3a7432e5729050c14871f282acd728695f05f0f95f1dd5e8e2d4f952d870c9434d6958672750d1dd674f9da165b16e8c8b52de962645f0ee9696acd20eb716,
  0x13b4ac6d142cd2a495d1c59c1c4acce324da325057ea0e9092
             ]) (by decide +kernel))
            )
           )
           (chk 9 7 4 4 5 17 (p512 [
  0x5ab90518664c34f9cf87ca6a86d2c7dccdfa484f94dc82ae49b9262531941468ce572172949131914f0530bf40c97eae56190a52182a53f5f3150995cb34cea3,
  0x92c130e2a4150d13b52e1b293e458d4b649731adf282c55a61212690d8eb0469ae48a99ab5264c3998b990d4c537466969da66d320a5a90d4a592618b54cd9b1,
  0x4bbf5a60ad49b2d9a0fd4d58268a9d6a2962e4a17d880c843e5a666c5596930c17ea9d7a4c89d0b525286a758262bf4d59abbd95735a96d361ccc235355045cd,
  0xe56891726892a3f5052332d2d2a5a2b6f1fa828dd3a2d4a52e4d1449ad86d323a25d4e10d4b8c2fb7e87a9f29aa3ac12b41069d6098b2d21a7cc5455c7621ac1,
  0x9258ae43c541d8d13e4fb949ea32ab93d537085bca4af925456856304814b90b0d7e83b8a8b5b7a954e0d116cbd2154a5c92a832af2b0a52e506c50f55294255,
  0x7582a521a4e972bd1422e441a754b290ca5087cc853a2e6831521a5ca524e896bf44dcb949af682275a2ad4b89ec647aca525126508cb2865243c849e8da5bd2,
  0x71126808a512cbd5398629c8921c6b5a99afd17223a4ebe5013d6ae30dfa184b9538bd668f50b330cbdc58e6fd3356b150c5529f25e8a590a2a07ea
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
private theorem sub_7 : ClosedState 218 (0x2000000000000000000000202000000000008000000000000000000, 0x8008200001fff400000000200000000000000000) :=
  (br 155
   (chk 9 6 3 3 5 19 (p512 [
  0x66e6d3282d5ab256572a9173aea7221b73968c92849cbf53ab5858c110b4097230ca74e9217cc145652133ea7a193d99bf596414fd43499881318e6f53fda31f,
  0x428ca0285ccdfa9f060852af4c1418daf51eaf9b9901998f92fe90bd45396b05a196523453be5fa55c53a0c5b52441aaefd0f548b067ea642b29ebd4fd262bba,
  0xb14058e52d0b399214e92109d4c90719048c65216098ebd82973434bf25658a17332170128c69a173d0939d973859332330b95af5ea16b1113b5aa16a0c04566,
  0xa5a3c4f6667b97232441632f723ebecb232948f52f4b530cda305062ca5a92d32324b90b6c32d48496a7a9412d63283096990831f9263d50f33cfc2c61a12998,
  0x95d0f74194ed15c858d7c7e8a5389863dda657cf6d12d291a122c4a75ebd65617a9b136afc14359332b4f7266d14da7719c585b3fd0520299bd4f902db45ff0d,
  0xe1a29307f68abb470d33d8b62ccd655cd5a6cde1a6935fa83010b596a1a91bdebf3b0fe1ed6a5395a6384e9eb5121b2d58863a0d32232d15051111968cb55d5e,
  0x465b1a21a284b4cc316a51a9e5250c4ab04d3588c6e1dee7b7fd2c1a2b12d53d4b68e1ea6b16ec653563a59214153dab84371e7fb446b1a34120aa5ac6f71fd7,
  0x90a0b7713d3d64258dcd4e5a50507e8284cc36e6bf7bcac424b12d557948b330c830d6d350e321eb2990821cd6d360c7f0fe35ccf3e3045fa1c6f126a18f5619,
  0x484fd2a268e3c1fcda4cbfc4daee7c8bf17a9b30e1a2bebf8cccd3a585111f27acf47aa1b33157828b5304c39ea66bf123415a2609735ddeaff5886b0c127519,
  0x6f21cff1fa5a54d425437fa0237ccc618689bcc3af89e7fbdca1a9cb98af97f732bf43908afb24f9919fc4660a7e9fe24d57
   ]) (by decide +kernel))
   (br 143
    (br 133
     (chk 7 5 3 3 4 12 (p512 [
  0x6304f9618cb29d014c89cbd4a097e82b261abd082be4c9ab8a750460c34c3a39575aca7a18c95a8f927b055051d1fa7c94ea092743c582049560c14d32d4e6b9,
  0x52cc82aaefd122aba727ec344c8abdacc351cd37e9ea2d4fd86a7467ac651d6333c6099e46a061a12c6b20d3a20a5fa76864d5395043f5054e9eb43c5b241f8f,
  0x9
     ]) (by decide +kernel))
     (br 101
      (chk 7 3 2 2 4 11 (p512 [
  0xa4952342fa053a30e52fd43582731fa96a1a32eb9434fd182648c9869052a54194dacafdeeae2d64614efd1e47c9fa8e8c9828f939ae453932a088d64ca6878b,
  0xc323aaca750d1728a902868abb0e0a54486972c3235fac9152358831ad013dec2f923a35f1934ca1cb5fa21d475048d64ca44a4c3264bd19e2
      ]) (by decide +kernel))
      (chk 9 6 3 3 6 18 (p512 [
  0xf57e775c9472f85f524a732e7c93eb910ea91a2f735837a7cb6132fd173570fe378a92c47f2d6be6b13a7b96221c9f35bfd661cc7ed7c470c14aa924caa5876b,
  0xf54ae528a82d4939129cd12670186894dddfa4d49ea932b60e0a344fd4cd7b7fd5c418795896d648fd1f256982d116246b265220ac9344c17fd0f169b0abafc3,
  0x4357a730f5b6a925b5492a44aad68e25264db5494155fa1bfc5ece6304a97f8379ceae414c93e41fa1a9e564855d3fc7a9f36d5247fa1a5197f405495ac8c688,
  0x8bf5e9ce1a3446487ed257f689395ad5c4493a4554a5e963472921388ea77f8689f29521b011ff7f998b1192c99297c99321abd2524eb26da951fb4916a205a2,
  0x5262cd525a8f6574999a2fd192f5a1858ace8e03f4f599a4d829f344e65b0bd1e4fd192d117e73ab86093552539649fa4e53d68d5c608c92f48528ceac9d1c68,
  0xd11d17cf9688f734d32b906334e8ea749854d7e666b0994fa522394e2c42f0c6a1a9d5e7b87ab04d15a8a74b491172a49faafc8490ac48e932afad4f77f9ec2c,
  0xbc775c9410a160b0d2a305297a9cc192c6d04991944ca82b9af86f1fa94d1c4ca2b5f1a2b10f8a3b4499399152c45497e5ad5c2a4de4fbfd93599053e4c928f6,
  0x3a31962152953fb0c4a9724c887589eeb30631f4675c90551cf721cbe9327205fc348561a5493524486c21927eb0eaeb9afa660d15fae45fa1e2c618d130c608,
  0x55d5f06f2a5
      ]) (by decide +kernel))
     )
    )
    (br 127
     (chk 9 6 3 3 5 15 (p512 [
  0xaa0a53b443796a828fd4153a5fd4ec912b3f9872d8d14194e55d43438344fe7bad4a73dac676324618c7930f7469633b1ea751a2fd06d4ce8ea72469da0d7a9b,
  0xb8a714e7bd244e9526da386b4f6be2c52d30cb52844e94afd31686a562d4a360dfac9424a08649c4a7868c97e861d063ad1998f53dd334acb155e4629cf72347,
  0x2e6a71ea68ac68ec71423468ef71627b99e4d4fd4a851538515cad6562d53534c305a26bbf93d088ad59f5f1794253994a8e7bddc29e0a455054f5eb3ba19ec7,
  0xe54b448e60d5f1ba4e56265411ee9ea83615aca69615b6329ed5c33ebf2b064a349f7e8a93f4829fa8d126b168dfe766b07d27448ca453ac5351a28d14efd09d,
  0x2b127d077f1774753b5f93e18263b4495a768cbd5263d47ba53774758f57c3253d2fe2a58ced67430de86aee1930d1eb774f666b98829628757c4cccf2f44698,
  0xd1589ee0fd8cb44639527ed7d4728268bd5272b2525886395
     ]) (by decide +kernel))
     (br 126
      (chk 7 4 2 2 5 13 (p512 [
  0x619ec1274344d347a0c9bb391931d29a1cec3262a7aa772b256233334ae4247a7a27705485013d652304ac9ea658f721868b514acb26d2aaf006414f55673f0b,
  0xf55656723286d7c96a3cb693167d2c9b0b6679297c85ea3c6f24c51b3cd62f53
      ]) (by decide +kernel))
      (br 131
       (chk 8 5 2 2 4 16 (p512 [
  0xaa0cb39d8af152f565823d1d1fda223deb5f18e869966f166871529f3592911e609922fc7f23ca3abe1a94bd5364eca10c7809ee6f2bc9f23a6897257a3cf6b5,
  0x45728f099b1cd65c8f64cc999154cd5257cbf5e9ac7b7aa7ca6b165b5a71bc7ca7c325ea5e97e9b9986b5447c97e4fcce7606b80d7da24ecf77f10e61850da27,
  0x7a8a999a1cd6404791ea1fca4998d70d4dafc3df1ecf9153d48aca465c358fa3abc0ff1d51ebe474d13e4358f6950d65f0f625a0c406bec710620da30d5e8afb,
  0x7a9f26888ac247d264d13de1a324f9101649eb091f49da56d115256962994e9fcb90f9499ee18b7b98f5f21e76434a4cad6b31cc598f3b13a63a569318e9598c,
  0x344f93d51511549b1c9d9a30d0c9
       ]) (by decide +kernel))
       (chk 9 5 2 2 6 17 (p512 [
  0xf095a027b26c4d8f6f95ea3c8487ac857a2f49ab25722664daf51e3d5234ad6a11964c1501162f594895c157f424999964645f254c132cc995afef5869cd5f47,
  0x9bf93350d3b6785aac4b5a9709868afad4a915f639524dc35a2f54784b0969b24c9d8966303d5272b42c962d46499e81658378c6c92f427431e7dea80c35361,
  0xb9af90125684898b1cd382d849497a48c41ced734ac589412c44f5a9ee7b034a0e7695aa61a31c63cb4a323295ad60a2feb521b014db44466ceb9a6a262f9405,
  0x858c1468c04f91334ae4291a2b613fb1c344b133e76659861a2aeced3d32d4130cb599661b3ece32ee633c8a8c9504fe67bd458b46570d12b82a2a324c32c61a,
  0x2b98a9236566b1062a52d7c962518d1c652b35cec3e3d57f59cbdd2c7b399234ad3b1ea9599279276959326598264dac90b4420b678cae6959a2276f54d505b0,
  0x320a99b2c909ed92af2324e5721ad432428c8de7cb2c68a6e66286b9344b399e96a3a8ac36775f0f559d2365ae6a18f91724b4b561841b04f72a5964b2ca5c96,
  0x18e6256a190b1f87c73cfddc1cd87958f95354b34e778f03583eb9498f6476664ae4628d0b9d83456b05a1b3c91dfca6a969da66415722cc9b1ec8f5e882cac8,
  0xb5a660
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000000000002000000000008000000000000000000, 0x8008200201fff400000000200000000000000000) :=
  (br 143
   (br 153
    (chk 9 5 2 2 5 18 (p512 [
  0x3acd908cd4f65ad195858b3456846bdd152c59af906b66a2a7a93afd16a909620ee58b34f55e858b3573010d328dfa669625e96a20e5ecd469a6f1190b453eab,
  0xffa33b8f73d4d31ea3e61a4d6323f62a1f28cbf622c921a8aa22434f932d32cd061b24cd7ead4264c9669868e96a8c941464f77cae4435a68c90d222fd111499,
  0x96daf0e3fc98dac909ee7ed6efe1fb15444a0a92ffb784b096282f54059b210bd66bdcbb9518e8bd2e51afd1fa3f4bdd7c7c9fa6fbe9210755e890cb59b013f5,
  0xafcf5096dad5b7ea6c53b0dfe0b6fd1fa86b16c9155295fa8ac646096a64b2c1924b7eb0c196474d75f465fac5b4d732b1234761a7e8d13f5fe4551119a7b8d1,
  0x32aafd869dd3a115adabe298ded33dc632924d51daabf5fe9b07bc75357ea0e44488b24cd2823e4c9088b26bea0a9e7a589414d45adb45aa559af54761a25a86,
  0xecb19a588d33b8c61eecd305f23dc399de02524b6cb49dd55fa34d63474afa5f010f731a9da233486a2af93445548156d51649a2fd1ea7e8fd909a20d3bbe2c7,
  0x7c1fb196086b7faf6d196c4192d465bc4f62c7769cec5499a2769ab252d474cd7e82e50d4858266bf44b5fad313b7e9f28c8fd4e87e932c15cdbc4450d7ecdd3,
  0x5e3b83b96f1dcd62dbf63222a7ba7c669fe5b5f84f07ec54b98ca7c7abfda31dc2bea733c77bd92c3062a7b9f22936f7e9ad0650501464345eeb78cd2d62a7ea,
  0xa0bd4fd1fab908890154a6b21668a491a9ab362a9f1
    ]) (by decide +kernel))
    (br 87
     (chk 8 4 2 2 5 16 (p512 [
  0x953b4c9e9721ed323f55b379632e68e2ae7baf7211fa5485cbe746993b858ad5151722e4cd4cbf47a932d33de560857c89d4ca025a962cd1fa4049566bd53eab,
  0xad72484fd09ea8321bdac6379262db24cd4e8a5152c94bd7720b2112f64926b394bdc56e429cade5c9fa94866bd4909013d61a94cb515a088324c634548aaa4b,
  0x66ad61b151961a57b27d6a1725e93e0face2a53d8c669fa648c132521a08c9464b32b72b53824966c919244962cd5a8832f65b24237b2c46453a832f1bc962dc,
  0x1264b17a7a9ec858f618d279314e3d95d8592144cbf4b6b643096968c61e4f6734cbf44f8cf29e5629cb53d8f53244fb353a1cc8c99259a9ca885b1cc9f7e89b,
  0x15b42d1313e27e02899297aad4828cb399ea9901f5997a528813d8c64349518d9e5ac752753e32d2b242b7d544ae4297c645c8c62f51d95c154e
     ]) (by decide +kernel))
     (br 81
      (chk 8 5 3 3 5 15 (p512 [
  0x7668f630c5aad6fd28290a723f4adc34d61fc2344c5897e89c34f6d17b84050dadb45a69f1628a93e51c0d1829ea4a65a7ee8eb6919dc2c5a29f6983f48deeab,
  0x6f27635b45ef5b26f1e631721925cbdcc6334b13dd369dacc4cb46c5882d5d263445fa4e76102d318c7d4d8b662d861624cdecbda52f755c26676ff3d9dc4853,
  0x4dbd4f93343d80fcbe1a26dfed310d699fa9d85f9a33b26dee344238689724cdbcd69d9
      ]) (by decide +kernel))
      (br 105
       (chk 9 6 3 3 6 18 (p512 [
  0x144485c0490a5a85bd6820b1406427e94c2fe5a90afe3fd0d3b860c86235b688fd618911b44f1a266bf458bdc7ec543d9ee2c67a30cc2344fd454f588c85569f,
  0x9966c153d1a24cbd430d92234f5324c320b1d6895b4cbf4138de436bea39053d51914982a3361436af2d12a57d87150d666bdd572b04eaf5ea2752185a566592,
  0x5fd7d4728eafa6c7a890c14f5a38fd48490d847e8f590ce6bf873dc434fd3d5a224305538a8a9d2d12a829eac30b86898696c150d5fd5f160bbd5e92a0a8e344,
  0x618fd0fd53a827a9a29312a24d72630d129cb11de1a9bbd89b18d3b7b89917a4c99afd1475dd3923afdab9ee544bf51d873dc962c46f4db446898694bd4e6242,
  0x9215bc7ae7c114b1aba5a7e9ee771a2344fd3d71e3dd8b3b9ecc61ed6365e8c5484355a54a4c90a229cac4869029b6889913a4a9eb21538bf2549097296c14f5,
  0x10bf0bda2a0a5b5720a6f0a10269590a721292e49d82c84fd3df167b14d0d10be3e97acd828bd7ad6e422f456e430146464bd65a30cf7265faab0c35eeb70b3b,
  0xf641557246821ec534ed0b12d32770a6633790d13b829972142d3945490bd4558cb9da5ea3bf454a0c64ade7a98d4f7b14706d51c5e23d6cf62595b4181a5a32,
  0xab6887b28f9f61d834e490ae6c3bdc21ad13d6b6858ff51c68ac4fe4f1a2455219d98e822357f2e421a9b2ada22b721a0c140f7225375b68bf48e91a498b92ac,
  0x9628a9ee76630f6658cd3d53a7f885956f55484f1214b4ee371831f8962c43f0dd6351c4b27a6c80a1a4c5fa26cc99ed2f23331908fd48e733b09ead84f969fa,
  0x13b1ed0b1eaa91ee39b1656d8755b4496a0a5592d1cd39b1a8ec3b0c3dc48dbd8b68890b44f553835b441dda27ab0c373d8fd2b5230fd64a9c991fa80
       ]) (by decide +kernel))
       (chk 9 5 2 2 4 18 (p512 [
  0x65b0dadcac595419a93a548b1aa4ee4152d20a990ca5aa6b416688716c9b0862d963af8fca093958d2d1fa2b66a7e6e2837b29c415664059ab59187eb2656ab,
  0x7b5b599211fe4ea5abd0c63dac4399fe37d042db0cee9b2721fe9b2836b63ef621a5ea187ed0ca1dacb62b27fe7c586ea4cb0f774bce614926e4296c1483a0a5,
  0xfa205a220a5fa473b56d3a2821fcfd436a2d17f8afa9258e76d12763797e2d8a90f8a92f5ff7b319632d4bd17a9c9fb372c43fe477b05b20ab16899a19c6330d,
  0xad9ba429ca46d11fa991a3416082d5830d2757a1c5211fca4a52b55f8d153882a3a8693a770bf525a26326e869495a87f4ea7eb656caea836f659ec505f24b5,
  0xd073b30c4167656d062592f2d9053e449b57431935b1f24984b24c4ed7c87a185cb26b76f1213f5923e4fd17b43278648fc93182873fcdc4056a25b3566cb292,
  0xb963d2f21c9f1354c60a9bd8c6890c6896c4fb56c9a0c730d6318b68a9410bf4849d4e5a25b4f8bd5385ae3c771fad58cd2da7c31a9
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 149
    (br 127
     (chk 9 5 3 3 5 16 (p512 [
  0xfcd67d8a90fd2a4b64983d56cd9b85aaad3930c55a9d1117e33cb12d856d3acd14e4e926d1558d1618c14dc245a99a16c1fa774e9eaab548fe2a5864dc86bf33,
  0x9a4b622fd09d5f8539637b5598629d094dc849694119b2d86bde8e5951d4445ea2247511a687555490a229b609112fd3d2ad92fd32a2ae969ebd468a127e97e2,
  0xbf52d54c868ef71ea7b886b44a5bd6da0b74b4b4648b5a0a5aab13ac37e84768288bf5364452d52cba98655c24f7a190d21a4349d55b35290772349530cb9a59,
  0xc82b3d26232bd55d2cb2a762650d2f49b2adfa17b0d84d443d99a82cb45f8eea09735263234541a898117b655348286db2a9b194e8baa6cab0b7195456a0d655,
  0xca68b29ee9743bb9410b6d13341dd824ed6a7b1a282864ad4c13da9c5e951bd8d6b3242a8921544c65299b1f45350c6320aa521ab168a6e5e64d0d2264245e86,
  0xea86b60b56892a7b2e6adaad921a29b1394b4b6464e787b593967d2350467dec66931a68959488ea7cab32509436822852d052bf48560a4cab8c855bf4d154d2,
  0x14f514214309689923f5eb2917a7acf54e23a4759a285493d99261c24f567d2c1fa66e1c66e7cb661ccd2125b0c27b212aba5868c8426da266956bd20a4c9218,
  0x8d11ab5848993348299b09a38cd1faab242c70c749986a10c97ebd431dfb4994884c
     ]) (by decide +kernel))
     (br 123
      (br 151
       (chk 8 4 2 2 4 14 (p512 [
  0x3e0e6e2c3093f452a84af4788f0fda5a42bd4ee1a18c5b1ac2bc6b27e962d94c64a9d662f43aaba90a761d59b056588f0fd414df3722b0d1a2b11a266a9536b5,
  0x433733cbdcec4e9a64daf61a2730d9e937232b08adaf61a919a90529a82ae57521298aba9ca770d26e2e50d6095229aa3d953b217eb4429caf949fa414fd2b6a,
  0x695ec9125259a42fd455923e5211fa7ccdd7a5e4a0a422bd3b60bf4f9868730e6598ac398812cd924b0be9d90a5e9ad72a70b984a522e53b2f5826696d16d472,
  0x94d9a2ccd31215ca1abd21aa1a7c3ac647c9024655e06d66c97ec2410da5da551485f21230d48d9a2ccc9cdc64c3484a86ada76af7ed0448a6e316a57e890abb,
  0x90a72c92424de16325318c8c986bf449a8650e422f5222d36152cb4a42a8a96bd135546d290b25f21d49aa869b
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 17 (p512 [
  0x60b6f963d56133b3b06b9af4b9cb49a9729ca424e6ca2131d23b59a5a764e4d1ad8d1b9e3c9a9a29999352cf6cf9b8931cca93f44661a7b2867e96cc7aaeee9f,
  0x71425056889ac259a9b2b6c1919119689f26fa58d13e7267b1a242884d2d0d9a94a1a31982a4e6ecf12614cb3359a60a67b0b9a5e3f160bf3d9270d2168aae4e,
  0x4ce529b1f210a5ec2536688d652d191f268ca47c9a282c34f68f0d18c8fe52cd64697b0d1388fe6f29289a4c533d9334de2e8e2664c952f921282905214955e8,
  0x2b47d20acb4997b4cd36296933587c9a2bd33438a6d732153b1f2cb47833c64a59ac498219c436299ec9bc59050fa1fcd24cd964694b35a4c34465c64bf4161a,
  0xb47161c0a5b07cf8d1b16ceb2691a3296d1c7ed6ca3a6a8cd442e58946a334b0cda38a49ec6fc58849fa5ec349555ad4a58fd121849bce652f16a7c7abc414bf,
  0x3cb73f372f68c8632162da4ca5accb0a1a7ba389ee047edcc39d0c56e82a185bb9905658fc464abc0ae6cda466f192668c97c8a8c645853d6699329c08c93365,
  0xf4698fce62968c93669d1d672a2c9a1ab3a9673c38115b6d850db4a5a4b73f47d1e3c2c28cc250da598352cb49a23fc3973d18266a2414b590a66bd15b4771ea,
  0x873183f61acd2978b19a733d8b91fa6399d1cb5a6611969ae52da386742c7e22696d1d1e25b4739e7cbdb0652ece52d79bb9070d6bbb343f0c6d31a69b47868a,
  0x5944784eb956c3986b16d365994b4552d17289da4358b6fd4988aa5b
       ]) (by decide +kernel))
      )
      (br 153
       (chk 9 6 3 3 5 15 (p512 [
  0x6c259e27ca91554db4416d0b49936cd1824259ac90cd2d612cf2425544a96acd848d37ed7d7f3719669909a0961a5a5a5850d52d674f8d328e9a8b986b457f07,
  0xd358b069f9091d4348690d8890d4f91eb19692128ea6c34ae8b53067a60d7790a9dfa2832123e323e46890d485197a8bd2c46327cd15a8a9234589925ea6cb56,
  0x619370d31ebebf0f57c8d13d45897f8b3168ca5aaf2d6123ec455f78b26a2561a94a6d9acf0bea9dea2db6b51e1a5544e92acd3463a55c4f563114349c9f26f0,
  0xbd58e2dafd424262fd90a9cb11a65596a4c61a63c55735f149435fa05b5ca4c3990ea4a6c7eb0e12456b212685861a751542edafd21a5aa2a4551f09cf82dbf4,
  0xc24948d34b61239919acbe48c88ccc56d538d32d4c18aa6a5b43252b0903ea5612cd2623e612a719abdace619f3150f9849a266ac61a0cd4a8de53c245d61290,
  0x33466a2a334b194bd5592aa86ac260
       ]) (by decide +kernel))
       (br 155
        (chk 7 3 2 2 5 11 (p512 [
  0x39087ac253914d7aa92fd5447ac665232434da2196129323a5361a89869c25f2b15f91d4f95128e19a68cf63a949353d6a255ccb30d524d52d2a5518cc259f4b,
  0x246557349966fd94cbd5f109858f542d290be42cfa4fbf484c865e212539267f27ebe3441ad32619a3295f967058c26528595155d212e6abe8f3ebfc3b4c544d,
  0x46612868a8c
        ]) (by decide +kernel))
        (br 131
         (chk 7 5 2 2 4 13 (p512 [
  0x934cc32f664afe2a948f597b1c23ca5af93e21269d7ca67d85cc34fb5868e2935f4bd4711aa1a6b5725ef50b186972558a6a8f5f2132f7a92182ad4a3bee2b4b,
  0xfd9f64e8e4b527092c2147cfd5cfbc789321258a5abdd1c6899a3450bbda1d7e414a921a7f61ebe3d4bf07f3d4c3afe1e2a0c385a8f2197b4c41482c45211eb0,
  0xa38f5335478aad48aa5266866a
         ]) (by decide +kernel))
         (br 151
          (chk 9 5 2 2 4 15 (p512 [
  0x9860a9d0b7ac5418321ab8930b93eb0e2a24c28d5cbf94bf5a63d47a9518aa6a94a165852962e0a24cbd4d4f569d1c8a84e9fa66a4e0a91abf390f585d2612c7,
  0xc961c54a49493363a216c13344c49a8e96b79192c3abca5fa4a5053f5a228294c351913a608c930498b2b5d538c9305871522a8c8ee82c85ea28e85c151d3d44,
  0x48515212b12659a2f484c548a9fb350fa9564ae4e6454455fb0d5847e8d61ae2b4b47b4c4e96a6193b9092166951179649835713a5989d2325cb054e284aeaae,
  0xc6b5c8fda48f5ad97365d2e5243450a92f932c4fbd442cb186af485a2a949321f4fb4eb3429c90921a09877b2134b8690922a90d2cfd94b244a8869fa8aaf5f2,
  0x95d5e4bce2c90a630d16a27586529927a90d454b366ca5fb4b28e0c13260b211195ca1b578590b51d4b4262a574d1212b13f4436127a9fac91eac3082a2a54a4,
  0x52a261e2c2a63a8cd84908f5a8ca50d16d86a6ab0a534784894c245a99e5e982f520a4a49332c9f0935491a3714e12cd0bfb99eaab8a8ae495469572fd52f98a,
  0x85297e9214556a1ec85a3286e4e138b2167e90d2e45cc2c4661a85ac44aca61221a94c246497afd10964982b9538cd2c4bf19c5ea6c64b2d6a7312954868c750,
  0x9659996435ec435154
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 15 (p512 [
  0xec255d30e2a425111f29686b274feb11ea589f2b096152e1256531424f561c56be425412468ab34afa2aab10955e16588cd8ad84425413f515668f564ca55ed3,
  0x9a5e886a34a946505499662ef152c4f541557090c162449a34a92ce12f915784a432da5abc425a2b0a5a31cc5e1e16243054d54b0a549bf6522c294be45ebf45,
  0xf622ac7afc6797f7b44c67e4f16216fd3d52d5ac7ea9c7e90b66ad48a83dbe5622c56abf3982d9eb090b92561210bb6bf4e616285c27279f16b135583d56b151,
  0xc72d62b2d27a8a8bf1bcabab87cc56c22d44997b152c57309af8cd2af0922a54c848ca7a2a259612cd8ad843362a334f5a8a3290ca59f4b1263199612ccb21a,
  0x55d17eb11eac31fa8287aad4c38ca237b8ad7c2d61244c7ea43579496d19a54c255d2d4c316d7d96afd8a905126fd334ac9ea1ea58ad4585fac38ca622e5f315,
  0x1cd152c42c4b6c98e612658ddd933de7c24dfb7b0e6cf8d62d97e1ccbf41642bd9815841fd9a7ac2
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 145
     (br 105
      (chk 9 5 2 2 4 20 (p512 [
  0x591e3798ebe0de319ac9b9784b18d5ea725e1787ba2b7b55f4605e7ba747f3784edfef729855eb6431015ebdd5631d96484809ef5b2be425013deb6ab32e6e9f,
  0x8f0d0d131e027cc749ec165a9d2662b733979eea3894c653d099a743e47cbc5fbdece09aa938fb1c2533252a0cecc632d194bc2ae66c963c54a3956658ab32c3,
  0x7b2c4ab325fe4a68e828a3af5057c8bd17a948bf68982f5252f94149e0a67b32d8e26a68af51d20a4f7b8f52c27f8c17a95a771f2c7097abe55ccd01bd9013e5,
  0x334ad4c9290ee94c351d84866bfc99cbd479688cca5372329bbfc59d1e7fa6f7f09b3e6f72f7b93c28ed10fe533d8d1558f9414b12fc2acd1ada5602c715e26c,
  0xe968b3cc61217e96b450930532b1829054245ec1c52deef92b63a15a849014149564bfe1a4b464ca42f4d190bfc1787fd7cd6344c944aadea7712917e97c35a2,
  0x1aa4b1ac483bdf1e6b07f0f74cafcaf29858bdc750f93f8ea58a64f73b0ab3260228284a6a23da288c04f9968bd2425c946d14e4479fe46a125193642556f71f,
  0x1ee8f1fe4718f7b8ffa30dc47a5e4dd2fab83d5feb
      ]) (by decide +kernel))
      (br 77
       (chk 8 4 2 2 5 16 (p512 [
  0x261a8f5798c3d433d3a58d9e660e75b11e55858a52f5b3ccd5e11e55a32bd4a467860c057ad17b9dc8487f0de2a4256233466b447f896bd7b94758cf757956b3,
  0x5fc365e3060e2bec19bd9e66304b12b63fef7014649dbe4292bd3e60250a52cd7b9094544cd8f8485fccd638acbd0710910d4ee6767a3ca4f71625ee023e6524,
  0x338c9051be0ef7083a1a479573355d9a1f25591f617b8f77fdeca88a759e2a33d2f25e33d7f678484edfea39f22bf0d66c543062a4358b8481f2bd5489520cd1,
  0x16c60aaf1542497a225f99e4bd358a886cbcbf2bc5fcdc65a3c678de4394c8c8cd4090e8384ccc4259a17e2443f094ed15aba8c29e0a849
       ]) (by decide +kernel))
       (br 85
        (chk 7 5 2 2 3 14 (p512 [
  0x9a1a90bd5ff151fe11e64af4ff3b8a9226cd598a92264e8b954b353ef70abc253e254a5a665cc268e4653313ca9226232bd3b97294b24cd10a2e49566a7deeaf,
  0x911d41d19808998e28cc04d17f87fccd3ec7133053324d19994eff63966334ff2ae9aa322353517ad17f8cbafccd3e47c245989accc99994ad2322796654b245,
  0xff09f80a8e94962a
        ]) (by decide +kernel))
        (br 101
         (chk 7 3 2 2 5 14 (p512 [
  0x6ccd9a4cc5e94b01132712342f499c5512849154cd4ef963cbc0c799aa59a27d29324b98489ab044c9f627cc74052984b34c94ec1c57c4748cbd6129d33e6737,
  0x19a99b1c63c542bd338697207c2a4a71e5664f99f4b2427c8526ce3abd4f9868f95ccce1211a59d2d5751c4493e4
         ]) (by decide +kernel))
         (chk 9 6 3 3 6 18 (p512 [
  0xb89920ad14fcedeea328e638b58a9092fc8a9ff3b27c668fe5fa124260e11537b065f4b1723fca36899a2f42fae4874a696f73583fb1cff1acf714397d2cb6b3,
  0x7e122c5471ff3b1472c5f6adccc869f23e51e1eaa5c365e1f77b7f93c25a668483dcbc3dbfd621fefb52b1c3d6b64cdfe7da7e2a1a3372e41ad335f9fe3451d3,
  0xb11fea76387763cc752c99a96a726e638c752d1e1dcfe31dfeb10fe7f8f5538f580a644decea5b3c545191dcd62d4cd3d6026783ee6f3333d4b3fcb6334fb3da,
  0xf019d9f2f755c21ab12bb154268e1bc7cc5509978857fb1d4e7b1014f89e215f22549f32407cc14f8963fc9f182f544ac4cf549059a89bbec7b25e8cabe2f9fe,
  0x9268ca11eb1264e24a8954545eac709649413ed097cb1cfe41c848ef471194a53af718c8a9ee5c9012e66a3361a1ee27d2df28f02f43663ad9f6735788287f95,
  0xb3fc5ab462d47e4d47fc14f99d98c7f9dc9b8e64249bb44ff388ff8ca7dee1a24ecd48aa320ca94a34750dd1d8e19abdbdca0a0a849f23e4b1ab7373fdee9f09,
  0x978735a7c5789f465473d4688f58cb04f92ce23abc67b361219f478abec4be8e2fc7fca4a79da667d882cecbf2967dbfd2f8aa12c713e1dd012b69f8499a2057,
  0x9b9fecf1acb64f0849a3057b9dc9b8cf3dcd14650d1ee1759affa58275827b88686a5caa486cd59a3352d1ef3b7c854b35ea52cff8accc7f9ee33c7b8c267b46,
  0xbf1937b8cd3de6611f33358f72dcec579574ce2a415ee25e9d8cfa5d9cd6464
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 137
      (br 87
       (chk 7 5 2 2 5 11 (p512 [
  0xf0721231aded5b26242c94650507b7c93e9624c37b2c379211be125b599195bd0d55cb3d1d1cb7849dec498de5b859014550942cb3af78b3d8f910b2dc25972f,
  0x658b94a44fabf09b791e5b1212fe8211e86deccd96cec2cedeaf8b3434b496ac980867ca51d7cd2c1f229d2d7f4f8849674b5fcd
       ]) (by decide +kernel))
       (br 81
        (chk 8 5 2 2 5 14 (p512 [
  0xb1519e1ac7b2fd074f9661ec9ba7caf8f67f149a8cbc8aaaeaf09068d6a9f1fe969dc4a9a226ed168d3e3b8fa5b07faface4b9d83fd6fbdace4fcecf623d56f7,
  0x6a7ed2d0755c17e7dcdd831d7cc8427a8e14e932858e2ccc72832f7c94b156c73f41ac935692a508f6a7086cb582b56489f14282d5ca5a8efb0b54f99e7d9f59,
  0x1667f19eff59d5f19f471f63251e4fa5ec7202409f68892912a5a8fa7dc05529a8cf13f3759d5f51dfa334fd0fb80afc869fa66a7d8e3f433e
        ]) (by decide +kernel))
        (br 189
         (chk 8 4 2 2 4 13 (p512 [
  0xdd6f3ed3e3f58e937f9494849db4465a17871a2f90ff64c160f4b15d30c9caa3411932d8589ac6465ad52d434649f24d6ea3e507411fac310b32d1d60d762b2f,
  0x2c4365a9ae2c619356797e5987b4fe9ebe464a4a3247cb6de33d051fc7b9dc345fa9f31c6695b608cfbbaae19efd1faf72783f4b9bcdbd774f9ecfb17e7d9155,
  0x4fc04fd13e659bd6b17e3b93e14eff1fe77274a0a7cf616c4b18cd3e1ca74189965d7c28321576bf671417fb1c466629a859b
         ]) (by decide +kernel))
         (br 123
          (chk 8 5 3 3 6 15 (p512 [
  0x9a74182c324e9624e76ff2d92d26e9dc2d5b15b3fe879f0bbadf3d5a61a334bd4e87f4ddfe59cee4743faf4df4b1a25ee4cf62a4859314b48edbcffa5b35569f,
  0x9c3b926b32d483a588314b465fa8eae484c344b61a5c8bf4b6122e4decd05da5986284c341ad42fcb546692214933361624e76810b58ca42358c32ce5a9d8d14,
  0x9e2863196efe8f25286a6e4dca3b5f4b1f2bb87e2b85851cb6ab7f99f16c5e9262dd7c6b3fcfeb3156a3a861fd663196166d0b67d2d3b8779de8c2b4969fe530,
  0xc94642ae96a1cd53b186634dc649f252cb561885a96b5465062f495434ad3d90d3f47ea171929652e338b3b95b31b3c3f51918c83678
          ]) (by decide +kernel))
          (chk 9 6 3 3 4 16 (p512 [
  0x14d50d0d6c930494896d4535464c980c84499865599afd054c0450603156685ab05fa9f7f81672d64982b526a968b961d6b213e42fd6619b01454bf4fc260f4b,
  0x438ee9da64d1455261dcc32de9b894dbcb7090fa5a9871559afc1ed3a5c87d8f69d1587b9d9292438b23ceecf2ea4ed356698b608b12621fd3160c55675fa394,
  0x25b6b66a7d9e5a53d09342d8e84a1c4f19b85a7c0fd664f96f27c42d3e94c24b642cf79f16a669261b9863db3d7e2ee216fdcac842d6428aa0ab31293f58e8f0,
  0x3f5664041f6c180cb5194f41f73b80a6b212029e8fd8ca43094f977478d114da8b04a926aa499690a53091024856b6086e7c8cb5487ecd50512d68a42b584893,
  0xc1870b1f2cb9797eb59fe51d56464ad414f99d96e2a42ccb25e9dc355d1969d9014fafe5f8fd50dfe21aaec2ccb4ee5e5b96d5ccdaee405fa344f90cd3790f09,
  0x223b3b32c65bf4a3c2c5f9fe2b2765fa3a4f894cedfe5b908a4cbc42e5e98a6e65c04b3856cbd1985868a4cbf58c1497a6e55c3612196a3cbd434c55b14eaece,
  0x12932ce1614c6b0bd3044b21e125b65cbc9783e653373fcfd9087ec642fe0a599265b8a8fb2427ebfc68cbc4868e97e4e721f6fd4565b3b1392b65e25f0b32e0,
  0x8cbf41fdf665c84b62ac84c2d514a4a8a1290c4448652cbc9cdd07196949193ed292ac5e8fecb1f6849936b2d9212ac90b2f27471fa6496645526424fd0b9466,
  0x3ec1669952464a3afd858d644483286b5a172d4643465a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 155
       (br 89
        (chk 8 4 2 1 5 17 (p512 [
  0xd4265e126fd2d4cd5f87cbde324c484b363a109212a73dcc394cbc66a229f1494363a3e632bfc98871192193119b1d43519a58c7d2deebf1bc2ad19a5a7f570b,
  0x2454b35970d2628689f3e612619011fb3b26da20d1809974b5e8a5887014f4a5bdd9b1d19a6ac5b15223a96c359aab26c5acb12d90ed17bbfc84898a1afd3e4c,
  0x86404f732e13310c97e9f20bd4993e618de94b44f92d8aba96fd9d93b4d92965c6424d925e8c91bc7ea9c5a9a2618de5ba59010bd60a5afd9d85ebdd36415214,
  0x14b13a544bd9ac253b0f7689
        ]) (by decide +kernel))
        (br 79
         (chk 9 5 2 2 6 18 (p512 [
  0x4b44f93d8d611c7e9ee7b1ad9e212d13e60252cc734e763e666b59566593b0f7b2a66bd4144896b19e46af612f58596b0a12f47b8b12da4e96b5956d13d5ff19,
  0x757eb3df6096c359a909a2f72021ef21689eab17fc449e9ee2673d565094d582265014259a17e4b533445091a69a97b0160bf4406bacd4363a97c2cb78f9158b,
  0x584f51ecab68c84499430920255a66a1a6acd3f5fe30d5d105aeced5b1569a9faff0ff56cd63e557337bc7407ecd55834e4234d9bb7ccc4b5fb012a2254a516a,
  0xbf4f967909159849eb430d13d642aebf6664244a9022f6c3016984e56fa5a66d39e8abc24fd19aa58a331dfa16a5fac24d4b74b1ac68bee13014f4d397899995,
  0xad13e60213568c24f967bec6887eb2b0d4e8ab7bccc7b884c066a1ef5b3ee821eeb2ac4bd15b7bc167607ad6d630d99bfcad81fdfad13e42c268b05fb6fa5880,
  0x1594ed9526b090fd20309a5a76cf0de4047e9530d9dbdccb1a656497a129aa0
         ]) (by decide +kernel))
         (chk 9 5 3 2 4 17 (p512 [
  0xbe76c58feb5b4d2108eb047a96b096791f332668287c9a67eb1d1e67e1c5bd0584a42b3d8df61ecc9a5e8ebdc7baae1a67bca519468b9bdcd397ced433edfe63,
  0x3513e4229e3ac734c9091d18eabbf5826b0f5282fd58d8e1a30d69855d4efd9ea033b1a29b2761059db36bfae64dc851968bde5e0b70920a7e9fc609a24792d4,
  0x25321619bc42e3a9490b4a4b5c24964258630d0d42cde2527ec451d34efe8f7d8fb23d7f2fc2334923b8359ede5fc255f48666c717e47494a3b0d1a35b4d83f5,
  0x8ad14249b2450926997e8fd404f53365a30c64879abc259352e332f0bd8480b1417ea136f23a69d2d26475414445ac24848fd5acb4f6bf8583f61b291a26694a,
  0x8424d64d4849aeaeb1c849aa1a4c5fa96d2e0227696c6469c3509179345faa5c063a56480a121bcd3648f54052d66ca43f4df1d0c78de50b26528e8d38ca3c7a,
  0xd42d292a5fa3f423ab166a6c4759a8399a5efb105436421527e85b23d064cc34ae898bf48c9fb2d3d61a3f60b4b14e4359a7ab2c3d6428ca0a46551575fb3b94,
  0x5b3466c748c9291f28c96ea24648ea14608f9679ecaba58648c94d8cd3e506cf0fd86afe670b15b84cbc42486bf5338588cbf4a34e48490f6397b4c5a9524151,
  0xf94c426d9e47c346
         ]) (by decide +kernel))
        )
       )
       (br 127
        (br 161
         (chk 7 7 4 4 4 13 (p512 [
  0xf55937331a2456027d855bd58e2668aa7c8ab1c808ee4248acd55d49915539ec4fbee5e5251926b152829ab1e0f4b2768c90109368c6511060c665e7b4f966f7,
  0x15b183a49cd2f05762a8896deb3b2b6454e63f6775725f631154f8cd52466c5506292334c9575358ab1cfd1154759a3f5a29
         ]) (by decide +kernel))
         (br 157
          (chk 9 4 2 2 4 16 (p512 [
  0xd4d3998d380c846387b6991a34d2d54c55ea24cd3545014f469c1469c45a22832145469a2b2f7b94b2232d41460a0a6b0b58a9edfa2825ac5480b445abf6329f,
  0x6a5beb72929682a3254682689adfa2c5473ec4b4467f0863ecc643a0c6b0f558a8ca0a4cb6c71215a9322c51528c449625b2658eb312122aa9234d3808222a94,
  0xea689355743194637926f514a5e90e588de27423bd4cd49c84d6525214344863269b2429c9d24e2a1931533562f521a66a227a869c34fb94b44f62d428b24a09,
  0xc9b4c60a4f7b921086cbe4294a635d61dfb8f1ea7e9eeab897bdd572784f3dcf6202f71fa968fb90c4507464ee115abb0e27a8f1fa324216f518bd41c5441c85,
  0xee61a30d7b80c953b062b331a2f73190d19f1919e69dfc69dccee9b2663dc1c454635a8829de9612a27ac52f16f7dcb515698991372f2e6532b634ccd9798c62,
  0x28c6794e698c61ee67a0231c85a214c7e9dc3f5a224c16d3b9941454a3bf9ec485a68caae4cc51b3efe51
          ]) (by decide +kernel))
          (br 151
           (chk 8 5 2 2 4 17 (p512 [
  0xb83d2c4989e58a529688c96a69a7c8c9de1213b7b4045890199c759afb046a3899b45ee3dc80a821eac11eed199aaf7b3193320af710d99bf4ee2d4fd505669b,
  0x625255b7b9ec9e4751526a66c3531119475a28a868a62f77edcc388fd8a94923b8b7b9ec998c13f47ebdc8491da26b4f8504d13793ec72125057b27e2a1de8e7,
  0x238a64387c688a6304bd34c7b159bcd611d7b8f7c798ec3119424f73f5266b2324a6122949d7e9ee7b3b93325aa4a62f720ca30466b62c7a8fd3d62a5252d3d5,
  0x689ea93948f58ab1c630f58aa7da6404435a6a0d25ee7b2321eafd1fa8cdce52c59198089cbd4aba5ac9126cd8a886bf521202a0a4cb69992d454fd08e7b21c,
  0x1093f58ed13d43dda234499af4b163b4c414bd909217a8c1455337eafc4cc599bd8e3bb248a9094566a41486993157e8b1
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 17 (p512 [
  0x85153d6b6425f6b50fef71eefd4f96c2c57a7e9074a52d3ee2241c14da65a9ee491ea504c94b5fa7b8f76898c7e8ad9f70d41e427706893da65a9ee7ec76f69b,
  0xf6833588eddc2f9523442f8d7214e9358ad5c469a67b9dd561ea7baad157ea7c19288aad1dad9f61eab7d6ca33ec9e0bf49b34c626b094b45894b5fa5acd0a5c,
  0x57c98cb4fb889dc274b1298849dcd61ddee4f55e8c9a8232a57f5bcb78ae422c47f0c18a9414d53a1b7a88499b353dd154b4a9212fb2127aa8ca58cd9a9ee969,
  0x35b1c5a65234c6988f0a26280c84ee17749a821598c405a64690e378b1a8c7ec712d3d622777d84714c7a97c35aa43d59a68a3456d477a8c9346127e858d5d47,
  0xeb129a94a2229d6245551a0c043052642893334634060e43622d117a09334962a91fd9a6093568c2417a66c55ea68a342fd2d3ed824343fc059a1a6932ada31d,
  0xf68bec08d66ac463265466884f21d06344c90733baa480cd466993090c2498e7150238fc7739beca086f0fc771a25f6994d562ac4b54a55c87548d3649a4278f,
  0x14c7e8cd398f7334a3e2ca3c1ca67714a484ee34c8a8bd6998c2229ac859a4f7a869ddd6
           ]) (by decide +kernel))
          )
         )
        )
        (br 131
         (br 79
          (chk 8 4 2 1 4 16 (p512 [
  0xb69ea23ee322c5194f43c9351bcade2e1a39963639ac9a9f68cb2e5e31d8f4be861ee7c99a39d2d6315e5a8fb63857a4d73433d9572e4c7054c8519bfccd5709,
  0xac688e67b86899a424165ef95c8cd55bdc404f6559725254399ad686899901446c2c715785a5e54c344bd436099b217ac548aa227da82535012e511197159a8f,
  0x4b3d9964cd570120b0b25e43452a228318c7328cad9acab13a85afe6682850ac454a725cc056acd26a416423063225ef925e998b35e93356d115ad3b68933669,
  0x1112fc418fe8c9267c9acab1f6659569d2665a9
          ]) (by decide +kernel))
          (br 89
           (chk 7 6 3 3 1 11 (p512 [
  0x9d2d57432de439262aa3f24c49a1a6fa598e30cc716a4c921264df4b2967be4e1622ac11152c69665b1c31bdcd650d634dcbc31c7d7a885c152f1fcbd5aa033b,
  0x7ad2c5a8af485f2988fef71eacd17a1bc87a58f94d84
           ]) (by decide +kernel))
           (br 49
            (chk 8 5 2 2 4 15 (p512 [
  0x7a18d19d8d37d9015ecfe7b19a7b882b24cd5f83e612b157866bdc3d66697afc3f0777b9bc2133358abe1a3e42bd7a64905adc346687e7119a848f994c051e9b,
  0x398e4348757c86abef79d8609eed117e4241f698adb4f1f0d0bf5e8bf1bda29db1e5e4bcfb1a24bd33ad9f6a314799a0d1e6b05d84a0a06d1a31e02345ee31cf,
  0x3d46f0d15195e49bdcb3a8e3049689e4987e13d46b101b49af666afc58a3e661bd8e28f7f18f6f3fbeca
            ]) (by decide +kernel))
            (br 39
             (chk 9 5 2 2 5 17 (p512 [
  0xf59d432169d87cb24cd4e9a25f90919af9345038b7b8a1dbcfe2d43b98e58cd384b347ba12324cd3ee5ef917b34dee1dd3ad129669a1632509163498abd51e7b,
  0xf64b51520e2d5e276454d6859f2c718ecd196a5c24d1af6334bdb78f519a84c3482af4e8d31a70b06b16b0b97b1c4a8e2529191c55a5a86d2f55e9d3a8619a32,
  0x9b3f9bc669a2585f23e4d114a68b4e328a8cb12c4342dea2430b10c4da169d99733b38d342cfe87212968d310d3b2430b5ed1530d8e22ac7a58c734d7e51d7b2,
  0xbd43bd1c99c2c7f4d8fc1de160e24aa7466912f742d362189b0b95e9922a5368929863c54f70bd999334258ed30d3b3a6c7bb44d62643253a7ba169b57835b2c,
  0x9a2b6751c67bdb4cc98c33e4d1bdbdc699474b10610665b4cd6c79792ca190631c672ce219ee3ed1e8310632cd352cf58590b7b94e5e2c30b3ec859f68fa383b,
  0xa4d9ee219a209d6998ef50a6d10dcbc518d6418c7a0c41ceef60f55aa12835790b30ca326d1e2427bc34773f87a9a36735e8aaaa7db34858cb6ad0b99b261519,
  0xd30be419f6bf1e
             ]) (by decide +kernel))
             (chk 8 5 2 2 5 15 (p512 [
  0xeab5379ae5e23a9317f153ec8322a4548aa36b62fd158586f3d47ca2b0b218456975f2fcfe7b2ae45526aba183065f0b126a9183512f699d24a49f6a0c1676c7,
  0xb1344a51f8a5378bdb4d63219150c990a2b41859ec68a664851dad87d85a1242d0120c5ad2c9606cd13d8830ee7b47842d5ad324c688a6a513326a3abd202658,
  0x6668e5e68b1e69abe2bd2f15e699ee9b2c6a1e3cafe8e128f0996594b4991e1f8455ea90a02c30e63786f99a4c7a94a398bd14a5e8a57aa4c4b1ccdecb296688,
  0xbdcc328cbe1eb21434bdbdd4b2967b57cbc65abe2f6a0cbc54b0c66a6cab7bafe6993309b99bdcc15fcd363d5e19b2f0f74d8f6af2c6a1e3e126f1a2d19fc2ae,
  0x9b1ea94a1a84aad3b07a94e66424f9258f79f63c8299a68890a16cd1ea668f54657acb1eec3998f7a58fb1f2bd
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 157
          (br 123
           (chk 7 4 2 1 4 12 (p512 [
  0x9e3c8a8456f651c365a14b0d69dcd4331cbc4459a7c8d14752d62e6625ac5be5211a6d1979050f9a0c551d0b5afa5e4bf162dcce025846124c67abe979ae629f,
  0x10f94c57e67d9c5f99ea09dc96abe33c28e4e68258d7e1a80c848097f1db3ccc5061a525317e9a2485333471625ba72678b0c5c85a38f2f680e8cee105869726,
  0x82a5b6f61d354753
           ]) (by decide +kernel))
           (br 151
            (chk 9 5 3 2 5 16 (p512 [
  0x543d4ad378fb4111a5555152962a72662e56929f0aa8af5f2282f982c6429df34310b52d4e82cc62a21b154a453cc43045ea055150d318a886b265341345fac7,
  0x68274b152926c109669a32d1119325494c60b0b02c65a60b4456da27ab4d0b86ca64255464d04a0ca469c845755f29e8209b3352eaaf90539a641b24bd86858d,
  0x30a0a7ea2a3054e830cd29e66530cb9830d9090d3f4a7c7bec7b31898c841c4957cdbc658b14cc915e8cd609a23f485a823eabb15476df0d4fb4c324d14657f8,
  0xaf2c2868a742dea2df417e9a229d7327a99a1aa4dbefe30456555998a751be45561a17a68ccd398c96f94bf429d96ada161633342c3f21b387ea9c3f54e8688c,
  0x311a9f80b362a2337b3ec5398c869dc16a3bb261a94a6c931f646501334b69f067d9e329e9f268d364989ea42c94b4beca4234bd53c6501a08afaaac9aed5dfa,
  0xeb362a2d4a0c0459ca40fd66a733c204776091e568a0a327cd9e521e4670eec129a8a96a9f5cccdfaa30b555cbd999f6404fb829f2095868cf5cbe49998f16ab,
  0xf23ed012beb7c65722628ca5b214561a9f216a7129a4a62ae9a2b37ed2c30448c04adca4cf26667a6e1a5ca0a0f94f8fb3323249a9c80ad4465f3292e48689f3,
  0x294dbf4a0a161630d21a5be5af92167c91acd8a8bd3443e54b0d1a28cae45e90d6099a937ea7c988f53e5664f8c2a630d2630b26698c559a7d97305e9276d609,
  0xb12f4f9405292e432cada6ccf86a16434909f280d9e2acd17a2f552609262ce96ad45299a7724d9e25a67901648c14052d52c3418cc9336cf
            ]) (by decide +kernel))
            (chk 7 3 2 1 4 11 (p512 [
  0x73358e7ea5b6f0b596a32698b5a5886d2d6312601b172125a90b4cb09213b967af5f9495cc8a93347d9c4cc659a6f5233058a9fa1fd7350e42c72024cacedf0b,
  0x1f7e8b15fd9c30b752fe2ac719e5fd6
            ]) (by decide +kernel))
           )
          )
          (br 161
           (chk 9 5 3 3 4 17 (p512 [
  0x92527e973192c70b0913f43eb78a76585f52d192d84a5f29ab2c9bb1ace5e12180cbd332031908cd2e036f1fa8aa66266935653133616b94fbdc809662cd5f57,
  0x32484f915d8aa125abd4265f31996b2d8f2f186cf9291dc90b3eb7be6324652d1214b6c35f2be8c9fa9b42c1371932465c04465a24f232637e93566d9e664a4b,
  0x5248ad06021fb0b405157c8f910ba49a29abf43dab7217ad2c3d6322d44b5013da64f557e43631ea1ea808e77762d6f49ccc4494b7a91522a848809bcb55ebd6,
  0x196455217aa7c80832d0b66c051990abc00e42242cd1a3194f929404b92427cb2c6687d674bb18d10bd6ac24d152da35ea233214b6030b1298ca164648ccd52d,
  0xcc248a9498e866af4a1b7b16fd5ca7c7a99219a1f2994e33490a932914990a2a8cae4961bca765846c04a49f3292e4b6b3a5842cb990b34196cd305ea3063367,
  0x89f36f135848fd42ccb8c8fd464b580ae53e202859731cd8b66c8494986fd09697ecd456424151d4cdf24d4306028cbf4cd202f9b787c90598a66cd131669317,
  0x9a60c84f99487ec65722ca9ec249091d345f68cca48cae43448e906b97d98d150af2ca65dbdf6242f54648cb456a4fb393517f0b3ec8ea321eafd32ccd908fd6,
  0x65dbcbf1dcfd13a609fa18c66a4d7f670f990a660fb3342fdeb334d62a425338c90190b1ede2cd5f0b19a60a321
           ]) (by decide +kernel))
           (br 151
            (br 99
             (br 101
              (chk 7 3 2 1 4 12 (p512 [
  0x25a8a91a685984772357a3051d2e54931622aad90c65f22654b66ccc038ea4f87a9bc75405f2133091532114a5ac0446bd59a40480c2c8d202424ee46be57b2d,
  0x8c15293d45e96a66c047cb165aa3a5c99a2d4cd3e441aea98d047cd757a1bd3f1513146616808cd3e51d479193c92943519405322628cc2d014fc244f9198aa1,
  0x2329
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 17 (p512 [
  0x73d44b498969eb191828cc34ab94a23c54548bf424d306f86b24b51a68ea42bd7a82593e47c34212a980c75a35b16f5dc59489648f54557e4653f6749c2cd733,
  0x3151fa4c8935086b22b95c5c669632464bf4bca12324cdadb17011fa7a966585824059a2823d5a690a12c921acd576b72911a7cc5411af53e6e71985cb43356,
  0x34cdf570db631fa424b52125a86c6f648c95e9d44151580d44d63f4b6abe828699fa66c3547212031d086c86038b1417e9f26099a3f5474064373282949f2506,
  0x8f5435866d8a90d55d592af9342439c557b2921ed6f39b265b6f719c5c2c7e8ea668fd09d69aa3292c6420bd344937ec063a335018a849ca51d454f51625e992,
  0x386b3642544469094ea4c98a32a12ca44a3241542c121af51faaea1a90b365232443d2c7a9f3194345392260a123d70a426b6504a75eece2b1a64e97a5a96f84,
  0x1aa746447d062a45501a39af174b1675e95d23d9229485155a3a82bd1f22aaa0a32b9b7b262b141202c14c5fa82d24989f23f5924047ecc57a2d2a0b261a9916,
  0x362a34d193e48c94130cb52927cc665253bf498a42ae9ea669f209a6b699354050d14e833e58315b985456d3d642a0c04ca9261830d53c5429cf590a824341d6,
  0x86bd4159dc5455269ac45a90d68a965220b014347ab4c698f53f60ab4d5e3a6b0569eb0d416524c50134a80abaa3c351d908bf414af986a0c043d5a6324ea66c,
  0x40652435632117a435016485fa4d9a5548d34d5f7ac54869eab79058aa025bd7f1d10580880ad54142498d462a28250672f520a848c93d62b01b7ac62743f509,
  0x7ab4caaa0a1a70d
              ]) (by decide +kernel))
             )
             (br 89
              (chk 8 5 2 2 4 13 (p512 [
  0xda33938683d502c93e4cd0814c592182c96194f5b056305a7424cda5ade7be4e5213182bdd191865048cd6509b783e16ac9336b74b08cdec9635889a5e4d730b,
  0x5432553212a3290de84c65965b1a221ac919a68a62f71eeafada6c90aaa466de1dd1551cf91fb571fa66a022423bbf5016188ab04cd3791530ca7add2c3f4cda,
  0x52cb1ee554f552468a7caaa927bb0caa8358bc43808a4bf6526f26a949727b8d1224f51ea7586929a48f53f55514127c5e21c04ac986a8ca4df5ba593565c7cd,
  0x55f808c994ad4df4b1f254905988798c9193e4cd21290c0484a428ca9c1953d268af336ab158688ab0490a0acd3dd3a4c48a9f3194844563257aa2545190fd8e,
  0x869730913eb1b2627e0298bdc849ee152fd7c8fd13c7ba7f160924e8f52792d4e3247e90d2e62a20afd32652c108d2e
              ]) (by decide +kernel))
              (br 79
               (chk 9 5 2 2 5 14 (p512 [
  0xce1af5858cd18266a026f0fd80a7a8cad49a9f309212809217a90b299ccf64cc6096b4b3d460a435b359094044ce32f93d43e582809723049d09b2d66c359715,
  0x549c24f75c886b44b5266052a3282b05265ed2d72fd0b560ab6f73588699b0934d971d12650884c0531234518df73669f25b4aca66f956c61a1331283190d34,
  0x68c25f652d211f2f73d9014c4f72bb730569e88cb04f92be1259dfafb119202fd336966996156dee7b4e93509d41501a5bf42c50216acf2766a1f6a4d2d19233,
  0x1123d4f9418f53e60265af53a29412650b0696fd5c85561a7e94950509566df331f29a88380882a4d352f5725952d5cc5a4eaaacce1b4b68c64668f7b98a5965,
  0x1313edfa42c68cc4fb828c12b6b09ef311fb0184882b34d12a4b586ae42f94b7ea0a34d333d4fd7c8d313396be4a5bf57a34c24e96869eafd4d4379327d9eaf9,
  0x4698f52f4b53a9012150529492d10aca0b0134e96265332d4932667733e162670165b34868d31fa69af5ea7c86f294f7163096888599f0d29a5fa0a68c059a9d,
  0x1411269897c67bd
               ]) (by decide +kernel))
               (br 49
                (chk 8 6 3 3 6 15 (p512 [
  0x642434d0586bd6c634459c3d6535b58d15b7b4c9b3df1e17e202a326dfb33182f73b9ac579ee1732126b0d17217b2d86abc39b4c346cd1de1a68bdeb6425f67b,
  0x90c350566890d9d477cac43e4952b4f560a9da6fb21a242d3454fdab82f4b169c3501182949eabf14e4252634c84a4f464a4fdd5bec5394a5897e9491e9b99ae,
  0x1a282a69418cc351d7e88c96a8ec24476127eb047a9fb29212508fd4a535a485fa3acd5eae6ce26c4052986bf456ca386929d1c24ee2cea525a9e93384947828,
  0xadbdc82a5a66853bf4cd2a4912c6f95e899c24cd3e562af0d13347a95ebfb38cf21a3bccca719a67abeb7290cd09abd1fac31a266b3e661dc7c9a37b7ba3c506,
  0xcd19e53d6c3052dada323f460d045494e296af8b26b5bb3896b3cef3308eb34d1
                ]) (by decide +kernel))
                (br 39
                 (chk 9 5 2 2 5 19 (p512 [
  0xd1064861665ae4b0a3a414fd8ca629d0d1619063448eb0c3f69719c5e3c6790552663a37b85c8fd3dd370d1fa7b9963dcfd5e9a23dd095cc647b8f74dc751e77,
  0xce1608ec35297da3333266a319661886a96b142f178f266345315ca53a38494b09b99a978b0c9868b92be530b106424419733357a9660a75fa62d7f1a260c851,
  0xadb3c9999a8291517c8f7ab2c19c5ea0c1f8de5399bec07dab625a6ccb99ac60ddbd9e5b0cf13a58b3433eb6bd869f28c9f67b57d9cb18cf16c689f6a98690d4,
  0x5928c9a70b998fd4a5210963797a1bccfb78794a47e23a5a9fa9b28cb7337d83ed9b093e4c90a7283338a84387ca790b4d964a441c35190bd204de23cce1b232,
  0xa7cc548aa1b1d3da3c12984d06b62529091542d824a55af511536a4248586424debd6986f19261869c36aa8c8c92d50a4648c99a5a9a70d23d7a9b1ea1eb1548,
  0xdc342f69699ae5fa141346b70d1366591d456dea3ccd9a2432d52cd10c17e9f226da3197be2c32d0642cf72d851936fd0b665936f7258d12164dbf5863dcfd21,
  0x8a7a34eb658c3e4cd59b78f623315415314ddfc7a8b16885cccd0b7e94703651d59258f937ccc475197ed2edefb07ba58999f2bfc642168cabd0661946a594b3,
  0xc37b829b0c838590d2e5965b4d13e469c746588ad057932eb285a3b1910e6199e2d460c653d4ebd6de0c32597ac13e4699417cb2c485827ca6c7cb443f732a29,
  0x10b3d4cb06f5f4cb17c75869728587c141c2b45053d55986dbc4cd8669946242f52aefd0f80313359341485eb0db7c544150d7a90d6690d68c74a38
                 ]) (by decide +kernel))
                 (chk 9 7 4 4 5 17 (p512 [
  0x342d63182c59bd8642d1d344192c37e99a68dcc4ddfc4650b3f5926887c2e5a280a3a8f20ab08d12436d4761b8bbd882ae5291f232e525cc644163294c2f46f7,
  0xfb4dcccc7d2c960bd4ea169b16cde56d4b14b21b27093ec8f58cf6af0cb246126894616cb692d5e498cb1f862c8f6593709316d13780fccd2be12cb344a632c7,
  0x1f8b13db36122a4f92522d8f6358d1ca4b999c05faa301eada16aba96347090dcfb4d85d6590b55d4b06e9b132cb0d84b6b7090cf4650b84967182fb419a3182,
  0xb34a091942c64ca53635bf4b080c1b2db50b86aa32166a524342f5292b61a9b2fdfafbb389b2324657294c24948fb66a330bd1ccc5fa6a4a5362c4f52543ecc9,
  0x3350b162479ec3f5a2831013f612c32129aa32cb0bf869726895d2170d62dfb7b0f5344399929b86a1626cfb2db492db192e50b475fa4a5192fc17f0d3d6428e,
  0xfb
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
            (chk 9 6 3 3 4 21 (p512 [
  0xec8f4a4b39acc619f8b084da6feada6226d9f6727e8c4759a4753509d96a96d1ada322d414d5b3988ca4cd74b10d7e91967c2c358b566ab6abb3a7dee486af33,
  0x5ebe63a05b68993191561f91926d5e67dfc16c9b6789b61afc9e57cbf0435827129e3217e47a3b0dbdab69b31d9c34632263212022bd5633d37197e94151e5a5,
  0x3e59256c93688aca94854d5012be29319a5ab646536c113635b45fa16cb4aad0b26c19365254a558e1a80a6a404f955c857a1a6a594b0d2973566867afd19101,
  0x4f594d9d7e242cb3ec8f2ce4f08094d26106bd98e698fc9ebf2bc19319499867785860992b1b2c9b1016589b0f91d2bd575b18c8686499acb62efe31d1c8c929,
  0xac24fd41d9c4459a25acd4193c3f4956099a77679154648aae45899e4547e4f17a688a551b1cc18d33f632869775ef3e1c59e771ea274cf7e87e9ea8d2c62a34,
  0x93d63220aad98761436433119a419a665898b3511466f634c6f32c69a3d190cb52e5a698b118ccd444ff7b59ede465352a4b519afd1852a62a2c6523052619a5,
  0x187b121ad96184e3cee5ed7313a8acb44c96184c8566af07c97f156494d7a9113f5091faad8c77aa02565013e632c996a3c5661a4343da12c730c63ace2a21ac,
  0x172113a648a55558e18f494f566192c7888c758c84cd45ccf4aaa7b0d90864c5521424f529ab5860a02c7435f72d0b95661b3d8cafc698f6486b64b511233214,
  0x16282aaac72747dc4496aaaa5b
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
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000000002000000008000000000000000000000, 0x8008200001fff400000008200000000000000000) :=
  (br 85
   (br 143
    (chk 9 5 2 2 4 16 (p512 [
  0xb5327ea02cd0f926a268ca461cca0a645d66a0466abaa0c153e282999bc53e8296c35151922d62a66a430514d3e52d1f294c76aeadbf42b333265f290a7e56f7,
  0xe523378b7af4324de813d8a524696b24cd41c91c1496bf49c8bd4845066690be5052b6fdbee8cee0fa469735d5cca0b12b9a462664d09a2944e024b5fac50491,
  0x1f37b25a29c5ec617e699dd2d999054fc957a3f4813d4cd2162c6024057a8892a505eb170aca22b1669729f0997a97219a7ea23573d60b2b5ac8413353ed6cdb,
  0x8f924b05aa9fa89a7d9a4cc22f292a5f28aa747ca4c7ca5282a822fa2ab17a87ab4d131394b54734ec7172025950164919565f23e4b11f252d745d205eb33216,
  0xccc8a865ab33327b257c95d4561a2744968ea54555245d251528ac0505295a629499858a53553262f0125a4d5415c9339ebe428357bdc144c9f282a832b1f280,
  0xa2571113591abea0be4134a51f32b389464f8ba816698328c8ad74434d27c8a33350140b2444959595925fd542fca38b8a37ca2b197e8953346693d8c9925596,
  0x30a313d19bda2e56c968f956eaea395b224ef7b17e5191a42c8d529f3177e8b50f964bf4d38a8b550c446463f6322d60b1518a66cb53f6309f589466484acade,
  0x2d48893a9f15bbd84ab15722e4c929532fd095c5d5b26512256adc4519528fd5043da0aa3c0451c65299684f91195ad56f28e2ad
    ]) (by decide +kernel))
    (br 123
     (chk 9 6 4 3 5 17 (p512 [
  0x259a10ac9335fab5c792d324b9252528bd196a521b4d6492b05296c992d3d92616ce6948732e6ee2d27b2145921a8ab248aa0abd32eb94a4de42d9f2bbe69f2b,
  0xd96a824a51944d097e8fd4a5215045c92b0982d1f3e1023e60a4b67a4f5519a866a0693571054b59a7ed1c9aa32c2aa34b1072cefd628949b4fd66c948683dc,
  0xf225247c247cc860a505491f30951d137e8f90b6c352146513a093223289d05737ed9c7e9f29e94d4e63291d5c9ea429c8b0a33090f6454f92d8e73d536af051,
  0x4de4f4b9afb164648cc51672d907299dc848f28320248d9a24a9ebe6bb5f242334f94f65a9185458af98ce7c107194b5f2fd99a7c91a8209cb3b0ea09326f15d,
  0x99326f52be4ee12d6392a90e2c8cd5cc5d2e0b2316a92a124d4404cd9aa06be26b0126af9c791322b4120b251f24e91a5fe82574f9968bd9e889c266acd2ba40,
  0xd0f9314a71919a62a0c4059a2f5f3253d97b55c2969cb164a4ca66226bdc6495abbe49e50463a6ac52952124aa0a7a4790744d25266b9e2d4b5e92544c9920e8,
  0x29b48eec725259cbd9291d4cbe47caaf09a5c4c3c94a5744a933094a59a244cd2648512df23e492a5a794a4e65188518a2a94c43302949bcaf91d0614652b148,
  0x2a89924ebaa394c968cd3e63a2f6435b0b5334c5808a0b14cd7ca0d8e5348eaae5752d334c90268f4a69ef92321bd7f7ca949f33067d8f1541e821dc92bf6321,
  0x3265a2964afd10751c8980881575477e90112948682ab88c9557af90f964a32a528f07b38282c52f63292be490a5a92d6c668df07d18f92d54110a505f284b14,
  0x14b08ca950764c14
     ]) (by decide +kernel))
     (br 163
      (br 144
       (chk 8 4 3 2 5 15 (p512 [
  0xb45c66d057af507b3d56519a8292a5e9eab12021459a2f5ea9d919014a49d2831719b2b838fd44c24426ae5193d4a587808b124d0b093abbf44a539a5c059b13,
  0x50b5054341e0a4a656cd10518f0152a2a2b6d3919191628ac05118b89996a92926a545480c8cb7a9294c5d9b6310580841d5355455295892641c83ccd251632,
  0x5ee1aa1c2d1917a94a1a92a870110d529875a8c74064b0524a31685e054916252ce52950e024
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0xe099c24c77ac5c3d62f3594846a02c74ac5489b10d621365aac4917a8c752e03098682fe4aa794f959eac74a50d82911525355347aa329e94b1727a82cadfb2d,
  0x530524a495618aa0e3b8c53d8954a5257a89582c26972b256297235253580a324ac2c4c984a32f520284afca352f1641c52e2a45c46b1c95858a983bd484c06d,
  0x11088a924155fc5c55352ab3d669ea0b66997ec71ea9aaa65206c9312af586c242d73e5fa2684bf41eb05849a644d154a48d7ec6457d19cf9094657f33ab9192,
  0xabf17494a54657799851ab741464a594bf43d509a887ed4466a0a4269e2d7614a73f87699554655f181526aa57dea8c9412fe0f0915f4662a4654afd999052b3,
  0xdbdcccaba2f5b28248c7ad062e999176be0f4b165c7aae63c4e1a1dca6a32a49ea42e26c72560b09115a0aaa6984694164c5d1321689a964a032e02a1a1b418a,
  0x8d9a7ab1e922962c541326670110b22a83dbc5fb1e664cd4b94bd4a5cf62e28483a2acd0f5335138bdbc3346e45626c722a3dca66a55c63a2e19a29dfc8bc1d4,
  0xcd435054f8ba2644e6ac724686933505394358e50ca196f4359b334f5238b858a831734c88b1e52f526a247013250b63c142f72345513929ea224b95ed6f05fc,
  0x4d51305b479264d96350d4fa094f4685aa66519365718a669bda717266a587b529254
       ]) (by decide +kernel))
      )
      (br 126
       (chk 7 6 3 3 3 13 (p512 [
  0x758a444f98ad7cbba3a476babf9985fd7d8f2b02255d3991f15296164e525aaa3226a52a830bcfabe22244d0519574bf10a548408aa94d05558a91952e7e6743,
  0x4c9357c26e9281224a528264941a48c99e8c9192814492d52bd47c94aad97ec5c348e91a4f58b485f31913d498cd232a0d9c4a93d504f55
       ]) (by decide +kernel))
       (br 144
        (chk 8 4 2 2 4 19 (p512 [
  0x4fb8a94a2473d4cd014ab35f24ccf948d4320f351294ea1649a54669f2bd1232c59ab58493d40515287550ba88ca4204a98a8ba9311199a6a5559a84af5eb17,
  0x350506f99a82d320309649154ad43425ea93073549252f5a64f51524c4753a918b55894a898a594926815759a295234cca5b1e91abe4b51d4958ebd133a6a726,
  0xa88a1a495414cdf22747944e12bd252154f64f84e932a907e40a6d624a56f16213f5519503333ecea1f2cd2229aa025baa458a3aa0c557af518e99a121f2bd4,
  0x265522127cccd36153094549f4f4f93ec2a6127da550d4149910999a5682c953a2d533132b94ac84c34549369f09d4046540a54eacd0819996a2d525649435be,
  0x5a92b82a2688b1d0d42492be42fe9f266166992d
        ]) (by decide +kernel))
        (br 139
         (chk 9 5 2 2 6 15 (p512 [
  0xcd2a51e7d1bdeabd0de4362a57e4644afe67091a63d4cd4f48ab169e58e4634e662545e99ac74f45e933668bd2c52a335339e97351b4c64891ac4c966bd4ab2d,
  0x2caddbd43638264a45723295c2c4d5294ae9e52535244a3a5a4da624650c95d7d6fc093d88a92cd047c56829192628ca9216809269b64bd488a0e91a926490b0,
  0x80afe66c7129b48c9488c52dd464a52b5a92b2d35b42eba454f92864556e548934691385b34489465a8a342cb566bd42a49342d9a2350b7aaf5024ac91a6b5b4,
  0xccc9295f9994b51a4e02d3272a1a469584968295bd4aa2027cd2d6fae92914badc051129691a72f909620c9533a4d021ea889f2811eb5d14ba1a575f2528895f,
  0xf414d6b6a31ea28688bd65291a6b632562aa9ea839f7a96f2c71128c4da56f92de88a7a1c51a51bd5033324a95a4652d234952936855436665188115cb389b40,
  0xb9c042c4c92abd4499626d0b12e502b512613
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 17 (p512 [
  0xa8b352556c952534958bd412dea2750d7cb250252d0952495ae87c8b92859b571720fc6f2de122e258c26966998e9382c543130928258c35ea455f282cb6574f,
  0x34c909c99a9394c145ac8c0b12fd4166992f948d025debb5b1f6699111bcfb7a824d725087119c43588a924c6d4789d3d9694ccfb7cb3448cfb668a1314f25a8,
  0x671093988316c7321a7c4b5a3179292beabac64326a2f638b92f53f5b18e4a6bab99338495e4648c3343f83a1691883a7acd18f018acd68613a8590d2e53594b,
  0x408525116393e13e7317926812aa9494a7cd7431d0d4d49f40c1c21b551e48540abb0b8a8c742427c77c4a2b07968d315525266be62a3e4c984b1c465f257d8f,
  0xaf62192669909029a3c8642526d3267431269b1338ac2c23c9b1edea828fc10c9342eaebde3c10d3384a169fcf8c787349a67095fcac555194a4892527a992f9,
  0xecb71bcee33ecd4fa061212986bd5352cebb86f0de81b7b1c9aa7e2b331050fd8e4fa1291c4c808734cc7727e1242d090b1444b9c043ed9ab9c258f6fa4d0c84,
  0x29231cc527eaebfa97092963bb3e13f7f67c7a83f1bd9a19d7a5
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 61
    (br 143
     (chk 9 6 3 3 4 19 (p512 [
  0x972cd996b10f7649f2992564061a60a525cb3673918fd404afb2cbd97bb9d3c7a8c3c2d5f13747bdb363b418c9202829056494d7ad3c32529b1af685d1da703,
  0x3483c84fd193a321ac1a7ceed32424acbe28f2164a0216f82942f94049092b1dc6d2e89ec94e94107382e1c60e8f2b66ca1b2e5229f2b32cb1ca5ee3dc2d6566,
  0x4e58af92b4a12c4b532c5ec56518f915fad9bd232badec94e83e4e69c9922bcae52f71fa629ea25a295fac9192f51ea7ea76635e90d07ea2b0186b153e1927ac,
  0x398a7cac2bcef0e121bdced2b5f92b4857b13c9592c2d53e95cf446541416568d1f2605132b9dcde193414b44fa0a64cec96c4c2d53e3be2d0611a9189591b15,
  0x9c157250a7c494ba174c51d9dc4f4cb126b9648c54953e25a6581f4438693b39bdb24ae57ce65b1722e50ab7a2a39afc9cca6c6fd07ea77155aa4a574ad24cae,
  0xf0864ae3282a048086f86af56a4648c94a64cac635389309e43336734c92b4a47317a49ae57e0ec7303cb24b586972324f54287a2e4cf13a713049eb318222a3,
  0x28c5aa7c7acac5e93f630b54fae42a2f9828c10ec628a5869ea4053a9
     ]) (by decide +kernel))
     (br 137
      (chk 9 6 3 3 5 18 (p512 [
  0xfa58c50c57ba9652d9b4733c2e696b31069f51c1c2d61a5c8b3d059a57cbf2335d27a5f877412ba5fe4c8696dfa3e50d28c86acf6f196b7d7d232b6b7afe132f,
  0x24ab96a22b614356f252b7d5d8d495f24a53580bde97470b9849ee47ade1f27bdbd2b125669f28348c80a4a26acf925b7a35573145e98a7cd1e12b92e6b3b4e8,
  0x59a168496eae3e501129a0a56929414050d90b34669824d4f926a4eaba7cb344adf259b051a8c864ace163e5572d57a0b15fa0af90f95e982b33f92b2aebd62c,
  0x95c83b3a3c32e329d94112b64a752921a4eac4ae48d294656f4351e2570d5bd291fc4198fc390d3790f2643464cecc5519871052e57ecfcad2322a7ba46ada8c,
  0xcc940d2c2f5921fd9a102c9868f9334c94eca1a964fb78278eea1a57091927d256b789e6f193232ba7452881648c90ff0d2de46be50166ca4a590d2465ea32a5,
  0x19a5f9932d504abcacaf96a192f95683baae95af
      ]) (by decide +kernel))
      (br 129
       (br 55
        (chk 8 4 2 2 5 13 (p512 [
  0x31f2cb19a5ea6ece4a4cd51d3b4acb7c068631cc943492b3501256404f9b7a969ef729e3997927b29252c73dd0d9d9ea282849eba74ee86424933dca5b3e5707,
  0x2e765cc86a02a52648095c73918fd3247e9756d1153160a7ab1c909053d54164a130d9591940495c24466ba848c195be495d04c994d1c31ef6c18571cc63a0da,
  0xf9668a132464a330d31cf24549d19aa59e6033b1f221b0b454c782cac2b821af4a553c8ca18d364d3a31c9d27aa521a4ea649e5be962744569f0d2ba53d9c8cd,
  0x2de4558e868
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 17 (p512 [
  0xf58a52c21b350b208cd3292350deb4f1623d5270747853daf82c2d012be4f8a3abe3727e033b1927ca0e2774753d9741c9f50e9665b1c2c47c8cac5a3a3dee83,
  0x6d334465025ebf44a6cea1c056a52c94b0ea58fd4f3ba381bc0463bd464a52325f263cee0e0c62194e4ee9eb9d1e46334505f27ec646509ea5a86f5216545013,
  0x7207ec90cfb798e28ccd3e83f4f50553bf433cc7b0be4454c11f8ee0c9368fc778690b3e4cd4e91927d0d27437b7c067653d4352c4863219a4ead50996dbc968,
  0x5453513b318feb121b3d202a352e9e3e57f7ba9c969969094718e15d4f31d195fe8e83b2e4659c3093259e8e3fd3e761dc8f32ee6d324a7e96a61cfd1159adbd,
  0xe021f54a0c67f31c31e5a3ea647ca02a566884ac4b911a968faf916b015e94b41d4f1496ae130d071a3ca5ea8f1921cc437c9294f50d485ea60c90ced7bbf915,
  0x36be8ca7a7ca645fc9986a52cfbd68e28c3f9e4b084c9eacd3e6564067747a795c83947252f93d492896db68e3fe3cb09724ca9263d7c2e479c1d3e56730e218,
  0x57d2b0c595a0232c66cac27d3c36485733e487472be838cfcacf741f4660c6705cb3a79fc24a95be501b390925b9f1977f1095047d68e027cac43
        ]) (by decide +kernel))
       )
       (br 149
        (br 123
         (chk 8 5 2 2 5 15 (p512 [
  0x9949bc2b4cd6498a3044c944851264cc85fa11552df266c961a46466c94a3a4af919266a8213c3fbbb1ca59fa66c351e324f917ca594f505923e5634949652bf,
  0x7e532321245473608a72b4cf2843060a2b98b0d7c90520a2fc649ca2a3998b1cdf232e0a52c7353c342970d31eb61f54b66d4e9d648c71cc658e6538da4158ec,
  0x3c5096a6498e949474a71f4919a4bdf2949098690d4a4466d3251f4e6434bdb0ef92b866cbd8f4b0a7495f23e47c99aaba765e67c46b3ecd3158e19af918264e,
  0x1255852913b494e265b1cb49cca08cd3f65a9d8f95895c49939289053f51b77196304c94a59a4952d32c9f7ce7ca39398c84fbe4e694e
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 15 (p512 [
  0x16722fd059a89a98b094965f15233211512525cb148acd44a589586b67f8497b4864b477c9776bccf19e4793531d05584cf8ad3c3e46296b092332186d1e5b4b,
  0x429f849154243d62b191093d687071ea182c5bd63347909290ad4148f36847ab4b6c515a8286d33d295465e5cd2f2b60e1832948a34678c594a0e7f16947a524,
  0x568852c5eaaec34669ea17ac523529868571926699e2ba35672f15a3f99e7ac1c2ce0dd6caaa9e1a253352c294a1a1c48d5ad44c56688c98b612cd2982d1c5a9,
  0xb054a4b14649917d2615a62b1d0d21cbc4257a598fd3e4de3f92dadd3d7f5707124c7f63864ad4fb6691921494bed077a8c53d45862aada3c668f5334bfc5acc,
  0x4c54c531e472f5381e54f1932e4998e1157ca1a7ec2cdf8725ebb886c24c753c8e9e32529314d785ec56ca58c14628ee5ea2afd22a94a1af90cd456130718a22,
  0xf8b6949213f4f50b6adb270963e7e8e68d5f1ccbd9676389342736426be6f22a274c721c8e5e57c639fabda4231ee623250bf4f54e4b9c86ba4643e927058486,
  0x42c18b2358a1659a0ecd18259bd443511a3a7651cb52fd8afd19a1cc909be12564f962c3b33ca
         ]) (by decide +kernel))
        )
        (br 131
         (chk 9 4 2 2 4 16 (p512 [
  0x1bdc698c734e723cb023dd3665c8cfb07727ef6598771b88cacc9f3c8f51dd1f4b9784f9cd4b2e463bd439a97012ae27ce61c6967bc8413e7352cb966d268709,
  0xc907e4f9c4b95feb673ab87f5269e2e4c53de96252f752c5ec637ca9673a397b1474e6f63df3f5b61d4f1f23dcef4b47862a6b2d51ccf2822c4c56992667dbc5,
  0x809f246b3409b1463a4229ec933ccd265257c93c50592628a12534fc59dc5096a3e59a9f2760eec93360220a9b315f2bd37bdc3358e4d58a302c77b867e735b0,
  0x9d992485417ca024d52d3e49ca829696a90a742f5f26299a282bbcbe969db1c9d99329918b331c59c0448e9621a827d086a58c7809f2cd419054353b3e440d04,
  0x6b327c80b1e872113b1fcfb638a517263accbd1729f18efb172a79f64ee227d66925524a18c5a58fe65b1cd3808b127c63af43eccfa1d25ea16ac94854786c54,
  0xac718c3f95b23253470f5ad89b1fc9f58a024d49314163858c94f93ed9a34d8b5ec2c19341b1ca47db3e5e316bd4a4f521a5ea1634c97d8cf592a46cda38b92c,
  0xbd2165e98
         ]) (by decide +kernel))
         (br 123
          (chk 9 5 3 2 5 15 (p512 [
  0x113584a82bf22a5f8cd44ad42fd8a5a8b166c94b4a823b95d50477a49394d44bd6b8b8c88aa5af93364a5b6874b1392f5f33b63919101c799b4b4ec59c965323,
  0x16a1a32324c53091a13c434194318ab52853e31ef64647e91a5095d8b3b9bf372f192668ae2324dbe4f249519529a30ef6720b2f07f350632137b368fef94796,
  0x5aa0ab7b1662e033b5ec434a71dc9fc58f963d2c21d0c466f631a3c3e53a3575b4ee1a8c89f5fc5aa0a8cb1c8f4188d1f2868cd4051a4366b4f26b43a596c65b,
  0x494929259aa922c315476b65268611e77a7c04868c54f89e4352959c246485ec971624ac7284c922a31c77456ae4d6923265b1921a92ace9ef9a58c728296c34,
  0x519b791e8315a50935484774f59224292a068253c9bb18b327d2124a46596c7a18c74950121a63a7c1df161dd3a4954363a0ccb8c7a1a9e5b9d9192528cd3d43,
  0x63f4cd1f3191251e5664dc343e74686a3e8e296b32328ea5277a7afc4dab69282feb6c714f6499a77a38fda195b233434f9bc0863bc36f62cc82992a3966a5c3,
  0x1251fa8cd0d0d2127ca1a8cd2c3f686bd96
          ]) (by decide +kernel))
          (br 145
           (chk 9 5 2 2 4 14 (p512 [
  0x3486ca49e3e52f59c86c656709a591141509664c52b6a794bc5c05432a22ccc752c46936f98a8adb149b84c34a59667c9150e75752e1b2916626cc586bd65b47,
  0x164a7a669eb211217ca0284aaf296990d282505675760261e0ac70f96497a1f2c92f6ceadaccaa9619d8d37a89db1c3d4a6d3b3ab72112f4a61a23d7a31497c,
  0x8494b58e2a9eacd4f2f272314cb4ec504cb4ecbdb3966cd22a4358e2329bb3ab721b191521b5b2034306331c86a0315486b673ab8f526c31d5bb0b1715232455,
  0x65a90c3484a6420309bdac652d6326cd386ac4b398e5ee12424849469cb1c77589322c480a6cd390e0cae32c648cb52d5fabc5438c843e4f5abac63d6426314b,
  0x27923eb63d4cb52d4f0913e4358e5d44f96715446c613e7c99a7ad74495f27aab6972d0c7808c655d4b4258a27e86425153d5a618e62dec63c546394b848fa31,
  0x31c9f3ec63a0259ec65710192ac27a8c791e632cec618f013d6af5b0c6ab862c0437d5d8ea70fb17ab30f29f3f8c719a992c4a49f
           ]) (by decide +kernel))
           (br 151
            (br 125
             (chk 5 5 2 2 5 6 0x26c3b24c212f986a7c84a1a47909314c14053f4b (by decide +kernel))
             (br 105
              (chk 8 4 2 2 6 14 (p512 [
  0xbe494a65ea4f1223e54a434a395b21be5626322a2061290909297191fa66c96de27a4568292be41f30d3d6b7094983d5192f682929619e932f928462c26169f,
  0xc97b7e8bda04c7212bd212b114a36a7aa7c2c2c6828491d486f6a590e1a2429d2423153bb389d63b247ca64294c9484bd7c99ab1929155ecc742c96af6849469,
  0x2d265f2505fa848a0be521282fd2528ac261a2f44a5263aa2ac92522965a90a45ea05358a5a7ea42f932451cfdadc2424d92f592b1c4853a5e831e2b414b4997,
  0x5bcf524a90c351507ac56b66590d32cb14a643632d215dfa4a6433b132a785ed05
              ]) (by decide +kernel))
              (br 95
               (chk 7 5 3 2 4 11 (p512 [
  0x649434e3c86ace134b18e5a99a1b509498fd448c7434f517ab51fa63c962a2025aa6d433d652404751f24260292b1c5aca462d8ea5c36162f45e94af93256321,
  0x26b68ca777b08585a320c6f92cc305f33b42e2b6309ac053d12684c76b63e55d9dd5ca7925c28ad5ce1a29eb9be6ba3241b859412d66a12563a52c92d4c12f56,
  0x11d12d84a3b2509323cb6c9c2c92a0b3b096c
               ]) (by decide +kernel))
               (chk 9 7 4 4 6 15 (p512 [
  0x93f5254a480a4b21121ab929a5c344958e868ad909e43c9fa628790f2c5a5936bd13a24c9d66894d2cc7828cd2f4f29920a4349d3d4867e8f24647985a7e126f,
  0x191727aad62a80c8736414adb16f917af51013e6169ab345054f8c8c929521305ea8085cb25018286099ac914a5393abd598a521a92b345ab053f15a595b2ccf,
  0x570b9c34cd31c48632a198f6f9d99763af863d0431e764d8f3190f966c0456ec6f5010d93418aa3a15ca113b8c9ea552e8990a1b198e59a9c4e95cf2fd16a173,
  0x282b361a506036fb1886d0505464335324faae29c844f8b5368a658d592d54f32eae5b157acac658cf5aeead7b639152d51d0c9974cd16e2b3b32c86a777b22b,
  0xf0b10bb9a9e0f94d71e8f3b94f598714fd2c85a32658b327e967ad0e125b19a4656db791dad8b30ada16c92e8b33cbf412186a034164a5acd1fa2b662a16fd19,
  0x59097357cb9abe52c551d13a2b95767cec4189e47c2c12d94dcd5f86a2a13a80b245733e761dcc73e6167d141496de537e97b15a4fad49687abf6e7571494658,
  0xb150aba32fd64a4b299db1c63a027a8acbd53542e1a4348c942a099af91824356a50bd4fa2b6a1d2ccd928c7284c9063bd4c98287130602b5161a5a1a52d8f2,
  0x370b327ce2629e485a872984d2c8f2f69687aa4a8d485924d57356c3389e1c8ac7ad7c24d738cab721a581931990a6b01a18c9946bdb25fa14e9295d55d257ea,
  0x2425c99a7edec434a396a835b2021d9414b5461dc9f218fd62c7ec3446683219de6c66905a0d7c539729493e166710aa19d671566880c34279f23353e
               ]) (by decide +kernel))
              )
             )
            )
            (chk 8 5 2 2 4 13 (p512 [
  0x492d7a93c5f925454f5639214961b5ba597f4645758eb0b4c90a5b630864852db18c5274de294912d909418f91637c9fa7aa75a64f14163884c8573c7d2cef47,
  0x9906d7e5f2e6a192db1a3c3d58e1f3257e9190b691276122af0d5be4213a3b378b9232c3d5d077b10931ef6b3278a734c5388c406de5062a4656184acc465f28,
  0xc2df15424aca0a34e2a4249966cb4699fa9291546613350b62035b21a39b19a72125a9a896c94f5ad8fd3d47e9eabfa1e7d8e3145b34c868c57a87ab4cfa3b0,
  0x92be482accab9252e48955c9efd1fa1fa8ac153e5f91559d
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 165
     (br 123
      (chk 9 5 3 2 4 17 (p512 [
  0xa886b059a42513495f29f2d85cb4e4951ef911ebe925b7a1aa3c0c11d264147e193053e496b32261b87330903379dc4d61263c4ce1a9299e669732f7ca7e1683,
  0x3a202c994b3c598b340e0a41cb3668fd9624a84896f9254678cf9190d4965e4bedeb3166212928564b7c93c6492ac706e192b997864cbd2563a669324699a6a4,
  0x1932494cac3163264cbc3e48691b0313d926f23283a5ecf14240d01648fd967309523eba4ce8e4090d3b8a7505254060a494679926f14df2284910ea1d652a51,
  0x93e9da6701256a1a76858b11f26fa085ca5247cae12162cd42e4b052da4c6689f2d8bf1355fa32f926423c14a717711df213a0a414be5b9588291c22afca7c59,
  0x117d257cafc29cec17d66aba66639433fc2c9608d59b2447864c665e9da1607f2365697d450b848bf25689a324eb249fa0895c666622b1992be48498e1c48d97,
  0xa95cc708d6698f252d85733c2b8c73246495ca24353e5b29f0b3facc4350744c99494538470563883afd051674f3f8c93350551cbdaae63cbc63a32471514654,
  0xf8614158e7f091648995c98e35e8d274ae7710531d4a324ae6788133cc90ba67992513f8433247c92a574796c19a6d31c3698f0b259963244c93a4b27ca610d9,
  0x3240
      ]) (by decide +kernel))
      (br 163
       (br 133
        (chk 7 4 2 1 4 12 (p512 [
  0x784d6c9a8ee19b21036c95f24950143642c749c4caba0a7cac212c80afd8e45d25192acbd432632aaa7a89c162a12cace3e062f490a5eb9106465723fdbe12b3,
  0xb91918eaacd49d87cc666ab9206968b701b79394f50d22e639a6b7cb4c4aaa9ecd71e34c539a6c72127797dcc584a0a1ac78aa0222b61434928c0c9603599091,
  0x7ca2b171dc24c838
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 19 (p512 [
  0xdb0525a4c2598e49ace570326a7ca1a808cd2baf99089cd7c9ec84d30d3afb2c2d98e4f6431319e5771e1f3154350590d9e464360e0bd5ac04f92cc9941e073b,
  0xb62e59a46435062e4cf24248e1af518af9838c7a0ee60bc4718ac38de3b29cb0a1a252f92663f2646fcfb5e61f1ecb22a67ccfb691507d723d5095387c9ead32,
  0x5597a7a2ab0d4a49a9231928bd561b0921a94c86b63e59f14ab314ac733c4158e8bb4c1dd3d669a664c85964848ca422a49584a0a4859627af959c36572d2da5,
  0x7a92f638f5b39011f32523269bd6424256d2130d46420e1266c8cb6454c12fcd3107464b54861a69b1663bd44d4f549996ac8d3af9614659ef995ccc8cb22425,
  0xe1bd8126a40ac25b10d62a7a929292e48d3166abf26a8a862ca496d37c883c349d7aa321cc8f1f32909148440d857a4aae60a930cf3b9262f4ae454b6b395c24,
  0xc862e5052933cb38b73ba2ea3918bd1299aa42c924294be486a531748d665ec64cd4bda6a3d4b38cdce5e162cd3147a98b29043588fe538ec3157e699578a99,
  0x9a31cb99a9a72f659251a70524b6131d294342d61a94bd6564d5154946696a29c7765c0627210cf06c1f99ea323290a4ece0c94987eb12a4b721a94cd43d652b,
  0x5ecb0b58c866da491495f32b101ae99a9a865b254e4a52fa0c14ad8f9a089498256d8ef98b9350c8d063254dce5e2cc63ad459a9d412527ca82465eb170f5639,
  0x292e7174d4b2c9445c8cd053d9191758e6b0124a80a7a2ce46f515db6935b9cbcac8c933d6649459c062649492d652916a64bd62e3e66a3d5358385729441ace,
  0x1
        ]) (by decide +kernel))
       )
       (br 151
        (br 148
         (chk 7 4 3 2 5 15 (p512 [
  0x98b88ab34c13e65621a8141485b05921ea5ca8686a4acd32482b053216d9f0919222f014ad9a7a864bd5053062a54543414494f58295a9929ecf848f530632b3,
  0x9972d330521404f51254346598266a962a9085290d64c55217a89329d1922b4f82a021eb01a1b1c3d55154a167711934df219a7cd3e0a3e4f590cac24cf51835,
  0x18a9
         ]) (by decide +kernel))
         (chk 9 6 3 3 4 19 (p512 [
  0x462b2b0b12d8a6259dc668f53e42dab66656ccb58448cae2a1de030d47866a0ab9434146c922b055c8cd454a786e5c7aa1a16d0d669921c4a942cc95c9e56709,
  0xcb4e8cb5389f3e45e9324f9e55b33196958cb584b094f2b27cf31522a60893204cb6698b018692541cb0bd48ca02585192d9463d5192659717196498b562d612,
  0x8a99f2b18afb12b3cadf2523a2066a494c990c048ea2a5252531702f9115324f96794e2ee8324e17055c8830f35d0e649ab465c797a9497c84696b5b1eafb19a,
  0x908d3256c713a9098eaea56b5085a02c72cd92a713e58e6b418ac145e98a3aaca5a8f982883325013152b3347da0e958bd92be4f23d48ca0f1719a9f24af9b78,
  0xa4798e32ca3648a65a22a8ea4abd256cd908c5192c70734accb63c548a99b217ab4c648b94042e4a14ed774193b59c2c5381bd263b8b77385b1c498c76499ad3,
  0x111280a7cc913a19ab9274c79999e83192639cc15d9a8f65860a430d1223062e92be657150c74ce166587d4ce321969dd3e4a958a10cd85a674117a66ac42f61,
  0xe53e2a4c113e5707cb34bfa68fa1f4c78ca4ccf598c92344648d86acd17117ad97e8c93e27cb93350645d4f49566f9858cd27c43501a79194068262e4af99d90,
  0x56f9152b0a1af528654a3a8ba4a1548145d33649012f53515b25475f22d48b96a5b4adeac724a3053586ac228292a5a5f85dd617ca1b4f50e32936388d23250b,
  0x10b146495664fc3485917aa8c92e55992a748e9014ea
         ]) (by decide +kernel))
        )
        (br 171
         (chk 8 5 2 2 5 13 (p512 [
  0x2a4c16e2ab386cac90b3e4650253d9f2983cae50d242c791923899673989f2cc7caf65056618ec949c84d38584b24c266d3bb99e5aa479f1f2cfafe564067707,
  0x56772317259933668b0a5291ab40eccb5ca92585654a6ba26b2919eb956b34b8962f5849290fe53c547c94e0e65b29d491492de6e129334e0a56c5f935475f28,
  0x167193d48ca870934c13cc7418f5598314f94653e27a0c9485e67a32b38489d082a7e2a8499f012131965886a0259c
         ]) (by decide +kernel))
         (br 144
          (chk 8 6 3 3 4 14 (p512 [
  0xe6de67b2e02334fb3e4409927cae7611012c59a7c849b3d5ab9ae61219a4ed0cd331c67c8e0a19ab0bec258a3529265eb1d2b7a9230b7505628ebd4c94161b07,
  0xa330919a495f6659414d52d23333638ad32e52f5232928e65bd0317ab931f3e2e51d408bdb98b940cc719b3356850eef9f5bc476e640ae4b0ade63a744cece3,
  0xb2d6522f4a529b3d9c96f31e4acd14a34c94bee3a63e264766644e82284b6cf469c76725365a5363232d2d15a81af64af90c9252b328ccb668a19552d67acd8,
  0x2869ec54bd42c5fcd42d96f8e8b934e7a50d
          ]) (by decide +kernel))
          (br 150
           (chk 8 5 3 3 4 16 (p512 [
  0xda6b3340e030d28228cb5868c72135b162cb18b818ad84b1486a7acd7a858c353d17e7da7ac1465f21618499ac4bd48499af92a2c4c8d434ec91a2aa1cce9f29,
  0xa98a325419988ab1ca32ea60d744899266892d05518a9544962aa8ab5f21714e5f28394a5051b150c946b143262f0b1755862e53d55586bab17a8a7cf50b8289,
  0x8631d098998b325151a63ed2528e2a2b6664f456c955b4ebe42d46496aad4ec262e056a4ac77cc55091ea84cf48e95ab0ccc81d0c3e50581cee9f6f28228cad8,
  0xc662e464892b47dc044945b28e2e83a76c90f58aa02cd2b62f64a56a9291a0299df445d3b41df62c50165e2c9d925919338bd7df2c70cb809f240cc7568c73ee,
  0x64a0a4cc67a0a832cd962ba82b36574f2331710745432e0701206cbc14f5a7856c262e8f256a4a0a22b2b4cc2d9f70119280c169e45485
           ]) (by decide +kernel))
           (br 131
            (chk 7 4 2 2 4 18 (p512 [
  0x7c5ce65bccf89b2c808b0ace832cc9293231cdef9436073b07f4ce123ecf507e1a77714c674996709126669f24fc0f3e24c5dd2665ae59f2b2924cc99ce5eb0b,
  0xaa334345c07f9f99ade034e13670fccc7f31c102c72e666296b74f16e294b799dbc1e572cf41864b3d17598cd2127cd3464935b398f15163192b63e4f55b9013,
  0x4353552565564535eb154644d4c78
            ]) (by decide +kernel))
            (br 167
             (chk 9 5 3 3 5 15 (p512 [
  0xd99ac709e4f8c15852948d0b58d749292b3055d13deb9f1963c90b32d9a63ab49298256935564ada4acb0906f4188cc544f1ccc96588ad86164651d95c0df333,
  0x1619b1d3253565c0c9d89dc34c7919618ca534980895c653911923d7bb0c2c63cd49594a8aa130d2c22571533e1285ca4818b7237a84fa4c7ab3464906c10737,
  0xae3692d4c7668c74a593058a8cb24c538c9658f93d466c149292d2624ca71fd67151052e52665b3e072b08ac2ccb48e06b2935564ada49391621bd8a4344ea96,
  0xad45aace5207941526ad87941566b927254ca59e26b5b29c7a858bd4f917349b48f94898e930b0be55aaeb2c32cf5324918483ea126096c65a45f2b326aa48b0,
  0xf092dc8c27292c2df27da020cf92a47011063793259be480a0a19f015ab146099e3360a7c8cd0fef959c2e073b0f919b5b56972b2a0a3d43d52a869f36919660,
  0x9d6641b2e071713e27d09ad98e6793d818f90fc8acd53d2989f1eacf1358aa7a53598b328c495f27f20292a827aac35b4149ab3c2b8b95a9462f4b127eb64a59,
  0x2c7c992cb92943286cd196a097ef9948c99a8f91028c9ea5d49f5561b35152448b32d266946bf19ab57a90186ca6124d43e673612027cae4585ea62a3c1f8de2,
  0x10540572c7c94808c1456de948cd3d56735574b990d282a1b1c7cc
             ]) (by decide +kernel))
             (chk 9 6 3 3 4 14 (p512 [
  0xea04a0a9299a5231f0d91ab50b7c99f155276b6a1858a04ad2659685ccc9e93da1aa229b01254b732d9a6295150d5b29091b265286cd45a9265995f86cadeb09,
  0x5d958b31925b9665bb9a0667d97291924f8652b5263990d5ccad44d976f1829ca6617294cd6270b6689196c5a5293694773095912a0c551319291ac59a434954,
  0x2de661f27aac45893a992b9cc162736498aa765c0c4c93a4545faf44ead4b685894dcd196289f44c9aa7a4ce872b1929aa3a4cd3d58895a6715306730d226809,
  0xb1e86b99615cd6f19291bd4b98d31fd65962c78f7d8cb8e84ab166b0103e259772536f23cf9419012028ca73771017ae3e861dc809013d47925666830de2c46f,
  0x8cd3155acb2de48d336098e25699946c93e456e8699b36525bc126cd25299a8ede42b2492a4660adc94847b12c91e4bd66982b1a0bd486982434c7266c1ad8b4,
  0x13914192a7a8ea529988f4a65749126699226388ece547732dec78b15a53314
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 123
      (br 65
       (chk 9 4 2 2 4 18 (p512 [
  0x2c55fa669153364a48d2d999253f4abb5639cbc869ab97adf3b2e6839575056f9da328990d9986c82a324850d3e4ba314fd2d4e25b8583e6768fc147cc65369f,
  0x192754a6f27699b3c609058ca0e92849b268e89acef653d4728ef910966a672513b64c360633d1944c3a902204366113340df24960a1fb7b40c3e6f3bc2c3283,
  0x328b58698c4360693668409e44d1dc81a6663629334a48686330866e2cde771f2232f9629236093d9e9b16f4cc7c94b4729e53cbc22507648fc7ea26415331f3,
  0xccc1f8c64158e3bb1f936584b5414161a4947d7c8f94798c44e8e97895184964bc8f1f93c7ca1a899412d592c72d87748c5ac0d9f3b095828471fc9d21a4f1dc,
  0xac928d0314a5aa82cd82891d5c2091291a02a714f252c2b9903417c91f4b40ef5f4ce1a8fb25fa4b47ca432f2431f31c41d6a2e4c73787e4304f5a87731cde1f,
  0xa5c9fa206b9af98e23284b37a331e5f432b64e8c92526f81966154a796c94d0c296870331c7c4b52f5061a90862a7462a0495141649bc40986062f66f3b84d61,
  0x294cf809f2455932d0c9809f34119a3f51112186a2341648b12948f1fa84c352931e5a08e86d1c4f55cc71fa2e4c7a7d7e333326
       ]) (by decide +kernel))
       (br 45
        (chk 9 5 2 2 5 18 (p512 [
  0xc902f910995a664156f469015aaf53644d434ec448b13265a1258abe632334c94bc5f829334954b2b0861054640f4bc3e32481464aef92965617af94d98d268f,
  0x2c148cb94b44d89b95c14a14f9cc6694a648c9192f92961a3f4f98c94159e2619af91f2c90fa5aa941fdf24654b3328ea1c4f0e3e47cac45ab254619a289122,
  0x1a648774e92d4a8bf48c588c137a532b1232b9427719a4a860c14bf8698d3621a635183e57e66c27828568e2bf17d9226ca3992bf58caca193637c2d2626684a,
  0x63257958f92c45ec9498286cad1f0fc144ac617cc65363e4c119a9ca2ac91823e50217cdab11f222af96495ca1909058ba4952b50d2f23b1c17e0a9f85a4c3e5,
  0x8be494a63f5392c4234fd2fd724ec242fd9b2519a334c3ce60a2e5934109d649632d061455924949d325f3191922e4c17e9254d48d4660ac71f2648f93f65a3e,
  0x34d8cf15c639154892acb319fc609257c9fa17af92b8b13044ad3b0fc1495c653663a7c56d29318f927d053f4a50bf528ae4f9de76648bea318e3240b50c8e4f,
  0x3c792c45887c679398ca468d18259a84ee9b0c13247e1f2c9334ae434950ae67acc258ae7702cc559a7cb1d9633c8681e379236792c908069199e571427719eb,
  0xc92f4fa334c25709e4a8a52569798c4ad8ac7192579c8a566b2c7ca5e918f9306564cd233372b678f93047c99ab133c248c138c14414cd4688cbe5625aca4c63,
  0xc70
        ]) (by decide +kernel))
        (br 57
         (chk 7 4 2 1 4 14 (p512 [
  0xd1932931d1a48446b3c4ad5f8297f0d17a9d4d9053244c92b0d31c97a0663d7c964653e6f0f2435926790327c4fb3536136f93352620649b24abadea7c67370b,
  0x7ecad032b8c624d1ebd5f905162bf0c19597e67ca48e9b1927c99e1f2c73265e4363ecb18e97a3e678993241e5330d19ac7c38cd08526656c933f364ac31a070,
  0x4ea424848b0911e13231b34cf9482bcad2d40421a
         ]) (by decide +kernel))
         (chk 9 6 3 3 4 16 (p512 [
  0xcfb997e2a4cb0d05d5ea749e58d052353e9b2989925446a9c539fc2661a6388d4acc79994c242f94a96a40c713059a19ab52fc609f3051f29d5e97b67a6c966f,
  0x232070b2ce91b3d9b29090a657e465155a96340e0a3f5052d467b3652634d8b519a5aa6453875314ee8d2deb3b572908d4c952b907f66b1c998489f254c34c60,
  0x327d264850118b2d10b48532bf17e2a453caccb7ec64204914b5f23022b1948166c14245125485c5fa26be4a93885ec64cd48c4ac159e9d2563b88d20acf7c9,
  0xd1331c91299dc62c8d8296a9bafb2c7c8758292a31c4d4684891aa527a8ca570d1fa20593295388131c64a9cfe29c9510a4c90d41d19608892fd9ac709d7c99b,
  0x5404b120a80c459a4cc992f5f22250194c8d1e9b12bbda061f32f28f6b09164c244be0a64d04ee2f94e15c2d4969b0ca2b98e533f8b30960f30532503318794c,
  0x7c8d3a08d40c14ad152fd20640cc640ccf2ccc7a5667a66639192628291a5491c957e58ceecd9494708124e061949e5714c3368e40ca37c9632c62a6317a2072,
  0x356a4ce321f58b0fa8d0cd80ad519b98693f4ab907998f94b5059d9213e6566309a7e932589210af41416567f082be57a2659b255f87c8852d4533faf4668f26,
  0x21ac93f8ad26324a79dd2917a6692c3f27664925464669929d4368ea7867e56b5d1d4353d19259070b311e8f4141441d4f95a064b3f8be935fc2c9da0613258b,
  0xc7132b9a465718e51c4723c3f4cda39fc0db165f1f2668f93f68232632575fa4ca182bb994312d7cae6a1a64535f8bf1fd467ecec4c9f2668573f8be5386399a,
  0x5f524b953d2528e
         ]) (by decide +kernel))
        )
       )
      )
      (br 171
       (br 149
        (br 57
         (chk 8 6 3 3 6 15 (p512 [
  0xf4bc389724b29238a6d92bf2329e92a2f4c920b93c39053d451d8a648c57e8c990be5a624cd3136499425a9a631cd35891564cbc58d1ebe325211297aa6e46a7,
  0x3d5255184a4e5ecf8d321af9a3d7c9492fa387aa5b4725a3e41442515a39099ac3467d15a3a3f294dc8c3e58a4e88fa66b94990d4d82e50da3a7b095885cc254,
  0xf231c49c256b83b4c498659f2cd4249316a84a42c9bb8998cd0ba4d9720a7f47d47c98f51964b5f30931c3060a63b24de2250729f6767da78720a5a9a61fab51,
  0x659272f26ab098f2d0fd4850997b2453dfa908673f42f4f26f2deb624305434828cd4e5fa96d3c84d1d
         ]) (by decide +kernel))
         (chk 9 5 2 2 6 19 (p512 [
  0x7cbd470954bd217a92f7eb4cb616c7f524649122e4a582b342273eaf8cd305519785cb14c930515a7bf429c997ea1319498930a764a5285bf41fca764bd566c7,
  0x33669fa1f27ea5b4757cfe4ccbe378cd22a335153fc249693252132fd4aa929b5f867c24fd0472fe127edec9b09b5fe4d678b07f65d33a7a5e4bcb1a3891d6c3,
  0xd314e61dfa999a71909949936265826289358afe523b1268489bcd94d4141d8ce25d3d0726c3f533a7d9da6096170964dcbccfb997b1091bef72f44ebe1627f1,
  0xabe57c6f498316127e8dea794ef969849bf50934e3219a60a4d7f610557c890bf63219a60a4d7e82c35723263053686e1c425056694a7e884a66cd17262aa5f2,
  0xf2127caa5a7871a649a8e8985b34d0597d7c69834df3094147c9a6fd4aa26bf8687733c3e4de66a4c4cca753df2d3093379a624d3334d217cc64334c149afcc3,
  0x79181fa125868e7f1dc6f838bf19a436734f13f2f7eb4c8a8c518a937c9625a8a11f2d31264dafd9a243191522452d425f267cb51630983b4c1972d5aa0a42d1,
  0xccc9415092424265e89bf6320fa4cbf4f919321ac9e7e12b590999d1c4d9092d8bf2f5fa4c42cc93d50282a8e2c4b7948a94be429694f2527aa5b4747c37a42a,
  0x9e0c1324866f858cd3f4bdc248697f4f3f84348d4f53acc47d4f2266fc388e4cc25bf6be0de89c365a08d26c9597a9f0914e9493224521849826f1f2474360a4,
  0x16a5f9fc772b296840c552d648cf1b51af54161a33ccd0b153d2f284bf416125a96c2fe1333949554b482ca4bf0fe415193797f157ea6c4c93e1093e4c65b1bd,
  0x324b92f6298b94a69e284859de5f0905aa125b4ccfe3bb34a786f2dcfe5389d4fbf40eecd848812d4bf
         ]) (by decide +kernel))
        )
        (br 157
         (chk 7 4 2 2 4 15 (p512 [
  0x332d8e22a90a66f91920c564d055559d4f7ec344859a3f52140c04de2c3213f47ec4d5daf826c7da0a663e50190a4d7e4b5215351d0f97ea431969cbc51a0307,
  0x34cc0f9056390d0f986d75338a95b69c8c3f49e999a64353321a6690d2cccb7c92982c56474f1018689f5c90d21b21669193e499849b249fa0941aaa5b0d7e89,
  0x1064de1c32642859971
         ]) (by decide +kernel))
         (br 145
          (chk 8 4 2 2 5 14 (p512 [
  0x24469a6628cd1d59273adc24648add254151d9a41da632483ab6cd34ce72113e59cb311ab399273adc561a33d4f63c33ece8083bc244248d67d9d0139d6e529b,
  0x9b4f4852f20e84ccd4744d8e1a684c052913258b348296ac132466992b386cb48a866d5473908f228e2c4cf6698155602102a8a02aeae61f65869b34c52aac0b,
  0xe63d499d255d50c66a0b35a78d313a568f333027a0c3ecf29e5f091524cd9a6998f6388ab04f51295aa66cd1eb41a38a14d486b4c53c665f2109f2cc67ca43e1,
  0x3350544c80c645998e334ad4153eb919a9d3d4414cd44ca0ae5f218ef93366b7d14f7c9eb2911963a025a9927a99b0d06321a662755a67a
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 16 (p512 [
  0x4c8cb1f1534e9f0bb1cbc499664045997b29d062dbf63e08abf48721a18771fa9f19f16cde4fa4e5e19a969835f4541fc7790a534741c6393e27ebe3bcbd9713,
  0xa70d0c934e1a8a8d3a0c84bbab6b09a77b14e57e664168253c66dce2a1a659c352931d7b11f66a832196b2cbd87326d6a4552140424c6f2d4b64ddce82999292,
  0x868c7d3d8b56c2d515669fb735ca7c434f51ead3ad88c91a2599c5bb9b1c4250620d3e63936136fd31f36771fa505094664219a832328f90f36c9ace16192b99,
  0xd048089f324738a9a632ef54061267cb43e44f8de56c25a7336582830d2e5fa84a32832428490965e6c4263214a838092145509b0890b4c99c54fd1824d9a6b5,
  0x92cd674ea6e0f430b54f97e22b0113f0919296bf48a859b261a27e3e5052d809bc2d65a0c70d0b623acc9fb7dccb388fc8652bf34eb634d090c98a9a68f90990,
  0xfc2d6632cb316631ee634f3f0badd1c49aee599354649e2cee64569ecd84fc54809ea64c84648c53353e56cb385ae4809197eca63e4143b92659c8484ace5990,
  0x35968fd8c9a69b4f84992145427d06812b596adc1d8e34cc399ecb2824ddaecf331fa6585a921464961f8f54670f7b8598b9999f6396b0cdbd9093d4de10c8ec,
  0x2c29e29e6fcd9a15df0efd278434df152645059b211f2fd4f89f05ac859266bf41d8555c93b1559b2c9097234c2c6324560e831016688d34e1a484c55cb2c839,
  0x595dc7eae6698d34f93513e0fdcd675b20e2b6fd278bd59a748ca432904b4defd5dc77419264642d65a82972fd136334d32756a3e683214f9410de2665afd59c,
  0x1
          ]) (by decide +kernel))
         )
        )
       )
       (br 144
        (br 151
         (chk 9 6 3 3 5 19 (p512 [
  0xd10d7ea2e639554b602c99987ea2ac9136b50b542cb619a776590145496a8282b3537731521b61612a49b34c14dafc649fa7ca3ed3b185d16265a64cf4adeb29,
  0xb559946434c14d9975f0bd2d4a194a85c14f966afc24d7a5491f56d25669f2d30a18ed2699b1e776321a3992d415969d94145c7dbe4c710d45da650a022957ec,
  0x9319a608cd4341f1dee65fa6e160f969b24c70b563bd4a3a8634c9b1dc6faa8a1319251dd4a2649b5ab359621a5cbf4a0b3418285d05fa47d0166dcc64886d04,
  0x5930d17ac70cd454cb4edf28695b193153e5fab999b4cbd99a146c9334b5b78a6bf4d326741202699fb5b8686393e73101ada862d883a021dae5198b93e27cda,
  0xacb19a304cd1f6af872c97ea033b5c85fb2457d9acb2bf3b16af563cccd2ab2849419593e2e50d9d8a4a175b41e3ea390724a6499af945c3eccd7a9fa1028abf,
  0x149328c44a6d0b7ea2a5356551e122cecdabefd45676c9868fd0f9b39464f27c84d9429dfa4fd241c54930502b297e1f28cdbd1749a8f0b2024f864e047984a2,
  0xf5406ce4057e4fb346697e8c96a648a12fcc92d55aa3c26de28258b04aea76334668f29910960a0e91af6828ea9afb18284a3aa6ad418c777aa022f54d7eafc6,
  0x43509465052cc3790513e5bb995bafb2c859415754313ea142cb73b1258ca1aa30bf62d23326027a93e1eabd24a3d4c93ce06123ecf90fbb3a2ec91ea808
         ]) (by decide +kernel))
         (br 157
          (chk 8 5 2 2 5 13 (p512 [
  0xdc2d4e09b66ad4f929a66c94819a651a9d63051628a9f221427d66449827cb344ec560a5e63213daf2b6b0a7d7b698f927c172fcb28bd2e6b2a8c6466d06671f,
  0x8466c8d720bf85c655b48d13638d34b652f920654894ad5256689d2e44958e49572bd266cd7cac48584d97f0b4a5015a9f22fd4d2cd2b92880b2495a4af91664,
  0x15e3295c0d1320640d7289c0480860bf4c796a330b092ccd5d6499a206c92fede2675f1a642e6660c644ea
          ]) (by decide +kernel))
          (br 143
           (chk 8 5 2 2 4 14 (p512 [
  0xda0b632b6d34d96340cb1d0d97291f2416b23d57327234d757a97f5f41482aef478687ea8e7ac0e52334afd6c24d93152ccc146469c14f9103699f299d65732b,
  0x9947599031a68cc0445d1259bf4a1a0705498b71f29916e8327c56a0a5aa82c11125a93ac965ae41fa82b24829facd81ab669905404f551c7e9175745de2f55a,
  0x7ca0acd1fa54955232fd5e8bf3246497f0166dbc679052791541e062f5670d1012c57ab54d841c0d172b658c04a1c144b50580b35969d13567a8e4e5632835b6,
  0x5f96542cb36494766a6c64a92326669cc04b1c14c8b165066634d2d51eb6f51fa51c52a0ed320669a1a936492d3e54743492a8305668f9554699123e672c91ea,
  0x4e449d1c8592a4f99acb16a
           ]) (by decide +kernel))
           (chk 9 5 3 3 4 18 (p512 [
  0xcbe42e50db08f93f4af97e8ca4e664953315b85d85a7092666596682bd4173034cc9e9fa82ab6c9206c18493361deb2908599b053f606999412c5eac744e8f2b,
  0x72829662ccc11a79f808b38cc26160bd9aa329332e27470c77aa0a266c7b4cc7ad8b0b07332ccc734c99d6c5ea3a34cc77aa0a93b3885ac30320626692b4d035,
  0x676588ccb5255055b4cca1af6ade7c99afcb0a4a99ab6a1a0e7c8d32fe02cd12d8ca0ec10e62df734d8b0da5772c2d326daf41f3e3340ed8e934349b5fd8c639,
  0x743acac6ad8466061f2c6566527ab4c45da691ebe0f9f133809295399e266d348d0d246b9d8c82bd492a1a83588aaabf33b285893a60bd4c920f252c691c3683,
  0xd83cce1a4a491907b3a2e41ede5bc83d9e5219f2386ccf1648c91a2f294357bad8d34cd0520b073f50d267250997c8b558882b1d82f531e69ab7632c294857e6,
  0xd8c941abe2ddbc1f27ad554983a02b18cb3ecf52c67da478fa1ca5364a55f41ccb2e4c70cd4d927630de405074e9494f50765dbeb7171678ba0e14e80c0c918c,
  0x52a1ccc81a862e4b4a9b43998c753d7ca1e3d965dd194ce161fa831fa7a86f3d45bc3abecbb787eb3f4334cfb48ec64747ebe458a1684a467cb242f71632507c,
  0x5461a54652f5cf828ce61f23f8ed26fb0cd4ea2a3e4cd94a6c66c2d5b330b7bd50b99a06182fb499662b485a468ea0acd3d459e665de069d4dd0d132861615ca,
  0xc1455ea6599f5b1f8cb524a6a7abb93e5dc9f80a16cd27af919e5893e444c76089b5ebd50213d5dc9f172f9408aacd246949034a53685c0466adea09962a4d3,
  0x1cdf63d683632525fec631d92495f286869d04cf21a94d2466d45ea17b7adfc2a5357aa0367
           ]) (by decide +kernel))
          )
         )
        )
        (br 150
         (br 148
          (chk 9 4 2 2 5 17 (p512 [
  0x35a63bd6d434ccada8699ac6cb2268c8fdb1a673b97b1c649463d4c932d0141d3b48c3e67665d1d17818cb51c4da066598315b19052c654a0640d5a82b25fab3,
  0x2c34e2e5b24681ccc8ba06a314781ced9af90f5628a35293245d2319a82d3c91a66a510966a0299658938588332e863e499d3cfd5be7640ccb56d17a38cfaba2,
  0xd486a8ea7a86212c5266cd2fcc6ad38f808b134d091592fc9b81a5e69b244c8c926666cd7a826536bf0c92962f2f7eaa456e2e26d3b81917245414be6645ccb4,
  0x5d0ee1823bb2c82c2e06162a3c0e2e12a67c3451e668fac641687037ed246090726d1f32e063062e4151321282b373629283c5c5aab71f8584ed0983c0d4fb2c,
  0x4505227e8955ac2ccb8f87e90158cecb58b14aa82cba3c0c64ab6254cb60865c0c953054a0da32e8f03255ea21b09056a66129566c5c4bda609565a774781a2f,
  0xa7866d3cef630adb799691a762d
          ]) (by decide +kernel))
          (br 71
           (chk 9 4 2 1 4 15 (p512 [
  0x309b32e1303415623f4d32736d0bf20dfa69a0ac917a5496288b15038581dcc7adc8d033133b41440cc791a1653d7e1372351d1d1314a449f2668c78acbe030d,
  0x90c545592132f9a8884b34294c96696a5ec5428d1341592c5388bd1528492f7aa0ac50c73d4c599ac681c552234ca98894709ba3ccc7da762569dd1d5d99c556,
  0xb15b9094d4225263990595b1d9226d2b45c2a56264c543ed8e8912b2366bd4505a68b85faf44b818833ec3d5969db34c942c8092f2fe8e9989941e7666a4d8ef,
  0x404cd31442cfb80a134910b6499b355ea5634d2a51d2581c148496e27361202c7649012743f93aa94e450992324bf54b154afd23208a54c550763865a5719528,
  0x1112862a62887071322a5625ea2426e9ea395d274a3b2c83c2eea899095265e45547041ccd96838bd4dc0d5d669351dc69b1d9301092d1d4f1933bb7880b26c6,
  0xb0cad13
           ]) (by decide +kernel))
           (br 57
            (chk 9 5 2 2 5 16 (p512 [
  0x7acaafab7092b6aa97efd09a495fafb1fa7dc2c4052357cbf4dd8c2f5522d5621fb7b64b4e1a12a588ded36387ac5c325a63c9338bc3477099afa2a69b1d972f,
  0x543e485c259a996589185599a2efb51d0653c4269f3345d4628e6f34c0d4177a97e7e91541e0b2b49b1c9a8d320cfb4f8d32121bf3669a6cfb8b917b095b0f9a,
  0x6096a62a023152b3d1f68ba3ea31f2bf7e9013e47cc144550795b2416e568faa4648c956a0a8929e8fc8da70d15b40d0795a4662c7eb172b2fe8e05966a84c12,
  0xc64609933912b8894764c148fa46c59123691f85c048083796e66e1d5f3068e83b2e0609532d8238ab42c4f5405914dd1c5f880abb4f107bdd1d3665c0e123ec,
  0x880a2e8cb24cf2566a4049521636b25f2404acbf44059a82c2c8bbed7a22f4f47d3f6f0712c458cccad7ca021928ca56f540464845eeb3328df280d8d8229ea3,
  0x8999cacf541d5d2f5171eb192c454962859963166b0119e416462ea9ac050583a2ec92023250919efd54885b24da1eacd8b
            ]) (by decide +kernel))
            (br 99
             (chk 8 4 2 2 5 16 (p512 [
  0xedec5f94758c64b4cde3b1a6182355f90958c8e5b0dea1ccc5f8bfbd9a69992d2651cee27d331334193f0934d963e4a09f2fd0bd92a0b1522a9297a66cce772f,
  0xb686e7d263b8c909f03598669a6998cd32481c373e9310385ace5634c5993c95a1b053f67640d06415193f4f914a4cc356f22e836589951d1c2135b17e17e6f7,
  0x63568698796597f011eb09077284cdae95af91f27a8bf098f53e55b910bd335f28887ac24f956d669e3d456506cb17f0b8bccccf8cd2251943469a671516fa1a,
  0x15bc15c7f41e769195b2ce574f42c7aa5628eb6918418f57ddbd234ae2a85c5c83a1657d872128ca221ea66c0e2b4f20707958cd42c5ba1a4c536de2ff22ac8,
  0x1f74348c8adfd
             ]) (by decide +kernel))
             (chk 9 6 3 3 4 15 (p512 [
  0x8238cbc60cf53652525254bf498fb51830d05a61eb4f8187caf49948ab48aa4681d74678609555956280dd5912463bcbd3648c3352a499672b40606add1e130d,
  0x92ceccbb18a399d1cc089b24ca0ccca09a73964864c05195058a5f535525413e5832f7e880e2ca92672b182fb2f695ac44beb6a787e53e077322e254b627d411,
  0x48da640d059d8d37dd3cc7a672f8087cccc7c996324f9ad93d95c7c9da3e3267a2ceeb4f26a4ed1f4ae9ec110b20c9b5fa26a92b22d541418bf23e6099eada6c,
  0xd925a98a146c98cb4dea4f5234ac5a932a0a734747c9293d41d4f545f28fa22d38288d67c26b752aa0a9b44d0b31e2c71f28d3b81d1c3153d2f28fdec6d81955,
  0x63890b48933889542762ea7885a67172674f66d75a642cbf3ecb51f28b96653d1f1d8cac11923e48ca7c654ad83330b3c4a0e53d478c9193267303152282cd28,
  0x3abe334c997cedf228e64c0484a0305202fd44c64c645fa0a66bd466a32f99adbc648b13ee66519065f91728cfb122518778d08d3eccf56a8e95ccd821b4a32e,
  0x2c7a93ca327b19a38a914264937192cd413d46690751d1999c262e0fb8a8cd8fd3c5891985d1c7e8cd1f6a53f5a72f0958ba06335f651e17331194060640ccda,
  0x7e1e60614d5fc0d174e5fa4d48d7ac6422b2b48e9e8b94f5ad0b4ad1713264a2ead99a5f092b24254f4968241d4fbd9731550534d9632519859194067632d434,
  0x8194f45dfa5499b39196b5a16b1a76af8cb1e4fd5ad3ba7a7a15282b14aea06c99aa5f011
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 148
          (br 89
           (chk 7 4 2 1 3 11 (p512 [
  0x98f8c720a9195150ececb26c29df33b1ea28d9341a3c0c4ed416691741672658a3b2491a86cb5ae061f33b32c2ab5b4ed3665a0ac914665ae497a2e82b062b63,
  0x2b685947d590ca316c10d97b262a9ca9f3b05fa4c80ced19b3884b3501a18bf4e62e3d4cd20afd1933
           ]) (by decide +kernel))
           (br 132
            (chk 9 4 2 2 4 18 (p512 [
  0x32824cd7eaca26434f51a6f958d443059a679fb5d95ab74720a41596058c355d2a6ce63d6d0b6987ca2ecd0812b62e6598e859f34129eb2ac2315517cbee672f,
  0x569e91ade2069b0cd2551a4ad035896fadbd499c060f433029aad6141b79fa9ab03af5ae2e888669f2b1325a6818bf53d611925899f032825054f699414457f3,
  0xb7c5c8a8bf8bd06675b44c8b8cf1f6334c14da04a8ab465c5e664ac4d9962b5f22b51163cce9e5047cd44c753d17adc8cbb8c145480c0e822ff1e3d53518e21d,
  0xd055b3319a9ca82538f922af5a78f507ac44cba7a2e33d675ad17a8a04889962fea2ad16bcfd06660bf33eaa2b5a76781cac5459134e67aff554ad692b295d3c,
  0xa9e19b0753d6e6790b53c85a9ebf32c889ea3d60e3e4f563becb39ea31d1764b4c5899a20f55b3ad741408f943464b1c4460ea7d34469f23369e8bd44658f983,
  0x34d0b22e88
            ]) (by decide +kernel))
            (chk 9 7 4 4 5 18 (p512 [
  0x505668a0c351f31d2b64cbdfa2d4c90cd99a8634e23150c97da82155325033350d738ad3c91a061f323414669934165d1c5a9927ec7ca098e8aa567ccbdeb39,
  0x86dce9f5528ea7c95f264863a0251d3b4552b91a2286b15053260612bc3ac74f29e8e91751a7a53d92fb51c95a8f051927c90d21af94059a3160b4147c4054a5,
  0x99cac57533659192670134d6359a38b3cccb3c04669197e90d1368ca570558899a0283a6ca8cadf3479dc0c2672b44ca78b72c5a70d18a91a0a7da26276c5434,
  0xc2ccbb1847ec6b5a863d45b54e3baa32341ece11e574fe5aa672322ab3ac7734d91f3996b50c99ad6a1bd4d5a876741b2c334fdae9f2a8923546822d551505ea,
  0x6cf97bf42b5ea3d523669823d6b217e7cccd43a8869a8265b262a0c9464cbc5dbcbf5ac55519b7aef0b2aa5accb998fdc7d0e2e3d4829fc82bf63e0fd8f9418a,
  0xb3127c99fa887cd06672b4ee8e2fd2b8f8576768bb1c34e2e45d53634ac82a3242ec6a51f660932529f22651934e2f33216699f63d53b63a564ed1f4adf35126,
  0x3d5131e86316adb34a3466de0cd2dcbfa0a6a5cd352e6a1a22a4a6b63a8c5d3b0812a49586cccae8cda88ae9528cafccd99cae9e4cc7c89c2d2a0dbda6b9b2d5,
  0x4719acdccc66983631179994642ccb63933669194cd82a533e5ef90cd246ce53d47196282f9979f683a9f6f6394f5750795c145ad5b14132ecf9f999613ed196,
  0x18e609724af06b12debf0869ea5d6997ecd07dc8d17b3b1f63a789da46254a313395a32b169b143d5a65fb349db1e8bd8c17e52a336331e4689a56c1a395b4ed,
  0xb18ba6d2b282d32566990653d4650d474bc65a164acfb29ccd6228d2b50b1c95222266a1a8ecd2a32f648d35b8c907d712aacd58aa467e664ce822e4c1
            ]) (by decide +kernel))
           )
          )
          (br 132
           (br 151
            (chk 9 5 2 2 4 17 (p512 [
  0x11629910d0df3362a7d9621b7b27c4f98ecb64e4624cb0a72b9abb5b1517ca0f3d51e5645468edf474cc92a665a4fb4adf24ad1944ae40fd8e9591944a3e16d3,
  0x1b192ce8ca4aa6879c58a4a1b67b0c8e8f3323ab9a6615a8ccce0e3d51259cae98a2328bcce0e1f34104d998f29f8a8cd44c35361154793d1712a488735c98eb,
  0x4997ead858f9434beaa486c6453561c0c746393a4a99a33cf22e4c7112679e55b5f14d31d02569721b8a4a9b0d18ef93cc8c588b916ac9409328f6590d26a63a,
  0xe3c9faf56483ee7a92a46cd3f45e9faf54e91522a80c351e8115f5361a33c934e88f275eaa485491f0d91ab53645c2e6927c8b7a32833ef3631d175fa04b08fb,
  0xe3f5830d0763baf46099a8ebe5023d47c99f254746097a4e9722555a9f4984a8809c48d408853355b0d11a56be5462cea7c341eb2346582669015f8fd2be45f2,
  0xc10b14656a82b2c2ce270b2bab9a47471054642828ca925bd1899454debf66d262c462c64afc15976f10733c9f868468cd3891
            ]) (by decide +kernel))
            (br 163
             (chk 8 4 2 2 5 16 (p512 [
  0x58f94566ad30c745e2a31d83335f8d1a3c6f26a4acc14568222b2b82a4c8bb0e9b082a32c963acc8ca4a4651749543b7a0f3e09ac96aa8ca4e270b1254ad8f5b,
  0xb2548956696149c0e1a3d45fa0669a0a930b6c148d8e264c759cac81a663164564ad3465724d9030cd99a0d3a254959cd8e132c711c83598ae9668acd52b1159,
  0xfd4cc7c915a8aba838eda641d515745e9332f5f315096a70b64ccfd3258a4154e0c53259a5fccd0349ae45fa323e4fd4d9415453d81a76c22827eafd192bef52,
  0x3ba2e59ed662c839eaf92f641d198bdbd3a2fd654954924a8ba330753c544cf3d646a0a322cf2345d7f8b86cccb98a0c8e1b030de2d4
             ]) (by decide +kernel))
             (br 161
              (chk 7 4 2 1 5 13 (p512 [
  0xb404f5b0c54b0865b24fb99d34669735ca7a63acd232d25ca2a9c8cb0f25f95b5694d202b9cfd858b99c5c9598e26cfb23b6faaa4640d1748d2b7a93323e0307,
  0x4049a98e8191d80ae44ce0626a95b35015c89315b336385fa0b2
              ]) (by decide +kernel))
              (br 131
               (chk 8 5 2 2 4 15 (p512 [
  0xa6a659492d735446ce3ed3f15999234ce2f5b44ca88bfbb85061a92ccd151a73d0cd99922b493363d64c784db3c7aa4e1a639394f6c351b38d333d8f31eb72b,
  0xa36b40917b98889964d9237cccc45d9a9e89b3ed1999d455b4f13669ca8a23692a280a9b5521a2c4cb40427d62a791e9b146659614da750219ea7a6ccb56c8ca,
  0x66a75f2810f53e43998f5556449ab36f7d941149546cea6c3536ad12345d9a2e59648df6233330bd868bd4ee2c6684dc8d1999a2ecb0b127488a6b1546666fb2,
  0x9b18e4348f31c63beeaa434c7a8d9c54a4a9aa464353534ca3668bd3344f9355bdeb0d1ea668bd46a753633c9d11748d624fb347a99b01658731ea66bec9b33c,
  0x31c
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 18 (p512 [
  0xa30dcfb17332664ae729ad7c58b064dd3e4619265cad235bc4353d64a465f6ce535234f54626488b2523568b126c20cad86a022c596c9b785b26cf55fcceb717,
  0x1a8c8419a76fc5ccc1928c97e8199ae6a78534f940ccd3a59d2b4789cb34d885a045eab466ce499a176921a658cb10d69cad9b151a68c9934d1ea63ace6a2c22,
  0xd04c9868c91bdeb679994917217285b3502f90f5649598a86f608f94555a32c324f5aaaa30d22a37ae73e434fd34d7f33099c56bea7b1cb39591903d59355526,
  0xb1d5511e659727d8cb3eeab3319e998bd3251e21b03aad466a09b4ae075156e83230a4a3afb4661a659725a4ad85cf48c880a32504d30dead465976f1021f260,
  0x2bf5691d1357da8c306169aafe333308f8198e23c64c344350332d9a32dea32d25525517ca043ed36698a94a8fb5197ead1758697a2b5f2162f93351f5b99831,
  0xeaf49a92b28eaa455257ab2413f4d4d62a8eb4c92901649623358240d12bf40888c74c934c5c8c94e98e86c5469c94a49ea3d50b275f6951117da8c668c98a98,
  0x85be4a88414a7b0d25354362b872bea0a920b58ab4d723354186c0c608f50f53352665c0e2a59b1c324b18691d60888a1aa6d24cb222a4b0495bd44d62a8
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 129
            (br 157
             (chk 8 4 2 1 5 14 (p512 [
  0xc2470d5bc95b4d364ac7cc8d6648c5453982a7a7ec654341d0620c869f29b10d918fd4dccc34ebb2bb383f5055aa0cb310d41646b789d43431b24c18ca6d4747,
  0x15b3b250211592a6aa6b4c5c8f9476ce9ed56bb010c23786f7c9593e50d4d81fb24f95390d5459f232a29c967478b324d335c8bf19a53ea29cd8499b1df286c1,
  0x99c6492d053a3344b05785a67612836f4795f2046f4cc379331963be45a57e69933b3969233395447e12d4326c5296a69b345f99af9172868a8c6525c8828e4b,
  0x42d9a9ed04d318b190cf1fc96a30b4b267209634d732b5be2a4967a466a30515f6996633c4b4190520b614f56f2a2
             ]) (by decide +kernel))
             (br 163
              (chk 8 4 2 1 4 14 (p512 [
  0xce45898e3361a435eb411063d51e4e8cd3d61b3d65c8c2c6ba21a31d0db6ab35d6495d14d58c65517a88cc5551182649bdfa5045a5338aa329aa0b4f565f32b,
  0x6a9c87e18e6f0ff3f0b32e3220d47351963e4c3d055f2deaf946b3c641eab165a17174190114185b251937ccc8097799aa28287f2546f2c2869ea832322cd67b,
  0x3e4f53f4326828cc34575f24e61b3d2027a848c2ccb196b919282c363e0c98a9
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 16 (p512 [
  0xea3c7ea6660829dfa5ac55a632e4659ae4232bf3342cd42498ea66a6b058aa66c70b18c91564bd49a89cb04b17aaa28899a4d5194e5fa4951f1fb51a0c369f2b,
  0x36a0c7e0a5bcbf83d0c5044e6c299be6cea1859d7c99a7afd4149ead6b0a2aa1a7299ae42c4957a94182c363e19ec9082b167299be47cc8c314bd4e5337c8f97,
  0x9e9254052659c64534b34e97341a78c9464a0a6b6f0b154602b98f866c04c147c6287ab156319172c9658999192176f2ff778aa74b34d8586329d24ab91969e9,
  0xa3221b5f2aa65c8c51963194e8c52f50d47a6c2b319c3c2c60848cb55ea34b12646fc59197e8379264dc6616bfa7ccc41919598f5bb87ac64bfc78bf0b14e972,
  0xf0d0ad32e3e41d8b32ece1122351daaabf010cb8ac6464be6de1b50786a753619a4649541dbd778580ff233243096a48dea810fd623d52a18e7f66a0c546467e,
  0xa8a8c04c1324f5a08b55a67acb91d3c8c9193799248d1941c8ca0ef93f480a321c583172468cbd45ca1a7c9eac94188bafd5f141808f58c865b0515226be4e60,
  0x44272c1456028c8c9828fd465552a4aea2a9cb24334f2b14ea6c3f9155c93e3f4f9325052bf6b10564a026684fb5a750637b2e3e2d54113d80a6b0d182a899a4,
  0xb1f2b128c69a6c545f31d9c8608bd23d3665c0464a32f59a89b464f9106404f985ae67a3e53d1a69ea323e563391f267aee1fcfd86935685775c89d33d7748d,
  0xb52a29ec345a96621a9bc1b2cc195523d369a9eb170f954616bd9
              ]) (by decide +kernel))
             )
            )
            (br 126
             (br 151
              (chk 8 5 3 2 5 13 (p512 [
  0xaaf4a505ed061af922a528c95e93f19698505194dc34b91194170280915406825b1ea8f93b8c94f245f2d31f35fb1889942809677323286cec6998a59cad8f39,
  0x1b1918269aa25095f555933b21b0b7c885c5cbfbe4809f25f917859f62ce49c5676232326be5a97f15216af9f6a7315830da0ccc324f95761a475f6224b49728,
  0x77630bf57ec658cc718f2b8c91740519115494d38593b8ca02c7a08a7cec2b6171315f2fedf1f4adf3512be7d8bf57cfb868fb4ed720596ce9eb25830d45e322,
  0x4648597a03b86a051764943410c1505f2598c12bb419db1d0127a8093a8b97a434b9a9a4953e9ebe61619341574808a304996d92b327e828cc36
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 20 (p512 [
  0xfd74c5b3f510c5639f28cdee56464b1be55f152325f234e332b1f30b9989996f3e71627192cb56cad8658c77cc55015464a3e6664cd830b44cb6ac263cae8347,
  0x194490d52b4e3f2b1964f6325fac221717698aadbd634648faca44e3244e0b39216555198a99f51928bdc7d171f2afa0ac729a4062a47d0b9c9f2d39a9053345,
  0x81285f28cc5464d470ed31a610d3149b7dc45551924cbe59a8cccc2a2f969821a9b315f68cc4666bfa7886936cd2fc49c6488a32444bf4170e4f44ed731117f,
  0x98f4fb182560247a33170c942e2eb95bc13efb88a034f99d0c608cd64a32505194757e59c99a16b91335e932bf2ce9519a4ec75a656cd3639511929cace82991,
  0x68c8994650534d724d53d2553a4f1a6294cf10d2cd0633ad4b65cc8334d36a38f98f3b44c334fb2fc52967251928b82db25192f5175c97f1f272928bf2e4fb8b,
  0x7d197dd3e6643486c649f1a64f99a4ab2c5b96362e1a828d38588cb4d5f65d3e3f3d09e8aa3a1257c93c17a9a93a9f8aa3afb9984eb4d19092c54b6b327aac9a,
  0x7ccc4662e233174e93e43495658bf3e466d455d19b5f173059a886b34324b966946d314a4ad7d199cc7cb796f9a88f4355546486e7cbf2de335a686a32cb42c2,
  0x5fc0485ce443501a0abf15b188ab25a73521a316add9c8f1ea9d19a56d4755466de4373e2d4b91ea95465961076f859013e4952fc9a8bd4d53e28e323363afba,
  0x4643e58969abe8c885bd44098f49a0c947d8
              ]) (by decide +kernel))
             )
             (br 130
              (chk 6 5 2 2 3 12 (p512 [
  0x50753ca38a0cee5e8f84e519b098f2b0c953c8c5aaba5a463b263231e034741c4fc7f0ed30fb13ea32d8fb4896a504cb598a3d04fb13e47d9a59cd53a59d1f63,
  0x42c5aaaa466baa0a032f47
              ]) (by decide +kernel))
              (br 177
               (chk 8 6 3 3 4 15 (p512 [
  0x259d234e4a394f51d2251be6326048fa9e8d2fc45cc652abf019a880afd5f0be9dad445df280a443797e7aa02afcf4808b565c8e5e4d41d926489465fbe572c1,
  0x3b42d924f851c05634186869a2e7dbe62214f8698c56c9d4dc5c31a2f2f22e86bd51ecd2da5f9072aaafb24bf9998f45cb331a526beb6aa2f99194741ca8c8e8,
  0x3ed46f95c9171025c5927dccc7da668b9fc8b9f6a329263d679d95997a7b011123ec7da6a97da5f25c8b1648fb4ed473903fb4cb52ccb9388f94d448e9efb2cd,
  0x172956594f7d8465552e462b4cbe776714256c65c8c928812c49d2babd999472f7ca229f173859f7171f63ec85c5c9f99a6a12f69a467dbe6c2494699268f93e,
  0x13b3d40f586ad2f997a8e1f283c3535
               ]) (by decide +kernel))
               (br 195
                (chk 8 4 3 2 4 16 (p512 [
  0x9495051958c35ea5259f1a69527631df695b3434d9f7d997012be919a6f514134dea9aa770733e7ca3a524c17ac5ece42cc73ec8eb17670937d937014ad7f33,
  0x2d0b2beaaa332ba389b4762e5543f13e4da2e8111e5556f51d4f1e5967de0c13717b0a1a7de7e0207da830751e9285b1c3ee9f2b19241ac24ea47171397c8c1a,
  0xb7da5012d4c79d95f4ad3b8f9693d4b0a56c59eb2347c62e4a5a4f595c2c9589b5ae0317a3b4cafa32958c10a4becd34095acd149588cd5c93a9f19a56b1e9e3,
  0x4d4a0a866590b9ad1d5f53c596273b04e69eb3da466bd5074d6561fc2c54f4f918
                ]) (by decide +kernel))
                (chk 9 5 3 2 6 16 (p512 [
  0xc7aa3ca56594f5192f42cfb32c939db1c3d68e8f97f2b162434f55e865a032f41d8e52458a5f3b1f65abd432e5e83b1d012e58209dc05f6c55acf551a7e3333,
  0x174dc04405924fafa3e63e839233ec6699634cc1b398ec9192a3ce466ac5eb418684bd02a3ced6b3ec7dc04979f6f513625f3b3edf25cb04699f651cfb7ca022,
  0x42d826391a698b8d7c95a5eb8962d348e9e34cb8c8c56912c724697a7e7652465d0b60a7d2b162c77dbe46692f2469f32e764ec6097a9f334c77d93b47d2f19b,
  0x9466696a9f4accf6084a8aa23d0266a0caea02a31a651c1c3f89f66a5e51c4a99a9f41847bece6cb069d7e232b12f3eeba56a8e659133b06497e25bd5270b638,
  0x67da024bd3e8b8b995a75f2085d3d474e992f94adea48c9b5244ebd418b2b3d52f6988fc8cc942c69cad7226c8bc7c91bd453ec32b4e84f1732b7dbe59a45c7c,
  0x5a19414e4505f2d32ccb9d1d431a634eb24654a4653ecb9790b24a3172557464c36832f3ed4f9db1c838cb8b8c64f85ed3d2f06724d174ad622552f5eae49da4,
  0x1475b5ad3b05262f254d69ef93d4b4a0e85d1c5192545c2f64a86a2e6d276a37ccbc899414d61634cfba7885c953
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
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_10 : ClosedState 218 (0x2000000000000000000000002000000000000000000000000000000, 0x8008200001fff400008008200000000000000000) :=
  (br 81
   (br 85
    (br 143
     (chk 8 5 3 2 5 14 (p512 [
  0x19f33910dadbf58af713a11b552024d9990190868a02c5484688cd909dda61128a9a625a4ea0c6b27ccdfa266fd16b7e82ed6d3380c34adcd456cb62bc4dee9f,
  0x61344994488cce53a0f6c505f9ca25a64f7e9052c4829ea24c31493266b7014165ad33e447462992a53e666fd339dc7c842b0e0a07eaed6dfa21a4cdf2a9274d,
  0x6f2de27bf41f32d13cbfadb0f216688099d7369c5c415a28690543482a249e10794d6cb19637b1528093a5bccc2bb5b82a02224b7335ead3909171929685526a,
  0x3e44ec844d592446323fd1d96bf411ac533b4c2a643570ff30cbf6489d09e892fda22bb5b20d1d2b4c3628505f288a03
     ]) (by decide +kernel))
     (br 123
      (chk 7 4 2 1 4 13 (p512 [
  0x687e80a7cd63f4f9418ff2cf3511e52be6467709d2664683a66414874cdfea7a6e3f4506028ca133348cf928f051fa3f66691a0aff0d64350784a3c86d3ceec9,
  0x238a17cc8d3707f330a599a467ebfc988f94b62630ef955c61df3114b6464457f0bfad8d7010f988a5afd99a7c16c3f4f91e41d493f4f92329
      ]) (by decide +kernel))
      (br 144
       (chk 8 5 2 2 4 13 (p512 [
  0x2a4c8ba52fd668a915280d95412c47b7abfcada322fe9891283ac41a3093d4f92b6d358b34fd2e6661eac7247371eb171f2a8a3a699facd2e6020d399bd62a9f,
  0xd4c93366a22e9154ca4a395218e99c5dfa22e934459a283177ac544b53a94a6e4de0a43496a2a82b4cb580883ccd470e29d26f054542c5425b90a31e5b0114a8,
  0xc719af5192fd192689fb0d26ea394726aa3a6f8f2276fa58fd31cf526f1d30e6701126808893edfa3
       ]) (by decide +kernel))
       (br 79
        (chk 8 5 2 2 5 18 (p512 [
  0x113af999bf4545528482ec443ea2e86ac602828a97e9233d5f22af073e44d69e7a9f288c8c7fc4c69869c452d22325549013d5f24049d48c5d9a2127eccd7315,
  0x3445d0722e83cd4ff66b151922ed39e8cd18a8531c1b50799a2648d356887b41d9a56e6f2d06d22535999a6f580c244b62e2967ca267ddbc6b9b89bb44b91ff3,
  0x689f2334c77ac5c68c643e62296c9488a5a44c74a4a321ff49929118e866b44f92830d969071b56a3e48920e44b15197aac43159a5a85b0fdea3b88d42a76663,
  0x1171fe67cef332035b024b2d4c4279ac5768d3c2b8d647cde4689896a6ea4b1e2e26e53d3791d24f50d3adc44ffa884ddf24c8f98889996c8c5c911
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 18 (p512 [
  0xd6ad95b33bf527338b9330b6359f689bf5830fd7d8d383a468984ce2efd41cd30d723c38dc8b8d1173233e5a61f3177e99c113177e87f8ff96c8da65893cee8f,
  0xa9968c57a8a4a8294b15f23458744bf424d0141d293fd9a3d5fa1eb013e4809eab9bf6df150fd53d159693c809622256a3366b56c44c05fa334b797f5b8a9150,
  0x22eb7ccc9ad1c2de2e86bd464c152b1522605ec72569645e664466efd7f97c869f251cff7e87cc8c20df62d8d13fe477b2790707c7ca0e4999ca7ab6a3ad4428,
  0x18f0133f291424982f24e0313a584f05b27c5e6613c7ec5c999134ce8e4b4a1445338bb1c13eb649a46f98a8639eb334dd171018b85e21a461ea3f55e6628493,
  0xa7acd44982147766a23093d4d641c5e6618b194543ba4c1dd4a8aa4b47098c64c9a5c4c2a50ec1927371778baf622b7bc58bf9bccdfaff22644e6e45e5a4b537,
  0xe03c872926484f4050748d9b0916b0d74b63a46f58b87a93da314943435d2e0241d4d14996c061213c3e8d36499a1f50ef509333c062ac71416389493a4f1dd9,
  0x6957639012af494368e13d3516f2b957a7901a3b1cfd998892b68324c282f94058e31c7a93dfb4b09e57d8e13dfb338b841d1e27150c309f476394b1eb6791a6,
  0x11404a392d91a0f0d28e83cd48e8cd4989f1799b1ca0a2644e6e0c549b1d370a596a6e24a77808a13d58f94c5e965dc9b906ad8325ea8ca1a7752c5d3199bf48,
  0x48c999dd0152c41f0e1268d4754199c5c96a6a28f7b53d63aa8f93c821d3d078094755e523d430a4c732825068e91d8e2e0ef47898679b9
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 123
     (br 157
      (chk 9 5 3 3 5 20 (p512 [
  0x626c11e7f985396496c64952528f6833b89299220d32ff4dc52a4a4ccbd8e679152b43450610a8aa0cf65686510ad12e4b6b505a9a25b35941494d141c153efd,
  0x92a62a56894f26b0d64cde06504a0a4a2ba992e5493e51525f3980b14234f93c9824b52120ede34c831fc96a425b42b453f0507d2d444d1ec92d93223c7b59da,
  0xde1f263a9d412d62a132b1484a08a590afc58ad434d8e4c96ac92e50a1621fd82f926231d4e83b267249431e5a5c91f4f22a86a6ac93e46087f2a290ac493121,
  0x54a065ca1a2c68243486c0cb91a69194f81a9d9221a4a88f63a06a70c791a83257cc54629a248c793196948cf9909823457b18a7731ea2484b498263af67f98e,
  0xa496462234f96923a0c0c42a925c95210a992e4a925b0362a7e02b525e4cca791a6e544276c2869730313e919529ba933525e2a4b94e48f2729d91a6ef962c74,
  0x8afe1a434ac93241c69c355d80cb431cb991a5a4ce1b3962c94b3937a69824b43dc8483d0529818792a4b94f8aeb44950b10fe2250aa46498a3fd212e6468526,
  0xb689ab4b293e9ccd440d315f867afcb164c04324bf68be65a14e649ec89083a272d4bca8c7d8ad125a69877594954b592f9a0c3457c2a52163cbd1f1f24693ab,
  0x2f7c93344454c84f969a2627d034841a63d8b64da964215290a94d3a8a6ad11a269be66e34cc521441eb22c2a54a507b2afc3597e699362fd6526cd362aa434e,
  0x13748d5d26e4e923818575492d2af374fcd4a8863a73134cd1126f1f9abe45491162a6a1dd
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 16 (p512 [
  0xb109142f9b38bf17f7b8f9ff6b12d678c17f8c3891506ce5b998bf0ffbdb163efd318c53044ea84afb4c91ad6183337ebfc8fa0a48c42b4cae7f14252a3cee9b,
  0x57ad85791882c8d7e0b14e99c878f85fc7cfed159840b44f957c5fccd2f0ae17c7c67c343285e4cd65436ce8f1016290523c2d4bf689f3330575fc7e1a48dff7,
  0xf75b11e7f94f2fc8f01680c34ff998d129468c34ff8f89b9f23fe666b0ca1f27f19ebe1391e4b08f628c326462a45a25717348c8f6890687c584a84d2a5fa990,
  0xa1a5463e4249ac84c13242fda264c8c414ca8695a324b11f8fe2157f1f5989694f2f63ace31468cb40c239cd5ab4e53158da216ad13e4bf62c7c8fa23234fcdc,
  0x9928aafc2153e3729d8f230c986a46b7c4c1fda62d82c4b75f5995f5ec6995cee1e468b4c62ad53e25a82d7c69941d1a7c9c8b1418ae7716653c8d3b1f1a297,
  0xe90592a3a16cd3868d30fc752949f4ec7cee414d328268993491066989d1864a404d113a85628c733d3d41d932d0c732506771a2314ee69a84344c996aae18a6,
  0x5a1797e4dcbf3185066ec91f8b5152992bacc9197e23482afd2368a7e3e0fd98a02bf1fc68a7c3248f2f51c9693e3453a8891d414c55cc8c698fe4fc1d130b37,
  0xc525e4be428988f4dd3344d9216d8b2d638c90c99b9732314e4152305786b265b2f5983457f332027cc8c5fa46436222d90516b3344d2368cb53e2fca72ded11,
  0xbe67a1a01d1e26e868fc67d5d0a26e7f29c4360248da28fc785f4bc64a2699d24
      ]) (by decide +kernel))
     )
     (br 157
      (br 129
       (br 155
        (chk 7 4 2 2 4 14 (p512 [
  0xb499fc29a53c5f1ee036f1518898b5f3f841b44b51013e632274a92d646b1478c559432563057fd1c4d8631b860bd4fd338be3d50d53cff1325ba74fe3e51ea7,
  0x44b5274c5282599f2992b86b4992d4347c89d1e31c5b23cbe464304cd35c04264b58c8f992b153f6f0cd2a296b16be4345a9325727c358f61b14d88d3ede17c7,
  0x5f8ae4b17c7b20236a7a234bf17cfa19c5711d326b2be3
        ]) (by decide +kernel))
        (br 83
         (chk 7 5 2 2 4 13 (p512 [
  0x28281fb24b941506067b3aa50591bfc82857418d7d3c873fa6c13ac933d237f8c93d452cf58ca2a5be1a7fb3c7ac8c472467fa78f501cff48c5f1fc4731efe7b,
  0x2a21a3972468caa38786b3c4f13a7f19ed7a0a2eacf2ea4e9837f59e465be974707eb3d9
         ]) (by decide +kernel))
         (br 163
          (chk 7 4 2 2 4 12 (p512 [
  0x8c1496cf6324b57f0b186a33052e4c7918c3c8d912473d80d3c2f8997f94b48c4d8a5a0dfa465f29d2781ba674bb7d9c4a666a79a22a32352c949fcafd5e1b07,
  0x5e533454998ffabc647f99e465215a846bf4f94188f872924566280a321ff21c3ebc61d75275616782c50186cb480c551f2321ac49318a823e1acf57c5
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0x353a993587923cabb1f292670d4d94f2465713ec73d82c5411ada24dccccd4f468a7a3449cc053a1a23f902312851f6111eb930e306921824e9eacfabca56b07,
  0x34f9202c52027c89d66ccc2b992af90d07186b059ed11f2282f90f53e54a40b457e31c9f334abca51a7d2ae55d9e3f92d1066099ad18689f13c5f0d14957e64b,
  0x92dccd6a4c87d3e5045fc66deb980d3c1fc8f2fcd11a24697ead19e2fc8d66a0431ccf1fcd15fe8c761571f43e27b3cab96755e6233d02cd31d0659901202cd4,
  0x57e305673355919e5f94a1fac13353e5b1a266a1d6a0ff4b565930d17e27cd1b78fab08bf3447d669fa18a6492a40c541fd8799c8d6a9d0caa087d264ceab811,
  0x5931913e8ece56a2659af52728891d23ac123a8d106434ffc3ad63223219f128d64bf42b8ce55c3f27c509927f99d063448e7b678cd19e8cd2d51182494d153,
  0xf8a4e1c4fd64cdc9ccdfa0b91fe1ad10d1869fef52322d4b95062a20a8ca0d4b62bf67a2329cacaa895938db4b293b251a25088127e322647d9a8388d61b58a3,
  0xf4504fe506deb5233058a8c514a49a9a8f1fc509920a54ea469f058a7c4b41b14c98c94b326722731d68bd666106991f4464fa23accdbd6b150a13248aad696a,
  0xfa4a5ea18a9b3f6663f4948b13ea0a5bb58464f5416df4d4a494a9a82d5d6a33c9b1ec8c96a0d6b3c651afd1330564dfc465a2888fa0ff05918794b4cd06b8c9,
  0x19f494157e13e2bbd50541dbc3d53299d5c62a4631506829fa9b16219ec94a64a0f6cf5a8c53349d4c8b59e83264a33d6a5b22a27499679656299a837ed9c525,
  0x55541246b124acf266
          ]) (by decide +kernel))
         )
        )
       )
       (br 99
        (chk 8 4 2 2 4 16 (p512 [
  0xf4dd3f210c64a4c51532508353b242cd06997f852bed4f9b8c12432510613a8353b249929e20c4b4c8a12643d506a764ca65e172ff294930a92e4fa7dc553efd,
  0x6666a4a3ebd4928b9334faf94fc54a39268aa661a7154a4cd14a2c66666bd5fe14ad114af50d3529122c5ea7fccc58a52494f54154b15978cd4149291999a0b2,
  0x670cefb0fb58b14205f64e4653eb054a226c963d5f3152312691afc86a4a34ca12fcfa11cd353cbdf232e292ffb7bed4125e53cff4bd92a7828232c11828cbee,
  0x14b1962bd4c93e4589f3470b10a93061b2f48da24c8a52c5f3290ad7d841bfd112a2fb539074987d927314b44ea932921b2f18a8ca525f20e9789d86a3d624cc,
  0x1234bc97ccd051a2
        ]) (by decide +kernel))
        (br 171
         (chk 8 5 3 3 4 16 (p512 [
  0x225a54b267216a99b26024cc3e85aac51d97bd642829234cc27e6653cbdf20b54f9528e90d64c04f99a9672d541414349263e8c92d5eb0d12399be47ccd59b15,
  0x1a9bbd44f8f701317337f86496a5463b013d4f93fc8696a64a0a9b9789b57c9f1ea51c7b418774dbfcb3863949fe82cbda721192233412fd6a538fa14f1954aa,
  0x26d3121a8ccd43da8e1fd37233e427e1a8ecbcaf95f9199e2d5413445f93f139ba6648c64e
         ]) (by decide +kernel))
         (br 153
          (chk 8 7 4 4 6 14 (p512 [
  0x3d878cae5fa9f1f27d8b2a3a4d64715a7864bf4f51f6b0be413f5b8aad22593630afd7d860c857f6f0fd10acd3d5a63e5f609b16d0ed31f2fb6493e5e4d60f67,
  0xd4464d65c8fa7dbe62a26af52de305013e506334d71f19a3349e359f72f908b789e2d5a65b16aff29a4793a9abec21ab5358c17d8d127cbc4bd1561c4f7d91f5,
  0x7f81f8aa3d58b408d356b24cd13252ae65efd2784f12f6496efd34c909fa23f213f52f868273f5fe9b3bdec7a95bb79f225ea7c35353e5f6162c10c5a0c041fc,
  0x11f09c4044f978c98f9fefd41c48da32583fd83153f5362631511f4be1ad125ef924245431c85ea48c90b25f2cd1925a8cf1a6c9aa85b
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 16 (p512 [
  0x9ccf918bdad4a77fd1c899f66697e6988cbfd6f2fec2928d31826697e7fc043fb3d3e3445bbf5673714a4a5973b99e092bf6028adbd3e19efd3244759cbe434b,
  0x9e4a4ee15afd34c6e7dcbdf257ca6af6404f558a0434ece203671deca1eb67a0a54304d315ece0ef6713d62a0aa416b6f66a7c17e3bb44f9669fa29ece2c35f5,
  0x12544df70133cff4f8b727c5b28567371392790dbd96f3ecffc4d1c86a2a5992931694a9d4933cd1278a733cbdfa3151522b233ec2842b7ecdd0722a1a664dbc,
  0x2788cbfd2f48e1a305239a8c94345bdfe97a6a9f2de83a5eb30b7ace59d824f25e83ace1af50669829f3266b058a82e58f94a6253898b066aff16f869a27d8fb,
  0xd8a9fb35485fe056c367b2d203212027ebfcadc8e6e454434f996a7218315344376f9788316a68dbc2d59a7e9a24f15b68862a0d397e8b79fec12c62a7b8fa7c,
  0xf51cff2525f9fe6725e7f8ce49dee422025fc870f6728e3f890beec618b4761d4f9184ea1b7b31ec9a9a98e1c8e9851a25bcc6f6fd8f9dc58c406df153f4808c,
  0xf63e0fd8fc34d1a785f29e09d36a711e132fd53dbe5e07f19e2b1f10d3f8ceb79ecc77b2b67f84a53524dff0d3e47a96f52962284b11632524b417ccbe2a2b72,
  0x23e978673dd6cfb26e9792f96896a735b5351511e5f9153fcfe1b12f7da9e1a56e6b6f1fab9e1c7eade918a914a98a2a414f58ca832112a688d14cb
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 77
       (br 143
        (chk 9 6 3 3 6 20 (p512 [
  0x425a7fad95b61cae978d10fec92c53a0fd237f868c34ff0d186ac420f5f869ff213f42ba640bd0d2b6918fcc31d9fe48c99c5e3cee16251e424cc04b1bf62ed3,
  0x82cd0f53fd82668b13261b15ab8a93e420f0e9b97efd09bd5cf92bf7b8196f3fc9bd6e2ec126e868c9445fad1097afcb5bd8589fb174b66e4e4c93e53acd99c8,
  0x7fafc5be068b8d13e61a7fcb4d7b0e1398be1c68afd3b1904f16cbfbb91d5452dada073799bf4c48ffbd97720e29d3a325ff7b16a5ed321675b9795b61cb3566,
  0x9fe7a942404f981c5c869035b9628bacd824949a9f27d45c9c89996ac92960216df30d66c540a5a6cdeeeb787721c9aab2bf23a831feb9d1ef62f7872b668a62,
  0x7370c14b5a2648c93452ab51739b8f99a9375ee825069ecd82e2c4ea0a3d495628a8b25013e552254a90a19996a5389d80a0a7c8619e4a513b01414f9c5c0c7c,
  0xcd3d57068d3c561a34f504955aa74814a4c1923accde024055f19280b05071929d202565a252cdcb7aaf296689c89eafadf374cdf221b3d4a4d7cd430d8d55ee,
  0xbf1f8ef0152a0f0d262193414c5397abfcb7be45294e9b94115a52b245bf265ba0c68a84ba923949338caa4535574a4c99c8c9182d1a0939504b78cad5ea306a,
  0x324b13446496f012324d54180dbc3060a4696a1479692566c8c53b0491ccc60ce592304b52ccbf1927f4c94111d91d5d6f2df335b830672f53444b4
        ]) (by decide +kernel))
        (br 139
         (chk 7 4 2 1 5 12 (p512 [
  0xe86e3fafed73326617e91ad4fea385fd3d3351d097f8b530d6f3fd1f030b527a5aaf890cdc9e99a5aa230d106afdbcfe40491a6ecd3f51e4c5076bc7f4dd7f5b,
  0x5a8e7d9fc4b6f72f25b231fa424fd7aade4452f0c35fa5f07868bf96cbf17ebfc051e3d4fd7f87a93c8f0dc7f062cf5fe3342747cdc7ca2b670c91f96e254f54,
  0x53d6f28e9bbf4a392d0dd1135afc26f01b
         ]) (by decide +kernel))
         (br 151
          (chk 8 5 2 2 5 18 (p512 [
  0x668734cbf7ac34ffb3d5c3d4ce29462a0dfa0f97d93d292859a435011321ea4d4a5924195b4cd9b09ab9dc8699e102c90eab127427b3e1209586bd40dc062ab3,
  0xfa7c8c134c7c9a3297a99c5f8f52788f2b6bf0c6fb2ddbecf33048d6261c26b6344a78d153c345399a5f98cffbd919474a0a3b21524c5cd433e12162b548491a,
  0x8fb78ce7f8671f92111ef512d0ad66c8d25123a0e9d49ad891abab1cb68e2169f0d0d1699f621ccf2ddbc7ebfc9e3140c986c249d6683b16da62752941df6f51,
  0x18a5399c7c94e057ada9eb7a1e1a1a27ccb4f5479477f8b9b14919292df8f16eb67dbd6ce4f0
          ]) (by decide +kernel))
          (chk 9 7 4 4 4 15 (p512 [
  0x111e8d17e6085895cc33fd522a446b3481b05020fe67c5460a752a17f033ecc6f51415354f55c5bd3b7b81c0434ede3359ef921a819017f8c929ec13f9de6707,
  0x986b22a4dd8a60bd4d34cc2659e53a677b3ee46ff0f65ec6baba062b8c551d4f28eadd5c699dcfe21c9ea8ea7c0d1e5ed577f86693c8753d9e13a9508f81942b,
  0x1a1ea7ee0ca7819a67d91124b6f1929094130537486aef529e4552129f31494c95f8c96997f3076f5dd6b62dea12133b06037b0fd529a623b21435033f582779,
  0x99b3c43422284d85a24b51186d3ef69b86498b53d3756d9b670d2449f28688752a6ed3918bf2135f51d2324618344c8c66be45a91969e663fa94c39be2e068f2,
  0x4849250b12961b0181a534f9184969ebf97f772be7cc8c919ea86dcca7abf099b8a52c4a7b2ebd8a7d6eaf23599fc1a250ace2a51d4359b09ad82a61260aaf67,
  0xb94dbf862c669f3781ccc43501819a62ceb67d929213332624eaf757a3929404869ea33ccd2151cd32ae9998f90d6e6f2317b5555f2bec5c35478190d40cbf4a,
  0x12d2be6b13dbc27af68093a59cb3a524e93e8e17733c0509316afc34c18672954db
          ]) (by decide +kernel))
         )
        )
       )
       (br 61
        (br 129
         (chk 5 5 2 2 4 9 0x53c15f64c369e629fe7f0d69f09ea798f24d3e4647924c5f238c52dea7b34ff37 (by decide +kernel))
         (br 143
          (chk 7 5 2 2 4 10 (p512 [
  0xd406de162d12ae5886e204953fc344e85717e1a414b14343f8ae9d9093ef64e496a42278aabf4f59c90ad10aeabc34ee414689830d2033713968c847ac553ed3,
  0x13518ab94344393f732fc19da286868a5f0
          ]) (by decide +kernel))
          (br 137
           (chk 6 4 2 2 4 11 (p512 [
  0x2c51fa598835cd9e55cfe19afd1677e99a3f4ef0d29a7d8fb49a7dfe584c913a4250a2e5423bb360e2de278fe4259a19592cf2fc19f095bc8e9f09e7fd9e6f4b,
  0x17f2f0cd7c891ae72f2fe1
           ]) (by decide +kernel))
           (br 131
            (chk 7 4 2 1 4 12 (p512 [
  0xb5f9634f81bc846d24a86a8315a5b1c17cbf62f1e3b89aa8ecd4e42fc9f849ceae272315391de132d48557638b30af97e3b3fe1269d5c7f9dc96b1e9656df723,
  0x5ac2467acc9f0ae1a4ce0d64f0d62b98cbe22a675f9f65bd47a5b4c3d48aa15a65bd061272d58d7b19c649261
            ]) (by decide +kernel))
            (br 145
             (chk 8 4 2 2 4 16 (p512 [
  0x1ccd1be2e5eb3886accc70c7808d12ce120c780d6e5abfa787c97e21a7ac569eb33f8c534c3453d455a6628773584b59b0d3fd3d3e18263a9dff4b1fea394efb,
  0xa294c866f5710daba4224a5f87e27cc11bcbc69aae8ad3e5a3143725b4f3bb1c2798e13f161dc4f31490a129922ab10c7278ee370bea7115638ee588c7538a4b,
  0x8e53cee370feb3cdc5f95c2b83633a8f7b21a21a5cb446e539290f2336530926b15a78bf4368e06ca72fc86d3c424792fe9e9f39827cbc97afc4e55562a7c69a,
  0xee4553f4f2
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 15 (p512 [
  0xe46e16b093348e12584d6da69fa596731c163633f9268086b0d3498dc25a92a4d496285ae3e027fa5884b158e9f7d89f1474a91943448526cd3f53f4b2cdff37,
  0xb18ab38264c584c9449c858e4353519b2123a1629f17d2186b4eae4950d55cabb4ede29c4721ad305891a7d3593cbf1fa6784718e84a154eb318e2782724c362,
  0x6690d69d5c7e8fd80a2ac70d36299ec593c1e612669a61fa69a4d8e1ac9f4f0b1628f24184c90b5b5a99e374fd2c86886d6e5a2124f2de21afd09f0962a7e96f,
  0x51511d9e2fa9d663d4871863d4cec551ca397c41b3c3f4429ea36b4c589124191a473592d3d4aec716215d06771fa324b12af838aacc9e0d72d24ccf0753e612,
  0x65b1f8c591c570992b88e56d1596d3d7e2e71918b2b74f5f87e0bc6b24cce404831bbf46896262a1a314fd0fcffc7c24ee252fd4553513584d5cc7162639fa27,
  0x9a8f156392d214f559c315252d62a0fc5f588c74cdecaed31058e9054949f23a8aafe5a28261c0521ab91502fca65a8ac35a76f0ae1d54e0ec571a266a02472e,
  0x5a3890ca71017c9319aafc7caba7aa1b738a9152130190d5c62a5217ece5ec3f2791d868abc353e4a52d4c4f523a852f64850d1f93f39192435253165a27c674,
  0x12d3d486d7c9f0fabf2be4f9011f3155fc948a9071d10590880a43255fd8c3261a9a9051f4b53
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 125
         (br 151
          (chk 8 5 2 2 4 14 (p512 [
  0x2d6e5a2530d3d4f951c5255b49992528a14b602a38f5204a994bf47e8ae47b369619ca724a8e9218c9fe2c4b66321a7c8a6c34b97ea7c18c8ca3ac17ed9e676f,
  0x5b304f9848c109f0d4d5fa45d9b2da590d20e50c24669f29a860a7da6305fb2d1323f4ee6721a949fa24a5a93f0d3e4839f2d33f65a4f99e7cad94aa88bd93e9,
  0x3e53ed32462a83d61a5cc24d312586a427ccb5623d53acd192a693efd9993c9693d25a86c94fdada8e10d4d6f67727c948a58b93e3149efd21a7a9f2a3883a6b,
  0x524b97e96a69cccada7a3fc7e87e40a9666630f54b48ecf6b6a38fd13e3f5174b4af5b29c3062e69a1296ca43fef747a594921a90bd468885648074c8f5486ce,
  0x1170c1498fd4b4c321c4a5377e9ea968fc80a3e2f4b18a
          ]) (by decide +kernel))
          (br 155
           (chk 8 4 2 1 4 13 (p512 [
  0xd6c99fe2e1fa949f35952d17c7dbda653cff2234d0f96098b1d998ad51cc566890a7c8f33462a9e4799a484c129f293345f5b162698bf4717f4fa12a7ccd8f2d,
  0xfebe4048b9014fbf4cdb78cd48c27e675f2927fe3c4f99b6f9ec8453d8a4053d4f89ad6d3d849252031d29e869f31713eada8f631599ea96446ee1fa573e54f0,
  0x33a683d5518b9fc69a96a498e8ba7d8227d4f4a4f51a33398842d2494bd44758a64aca435eb3913f3352bf433561809ea99860d2c345ea49cccff4f86898e9f3,
  0x86d9c92860bd47ac94b3c76661831da5a7ca49ea18e66325a63d53ec71173f9114794b31d3527c4fc75
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 17 (p512 [
  0x54151120a99abe285feb117e2fd4227a229923a9f2725894a9a93e29dfe182d5d1e66a7c544cebe266b183a2f2129e53cae2fd4f61c3f999512fc99a3cb58f23,
  0x112949aa8ebbc547a94a8ac748aa3a346ef295fd9e674f2be3bb16bf8831de0e06697f09bfabf0da392951c774845fb3868cb5113d41fd529c9fe1fe2ac14f92,
  0x594f5445194761a9f22a7f886c25154f8f54041da7d0e2648690e8ec24573bb1c628c75949f8a91145652285153d632294fd19b158ecd48a8f5295158e9159a9,
  0x98356c93a594b3f94b2e51f292961a6a5b262a4e69b357e9295fcc296a28e8896ec12225ba949cd358afd33460c565a14a58a3c9d149a6a3288a3b0d1fa46692,
  0xf7b09d3350d13aee2c488ade5fc04f98a8ad14abf1628f22a7ce1488d465a294bec710d8a93a203156387ec56df67a3ccc5f8fe3151d4c6924d6224c5ea4548a,
  0xf85763a5a52e4227c4f99a5b80dbc35a229a8a0c34a91395451150583214d5eb5f7f8b0b44f92025c87e93c5f1dcb2c1e1a4258b6890d57df20c6acbf5013e6d,
  0x6745d434b89d1c13a4c88c35adc6306e935f8ee1eacfddc9aa2a21460bd44649dfd3e5bd1e046f50a0aa561bd93e4947aa03495758e9e8c918e94d253da5ddc4,
  0x33642ff96c5c5fb5e5cd6f63a9617ed32c7297c8a598ec90fe47a94d130458e9288d04a5ab68d7e85f91e56583150a0b157e47bf4ff969253f4b392911e7fb1d,
  0xb345f91294be69223b214a4928897e92166983412529099b357a89361cc3ebc3f58a8a8f91f2d3484869522bb3462bf4ff6f22a69894a1a3b1ccc75fe3c66a3c,
  0xcd10db7ace9ac04948fe8ca6b2117e7f87f2428aafcff4996f4549cb14c121ab6cf4d118a5be52689299091d60a73011219c90d929159a
           ]) (by decide +kernel))
          )
         )
         (br 53
          (br 165
           (br 151
            (chk 8 5 2 2 5 15 (p512 [
  0xca0b2d1dd3e324851dd2d2e48aa5b4f33c1f99e9ba9d66fd089294b97e8f53443397f0725b158482e4794a59268c244a50d7a98b96bf5663f49d4dc7e96d3eb5,
  0xbf96be62ed31f224d4e2028688da7c954a688a745501618454f954b24d3344a714abf14a7ca2a5458a68ab4a8a1299ae62e4550117e82dbcb78689f29d434ff8,
  0x2fc8fc5837b9be429d927cc162ac703914ec9315ea4149d3e461bd6424a40fc923a9921a29d61bd458992f90c586a0eb6a930514768a2a4358b259690d52431c,
  0x9f2cc464a913d3e59b45291f214ef559c54869ea3451d3d55238906252bf13e8323abe2fc53b245765a33a1a2fcc9295822c58af520223d92
            ]) (by decide +kernel))
            (br 127
             (chk 8 4 2 2 5 17 (p512 [
  0x383861a0ec122a8bb24b10c9315a65fc06662e41f2447ea348389b1caba0e4690931c8317ecd80862a2b3345c9ba3a89a2b197e8c106c66a033710366c8e0a9f,
  0x3490c0e2e456278f0c915cb79192648e6629547b382bb1f8317264ccd47c5886aeec533501b982dd9b17838fd899dc3d501648a58c92d698c329c93126a5a789,
  0x19cfa4cb35ea4dcc1828649ead3808cd24c8698266c0c4dd29649a6f57ea046794e278a71fe0619a90bd50129e538fe33ece3f9187a9263d50924d021a48d4ab,
  0xa359253d312347ac8d470ae27cdd82474b13d48d66860a6e75334649865f932304892b8c946926f54255211af5414305ea82c8d2b03206499031418aa66c122e,
  0x1a6933f49bbd47a93c52a2a4dd9a808234717eca501485ea0fc8d49c5c6490a6992634cfd27890a027a91acd3f62e950c31375f
             ]) (by decide +kernel))
             (br 131
              (chk 8 5 2 2 5 13 (p512 [
  0xfafc919ea628d186aa420284c8d4727ec21a266ac49f86ad6064252369a3c47a9e334d13e53e2b9334048aa0299a94af8f981a3cb153c809a2316329f8ba26c7,
  0x3454bf6d12681a2b25cf903b795f2668ac5c2c4c54562eb73f90324c2d62f5f4f8d141484ab63d484b462e2de667fa7c348ba025847727c8699e4fad61219e4,
  0x61c81a2e8aa267f20255e66a38d38bafc918d38bacf4f0ad2dcfe0be5fc0cbbbd4f945e6689dbcab88a9
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 19 (p512 [
  0x5d7e3ca0a9309e13c4e5984f4f8372f95ca70cd414f91e53e4723c8b917a78be599053153e17c1b5f9fe063f47e9264171e9f23e262cc2ccca47cb44fa4d9f37,
  0xb62e67c4c18a7ae7c67caf0931d211f23365ad318ab75f90d3e4588f992cb46299a849f2f53f94f4243f30d1e2fc8499a7ccb53e53c45ca6b1ec14fdbd470915,
  0x1262b64dcc45501648bfb9a3c9489e13d4a1b4c322a8cd7d1f4f18a68a6624cd1808c54ce329f8bb1c8495f498cd1268094efd27a9ab1f0909ed7e121936f7ec,
  0x4819fa69b44324b14761acd0b57a99a81c069e3f3f8bf1dca696a999628a9f22fd2566cb4809014e4f9b996f66c0d3f1709d22b35a79924052520292b24bb90d,
  0xa5bcbf66852bd5012079f2023f41f11deb6fb98d3202848d239a1a7da792c7e9f2648713443e50a3bac65a3f47ed3e4a17e4ebf5150e7097aadc868c97e881bd,
  0x4d01528a51926199c4f7a8a5534f996bf453dea8c98648f0e27c244a87eaf88d2fdf204ebf618b548d63034790334cb5324b791540e9e346b60f1ea21a5a88df,
  0x82c348f96b3496b453e0c3ace1a67cb467c0e8f23045493a7cb494a2a5cd4f968d122afd7a89d11d338193c8196621b4d5dee7875f80fbd50122a7c915618c52,
  0x9921aa50b9af8b53342b99b0d2e5628f07e57ec27f1a280a62cf8185713a2bb04d32dcee21268a743494a0f58ac356e7f0cd84b3d6607c7f2aa47a028288097e,
  0x16f1061fac54f8275dc40515426eeb95f88aad3592956a0cd8a89cb99ad3c13e1a32ebf33d157a90d2a4d12e4314ae
              ]) (by decide +kernel))
             )
            )
           )
           (chk 9 6 3 3 6 20 (p512 [
  0x990a7a9153e666526df25698c9072371a6c303492690a4b296997f6300398a3e51f2f17da62a53512d23d26a55f849cbd3f3344c11e5e9985fd27335fc5e0ec7,
  0xf996afc158834dd1e908bf6f8b88688f41cbd3722a3d515496124c4a0a6f018bafe660d13e5529ccb4fd1eab7c548283f2961a98a2b2120a55d0986a631d0614,
  0x3156526b2d8491c8e8838aa420fc5447e2b649050fb1524284c744558a80cb57f57202908c37e82b23d9223ad11214fc957f6f978474dd2129e9b94fa4909324,
  0xc986a429a8bf698bf3032f088b3566b394ecf27e4709ab8bf1113e6129f47e663245c94a23c419fd92fd0cd4c46696b9b5acff090fd8fafe2f3707ea4305129,
  0x27aa0c3f92991b3592454a525e478ff090f54251186d7c84abe33c8c336be91c7d6a4c4f53f51f2c203a3e7f5fc5c27adec7a3e918595354f9419191f69a5f21,
  0x94f96f6bd5f202468bf64b048492357deab52520c62bbd49355e1a4550d92b4ece21ab7a472f2ae49adebf2427c9064784e85feaf0991ad61a9f83ccc23cb6a1,
  0x7e3d60a4a592243292e49193e3ac356a4356769cbc315af5cd5197c4e13570c98498b8f8b5202234b58f90d2fc7aad44530d83150f52361a5c8f53445fb065f0,
  0x40566b393f231514d63e47e9e16e675ab362a12331e3c4365e838829127aca63f216984c899408cf8697263066b3c4a59e1fa7acc5fd9c3d48d869729f1013d5,
  0x2fba33b83e2bc7c9a98d67e5a00ed197915b3a9f6f11162cc916e67992b327e3e91951838b3434b91665aa0a5fa423e4c99acbcb9c4c405674723f071ea29cb5,
  0x17e10b4f41c7f4798c5fd9c2789493ecf2f0fe30c37
           ]) (by decide +kernel))
          )
          (br 155
           (chk 7 5 2 2 4 13 (p512 [
  0xa2d4733359e9f18e284c754a3219ccf0835a91382a7e1215c9317e064711749a8e1318489f7e9f3332065751c988d13e5054f8beb1418a7bf6b629eb15999eb7,
  0x59b3d065f1fe8ba0663a1c50a4c618e64995c4248362a02464fd2d65e24dfe4ccb324e0656e0
           ]) (by decide +kernel))
           (chk 9 7 4 4 5 16 (p512 [
  0x62e1eb0d4649f13e438cf014a56a5718631cc340431e02669def62d509c7d1c27ec294b3ee631c4333c52535848c933dfa671dc17ede2c4c72fc9f2bc5d672f,
  0xf2414f99a90d4c5fa27d173f45f87d17b1e0240477056c713e535b05e10c934d45ac662a949195041935b8b9872913a9490217c05fb6f09e0bf86c55191925fc,
  0x10ab53e5523e4869f30946a7c92860987014b49d10d4a5ea80c5480c847ac25923f43095d7e5247ac54495fb2909d7a90b015ac5eb667c5dd1e23b1c82a7c7a9,
  0x1828a9fa9f9999e2fd412527eb44868f53262a969a23e4a590c94c317e23d0e4e9622b9dc968a9908a920c8d6090d4151533dfa34525214f55a93c21b0968909,
  0xa8340e9e33427c4d9e08333dcd7725a649064310e678fd8b8c761c4ede11e3f6271753d094987eb0cb517b1fb2db9c5d03a38cd13162a7cf599bfc58aca4f84f,
  0x958a2fc9f84c4d1f171014f6e64249345caba94c3898b35cc54c8d9e8188aa82c71dc3bd7c3b98e67c8c8692945509b9c5c8bae70347867abf0399d1c0f5919f,
  0x5b5fccc5f2785be021fd6c7e88119cc95a97e27d090fd62431ea8ca924044950119d92fd426b693162212b15a858a049f2b68948cf91b87abf5032795c23a892,
  0x2530c17c63a9626931354b5292bd6cc3ccd7e266fd3e440573b7c0c8c96a84a2a1fb6f61e5b0d17e7ea3220e022e6ada2abf49b1d3e1133d6b6c91f215a7cad9,
  0xb09735919ea522a67cd4869194c467a3e063b98e278cd16a6691d68ccc8191ecf4f8c719a6390a0d1be99a17d5c4f84a7ccfad894b3c7759c8c253414f5
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 63
    (br 123
     (br 79
      (br 61
       (chk 8 5 3 2 5 14 (p512 [
  0x2cf480a4260984689823293b095a9bc9b9230a3377fa164463e05ed6e6e731fe01e96b463ebfaee4f4d98b0ff48f1655d8758e6f3b26e91b2f4b24abfc2ca6d3,
  0xbce62b6b32c495a22b523a797f96c869fe56cc714a53bfd1f0ca539cc933091f0e69d3fe7a16c794f413660ab491a26bd9bb34815083cc05211a2292d1485023,
  0x3043091280b343987366922202cd7fa8431a2684880b1c653fd0966ad4608c5204c1245424e881a741c4a51789e815a8810cab5274a614d8e0
       ]) (by decide +kernel))
       (br 53
        (chk 7 5 2 2 5 11 (p512 [
  0xd1a2568d1389e60a2ccc5334d126d6a5b21a7fa025a59a5a91f31d0b18ab5619bc6093a399fe1954b41c52a249982862b04995a8c7275056893b18266ad61683,
  0x182618c1334f24dcdd3b18261936b50cd3c951256a5a34b559c8c669820ba86acca
        ]) (by decide +kernel))
        (chk 9 6 3 3 6 18 (p512 [
  0xfc6530537092765095d1e549425a3211fa10d68bf505418a62770d14a1950681987378587ea12574dc44599fe0fc59424cf3fd06041419e676194574dc056a5b,
  0x2246b3433e569d852967017f88363984419f24ed4bcba265327a568a6958669ccff4d9be46304fd19a7918f49256344fd0af4b598c161889a473731cff435063,
  0x2847fc14c283588abc2c448e2334d196b4c609fa19ecd40e0a6989586a6c285826993a935687ea02212ff52d833714b4ae6e7f93723b2b52d822132b4ec15662,
  0xca1bb8a1679c54a225251a295089689c468c04255a280a13770776894a431a266a0249936a11123b8e28298249942790cd21b3b42d05285a2608cd275132981f,
  0x6418c39c9a4565fa7918e4e89215be47c93630d1230d060d23ca72c124461a241698e3b9860a5d06091b0d2f5a27e83b906d14060a50a14638f96986f5092b52,
  0x9ab64aeae6f1588319ac9a0639873378cf4cd0341cdd074dc2c858c51dd492aeff5fd5f1feb9a169590d77698cd4986533c57d575dda70d182bb9428abfd3613,
  0xccb168ad44e98659821acc7317f39b4c6f9ba0e16a8296660c3440c861bc688c1328e64314f1e525092850567cdcbfc1d0617321b262cd9f3713a399425aa0cc,
  0x304e75b8fa06314a52c43053b8fa0705868a52a5fe832128e8652a57a598a50f252a045e89a7366865628a57fc8c7f9158692b2030d4159a3051521b772cdfa2,
  0x61ab121260ab4ae0cb373fc9b9fe732791f4ac8fbfca6d32124ae0a11f82af61a334d327884cdcae5a46515b4ae0b3726e7f9a64f2be5095f26839bcad9a60cd,
  0x22281a426095c5994c668cd54c74791634ae3e8183288c959ccc99fe4c
        ]) (by decide +kernel))
       )
      )
      (br 83
       (chk 9 5 2 2 5 19 (p512 [
  0x1df280966324f981a764647cff11f284269d26e5291564ad4289fe192bd2653a731f26881fa46893089dd3d0b258c346b1c84a2a7f8a12353a324c55ac0cde7b,
  0x3c6f8584cc0d36830431cd0d689f208695bfd0b63885ac73726e63abf4b598ff082d0da280ad57f47e062cd1f4a4ff11f16681c0592b51924c4c942501afb1c3,
  0x7cb4cb523e873fc34d0f778194f5dc69868b4e1a7f96b2b13ef62bef991a6c3193a4794f638d320a44592c711a609a2b311a4e8d12cd4a4c8c7033584a5a27ed,
  0x23c9e0decb1a71f0cb57cdec73988f8e72b5ecc726e618cb638c92484dd1f65cace66f257233192c9b8961cd33b490dc9aee0bd3e4a53790f058f8c1266b57f8,
  0xe192d39e8c53250330b2cde1297c9facb0ff64c0d0e21c6088fbe4c3628c72857a6f319cc2b4d14ed23af821b4cc9a78d353c414fd8f9ac8f958cb11f959ad23,
  0x5b4d0e6b0fd9b91e4dc8f26e63ac4996298247d2b1f37b16a608fd7f8fd63e4c304d39e90cde4ad3347c5e8b531cc1659a66f257232ccd6631a60c7829a610c3,
  0x9164881a4461966411a6696891c4153b64c8c7e234c332442b4c64b268f96a69c0c2190a468498fcac62c8cde16ab9a46a5b24a523e7f97368c0c47d932b1039,
  0xd3438c92f4c32573d3794b186c5ddc8f8594c2bf37649a62949bc0cd3078c720a81bfc609154ad934b1a26383049281235920930d445052bf2552b4c8193b414,
  0x1fa044701e1feb34ac64b4c4891c7e2cc
       ]) (by decide +kernel))
       (br 89
        (br 145
         (chk 7 5 2 2 3 11 (p512 [
  0xe4e86e0fcb66b2ae3fea2a18f65f895274d64dc8fd0e0a253094dd257ccac638c95a97e3599e50c96d1e534b1828092b16d639b85b62e523344eaf487295f29b,
  0x5e9826132464a9284a26b523e57d51bde8c7fac63726
         ]) (by decide +kernel))
         (br 65
          (chk 7 3 2 2 4 10 (p512 [
  0x685710e86c120acd8fa0ecb0930fe8e6789530c548fc32c7e5fa4cca193030861b2b94f0cda1a8f0307f4b4ec2c4a93a65a061949d19a68a94529a47e47cc66b,
  0x509826196b1320a2d5927c9820caa926e8
          ]) (by decide +kernel))
          (br 165
           (chk 7 5 2 2 4 14 (p512 [
  0xf194abca49d31d6b13216095b453536b17256796931e2bc3463e1a3596592c2c9aa1703a78c99093e498bf70ecf55e2621292b3cb1186c11094059a7caf63b37,
  0x12cd34652638c92d61a31e0a454bd474a57ed3c42e5224a2d9972931c3dc1e9f4357cc79071f3158599eafd1caf9472ae5852919c5d288c74296c869ecc15f8b,
  0x17f5714c2
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0x6b2481a56b511365e8c304915e8fd3e52a4555a498b52fd3b21122468cd4049cbf52a0e32b498fd2d4bf4e94467866cad1f4e98223ecd305421a4c35aa6cae5b,
  0xc142a842c5829c96a669260fcb5b454b1f0cd7ca930305899e94b34f98ecae6e30cbf31cff16a8492b31da32d0cd2127ea85965ad5795cde2617b2b12a3aa846,
  0xaeb06cd8c9a3e1c3fc5df0f4f55d260ad1d143bbb0467ad4c650ccf47c8fa927fe1c7e1f1261f95b32c82454a8ac6928eb1e5619b392d2b51fb1d524608cb668,
  0xd73a7c0c252cd0db5b5adff6319e32426a275f33d963590e6e470c6063ad93649c36be1964ed7c7e344c928465b352d18296a74325964dad5fe5dca8d1d43135,
  0x9576ad6324a6096a8285724b4f55e570d25685b1d7eaf8aba8ebf50e2625689d450b18e329ac3fd0d546569b082b46569309bb9a8632eae0d6cbaf868a0a7cca,
  0x3ef641cb596abe5758c55e56ad982b1cdd2914f12b52dec9315ac6c73d85d234236566323e9b86c4dcc795ac67b35afc1a282d1d432864168ecf95a1613743a7,
  0x69bd3c8631663deca615ca398e4de06430d9075ec6193c672fe6781b14e6e948a926f013f46699480a0e3d2e8bd30c6899a23162533395cc14d8c617cb557c5,
  0x66905b08f99eb2c66a6cd18fd8c6499a204a535a166888f99acb346c6431f2334435cd436594f958576892b295114c617030bd274fa348499869bd1d5b50d072,
  0xa7cad132b6959ac2b539b5ab633a6d0b094b3596234
           ]) (by decide +kernel))
          )
         )
        )
        (br 65
         (chk 8 4 2 2 5 17 (p512 [
  0x19031b95c33c6f4e8d1163032b9239b92c9e9b1966982d996570fc2599663bd8f92d458b142761b95c96358c6bf1629381831b2d4b1ac6581f10ccd5892d8e8f,
  0x89fe2a4549a250944b51a2894c86716c54926650d1404962dc34ff5290d20a50b343cb14949fe4e99ed119a4e942a52a4ee1a2bda94c32a4688e62c4cf30c771,
  0xc11dc6899a8a88620af93368e3e4aec75895218c9907766992334c6484c73e60ab1658ff0d152d7758c0c632d83b8962d962bf85a4c2a4c53ca5242c449f3936,
  0xd3d8e4dcc717c3bb3c3199ec92dcec9b86f33c1bc4b5496a1bd3b3b8188d2458e6b24a8a8fd4ee1a15e520435dcf9416f70da3a0e2a46f4945f9bc2c2757e274,
  0x2d4a54cd3726f030ee8199a40d522f691e2c3b9372e8e2678f90fc0d1f4e8b113c688d158953032b8b13243799216a649bf26ade3c64
         ]) (by decide +kernel))
         (br 71
          (chk 9 6 4 3 5 17 (p512 [
  0xebf34c462a496570f6ff818998b694d1c7e9a2571ec25a462d8688b691ac4992b9ff035a85f8d20d5624c88c34e06bd8d17f8ae7b17e2fcae2ee5b0992c9e9b,
  0x28795685712c102bd6698aa10bd2a58aad848a11428298a66be5621f27ea5215c7386afc424fd92a84849a705688ad0965b41c316ff233b8a79ec5b12c48c91a,
  0x572f6ff2785aa84d30d19493b69a6e5a962bf162c70b1b34d35ee8e4ed070fd8ea5318a5b07374ec63866cdcd365a8634f465b48e067b0e62f5426689329f475,
  0xaebbb3646193872221188a90c4b2165307afc11dfc85a4662f1e16c8d41e9f7717c4dd923f63834cac222348d78f16d7e06efec716a34d8e3f13b5696253d96,
  0xa464b22a3197f33c324a15896c4cb4d965f80fa841f99e5b0bf959964b09d5895b0b25650aa52673192192b53359620491184a52f464a8452b44295a258ad57e,
  0x49d344d395ab4b69319e1f23253ab12d8bd20a8aa0f0b0515f9922fa74cd086b34fd7c8cd40c616896241ccf3343f648bf46a942d83ba06cd5f91aad256a949,
  0x3a4f1dcae103548fcd612b5ea841ff4f51d135096c2d5423e5633705ea931b2c53c7c99f370cad365866b3c325f28aafc324a3be58eb10fa1f90b4ce8689a942,
  0x8ac2c35d3c9b84094752cac13577529acc6bf16a2d4b109d44b3458af6c91f84eac484ad45099f031
          ]) (by decide +kernel))
          (br 77
           (chk 9 5 2 2 5 19 (p512 [
  0x2cdc8fca60323126294c32b5824e8d117a3e926c141c4345b1cebe315fe4cd1f4a4ff2bac5a61cc948ff8091c5b2527f84cdfe2316da657508a51e4afbe64677,
  0xb5828b534e12d1129698d3654354e86f568438f73752be6064f2524a64a5a92b33c81ca46797a9d8483c9c49540cafb16cd95b95cdc5f91f60ca5f22425cf165,
  0x9290a9b92cc5a1c47e1a7c95da63e4d31a22674f30d7e698f98fc348384ad33a7a3f0d96e2c28952ffbd8bf17f0947c38a3e269255f8575a93b1cc408e6cd244,
  0x9fe4886f4ea843469a334d14a4ae7fad4f65a44a45897b09669f32d5060f030d13797e21c3795cff1186f26e09afe6604c6899acf1faff16a572d8b1398d11cc,
  0x20a2f92270257222ff628bfc7c5f94a8a86996aa54c5a247d2b62c345f9a61aa745aa0affbb8196ad669bc4354d4b66e3463e5ec9db3515568ff52b4c69a3e94,
  0x25844097a4eb3492a52d1829fe2c4268b2a166f52882cdd12d18682bb456a08125aa49d15c29f3b25b4c52a52a122ab58091f08ad7c9637c344ddf2656029d11,
  0x17930e67b5f9514850b42468ccc2f4c519a5b84a8455cd12da430567cdc9895d2a5412d5820e72121a909fab2a0b3720b4168bfca086895b2504a69942a59ba5,
  0xf90995252540b34b519ad182ca45496a16aa986925305093441bd6b0d5e84e59b0542563411f22d4a934c9663c7b64ed23e4c107337c150b1517c92a9094782a,
  0x5ac15734b4d129e53d3951d9f091824c99e17f2d07ca552569e2d4a2f495215521a2bf2723348124c3e39c156224252a6b2d4156b0d0e268a4a5dd0da7890a2a,
  0x41c4e64a
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x1d07a5abe1f290b446331e6e19a6896c7b50c4d4a4dc8fbf4631f20f9dc4a8f28f94b298cb19f375cc8e4b26f0b0c915a94be4cd0e69bb1c5e99a6365a855293,
  0x64a6b05454a3be45f8ee2fbf6562f4774ae864b0ca1c432c1c3465683a558e819ec5cc5b12c4762c31d25a3a9e3e66f2b0df030c2a59dd7f0b101688fd25663d,
  0xb24f9256cd65866a0a2f4d31eafc398ae15e1a470e68d259dc9593719f2b5f96217c3785fa1afcd14e9a703568a598f030bf86a3e8aa3a17dfa4ddf32b20e2fc,
  0x860aa2bf8f8cb2849547d0ef95889522a10b37608a5afd2d66be447d92254bd5fbf47c82fe124cbe59a4a8f96097b0520a414fd2f69e3357ed30a160b442184a,
  0x16624b16c4a9a67b5fb4410ad142484a760a1ed9a255014362ac91475e895d2d034a892d1e2a575158281199683d1c11a5665d444552996a0b4317ebba070ba7,
  0x9151958c6cf2d85466ecf47d033da164c507454609f2992f42059a7c92b18ccf6096c609ed7e22a9bd2482a628ac34af884a02a18a8f6c7256858b63d84aa0a4,
  0x415030a5b1e663450b4cca92d6074f11ab5c7c698c534c99588c75498c8a860b3537324a63299e838d331df223a53194f
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 153
      (br 125
       (chk 9 5 2 2 6 17 (p512 [
  0x76972b21a21d524556acf56e9e42d2ba3bf46888ad3ca7a1269a0e53d370d0c1a6caf98e1a90dbef64a50d45460dfa5f2928690dc9d3c34da307958a7a1d8ebf,
  0xc78ea534f14a63cdca726e5f22a28f0d5b91531c6998f373fd3e1fef551d4e831ccc653c83a6e56b511d484a960921222d1afa961cc6098aa92d59e9591d4544,
  0x8e22aadc24f5a794714c7328e568cb479a64b15c87639514249eb146246b84b446894b010c141e1268a6c8a94a294c12db4d3e4049f21c8f31c4053e5b886a7c,
  0x1524d29868cc4c518a6b1823053a4258aa94194b1074f4dda63d4c9404cda470922a2fd1c485eaff539471095898c51d966487e4b47b1c32c4dbfede26d35346,
  0xd3612167c24bd9915269ec3a0f150cd67a4214f86a52cf27e2a9b609a62ca869ea0f59ba4b09485364251507ac266e7fa6d82cf34ebf2b1821f2ad26a023c8c5,
  0x6b45fe242f50cba16f91624abd61b4f21b078a8d125a1f27ac35358ad3c53f16b7a4a96cdda69f29e5945261286d3ca3ada90cdd9e1f2b289ba5aa4c269ea1b3,
  0x1a7fc542de2a539fe434eec11fed3a38436131d1154d96e56da64f1153fd8222aafc3468bfd6e63a7dec2c48ea47557c89568891a5af918ab78691d41d234e88,
  0x23a7ac84609a7471a64d8cf2de122431112acf29cc622a5073e6998c9bb790d136608e6419976f23e0e13649c34ff09b1266332e
       ]) (by decide +kernel))
       (br 95
        (chk 9 7 4 4 5 18 (p512 [
  0xdd26c19591f10e09926c5cdd41137506232b2c647d7fb5c5c9ba2f3d29e8f82da5aaadfe2f5b29aa7a3eab8d121a9922236a2abd21642e6e8ea96579333d36fd,
  0x2d6092d4f424c83a5cdd43cfc2c23c54cdcd694d6e2e2bea545485c24988cd454b588b148686316d12d129e8ab245ba4a85aa42949d18d6e4c8ad1cc9d132d11,
  0x1a2d361ddc6091e3470947e6e334c194d6c57e1a3790ea3b16adc8e2e9b29e4c48a9a2476634b14d17e1653d4b49cdd6b81a3e57c86a024362a34d123d4a134d,
  0x884af5ea629a2345092c50e61ad606326bbd3c6696a4b59385cdc4498649a3c8593b83ca484a760223d2910d60a06f5202cd26e4a480b062a2c6b5c05a657e06,
  0x22a5a26496b0b80b0c838b534ccf30dea68892c8457e6e94aae13785a3acd2c59e83c26561e5930ae5e8de5953148e6e8fbd44e899438de4250b4754252b344c,
  0x291204a6a30d52b349d2a457bb8bf370f54342b94749e7da264c5c7aa863d6fec185a0c4ac6b86888a52a5485096991522e49606b529ed37a8a791e67e2f4b15,
  0x5b4c9a96f9b884b04b52de2e2d4a921b1f51e76404c745c6492341c80cee0657d5b8b9bc69adcd63345491e5a961436ab0334c2a606699dc1bc77bdd1c37c1c5,
  0x53e2b7784c2c41d37317171dc49866c5d4f1bc772996e1606352a252910b45d322657a216bd10ab168c26561dc60932265a2b73d46f2123457f8b87aa958e873,
  0xa1ab62746794268c265640e7645d2b212d10cf56962816096ca197f45c4061acd5290714741eff01908c94443cb062a31c8ba9f151a263b046392b31d8245d4b,
  0x23c81a2a11da8d3cda609775055a334c168c244dd17
        ]) (by decide +kernel))
        (br 145
         (chk 9 5 2 2 4 14 (p512 [
  0xf9fef509ba1aa94a562528b1255011b58a2527fcb49d4259228258c0435a8f095ec0cada06206f57f9114050986a7c5898a162c52f5ea56c84c352966c5d6a9b,
  0xfe8f9fec5c5da640cff4a43c9dc9a8cd1e49d818c53b962f5282314ff4f8ee4a4ff275630918a56d296687fb047fb150e33563171822750e9492927562f95088,
  0xcb35a7c1cd625e8f920d4a23ea8c5d8247d7751c7c85b5895b0315f86a53176691f3fc2b921569dcb4b16589154067a4063e13958be4bd317219b860bd5fe9f2,
  0x1b8f5404404952c5971e69ea1419353e465c7c5a9a6404f98fc351720219b4b41bfca4a1a286424249d81cdcb62f49bb044caa4334c13161a4266eb519a4362a,
  0x52869e2bf092766f03658cb63a3c638d62a45a9bc8704ba7b1d96398c708d13b80a3eb5819826b41a9c0fb374551f699424dcc721c66a848d26853e6e8fb4ca1,
  0x11732d7b10645cd610d8fc0d970122e40d1f65a96a7be43594b45c6b4188689d588a913284a22b
         ]) (by decide +kernel))
         (br 99
          (chk 8 5 2 2 4 14 (p512 [
  0x5a86c323a66992a5a4e16335831f303658a11868e99a499a70bbf911a78a5c351d44439896d114acd95890d847cb2d835ac42521c1893cd817688a566caebf37,
  0xc1a590e65cac69a970b4986490ef527c4b3e50b619bc57c93818a59a649a84b523d962748d22eb534c8ba0e41d9269a3c2234f83a2e9f35a0c316066982f4c93,
  0x4fbfa427fb4c424d319269886adbd52629c819154847334deb4b2588d52c8f2d412d4795a2ed327cd634e7628ed311d975f15b3589f13e6b6599a3990e34c324,
  0xff18694a767fb24cb2de8b9fe4f96a5391c1628123e0e44577a393912da5c3507a788aa4ca727d
          ]) (by decide +kernel))
          (br 155
           (chk 9 5 3 3 5 15 (p512 [
  0x5966a4311c090d6648dd19594754dd59594e6d75f95896c7d6925b6b48453d2d0b0a6c45812d7572b16e25b6f8594e9590e2e08c86a5b0b1fa6194eb5cacbed3,
  0xea11e9b688c924246ddd3ab552c0cadb4ec19212b6b5dddfe28596a5896c354924a6199a60be61623a52c86adc248eb3f0d07aa1af93587eb2c9b1ad9a14d645,
  0x14244c97a4f9fe47a245f6690b32c4d90e3091a314ad4b48ea589b42d4b41be4225f29892b5bb35924a49d425112130d5a8909062f4b166a6ca709f7ea847e9,
  0xa57ea129b11d27c5897a9b678ad609112f4a557cff07dfa33d0b3f456e128ba167ea6deaa10b691b096783e59e6097b093f48491d36c966cac52d7a6890e4a9,
  0xdfa565214244da163ca3e8330c3f4a16698261a9484b3d6a9f0c367942688f50ea468cb4aa84aa8637ab25823e47cc84c92949e8b652a96b509d46a429eb05fa,
  0xf3fc52ddd36fd1214b4c90a5378c140490d7cc8a1d424852d4256b5b4db34809ea32d0e45c7aa129b42ccb6685b90c9e9f29085bbba6c476168bd2c4c59a60b2,
  0x344629a35b1362dcbbc2edebf8a1afb04859f260a962d50b5393d52d2627aacb476
           ]) (by decide +kernel))
           (br 105
            (chk 9 4 2 2 4 17 (p512 [
  0xe24c84d644250d539264355b5bd2c8a9275595ca44db4614e5ba62448b2a52f93262a0ec5ba3acd86d3e5622a958a5d653dbbd3d7f8583e59a9b1ac634ae0e8f,
  0x7725b5b86880b2d3b1f10db4c2d3e217754f4ff12d3361a4d96d4b0b4a0f8b868cd41e16a5a4c62e027ec7e2f6f16985856a6dfe2dc9b5bd0b14924d367fc1e2,
  0xfe5fc8aabe1de3f010c1404a18aa969690d42bf414f2bafbe53b1709d299fe2c48144468c7cff4d85b26d86538ff318a0d6c1a3779eb069b52c58a7616ca0a5b,
  0x4f8ee55d1f1827741cbba8e8a93c84a028aac4629ea4b541bbcf536a589b35bfc13e2594e3589f1c488a9c4317c762bcaebe83afe41cc3096dded6afa6d1f16d,
  0x480a5aa0d24aba764acb635827a574113e278aa574da263e4f43062a3bc2c476972b25684a5ab12564754d47ebe9dd6c4ad69a6a3b770a6a6ef707a7c3414c4f,
  0x41d9b0142c4063e8ea172d296fd1ea53df258a03150d1304adc5468a2a80d0468962456829ad546589ca82f59587acacee9db2
            ]) (by decide +kernel))
            (br 90
             (chk 9 5 2 2 4 17 (p512 [
  0x91b4bf95f66f279f21aa0a7c66e0620666cb54a3d4da4f15f8183adbd7757d0d13eb717418c1252cd0ff7a99a4ac9f29e6c4f9fe2750119266e7caaa3a0e0e9b,
  0x2c7fa7f2665c0d689304cda0c5c9f13d7fa52a7e4c7eab266e1cde25b1533e9d8dea51758693b7703cc5447a961acd276c122e7f835c5c8f3fe2a60c26be1c49,
  0x3438834783d69685a06678a59ad3e5b182218c14fa06679bc27d8267a0c6096e47a95fa109ad9ac7ac2c6594a47c0c630f52558252d8a9f80b0c456d247cff1,
  0x34483c44609526f1fa66a943794a9d0aaff1d83591f3fd3f3b3182ef4fa5c0d0b5ec4b5390d2dc5b94e1294356f5b7ea066b10dbfaee8394f0b8ba0c92892c25,
  0x280993614a496a5264a03472da3c83a3e1c49927b0b0c1a0c7c8a8d152c6535c1c1bca57a9a247dfa9d4f8a19114046da794a83c0d1e2de5222a9f224cf23dfe,
  0x12923e2971595bf50123e27a064e94f94a9c21
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x5681a2f5f13d8ba066f10a60a0d3642c2996d6e9d0eeff0b142d03404f520685a2f2d113414d94745c81a0d6f2902d94b8ab3e561135f29444c5d3641a3d9ac9,
  0x56fd608cf4eca3a728f852a4a58cad03238de56e2e9b3268bade6799333cde4ad17afe1c2a43b8bab1305361dd035ba0ca3a9e40d074b27652e5645525424426,
  0x294f990a0dfa16e27b0d3fca14da17171397ccad2925ab08af939273475356230cb7a5be50186a5230dff0923e2dcbba6c90c2e2e0f34f3fc8894a8ac84afcf6,
  0x29465a7405d365ba54a5a62949fe29d3a79296379ad064448890d592969089d23c9321be424e06cf13661a9412ccf908c326d0e53cff097219589b8b9bcca8c2,
  0x4fd13e5bd2d3b0cd3d696832d884b0536ff1967c854c0e0226ca97aca47c88d33ede26c8d33cde2966f33e52296f57f852a6cb733c6f29e37a0f4b8687d1b48d,
  0x95067a4d0784b342546692b095e9ea588a95b8bd1095e99ecd2dc7c9fa7ac5ede9d1823d59e33
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 129
       (br 61
        (br 80
         (chk 8 4 2 2 5 16 (p512 [
  0x13245ac2522ff25284a027e9f215c2b97a25c8d362d59e53a3c9187933cc9378b16893769868962f5404fd314875a86592c93234cf0b15a9a267d3d1e1e54e9d,
  0x709b4f9924995a91081344f919ab324e6e838d324cb38f884a4a49b359e4254f290c51664f9fa7a9a2cd3c8ce21c9327cb16982cd2395b3433656d18492519ed,
  0xa262a1613258c24670b55898a794090b31555162d11519592643398351cc8126cb380b344c490ced1f4d8409f27eb2c734fb4c5e96243858a02cd5989b34d265,
  0x4044d96652b446894e62bd4529
         ]) (by decide +kernel))
         (br 70
          (chk 7 4 2 1 5 15 (p512 [
  0x26798a4e8b12f42fb34c5829a656a4c689f269a4616c3b25747a789906331d324aac5962d59e61a3c3e60a425153248e3e6463146488752c4647294959bd6aa7,
  0x3452b47c5a85aa0258b2480881104decd4a8b523e58a025b23e33616809bd4a3343cb453a286b79fe950ca6891280a7612b32520ca2caccbd6392
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 20 (p512 [
  0xd9e89930c68d3661b4c6898a344c530d1e43ad4568d15aa0a6f2585a93b68ccb69a6cc319a409bc53cd13e50930ccd2166f4ddfd92162649a2b51665a9bd9e9d,
  0x3f3d0be5366f111929a8f53249f62c8c688c9406766f5aa9c4f8995895a618448f284b44c55a90d4dcc514a2d962d109da6da2405622769b7cb4c5893e6295ac,
  0x1bcd3808b13d50124612c54f8bd2951541c2f602404f5628951ea9b58c8c2254a569965b47ad488a462556f1f24f984de1ff232243fc8f116499326e17515589,
  0x8b31b4ea4cbfd363469548c699fe0d1589330d3fe9e9b31c80a568fb0d0e48c7a9a28085566a24588b1328d17fa6c34cd14d98e875286531c4c99e1cd62cd1fa,
  0x4a3a0abd2646892a334da84ac4489923a9234c9624dd07216969a71f9495c918b14050b5bd1586a5223f292130d928bd344ea73061648795899462962314b19d,
  0x512ac759866be4d3122668c769af4b34f848896c92043256633536d1086b35369918ec319a25c054a6f21220a96a2284b249c8c99da17014a838a54689844ac4,
  0xc259a6c4a5ab96ab46ada688a7e12314569364fb342527fa6d625291e1624fb355ad315ac94cc8c325231fa8499a4ed268ab4d366198e02aa047922536c933c9,
  0x6289f698d49592d8e47216a3947a789313e49984456698648895276a3830c259a9330c87245922129f6996c3c992598812ccc723d4a136d331d3e4455a1962f4,
  0x339322b8a7afeb12790f3b1fe228bd6893212ccf13637126996485ee3e53c999d8c97fa6c9da4c0ff9da2b05424f54dab417b550da7da62cc9f1663cd3cc3252,
  0x2e69b24c1864cb14d14dc7d0b11e61868c3536a50659694d9b91e8590d49ab416f62a17254851f65a7c0aab1295a2
          ]) (by decide +kernel))
         )
        )
        (br 157
         (br 131
          (chk 6 6 3 3 5 11 (p512 [
  0xaa34bf4e86f639ac95952930a55f8b751d6a4a58e65ccf19c86a521f31c37abe638c71bd3abf0c663a3c8698e9f35a0c1e6027c8bf53d1e4954123e5257e1a9b,
  0xba495a20de43afd479485
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 18 (p512 [
  0x452d14f212df4b80843a42c9335fa202c92c5f2a95995f13e6387cd75312fa0d2326c5753148e1b4f15f499013e54148d368588306d3e3716f27d3631a9da737,
  0x9b80a1694c94868863c89bb19052865ad10d19e9428291a9d202949578590d496df41123869025be165394d4ead4bf921b7892dbe164a4d142cf9a3b1c6497e5,
  0xc9a465356a54adc5a8c64da16a720a33646334a918a433e65a2d42dc8d3a9f16e5bd525356a2f95191afd062178b10e5490c888bf949312245f48e8e836390b0,
  0x9f262d7e5a17f212d50d336c618a5e9bca72d464a9e134e8b1ad48693ab1d1e461750d27c5f93ef90bfbf93ab1cc4a7aa46296e4317d262c452ad4a8c8ca9296,
  0x24796e5390da60fa436232d0f944549afcacb0a1a94dff5e34c4daca584cf95ad4b0afe2d5674f29ea729ec791a974721a4152b4a46f53d9a53c479f2a6dbcd6,
  0xdc2da6564872eab531daf1014f49ea7536d307e6493e325674b16b0b53d3c16695ad4f92d97f1627cacd3626d7f4852b1056896ab3359315fd114a52165d2b16,
  0xb49c9929d2460d62a93abf3229b96c056a405413e49f15f3fcb695ac464ab4afa02bf21c439fe86e5c4568222a9b7c88780dbc589a24f90c21d36959922dc8c2,
  0x1a37586afc59a1c418bf12d64c35674b54883435110f91274137886494432ccfb1563901494032024c58e7fa0c88a7ab3202cf91886cf50b22a19315a09059cc,
  0x324d3aba6c98911afd0c499364f49b35cac68a1a434f9529614455a13b0b4548ac460a25aff4c49d4054225a7919e9d2beff64867acc836bc418afbe5014e8f5,
  0xd7acd230d625a64bd4fd34ede
          ]) (by decide +kernel))
         )
         (br 155
          (br 165
           (chk 8 4 2 2 5 14 (p512 [
  0x4cf60224b1730c24b0d2d4de8baee3b2924196d2b2427c90b405925e8c9079ad7e2de21369aca7ab2c952ba7acc42d6698a4242d2127b177c92516a5b1ae029f,
  0x8695b1d260cd9894d8bdcc8b9ac529f25b05b5ba2e5f19a928cfa362ea78b635ddd061ac5b2dc35a3d86bf1927c8c72a4c316da256868c9557868c92d246a248,
  0x7cadcc30876194e6b0b5618b74196cbe1f3250b77c894c954a8d1f2294f9a8979625a769bbdbc9588f32df25a66242c95a62a724eef4f04b35829652a6cad0b2,
  0x95da5312521a264ca69a24eaf0d29b172ca335f21ac5b32c16d6ef9b4852a0c96096c941435b4d8629a
           ]) (by decide +kernel))
           (br 149
            (chk 8 6 3 3 4 13 (p512 [
  0x5a52c719aa958accab95967c929f288d3c5ea7e163f52d094afda264c3466c158a13ed3539512a2f515266be485c156219a62be4b121a90b442590a4cb253aa5,
  0x190b27ac50b169a0acd7ca7ca8a461ac9b1f261e0c93596be426ae24751a7afc2b8da425026385aa0ad13261a16a549b64a24cbf55e5217a6b538d157c82d3c8,
  0x1053344eaa323222495f230c9321aee5dc698372327aa398647952f958d7c48d9a828cd19af9416163e448ea2aed1c495f30b58d3c4f4f59
            ]) (by decide +kernel))
            (br 205
             (chk 8 5 2 2 5 15 (p512 [
  0x62528fdfd77859092d5239e885b34988a791923bbbd6e6cb196404b690ccbbf8be2fcadbb929486ae4f4bb87e2ee652745aafc368330cbba6ccbb991f5de478b,
  0x6c45d065b2185fa0c43b1cbe4a4a18a9a8c7eee1090d936cd41511b7909abdcd9312947efeaf853d46ee47d29334235058facc46cc6c647dab15d82a35115fe4,
  0x15c1b26c3b222b690c6397c31d7f446a377253570bd36992a489f212a886d0629b3d44496aba5756a618
             ]) (by decide +kernel))
             (br 213
              (chk 8 5 3 3 5 18 (p512 [
  0x325377658be6b2524163e23f5d2b32518e4f99a437c86f324a72d4a4abe6b5991f2ccf9bbd8c424894f59a19b1f0cd8fd7d477c8cd3e490aa55a1f35d425eb23,
  0x2ecf95910646d363f73bb91f5bc5b5618fa1245edf7364e8f0b212314cd31df29884f94f31b9b0625373bbb26494b503ec90ca4c6e68359b2c27eee4c44e94eb,
  0x8f27ee64b4c723e4f8ac9b101529923243616a8493a1b4186d325494ddcc6694d5b509b9925c1dbd660b30e641dbd9a1b073668565721c931064b2fb2645c88a,
  0x7c93e2b2c4486be8fddd930bf2a48f27c5f8969319b6fa18669526f0cd1bd4a8fadc
              ]) (by decide +kernel))
              (chk 9 5 3 2 5 17 (p512 [
  0xa66d2525aa0c99669014457a1bc4b18f2d34d93731fa2a47eb34c9aca0a49492cc4f596d0c7c886e0cc72f443b06d32d5a2345054059a20c933068d64a7616a5,
  0x8a024069e445232cca89425aa5a59c044f966fdb98ff2049d202b3a18ab9ac929ea325523f511a7aaf5122280a0a20c9b2cd6a20cc32ccc74886665abf548a39,
  0xb715ab121292a9e8ba5ac90bf2259abd19a6495f568cd86b2c80a12a89224b50d3f501669017ca6c33557c1a5a589012d5175f951a7880d0d734db4716b323ea,
  0xa1b49638ad3f4a8b343f592589a373083669fb43549572b23ea9a416872d64d832756a485052127c84fc1491235622c50944b347e8b166aa443b1c82a7596284,
  0xe55c83ac8c5325963349d4dbe6860b15f94e4fa0cc32d29b32c84a1a1ea80c248094e834dc8ee78b20264a224455d55e1216f2947c4f85d1bd3b434186f2fc7e,
  0x398e20e86a390547cc423e80d453914e29e0288d36e6a1a24be3e48fd5d31c9c2c3465215794a2ef5495f2604cb24a3d67a8fe0c9e9014d8cbc1d3e463d52d17,
  0x7960cad31ea2cd1695bb251267cb531c66a0ba320a565057ca63514e45950d5fa9e2632d45d813031f4e54f44dcca78989f329496a383bb957107430a12b5a65,
  0x29bbdcc6499a6392131511325122ff1f2c547368989f2cd31c82a9eef43064b4ccb30cd1b9a86414334c948dfc64d5ca7aae68e0df230c4ca0d433e5830f24c8,
  0xa3ebd7c8c5162afa9f3d29e69d1dea21cb148482a12b52745896e90aa59323131a8a8e4a4a9425ea28ef5649233f423c9f918dacd2629194ec9218a724747247,
  0x12519b1f4446498e8299a430cd8fa237728e94864be5058fcc4226529e95da3a3e253092a4629418fb3492
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 77
           (br 127
            (chk 6 4 2 1 3 8 0xf53f4a10ee8bb4c8884f52912b505d5894247c891a29d5aacc345a63ba579323e5a8c924ab534deb23 (by decide +kernel))
            (chk 9 5 2 2 4 19 (p512 [
  0x70cb5690b4ae1acd2824eaa5fa811f2a3a160af154050d14fa48f905d2943596bdd1caf8e6bdc5e4619abd12625adebf0963992654a841f880bd57a36ad60e8f,
  0x5dbfa8242aa53d23abba1a8090158851505f2d30de68a8444b24649a6774e92951d4f14e9d19262a2258899345252fe52849091dd3acd8294f2563460a52c7d1,
  0x7e245a22b48fac4b315aa515a4c8b384a02c9668c5334a12da56c25520cd8fc04f5152668a9428a94cafc42479668c3289a644b242953166a1248992d186830c,
  0x2a47e44862e2f432bf4f23f472b91f4f8b52245ea527c93a6f28e2c499868c94e95c66a3e9f9186f2241756f2fe52b116f1be52990f52a6569327e0e730c58f9,
  0xca3a9e23f4753e0251d1f2c5eb238685096a38b44bf92afd0a95f8692256a69dbc4f69ea3c342d69ea39a6c30369747168a46b132450992774e95c5ed1769abe,
  0xaaa61a1d44d21a54a948710e5eac4a09f24c6fec918a774ec8c4c458932b5a18f53e4fd5be8e454b35cd092e62ab348911f54afc404b322507968b384ad483b4,
  0xb54067a418ee9da1c1c6496255d7e4244f509588b14891f4cb345a93e2c49f48895448cd4cb1416b053499a2c45aa94892589543b2447ca7e2ccb808b12fcb57,
  0x8385a74c5941598772ff4f5bca18bf53e7a3bacd3aa3c5c495418f8b12fc1925ad7e56b1bd61a8b84069f7b0f91eb0dafaaf2b12d2c68eb1c5c62992b54e8bf0,
  0xace3e53d1f16b770791ae3f5f2e683a3c34af8689f33d5fd47bd98bbb85acf56662cee53d470a72c4f98fcf4699de561dccd1b49ead45f86f59d3c36d1cb08ee,
  0x14a9298b6495d62c7c3f62a546161a2258ee54d34d5ddc80992828655a87754
            ]) (by decide +kernel))
           )
           (br 65
            (chk 8 5 2 2 4 13 (p512 [
  0x3d1c52a9a286d18bca41c4cf29da264a756a55d414c435a63170accb531a3a9ea8c3447d15a7a2e2fca7648c950a755219f0924af943451d4a7c8be67b451f0b,
  0x7e8618e679ff4f173a7b46a5d1d1ecb131648bbadf4f8b8a7a397725a4860a65d1c4f97e2c4b3208d11e509264c93aa74ab9f22fcb14ca4b29669575342ce5a5,
  0xd1837a5a7cb72527fe7f2e3247fa96abadd9e2d4cf4a49d31e8e3fd2d34d7b2d6869fe17095668c9548a9bda46b32744ead6a79fe9f8f864ca49d1fe9f2dc4ed,
  0x2ccb7a972ea3ad42c5093272e47c8c679778386f53ccf4a5662d4ff53886d3cff4f88d2d4d324631d667c9bc4b14a92a0ebf16a9f8b9ac1bc9ebfc9faf94f15c,
  0x8d1a2b317d4703f6497ea3aa45993e5ba4a0fcc9
            ]) (by decide +kernel))
            (br 73
             (chk 8 5 2 2 5 17 (p512 [
  0xeda69d2a48fa7c2c5f89d47cababe3f63e424f9a7afc2859e34c55e5286afe3ecd0cf64aa42123ec5469d1e9e22b5f83b1e5631c870ba10e9e63afc5fd2e164b,
  0x9e7f911344ff4a54752b1ca395a19f4f282a7d2d1f66d92a92dcac2cca08478fafd6fa192ba398f326961a71fab81f59a8aafd4b13d4ac52d347d5f93e256bb8,
  0x296d246b1cad192cf3789134430c7c349292fc8e3993ea124a274a55f868d549f509e40ee0a94a342c4cf86a528fb24af91547c9d4a57e4fb4c59859a4a3ec56,
  0x5a53d5fd0c6787eaa28f96d1261b4f52d295f88ad7d2963cababe3463e57e9ebf698628d126562d320e94afd8e33cc7548a932456afcd30bf838864cb1c8e0a1,
  0x9d4f4b0a52
             ]) (by decide +kernel))
             (br 133
              (chk 7 5 2 2 4 12 (p512 [
  0x31ea809f335b799217eb3404c95dc9c8865455d5fcad4b868c334d1f4f0c96191e524334d6619926590cde53cc32394d14f4f26b6f31c9ea228f69896c069747,
  0x34e528689f1ac5badec3529667cd5c16ed1504b53249d1023b59d0caa88aad349b7b3ebb8bf504c7afe2b0ee871714e5e859afd4b668b32f55254446d04d
              ]) (by decide +kernel))
              (br 53
               (chk 8 5 3 2 4 17 (p512 [
  0xf5a2c33fd0e2d439e2c3787d4ea474f3fd4e2fd1e334c34fc5c10d925a8b121cd127c66b563baa466b4eb5598c92b4b569882ac482a7c2654e4690ec93e5971f,
  0x1280ad44247966aa45a94b6697f2908d4159a9d598c929e2c48d65b34d37fc8c94883a4ac753c7e45496a52c92f4de334b79494954f63acc9296280a524e8ad3,
  0x8e4256a839fe9f047a38434145f31eb3a587caa2c551da6a70f5101aedfd1e838a92d46696a64a769e264264b113ac9a7a9cbf053c369e876992b22b3532c8aa,
  0x5292a147af8fc872fd8e3e442ac44961a94c54438c7a7afd520fd3a1e52d2123cc549d5a8b5274469f2212a92d62ac92f4deb307e0f9a7b4cbf33c5f3fd868f1,
  0x14733e9ec30d1
               ]) (by decide +kernel))
               (chk 9 6 3 3 4 18 (p512 [
  0xf82156b6f8093e18eb0a1315a7864c0686b31ce2e5b25651cb6d7d43152276be2fc68c7da61531f61caca39874b5b84f16b5a99f18f23a796c5fb0d0745d1e4b,
  0x516492968acc2b8fd4156e2448d6488aad58a4053e335f2cb8f8ff13b5f23e5b9f2478b521cbe16b29274d123e63a97971fe3fcc7afd1d672ba18d127c32692c,
  0x8df4f4fb2c3788552c5d32c6f155549f51a15c6f2949f5094753c7fa9ecb21b4b6491d51c84bfd7a4047fcd4528f540592a95aace46344c927c5896a1dc8d283,
  0xb4e9e19e34c8a99eb54790ecb31c424a1414b57f921282f53e6bea5ace8e31cb721a594b167a822d4a12ef2b7f901504b499e405115a99763d3cff4783093a7f,
  0x17f8919f2bf9848d5498c4e9fa8298a4054e7c90e738fb2c0b5274d12a59eb33148faf88ac146f0b567aa28f21c869fe424ff436a23e437b1ca6c362ab31cc43,
  0xf8a733c9e14f4f1bd0e3164055f63b3e279ff4f4798e4613d4b17a6f08e379cc7f99e63a183b3fc1dd7c64a027cc8c829fa3f52a7c88129ab5539863f5018692,
  0x3f69aef4f29e6f0b186c1ce653c33d5f0d93e470b5225926f598a93fc325fe63d3c2c50164d7c51c6fafaee1fe64d3d4e1f34f3fccd4f8afc1cff0de9f53cc7c,
  0x3242c6be94adcc723cbf28e51d4f23d4e47f3e55d7e6328e86a5243448592a910e5bad4de2be2394eabd2cd30
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 105
        (br 139
         (chk 9 6 3 3 5 19 (p512 [
  0x32b0a7c55f27e886a572d5cc406df37b592db1a4209db1dad7b3fc2c643ac5f216b6ba4d3d1f18784cae0e4a44252d869fe22aa4c34ffc3d7d3753c86d8e469b,
  0x8f9babecd1923463a2ee64d24d14b69e3152984d2dfa25b4b5aca5a1c5ed594b420526acdde978f25a25aa4c5551a5d3c9eac29bd7ca725a4b51158537afa7df,
  0xb0c6434736899242c689f34b5f89d264b5315872d26f11439ac85a7a8f94720f512ee94a0f4b13d126ee83ce44097a255075b9370ed0b4fb361264d771a3911,
  0x26452932c30f9529be963343e51586a427ea243456a344fd568bd3454a95102a5a1642ce6990951b5f20b70b5e8fd8fa756e2b4d10bf1147d4e31d373fc8abed,
  0xd6e14b335322d9f6bf096bed3a39adc7e8306972d3f61a3f43b16d8ea51877e9093f56ead4985296f0b14c6396e3e60e2fbed0e3274b5ccbdc2d1147d4e4b09d,
  0xde5b372fcbe41ca727ca794e4f9093f57e838596f2de98d25771fa3f4f95767a808aca136f85cdd472ddac43468ad6161f26890b1da943b98629a7429a422d9c,
  0xfa47c1b21dcc9692657480da6b22936917d09c1aef6f64e160c117d2a835dcb9aef2d2925ec244f577418ec96986405fe27cffc9bee973748ca7a8e8a95f09ea,
  0x96d2c96927075cdf630749115b9af68496c0d53d5e8b12fc9f5086c5265298ddd0785d3d1f14b41c11b255bdbc43b1d93859f7471292d9215390e16e4f96f261,
  0x7364c8ac1ccb8adb7cb4485f280c2c5e8c7afca727d06398931497cc1df61b096a525b252
         ]) (by decide +kernel))
         (br 79
          (chk 9 5 3 3 5 16 (p512 [
  0x6a729e94f8aa966ad3d3d8cfc0537777f855dfec14341ee0288c563e0b72b12a449ec8a93d316c69b1418aa5ac722a9d7c866ab3552b70115bab90d9ec866f23,
  0x623f50d68cb49dab632c336c64f88c849da5a90c066f1f20265c5894b2975b8092d2f6629eb3460bd61a22a96da58e09b849eb0129665c8d1de127aa5b4f19a9,
  0x1a3213f69226321475330527a9a8abd6e43412432d7f889264ff112ac8ef210ef390f22565a27a3bc3642d11a2b10f63351b014e9112724f47bb9c2c98a233b2,
  0x90cdc7e99a13d211e6723449ca7b21524793f54a3d452cb44d95a4a94afd3d921334b18a8a730c689865b2b62f4b127a6c689ed1222a9eced5b2c44e477adc84,
  0x599aa5b7cb484a029ebfc969fafb9291d57c14c5b9e996a7a1c63df24d44384e7c63d9f42617871fa17612113099ed2e56424c12227dbe468a9c60a62305f701,
  0xc96266cb49a8863dc247ca02404f9969011827cc24a5a6afd4a827a7284b44f2fb098d2e027ebfc52df67fcf63a5653d3354b2dea59ccc70f62ddf252bf43e4a,
  0xf1fa315317c9a256d872b69b3ed0b296acc5496a2a7dac61a20b5b1eb093f446a131563cac7da62294c133672202b1448b79870b7ca6a524c74d49ca9695131a,
  0x14b47424e1a7cc544e47dcc5258a9013f44e61a53e6b2db790dab84c96b0190bfd5
          ]) (by decide +kernel))
          (br 59
           (chk 8 4 2 2 5 14 (p512 [
  0x4e3c48652868ab92d130b4ec3597a86af72b5b85fcac2657e9da164b498bdc352b3443046d829eaad202a10d1948b1868c7ac46e3058721068986c156bf5371f,
  0xa564ad8e7da52434fd42d4ba7cecab87da4c4f90a4a88bfc4a97e3d55a404ff4a453e570d1017c8f97a87d86b04adaf6bd5b905274a12c47c95d3723094c844,
  0xd1bf5214441848f5fb1cb08864952155d4b24288ca44cb1d7e4a463aa2426531d15a0fcb7212f594c34335f224c8f84c2e9e2b41273d86ac4c783cac9
           ]) (by decide +kernel))
           (br 39
            (chk 8 5 2 2 5 16 (p512 [
  0x88d144c851527a7a9a29d1ea6549aa729d8a71190a5affbd8829fa95344868a4c36437b1fa256ad32cd6276fd4549663538b10997a89d1eb3b4ddecc329d071f,
  0x1ec7948869f37b2b24e6532b24a95b1c305f22574f5fd8e496df478a81fd1ca718c66a172b7e92931c95cdc83908828f5a3decc77fcec45573ca868d6d4f1926,
  0xc644643373fc5fc959639498f475f90d129828f5a38bf2dc435eaa7a5cac538a723df2c7a78cd5fcbf4866e2dc9b7fc8c4c5116396f9b853e1ab72569b58851d,
  0x70b5b91e4e4609a23f538bb85e0eeb74b9488f16d8ef518e589927ca522552931f2acba7cac3da528881e1f94b5f90e42c56e134b4b48890da5afe5621d8f4ac,
  0x12501a3254454a7b0fd1e53b1cad894a3c9d31e8e4143e4c546ad2a3cb42b
            ]) (by decide +kernel))
            (br 143
             (chk 7 3 2 1 5 11 (p512 [
  0x19de3c276d119af53f6423d4d132c65e7cbf05fadd6a26da3570f53f52a65e1c649fa454fd4a9a2a78689519268c34829ea3d67b211eb151a23262a42bf53b2b,
  0x2548ac3486e7c29cf5222ff8acec7b21a25ab729c7f91553a5b6335af6918f61632
             ]) (by decide +kernel))
             (br 145
              (chk 7 4 2 2 4 11 (p512 [
  0x5afd1e5a5571f23daf64ad7b25afcff4387a8c51cd2a7cd749bce495ac62532ba3c5486c854e63196202c922af93d850c047e084d3d8acb1cd4e0a67b4ad0ec7,
  0x719f12f564548f2af29a3afc292f98a9154e846c24669698abe6524b51522ab72fc455ea9da9e1b4f17e90b0f3710d53cbf28f15958a122b2b17b95adc41ef63,
  0x1251614db148a8ae4853b4
              ]) (by decide +kernel))
              (br 157
               (chk 7 4 2 1 3 14 (p512 [
  0x319a43316abac210e1a5a58e8722aa3ab6bfa7cac63a562bf2bab90ba58669f32b3ed631f74b9695f3ee43371013d4c516e8753d9624f1e2528a97ac12c58eff,
  0x2debf8c92c62b254c492c842c62aadb5ec7a5216ea38c71f263a1afdc387e9beaf9
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 17 (p512 [
  0x53154dc8aa5b0dc9d3c4e909a5b26ab95722aa1446524151542c9d26b0d22aa596555d4329a792d2c4ab8b157c872194bbbc2484a9621d5fd5c350b9baff1f2b,
  0x3e63b6942c43a970dbd93721a94c548aa17393342b34b5ec671a395539264b21885d5d1566d7b52c9caae96937a590e23b4b4161a8dbb92928e9c8526c2a8d2e,
  0x1f664962c78a8fd4549495a61d365396fa714d8adde1b93a79152c55b14d3367b3710ec8b3e11f1542443494a1a7324e2a304d1538ec478de0dcf939b2e96424,
  0xe9ca2abdc153785894a2b4b4b5058683e4c9a49eb15212a4d5d2d216a3deca4aae96af7392723d5655262b4bb4ddc94a5a292f94e4589f23f4f52ca7abe70f29,
  0xf4b1992361225b6131ca6bd62a4150985a8f7b25a589f2454bdaa2b2b0e3e4cd4c62b5f42c8aa1631cb625a1cbdd1ed24310994929192c7192bd3e4f58a9572a,
  0x2a42aaea5bf58e55cabd6d2522b31564486af9f94d1cbb94b21688ddf0ec9aae10ebf375f85ba6e96b3466a929ce5c6398a4145a515beca425a8ae9cd649c372,
  0x2a9d2f62f71521b1e8e0172ba4990f16b9cf66e18e8697b96b151510aa594b7ca2a52d9b771a22586b6bd0e4dd5c3e62a4953a909070f98aa3e96ab83ac15252,
  0x9274b9688984afca391d32484a96a74a96243bed2163cdd0721a4987a95b63a4d8a24a935ec86ade2a4848f4548499a2552d61d8a9094d8ac353630f4b20e52e,
  0x4c4284b11a34db78853f509126bd5fc947d90911ec992a6a58663151a252d272116e4992d67d5d7dae6061a1d47ac88710e49c951da5dbc9292924d1da5843
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 61
         (chk 9 5 2 2 5 17 (p512 [
  0xea9e76ff085986964061225682a0258d2e2a4147db150b0de829f7154f91521282d5c8a97a12ab12957f434980787e49d6cfb0fba5af715479354357b4467707,
  0x80d7e429cd8e6f231ea2d529325fa19ac5326f611ab10c2c910aa721241509669f69f91811ac92c4b7151629d0fb2d62a9f115589669317b7a8d13264221b4b7,
  0xbd1325a96658ac65ec2429966b1c857e18b254150106f29d4b808c995d5c4f95b398b323d5527c7dab64fd76c709a79011963358a80c2427d9a57547406be5f8,
  0x97e494a7bdd3e2a24c4a54e4f896a3a928d1524599254da5dbe173726e16e9f2b7ecec3361280a96b190d20a80c244069715538b524a4056b1559842ded9352c,
  0x2b308adb5fb4b0ad67e137b22a2a22c65a3469309bd88aa94b122a94d6eaf4f2be43a97375fcac05bbfc16dea5a5653a529b9f652c7da0b6f086a5a3cbdcac37,
  0xeca5474544556208d3e59ad4a8884acca4a3e2a52652c912a2132951d1582882925926f192968c98295120aabc55298491c2c4c18abee9e3479f1a27ea129321,
  0xaa52b44cd1c490b54c88794a3b9f125a39261bd662cd0f6f23a928b5c7a7c8e94316c88a4a47bec5ec06df099bc2c928b562884a968f1058aaccb6455f69b87,
  0x29f013598b67d94944452982fd19b0918315296504cd3062a84acc2561a176127e8b12962a935f94e564bf2967d8b1344bd84c943d57e2c52d4d53164c551e1,
  0x58e8eb14044ebf4ad92104623dbcc1dfec632e96a721c92a3a26a9cb372d446
         ]) (by decide +kernel))
         (br 145
          (chk 7 5 2 2 4 13 (p512 [
  0x610e4569ecd57d96b313e436763245f93ef92f305a589f2829cd2d110bfae892a9f3b32e8e8bbe4297015a94f058a882a7e1227c2b63df68314f4f99f63df673,
  0x16352d3928ea7a2af915d4ad1150837d45f2808cd9083796ca086f29d2e2a9f26e8aa3c45c809f28bc549dbfc92a0a84d3cb
          ]) (by decide +kernel))
          (br 157
           (chk 8 5 2 2 5 13 (p512 [
  0xbf6f899ff4b059c14c937a9e8e1f27dca52b9bc842247cac62a5be423e4a3bf4a591e4fbee6e2c41b4b33460a93086a58c6a71118a9a29f7f864a1b4b5ee0e83,
  0x744cd62dd2d66574f90fa7cc147aa9e83afc41e1695b25271515b869f689913ab8325052dacc9f52c938a8bf16f85a57052de95b2444d572d8b1b1acc4cb2c0,
  0x1e65d1c95a5a3e5110f95ea4e0a5ab1442d9220aff4ad2665ca462bec829f623c9f3e696414f93ecc60c93790c96a0a5f905898cd3f513263057f96c41e162bf,
  0x325525ea4d4b2cc929
           ]) (by decide +kernel))
           (br 155
            (chk 8 5 2 2 4 15 (p512 [
  0x3808fda38a12027c9ac53986509f31332c2fbec18602948b335afc9aade2f58649a7e9664ccb60eae51e57211663146b0d7214b69632d4f203933345f3f5f763,
  0x2ccb6084fb2cc3448cb598416b692a030b3992d11e3052659c2d5bd58f92547cc14cd7d8c510e4fa3a406b659c2c5a69eafcaeaf090cd658ad325f614e61becb,
  0x7e10150c5c2d8aa8296d2b76f27e96abc2c64899abcad4a9309f13e897d99640499252c92268ba7e96aba0c809f224b6f2b2958d7291270164acc44d966188ec,
  0x37a9c24af985a567da229f4a427ccd50825501a599aa10c13e543055e85b42d
            ]) (by decide +kernel))
            (br 149
             (chk 8 4 2 2 5 15 (p512 [
  0x9abd3c2c4b6297151a52942d0e3250b3788aa0a324b12ceaa1a2a12cc4c96259d3d07abc24948a52cd82688c129729274b3456aefd326adb0e83915afc8526bf,
  0x92fd4b4fb18264c162a2a2b30b63d596c529c4265a060d265b64bd6bea59093260a379f715bd8c94450d0c9193294b4c547696252c13451182bf4325971bf0f0,
  0x178aa4243490a2b8322a5fa384b5922dc54fd5988386d49b14c30fb7a851deac9415264956715bd849c54588be6186f59d1eaf5f03fe9286996c1949a22d44e5,
  0x7ad44688c324ca932652fd19a7d98aaddec689
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 16 (p512 [
  0x94aa40a4c9c9253d65252c66ca4d6b37e92916c832f6134f2029c90119242cc2b31f293909354b4f90b580c56262f4b33ee9e848f91f28adbd631cc47bee8707,
  0x32b24a45899a5f843c9542f9273010ffa08bf7c939809ae961eb5b3045891e837d97322a4297a9692d94d2cad82baa4c3264a129ca49829ce4e9621a0c9a89f2,
  0x1f25bcf9f6bf2029c8bf3164a30c8abd5f75fa583d526598504cdb2a4d7e486e67ddbc80d5c2f4fbb7c4c7dc5e8e2529aa274b55c324c54a53132e96fd425ff4,
  0xafc64a9626a9898485086a959225c557e8f858c13f4479fa8358c65c2d130c95396a439964188f1824790e89b0c89a0e2a5f7dd1c4fabe2fd2659848756468b3,
  0x8b9a2693113499662d22590ee60ee966f0a61d88d3794b0c99296b155288943515588f9445312842ec247c9a2599823061b2119260af6444ba524c986a131549,
  0xf59c5c5f896a6b5f126ff2829c96980dcc2d8f5404893e506151648bf90bd5666ba589a8fd908c18a85b7fd2c98a722b453cc62a84c14ab83eddd2633566bf89,
  0x425a48d8ad6d9322610d6488e37d6ede25b5b135c8af6bbb26bfc7c2d26524c33d40ecde4191546b245b51d8acb43d5598a93544f3ebf24a4b4649ae2a0ff175,
  0x4c23d925a925193357a88aa7c7da3e5a3d57a2c425a3c9f16a58afc4f91a259864e52d7db0430cf54b5f63586b5fa244b57e5093ef94192d32464a5a7c98a406,
  0x3ecc3344ad9ac3b14c7e8fd3ecd6a721c629a23ed4e831052da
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
    (br 123
     (br 71
      (br 85
       (chk 9 7 4 4 5 15 (p512 [
  0xbbe469e6695864aa4cd1ee8efd0853e47caa430b34d63d9231eca66d27846aa4bd24c53338a51fa230f9369e421b33a79fe85a8e3e547224f2d328f231ecb677,
  0x86f913618aa12450a3c9b4489ec1c4811bc8962b4c588589ec6d66ad4b69f17a7c8fd3344641ca6224f929e531f2b1992859b55251c7ca02bdd3c80af6a90f81,
  0xb15fb2d279353e57741c80a6a7cd2c7ca623e4cd2157e7f967246bf19affbbcac2c711548b5428a14b4a94441ed8ad366cdc80aee9b87ed9eff332192b2663f4,
  0x4da4a98434a640cd4292254cae9eb7a1df24f17a7ca562ba169986694c579b96f0f8cd14ef913958d339b899be6471116a334f9298cd41a1426af99b9fe6284c,
  0xc8ab2c859580fe16b512b86b360a144c93344cd6a5393349519bdaf46283498499529134ae2a2d50944aa48896a848b7b4d1166a55fa48d2b256b78dc628d224,
  0xd23284cb56aff2d2214378f2bd2328a8f2c91094994a3798a5dd92a97c812b692a62a98c250520a911692f6ca1536996c359a2c45e8cd34d93055ad3c4d6461e,
  0x2efaf4cc3ddec9b8813e4c21ecfa5b1072199c848de184b95090a314a0a965733aa450486648b4a0b23132a5669194a50554509192b
       ]) (by decide +kernel))
       (br 77
        (br 145
         (chk 8 5 3 3 4 15 (p512 [
  0x31a27ca74912a5623fd034ed7f33096aa29bd25196889926e9f2062953e5b19e0240569585291fe63f16586b77f103279ee12414a3d75432a2a1cdc68ca622b5,
  0x290112d3a284d30cd509a6919b880a74917f8cf1cd2917a68a7491589090f27c8a158b3467a755a5b1a64e84249e97b4cff5486999a7cc950119f3723aff5e87,
  0x129d1f2809a2314f24ecc53453a13dff7b20a1bcd3669fe404f902bcdd291b89f29b4d524e84157e3704f9cc6e338c6bd33d4207c4f56862afd6291109405225,
  0x5095b37534714a4495f2a918a791f268a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0x1119a6a2a4553e4c94afd278d117a68c245ec147e9a23f4d1439332593c5e9a240505529638a98cce2224ad9abd0da4ad0327d9b15252101bbc648968a94b6b5,
  0x9a914e834b44913e552b11964bf268392b5fc9f2b90315cf627ca617a52cacd612b27c6e299bc870f8b14a44547b8891258c240a50d5e8ff434a94a54a43512d,
  0x3fdfa99a7ccf0cd2654227ca66f398811dc2850a9f234a52d86f1fa20e912a64a26b4d7aad252495291ce0a4882dc25059b8f93448a95c1425fc94a56899b331,
  0x489428f60e67b2259abd112a968a7c43486a0266afda21fa7c98c4b06f31896670e22f4cd0df337cb4d5224c4350568afd0aa511a41c2a4da3da7c8d295a61a6,
  0x2bd8d3998a12869593dfa46525424cf80aa58a0795095309112549a7011414b48726a02445015ec345e8a6a630992925889394b4699fb338ecdd9a19b2511217,
  0xf1f2fd968c525e958711f64a42be66e5350104b1dcde3ebe6321b462be5010cd315f22a2f94060ebf4c9a267aa441522379265846b454855489126e99c04f927,
  0x216d118d030c605b818ee9d7c848b359e1a69d83884a321c5f3613fe2abd051378f9425011337ca02d3a089333431896bf0ee5f8966
         ]) (by decide +kernel))
        )
        (br 65
         (chk 9 5 2 2 6 16 (p512 [
  0xb1969197e4b549151a62da82509634b06b5491a6988a9946786b5f94332d2d8a65c04839078699e4347b14eb133e96d11a286863b469665c146794e3dc2d6b03,
  0x9182b3466a750b58858b34f9232344cd275625b1ed4219e809f33307e58a4433da285529051a631b150b0867b538cbafcc727c31cec6bd8b0b13266a1258a02c,
  0xc748c5a88531da34ceb63fe469f14a7fb2cb631c978b65f94f3b32c960fc29427a7ca132d6a6396cf66319a6886b32d3226ec542d3e254a18c62153ec506350c,
  0x968932b54f90763c44f62d4a52c498b24c70f922ac92645896aa5869944c9fa2658f196593cc798e4f84f9d8a91adfe838c72761f98e2950a4f998ce314b11a2,
  0xfecf33858574288d06b5ca7c4f90b31cbe5f89f2fca2b12f610ad14fa94b61ccbd96c2a50a4ea9c6489d2d932c72582329d58b1c0fda27ca7c218a8c36f610,
  0x617c3990c3993b0b3586291a4ecd11e509638cd4eae40d6cd888c220a3db44b931cba2e51ab50b5314b968a94868b5294e210eb5434f91cd8a214b566ac4b69f,
  0xcf2e6b0b51193146eb116ac9132d3037588a63794e21d0e5e2d60e7b0a9275f21524316a549849d13a549cda22d4368fcc716a6f1260dab51e48629515698dcf,
  0x1070bf325f27e9441f16a4326683e5c8c99a36909bf88c92c8c99a9997b2c91849be45f21d1a24c81388870fa5acbd2322691a633b6496c978bead866c
         ]) (by decide +kernel))
         (br 61
          (br 129
           (chk 7 4 2 2 4 11 (p512 [
  0xa415424ad5a58a44888a113eb1848ff1acbd33da229cc732e02b52fe314d11b915445013e47ca02c7202bf9fe9f07ed12d915274c719a94a32828c768ad4df43,
  0x65a645697a8118a698a713e6b21266cad8e34cc718ead29cda790639590b4ad8e699cc7c996234992c4d11a32b63a749586f3454
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 18 (p512 [
  0x653f2d1355264a89997091254058e1e53f1588ad45ea2227ca13789332d6304c808f249884c14b545486859bc404f997a23236386f0e237b245e9964fa74e6a7,
  0xa3370d19abfc94a32414fd688cd20a7eb14669c4b72b12243868a0284b34c513e872d98d42414fd24664af483a16c70793f59a9f20a18f014159a308cd1e4d14,
  0x56232a4b24295a2bf119425a6cb0bd849a29d8a52f6862fccb698ad2996c9e2fc44a64808c7649a2a5318912c4a50b18081ad24cf68af53e20ed14646297a495,
  0xc8d621011e89e99344435a23eac54a9d1961fa25cbd075fc8d66869af4cb31464a362a13301308a50bd4e8c95296c469961fac90c98ac269ec734414ad15eafe,
  0xc52d7e5897a2f49f3fd979589f2f4b131b3542732028689dcbc7742ca633c699de0a34c11a2a344134ee9927e5ac724d5a5099632485b1c2a8cb2b8cd8e96c4f,
  0xe9a33ab4d3e791a610c3f488d34c862afc84a2a8d32448a542446382992cd588d1324bd1931117e7eb342f58e5f8c92249929b4c3357e69a4469a4d5a2629118,
  0x6864be463314cd58a447e9a63344f16cbd17a8d19b11192849858e678cb109278c26688d1a28293d3219b052fd26c758868b1471508ad2f42857e5eb34689425,
  0x4153ed332467a859a3449e294a18a8c73348299220216ce2cd18ed3968d37ea9489925344c52189899a9f69a845e94a4458f155f87cb3434da252c614c97ac75,
  0x4ed9a8aa5a469115ea945f84251569b24cd3084ab24d66293b44502ad13e52a960899cbe4c9638
           ]) (by decide +kernel))
          )
          (br 37
           (chk 8 5 2 2 4 15 (p512 [
  0x34c94bd8e32486538c9886c740d4a2f92b6787e6e0cd45501a5a069d1cc184734e8f2fd5f866975475f24754ac733c8e8ae7ea664758e31e069d1a266ab4b693,
  0xf713378f9192334c942a947e9336499a9d2d8fd3e416dfa7cd84c74de57871734ac7c94b4f6399e31e06256c93349d40c9790e13a53c17262186710d4ac7035a,
  0x64ad46499a314c91dc269d1627c94a950cd5a8cd818b52d9bc1cd4e529524e96a20aa522481d0d9a2566319e4e9cd9337103318639cc632
           ]) (by decide +kernel))
           (br 57
            (chk 8 5 3 2 4 17 (p512 [
  0x917c68a849564864ac4678dc6789d335626113a7d0c5639bd964bc3365e7f97e63d0c0c66993ebf0da18f15448feee2f86f2b06e3453f0b4996c4bcb65398f23,
  0x91958f92a5324391a67b143e48d4554233c8d5492f69af45e8498aa44be4cf54992b9044af542cd659bc2b59727d26bf17e378c622abd4dd2f0ad9ba5f0b4f84,
  0x22854b24cd34cc2324d33e87c7ecb1524389f18ea38dc4f8fd260a17caf44c5923f21c5e8891f8b14399f376585697a54b243e58a5ea229f0dc2c27d0a07caa4,
  0x53b4c7fb2e6792f31c5096263b34c91a677218d32f9290f954cbca719e278979fad32358a3fd933731867284a72c45899234d3a4f4385e9726d1847d19e324d3,
  0x4ec644bc7e43887
            ]) (by decide +kernel))
            (br 49
             (chk 8 4 2 2 4 13 (p512 [
  0x12fee616aa5139c78b597838b44fd9ba7e5633c61112b53243696a7d18a4486f10237a24575e99e64a848e99262880ad5424aac59611d449925ca94b131d265b,
  0x69be5019790c16a4395ade672dea3c4c5ec0cde4ac31e5ed3143639230324a8ea2632464b4cbd9588910f1e63bf49796a64c166ecb25e224b54f9334757e27d3,
  0x4294710d4abf24d2f95b4c8691aa09091f2870fc84a32829f36116b299588a91309125436b6314bd368cd48be65e586062a4ad87e2fcbc2848ead462b4e560bd,
  0x1f2648692f54a1b43bccc7ccdd7e48d4e0a92e532
             ]) (by decide +kernel))
             (br 41
              (chk 7 4 2 2 4 14 (p512 [
  0xb4ac638da5f96a8a9f26107768a742fa6e56a24b797e5ac053e0df47142a7cad925b0a90dc97a6e67358cba74588cd8e8a1334aac717a1c91a1a26f4ea7cb693,
  0x1bc3f13c408ad3790e4e9070d26f3e57ac7132a707e9583e6cf3
              ]) (by decide +kernel))
              (br 73
               (chk 8 5 2 2 4 17 (p512 [
  0xf99e6b06d63d0e06212bd052b4cc76895a224ad7c962850fd3fe2a6788d5c88d2f51233da2105208aabd7c8cd589e4848bf5d4576899a02da6334b182a753e5b,
  0x3a52b4eee294790f945632cba759e4646b4ad0b0a1d3e5e1b65625ba38588ad246d1fddc37112216a52f4da431254259b1d6386990c9a93565d3acf06d21b1c5,
  0x672749f2f90319cae6b0a7cac776994f1dd92378172c78a9a23f1fa26684b24829fad16385eb1e0e2f8dc31c6e2b99cd70b0d30f8792c4861e418592669a29d1,
  0x9b9b43357a649fefd07e90c2250119542cd3790ec70de0e264aa4b1219dc1bd1d4bc2f657776983f063d3d8f29d2f95996d318e6706f1a25ea958f0733c6e19a,
  0x14f19a829fe
               ]) (by decide +kernel))
               (chk 9 7 4 4 5 17 (p512 [
  0x12b5528616499ea116a4c4a117ac97e99a41469336122d45aa94c980a743b8b524a3e88984b3497a07011f9f218a64c1486a070119af94383bc04f92bac5965b,
  0xff5bd0121a8ccdd7e3355a894f92d276d1cbd4948c1b5494ee5e3f0da05fa49ac895693a6f6487cc9464a1491256b5334638b599a27010de212cd3e512334611,
  0x18a8937a958e294f90bd8c96a1a35d1f36fadcdd3314a918bf7c9424dd6f808d12d6e73b2cab9a764ed39c789c9f38f48e6e1a25197cac48d2b68a668484d334,
  0x32451224448fc5733c6491aa50d31f8ae9d3bb2c9f0d2454f90fd425695b4750307c90e566f528b92b43f2842d4da6283161a8ca22d11f97a18a82b444297af9,
  0x57e444c9538bf3b8fc334f9848de13d3a568f91a45ecac91a57031dd325732e225130a243be5016299a415330bd4cccd3790ef9406064cd0319a3f07c9e15d92,
  0x70982cb5b99d3d8f17b2f1b812af4a521b1c5f24642a9c454f954888a1503528a7c0d4e8731699a6e3248a94aa5cb468a6349978cd16a37a74ad1051c5a27ea9,
  0xd13f45ac8d3314a296b699d3c568f94c94a4325e26680af47714b0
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
      (br 85
       (br 149
        (chk 9 5 2 2 5 15 (p512 [
  0xcbe6d66484e5a6c93e54e1d4cd27a96a3afd5a9055acd30d382a9cb517b7cd06b63251928298a3286be6664c52d1155f932455394e87310d155492d99be69f1f,
  0x42b24bd39a52a97c88ac2d513152555c9aa82abca56b2d65c9294b51564c148a8b4d9557668a126552a4886b3464aa65af95f8a94d49a85fc6593057fd3c7e88,
  0x4297aa71627ea3290ad71e263194249bad6a5b35fe9f10d858a1124f61ee5a232a0a148aa1ac9122a8a82bd0b2da5423b90d46592284915057a9d17a2664d1e4,
  0x4e935505234159a4c49aad7577e89b2424ca676725ab9cdc66d5f3e20523103131c491ae444d8a5c83ca2757669fb3715791ddc52469952bd2e5f24dd9b250fd,
  0xefd6497b2b623ad7374cd4b10d7eb2464ca5535fa9a8a548d532966858992cd2a47e94166931b3931a89490c25cb26324664a152fd90dec5496a2da6e8eff0e6,
  0xaa273d1034b4e86498a44bf4f91f3515486b2a44e90ac52e41b4fd84a0acd92e3c2e66284aa223331a08a9a690929aa4c64b294d2ce822767a14e7b1ceee2a66,
  0x2505466624c498d1e82fd0de4dcf90f95ea5b412d95b51c86a0f2d28373bd84259a5b17a669cd361379699afd9986fabe7c8a9266289b399234350a3350b5ec4,
  0x28f355050b115b3aae48d41668bd54be49490b90a2b050c5325133789ba3933b39575
        ]) (by decide +kernel))
        (br 79
         (chk 9 4 2 2 6 18 (p512 [
  0x34c766cc44aa260223e48be4bd0b193df21130d484baa95c921425af2aeb6891b34f22232d466d77f10d268f25c898a02a921c7e0e48ca498a3360f013f56b33,
  0x86c7cdebd7c9090d38897a17b11263418f93147e5af96693515f92835af4ad31cc588be4ff918cd6047909d6299a13ac533463932371e63af921a63b025f9fa4,
  0xad0fd7c90d484baa922a59a42b55cc7c2666227450a22d58eea910a3b9f46161a7e911928fd276335f151c2a32a093b1f1524292561d39af8718f892a336b5f4,
  0x2ae7eb35a69086f20210a8d34e8243532cd4890d3144646dab8389cd7b10d7a3159a90be44b58a669259bbf55244d0d29afd1325490d80b35215a8fd1229921a,
  0x24396a335662de5ad2cf65b899252e78b1017ca4a9a97f63d73c5b351331647372f6b586b5746d88a4a80905a082ae7ec54992b23e9fb397cb14bd2c53a222fd,
  0xf28083746df5613fcb627d2e27231f22cc5ebe47cc464a1fb254748ea22434f996b36622f6321fb31224bd4d4435014b566cd7f85496ac523207b1c4c59a6192,
  0x95019687929e7a2349292d2cd414c4f22235134e0a4753d27298c254180d245697283a02f91313e507c0cd59a4954b14e5a93596e2d8a1f280b148d06129863d,
  0x87216969ac308a60fa0c292fd282bd4b58a4f0f9584b9af9fe315864b5351f29d246122d2c5212cd9292d4d56a5b24aae9254071e496824
         ]) (by decide +kernel))
         (br 143
          (chk 8 4 2 2 5 14 (p512 [
  0xe66692cb4869924ce5a9926659d059a4859721a794a42f59a90c14a6a62fd6990d4cd1309ae8cbdd0666a6a730117babc144ceaea6bf49993d5354164c853a77,
  0xc94166a0bcfd7cb344d99a4995b1f4a72d4564949d2d44dcf4b2cd6c62d486bd33acc2f66d2958a4a4b30cf3325b217c8a4a9ac529aa4b25fa4cc4c64b0520a3,
  0x53d6d06274f629e5499a87098cd1ec299522c491a6e5366a1c4ea9ec621ca713756cada9ecd4394f632187d13cc92d8fd27a1d6caa0ad4f90fd5aa9e928fd828,
  0x48e675109db589d9999a69a5a91cf42149118a1bed63caa4456b6b5a669d7cd049aa1a968a9414cd4b454a66b19e417a2999a658c25c89ca937dadf34f19a29e,
  0x96a63054cd1948c99be491a62b18f93f45a94f579a8bd3e4cd
          ]) (by decide +kernel))
          (br 59
           (chk 8 4 2 2 4 12 (p512 [
  0xda3c4c9a879274a562898c244b6b72528292d9d577c919264f93160a65ca523aaed9c4c97a62b25fe4b53d4cc54afc549fe3c94a575334248489ebf7cb14df23,
  0x24a5a02cd7f9194a483a0231c8596f479b28269925485196392d467475f7cccc7e895234669929d19a67af8fd14acd2f5fe31ca0bf492a527f87b3fe824c6bec,
  0x8926252a74b6bf20e23a66cb60228261c04ad912d31678ea8243521ad96ebe14d67202c748433662ad8cd30c8d80a94389fa62952895f896a945ebf45e98a7eb,
  0x11912d7ea3290888c95214658e254
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0x287b89a3309296a3a6f25113a08f9928cd4295764e23af2ce55ef77f26e2f53126ecd82bfe4621ab5a526d088a433156ece4c5777fbf42964a9485bcdbe6664f,
  0x250855497a2a4564d9bca6a62677e841b347e90d66a1cbd59bfe6e51d4b42c3684b4b5697e9f26f26e7b0c91ee96324549934726e9299b672cc56ff898f919a6,
  0x830e24dac61847b649623347b5e99e4621d930c921ef72344c5b7facc32490af484c447e9091bd8eb7cb5195f81bd8e5b2b64324a5ea12466df4b53c33a422a5,
  0xc838cafe0246444af4cd55df333107232379967fc04a8929b4abef999d3c20e26127372197a1f32542537203471ecb618f132386697b4b10c52c6e3dc4cce15c,
  0x29ab34c918a439061f192668cd9aa42335395e8cd32464c150a612128d7fc8c9190748c91cd57e7f8c324ccb504cd25a29912ff0531ac309bc7e419263146f24,
  0x1415013246499a7b1223992a3d8399854214762da65a1cc7b4687962d3788c2444d37ad91d4d57bd7d049a9374a511223494d59a152bd4d537505f3255f94915,
  0x1c4ca0a4b071fa649314e4fd326d2469414c48099649da464a1e8eff57c4c8bd4d59a19b3517aa4c94b495b2d7c83c94a2ae79295f2c52127c9093e552cd8e91,
  0x49bf4334c9309bc23262a4a6137cdc202b79f34b2b86156c30ab62596d93379370c93e4de5bf2f4b4
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 83
        (br 145
         (chk 8 4 2 1 5 13 (p512 [
  0x4ae52913e3dbfcd74b1052a44fb4df220a152f96297a4f408569630523269b14bd3985aa0a3d92b39b45fe1fe8d212b51376097a68a02a54e88fa94b13e6529b,
  0xac52a4d34fa0701292948bd4f5821fe614f59217a81b1d5718a648a140cbd30da494cf48d808731035a982ff25729849094053b2f4963450310913e97c15a26,
  0xc7bd85aa630931ec63fcc72149d3992f4a4ff32e234ce9d08190ad121ad45255727e0ac7958315fe40c8531da2430c158ebe8fbe6767b23e3fcc13d9063588a9,
  0x59c3989e31a0c4e8ceb313e339574bda639cac5a9920ceb9315f33b23e9dabe599331cc8fa673b4192c16a43274
         ]) (by decide +kernel))
         (br 65
          (chk 8 5 2 2 5 14 (p512 [
  0x3379ec434815dc6f4f8529ff033384dca934d8a9f398d3274b513e9785ed2152b04434dac57c86296b1f7e93423232b14b52325496b0d4f93a21b7b25a149e9b,
  0x5b1b71e9f1fa50cbce70b27a8f8c63fe0647c860a6818dc628d1182fd5a94216a9ecdcff8c90d3e214b53fc025cbda22b42926c720a92a520e24319c8d9da170,
  0xceda2b5127194f9ac04ec3456534f83589c2944f0356c4de1a5ca0622255e0737c790335a7c52525317212764b1ada262d377ccbc9e5ec6f3384f18a55da252d,
  0x4f126218438f8c681869b0ca50c69dc7c9e2cd034ec82a4c218fdfe56c4983e61b1c4ee063e491234a54293c1ff3b8198e4337831b0441276d114b7e8ba20852,
  0xc918c3f02961b2f68a22
          ]) (by decide +kernel))
          (br 165
           (chk 8 5 2 2 4 14 (p512 [
  0x58c91c519284c2258c9254bd21a7fa7c62993035a90c85a56314ad308961844b09225b258e414c927d034e9ccde31c5a863ad4965094f3fe7a16ac746b448e7b,
  0x857eb2dff2b1573258e2f87e9e53e6569e304732d5fe4bcb787f0324c4edfeaf8251048d1f8bd258ac62c5ea934397a160f2d13fc60a4e5650d2b20aff8199c9,
  0x294bd639bc9797cd61ae764b0a0da48d7e849b1ed3358963443f4ce304be930fd4154a31cde344be132d1428649a2935e9acb4b2e5e1bd8f4f85f0e6324498dc,
  0x26e3f527052d53e6b0d61926b97996226afa7c3e05f13cd72f23acc3f46b4f8afccc81c2e9e324cb7f80d9bc9f13e6b32e5e730d118e939797a0dcb34dc6893c,
  0x63cbd4f06c4c9229e91a43b2c378d78a66f50e164fa069314faf93b325337f8c93449ba66ff819374cc9e46462e1ad13142f58649bf44152665a6b01978c7
           ]) (by decide +kernel))
           (br 57
            (chk 8 6 3 3 4 15 (p512 [
  0x50d37c9920daf93f4c74a93744b2ca7b0e69c2c9630d2912b9bc14c918a6495a6121662885a64c924c8930b1c85136858cdcadfa36a7464a6e2f4c96392cf66f,
  0xdd5f12f64b4e7a264bd274658534fb4d3613e68a9e7eb04619a24f984c9e1c55d3e24ccb97b4c6193e1fb3797a84276d29e8a90acc797836c98588524c1b5c88,
  0xd310e0c6d3325f32f2792b23e81b4cc757cbe4718a26efd315824887ccbda64ac7e89e81b050534c3e3f4245924ca3ac512b3c90244af463a06ad3090d20a7ec,
  0x2feb586e1627a1b09360a6e560dc62a6c7e825a7af96593c254d60c5abbe53e658c65f978a4be4c9a792b0966193cad8a8b061a9f8fb4c26c7b2561f57cc77f8,
  0xff3196267404930be4fb1c5ea743f565254c57f9225498e27b245e86b256ff13d1f608be30c5f648874ad0b27d421f15b
            ]) (by decide +kernel))
            (br 61
             (chk 7 4 2 2 5 11 (p512 [
  0xb2b6a1826b19975f338713142a94ab518a908927e99256d2b40d6b3d22a4dd1f9592c208f23593e1ac7231c9f214b5628c11ac852d4aa13264b1cb538984866f,
  0x8cb30be8fcf495ad4158bec7103206c17f90e6e470bdada8621526469862072b58d8b42c93098b1cbc9e93a63c0c275f27f8c1424f981cac688c9638c79596b9,
  0x9318cb3167631ff032c664842ad53ea7b1c5a9050572f638c131c861
             ]) (by decide +kernel))
             (br 77
              (chk 7 5 2 2 5 13 (p512 [
  0x8e5f3716a5e91a2a482b04bd7c83cb4ca92d4bd689be1a47d2f0817cc14b516a448d340b465247c8f9bc6589ba0b033787ca0a6f4de3ea50b51f28d37af53a4f,
  0x749613a68c14d381899ad4912a45291a493199c4f91a8281f6bac11f2c52a5fa245211fa35b4c8d2a50212d2f25e871a6b78159a69f40e3ea78058d65ea7c4b1,
  0x9340e1a4e89f40c3e6f0a5959ac2666587caf4cbc98ac5337aee64cc9a
              ]) (by decide +kernel))
              (br 37
               (chk 7 4 2 1 4 13 (p512 [
  0xf3184a8c2cb1acc3082358814a9f485032b2cc331a248631c97a3e99b4c65843b99a6c311f4bd9663279bc0072f07e5625eb5279662b6b3049cae5ed31bc8687,
  0x98b7a9e99b4e5e4f1662ce5e5f316598c60c9344ce31afe3248ec708618da337978978c6d32fa4c0a75f4bd9632e169d8428a6d39581528d2548919c56cb1a71,
  0x632cc196c769a672f2565
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 18 (p512 [
  0xb2e618e8fd3d2f699666ba08219ac3f46b219a2ff1a61827c90ad3195abaccd634d972f0de218ff18a43425963e50b32cb3818609927fa4e663444f69d3e6f2b,
  0xbc8f83e7fa1d9666d73206649335245ac17162948d638c917c8ec663e29e9397b4c97accd612f2fb4c949fa1fefd649bc8f83e7fa1c5ed2624e9ec393eb39670,
  0xbd8b5238bd4a4ce435a7016586b1a669ee65466f2f12635a5f4f85cec648c59be5e4f96623e318cea7b4cff0bd3e5824359219233bfcd3318d318e7fda48d299,
  0x66f32d8e2f8379ad3e9397c2c207931a232b258e59c6099226289308f93067a18e69be51a631677c889b05fa1832f3f4ff63a4c414f934cc687266c798e829ac,
  0xa10360be469bf50208eb3204a64f43b2c1ac93126d10d6b5a87251271d9b835c0cd3c79194dc9350e9e32d8b21d3719c55d865e9965993e6b0649ac5313750c5,
  0xc132a049b9fed5a14d6612068f92f4155f8696740e5212ac9232bd5a91f40d3369cf43598a314d3324158c70e9a6673193750c639ae068d379030629e4912d4c,
  0xc6b34bc609665f142ff499330c797c5464a0a69ce4254917c9fa4f07a27a062a44f40d021f05ea0b2f7c8bd224fd3144992244bfc48c343c92a27a04c624c0e8,
  0x47c63c14978d12958eb3b4c97a0ab323e828ff1f2475991147da7371a610581966c91f87ecddfe4ccd32f8c93e5ab07ed34ce5e2
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 77
         (br 57
          (chk 9 6 3 3 5 17 (p512 [
  0x6b444fbf44f8498fac11eda2d34684f14269b142a51934d023e84a984934cd829f0f95486a6084ab067a3452130af4cf1374a47d48df24dd423452969a34dead,
  0xe4c11825b183239b90d1ed05085485823db4449a628abf5a61ed0d0c2c13c84f8ae83c7c4fc8c304cd38a847f9e4ee19a9f1ed9e415230ee7d1334f9fe3ba528,
  0xc9ace404ab8da909549a92a81ad8812550331f0d3f6563150d98ad6d39b8bd65c630bd608f658952d11fa11ad15e962304852f5532b0b1234d3285836b7fa7c3,
  0x871304c57ca02428c133d317e9a22142a98af92043458a85cc43458a5ec8d421f260ccc6d142cd18a5fbf506a91257c9a2304cd2550616cf22d288c8c6d50ac4,
  0xc34d8a5fa0d52345210c15fccd0b1a68ccbcd58ef2b5887e9350127a829fa6124c40531848f23db343e47b5f91a4c8d19194228426a030511a6133c6b60af440,
  0x2a469d182cd2a59e1c4628fd5eaa4cf09195d6b68ac5fe20c6892a66ac41b279dc505a6215a24c8bf3589aa3f5b42cabcae0a10248a5ec53348890199a4a95af,
  0xf18a32ca7a6a1753a489231c57f3718268bfc7f97e21a6f3fc26a4238afcc2a95e891c7cff18a43447314c1a3896c25050f70d68afd632b1fa818a9319824348,
  0xff0ceb126e978aea9658a906695d7e284df331335fc1ed663028af46f13237b4c83b388d19e31905388f620f6740df2bf1fe344d3414cd88857244634699d624,
  0x17a3ca52469bcff04a5374cd62bf2b8d30a991a66bd37e2d0b0bf3066e839370471bd7aa12c71e868
          ]) (by decide +kernel))
          (br 39
           (br 65
            (chk 8 5 2 2 5 15 (p512 [
  0x51e6223b90d1dc9f222d18492f27c26f0d1f49d13a869b58b19056bf7caa44e9821330d5a9a2294cd3449984b1bef6438ad522a4ee47d4d4547c902a92953efd,
  0x24818ee90c3417f0d5896b2516a589f3194e88693a67ac4ae274cd09d1160688a95022744eac49110d52a122962242ad5fe2d47916a570a55a90aff2053ed108,
  0x478690291ac48f9572461a2654a5ac144a4da4c469982c51f4f243482b35226043bb353a13261b04890c36099a9d1828552be442d7719a85d1d7e3b8a53799e4,
  0x10d1
            ]) (by decide +kernel))
            (br 64
             (chk 8 4 2 2 4 18 (p512 [
  0x30eeb12f49f668849f3330e24f9b5a6304c3455050eeb14ea349b97a4c8bd1dc7d265a6122c146869a0a274cd1b5f26f15a8752836a12c12146090aa54f952fd,
  0x3b69368c5424bd0e27ca74358ee7fa166646642d309f18251829525f85126e52a4a4aafc54962d318a679865fa75f2144d319a4eac5a27917e416761b4917c86,
  0x465219bbe50d5286d0d290be552334bd2c5224149f2a50a08ccf30cbd0de6190a3e5526b2c53abf20a658adc349d10e7132ccd11947511434c3a8949ae9528a9,
  0x8e4cb0433cbd475824eab456a7c344
             ]) (by decide +kernel))
             (br 127
              (chk 8 5 2 2 4 16 (p512 [
  0x4d115caf2633cc52d48fc549b8b38fa566113e2d5879b94397a56d11095a982912d8d34156f455410ad6996ad12a67627d412d46992b274d39ba825ab1666fd,
  0x716a5f9624657a4e451468c3112bd1dc8584a7496860cd63e1a31f4bc59d25389962b378b4a82a3ded6b69a6e47d7b59caba1c7718d4706f978b363cd39bd6c3,
  0x5692a5ac0cf29c86d18a44ad5214285ead4994885a934379c5524910a5e92a489372f66a2d67a214913051a16a2d46f22a5e4d089699c416c7b5a8da48a361a5,
  0x24a4a9b5490da2256a3c923030da35a928505aaa52516c54a4444a14829e49b0d17e59a1a33a6a2ae8cc0c8910e44c35095a858ad521424
              ]) (by decide +kernel))
              (chk 9 5 3 3 6 18 (p512 [
  0xaa95fa40c911a262c946f14b3317e3b89197f255896b0924a495377c98b052524a5399d9091653134d414e4849e64a42452da5337cc348a85fcd56652bf51a9d,
  0x43a94c37c95ad31865291305378a9162122778297ecd15a58b44f22fc870df095a82f552bf1dccf23e5e8ee6f23e454b35e99e7b25e67a1c455823c889215525,
  0x668ee1ee062da445895a134851c61a26e38b04cad30c186a469498d1a570d2295124284b1a4d618242a947c9a261a1c7769890a950d424295f284a245e83ea4a,
  0xa3931a249d84db1a527b19a0e45d0cd31a561a38a157e2c4bd43486932589f49d9ec86a1424ad186a6f1f08921e1a9f0449bc872c61a94cbda62542da52b5182,
  0x588726bf4c73762994304c57e87d1866f096588c32da1e1a47c6f212b130e523f4cd0914c8bb0d0cd929942c65286865262a39bc949ac46163292a4cf2f50d21,
  0x50d6850d61f26fc5a24335827c899be5053e8bf19d0a0de33b051b375e86f1e48d2d434cb543922cb1824287d4f8912a44d379961bd2f3384284d2da7d0e2a43,
  0x96268d33b9848aa248faa5fa1f492a34b50ce3b86c29438a62b1438d33b8a9244de6106f3b90a34cb5439343e94a2551a6b11a5285d1c4858691d4ce6289668b,
  0x52c14bf1a35134d62174609c495448b12946589a6f1dd8a7907d1b4c244836a2ac1214917ca349d99656a429b8d34461a8a852a126d246f609a4a8958a9ac4ad,
  0x2624d5486f36a243d9a62d50e3b8a50e45d0cd31a557e12abf44a141849937962013a39ec6f5f840d9a614f60a0f6bf888ee910d127b054f8ee1bd7e182bf678,
  0x3049a659b434cbf5493e368a9678bf1ecc27d1a23445b304fd3097b05b30a7da6264cf37a1c21da6771821a26f21cc2
              ]) (by decide +kernel))
             )
            )
           )
           (br 51
            (chk 8 5 2 2 5 15 (p512 [
  0x2b04b648c54c7c9ad3e662a498c242675d30b0484a0a5cc2610b09414b605709c9a66d1958c511a508f24292305818bd1522c4a924b4452952fd16249a74eeff,
  0x6a2a4a1669a23456261ca44ded694898b04cd598cd819957e34468af4629294c9265eaa42d4688b699a07374e9294ccacde571524ed7e4ed1f2a4923146194a6,
  0x24a68a94de20cbf99c7c2f5f2669334250168a3606137688cd19b7740c3e469448fb5f25afd663ba745a932919234ea6e5e842af441ac42c4f96899a752568d1,
  0x5f0f666ca43e666226523150533466ca6066f1261a5123d8ae9526f9b89bbe4a93454a2fd6257c55d21af92d7717a988834154a1ecd112491308c3414966f17e,
  0x4b30c618b5be567
            ]) (by decide +kernel))
            (br 45
             (chk 9 5 2 2 5 16 (p512 [
  0x35fe9f1221dcc29493a66ab5230bd2b4773050133542cf2b937206509a27114c67a0aad1863e505424a11f2d15697e299e4818c20b89f299b41dd0356a45026f,
  0xc29ca845e94a490911e53ed30ee8182fda30d4150152a7427d8a2329f4ac68c8cc250606b57f8c34ac2e8ee5a98266a061dd86a102eaf52236836a3ac12d45aa,
  0x62a7d6a15b5b0755a8ee5689c534889ca2aa106150af49ba945a84e9193b8092a14b2326e4a8bd1b44e91cf48d2e8e242d5b0314a56846a943e774e8a51e4bf0,
  0x91948d1a4195d9e1942b85720da234d028524a8c9a67916658a453e2149d8f250b44fd2024ed235eb4c688b143a0217a67b44c52ba75fe770a56097e0fa46af4,
  0x450bf4609a6214ad0f8ae8114a36849204f2182b5428ba56c353e095405a27e8fa58b0481a5623284b44fd4fad5fe870a1234ae529a358d0b4ac4ec8c3899a80,
  0x34095b4ecb586885272d13f5fe0a618c8d32b04851b8271a26330c4356a9f13a50b3cae23a0c82b1e2b47d3443453a66a8426a365615a52be4b51826290b0141,
  0x1214d26618711b9946090a2156a2f4ad698b517ad34695c5fa0a2b59a2568ca0ab32c5268186879314d117e2711a570bf2b98c930aeb534dfe9f10a66a060f50,
  0xd63e4712f48530ccd3188d2849ba5e91b049d6795c9ca06335264287ca036b0c2fd2b87eb046e284b12b48ca0ac134c7e9094959a6b408245a22989cb518c609,
  0xb10c2689e4248ca7d0f2811038fa161825ab45fe5d14c529664a90b47ede2f4c533dfe851424e909494d15890a344690715eacc
             ]) (by decide +kernel))
             (chk 8 7 4 4 5 15 (p512 [
  0x68f60c14846d15d7cae9f86933162c526a829fa47cd6c103595c4768c8c5e9213f421582919b4589ecae63c3d982b5b448e2b7f856962c13343356261c7e5277,
  0xb560a648c9f23451a53c349f2d147f16a53794f102994384f4461c45656c3e6f2542ba1d3e48c438a69f9bcac5e8de26a4eb044a8608dd7a344bd569bc335525,
  0x3f465204309fa379b9fe831024cc37a673b2bf6b86815a02c17fa4c4cc6d3f4463f45a9f2469630d15a1cae9f24a869294344e91558a4cae344fd1a2569530d0,
  0x2129195c6b0fbfc4cf160f93d2c91a2f47b40cca408911130d2043f404a49196768513a0c4ee6e7b0cd24a1ca619b5f2b72f40c15c7c1188d22456ff1f21b9fa,
  0x12315f06e839d95f9195c2756a488d14044b20b3d21a80a36ae4a646a38d12945fa9e234cd52c345a892c8d4b299d9bc8723e918bf21c5744676
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 79
          (br 61
           (br 57
            (chk 8 5 2 2 4 14 (p512 [
  0x6588c1182ff245420fc3050d9e98e951fa851ff432d23098d7f2b0815698f0b13e94c9e95a5fca72f6989894c6092b26295bf55a4c5625b508c54645534cdf0b,
  0x746147c68a1a8fab5a66f10a96b5ec78d1335fe344ff4e8ad15a3e9426197a061850d2760e264d115a5e9fe614f4b7c0e6e4dd9f4b18a638f2388794f5435e8c,
  0x688951f57a1e55a19a3c9324eaf4c117b4c8493160a0220ad1668ad485fea123e63a0e18484cdcffd1afc9690a2fd7a4dd422
            ]) (by decide +kernel))
            (br 99
             (chk 8 5 3 3 5 15 (p512 [
  0x4be5211264c5693f64291b44a09a24196b079d98410cb53f6863452d47435cc5432424dd4396a2b2520ac79f3079dc4424c98cb5a22fc1f8b635a4c5e94cc32b,
  0x845a99a7d2243f4a6ada48a1a0e831aca1c2e0648c2bef9336465f0b50df027e8c18594c9b9126b0cd3f57f435e85297aa1cbd070de358a70b498929234c57e4,
  0x2054115a4893ad117a2f6165319a4b5a2334d148ad42f4ad315f268a649b915a18419a72faddfc83a5e9b91541f2a405070dfabadafe14e164dd074
             ]) (by decide +kernel))
             (br 64
              (chk 8 5 3 3 6 15 (p512 [
  0xfa07053e4358a6429bc8f93a81a0d8a2d4b116ad11623c906f92a8c113ad1444e2111689f29097c5296a68a0c3e94da61c4531e49d90a6f34c344b652a0dfa4f,
  0xb12193b47cb6ff05ab046e424d14ed832b6c18dcb62765b2f8cd40c7f374192f16a3784e1fcec869626095a9b90c8a866ced3a1f9823729b4c5a94a8c9196888,
  0x40d6a36868ad450a152b7e8d1445222d4a54eb166e09d2158a38b4444b341856a59bf5fe5b1fe3466e1f8ee404cd454489dc6e218d18b1294863453a2762c4e8,
  0x2a9bc3055b4f63e4762644c92acf4b56f2e19f2556d134be16464612069db3d3a504a490a38a7230b443456a50a0acd088b3c9d5aa32294aa38bf44652b2874b,
  0x52c5a99a40e176f19340d6a0dac558cdc58bfc5a93762c8c2066b5a9190da488b542cdc41a02ff628b5
              ]) (by decide +kernel))
              (br 127
               (chk 8 5 3 3 4 13 (p512 [
  0xd1a2909853d4256b2b0d33f59a13182c8c7ec4da22844f491196ae5093a49b463220a84b444c94a8ebf5822fc8319a5297e5b276d33b90d284a527ab4ad6034b,
  0xd52130442996224049896d433708920aa15f93a242c113311569250856993ad1069d5e1a90a87015886d1fa66a656b3b15a3049d3c8fd212cd5f8fd33542344c,
  0x2ae50b4c389a79b18218b0144c5699a60d250a404668b53796d43231324155148d3968c7c848e242466ce66a3572317ec1a4d0c6293591a423163e4
               ]) (by decide +kernel))
               (chk 9 7 4 4 6 16 (p512 [
  0xc537e4e6e65218d111f8290547c8f9123732ced4b23a4971e4e44b5a35b8fa961a234c051991a74344a614a83334ad1b91947c9cc8d3a0831f8dda324cdda78b,
  0xda56c38de3445eb069618a68ad45ac8c5ee328f96a830a6419a2669bd3a14ab50c2c106e858b55350b37e4c405195a913465822fc859bf2650c9181ec3a1616a,
  0xc688fc364323ec1a76374182250b3b299949da4242c8314df2215397e8bd2c48fd6e029d1424189d2984eda41553141c644265f1d3091d40d935be7b4b69cdca,
  0xa0c15a612160a5abf44f4cf1e60a16a8368855668d118b05182837e93d3a4ed5b58c418a64495452ab731089668a52f67217ed12d4434283c94b311a23f13160,
  0xd5a85a9fb0936b14cf8994058a819094044850a9cc443e4411543742b3cfd14a61609092564185e1b9e4c115a98a0a2aa14509b59a43328669bc62ad46898a66,
  0x9425a25e84c9545ab1485a565abf59a2947e94a318e2792125a9b45ac6582344f91826b4c4a48b562b352221442c242a92b414a17eb342c51dae95a36ad4608a,
  0x956a14a55212449630541881d0cada973d1094aad4de10e4aad47e99a83068ad506299bc9e4752547d0124a8f8bc5fe5e81a3e8309cc7e765fc9e5369a748091,
  0xb59d8b5ad83cad290b460a2c49524c8756860a0a832fc1073b52d0a3694c222851f4a62f10a4f569609bc862d481a0d4b0c129460c15064496c6e650e221c952,
  0x3445a8b58093240d13669414752160899335135fcec1c55f13982b4c5ab16b656e172f25e20cbf1824f35d2c344
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 157
            (chk 9 6 3 3 6 16 (p512 [
  0x5ca1ac17e99a6541c2ea1ad15a90cd622697b447e886b44f93f4c246a143e46d4564a899742d5a27e9c4828bf5a95241434972b52e8f93f468a0f05389ad8e83,
  0xf22d461628c53f460a0252a1ab548c3fd0a2d4f305689c4b604d4c96ac113260b443c8bf4051f40d6a234c24146d111485035cad4ba11127a723cb44613896c0,
  0x414ff428c55244b48d68a6afd414bab50b516b33af99e274b52e8b55cd2f44d0a52468ac4890dab91129db792110a2d53ad110a66c966e17e852d5fe53202309,
  0x4574280f994e20fd0fc35034e8b51fb254766ed30d89d17e58b345c97f330b1868bf7f869b34fd3c8f94850124260b4d234eb448690d688c52fcd1808689830d,
  0x11ff2b68b1e0a932aeb9ace414d32e64a434b909ecf13386a0a5c99ebf0f87ea653541433da325b78d113a5cc947ec766e2d503132b916a81cdc978a92c47e99,
  0xf0cd488f91a2715f94cb6494b9068c96162076f63be501358770861fb4c494389fa9d10ca6053afa92d14945ea74be5b0b9494d1139ac485f27e98b4ae4a4851,
  0xb8b112ab52aeb7a5e5f1dc6096a534396c1dda60de154a92bb4c5ca84537c9731dc5ca848d14dfa15a319a6f940444df2509a62564eb4495c966e1c48510dfe5,
  0x2f10d4e4b7be6b69597c4496a5f95a530575beb6b987914d6b013795721a34523adae75f13348d255ea3e20ad114d7331f1f58bfcb9ace57c68ac4ad869fe573,
  0x5e9623c8a12556a2c47918e2b9626117842bfcc75f8ff13cb7d6c2f2fee60c25a97f0d958911021f0d1b983e2b9ff3d0897c95a345418290d296564aee6
            ]) (by decide +kernel))
            (br 149
             (chk 9 6 3 3 5 15 (p512 [
  0x66afaf2ae2124e6cf0d39863102318dc68dcc84ab685a46b9a3ba39be3c84a1ab4969ab9739b8c7524a11a3cdd5c8eaaeb9cdca24dd272f1fa3f4d186c7cb6d3,
  0x733e88533ca6b464acd19a3ea4a41cb1295a2c782a4c17aabbe505ad8adcd46f33e4f7361bc7837d9c4deceb9e3d2f499515cc8698f572e6d3cdc8c94d5252d4,
  0x9731d20466a95fa1cdf2a11829698e3f5151a299be45d5a2848f945492bf5095ca74c78ca34b62825b26e475fa10c5b68907424fd47682c12ae85a2a55d0d688,
  0x15c739b8d131c6f1a21f8b90bd228fce6bf3590d1a2204d150582f93348c8f94256b9bc2ca0a6e474a560873215154e8d18fbf43fdfa0acd6c7063668c145460,
  0xdc235823885fbfc57688cd2540f9288d254815a85caf52f17f5719b253b90d4bc4c49e345124253130bfc570fd60cdcc65b18e31c6f18f191dd7e39a5a3e4d1,
  0xa7371353fd82689038f87fafd3714c866b
             ]) (by decide +kernel))
             (br 53
              (chk 9 5 2 2 4 14 (p512 [
  0x1da2344e25b0a561c9bcccb69316a838ff41e66404cd9bc0e961cc13ad15296c7e9f239c44a5a4cb992566c0c608c56898b52d7e344445faa51b5075acce1683,
  0x4e266bf0fc8d2f96c829ce1693043548f239831da2712d850666829feb94350744c99a1a5aa429a87cafc8954cde220ad331f22951a31b363e19a5490cc71c43,
  0x6897a81ae53a304d1398d12269bbf58e464ff1fa3463292ccd075f8531cc68dcc4652584cdd07829071a2305939b94abf14b9bc141bdf25f8cd18256cdc9bc14,
  0x8f8c12961f9794b9197312d9b8c15fd2c5ad6c86344668cd3fe0a5f6468d02f5a98697a0625e66a0691a34bf0f9234bcae3f4cd16a7e83e6f4b2dacc7c8d1304,
  0x8d18f8890fa44cb5030737ccdc68c7d3abf20a8593133ca521b0b13a8fafc8fa1a88a1663c15a22fc5c8b70162a3481a223154b2f5fab508194b0b1834b9b993,
  0x11f4dc9bb1c9d1123049d3c8c1314fd42d3747d226f0a5bfc732058a1ccbd9b
              ]) (by decide +kernel))
              (br 133
               (chk 9 5 3 3 4 16 (p512 [
  0x86265f1a27ea2a474551a2999c4ea2b5494086d1c481508b928489214de232449425697d1a5301a271138be81a75724348693ad31c56206586a750552a0cb693,
  0x4434df27edfe664cc33572609bc83106d39791d4645057e829530d0a6c9886c7046d31ce6e06d5244e2b42b44f37898e4d31a219b2519a928866fa19434dc8d2,
  0x1bd724e8ac90a5e4dd0d7ea864150d20442bf4cd1359ba3311678a140c608728aa1440a065ca2a5d218da2221e90ad13354a5b5aa0c18f675f8f90c768c96de3,
  0xae41858219a42b1495889370d19b90d34972c5254669029d2eac43f58209ec365a9d68a94b64646d2945c9021f8a9214ae305372e4de431a288a3a2127ec44a5,
  0x51ccfd297314761a2331140ca15cccc848b916636c36ae25a69c949ac75fa3f47340d3a2ce66931475525fc446f29a7e9f2a599cdc5614217e8cc4484c0d824e,
  0x4e12619b4508d32fe223784290d4b339b93140d39335250e27eaa48186d3f4e69d13a62982399721dcadc366a3f450ae55137886982851dca12e54b2f20614a8,
  0xfa4c55a2f4cd3e8344a94f64af94c6b60a76bc5cdda67325e1b57241482a745c94258cbce6274b1699031fa52e628ec346897eb9998431cc698e64ebf4668733,
  0x9d2447ca1a469fac110a81b1462ad4668cd42a66d32d9bc3049da19434bca1e1cb64cd2f379253143ca6b0509d33ca6274a92f64a28622d19b93d2b45324a989,
  0x5ccdc1a6d13366e530fd50a0a1f2829fac12755a61d6a68c892847e9124acdd336996c55c2b699722fd667709e3465e9b8852948911a
               ]) (by decide +kernel))
               (chk 8 7 4 4 5 15 (p512 [
  0xe6e6c32b661c74b09a3250c31a29d31e33439b91931c68cd442c345eb0cb35acbc5c8ae40c3e54281ae4628e2345f282b1c4d6ae979772984eb44cd15bfd0723,
  0xc23e66ecf26a81a1ab54188c8b2c66cf5f33d264ddff3313530cb3828a4bf4f918246af4a4c14849ff2da18c309d5247c94ac768886b44bda0c651db9859b445,
  0x1231c1a25f5fa74de11a6697a9d31e4a930d14996a43935a190616ac511d15a0c344862fa4dfe315092d6062e40f50e4b371a27ca1a466862ae5090d96d7c59e,
  0x871727725a295fa9a8b925aa58c8c73354229519284e210a60b145525a715aa0c6096a1b81f3bacc30d6f3e4b38c9574b4bd5aa343f6324365a1f2bf234b9436,
  0x38a5a42a74b51f2
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 67
           (chk 9 5 2 2 5 17 (p512 [
  0x59632cbe588369070534cd11fcbe161cc19d6634e6629cbc7c859886c38e61f11d9241b3c9b8866997c962942953a6f3fc589fe5320c08e52b065631b3cb693,
  0xb4334f99591c649a677398770d120d5259933276325013f4451fcbd4ac7052acd3b4ae5e2b88332cbe17dfe6719a54b3c206cf649ccd62941c47752972358ad3,
  0x6199d0631d8715b7f8266967fac72f638ce7b19ed19ae46b312b379fe12a9d0be7fac4a50f8fd086d2dfe9b8decd6382759e58c2458c95333389d0cd1fac438a,
  0xe4c41d6a3bd2ca90265972f278bec71428889e3370e52cd643187858b50cb42d6aa50cd85a549e63c0c40e3e26e6531cf64bccf358cf858c721703d18692a4a1,
  0x6d586b42ca132e961974b0a565d8ca5a56430a6c705bf66e4952d14c65c7c1732f64996509053342fad442e9e4b256639b87cce28ea7c2c6099a4912f85ae465,
  0x191f40d4b2968f90cc70cb97d3c961f0f6344a93e4c1a599a16a66b2ec633c52d926b216a592c8621a8587f4b58c29b2d8e0b0d6649421ad0b18ecb158639aec,
  0x59960fd4f33cd62c631a86cb0f74b0be14ab915e963345f256c93590c8e124891fea595253196630be2b6c93590c979422f8c3b2497b1cd66592f25665b24d13,
  0xa69b98e5089541d2f65ad64bc8533c993598c9b8c9344d63e5963454767c0c3d88281789eb531d6f1e10566cb6465f2cb81c7cab8da2a54f19ec388d31e16852,
  0x15b64cbccf549dc65a9e9792f32d132988629f3344c6590b32c3e496df2f2d90d3450534ca93b83447e9a34b494b72f63834d8b4e93c298ee34c7ec744cf77b1,
  0x688d10fc832d8c91929ac150d42915345251a34b42e5b2f17cb9a0e898fd43513c78284b635cbd8e69933
           ]) (by decide +kernel))
           (br 65
            (br 82
             (chk 9 5 2 2 5 18 (p512 [
  0x2c679321f5bd375f98759c0467c144041f4dd7ef9a58f62d4cd659770dc5f1dc415a266b3c9b9191b53d82848cddf26f0b52760a9ba8eb30699bc775fa4e1703,
  0xb16e1a7c83d83f2d3356649b44216828ae766f4e9dc5c8b11aca91a68d0b52dc04689622da3b0518f88a420fb16f95f8a6a6e9da0e4a64abf1722e49d57d0d1,
  0xce10b1ec42ccf249730568a14fd3e49e6f03d9f2408b6911e57e22485598409ec7c96c33a4cc36083792f27b2c6717e17ed1948bf31572465030b548cf24cb31,
  0x7bbdc7cb624abd8c64852d82b450a2149d64c8590c4ed2c668d6a596c4e83dd1c236b65bd19f20c32dbfc6e5f17256f262e4cba5886675993c4bede7f83e618,
  0x66e344a95c84a5015ab35023353a670f912a7b5ec9332cb30f699af659996813389da66bf2f98c828d19d84ee0a859f3675ecbdc7c9a244891fe254ba389f32d,
  0x6490516b0d3e51a0eab5275fa06eb52197c5496a07ea92d
             ]) (by decide +kernel))
             (br 89
              (chk 8 5 2 2 5 14 (p512 [
  0xd4cf8b252274cd7c8a14b5fa57099254561a29d324b5ac8d19a996c70cd2d4fd8581f15c4f31d35978935fd0c1922b3d87e2b99e126bf284cf8598f81cde9f4b,
  0x5b688f930d2a5a8a966c344a8c33d94924c7759e16fd5f89512b0520ad10770fd72639254a6ba9a8772161afd9786b19a3f5351f96c334cb30c7e771962187b4,
  0x478185f0ae2d59ea7d0d470d117e8f7b218cf3469d10d130aea7b573733866a14669dc6719a6096a4397c2c0182db349d2b98612d406269286ecd19a64c541ac,
  0x9fa58a547c9a21f284a35621c4fd67a7466864b04cd268f217e3e19ccf9bb2c829a26499e6b2d8712648fb241b9ac875b086afe8e21b2917c3350567adea7d0d,
  0x15f53d371fe2b2c1334326be9b926678f85ab24f997d0c868ce10b2f6390d31ede13c33c7ccf51d9619b1f51c5f92f47c9e33d3f2626e68b34c108d64
              ]) (by decide +kernel))
              (chk 9 5 3 2 4 15 (p512 [
  0x852ab128417d2f589430b3b864afc2750516d7eb133c58a8423a86a2a9d5c82dafd621bd3782d2c2d9630b818712148d0cd3f582cb2e50b3fcb106f648fd5293,
  0x3a4642195c1f54d3c3e4895490531563473bc2c09683a66968d69d5f8ce238a1378648f923e60c14c7335633b3182fb2cf933c6688698ecd18ebd9a630a760a1,
  0x26489e2cde2c4f6850752053a5bbd8ac8f25aa747c9a222b1943592a9109689f20fd2a4c827503053e4ceb1818cd27420a9d908f9485533b16254ccc40d092c5,
  0x89927a4a11a4d1a4d6a97c82e59ab5324689156287b468c512d323253ab182cec588275492a153331f8b621a5caa4549629520a9d4285caa43d9344351a138a9,
  0xd534b0b14e99a3269a2a5822a60e678c718e6296a4b34c7b4687b19c5b05c96e1a66952770c54c99a264d6274b7038094316cd313a389a62658ab114198a1a69,
  0x218e853e52122715105689377ca65627b2027c8c33247cac458a053a099819035aa74d611469246899a6468712d50d4cac4f6115314ce38c0c850d319e069930,
  0x7f9866493ecea927499b1c42a4
              ]) (by decide +kernel))
             )
            )
            (br 73
             (br 55
              (chk 9 4 2 2 5 19 (p512 [
  0x4bf499b34ee47c77099a074f5e9a2958776491909564a6e304cb8ce4d1a12f69af4c93460ec733cd6142531924aa127e9ac4ac772e4cd7cb2c648ee5cd3e16a9,
  0x357a669471549db4c4bd1f69b344ddf2c911934df264a34c61753715a8cb04c92328f99f0d958c11332b5f2a13348f8ad47e56c97e8bd18f648713269e67be46,
  0x9596d9e9d12a1ccff1fa2f612950e62957e679b5820bd7eb05a60e25b6882b99acb0f6609962f5a691274ee3fc730e69d09d2d87367d0c679acd381ab44cd2f2,
  0x96c294570b0649a29b96e561728596ca6119711f47c8e260ae4d6271374be56266858e2f93043e9a2668fd1fa94d79314a0fcd135c1c3e9ed8e08d1a25299319,
  0xd7e8bd0a8a026b174ace2e5ec77ca1572a51922f4e22e868a950a62c469216892ab96982fbf4d33989e93d5096c738190b3b8c92941f41b5f91a14a3ebf6569b,
  0xdb45fe0aa468c61ad2233b1cca0560f8688e2c12f4c23051ac70bf31e6692895a3ebf68c345f99a1ada281bfda616c3b98e1fb33649e44152135a1640592264b,
  0xcb324bf42cf242c55369dc38931428c6368868ee36c14a160b44335a27e8489ac7b7c84ab451d1f4c9454fd60a358e1054dd191f5fa80b044bc8d2d88c8e2bf3,
  0xcd648ff1ff153e431d833705315c8d6396c7b5e8118f2c730572fd22a30903668911825fccc66c945e8ea1f16b8597a1c4f617aa12fe663364a611257ca0a182,
  0x46ae4ff1f27faf44645b7ca12958bd3e4d12360ac70536390514e7621260af59640cf61e44cc14b985b3431d9a31c
              ]) (by decide +kernel))
              (br 47
               (chk 8 5 2 2 4 14 (p512 [
  0xb5d7c6d8cb451ab30a538992688f9858a5acd3346c0d3a00f0f87f2b6996c4dcd63da1634cff13a648ff11cfd34cb63fc473dafd1f9588fcacc6324d342cee73,
  0xcc7d19c8990d8191f4550d14a8f95afd9588d204f62b50385a44112a52b4b95f9928566838b45051a27e91d4cce21b4aabf1fa2146e1051d95866c94d1508cd0,
  0xf940cb30b355e0a64b348e58d1f9b8776999c4cc6717203f2b1dda63f592910ca99992856581de66d32fc96431fa4ac95afcb31faa1688bf3e4a1404fd998d12,
  0x454b10d13f657773fc194ad3ea663bb2c27481a56a53592547c633fc77658dc1666b67925658
               ]) (by decide +kernel))
               (br 43
                (chk 9 5 3 3 5 18 (p512 [
  0x1c8e779785ebf47b4ec99b2e3e3f0d365a5634d62142bf2c4b331e024c8bd0cd2757f0d08d334bd5fceda24944e9ad2b2cc2ce569d96c598ad2ccf69da65faff,
  0xa0b37e9a2c92c4fa432da762f4b11a21dd4259a54ad21a6898e284b35ebf4f6304b31665eab4d6325a30c966a0233696698a9284537eb1c29886398284c9afb,
  0x306fd1c6566396e9617a63cacf67317a1829d255a2669fa3355a8507d4ddfa2cca1886c9cfa9e14256a2431a06224166d3041f62627431e7e56b3037154da3c9,
  0x258c935a021f235af4cd15b350fb156985d1a2649f46897a64a049dc04b60ee59c2d2b0fb157ea742f53a5087caf4ba454952c4bd34d5a12c50e565eab4a12c4,
  0xd325885eab4a11925b9a81f59a5b31c6b8aa441253f57a66b1c3896c489ed4231d623355a2b4996083db046494258b1c5896d2a6d0b33b91a324bd19b2b1633b,
  0x8f8d29511f5e8bd31d2a8aa84b91a68aac4568ad1a
                ]) (by decide +kernel))
                (chk 9 5 2 2 5 18 (p512 [
  0xac95acd8e679a66b0864ecd36384334c469a6cd1a6fd4883f4e9ecee2343f6977720a58a4a84a765b2567e99a7b25696868d2e0acf26e454532570966b2cceff,
  0x9e473bcbc9b996998ee34c66a0a86cac7b07e9d8f6775fc7c429214ecd31ce0a5e834a3b3534c2295a4c9ac95a26569ec4891aa1acd9a1f47e87d4690d69b344,
  0x3d8362588c2a5923454a6b203330cd2760abdb3c3da1634592d1acc7e19246b2c639966b1921ac7b27695aa495b0457d92669e58e65905324e652caf90d731cd,
  0x952969432b21223505358f64ee429991cce9b852c648524a6089acad3b4cd3a2754a672d865ccd3739b3c3446b0f8f90cd849a2426e70595a764acd141501095,
  0x11e7164b698c71e42f495294993cc2c91218c10a52c54ba384154a58d1e56c734cf6494588d611c5e9fa6692e8f2b399dc0795c9024359a7ee2cee54864acc46,
  0x34d12871e3f9588696263cacf67306d14dafa383454a9d10152b04d63e5053049518238a4a552069599a57c6e7927657c6e6d2583f060a75255c9ac5887ca74b,
  0x176f48859a1a9519aad20a80a950a5b17a16631a561351a85068a02c71250a3c9843c9f54a4acad4c9ac4ac808ad8e69866a7b2b219ec998c943456b34d32ee3,
  0xc70fa6885eb1cb9388cd294ba10dd7cac81a
                ]) (by decide +kernel))
               )
              )
             )
             (br 61
              (chk 9 5 3 3 5 17 (p512 [
  0x1e9695cbd1347c296568fafcad85e8b72fa792fd1cddfa31e05aaeb7a07370dda385864b1c48992b517ea794f9bc2c8e334cb196304cb4ae6e8126a5fb1cc667,
  0x9a5abf48f8d15697a5aa641f59a5a8bd30466ad5fa3e646952b8c719a1a2fd5a85f1f282a3a711a2894696c3fd1f4696b234e93c5a865344f92454a4e89896f3,
  0x3718289909334c9918c1334c98b65f9bd6c7e895248cf2c452992589259a4b4b3ab697c8c6492359d1a2fcc3876393d1328905b7e9845fb3d6b2b7f8bd344cd1,
  0x97d2a2655749490934950b62649646cb414b0b48e8e77327111124a83c96ad12399508d4cd24955fc5ab2c4499a64cb66e0b7494b54b91cbc85a5616eee5f639,
  0xe56c985711cf9a5963444266bc1b2d842d2440e8630ebfa3987b3caccb7f82151552e5aaba6ebfa792b1922384ab24ae5a8fe5ec71123e8be054b54c8fd0d658,
  0x99acb7f97c608fd958d152a4656d234e9dc304cd5f91a19a7ead461992444c97fa4433d228d50895b44cd1fa469dd3a52c3eb34b54a95c2f8ee236468394955,
  0x4860c7c828c18fa269dad89d1f294cbd0d40e964a57e2052b182668c17ec744bf3e4b44d5831fb7d7e6e0916499efd28e5863e5fa6ec31a2608d23726e5fcac6,
  0x56c42cac4e882a
              ]) (by decide +kernel))
              (chk 8 5 2 2 4 15 (p512 [
  0xd19a326bb4f17f4854f9490263d0c096716389a40882ad695a9f2586d1cadaff135f86698e20acf9597b64cc9ebe8ebf2f8cd0a613cd619ecd2448f4b64e5f0b,
  0xa755dfb2b25295c8d7e18e5b32cbe4d4a503f278572d896c90c91f84e67c140fd924689e5305281e1f16d1a20a1f648278b61f7eb0c2b98ea197d2c92903494b,
  0x5b19a25aad17b0d269ad7e09916ce23e98f898cd92aff0f2b0572d8c65489126460a3e5fbe6572319a2b8ad9193a464c948cb633d5f15246867a45577c98f295,
  0x8fc4c3349d4665e6484bc5b64bfc4f11acf23b2c4e8cf2442599e9d8494a1f266d1d572394719ea3acea7e2c908865734ea3b1c4293a4887cc64fd3e94a3364a,
  0x5b414b188630cb71f51c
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
     (br 129
      (br 71
       (br 61
        (chk 9 5 2 2 5 18 (p512 [
  0x22161eb0b69d1d2321c0c4d31b4bd5a8bd7ea6cc34689f4ec34e9e73162573fc39d1cb60b1a69a33745507137b9af62d53f0b016217ac99b874e8d6a5d1d064f,
  0x7256a74a22e465a64c30bd6884cc8e129d18a8a97a8918a5289b1374791ac42e49927da70b5a82726cbf95c588d62c42f4d987471051f2d39bdbc2649f69c2cf,
  0x6998e31c7924572284d35682eb156a0e6489a6c5404b59ba7c127052358e13ecd2f4d15a89f32ce633522b11b84999ecd345fe5b05e9cd8a448774e87342c2f5,
  0xe46b11b9cca389f9d866d3e6e19ab14049dbe43787e9a2831be776f10ea39a63154737c2c1e562528bfa34d31f8de936386299ecb11267ab43458e51d9a49a94,
  0xcd31625ea0aa708d95a4c13162a64df0b2570763869b449f0d15a9a74b09f37a461a26f48d6a42da618e69c2ccf48c144992b4dd7a4ad6f4f99ecd2864896a26,
  0x4492c469f159d8a69628ad1d2326ec4aa2918862e62a58d3e56415472966985393e7920a5a9a22315a6f34e6e378593b0de69a4d6f83b1c2d465936d39b8b132,
  0x62425015399acb91af6137a5c65231234460a48d9b510d35292d2946fbfca448a46434cd0d610d0691cb4f5a38b521d2394ac413ab15a869826b9224b12d47ca,
  0x61c9f30c32cd649a764668e4ecf98aa524a4ff196c19273741c2f49f9bc2f3e372522c68e34d291bcd611a5ab154e414b121cb7a9e828dc0986b69c36961
        ]) (by decide +kernel))
        (br 77
         (chk 9 7 4 4 5 18 (p512 [
  0x50a1abf335faa5fe670f55f827afc6f669014f4628a580b3488af499a74da202c513e7cb349d1f256b4c34cae66a852219a958dc3d52334e124f09f359cd6b07,
  0x993c3099a17a58aa44ae2a2c602cdb08c9be4549fa66a478318b4c9862333bb79ac95866af4da404a97ea4c5ce5a50c2c5a53148d7f339b84dd2350b362e24ca,
  0x4350b274e2d11a26d449052fc2a8f26d2948287152ac429692389291624c95d1d5a8714551a13eb113e8d3ca246897e48a0a9d6688906595e6ea3a56c528f156,
  0x153334146b0d6bde7c5499a1892b2d50b3c86b6989c6e4dd0b2668581c454de7c9a627b79cc2b8d64cd477a8bd8a8711ac311547aa74bd5284e94ad13684ccf5,
  0x794d1f276f10d4a484a1b3726ea386b82c8c22aa949a464dd5f2fcae57c275cd9335e7c6e0aea3cec06891a932dd3e763587c27b7b4c51e6616ecd264b12a646,
  0x296ecd1524096e5727c5a95294e7cc180e463713ea38b59b94757c9f0389f16a66a944340e8904dd9aa8a944062a8cd643e64b759dac6bdd3c5a93b57e2a1973,
  0x17d48ccb5ec369339daf70d2469d997371f2509522946d5ad1c9ba522d5152538f9598f5fd964b547216c1ac73729ea3caf3e2026
         ]) (by decide +kernel))
         (br 65
          (chk 9 5 2 2 6 17 (p512 [
  0x13f4275a2a50b616c409a24cbf4b59b8a5a3b4c9e2fca714f5f86f137988d6bf21aa4cf0b133638cd1ccb513c66a7cd333c2f62ec71523358e5a9a227cecd707,
  0x6a2c4a5b7b2c2bafc9e4b16a14b37698b51ccd31a65a9a33719747218be5d4889094a5ea82b144e868ad4862f94f51c358be0769a948c80e276769a8e6cfb78b,
  0x48c3362a2329d2a4f54a5f34715f7c932a0cde764363817e939d996f9232119345f2799d96a4309bb2c86730f90e2a52048648c335f2432b96c6e246430cd3f5,
  0x54ac45fc4556a2c68ecb2fc8653d9e162cb2fc5fa4c9d8b1a7b3ede32c66b3cf939821c1f9da2ef90737c9ac5f099a6eb17c9fa668a93e5ea17af511958a0af9,
  0x2c513e5bb344ec3e07ce67fb3c26e8b93a5b68a956a0d6d12d21f501628cb213473fd9a21253af46128c546881f21b119693a2fccea517e0c649c64bf5e99af9,
  0x5cedf2a90b610c8c9ac52d263596cc990e848c68d7c810c5b7ca0b3b14f230c66590f472464b523a5c5e2a33ca524648d8e9b8b748c144f99e65a859a2027f8f,
  0xdc8496a918c752cd64cd9632e2e3f5fe9f8a8671a616d3e3387fc44b98eb143389f2d9969d24d4a48c9525213e63d3e669b82d93f4f49a8f4b126a38bf31d473,
  0x8d45cd12d42356acf0cf689227ca94334c27f96a9f4e96c498d652d7a5b88cccd9613ad129c669ea1e4cd5e96e6d9184e926cd46423531297473feca8ebd466a,
  0xc5c5a94252d1e0219a98ae4912846693e48d3252c053a3d59ecb2de99884b1d263359e11ab5314d319a935288d24d373fc5ab14a5a32a13d4334c28b9a6f94f8,
  0x13e33ae4a506e27ad53714a7cb4c27c5c5c94e13d3e9bb1c4e88c97eb9244d16396a27cec3596a91a6e28519132b5998f914a6b15e8e13e5094b3314b63
          ]) (by decide +kernel))
          (br 155
           (chk 9 4 2 2 4 16 (p512 [
  0xd4ba78b1266c7244cd34ebef918a6686b3357a2e4cd4c9b4e6cb1a6958c65a8b516a16a992c57af505cb4d7a62be4d61831a3731725edbe1657e56c725996c3,
  0x52f929442a12548b531ca57a882be59ab116a378b5319d448dea66a742c4862f479278cd33a249618af544509414cd0999331945dea66cc42a4d36297a66843e,
  0x9927c6384cc256a6f16234df25aa0a152f934c7cb147eae48bb348299f268d358489674a58e33b143d47e90b0521d8f470aed356950d636bd936297b6f318669,
  0x294528c77ca347ca84a3a162956b05588549fa52b14cd4e89f4a43398f5f0cd50d0c589fa43c2c66c151248ca517a85b4c5894b051625ca1c2256a570b56990e,
  0x6890b724c6b5f8a7b450e1265b1ad2aa5858a7cac638994244c95d8a4359a14f42d3284afdf26ba5b4c528a915cb77c8a1294b7858a54688d34c639a6954153e,
  0x5b1df2668be2fd050de4308d1b55f639fa5b20a6752a741595f8cda389f29e7ac54a65614eb713ec52a416d7e39a8e3592abd17ab91675f86b5ce9f3113e2f4d,
  0xad43a59113445eaa24b54b8ca22f90d6899d95f95b1c7c9014ad3e4c8f93f60a4ed2b50b345e99a4c9a219cb92f482b350a54a942f4d1638ce4cc50cb62586d3,
  0x2f4b13440b76f5b93ea12622fcd65fd670ec27a18d79
           ]) (by decide +kernel))
           (br 131
            (chk 5 3 1 1 4 10 0x15f8bafccbb4c2d4389ac54be4cd5f83e4d1619accf21a3458e93af8cfa3cac3d6bea78cf3b (by decide +kernel))
            (br 139
             (chk 7 5 2 2 4 13 (p512 [
  0x72ba164a43719a6729ec71626696a17d8e1335835aa45c9528518ab53190b0d65f39a34358629ad7e65b0c5fe861ac8cdbc6714f29e1e49d13afcd6a1b1e9693,
  0x12d0f296b14cd0cd3398e334c72305ec059a25b292746698b0129644a46456028cc25623352d3d462a763a2528cb365b85ad4a5a6648c3
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 23 (p512 [
  0xa96c1fabe405a34ad5f63afe94b4e46286466bea5b2c41632afa973b34ca5905232a4dcd43968b599c2ede053c4e1f9acc996e1618cc3454a59585b9db4c9f47,
  0x420f34b63c64202cb638b1504b6a5ad666234f91194170e5b52c2358ed39d88acc5331870d67d4f859314b55f0fa0dc9d284c706e63b1602505334a5f2464f97,
  0xbe3fd5f14ed330c66a5232cffc9e1c6e34d191a68cd850d11569a0aa09862125b58d7d8e18a3d63252e525b1ea6f0c77ab0c88866d862a52a52d35a8ff31d4b1,
  0xc6b65a9da69dc8c35895b2c668d693143332d898cad23398a51cd23067cad2669d7f3e14e39b2c6697e699ac336561f4cf659a65f96cce53c6b4cc9eff0de456,
  0xec55016389f54a165b33c4b49d0c5a8cd589f23346e1ea66af4ce279054cd8e16a829f23346f8719a6731d7221c3f13c5c93a65d3252b2d2b0b91727ca94d631,
  0x52fede17f2b17e25ccc1adf27e9194c60b156385b1ac50b3ca73384558e3389f858a71270b1dcada73b2966786f16a5b16a3398f5f9996f85837b1cb0ade9d84,
  0x4d7f0b1963785b42c87255425f93509c4ad426f0689eb5f35afd8e0cb2dd7cc5a6a3f41ae135f95afd9a4559709e37d2c31c3f5f2024644f6297288b0d6b3310,
  0x7cb0c57cbc54658b496ccb244c333b3c618c33599eb50a6bd469972f98a99ea72627c831d265b2fe2a3359eb103f27c4fa542da1c9e09cce0ced784f19cd6d32,
  0x126bf05b49996cd0f966cd4b4c441f3091f4358da7c9ea928fa9f0f93ea9526618
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 157
        (br 155
         (chk 9 6 3 3 5 17 (p512 [
  0x76163d48cb167b2d1825a87aad54f21b792d274a5ade37aa49687ac854b4b55d6091959888b055785a46b513aaeaa34117ea58a742eae22240c6525b7b4e029f,
  0x3288d3c7c94d5a633575752520b2d0f94664aabd2e165fc8cabab1a96a71f229e423f633579e8f518229deaa5d44fd2a25fd417ecf418af9a5c948c9113e5055,
  0x7a4645ea165b29ca8aae85afe0216a96cf426c9ea727a829fab3296c715d4ea5a9ec945998e2b8f5b4a5a4053d52e4a096cf72685a1e22bfb7d3c2c54b5385a6,
  0x19c5764a8cb246099a334ce2da94b4a96ae8b55a566bf85863a5b052330b3342799affa3829e0a91d452552d2d51c859fe5f94e6716d2cc5ee6535609fe5fd5e,
  0x7ad50705b7894ad4c74aece2d49361c3582b8df013d5076fa584499c969139316609c89339bcd343c2c3f5114d4c59494b3d552a70b117ef98ca561bd4b538b5,
  0x12f94e90d495632904e378ce6982cd625e96c67225064388914a5896cd70112d29ab58c8d124e22434f992b157f6f20a31c89a89414b494d745452d5945b3783,
  0x49d2c54101bc35a27cb4eaebf0de8096e59919233694aeaf5f0b19672921cb15fb1c598b35898a499a6afd1ca392663cd62ccce638b3232448c1868b30a58c9,
  0x1838768a4a3396c0cec1242d394a7a9b0deaba7ab319ac993a6987cb
         ]) (by decide +kernel))
         (br 131
          (chk 7 3 2 1 3 14 (p512 [
  0x553335a0d7e464b3a7899be4b54f849c55293db1c2a4bf6790e4da6631d261b4c10549ad7f2931c4dccc5498e937a99c4cd7ea79332cea9274cd948931ed7301,
  0x129928d12dd6af53e47c9ea4fb044f8f55a90a258c959d4f4dccc7a99aa796e4dd1c8a8af95c4547a95d624cd4a6b4ac55cafc
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 2 2 4 15 (p512 [
  0x6499194150d22a4560aa7638c3a462d98f0d585662032d17b96a6ab3a0b19b79932de9b263154cc415332d4b6262b309e9b4191969ac441a9dfe1fe59e1d9f4f,
  0x7f2c5a64f4d86f2f74b50d2b53bfc20b49c389b69853d2ca5de55db3a86293871ead7d9c8cd0c598f659e665b678c7afdbc46a162c2c10ace1d233361a9b279a,
  0x49ccc99a2a59b1c63b4c63be459a66c3886acccd2dc1f27b3c869052c54b34da29999e454868868326a9593c5491a8296d664cc35a875716a959
           ]) (by decide +kernel))
           (br 167
            (br 128
             (chk 7 5 3 3 4 13 (p512 [
  0x5a0da6b91415f9924399e565363d95d205a61ec9e9a69b2324552d504b59e8b121c3099d0669afcae8de20d432da7d3a11919c6299a30a829f2d94e8334d736f,
  0xd05a96d8b4f9365fd5c6786e4f93642da6324bf136b517e918ec91b4eaf0d19e24d8233c9f8688727c5f89d0b54f8eec12143e83ab8f6264a72a44cafcce0b68,
  0x23460afcc
             ]) (by decide +kernel))
             (br 153
              (chk 7 4 2 2 5 15 (p512 [
  0x8d2429cc7a5ce506f509326e3252d921bca1324ff3386793e43d2c955499a16c4653e5352d27a0d6afd13a6793e27ca729625b1c5099e6489eb94196f13d36f9,
  0x70c124d7ecf119b7843abebf27c8e93e2712d8e218ce182bf48c8aa16c9182a589e193994d48d12d8e21c53af46457ec54e89d4356b192460f37516d60b1e326,
  0x1231824393692a9a20c631dc9e63afca
              ]) (by decide +kernel))
              (chk 9 6 3 3 6 19 (p512 [
  0xed448acd52535e5f8b35499c2d4d13f632928fd4945ca4af933d2d9e46431e4aa196d126ad575ea82c5434511929ea86cf41ae32bf911929f219b2533b3e5b6f,
  0x4ebd4b55fdc4564b13370e1f2795d57f4134d11068b4ed2bea235d067598868d34672a5cd062a454f99e8c7b4d2e4a45429c2af1552e85618ca4af9233119a89,
  0x9a3442258258a9c9552485ae47e8ceff698d15752d29653ae4ff10d8ed5d6b3d21a3e4b94369643511465698594b8a85453af92a282c3486bd67a2d43d562d78,
  0x45fae56a55cf95559a9d2783f5063d93c3d89f04e30486831ec9e596af0d0a513ae5a61666f2aabf33c2c1a2a7524fd278675f47ec35724c45f9fe674b45c93d,
  0xe5496564bf4545798ca22f933b3c828fd0dc7b869360de9f33eae0fa27d622fd12c1151a0aaacd0fd3e4528aa3cafd063dae468882992a53f61a344fd5c91563,
  0xd8692b4c448d2b494faf9434fd095c148298b197e9f29f5cc545a97e1bd2624d0d4390d24d3e2fcff24c6e24c6f21a7ea7c2fd26598ec98a46ffab849bfccd14,
  0xe4a594b35a7d4e3f47e9f505232628bfb04c57a99a9310609e969aa4a918a9304fd50431c7b7aac4cea77f869a9c4b0b153a357f25650662aea4c8caca49682f,
  0x8c9a9fa82c4438898c652334d4e4ac4b4cc34324b14183d4fd306fa834f88d14298c942857a82d04294fa3e64abf1fa66a228287d15325cca7d2630464c15193,
  0x55c828829a28329df2b489f2fe6295b1cb913e31d2d3fd3113e7fdfd2641498d2cd353853a56f53fe923f573190f635c
              ]) (by decide +kernel))
             )
            )
            (chk 9 6 3 3 5 18 (p512 [
  0xdbd5f99a6ca588348cf60f659b36919bd4b19268a0e5224cb313e66cdea59eede23431582919ec414f560a6c2a53d7e936830d626d051ec7ea0ecea1dbccea7,
  0x7b2cf0dabb44a09a2fd4986f1ecfd2ce574de5b2ba671fa545a23f47a96268956ba1a61f4095c06f59e1ece3f4ce6bb788a96255204949ac9e48c4e93c67067a,
  0x53f6ced31064b48c89d2da5ab56789ec65432330525b0db786f08358a4206fc3a97294560ac733c3799ea1162d3499152defd3d53e7b2beab826582672a4484,
  0xaa5262bebf5bc9f13e663f4ab89d2feceb56790522a9992667c3459bd45897a3792a49b1c68b5e91842b1d6649aa4588f5389329f35a0c90a4a2d4d1b794d127,
  0xe2cc2c4c13e9a2f5b3e1c294a91faa1688a51a2b13e8dc5088d15da2a09bd332d8cf2865b33a4c5893e438512feb3acc892b8c53447a8f54960a41542cd1a296,
  0x2ae7709e4553e5498e439ac3b058afc6f35b262ea1f20b5731c5893ea11254c4829aef
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 61
         (br 79
          (chk 9 5 3 3 6 18 (p512 [
  0xb18247d7b91a6d6a53c66c8c5356a4ac6e91cdc4458266bfd4250c9b136611244255a1ab3485b1c60a1217d3a1854eb50f98594b0de564d8c1335fea1379a673,
  0x6796d6a22506fd232f95c93c49c1c3063e9b94e0f55a93cc7958608d64f4d884ade53b1515a5bfc918b6424996693a63811c2c0be165b66c42cb617dea5359b2,
  0x42d2b9b8d3669fa26e8fc2d2b7c9842c4cd9b931a79123e46a9e9093d5977f33d3a2b4289e44c90b47d964db4c414a51e562830f54661695ad5022569bc14216,
  0x58296b8350e3292c2d9b21680a429688c95ac53364b4b2172b9bb1c182fd4266e5bc8ca220cb8cdcda62d4a534c870b2df4f6381f305378bd5a8fd06da666cdc,
  0xf419126512b18b9f85862a4295b3696811b87aa3ec9c2d634852326c7c9fa90d2d1105899b738587ca4b0ba58dda7370a75a8f991a860d321dbca709929cb50f,
  0x12500741a749e8b65c8c1c058a7cc7c3e52b64e16b7a024654116f84b2f0619695b04cd43885ad52ba58c1494b519a80e7d4b16242d1
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 18 (p512 [
  0xc9372e40bbfd4250d1f6491c648b97fc8c5bc85a6e9593b1f508c1c7c50cad9e28449309bc05e3e19e82974de8330691a565451a082d9e5291cad157fb1ccea7,
  0x962d4a1b24c1b39052d58a6f12b688fb237f864e1d6f2464ad6f7f97ccf18a238be47c61508cf6486d324cf5a97f1264498462a46ff639bce6222c95bd4f0da7,
  0x5b34d861069d1fb0d2fa6888e1864ab52f64199d36638cf1972331c83068ad4c13d49e34cce1a2b5166794480993c674ea6d4b7fa1c91860b16562559653c61e,
  0x22e9a63739966ad3781662d88f05638b14dcac82847589734b7f87fa965b2f833cad9e931962e4cb418953348391d9e2e523a794f132a7b0523338a593c4de3e,
  0x13458a1249944827c7eaeb57fa6c2949934cce4dd2b25685d3c2dc7c24b2b4deca8e83b1dd012569b192b31670ba78d38fa949b89d5994a26f0b66a8442d2b0c,
  0x293723f0525485b353a294d39499c6693a47c92a74669a224b245ea0e36a656a314992f55a733797351c909bd6f1cc528d6b799c0ad7ea8ecfdee3e9bb4c958c,
  0xb96a1073715c304959599abda745a8f216aa52f53a40a244e841a74795292b315f21ac5e8dabe9a3051a3255ac7c868609a29d2243751d57bd9292745791b4c6,
  0x9d9591f4066e67bf43a895294669329d378ee2ae6f6798f0b05513b0b256cfa7a0e2f87d13d418df0b4ae3e6726e948a1295a21cd324dda65452b19d290aed33,
  0x11fa1a249d0b58f879588b54ecad4b068cad433356acf3882db0e31cc137a46ff18e678de57163370b7a24cf378bf4b4693c448bd30d4f6085a8ef1f05b8f8d6,
  0x47c7ca469bd5d2b0cd11a890eeb1508cd528dc1634748dfe304649f28928665c0495ca4dec70892c4c74c8bd106d1106f94e868c14f95290519e9923895
          ]) (by decide +kernel))
         )
         (br 155
          (br 165
           (chk 9 5 3 2 5 18 (p512 [
  0x2625594957d5c462e4ab8c5cffb493526a13ad3254b6622171906689f0b5cacb2515192a5ab8a7d053feee12c66a32bf0c9295358c93c4d5176092566cf5674f,
  0x330b3fc3f5833d828f92ee599f2b91a62d8f2575836915560967091259aa9b3180a7c554f58b87ea5a42eae546c23630b4b66b191064f9336390b234b954c95f,
  0x3163317ac919a6a6a45c96a2e235692e64b0b4cdf24c5514cc7f925b79315348589cb31b92babb36124949aada66ac6f9434304f9a6a6ab1bf67a464849f2576,
  0x616cdcd6de83094a2e99a625b1432c4b6359a6bbafd26658829926b196c38a1549ccb5538414d6670dd8616e932d298ac48d15ca6a2e17d266b51ca732d06ff0,
  0x8ab70d8de5d224cf0bc790d3d4b696684c9484a1a7ac64496d249460c2deb8f2179b0ccc958994aca4269a3d55910d60da66619c40912570dddc7a94d42480ad,
  0x11fab2ae36d30e1b9576998e9326333b389496c5a9258ba664f24cc7bb84f0dc278b71eb6169b3329b983731c26602989acf51a621b875cc5887ef54c49e2741,
  0xb609cdec721a7e86b808b39ed5f1e0d69296625309345825b04e5985b284b337b1c35836d3b7a4c304d3278589853324a9aae4b642cd642d6614d626528cae33,
  0x69c04b135dbc132b316d8e0d6d586737ada84accc316edf0b2df332022e473406667e98760c2b8f21fa56d31b861e16a52c46f216993158e4a50d60eae60d870,
  0x8b98658b4c570
           ]) (by decide +kernel))
           (br 149
            (chk 9 4 2 2 4 16 (p512 [
  0x30fd5f8f9668c15360ac54e8b3314b5414a7aaea8a66f92ae2d6d2f558854682ae94e4f1375f212565092d4a69f2cd8896590d5cb98a742d7313f1eafb4e7a9f,
  0x26b9e3c7e94a3d56a549a65647ed470613f474f858872d55f18abf486662e50d0d368e9e932248292384888cd5f2c5669572fc27abaabd3c84b343d582669f33,
  0x3e706918c326c9385d44c191142ca4a329b7e90d84ccc6689e19ebab35f84db15396450515f9989ba3ac5fe48c43509c5da423617050ce82bfd4f4f1fa57482b,
  0xc8d62ff0b1634fda8aae4990e2e65365b0bcf8b70b14d93c377f8bfafacc2ce5a6461fc38fd5453324258aa4cea721a42d0e42cb321ed24b459b2b0b82949424,
  0x7e3d5f218c7ca4bf5749afc2a533c1993a38c116ecd3d5472cecf8ce4a833add9a54b15262eeca8bf4cd1a9ea6c2426760a4d3a126cd3d44cd474d926a509b2b,
  0x9b099d5c674db14c32dc3f573a881fb057729b2dcf8f94257d6355f3f706182afe7d57998c703f3360d8f43821b0b4cf265dd4dcde7c4cd8f5f06f9ea662c43
            ]) (by decide +kernel))
            (br 205
             (chk 9 5 2 2 5 19 (p512 [
  0xc47cabada848fd5aa0ccd2cc8f94e67b9860ad4c311f3e5836f0c52cccd4fdcd230fd8f8735aa9d960bfacac35d23e96b1b5114d8fd5e1617e7c89d5742e673d,
  0x2ebe23f5923f6d2fd5fab95713f5917fb784b4bfb7c457fbb97fd791faba6e6691863d44a73fd5f157279776553661c7c8f90b6385f2b28499696c469b6fb9e2,
  0x2d55c6690647eae43a7e1627ebe1bc43a6b1f1865994e92ca6de12263a228bc2d5f3fee6cb19a27d8e16a9693cc732e9a1fa909212f399c7afe126fd7fd46ee3,
  0xd5d7e93cc74fdcc60952a685670341105a89fb438fb2699d5c46951bf861a4aaca6a9b2dcb309e9fb1a46414b548d4150eae04f8facf51157828377fca54e3f5,
  0x75e917b6afeba60419ca77ed44bf899d96a2bfbb844bf431eca8b96b5db3d0c4269aa48b58b917634c7a898150cc891729dfa54d463e57445ebb6f5447c92d45,
  0xaed343f4c388aba5cd64c0ab24b4aca0b51b2882b5663d45814ceda31cb52b31945c3f5092798e2d4c
             ]) (by decide +kernel))
             (br 213
              (chk 8 5 3 2 5 19 (p512 [
  0xf906d34cd962328fa0c5f19a829fa41662730b32d4de438b54187e9ea52ad4a769dcc16b198285aa228fa2e4fb989ac5f076f8586b1bccd20ca1ccc49c2d8e9f,
  0xbaa8c2c6166aa68cfc2deb4360cc1a6b638fdbc485435a4ce39899a3e9b09b37dbcb36598e49d7c5bc9e598b793c27ddcb3b9a66414cd0b9ade629625e98e7a8,
  0x14f053d49f7fa18a70878293c3f54e67b1c7cb9892a5a196d24499c305ea848545a280a127aa0b29b9a0c24b8325867418fd2253631cde8724e16b18d61a6b0a,
  0x5df1f0b0a7b986b26c82a7aa72c6c3d1d9699bfc139a8ddc419366694d4e73e119bfa73595a84cb064194efd338bf12cb769c2ee691a6612905dfa2d49f0b30e,
  0x39ccd8f099ae6a188c244992c4bda185a99b29b9a0cd317c9e63813729aed340818cd75062f89363d0d8314341ccf3e19cb2aa2498b531eff43
              ]) (by decide +kernel))
              (br 79
               (chk 9 6 3 3 5 18 (p512 [
  0xb34c4e62e34c5b2834dab8755aa0c7c99a8cacee63345b2fe4644e1f55c16d7e2fa4c33506b3a18cd20a182a6dbee691a66830c12e4fd418d6871ea66a35969d,
  0xf9abc2c4850b315a6cb7a9553f485a461e5eaf91fb1124286a4b090b9c2c6e5baaf0166cf4638cd598fd31d3955c3655cc72d84f24a8c9f36f55e661825498e5,
  0x170110b0a585ac64da5a91c149985b8caaa428e6c50e658e5a4958ad37c8b34ccb6a9f0b2e699b2d6309e4890b39865dcd63699195ab15fa3057348c9c917a78,
  0x94f1b98f912122225b2fe30a6a7eb1d82315735917322f6f2d8932d4b9b4c6e63aaecd1a63d50e50cc13e59a732dea1aae2d46e1a6cd2d4f221ab531d4a96ac6,
  0x53e6b36f2b357169ac9093e64b4f85862bd49698ea11ea8d658f914e4197e731115f99a8bc2c628875089ecb7eccc15c562df7750c6694f23398375ccd331cb9,
  0xb50fe1cb63341b9fac13982d8e69363dfc888b55b50923f2d82aa36f20a5663288ad357a1c2c20d9a06ea12d492ddc7cc8ce624a7ab34a08c11f39330f06232f,
  0x628bce51118288a0a5e959414cd449595884f10ed32f462b1e9a436932db984dafc184b98f8cd2d71e4f07cc71023f4b54b5062f84959b5d212378be5a93ccf8,
  0x25466725a456582f90b19cc7ccdab9192351f26a3063213e3f7f22e8cd842781b54af5b4853cc5fa4d51963d44545065095118ac1da441582f98cd5c8f9f27e9,
  0x549a7194947cc8c7a8831ad9a20c8d3060acb11a0823091a4fa184f918c30dc132a0972f92fe5cb360a4893cd365c7c929a6c3a32465252c48cb1cfdb78a0ae3,
  0x2de
               ]) (by decide +kernel))
               (br 158
                (chk 8 6 3 3 6 14 (p512 [
  0x3c8c85a9a658b332cde4050ba7dcd0e498629bca7a1ec616e5f9cc60a9f0b07cc7d4f4db2e6647d4f3fcb3090d5d675be678b1514b57ea78b36591f4ddcd06cd,
  0x1b190c152986b5a792d16e4350159b045748fd449e5756933a0cb4a1c43e0c5349e33ccd7f0b2ae5aaceb492147c7ab2e46067c5a3eb332ee6544bf5a465a9ea,
  0x3cc7cce2de4f1fe8f99c8729da7730a714e91a671f06f7c91afd43582699fe24684982b534deacb165ac95155cb6e145460a46942f9b987ca022196661b0699a,
  0x2723e5f99c4269a47daf39ad45fa66609834ce9e3d47ab4ccf2329a919661f31f424a78798fde511608af95d8329c
                ]) (by decide +kernel))
                (br 197
                 (chk 9 6 3 3 5 15 (p512 [
  0x2a8afc46a6c4aa9dfa6556dc6dccace0c46adabf98313cc37cb27578595f5bc19e0a66a3439dfc8299a3354a919f2b730c61686ab983484ff568fd44a9d971f,
  0xf32691ae6ab8f96bd9348c961a65ab06bf1827e8cf0535ec9a46414f9b6b351a535572ee66d0d2334efe1fb514e41bd36c3dfcaeaa36f14d4e506535a614394a,
  0x8e1930b31462a4a91c1492b34b7d7d966f2464994e1ea5a551b99ac60a9d4324e522fd831eac1a424f9986b26ca8a4aa750d96ff0ce27919b693330d0e379265,
  0x24d9a1ac573e42b8d69d0669f3516296b4f279230cd416474f17abf398b322e92a1cc1a4b051668bb3459b265347a933434cccd418f51024ec64cebf8588ba4d,
  0x296d944ee3d4f33857499293d47aadf4314b3314f2b87ee3d6e672528bb4d06545194b5331f218632f50c7999a661db499a2f4f43c2c4a6d24051a12c2bda552,
  0x11704f3592159dbd772d32350c930809ea6714a4fbb9232466693efe5954d48e9f3321a09a664643d65
                 ]) (by decide +kernel))
                 (chk 9 6 3 3 6 18 (p512 [
  0x6e7e9312949e33d0d07335f97f22e19d575984e18305538612350f830b510cb382887166cd8bdcc45dfa5642454d808c3c1a9486ab3199983ecd569b9afe9f0b,
  0x5ca82609a244bf50f830c313cae13cde294c1338372948928652962c131d261fa86912638b1036cb43ea519c894d9876f4390906d5044f1ea81576b2b3dbc0f8,
  0xcb55d06fcf92d575fab4a6c1ba4cc7b28fd26284cb5122aa466ba835a85a8b6a970e1f2c4448fd8f99c16d26c743d0d931fa49499526ca1fb6f86880c348931c,
  0xdc8acebda691f262848fdb0d76822d55134d6f4469283035966c74451f19e9aa4aa22b2a4aba436a32929a5ac7ede87162aa8ad0dcb19682150649d774e5a47e,
  0xe4690533425d64b8db6e74d2e393ab85716a4e9bcc6ad28899c3a9022791f274ce3789c224ce13c67a6a93772128f9358ba222949d2c44251a88a456d098c5d2,
  0x9cb5395a8a692dc8c150d2caa185393cd3aee7c45d3207ca14d90553bf4ac861236bab50965cce6e6c98a0d670650d832da576e6c19fb592c449992cd1eaa92f,
  0x1a892759a1663f6af1f1aca751dfe87033b160a6690910966a0a09530c15692354e61b14df4f129a895d4b582565522e4b1234a894264a5acd2b2a9488b316e5,
  0x82a1ac134c8296a304c2304e669dfc82a363ea715703f59a665b99e3e48c96983431f2334ce398675bb14de831722e48d14a46bf4469f32d43582137051721cd,
  0x33505af860c15fe6f1838f9fe82a666709e19e0a8691f1cdfeb12ae3346496e3e72a46bf43c96e33c163e1fb1f51dfe8911220a66c7cce9d2864147ea4329338,
  0x3343060a3e59a
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 79
           (br 78
            (chk 9 4 2 1 5 16 (p512 [
  0x8a728ccccaca7290a621f5971f266ff11232d0b2658246593548c15cc5dfa31c4f2468b89e63ae65b0795063e8ca969984f4662e24a8ad3d17505195cc2df283,
  0x4cb7c2cb511a37a16698facd077234b6234a54c61648d96c580848cb6cd13c5a8f51e4cd998c58bc2c5e98acb8485aaaf0b26234e4263b360a3050110b5fa5a9,
  0xa7a0e1fac78b85cbf4f9959ac50d4b6381fa7a3f0b5f8c3a3e6b1574946f959fe8f96c8ab1e0a1847747da693232469624c8fa4cd392d42d90e5896b19858c73,
  0xade8fa02b33796c17f1f48c46179234ad0e55ceed305c9252e47154afcc1117a596cd609e11a3bd3e172b699cc9e8abcf4b92cc55cfd308de4558f2b11d09cc7,
  0xcd3ca585a9652e46b3246cb279ac408c53d56a3060a1c4fd599961833d196cd23f05469972c51f9588d2cc65a67573b830a3446a0a7c9eac34388d0af1f3fc95,
  0x20a1832b42cde5f88d1ea7c9bc7aafc1824
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 19 (p512 [
  0x3e932c53323e9b5f8f591d3e5648d1f11f6093cc720a2a647572469b4cc3347ec7ca931c66cce9f2b35835ccc9593d4ccb998b1420d8b84ae60dd2195b3696ff,
  0x352329c8c99b1f11f69a473da791fa18c11623a98a99d5cb9997431054f6328888edeeae18288a82bf62e66304cb2a686fd4d84e53331eef430b566b06828de2,
  0x469221f26b32dfa6693c5a8b50cd7c9ae96735c937170aaafe83638c51cc2d65639bd4315337c99a3365623596c7358892c4918bf2d6aeb1bd537071fa9187ab,
  0x98c8752e9e85a663985ba1816e32cfc2d2624c21a9618b1999b2d065bc96862be4e34b2b44698acb35853abe99b2e4642c8d2d4668f2bf48c2f4c548d9683106,
  0x650596cd14d32d3685b160248d0531448d425fccc414f960b0cc9a56b5093358cf0f9aba0e16b79cc0f961b04b65f8f92a2abb34b5182cb4193d731f0cd18a66,
  0xe18c10584b2c3e5a98e3e5665b18e3c9cd724052b415372309cc2c4ce329cd445fadeb7609514d5394855214f9ec64bd14aa9265357e8a0a57574cd9a4cd3521,
  0xc92b2333508ca0d965fa96c7968629ea6b18a7a96c8090d8c9013f57755c29535abc344f31e968325a8ca6d6b330cd59862a0cb34ad05a587c84f15d062db2d8,
  0x5f8bf668bf54be5720bf436af092d59f2b10b6689aa16cd8698e0b6cd2628490b4758216d5754c34c7a59ea222fd3143c97ea917e7ec344f0f2234bf4acd6c78,
  0x123280a72c10c58caa44951941ad453a4a1d4fd3345fc4616314c14262a494cb1ac495263d47e9827aa4cd665c558e05b2fe2a85b0449a1642d7e5ab3482a16,
  0xc5c95
            ]) (by decide +kernel))
           )
           (br 65
            (br 77
             (chk 8 4 2 2 5 14 (p512 [
  0xf88ac7d82a720e3444ab248d248d150c9192ad4b788bbd5055a9a6454cd34cb52f4c94163eb14e93ca38fd8fa460d4919fa611dd11424b394a3693cabb4f16ff,
  0x59588cd2d54b4348d478f8373d43d63e99afc6999a2646d5a87952b143369e8f8921a2bf588792154a89246858fd16a699848d8fa9e1a324f922a66c2c7cccc8,
  0xe61cc608353987cd310bb7aae55cba69a1d7e07c5f99a324ba733787d0da6899a54afc6694e5f9526ac8d6494a294a72a716859bcce9d0b5a1a0e2c57762c5a9,
  0xa38de871252d6868ba6691a0ebf216af8a92dc3727a85afe3e1dc6bd23a7a0e09d238f9bc404a92c63eb38f5838bbc7d23c5afce629ecfdeda70d1572d4b6538,
  0x32c5b34c2a4ce
             ]) (by decide +kernel))
             (br 83
              (chk 7 5 2 2 4 13 (p512 [
  0xd47e50cf953cb99acae21a8296ac14393c1829dab88715c9e731a64e952678f8d122f294346091794a12b511f11eae279295a9cca925286b4c82a2e4e99cdf0b,
  0x4f5174ccd331c248e61b58eff29e7fb3c5a89dab8ce2ae1bb040f891224aa9a6fd13a94b
              ]) (by decide +kernel))
              (chk 9 5 2 2 7 18 (p512 [
  0xe85f3348755c9334c90aae499d4a1966a94c919405211eab355d6b1f10e3b943584208eab94cc9e53d66b7c5c3b8bf47858cd07d1f99c7719a1f8ae5f33d969d,
  0x9f232d898a4a2c331495fa4d56abf1662a4b52128cacede499bc33cc11152054a58a1c7716a7e93c1dd52675fccc2a4679674f0ea6f928a50913f69ebf182cf3,
  0xaa60f3305721d8e27c5c31c4f8baaefd5f831c4399afcb3167233785713d53e6633646bf7f8f50344a9334b5bbc753557d7f4f51c24d3d1dd3313d7e24dff172,
  0x69ebf2dc629a24cca3dccb7d3deb1716b230c73340f1526698b4f9999e14b1918f3359d266b19ecba5bfc2af4f10e49a6aaf827944892b86498f19544710ce63,
  0x65b99e16930b4ac57e53c1bc8754afc9509308d3788e8519d5225a94a665713d63173586f65b1c2f8ee548f56382256b1f2782659a699fb1f23ecf5b86696a4d,
  0xa922b30815a947859cd321622ef5785c7c0b74f998999334f85afc8facd530d058afc67a79872a45b8ba0e29ec3a3ebf51c2fa2e5bc370bea534ccd5f96c6f0d,
  0x16bf35ae4304cb8fa4647cb611f85afcb34245bb4d6248c8fc2c47e168e91f32d9ab316e1831f23ebf246b35a860c2da25b17ed35292304b15e9f0b1623d4fd5,
  0x15c4f999a614f1be7c529624f8b8a19fb515be3ebf0c13363e1de9eb38581f5bc3713c2d69e8fc8d1719f0b0e62a4a5999621cc4f8b8a513c29652b45a71747e,
  0xa829ca879f1923249eb3ab9472af2362d432de07e8691a8eb365c7ca7a66132cd2a4cf05a93257449622f84f67acd964757e0f91be7d6f33c52962294b1278cf,
  0x32c732cc5bc1c90aa209eb52a666698c3e7c278575a9130b15260cce9683afc96a4245d4160891505520b6bf2cd6a334b5
              ]) (by decide +kernel))
             )
            )
            (br 83
             (chk 9 5 2 2 5 17 (p512 [
  0x618aa662cd8e6b33e564645ebd501659be9e28ebb9775454f51ed29e8a7bd53d8bb2c378c7648c7469198b8c71be6620b2331d966b0c72865619cc782a4dff4b,
  0xcb20a7ad5c92d8e5241458a34545a33d86c7c90af65a4a933a66ff4dc8c256b3278649cc2858291ae4b55bca1a1a18f152cc2d49186c8d0b09f33358b491a931,
  0x6c82a9e3e53353c9e3fc60a52679fe6b338c5638c504f398c9d5c2b8deb535c7c304d313c877a9f2cb26a4688e33ace5651ef613d4ae1ad13e45e91a7c992828,
  0x49f932343067b9b202406323266f19c37d5d47bd9ab20a8d129a3cf656d3316b787c93c304f99e89cde324b506fc5aa2d30dcbb99e53738f9871431bd82677fa,
  0x89151d6b1f16acf2798f0b0c25a82f9835769831d6621a4b051f242d31504c7b48f946b4e9e6797311dff2b359bcbf91ab79a613ae64151542d33868b50b798,
  0x14f904f34eaf0d8fa9e53d87242a97fb2cc73186297a67a9f573fc82992c99a6cdb1c29a39c7eae3398f0b49894b4c3fee71718f33052d343ea790d4cc4a50d6,
  0xa6fd3e47fa9f1723e63ccc69a2e998629f2a3c7d4f658cf31e870b23eab8638864cda462eaea7c7c5f698ff23e3fc7fa43691d9870f2b398a7b4c673fc314fd4,
  0x4707e98505235923f4e6cb0571d95712a82b2468ac4c7a8ea5358fd1ccaeaa23987394d1c9e67cbf2b8fb4c8fa1a7f98e0ce469531f51cc70b527a2e7fe6c761,
  0x5aae4c716aabcaccb196870935dc358fc1771fb04a5358cf4f2e7
             ]) (by decide +kernel))
             (br 67
              (chk 9 5 2 2 5 19 (p512 [
  0xc4891b63e0c15887caeb52ae8bb4c698a53056a3686585895ece5bad4659e51232c5704e9192ac912a58b453a4f2d247e0a8a89d7e92369858bd4fd5499d36ff,
  0x7c9e9b0b12dc671ccd331d9647cd32d88b966bf358b71cc5f9052fece16d29a3b1c3799c45d2b2d83496c672f90567d2d26126b729482ac45296295aa425468a,
  0xc0464a54de9d3392b0ce436574f51d175bda627433481829f2192cd1a2b5869513e5253345ab0e529bd7319292997234e90519a82ad4811e45aa741c59b0d44c,
  0x24a139579ec7d175f9234356f09c5b95a5088d42d9a548272756b5716fb9a474f2fcde15c26517608ae54c7c4a8fd5499a3d4cd8386d3444ab34a98f8cd12685,
  0xab7aae2fd66a9129434b9619665fad61630473068be57e549625b8b739d5c3799c5896e59c2d271f30e295232024aa344aa03570f9934f453666858c14044f0d,
  0x332cc3a7c1c3789e55c6f2ae5c99c6b598b609ec93e43f56a66901868b3c39bc66a324696a20a7c8cf575bc8d960f225542434fd46b0c27a1ab32fc2fd66cd1f,
  0x565fa9616abf1826f99b0c999571154450bb2a9b335f99e931121ad8e5899eb386d3c2d5662d596a5866accce498e619cd64cd6f19c67a2a4cc933e6af2b5f8b,
  0xbf06f69cd73333d231151fa2e62abf152cf498bf0de6b33d872b1facb4e85b186464c334edebf13cb796f2e495b3c4f1a2b7a666f619961a61f49a76164ac61e,
  0x4044e9a78b16c16e864cf5f0b63c5c7c8b192a0291a6604496ac9b298658c56566589e48d1716c14a58a4cc38acac5f9352fcce52ccb998cb91b3c4f5c869a02,
  0x30c9592b49ae66196c59d96730a5a4cb6
              ]) (by decide +kernel))
              (br 77
               (br 127
                (chk 8 5 2 2 5 16 (p512 [
  0xa4797a8da84a45622848fc1511424658955bbf4378aed322a5298658a12a9448b14148fa54a923e8ab4d26254cb2da8d0955b9267717e64a463f4ee84aa53a67,
  0x8c6b16a4e865932b5294926f286b7448c9294b112b5b8de8929f239993c7e9ea4cd1f549a63f4d3928c182a7a4147eaa482add2a152a530460a347a8f554a544,
  0x574d58a53ca7a3e9532ca791b2b4e8a52c56fa18c14646099239a74b10d14a85ba86734e962575a97311a3b9637b32c369ada625438a74bb977699de8e47c8f9,
  0x37b2c828162ef5f5b868c8cde7317e658bf399a632d7b57c2fefe2ff06c5ccc3f6f1492dc588d346afc67cb63988ecb2eebde2e3e99d5c8f91f7a83c93258d3d,
  0x5fc37d3d7359d472d225299a4d6e324df2b167
                ]) (by decide +kernel))
                (br 39
                 (chk 8 5 3 2 5 16 (p512 [
  0xe491344de39dfc3459a2fdea869f20d639afd1fbfa3419aa58f9dce2658bf47c8fc84689929120a918c55f8568fa489be3e83ad4688d695b4c7e9927cc5e4a9d,
  0xdf175f8cd19ac92d63e2d4772c458afda651cbf9f31f42c7ca8f2916f0d829050f958992d11e4b711f95ca4378ee5bc3646107a1afca7a0e485095852920a69b,
  0x77a3c7c7a8c33243ca94ada78c92643ca94bd2b63e3344abd5253443d58269afcb75894f47c8fe2c39c2c304c96696e69a548f9c5130d16a4ad332c44acaf070,
  0x19b3348cc1cac294a1ad6671705696232d9b053d47e8e6b5ab9591665a9629918a1b502a5a18d32d4a0986
                 ]) (by decide +kernel))
                 (chk 9 10 6 7 5 15 (p512 [
  0x791d2eebf1dce73312311b012df258f896ddd2324a649326f2ae7739e2cab9334564a25505379414e63f2b16f1824995c465820dd57139bc2a54a772dc2e9f0d,
  0x234c86f4f4a4a028d449ce3e19269afcb1316b78a93143e2dc62a3e6f2f68fa46bf39bd60e4e48ad048d4f4c39dca08d346a7abf28e1bcbf4046eb7e7c5df0eb,
  0x6491a2ae1bb04a6966a9379dc35a46959232ae4b19a68cf4ab94991a34de19357163233bb4cc2aa25f9011c56e5dc58cf47e9ea8d8a8bf55c37af4c1b3eb7919,
  0xa6f8b8ae8d6bf57cae99635c7c258d6a99999ede9d059a54cb95ace0926f32c5f8c6294de68b3499a8e334a0afe2a919847a962829a33d0d1414de8d01f67d57,
  0x8bd2dc66e6653e165b34ccdb166993dbdd5c8fa8e2ef4f51e16659331bd7716c273991f1cc0e6995c6886f2f6b1b16bf25a9edce9e0a7acf2a46c2d0732e8612,
  0x906fab8b168a4a404911228d1de9e2f47983b34ce0c133d5d430cebbaaf2b45c85b3639ac61bc68caccb12b37b4c5b9ceae1bcc911d50e027cb452545ccf1f94,
  0xeed13987351c649822e96e1a77f388931a78b80915859bc34582989661a2d31f9072dcde77ab90132c2fe9e53e2efd142d123e5f89541c8924a4a9bf2a48ceea,
  0x862c498aaf49073ab8b6950abb4cdecba386f17e5b2169592b6995c55d6f5b94767d32735ac7cbf895a174f47cc93796e304b12dcee2dc988846696a790de918,
  0x3334d231517ca66bbaaf2b217170bf2171d282a8a723464250522f517efd1314853d688c1618c1a0c16ae2047320ac13f4a949420a911baae399872feee83e7e,
  0x24cabaee3d4cf
                 ]) (by decide +kernel))
                )
               )
               (br 73
                (chk 9 6 3 3 5 17 (p512 [
  0x382863a46bd4a3a2b0528ea7bf54a494a9274a7b252923a183293151aa52d899a525eaa4bf3fc9991d9292968a94d6c795869d3c572cc296864e966a5b1e166f,
  0xd5a2a999848a98a8d63967948c77fc5cd60d1679662ccbf2f89d3fd2a19e925b20e730792d921254c119d66a9129ab9f256b4c7fa2a255255e864a547fc85528,
  0x69a6685c7cff0bf2cd43a59a76f266cf97e698bf8594321b51a58dcb61fe5b12b1adff4b34cce5f2ce24a62a02c74a4ffa19293fcf5998468c5bd54a7cb1c07c,
  0x90c1424ec24f51526b33b3c3f509958589ad4319f959434ad825b31c29f4935bd57f3323234463c64d684c5e96ff1575f8cd2e4cf35a164ad6f55c8fa56b7698,
  0xd6e13362a52bf0fa2624295cc15894a5b0cd162575fa0a304b32f48e6b638598ee63a86bfcf8b119e2c463abf056896cce4f5471417ea122e4d18ca8f7714a60,
  0x99dccf2cc254b168adeae1ccd31a677cf8465729488e69b44ce11c2bbf4cf4c9470ae11ede6995158c11d5a5296c6ebf55c672ce171f0a51cd9a2ca9c8e7294c,
  0x37b3862a0223b1e9e6ba5c5c9694a4e82bb1c9d998a1274bd0652e58eabc34abbe657072660b320ab90f99c471dcbf95b3c6494a948fd3e4ad07ec10f9664346,
  0x6293a305a3090aefd95868860a74ae1f0de17330d615d8e5e43c9222c4a56393a5b1de8669a9e06e232616396c59c92c55014f4b63bacd8b08e18faf4670e166,
  0x15c3893a86a4a4342cc9d1759a4295e2a15c9d67e172b2ee33468b1c13cd4d62e4
                ]) (by decide +kernel))
                (chk 7 3 1 1 4 14 (p512 [
  0x8bf549f56251d4f33c7f97f0919b254e8c13794f33c3d4ae67bfe46253878b8324c15c8be7d8f96c62d9e4c99633572638cd83a2e2f895b3cb748c1f16e3e67,
  0xb42c7f99a678d14490b16265b053231c668cd3f54b3049a5c9ad2332d2253c6f31ccb0e22f8d14acde919964b18e659726b4e93c278ae284678ae40984529226,
  0xb19592c5fa8e6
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
      )
      (br 99
       (br 153
        (br 151
         (chk 9 6 3 3 5 17 (p512 [
  0x4a3a304df7d11990a5aa506b8ab242ba938ac2c64926ff2829cc1dea42c3353e2855f34eb22ba931ad4a13a499a68f06b41a9d931522a24c649a71592c85f33b,
  0x4b3156a91c054e3e421a92be5a620cd35aa46404912f4b9286c5e14b58cc543d5a617af53e4d63e502206470947b2c3fc932b469a9642668b147460a8294a9a4,
  0xb4ca66f1ea8099a225191b83d54f7c99b5d40466a06aa3d4cd3ca0c6982995d06870c53d5066b4f852c35090de6297ab52328d0a5379096288c9bd4246be4a59,
  0xa3b66afd260fca721d7f52d0161c2c53e0283a120a58ad2c7ad7e3221a8397a62a942354af569821d4a84b4d013347e17af5404b93348c87ab4ebaaf915424b4,
  0xa0e5fc7eab84f83ea13245fc539728497a8f3593ed307e1d943ae943a59a634c3b91a3d5825cb249f358a5b259a6f17f7a868c3642848652062a294c5d1d5d22,
  0xb1dc3b9d5517f8549629323e0e1dc3fd52c92aa7aa5b158088e8d3868c930f162a4d3449691de0e434f541d83216892111c96b4c4b5a68f2429f7cd2cd197abf,
  0xa86f90836912231eac35a8f910d4852629df26f21a3f69d7c84a2a3143d4c25c91562a6a8380890c564a0f58a8e6454c2931268383afc13521308ee4a5213a9a,
  0x2b2ae1d5255465a24cd7a6a4764a0c96a8219da255d097c91510b690f93461b415390d11552be4f50dec343884cb49697af947b4c928f521a92a35358
         ]) (by decide +kernel))
         (br 150
          (chk 9 5 3 3 5 16 (p512 [
  0xe126529a284a7c41a3efe2c49d23ca1a6b4f28694a177516285d6491a2e4faae2768f48e9f156690715a4390ac13344666f6f9088891ab127422a17a7c8ebef9,
  0x622acba6594785a8642d3f212826294d12cc552e931566c046487dd66126990956c446b3374f88aaa51934d2322a7d8d345484a3d63590fb438fb21cc98ad2e9,
  0x5351d5fa6eafc8509121a6c95a24d4d321441d1934d5685c843fc8f69a3285d2d921d55d4450d3ec445562c5f68e95d46535294f5c8afc5fd2e2a4345141d911,
  0x5079594153e6b09ac8bf3446f90b2442e3a8ca1242cfb0d67ddd4ada0e7dd2c8ea4a91a324669248d3186ac4a489aa85255fc258a544b513255d2c54ac46a551,
  0xa56888a7ca6a3a88ac6ea4ad1d44535acc269ed1216498bf57c2c4d68321625aacc317e2fccd49c25ea69898afda2216113413062af5a58d342cbf232b797e45,
  0xe93f0b485171f6699861acbf3349f4989fabc244a4fba5a1242c8327e430db78b6c346097f3711a88a1aa581ac2458c457e2251f1748ebe26a94935bac3451d9,
  0x5458ab29ac24548b54252158b3652f516241d09435a6418fb42cba93751e430d28e988a958c247a94984869c2c88ab6ab8b90b3ee6e9f1124dda68ba3efe2528,
  0xb61561ba8bd2c64331131286b29a83a942b14d6122fc7dc552111969cd54d1f641e4248682a687584ac47f9214f9068cc75821f64f94190ac53566845d62a4c,
  0x21b4f4ac95a1a4352b5490c6589f23d63071624f94da395a891627d94251c864aeb220ccb838992f5129d15753d56658ab568aba3c8c58949bea6e292a6df5
          ]) (by decide +kernel))
          (br 138
           (chk 9 5 2 2 5 16 (p512 [
  0xef9419a72318a589f6888d364cae9e3ec65a465fc5d471f72b106498bf6288324ce23e4fb32d1a9d6692b1f669c444ae1269b2469b14255a7010469db360e8f,
  0xfbe43d5a64ecf97da02306fbbf90924cc312b7aa56be12686c2c7dc047320d7e256859bc832021ea8384ad52310149afe2e3d46993a1a6c92f5f33b40432c629,
  0x5f94a64a4c388c58690d9aa0d3acd10dbf8a68c669d6511294712742758a871bccd19a5e94e2b4c123ab1334814fc8e9e011a0cab295f69f06b4fc5d570bf47a,
  0xa55561027fd05234f8bf448648b150aac559969f4382fcff2c4a955d046d15637b2526314b122455962714689a97a6587512c8d3edea196a91c602ab1fe4a4b9,
  0x50e4754d1a7410d3316d34b46434cbf506d234e228c955222bf14a88a1d8aab2fea7b2dea10638a9c8711955926bf0d66f13aa5907555567dd05930106f20262,
  0x521c5290ed34653e324c14449dbed7f4f1824469e2fa0e1a69fa68b534c414a850922bd22240cd4a517a19e9ab11f655d0484c757e0933ea1ab113e50a9436c4,
  0x9afc61a82909098b883484ab93a69aac2ada6937f9171928ba12ab4ec37bed7e21b554fd7c18731649827d8c3234fb438c13ec94929a4abb4b7f93b32ca511a9,
  0x9c58a424ea1c1832169a4c20df63052134dfe18e2e9f11a4f97751d571294e992ff1ff6f558a932469c1c3ea1203aad17418b130486c64b3ab6436df09182c94,
  0x4eac5211926092a90a
           ]) (by decide +kernel))
           (br 144
            (chk 9 5 3 2 5 18 (p512 [
  0xb30c86a0293222157173ec54c45ea1f2c1424d18e85f18da6246ab4049d66a4a9f9b824eb61275b8b8d3959acfb07ac054a5891234517444e2324d18caad7f5f,
  0x925619b1d0c18c96af58b87abec3449552962345120ef5b6987dd55259aaac13a7ad6d3b69a4c559272b7f866af48cbd5114f8fb16a4cb2d2b1ea3d4f94ea02a,
  0x6a1acfb4d48926e7d865bed1760bd4cd1ea5a9f6a54f9410ab9abfc7f88cfb42d3b051e170d688ff7aa4d7f6f23a4d525839651a71d4966e6688ccdd0b55edef,
  0xeaa7da76a3a6e8c94980b445893e65854aaccbae90af5528992d449a944dd531d4d44dd062588334d96f56082ad7aabc04d1092aaca754bfd937f18655926506,
  0xd47494fb9abfc5a99a7d886a3aa94d45599717ad82a5a26695b163575faac1f6a0aa4856899a8ca7c3d5a2938391d1375351d5fb34a6a3a849ead1988fb4dc24,
  0xb7a83096a91aacc94ed414acada96fba8a4a21a8ea82a94e5770f5498f543d2c8090d3d4448f5aba8e772931168992ab4ec41bed256990714b7a9261a75580d5,
  0x7a9ac3d6ce1536d466ae0893bc2e8e8baac5dcab83a2eada0ca5860d2eae444a18e94
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 17 (p512 [
  0xe97acd918cd4a5f33513a3eda2809013466e2f50da68bf092508734e52a61b44b160967444cb0d19aa04669a665ab646314ad2747da2e8f08f2f5f68bb35f31d,
  0x823151260aa485a4aaddbd7e2be534bd50b055115b4ac1f3ed7f0755c8cd3eb21c49532c5591e4f9969d0bf8ba5289668c518a2b556a12f4cb25246850556a14,
  0x56864ac4ad7a8fb32e1a8f14f9299a86a7d0ef9055b2485d045f8ab88d662e3ec9f48d83156bf868bd1a136d249d2d4c93364b4d29e23e525ae4a4a50113a62a,
  0x42d12cd0cd2acad5e8cd6585e8bda4b34c9292d192c8ca7a6eb2865c8c6b8695a3ed3a1f69baf4ad0fb3264a8bbd47d9970d478ab4a427d562f64694c359a48c,
  0xc34555a27a937b39513d54f1f71183c9453e563797e8ba7222ebf53e0e31529ad92b5264b592be4793e4a517434c55f8ff2b28bd54565294064a8332e0e20ccb,
  0x47db441ace18256c4460c653eb11bc20e60d562eb78a946692bf2526887ad053e3ec7da251e4a44caad2b5bd7e595292a43aa53014a
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 71
         (br 138
          (br 139
           (chk 8 5 2 2 6 13 (p512 [
  0xca56bf17e97b2437b0eafa236f10b7cd2e5a2d2359734b32d0625a5fa12c92f496a52162c92fc58a764a2c4bf86be41722ad2d7efd1fa7c8a5b24bf7ab351a93,
  0x671867c9638f16e975f18cd65ecf93252350c8652cfb53a0c546be8590b57edec38f906ba7ae683dd6962f53a3f498885a0c2c8088ebe5293253b4b5f8f53e47,
  0x5f6f28e538d618a9d5a8cd96d2c274872543e4bd9693ab17d888bd56a8d28f2306b2359211a9d4b44e9ea87192957db0c649865f8f50f54e84fbe56283d2c978,
  0xf9add3d870f951c7dd3cb7731297d854bed0ba3a
           ]) (by decide +kernel))
           (br 131
            (chk 6 3 1 1 3 10 (p512 [
  0x15b20c6b12bbdade50d3ba487b34c5fadf0ba5bd497a9612fa5c2c85ade9d64c141aeb689a8701019d1a25cb4432dea5af4c57a86b34e0293
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 17 (p512 [
  0x9cb449501649854d446b257a6b11ab29ea86d2ede52cd32330512634c66bf6f72b0aec947d7e841a755134d4e14e69be4ad9a636c36de14f0d3e58ba5cbe775f,
  0x3880d2c21280a727b3eef659559a5d1e46212a790d9caf5511924989646cb4648255928ca4dea24a9366cac29c93649ab465017a9196565a3d5f34b979350964,
  0xb2f1ec0a5a7c8bd4b593352d22974f17ab5ad9970d80cbc4751129ef6a59113d4c97e911296c98293106496d277b668baa637b52c7a92541531a5ac4869fac3a,
  0xeadbe50d9d85496a53d2cd683649092da65bd43d6766589f2958a7ec34648c2488a59934198a8689cd41f4b5a5cad9a4b4f52de3d52da5997252327d29c1aca5,
  0x8be44ea130d46af5ea5048117a24d5248be505092a4d5248bd48492d245f29ae2c3d88d5bcb9ae8f52a36f848f55a8f5425054b5866d126194bf13a53d2cf614,
  0xfc5fa12b994e31583a0ae4b9913a3afa8db78b95a543276a7a5b2511a7da5af5f2184bf20c12cbf8591d294b19ddbc12c9dcad2c1f5f286a128d2bab78389425,
  0x1adf4f24a286525a94b4eca18c8698d3bd8a127d51a5b2c4650d69892a1ad3bd83ed3ca7d06973b21624c86b2efe7e856c94cb42cf628292a4ca79d97d4650d5,
  0x6227d3b8ca223ecd352c4f94b58b15ea17e7acb498d2cfb6690526a82d2ccca0a88b1611a53a4c7b36a93770f6a4ac47eb0d9232c65a5680d1c1bd964054f4b9,
  0x27767929199a85a9227b17237a4d7f4b0bbc9526a889490637a75354249324a9d986419196590c9a9774e8c385d2edf130fd436f669cac8693bc793b40697232,
  0xfb2ddcc565a637e2c3d65a1f6f9cc8a096b7f2aaa0a4e1abf286d7aaa524c5a08c517ab598b7596a0a1f3199adbc
            ]) (by decide +kernel))
           )
          )
          (br 133
           (chk 9 5 2 2 5 15 (p512 [
  0xf69a4c4b1264c98ca5624af93d52b4c56388d1c4965a8885e99725445f2b9cdcf616ad122698871689f2c518a5fc746193734c9f1a2c397841314a958bd51309,
  0x4c309924a5a63d4bd65cbc5ad5592a222eab5c965b470c97ac5c34d2d4999639941b382d6bd3265a9cc9517a3dedf22bb635bc5a93ed32debf2722df5d4e5f22,
  0x64cb5f21934b32cc51721ad9250a4c808c9344a91926b32d268925a52d7e5099661be62efd1355765e2fe2e2332f1a347bda6e2f53927265ca5111928897b2d4,
  0xcf649a64a52f4808a968bd49a96a95a261ec9352b25122634129ccb30c338a127da60f669b149da653a1a36f9cc951101a72f98a66972915a13a3ac957a29325,
  0x2c54052f30c27280cbd862da6ec9192509522f4855389d2a53293528b50b9b7a624165ed114ebd2945393a4153963cbf6294a9909d1b65e5fb24f629697b442f,
  0x3e696c5afd632968c911aca0b6f1f663c3e5a264a36973741c524b4abb29465a2494f55fd192530564892af4d17ccbc9b886afc699a282cbc689a7373689ba2
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 17 (p512 [
  0xb4cd659a7233029c9f653996668b11f6a7988fb274b1a681facd4e53597d6ef61972fb79ec2c465658f63a8e219b2d24da245dea890ee498b7cbcd6b5c1e0309,
  0xed265ed230f5658adcbd7b45df2918d348e56c50fbb18cb3ed877c8cb91ca47a996890737da5e958b520a5ad6c91cad8a3d465cbd234ae527b538cb3ed1334c1,
  0x68889a2f5b34d7b7c88ecad0d089dee5656d97310cbadbe5124ae0ec5152b29a62848934d63658bf95ca462a568385be0a86a3a465972f05b98cad624ad5b4f9,
  0x43357b4e53721c8c5ec1eb634547959ed8a1630d3ecf5444359f6c35ac449facbb2c6197320df616cfb444f63e44120c225f29965dbc3d996d39492b11a2a53e,
  0xd658d652d86504c5988cb3ec6b44c0626fd11320df656c433d87b958a914254cac9927c416de494651dc8919b2b48c8b9aeb6cb097a6291d4596830658ef254b,
  0x858a4ecb45d5474a45ed07514e58af90a92f48d31696294c52a4d62d49ac04669432965a262e29ca5d1ca88b616e0a5f91756d47a5a4c6b0a5be6325f8d6830c,
  0x4f19286afe97299587cc655b434a8897d46f72b1921f244b147a99aa521ac997a2295ca67627451e0250a4c4ab0c3093a428c52e59661d44276963159661ce42,
  0xa6230cbf2d65301869312bb19293011ea66a0261ca63b4b9789897e96850af499296a3191315c9a30d12dbda731127223ac53d4c9054c657d6299a648f54c61b,
  0x112a068da54a7cc365e524f983886a0f5b91ca496a4a444f594868cb49498a68a730d4143595d5cd8ba38a50d6c53d652809730b5adc94ba8a97aaca96ca496,
  0x4e54a83a0a4ca8e8ca22d123a2fd4b91a0f
           ]) (by decide +kernel))
          )
         )
         (br 150
          (br 151
           (br 79
            (chk 7 5 2 2 4 14 (p512 [
  0xc6b691a661a347b7ec2c469ea8c96260a0a33448d82449225f96266c3519495f315356cd97e9b9963e4fdbd8cd3446698b153f48a8cb56cb642ef61fb4a9701,
  0x92323f6d246d4443632305f24148c9a25fbe6d23e517468f93448699b6f1f24359a19a69afca10fda6423e4224c1ada3612344f91a25f952618d13046b2a4733,
  0x344469970
            ]) (by decide +kernel))
            (chk 9 6 3 3 6 17 (p512 [
  0x8e521560299011c064a94a9e8ba95fab304720d3757cd608e13edea39ae9652e1634c54962319ac3d4b12b4b3689fb0b0d186a0a275fa42c6b216fd3bd2d0ec3,
  0x34b135ad8859dc8d21747bdc2452864a32f93351a32d3bb4c56ae32c86d6d6f282a8a872915b32cef472869a8a12659709b188d21694a84ad18243537236965,
  0x151b6764941dccd5ce16475975b53c8994a5a885a951316a85ced9315bd90b4a41a36d85a8e5cd2942cde77252434648fa66be50546c569621b5b4ec67d9586a,
  0x6d1588b11ed92871623157a406ae22a7ea3696833595d41492906504bd334faf921a495f28c95b7ab4c7ca328690d50e53219dafc49858c24f613ca565892907,
  0x92128a9a6531271758a1e162151506a80a2a4694b455223c91c4864a689dc4551a2588d0d1468975b2b8eeb122a5a8c14058a214931eda21f4b520284b14548f,
  0xd846c55211dd620ceb11dd0653d0f4b3d8fd4856d11a3b935370d33f46a469628514a84b343784e9c4c150963150d14295245cc58a8c5668cd214449eca94c8a,
  0xb8fc468cd3d4669ea47b99066987ec14a10949834f3ea36965055d334fd48676ff22a529fa51cee214908e6b10e66694ab50862356315346ad0ee11c77a78a62,
  0x3b92e9641c8cabe9bad2698cd07e42b115d92a6a324cd2c642bd0cd51e427ea943d4fd34e16a5c5ec62c301464648775a5624150160b44a4a1b4117aada7713a,
  0x52e024688d3351307ca446d1cd96a5a84a58aaf46991522ad31ea69b2c34cd116d627bada26564afd7676414f520b1514a5ebf4649422f4c1345fa77142438a6,
  0x4e4852d321454773f44194214cd1648839f2c932c6b3b8c121468922a546aa43d90528484a0acb
            ]) (by decide +kernel))
           )
           (br 163
            (chk 9 5 2 2 6 20 (p512 [
  0xff192c701908f53ecb5a867dc9519486930b5f94b316bf6f18264a9690ac65ad4b315fa3361220afd3354b48656a18c132464ac48a9eab29930524afd9da02ff,
  0xac39a564c8d13353b3dbed7f4b1095662e2123362a4645a912b1265a617b153348919a68919454dea52c52650c5551984ae77b52d664556322b353f556287252,
  0x2c48334d8b7b163638ba6e4ec4259a9084353d62ab2f6b1ace475f1fa1f282a468d8aa02554a0c5480d6ccaa333717a948f52a2c5c54cd34d1b1731680c8c7ec,
  0x3f4668cd829f25ed7386a5280c8eae45cfd153211f6558fb91a869dca4adcdec6bf20a8a97b05768d74cd19b155f858afc5f05f7ac55562af155989585f5895b,
  0xc688e6c79528a9f24552642d2b256ad8f693c5906d3346b996695cecada5618b2b3ee126992b868b32ac10639e2c3621c54d3c7c8ef624c5b34cb31a266a2b9f,
  0xc8bd8d8718a69c8c2a4cf919c5c24a4b32869512d43d9277faac544962a5296229531334b1213155596b41c5c5561258a2a3f515868aa96292a2ac4c24fda7ca,
  0xab5ad2b415014e
            ]) (by decide +kernel))
            (br 155
             (chk 8 6 3 3 4 16 (p512 [
  0x6d2c4990e261a6b5ca41a68da5c2e2e12cd30f94a51b4b1fb17ad95b42e56bf2b695d7c9592b7ea627d8a5cad2545d31ad9592fd4b156fb34e52414872ae034f,
  0x2c35a9249d45fac5216216ada0a5b7da221fb0bab9a656c20dfa69dbe970120a4c48d4a56da588610a8724c4993f4b698aedbe123e54d668529830b4ed571fa4,
  0x3a49849b44f94c5823e5134457afd0e644d1a566224448d416ae1f4ad255a70913244a3acd0b13d61a2d2a11d53111d45edf5b8486096d594145fe9a82d5cd35,
  0xf93d488d5c21df34b1
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 17 (p512 [
  0x59faadcec84a9723159ad9fa88c5d8a56c24a8d7cd2caaa92ab94b5351d7a89319284b360b2b0cd5252b83d0c41eb26697e7fa963feba4c60a7cceca5c8e2b5f,
  0x62bf6961a74bb19592b76352d9b17296314999aaba83ceca5a2aac99a598fb5fc8e534f0ab52c9aa97231acd3838cd29e4264a8690d3d4fda58bf3f6a27fcac9,
  0x49646a1a76f9060be5418ba7630e563d54b7f8506971748d2b5fb24988bf292c995a0e919f3058a9350cb4f8bf34ec6a5c8e0207c993514d486b4c3d519469f6,
  0xd315d5598bc249597a52a76fdad9411c51124c5be2e918bf95a8454a86b115d9da86959592128cac4bf21aaeced8a2c59af50a8d2d7e2c4bf60856aa59a15757,
  0x543a096a27c932cd1555c7ecd44951582d7489c86de25282a835783cecb2a6aac92382a324adea183172632b7e99a434774952341c5b53566aae475235ee562f,
  0xd5641d5c7cb5ea5c5d7f23086499fa91a563e4ff1667f93f632168896924d4b4ad7e7fd5c24d567d915525213e418a7352d56ad2429a8fba4dcd7f6f83d0c4c,
  0x7ef917e31ebf7c9fed31f2156d12f4c95f96156cfb46652fd4688aebc94a3a85e3c5e91d6999a628f5434c18aa34fb25c5c24d0bbb95b61e2e7fcac2196352c1,
  0x41420c7780992ff3f41cd86a8ab68a90b5fb1e7f83fccdbba3b2916d475
             ]) (by decide +kernel))
            )
           )
          )
          (br 177
           (br 145
            (chk 7 5 2 2 5 17 (p512 [
  0x14f925404bd4352a07c9e596c597a9c7da0aaf8d15396618950aac7b2f57e97d1c599a628f3b445a213a58aac9f6689f2ac2ad7eafd1e0a09d4c97a53c066b21,
  0xaccb80a53350f614186a4a3445eff4dc65a4a5e89ab2f1210d52143352f5494dc4734ebb4f55a5e284cb0bc1bd97295986698c7fd54197252ba84bd4fd6c3d89,
  0x53d2f2922
            ]) (by decide +kernel))
            (br 155
             (chk 7 5 2 2 4 14 (p512 [
  0xb2932151e9618cc52b2ab0d659956fd486b71711734484b1484d3cde4253efb14b8b834eb70d414234d3c2ab6fd09e65c865e0c529df66f4bebe32cfb56d3f39,
  0x9612909ac0d6b9b16ba8081ba4cbd16c3d652d386a6a2fcbd90d2c948cd21a9aaa28cb1612cb125574494f6c57ecec4fb3e539314454925359b596f16c94a026,
  0x1ea3d4b392c2480ad294c843d47ac
             ]) (by decide +kernel))
             (br 157
              (chk 6 3 2 2 4 14 (p512 [
  0x2ff10d2635d94a4b2f0c952d0534c59dfa69cbcbf86a861a2ab8af752ae4383e43eb92a456c76bf49a64a59a6a7858b29129311934d2558bfe8eaf8a77dc8507,
  0x2cf0d46453d2e5
              ]) (by decide +kernel))
              (br 151
               (chk 9 5 2 2 5 16 (p512 [
  0x5a025a9435b08c9929330e16284cd80d2c2f4f928482c1e16d357cae9ea66b2e4267d0b1961270b828d37ac84485ea80bf652202fd14e4fa0e2e6fda5af62f39,
  0x5b1ecb37ad0ca09a2324d38b8a18c9190f7291ad664647b5390d4fdcc86a32434f5286522fc5eabf0d466034f7ed2c65a02649a27e95d30c57526c92d4a10f98,
  0x24e170d6684ca8e93324a09330533480cd5f22a5ea495311867ad0ebe4a5012cc80a637531486a2e9094ebd129928cd494d3868f559a0b6513185a0246535b28,
  0xdfb9b53c2c699ea828494063218a7ab4ccd9288cc06be2b44f94ebd26a69bd437b345e99ab50f98c94f5f90b2c20f6550e4a0fc872ce0a20e829436568883c14,
  0x53f5ea4c4a0a9b213f6cb254f8699212650949d9484905809fa24e1b574388cc24bf8a190aa3652428cd5caea427e8c304cde55d0911cf77314d8ca8692892b4,
  0x99a6450d5faf44c947505922fd821414cafd0566d964220a8ca1a6fab8d31a3193f4b28995d6826869a29b0583c84465212427e9ed7e3f6e7432123d8c56997,
  0x1c5c50612414a0a872928682a6a69d1c69c1e424853557441612bd06d84a82f5929ec4c64a949414155d1475360b251ea809a71719250ce66893549553198486,
  0x30b0d948b4c252192a4c9292986a9c13d4e43901252c521307378a527c1b4853f52659c957e632d2a08a91eaa6ca642470c5849413
               ]) (by decide +kernel))
               (chk 8 3 2 1 4 15 (p512 [
  0x3555a68c3505674b216ba842cdb312cd9a4a6b3090f58085ec2d7e5cd3eafc8455955adb166a4d57350d0b1f2ac99a4066a3fe5252d0159bf452dfe4fc867317,
  0x115af590afc66943a5818acda0bd51184d3e522fc9f57480a52add3d4717b2f69eadc344968eaf93f219895d216cd56442cc31fea7a26b62fc7aa025b609014,
  0x4a98c645261ab2a86a0884a028ca24b59ac844a64307242485668387cd2cb317d5fabf21a1855bf5210d3233437ed2c524f54996650556524f5a8855a8ef5849,
  0x1414c498d445093149957092
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 156
            (br 151
             (chk 9 7 4 4 5 16 (p512 [
  0x757c82a2a94b174b909513e5311a6a8d0469aaea5c2c8aab60d352d4953df55ba8b14a5ca5fa16a69d050520b67584b08bca1b15346e6b3c6490d247ec4edf3b,
  0x167b4f90957c455218296acd22a4260a8090550884c14d3258d3b491af90489830d8aa5290bd5976f29eab86097b0d19286a828d7a829d9282d3d137c90d4ad6,
  0x2028ca9d7a7b3788aa4c86a023346b3f71683d2d137f8f52428ac14829199b951285870b1827c9054662a7ed2c4651556e16d323a9090534d1da5a324148cb4e,
  0x5722e55160c2ca594a19c43859050b6c9948498d70b43906b304ec2c429ad0ec31a255d496989aa93514869689a9c44a02344c5538a4b25052971929307498a5,
  0x32b0cd95a0a0fc8322a80df69662eaf5fa8bf459d827eaa22c4c5a48b32a2c308ad6cb33590e85a35ea30d7a5cd370c95494a54468be6966b10946ad23f50542,
  0xba32406be41c2443531ada3a8ba3255c64c5444b1656d3bd8c934468a5698a537d14a44a8498be6964551d22b3126f0122f1944c594d38aa6e2f4b2a958a52e5,
  0xd482b2485a82f90e2cdabc8494a12319296987aca501454f664c94ae682c2490b4e16434688d32954266c2d1519934d43299585b4151912a80d7c83064a4e268,
  0x548cef56490b32c7aacd4b0d3ada2e34ca114cf55e844c34a15a5926f2d242626869ea9f7cc541a2d37a992252f540542475417c871668a559d01256249a6b3b,
  0x2b65cad4c9464adcae1a56e3a4ad5b42e6b570c21cd728ba1a246b126a9319646a628089342eaea5a7d9a152493342354a94cadea4c417ad34d5730545d0d212,
  0x1eacb1969590da792344e824acbeb4c9892382d7ea2232cb80b1430e0b0b31691d1c1dc7cca6162275b1f260a570b0d385d1c7cca60a
             ]) (by decide +kernel))
             (chk 9 5 2 2 4 18 (p512 [
  0xb2627ca465be0a88d44aca327aab67ca2e92860c771f0b1ea929f70114985a32808a8b15013d8fb42e6233480a74509735134d4a4c5517cbf457e2e91c866e9f,
  0xf6b7c2480a9e444cd8a91d3354a495f2fd1135cdfb0b8b9573f4cd44d2324666c052b1ea5a43d9975780c1d0b0bd3f4cd19a60c54d7c2e9652687179092548d2,
  0xcd7a9f22acbd8a0d6c65d9b15a7cacff405131a620268bfd5fad94f238486689d34e5689c55017e9058589d24a91a62a1b144ea3a6099a29e46f925632d4f446,
  0xaf54ee1a8bca4c3112416af15958fb55ca0a2e2852b414c994a8e809f6fd9b9092d288af6252fda5c5c44515949633b4adff4f29e4153566a5686860a2246a54,
  0xb474ae1228434e42c945c49b344355b50e761eb8795ca5faff0ab8490556e762b2f910e454f9192529f2d3a5bf5090f9425567e87ed2d66cd8b951141adbf41f,
  0xb949350a934d633b29717a3923535435049ac1511242c934cc14347dbd45999a2554b48498a4365505eb3b8a8bb8ee5e868a9ebf7b13155d5c668ab91a2f4319,
  0x584acd6a1c556f5984ee831524b0949c1c31515234f97ea121fa5cdf31590868a0e8eaad9b170a17daae4ac29df682dbd8b3722e9199a19b2345d2b1a67aa6b3,
  0x55b34d114ef914361915988a1a5783219153
             ]) (by decide +kernel))
            )
            (br 183
             (br 157
              (chk 8 5 2 2 4 15 (p512 [
  0x134cafa267aa3294bf490a1a9b85a9a70d465fb41ab868afcf550d3715db6a871534c6290557eba4655da0bf6a224b1510b4a5fb372524a5fa504a78adce972f,
  0xe5b5f8a121ee6344fd21c66bd6521f34d4a418b90dd54d34e3262ebf25125afa0a94d747a8acbe4cd24a5abf53e2857a126fd2bb2964d062a4655f26e85a332,
  0x9a29c41966fd6499544c82d3557a585a9ead11927abf53594a6e2baf919324dfa82868c65622c4d1c4858b4579a5bfe8e24a869129321ab385c8464a321423d9,
  0xac4c9282829f653d247ed76523f66a14e7dca48cc942ccd352e4a829f69aafc92d7e8e1f634ece55e97292ba86941bac969e8ec544192620ab9444fb60941415,
  0x2271d4942330559c86d2dff291a292c2c6993a465fa5444e
              ]) (by decide +kernel))
              (br 161
               (chk 8 5 3 2 4 17 (p512 [
  0x99376196c46525a89ce164652547480a3a455957ac84324c53f60242deb350bd5264a5b4fda0be6961eb191f34b2325a93716ee6afc247a8b5426329bc85972f,
  0x554b22a94a23212024569612757526b67b2430b9ac1c94abe455074057a07e9bcc2464f69317a02e1788fa30dc528ba449bc49519849ea7e89b8a4815091a9f4,
  0x8452c505563dab57357616ab88ca4aae9130b84a42bf57c0f63e6aa9bc942bb652d521929154866a5b858e67dabf4753c4062aff2323e466c54adc84e64a480c,
  0x12555d51197190f992b068c95d7da27092b69ac
               ]) (by decide +kernel))
               (br 151
                (br 165
                 (chk 8 5 3 3 4 15 (p512 [
  0xa56d494648cdb50124213e5faf6028cd64358d14994ef57e88ca927ac848691aa4ad25251929da6526ea80bf6837306f598aca4e1624a930c93d64286d562b07,
  0x329b92145541b2a929311d8a8c54f89e2d57ebd3d859c04378f945eab1565e2c82a329a9ea3fcf53e55bd5886b44f9564f5608f94845d4c5ad975aac0453c662,
  0x41afc4f10b3794e8089eb32024961669a7dfb3709f41a2a2337950468be57e55ca897a52987153787ad44f922e24cb352c548e1bc315fa9faf9213f48ca43492,
  0x3f47ac850186af47ca822eb154861b571f280a0a2a642cb1a28597e4a5ea3061a5a602304b942e4349135474f580a52544c12a2b68d6a72a26886f438b6de525,
  0x3f5414d4f9484a09fa90c350107e9a7598a98a4d4c0a7e02
                 ]) (by decide +kernel))
                 (chk 9 5 2 2 5 16 (p512 [
  0x52e69ba427b4f86f5995d0d386a9b2945c82a02252f53350141683152e654c84275513d60a69a13351ea8ba4a49517aea4337ad95d66c3784f96e6e8cc2626cb,
  0xada348aa828cae61222b735edfa495192335942642930d1849a692a2a41642c3121454c2414c5454cd3f52648492a33095e9ed3f0b1321eef615a909bc6b2423,
  0x4c9bcbd93c1a6c12d884b44fd37b0d0e2e721454238495fa8aa95092ccde93162bd3d91945d15085609bcbd17a2ab15ad9cc1eb4155d357c8f9454cd3041c4c1,
  0xdfa1ce122e5099090948582c90c17e9a68495223309484769937915424990562da4cb302837b92a26fda8a43a32f648486b4517498f920afd698849521da4c73,
  0xa0221a42a02fd42692494ad41c84d05511fb0122aa890941602545017eb157a7b1424e90a0ba44a857a204cd21532425070dd21239154849bc5cd12828b95155,
  0x164cdc4695f4e8f54f90711aaf9124f93b0948452bf52624d9359afc9489d294de1862bbd462a2a6f538a53f49d162835f8bf22a5f9bcc343b4c1be528a91542,
  0x27c4553f053245e8609262b2cd926f14d8282250537a4c9f26a472ddcc49a0a8098a22b054fd7c629fa5e8f5484fd8287a9bd0
                 ]) (by decide +kernel))
                )
                (chk 8 5 2 2 5 16 (p512 [
  0x117f37b5af629c8aa525fc4d414dee632e424d4c09f65566aff26a8aa0a7e9293057f1324337a583e47cd05fa84a43251518485a51584ded4b8c94b90cd61747,
  0x42bf898495563d47ac95134385549c2c22ef98587b2268cb0492a96029f13e0aea269d3c68a9efb0d1538d65fc86973726a4d7060fb8b91784d44d33f48bcd54,
  0x5d5ac895f95f56cbf0f594894afd4f29f17ada335119a82d5dfa554fb4a6424854f27c1ea84d457f0bb990123351233094848496a212cb8ca3a9090c2535185a,
  0x29f4388aa175166bf492901465fe183014fc866b4b1fa61ccd484fd7f8ff454fd5fc4ca7a2eab917b5a163ed1d45c526176b117ada3351232b5a23574f8f92cd,
  0x7ed6c7ea12b5cd43e55b3793e908a49bc9f8a8f55cc28519305faff48652196b9101285827a8ff3d50b495011a
                ]) (by decide +kernel))
               )
              )
             )
             (br 189
              (br 157
               (chk 7 4 2 2 4 13 (p512 [
  0xf34c174de2589e89a0c9514a414f92e43fe0b1953898a329f4768214f2f648649ff5f1a74f92a4e2a141aea9aabc555152e1623282bfca78b39bdfea742e8efd,
  0x2be44464a9587d8289f23a92a95f207b7fbd452a0af953a0f4f24aae931495fe495234ac92a636514ef9af9254ae9f471324f87b34c833090e66829566174f66,
  0x7fa9d410a79295d0d3988bfd1a965e27e0ef52d2a8aba23286d9e825754b9
               ]) (by decide +kernel))
               (br 163
                (chk 8 4 2 2 4 14 (p512 [
  0x632af5415012e624b016496a5cd8210d49cac61abb157f8bf17f2bc5bf6972f25e524cd86a0a2fd0dae8c50cd5ec36ae5050d63c698cd958a7a5cbc66d7e2b23,
  0x53e4fd8acd71f0b2bab4a4a3f55d0a58ca83158595155c506a2abbf43f63298c5656256326d31555c98a4aff698c9334a0c3486bfc3f63256d2b282c38ad5ee,
  0x918afd3344ae827da4b5b2129adaeba4ad351419aa5715a5c5c4949ac56a2ae90954716126a58defd2cc88b023f62aa5e6509cf8414de3dc54b3424496a2a59,
  0xa093156d621bd312c4c38ad7caf97e506a2302bf8a8a8b33113d6139f2824c459d76125a4b11be2b4f0f5424d3988fd9a92b4d429662a09019ac544565709a89,
  0x132c3c64446caa0d44a8c245461a82ac4445fe434c156e1256d31
                ]) (by decide +kernel))
                (br 167
                 (chk 8 6 3 3 5 11 (p512 [
  0x2d75571fe21b315e94afdad9113d52f19a1fabf888aac26ae4c5ea932ae65a6a3f4c998a12a71fa7a905424829bd8b1fabf499054254f4920a2e5fa84d6e2b2b,
  0xd8096dfb4b054cc52f19652941848fb7ed4498d76b622a32d269294e7ed46d60cb4994f2f5ad411f217f019a98a494f54065efda5c5c24d82c28d398a125048,
  0x449891582d74a088653a3b57202928f95e9695295d84b2c658f9405052ba86c95261ed4e5cc60d5cf5292316937ca1ac52322957e4fc049a9f28689f60aa2183,
  0x1310f566a2a4251522b355ed
                 ]) (by decide +kernel))
                 (chk 9 5 2 2 5 17 (p512 [
  0xa27b62917505491270d808f5464869a2a497d8aaca127195f6a2c59588a8bf3da4ca7c5820a5fb06628c9f3150968c9193d91941b149aa9298a3301b9bf6972f,
  0xa70b29a4acf2318a78987ca0b7320d415462acbab8cd18a436d3013169592598a02f521a92ae6f90d13e44352643b4d519294110d60cc4a0a1b258a8931f25c9,
  0xcbaf91513ebd12c772828ea4c9190d8aa9c7e89ac2513a8853d35318acac8aa563f44550d30e266881bd264fc4dfb4120a4696aa0837c24fdc5a1b4db98b93f5,
  0xa92d04b49095a6c2d3292b0e6e16504a0a2b65282f59587cb4c8365d46ce26b651faa0a2a9a8c5a4d445669a8495d282699a2838cd62dfb5162cac4ac6f406a2,
  0x74121a33a3a6590d3d467a0a6a336465055fd255911944d624ed344974264d861632aa74256532cf50f54356185997418ad74c091560491d257e665a64156922,
  0x12027ad06a24ad23135c79967ad44aeaa24c47cda5255470231627418a94929351085c26ba60577a8d0495a4a2a28ed26d218b1549682d37e8bcdcd252e634d9,
  0x13336b653a835113f578095f55c86b3480c5c1ecab80a2ec194f414ae2b23282a685eb4d4d506fa19a7c8cf254351d21a82d0535628cd34c929f28e9139ab150,
  0x5cad8bd32d722fb2b494f9a08cb2ea2829899b5fa8cad177faae0a762986648939abfc9ac5d2b0f58bd7e2b4b1fe53a2eab8bd52541106cdad949505171564d5,
  0x1faa68506127ed458b5f15b5f94d56c7a935add7e2b07182b3853ab7415249aa0eada8309a8bfcadd
                 ]) (by decide +kernel))
                )
               )
              )
              (br 165
               (br 83
                (chk 9 5 2 2 5 16 (p512 [
  0x9173ca91a2c31932662a088343452b1653150bd34e2a94c85ea4942750ad13d49286b8ba1a314cb3d54b152a218b7d4946496b0b0266b378b5173194fbf6032f,
  0x624c482c658b371a245ea25b5af23286b148cb062a831570a160aa29330cde698b9a331541d1c1a6c1529921bc698ed0b509739dca5fa357494c45eb14545932,
  0x24e2a575292c643479dbfcb6a7651e4a4c4a54a62a2b51d25285c35a2629215045d6b72518a8acc48ea2aff1a26096a62c348598aa48c54ee62454c54ee1ad32,
  0xcd5290c53f653178a94d4547ea03315052b16a4d5a23f5927aca6424a53514132603159183d4fd3d87b4983db24f541c5420c373d92615815bf69f292524c535,
  0xa8a8a182a4c8cb2ca8a7c658d6345014a8954553f177ed3ca3972ad9ab23220b4754663690938cae65611a5acacab50cc918264a3b051ac959488eb14c951c7e,
  0x157318587904c7da5602fd2025062a4acf25064218262bf5154f890cac80a2b4130e8f5f2024692b829174f9294550512
                ]) (by decide +kernel))
                (br 133
                 (chk 9 6 3 3 5 15 (p512 [
  0x188bbd60e930f9668c1545250a67b6491749562b31eac38a856d24a1126cd0935ebe45b5f31526e4c5490f77d4dee6fd2028c8fdaca6f5708ade5a7b9ced3f2f,
  0x17b98949929330d173d5823d5652d6a2b31651eee64deee30c5f98777439214953709f2959d0dfa0f6d30de8b917c7aee5544d4c519b98b2a74c11ea98b2519a,
  0x21e0b49b9949274c121a7ca0acfa4e0e2f47cc968643501133294dc54c942654a548dcbaaa2530c57a8b9b6c5c305865fa2e34c531ec5fa666e8722ed3aae505,
  0x2934373e4d5312f53b4cc868e24c8ea27652637312729092da60298bd44a4b33d926699314757344d3f8f9bafc4350155cbd4c5324c692202988c186a6a990d1,
  0xd13dc75132e669a4c90a26d78931eb2906f49e3c6bdfa8a8551fa8aa4f1f3522a3d5663f521d7d062e1174c626931ec4966361113a0aa23d6623e5999ac541f,
  0x13b
                 ]) (by decide +kernel))
                 (br 163
                  (chk 8 5 2 2 4 16 (p512 [
  0x1908b9bf58b8a92145490a2a3f037779289bc0492a5241b1662e02fd0c124c9d1822b7ec344a6823266f4ae4b155f8699ad86203194d46189d304c307c55672f,
  0x54fd69890bd4aeb26939dbfc868bf908f58a8d14845fc55562fd664ad35256c7c5492c862e4c515918371667fc54fb3f6775f2023454140632434669ea1fac50,
  0xfb496623ecf59d93167e5715262948649a3314a4ab9fb214e9823f515498a09a22c64293958fd454c1115469873519662cae2e44c34541958d144e428aa4c1e4,
  0x89cc51917a95a2f371f298c949aa6e8bc0445deaabca486a2e7a8b144d0d173354953148e02434fd3d653210f989a462af133d6522b6b6c4e6a4d4
                  ]) (by decide +kernel))
                  (br 148
                   (chk 8 7 4 4 5 16 (p512 [
  0x4d836481ee629320d32fd0ee508f93d47cbf54349c857e0566b6187ad0c52952609068289d986c14e91730602fd089274c1545fa304cd7c865c653182c55672f,
  0x692b829191a5057c8ff304f5334a9061a7a1a8b8ff5c99a54a64464de82b25fa20a69a647ac5c435a6a1b4495a828bb264224cf5334c90f645d253d4cd4984ea,
  0x7f8ff6696a62aae2e11760ad259cac34ca7cad267aafcfb9b82654aff9dbf4c7943498d69a8499a71744e6e1177e9a62a51744d274122e89cd4b3cedff210d38,
  0xabbe491893325ff050a4a65262aece56c828b992886b04cd4c8bf648a5325529330c649ea324cd5face9e1eabf3fc7f95d50e3a7c93264a4c5f9fe3fd864ca0c,
  0x69b240e3515893aff2fd3b18a618b998291afe869aa7689ace
                   ]) (by decide +kernel))
                   (br 73
                    (chk 8 4 2 2 4 14 (p512 [
  0x91971722f071414bea222ec94ebf41bd928c87e94a6fa897e4653af52562e45fa85fa80b4c63d8b978a1af565525415fa7689be42c31934c8d2e58a66a7e4b15,
  0xfa7ac6501978f59590d4047d44d075ae8219c9d18a698f57e94abd2860def96496ccb055b24c580cd52b8b87fc4d2f34e621737ccbd072ba839fe89d0676434c,
  0x7ac64c90fd3d6d25ccdc689927acd62e32cab4dc3da5ebf3fd323fe62284cc9bcbf0f550e33510f532e5e7cc5cd309d2865f0719a2a4551e5729f92c84434529,
  0x2e4ab4284c9724fc652526e4fc34e7510615a4debba8224a68932bf504c91ea50a92628ef1997937899374d41ad19284bb2f31f134fc044d6267f88ca94b1978,
  0x4bd3727468bfc506570d173131731714a508d136972
                    ]) (by decide +kernel))
                    (chk 9 5 2 2 5 16 (p512 [
  0x54dc6589f13f5f358ae0bc3d4bda89ac4fb2e2f2f0d60766595c6b4f99f4c4f555d663f4872ad317f827d872f45f1e1ec7c99a9f2ac8b86f599566bafc564383,
  0x868c95f0d643d3d1762cac439412e8b9ca9f2465514c49f3e5121ec832f435a7d8a1924fda42f07554716a79ae032f156294ab35cddfa41cab9173fcae624d73,
  0x95cc62b5b064bee027a9f230e6219aab27c3d69e21c9f9795f8b843cbdf26b5290d4c44065e4be62f51a62bb2f35c144689f8bbe6aa14f8bcd6d60d13d4bb011,
  0x35559cbc21c9f97cac83a427c859997175765e1f32f4064a20f010b72f25e4fc945f4318213ac92f65e292abbfe27410f5ac8649a66b61a82192c3899f63f505,
  0xd137e8bd44d1726295a6eab628528c530cc98b90789c04f9192ab9423e44e88d64bf5061966b16a928c11ec8e69d553e1ac9f6187a9ac42942fd169ba98246aa,
  0xe898505664fc1e77151ea0b53d62e86cbca8a6325549a625ea1aa4d39b8f53e45e8777a8d15aaa483a6ed39a8bf50d411ab305af8b8b386cbc2ce5f370875fd3,
  0x257172623f49f3d69e193413e62
                    ]) (by decide +kernel))
                   )
                  )
                 )
                )
               )
               (br 171
                (br 157
                 (chk 8 3 2 2 4 14 (p512 [
  0xefd12986a2259d59428d163cff22286aa642d312653a2a1fe9329d3a1628abfc86166f53f4b64a442bf4a748da74731e838869eb293448c8a969c84a0c565f0b,
  0xfea220a6f0c9a096aff8a93159c49a32ff4de52257516aca087e5995d5a54f29232a08a70a715b249f4195d232b6e4d8a132a0a4c56551b6a9e539b18b8ad7e5,
  0x6496a7ab44f950d352322d96d5f9074ad3e11aa1d06b61832f538b550453d4ec9828a721aa79415fabf2f7cc547f9133
                 ]) (by decide +kernel))
                 (br 151
                  (chk 9 5 3 3 6 19 (p512 [
  0x15a612c89399bc4f0fd3d5828761837a13375983469b1920aa0a6a849f25e97366c8490a262b35d2a5824054a435f2fd4f9195042384f904849866d2ddce2b0b,
  0x6ee62a2a49a25b22a7eaccc3958849092d91af9335971332a4695d82a6a1432944dfa196d3908d30b6530733360a274cd43642099326db2b1337363dfa6f4982,
  0x4a5fa29d2182d3498a127ecd62a20b09454bf3f4909fa8a8bf29d4266e8c9a9792d9a63f50532d4266dcc4a5154996612194b4d4f93015a4cb35fe2e8f2b07e9,
  0xd8b150aea962a84cd480a3a406423d5318ad45975b26aa49353d6a24249bd6d0d7e91d1ea84a0b2121261949314c9ae88cd354954bf4599092fd26cd94814f19,
  0xa7aa4242a025445fa0afd48462b4f023f5352359b1d21a98880d3547b694d505057e8f953d31a88c33f4b0cc426c366b153d9294750129f6d1eaa3a03210379c,
  0x9309456da9ac348e068a6e9386ca5a63f509109629fb050b35a9a284a62bf131498bd2958ad38e8d31a65abf47a95580a0a1eb2969a6b210795e90190c8c7e97,
  0x84a2af921a9c82a6e5f86f0dec91318a89a9bafc908877e93522a9085b499c61224cce13580a6315a8a0c1f8a7c9acc564d480a62909019ac541
                  ]) (by decide +kernel))
                  (chk 8 7 4 4 5 17 (p512 [
  0x15d1a877764f3e454b51a2b12cebf2b21a948ab5948d21a949624373f0957e576b5f89311586aad21132cb2ba90ca5ff4718350c60e3d0926aa6b1f199ba570b,
  0x5231577435fa19a64c162b5ba79373f4829271529ebf2b05b67cc595884b27132128a9ec6b62c9aa1a66a42698c57ea2a1fa66a2a875a90250cb1414d30d3485,
  0xb64055f53d1353d0c9a834e135b9ba864575e24c5fbf4a72b27aa0a415fa21c6f3f57f2920a7a905234c3648b10b655c15234f86f5dc875fc5498a6e4166a2fe,
  0x58aa7aac0cbae9bd8a9f0d18085faac37210a0d3cbf80a27152190125280952505018ad3d2157d4f2322ac59fe898b63d817c048a8932428aaace70744c80cde,
  0x2025fcdc8a9159a9a606f4f9565b658bd17e34
                  ]) (by decide +kernel))
                 )
                )
                (chk 7 4 2 1 4 12 (p512 [
  0x8dccb9a9f2b5ad7f3713e0a0c559695d3d4e34465a9e8f2309348cbf3ed978a8a78a9305eb152427eca5fe85843962ff1f2829734ae4241afca7a385fc866f3b,
  0xb3ec5959998a8224b51b5c2d5f1092ef9f1fa84b468e5355151c8aa8ebf29c9fafcac988c9c162a3d53ea88fd11522a42d25fa935fd3c4ad6b84a4209327c7ba,
  0xc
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
       (br 59
        (br 143
         (chk 8 7 4 4 5 14 (p512 [
  0x32a256cbf391a2a9448fd31e378bd3d68e9d53cf61a333918f54143d982fd03059a3cc164299ac43d4fd608ab2c4da484b120a7e8db7b3da7536182f53f57e4f,
  0x6c56ef6abc8c19b512421bd6d4fbdccd3617260bf44644c912fd18658c86ae314b133aac415928c905334957e8a3d04c32c6429b95e7c9989d7ea421ff5b2f87,
  0x505035bd189b2accd06f0533826ec685ded47c3e0caba66a0a5ac78933d848d5b9997ba799c4165a7e890d74a9335ff575592d2ad4755c1cc868f24cdec6eabd,
  0x85593a4483da06435b7f8b72ac7bc5e8eae3f4731faff20a80836c1e427eaac7b2fc649524ad627ea029b339ac1ba164c53d656c6216adc34ff19aab4f8558c3,
  0x27d0b2c695e4c9689912c86a7dfb572166725a908ce7b12b4da1620acd3247aa427e8cd398b9334b6ab186378c12a4b14aa6c829ea2ae5a7e
         ]) (by decide +kernel))
         (br 39
          (chk 8 9 5 5 4 15 (p512 [
  0x61ea6d41c649a285266cd9687faacad1ed0b7e87ab4505266f91a22ddf23d95afd4e8ad4b4fd42c358f69d3a82d95c870ae43b2c7b07191a562534f85aad128f,
  0x213f62f0b3fc28e8bcc617335fa0c3e6667e89dd1d5b15b848c57a9fb337fa6c91a56669472b49bb492321ca4a569a9f34741c66bfe661b4f92343fd56871ecb,
  0xfd212426666b10c859ec2da663468ba8ea7ccc5e9ea2669d2f8b1274db230d24690d415621a4d12a53a895588521cf6ff2fc0849fb61a38689b5
          ]) (by decide +kernel))
          (br 51
           (chk 7 6 3 3 5 15 (p512 [
  0x8c8d361f7213f47d9fb5b4ce76ff0fd858f6bf1362fc4a97ea931a160cd5e936a92e526126859b40ed5f3fcf23fd074accc5ec8c2d99a3fca942d0b2d3f5568f,
  0x10a25464af4d67a9830bd4f0bd5890ba39992d62e2e0b72ae127ed2cfb090d6d173d4d67dccd263d87da671741857d57808bd3456241e7b3311d5ea7a829055
           ]) (by decide +kernel))
           (br 207
            (chk 8 4 2 2 5 15 (p512 [
  0xe296c561d5709dabafc264c3abca68e52d878387c8c7a5a932975b51c8ca1a7cccd8a1f34b948dc7c9366189b4e91d498933f4cdccd3e54494d6d335fd5e9f2b,
  0x3a6f17c7f94b998ff52c7b21a7cbf17e829561053c97ec584a3c478e623cd69b1b8cb41d4711e1786f484d6a38df0f230fd4b53d4a4304bf7e9f3331564d9ac6,
  0x4b1bc5c7f93e21ab14147a8f64fafeb60f6bf1563da7c9ae3e9617a7a94126694942d13253a4cd4158bfd479090d3fca7a8f8f14fade8e5a4b4d10f22f414315,
  0x7daf647c1c252932f75b28f071baaf4f09f51c4cd3e7fb2cb181f9997b51d33378be4faac7c8d64fa6c3982ac94c551d3317e6b7ca0e0cb4b60eb9bfd4f27d57,
  0x2ac506429ae8d4bad889334c15fc55a7c262ab494fbade8c6eff61c
            ]) (by decide +kernel))
            (chk 9 6 3 3 4 17 (p512 [
  0x6cab17a4c5396899282bfc43662a0a66bf58c2421a62880d2cde5fd3eb64eca5ab25f8ffd1d3d079995126d073fc829fe83e8e532d1f2256399ac7b5fd1e4757,
  0xae7616e26c6b5e87b1ac9b4a826eb6d11a27aca48ea0f334e90d41482b2562ff0ff4f8bf416a23e48ca569f8e835c14954d80bd337fa7c6b0eaaca6c7aade025,
  0x2c5829b0a74b2027a92d20e7ac851d5590730537a37f88097e2030537c8443682a788119b672fcf6305674da4cc5d1c2fcb73316e4fc2c59dfa4b52157c9f4cc,
  0x65ac520a26dfa94a747c8937ec2e5621b07af91d1fa23b095588ea9b3342e1b2b4f8be42551131535fb3313f5b04d3588610f1e57c7cc447cc6527475f83b14c,
  0x635ad282d3d566f0829e483b358a19a83cce020c52b4b9a7cadfa8f256a7899cacc7c2c2923e49f26984a4c2656b9d3c86bf2167eb46324545564d8ad7e8ab2a,
  0x8688649d7c55a1641466c35fb4f09f26e029489304399a169f13ecb13ec31d89342c9f4855fc58c992191a5699d7c41e6
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 143
         (br 79
          (chk 9 6 3 3 5 15 (p512 [
  0xc35372e6bf2b63d8fd3d5061cc7b4d9321a2bd15ac14493c2c672998b57fa6e2255656d2b5fd5e221f45ed824cbf49c932f510d4dd3960866bf69a98d5e7b21,
  0xfb3711253bd49e21b0b57ca92b665a1783ab8a920ad164d631a2808d141480b366221a82b44435a27eb354b5717a17e8920a9568a324c866c15624f308cb0cd6,
  0x5b7a92b13b868ff98a5688bf44ce1aa92c49e404bd88ccadfa889eabf2feb1202a4a570526a1b50d275964d9115590d44656cdc3c54858868e666c149da66fd1,
  0x9ea474b1608b1989863242d3311abf1a258a0a1fe86a6d7f578093913155a6e8b9fa86b447ec667b2d10165a2220afd1fabf4bd8a22f01444659564313673669,
  0x6922566153632135abcdd42a527261d337f9575f4ff5585f9499ce1d3355e6f3112a98a0a7e80bd5c4f16246933334bf2c6830d11a60a62fd16244a1b0568868,
  0x280e4c7f9492662243602cd0a4c4501257774d6ae73222828f58c89bc4726bb93c58d2bab8abcdd9a4649e4e4c53349caf466c15122fca7a1a9acf4f74d0ad31,
  0x4ddbd2b0bf4162
          ]) (by decide +kernel))
          (br 149
           (chk 9 5 3 3 4 16 (p512 [
  0xa5eb2153e1ca78c50bf594d2434a6cc52d46888aaab94663a93242aaab696a6dfa33483a544aa4266db4484df0d7a8bba22435559ea32fd1a24851586bd54f33,
  0x70de0aeb94a5fa20a6f6590d0ce2ae6f15f26fd252868c93d4d1cac85361d44c6ae7ac84aa9313d6421fa8aa4cb1afa9e67559152c4415924166224d939d90d4,
  0x68a4c7d27b0d1ea3d4a4b054d4c6ba3d5532153886adc3d46f8696d254cd4c5fa3d466a62fd131aaa332135aac1bdfa86862c365e9b1a24a8d13d50d90a9e735,
  0x8d14a66244bf424cbe378c31bd72262739e8f53355d13168a4c6f1eaa93594d4c547cfc85564c4f5434ae92933bf4ae8b16686f5a9052ad322a587214d822531,
  0x89b9d87ea9e8e18c589cc8286796aacbf21a434ab46a6e9e4f21aa08575fa96cc541a7a42a3e7c868c13442b5a24cadccb7e9594c4989fad1436424c4f543449,
  0xa713d7a905a7aeeab20b2f2fc344debb87e9cc635397e3f4a8a938f19b774d
           ]) (by decide +kernel))
           (chk 9 6 3 3 4 15 (p512 [
  0x12624e498cd6aa91d2421468a24c246cb43465a5fe43410f290962474df3316a7a8d13d65a53d3c2b765505fe8594f470de42c8d1363269aa52c7157ec5d564f,
  0xd826ef6f52f68682e9bc6b6881d996794d46b18298b467a828993052afd2c61ea4b32c95264858e665a744ed5b86a6ef658d0b8bc854e4356f2aa8ea2a9ca475,
  0x3bbd8c18b89d2a4314f6a526486ac4529825497a3f4d17f866c144092a6895afd4e90520a7e8f2a52a5126f1a25484a9a2a52a51234562670de5dcd1b1a47174,
  0x5589ebf40758c254cb8a9210de2f9e46b182d11a260996957e99d4e0ff7ea6e456be670dc5dcce1ba0f630bf19a678ac8d37171fac383f4f5ada9f0b1217aa67,
  0xf3b418f53d96f32c671973b53e3c1f861e9afd8588e91afd14fb7947bd8a3aaafd436c70b4989d24c1ccceb120e44a542c53733c850d095528cd37a6ea3912fd,
  0x1212dcc528286e7d2f242cfa1a53a5f632326480ec38672dcbf29d7225ecb7f85b97e5399e6291cec339ec1aec6c3a762dcce19c6b09099d7
           ]) (by decide +kernel))
          )
         )
         (br 79
          (br 139
           (chk 9 7 4 4 4 18 (p512 [
  0x909185a965a8ad576665dd3692b365b6f2e625b6b9ea024c44190f3713720cff27a6e6657d87266afcde5614c431337ca624d8e61bcdcc3cad561964dcce4711,
  0x2b3521680cdc3061b2f26a7dcf42f5f24d6027dc56e64242b632c109518687608872c54ad129660a2a5898b999330875297a3049f0b9b9564cc7dcf4891f53af,
  0x33a48acc04609973d1774d61a92b344288165a1c85a6652d39545375ecbc8c986020666556588185b04a5be4862041fbbc24a4ad66599f30e02929f715c08405,
  0x10b13ca5a5885bf6731d454156f9345fb2518229b01848fd3150e6687e99b4b8acd45650985cbc6185b2aeee5357718301464869fe3e5573d7e8b1c35773fe2b,
  0x6bf246bb9963f4b14542d956bd086cba4ccc9aa669b94b4cdff8327e1c8ca6a52d254d5fa203254d4ad8a97729a30502bbc24456027edb6663142973d408f2fd,
  0xf59b091a2fd2d67eb2c4e886c2426eef6b2f685d8efef99993c95a9652d2b3094b2ad0b4af26918ff52d6b6594b2ad2b1279306399abf23a487fd2d2bb990908,
  0x4c106bd7ea5b4b8684a96a435fd562ceb9bf5099b8d1193a7d8ca59f2cb538ff4bc858fd3ec3b4194f39d2c9b885d3cffa4d8f0648c894c42de5a5e886cb52b2,
  0x844ce5ecb266ab10d26f2d858b9a9f4b5ecff658cb1cd565eca7c2d9726e65cce564329e559fe18a8a9965ecd1958cb80a4d0ba5ac79312d32e6723106969966,
  0x4348c9064499afd484298ae9bdcc58d2b22b4b869634ce6f2d2567da
           ]) (by decide +kernel))
           (br 151
            (br 153
             (chk 8 5 2 2 5 13 (p512 [
  0xa1e4689529a94a1020fc552d475824548a98b5d5891918aa55ec347d915154952c481224b69d7cdbc4b5418686089f21242f57d891a3ad109f1524652ac536ff,
  0x32909f27ed9eae4f54b1268ca4696a7284912d129ea4a2a45502f958c346094922a225a257d4b4951d66c361224a9ac25492749a9a319968a0c652511560a75f,
  0x6293d577ca745e9097e9f26587e9a2bd32cf21974dd6d0b52d9a21290bd42d88594f2152b447a95268a925ebe45ea249e32c5b17b2116990c74538b74f42c53a,
  0x18af90f98490b455ea42df64b5098c93c8a9f611541962
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 18 (p512 [
  0xeb4484b346887ed2df2a6b1426cfd2f5f315928b0be4b4a4a7a8869eb5b84c5421aabbf6767da13192ae8ac7423b09ad9f658e33390f93062a344fd8ccb67b6f,
  0xc47ead2505f29ac549aaee42df63f6d3390f57d96a849fa16967e1a5aa130b68cb63216b0920a3edfa84d45158e8aebe44dc9d48952569865a9695887b848bd7,
  0x7fbf6a20b14e55f95ac70d3fd1901f54f2b869fefd4b67a5a42d61a7a96984c66164ac53563566d30d90d5c7e8fd538fa5a612424c19c96258d4b3ed092c30b2,
  0xce65716a969fa4952d3f67b37b18bd12585cb486c849297b849829691590be4928c18a90b9b9fefda593c1848d2729acae1a7f90d8e8f5969051fe8c9ea8ec24,
  0x432df27a8f55a832d4f0d8491542436c2e5a43486c5643610f53062aff13a9d9622d2908bd2c465cf4c5b3ae70d4d969484a73e53b318bd2d61609b3e61a7fd6,
  0x38482f5f26d2d62a494cd3d482cb47c9eb214e83d62a68d6dfe5a4f916a90895224562d58a2c521304db0b0da62996b4a9c456169da348595b5a9fa4eccb53cf,
  0xf5224de42f92bafd1212d6124b42d5064cc2da226f0b455fa121859214362abd0c59ba1ab17cd2c18abd596129684962af94e9037b2969093d689faff0a73152,
  0x4b616a904ed862a4
             ]) (by decide +kernel))
            )
            (br 145
             (chk 8 6 4 3 5 13 (p512 [
  0x49f1553d3c928c60bf53eae47d6d8710e31ccd8a0875762e0232cab0f95892ac54054e1f27a93c434a7438c73327631f5bab84dd5f3f0121a404e63da764337,
  0xab7ac04868c6b115552e1a52cbf378c63e486ac309474ff278a5c373f2d09abe4f527855a970dcfc566655d33133aca024cd570fda41d9368d18a0f540a0af93,
  0x90e1301abaef5b20258a3a65e122ac9bbf82d9375bbbb17332128ab3e29658c34ab15db4c26ae0f92d62a4f17d3461a2c61357178f94745591b4b2a416ccbab8,
  0xd1285563d9960dc2f1ea62dec3dd2c9e0de4ec3abd6f22d4b10bd30
             ]) (by decide +kernel))
             (br 149
              (chk 8 5 2 2 5 15 (p512 [
  0x39fb19ab9354b45889ec758244c245de6719a5892c2d3334253e66bcb048599f26b4ba790b13c85e4d770b69d5fbf70e2af5f266426ae296c1538894ecf64337,
  0xe95b14dbbd3c9e2727ca670d4750b14f4edf24cd0b29d3b3d6228ebf462a16408c542d8657cbf3f44705fcf4e71d13d9ac358210258c450b44c244cd0b426b2b,
  0x2a23ac5282fd4e4205f3152672db487ca5499d2d054694b24d0b7dc34205f2449312251a2a4b12d24699a40be43349ef58a84f315571099a8deb0a1b3396aac7,
  0x424a51f284c747cc642050507c4f7c8bd3f633151334e5fa3f4f930e0faf52d8a9a29d1a2968f92c6
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 17 (p512 [
  0x765a132d12d44da23332228ccf643577f840531859f34b2627dc94ff44519052da3732b55db7b261b8d1576ae52c8894b8593df67fcb47f849b0eff80c866f3b,
  0x6a46440be4b11f2fd232b586c561620260bd4cd0c3c06670d4144cede66cd440488a32c1105809eb35b7cb422b194b6de13c9b99bf482ab69ec844d498a6b115,
  0x2c50149bfe32156a5931808f59ec747acd4589834114e2a4fd52e662627c982b129c9ec3868982c38de02fb90cdcc588ed7427a06de21b15ad862be50113b1d2,
  0x6964f4c57d9ff2d17aa0a6a50932849337f85f96f6532ca0af5f27d94afd928d10c52fe6a5eb047acc44cc7c90d68a1c7cac6b24c6963e5014267b2d2c6a598b,
  0x9557a5a543451e4eafc9ab3616132c1999f2fd8e8fb13d629ea222c51e4a9244a5a6688af616f93fc4d511859fe1e4912d46e7b17e2fe6195b59b786e2ca8d4f,
  0x95f9013fd9a564c34053117afb7c8cd9a8b5334589f68595d0c57fa6b5719abd80b049e88199be466880a730b424aba0349689012966a565f32d12a07b4c5a21,
  0xa36f2927a9a34f7d8cd55d2113d27b568f22a5a9624c45b29a1d5614b1d49484a4a44c04809fac389f1524a8e8c58acf4109a2b10b1abc8536ff13d68a022a55,
  0xf94548ac367a270de5252620c0e5b4b69969d1068f2784363ab11e44f1b9a74d48eab203dbc4fad880c349d0d113d3a86c76eefb044915315eaa593c039117a9,
  0x232ab2051d131474c29ebf42f5ea7e850d74b130c817cc547c8f9455fa30a61902f9334b7ac30955d1db48
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 139
           (br 151
            (chk 7 5 2 2 4 13 (p512 [
  0x9454cb539730849fb0b68a1d864b5376f1fa5097e53896c35514dd8c5bd265f8f932d36212cb4749b1865e9376357efe434c32fcb7a5286d2421a4f84b2ecf33,
  0x9b1365ea5a4f186671292e45f7c860b446b6197e15c254c15a44f7ed24cb53d2c8aa12038546934b4f50
            ]) (by decide +kernel))
            (br 167
             (chk 8 4 2 2 5 14 (p512 [
  0xda6e125a65a196932f69b7e8cb52452ccb809012833d435622851b092d32d19646936fd43bfc1a2315015ea4d0b378fd0fd4248aa134b85af52d13735a6c9ebf,
  0x9c5692a25652cb0ce9b7ea4c545f23696a08d86b458a4f4cd58c5be1a62a44435a2b5948ad18a9b2ddfb2d0c549949b78ab16965d566b51c5ec60a469693292b,
  0x55a9e963ec7c92afd2d6a5cf47cb3b2510b849fb35b7b2c4a86d7c8b5404918489518a1b9ad3610c6b41af426d7a202f93689109155d243e51d9ead246af6121,
  0x314f921a558cd3456b0914e2de1afd21242c7ca031551d567e8ab202
             ]) (by decide +kernel))
             (chk 9 7 4 4 6 20 (p512 [
  0x5d0628e1fac4e64f5f9333fc998a0933475fa564f133cfb1ea38dc339f266abe4b55f95c1c2f533279fe4b467afc8cde9b0cb5cd2a9984c926c52e59348ccea7,
  0x23f5fe07aa55fa4cde830888d19ea43013f666b9858c064618a4a99c9ea1a90b4446bf50e4cc83a4624e569be7c3c90244854b151542854b44cd3897f26e999,
  0xb450a4f2124d6e64d75ec787e83f61a390960d7763d879b9093f427b16664dd6b054b461a8497b7c93e5a3f50d3e6930b5f8a526701266968852788551e16bf2,
  0xe52938488916a6596e52ccb84c04d1115254d15598265bf6820fd6886b1cd2aab3eccb4697e871fa5ac2132968d2c83ccd6e4b4fb61817d6e4c8dc3153338861,
  0xc33b2c3391531468cacbfccd571d2027e94a7d8d1112990da66a1a7e92d99c7556ff26661c59df268cad335295abf37a4c92849c462a68866d2cb8a2248aac52,
  0x99508b68595c472192bc997f9be1c6e58c4d52984a5a1828ab34839830990862983094b5225dc94c65fb4b09b949808d183d2cd62dccd477f8b9a5a5870e3719,
  0xe699c75fe859bc57c9a93796a56536e663d734deb231e969ce3a256456e6bd1f32d2b9072947f4b09b89d6898a6ba5d8ca59a31a284cad2d5ea233313a39a2a0,
  0x23a96ace7edbd4712db7a4695880b2d2d5fe6614980a2b4b4ac5770296cce8231462a641bae69d8e8fd4049127466aa43f52a9099a693441ae
             ]) (by decide +kernel))
            )
           )
           (br 149
            (br 151
             (chk 9 4 2 2 5 15 (p512 [
  0xaa7a1194cca5fa4f61a875f8f50874a58229d2937c24fd2fd861930d04756329314a7608fc9ba1abf06f1a27aa9482a12c194c849b884a1a952fe529ebf53757,
  0xbc4995d4e47c8cf291f347828f98e9eb21216305f24e95a5a97224cb93161a304ad081869f59b6481823b499eb294cbf54e4a4948df090d126653211099498a9,
  0x7a86165a9c3f52194d1c9e22a84a4c4f03047e6b1cc5a982677a86e0cb3d6128cca454c56e6a70fb252677a86e4557ac3cfd2c4a4ad848c91ea1698697273649,
  0xb2d4f121576b6a78de1a2bb3d504a8892da59a5ac54afc86c39f0c52c4d61321f9630945468bf54e22abd0ed7e29452b15152c52630c4544a95268a43290e737,
  0xcfd2727dbd4e6a7162264b12b8cb0de5890f0d53a8e9b109455217aac2c32e622b5b42ca730e1215268a9cbf21c7da4c4ed4e6190e49d85726714ea79094848a,
  0xb51928cc54378c112cfb2e4c61f2a7b2
             ]) (by decide +kernel))
             (br 167
              (chk 9 6 4 3 5 16 (p512 [
  0x4e7c1f03b7ca620768f21e135ba593b10c47613292524a6135bab8c14c45252db0a4aabb348493a8c94955d72425199b95794bf45e8b12f4b726eae96c3666bf,
  0x95126f994bf49998645533b09261931555cb6966f2764ee165954962c2cb614c53b8ae4d2619c859261271542d73491f33b2b68aa1b2dbd9151cc4b64c4565a9,
  0xc514e2ad262b597291f294a668e864b14a75c91b5b0cb628d153a247c9923e6f65248ebd666272f55ac54829314e62ac9a4a11e4ec7541b08c350493868499ea,
  0x909919471f264965aec548ace72705c38aea727eca49c93a3ea323048511b3984c155913982cb6ae5ecbd3d496a124550e2a4952f4c17ad64fd998989f23d666,
  0xd2cbe9514b4da488b4c25a22173b56c55b2d2d51c8a8d155b16672babea1b9f828aeced3954509b39153f50b1fa8593c859299db1622b5d1fb3927915276cb1b,
  0x90bdc28fa49c35fa19b09414fd2a2508a14a96140be449c347a9f2192f533666a92662acc33d4ce57d8fcfaf4b8ac2619428ead62a4344d61ab0c5455996c596,
  0x64c3e2e6767064a5451ec2beaf464d762a2c3494ec7aca6730505aaaccb628a4af699b14b7245f2196c51a2a744894a66f5526624648ca948918a5293a4a632f,
  0x62448c510c8914298af41546b38902f91879493af51f264a52fd8a8a0cb43d53bbd93c3d6678786b34336a2a38bebd498cee2a4a44f1ea4952686b370e57d475,
  0x7c8d7770f5c5ab64f25a8ab164251556c9e8722a3ee1242d09338545f2b0c54869f6b0c247c9ea6743deccf90291a
              ]) (by decide +kernel))
              (chk 8 5 2 2 4 14 (p512 [
  0x7a387ea1cb752c2045bc26ae93242a5d1d0b28e4a5264394b09f77c389321268d26aca1eae51c7e9362647ea6c9f7729abbe1e679f0be163094355799d7e6ebf,
  0x35294cc378e6f901f2f8e2a4896872669bab8849314ef0e7cb26a58a93e52dcf8bbaf7114ed2d52f1e44499ca5364f1331fa99d853a2a52320b214cc7cbf6535,
  0x8ac8c8a98788e7c6f4724ad5911bbb46b5cdc84a3a3446babb0e19e2a55ca593348eae4548ac8f0f61a39bc1363bbd97294a16c3873455265dc8490e49b46664,
  0x16752d8724cbdcb47aa0a15682d6d6b150cd41454961
              ]) (by decide +kernel))
             )
            )
            (br 199
             (chk 9 6 3 3 5 20 (p512 [
  0x9683539372f48cff2de2fd4f919fe173b79967da9e5e6321632c9b97a722ddfe17e3065e7da164968f15b7853a427d9fe8314ecba58b723d375bcffc3d9c9f3b,
  0xb833562ff2428aac72f9c89342ca72466fc396f0adafd0e29d1f232c22fd2621bfc29c689eb5790842a4e5a2d4fb7ecbcc65bcb729c86a4a1a3257ed3c1a75bc,
  0xabcbd4f15233a3c29d965f8a71ecce1b86b0de90a9eaf5b3185585e53d6d4718ef7230b58a90b1065bc5485c84b7ac6a7338f94451926e9794e4dd2f29ef321a,
  0x1bca7ad99656ca7a5897a9cabab88f11eab1bc37d1f3e14f4f3ff0e27b2f06eff0debf15684a4253cb54854ecb097c251529eb79b1ea4f54e9ca8f4b1ff87278,
  0x36fadb0e08f84afd1921242526ff3ee9624a8314b426de8f464426b6ff2b6fb12584a16b9cbc9e09e1eb093f65e5f8b73d490c044250d7a9fb2fabd6cc7370ab,
  0x3c376598ef6212295eb292131924229c32d4f0dada3263ab8454f5ada8e7b42c83086c2deaa722a10ca747b2e972f10284aae25e5f42484afc9797e88885a3e1,
  0x619963da3e16b9d3c4d8f55386f85866d848594ed147d8c7d90e4dbfc2f549618a765868a1e5a29d2d4ddbc42ee747087629625f8a74952113dada8f737d884a,
  0x33882d6ede3b10e3d54e5f84558a58b0cf62d9213359663b18479ed0b20c21afb7aa9c3d54e47a6c00d4e2d36147b2c7ea5a32ca78a92d4f5155464a4251532c,
  0x30e162d35117aa4b02526d35b1d88f29c538d66588929d1e10c8926a68a9c0e3f4cf5b31858a6c82bd429d870b2162d2a73790ecb1367a8a78587b6588f26c7b,
  0x4e52117252d1f6f2c65bc849158ca424f9ad9c538bea0b0919715adb06
             ]) (by decide +kernel))
             (br 179
              (br 151
               (chk 9 6 3 3 5 18 (p512 [
  0xe3d586484c33d853c85236599b4ccfd9d93b48c436b6486772942c9d9366717c4e9724854a4858646485c84bea711942d0d5390d465363f4932f93b5fccc7757,
  0x5717c670cea70b16595b4d93c637c8f99ac5413d3a8598642ca730c53ae427a74463ec7dab69b9dbf4212952c4c32a682aa8fd1faa52c5f268ca6df3326e3d57,
  0x9625e95c314de3b0b52b4ae62a3e1a9b09b23d6a62854c35211f29b65a77292420389b3f54ac327886ac2acda5472d283c6410260d04596aabd7a88f32c4b01c,
  0x50515d92da5f3159ddbc3ed7e6191e2c42554e5888c53936586f73b1d8a0c55250cb3edea3d483212d5b14d1869723d4d120e76a70bd4edf2689154787d21c7a,
  0x27a8f53f42f5fb555a61a9ac56b6504d12f50b4d51905e992f586c54ad853ca50b4d4d17aae6fdb1884bd49a8aa9fab4c3535adc547dc667256c3f6822829b1b,
  0xdce6765ed153f52115b42d1ebd18a8594e3b18c9c8ff4a50b90ceccf632520de2fa4cfd17a6298665a3c6199783346bd9096193e164a4525a27c97a4a6bb0930,
  0x3612193153147b1610ae94bd4cb8a98a6f21d3648415cd12956a4c9597e86190bd54e26c46515485eaa7b98d10da5ac252117347af58614e4dc344a53685c84a,
  0xa7b98279da6c1b8829f30d5383e6d31547b2ca8a4254521859213eee6c30ff3d94e9d8fb4995b29cb924a85a42c30964dcec9e27647a9cff31462c2c76671ea4,
  0x1ea2318d3b2768314ea38a0c54c50b6ffad8
               ]) (by decide +kernel))
               (chk 9 6 3 3 4 19 (p512 [
  0x1bfcc1865e0dff5f1366585cb2c7b26d1e0dc99b064f18c53ceca099f1427cd9666506d28f8a9ff4fc38b1404378f60f658d6cc6bf1624cd365b8cb53c26af23,
  0x62e66a0a8f6984d3c9e5053509893d415597e4dc844d97f091368494b65c1c8497f3717e9bd1c7fa9e32c8499d21a5e5c65a028a8de26d7e212cba7ccf3e62cc,
  0x2e4df4f538a716c53b2c7b318c5cdd1517f4d9294de76bf0672dc8f424848dc559bc9ca6a62dec3250965d2eb6ff26a32d3bb497e16aa751d337a8bd8294b1a3,
  0xca0d7e2dc874793e161bcbf16e4c43b13dd4fb4e6674f8a8658be55c76076595798096357ad89e26e8eff3170b90cec3a86f41cff6597e5b8a92f54f17abf588,
  0xafe9b9f67f8ff8c84ebfc60d3c809829514ef9948fd3ec2d480c96de49c342f56b351fe3d4f95f8495730b3fc80cd6df4724a24e1a5966a06e6f2dca719c5387,
  0x36424864a1257ea94c165d8cabdac3d65211ebda38cd0c194a8f2121afd1dd2c4358594a4a16386d6ca3d2e427ece5fe43525087ad8b713e97217dcdc14f4ba7,
  0x3c21d7e63a7ccc8c86e16e9510e4aa66496124f466de2647aa4ab54cc4a8bd92bf4a5a663056a3e4c524a831edfa3b5f8689ea7eca43d6427e8ec869fa40461c,
  0x53937093f4fb12a9e8cebb8f54260e66a3c378cebb9f6bf17a7a90e3d55521d962b28cddcb64260e156d3be4bd21219b6f138cd2188c7d96cde1fb493d4fb5f9,
  0x1493344649a6a4d60315202bb9267a90f2111a484c524dea9b1092ca44a3c6f2de16c5a527d811c1d8b4d8b90c6d11364552585cd6df475fabe0c129df30b404,
  0x14f0f97e915424849fa079adbd210bfb7ac216a3f66b6f1f361928fd455111a34b9887b62e424f14b0b64f09b8a92707b78c64d55b126fb
               ]) (by decide +kernel))
              )
              (chk 9 11 6 5 4 18 (p512 [
  0x78a731a9e8bd8aa3a8f7ed3c16c7bb7a8e11258a67475bd36ff48c5e8a97c9611fb6f0c63270d5cccbb7ac37f09665d3d4e2c27fd3d7316253a676f4dcbe764f,
  0x331619697a7a89d2c42f2d99125b3d0fd4d3ff3e15ca704d2b94f3d3feef5b4dcbc057979157fb175b4d95653dfd479188ca936f2dca720a2de37a0d7e21cb74,
  0xdbd3a115438bc8a915b4962571125882f3150e37cccb7dcdfe294b50ae998fd730aecb1a28a8d17e8a97ca74998a92962a8947a6e5e26c998b62acf64dbfc21b,
  0x5ada676f65a9c64848525a0a0b5b3ed4e588b1194811a27e95d0e15252c54b129d1215c2ba1c65a9c295ea5e8a5969a21a3514e643611ea0ae879690d3e4bd7e,
  0xa13abd3d4f62d5f62d44c884a5aa9368f999b148c9ea4ca249d65a3c8690d3edfa0c9a0c54849a260d84869fa90bedea2a48aa3cd78f5121649ceb63ee970d11,
  0xdd6f7f90b17315464338de03a6ca68de83a7afc3347e9eb353447e9366f18c2c536877f9f20324dd64ff52c2c69e9aafe5bb7d1e66274b14cc179a27b0b94e94,
  0xee29a7d94f494748ecb56e3e45e8797c8fb66d2421cb4df4f08716ca5ddc6f0df6f558b1345f62ef214dbfc5251e41a964873e26efe2129b0defbb7826e2a90d,
  0x5f3b31723084b14b92c50d0ce835f8cb479ec53e4a9083456a7ec943e535928838ca7452d1eabb784ea6cb714e2ac5b7a8fb65a5a21aa694da49970b1364ebee,
  0x4bf9f15c6e454b15381f3ed1ecb29e7f88744a025883fd0a9318a4799cc38dd7e11e6753ccc204951337353c8f21a876597e29c4362a32c5381d49bfdbc7ed5e,
  0x1faa71f29e96f58c952114e9ea3290a8f732b6476ae90a2a17c3e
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
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 147
   (br 155
    (br 89
     (br 103
      (chk 8 6 3 3 4 16 (p512 [
  0x7458f729290a56cd21289a62fd11268c041d9fa50be4fea907ed962216b353e612284a49135251d40542cd3f47e99a64cb6964f4f92028c8b52dbf67602deea3,
  0x170995b3490a72494914860a9187caf4cd0d150a467f0cd34612898bd8ca47691a2fd1a3217b9214d438c256a9d0fd202858f92b96ecd172d10c97e99b21196f,
  0x92a0a889053f69a31a0480ca4fed11faa79163e4b99f2aba3e42e2281112b99a909476922ba8b496764953b2d4a5a2e422ba90a5b0516b474fe142589fd025c9,
  0x165234529fd0b4b43d80b459013fbdc4d52b458ff092163196310a8ec2484a84a545909484
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 17 (p512 [
  0x2957a69bc3353e3781f3f46899a849926f0de4256a3fa7f06334a932cb1b9c0c524b12cb253fd2e162b4b1212b5193310d1849f25890964cac65a635f63def4f,
  0xc5b1a22da5c50992259a22da8c2d4a1c28fd4469a24cc97c9212d4d14b8b709e5b12d46cd9dc7c7ea0a2aacd415233796b8c8a340c3456a58c967a2e6574148,
  0x469f13e1fa88a0acd20b634b8b2ad43e96acd2fed3965b1b2658ed6fd658a4bf4a4b03030c17e99b5712e4c454e34aebf452d5cb581dcc66dae163e41f02e359,
  0x92b42dee0de2dd2cab4ae12d12564ac9dc04b626b092136953696b1b356a12182b0491a0a42eaa5290b4056acd23263d575be1646602fd81846466b46033b52d,
  0x47c8b7b26431099a9f34b8590548c90a469d80b34fe64cc18570b0cd55dac49932688d14959a1ec431ad834b19a60b0e688bd13ece346e72b7b94b58c16cf24b,
  0xec0482a4a898fd44e7acb08b809963e463c04b18887c9868b89dac7ea072b3fd7c959a231e4ca830b7e8b7c2cd115635a123469685c059a52d634042461680bf,
  0x62d12127e9f2ad85864ad484a3a7eb367b2519a6197a2d8f6404b12bc4c11612664a5d9a53cecc711d335176b0d649c0e024743e5234448b5459a5491d16e6b4,
  0x565050972a4de294b74e85ac850b2bcec9a9f22dcd651dac4ec9d62da226acd3e4bd16a9c9
      ]) (by decide +kernel))
     )
     (br 149
      (chk 9 5 3 3 5 18 (p512 [
  0x227f3dd2144d26f914a3e4f749a4257453d16b2abb5717258a22b54853f052662ab1d444932d688cd485a7b2d84888a4c6b22d2d485ea4248b24cf782a5d9acf,
  0x7caf4b69d30413f094654d688c914d3a18af9465528b2422f4c529ec17c9ec90b2dee2649d23a9324a5c95a2bb1d444814e5429f111498d6132b5126a145bd42,
  0xc15882ba3d6b08e10c4e96a7b37a9cd321682896952f937aadef4f27a17b117a852d3e79485696899322d4f23a12757575551ad2145a973d242aaccd821ac3f8,
  0xa5cb04a53e43c8f6ab4fc2c4b51d7c87cc2d337aa759a0f984cce9613ef918b5aeae426bac18290b41427d03669a6f925a8e9ea82a946696e34cb54b4cd4153e,
  0xa66bf48e8d340dea665faa52125a4f9445198e863a84c93eccb34dea5f48cd75817eb06675f0c134c92c2df23d5090abcdb2664eb254509307073316e1ec6991,
  0xe5a63348293984a7d82b12d2a890940c84a3ac54e59a2d70940d2147489d4583839e85ada6f913a314ab7ca9a534f958bd488b46a68f50d37ac45037cb34a0a9,
  0x58cd35a2169aca6b091a644ed2a6b459a535510b53dd2d3b5ccd360bdc335ea89a124244162684a4c849614e47cac290a26fd6096927da6a7212d5a065a94e3,
  0x8cd4582c51099e8c12d2cd484fdb3e0c2d6f2618acda5a2625396567a0cd7cda43e6c29cb058b732a24946ba5ae60a9b3ae7691565096afd6287f3f4b9a97691,
  0xab2f907a9f269b06127ea9c84a0ab1b3cf43e4d307e96a69de5a284cf4aca7b51ab87cc2d5142485a327aa12d3b38b2acf7909dc2d13bc9351a6f94e6cf3d61c,
  0x2b2f95a47ec4c688acc24d162ed260b3492aaa9dd9c6998b4eed25e58226b091fab534d4e20b7942562304ab
      ]) (by decide +kernel))
      sub_0
     )
    )
    (br 85
     (br 143
      (chk 9 5 2 2 4 14 (p512 [
  0x2935968f9405054ea8d9a4542bca9275f295b147c96b0a37cdbebf41066be6d72d2a2a6c15ee224225a3051ec28d8a4159a307854b4f5b0cc413f3665c55a69f,
  0xb22a5485ec145a933195793d1a32d1a3054b8346336b27ab5d8d33519411bd2d20d130df1541c415627a9fa8a8f91f282c85334e87cd052d80a5c7c8865798b8,
  0x7a9fa34499a3882d871e97668f50c94b50525df2265eacd2324cbf55e41cc95f453bd42fb754b533a6a2a2f55efd162cd5a92d2d65a9754b71ec5c15333f5ef2,
  0x59a485ef6115e519337bc1cef7b29248549378369236b6890b5a8cd25a8c88c9876baf9bd8f0df437e82d5056499b637bacc6498b4b48aa5ac914ef5698d13d4,
  0x51c4bb35432c650d29cdb16fd28c889f22d5634ce7a55c96d8e9215c298b53471e99a5c14cdeaf66853e0b6312f6b7ba8e242cd414bd3f485d245195d4850b3f,
  0x1a763
      ]) (by decide +kernel))
      sub_1
     )
     (br 148
      sub_2
      sub_3
     )
    )
   )
   (br 69
    (br 137
     (br 87
      (chk 9 6 3 3 4 18 (p512 [
  0x7095b254e102c92d61b5f848a3ad52d16a9687c3b14e4251957559406fa86ae5fa59d5d4b4ae97b51e1296dbd9f126a38635386492b1522a6128c7721d5d8f2f,
  0xc8f923a495f34b50d8e88862a16b796f94b345e8c54a59b3514757d35a093f0d25255cb48ca86c7849fb171f2869722cf416690d2dec91f2992a28c92b94a1a9,
  0xc04f984e3c80a4a8e9f21f3255c9195347cc944bcb5575fa5bdc4494b9099f12e56cb6121ef197c8cfd048cbe52d296809f3096284d6df015060b0727a3ed1d7,
  0x91f6f57e5a22b4122a46c048c9293792d66a5c90d7e864a459dac59e1cf94944359a92a3309059a3602a6cb45862a6492d5a4b323294a5b5d29e02584b3534a4,
  0xe86a4c5ca1aa995bf4c7a3a7c92b4944566a545397ea167cb2492a6ac5a3894ad6c1b2612e55dad83cfd1e829d865a6b215ac7c99b252833baf8c7a76fd40494,
  0x42933159aab2571928339ab90b26a94c04625418aa028596153642cd25686982c517247886b150b48592f9a5c24a0a729d93b8c89cc2d562e4c743457d9f5c98,
  0x4c8929d418cb1ccd1f2958c7ca58231f294ad8f0518f0110b3259a3349289329632c74a5f3212e633471225562bb2910d4a6aa638b296ab931e0b2b04165637a,
  0x4a4c90bd2
      ]) (by decide +kernel))
      sub_4
     )
     (br 139
      sub_5
      sub_6
     )
    )
    (br 75
     (br 129
      sub_7
      sub_8
     )
     (br 87
      sub_9
      sub_10
     )
    )
   )
  )

end OMA.W315_121_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 :=
  OMA.W315_121_H2_R1_H4.closed_to_goal
    OMA.W315_121_H2_R1_H4.init_r_bits
    OMA.W315_121_H2_R1_H4.init_b_bits
    OMA.W315_121_H2_R1_H4.main_closed
