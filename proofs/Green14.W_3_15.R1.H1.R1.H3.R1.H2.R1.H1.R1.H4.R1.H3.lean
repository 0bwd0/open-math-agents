import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H4_R1_H3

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 157 ∨ x.val = 151)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hb104_hyp hr105_hyp hb157_hyp hb151_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr119 | hr105 | hr217
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr105; subst hr105; exact hr105_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb104 | hb157 | hb151
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb104; subst hb104; exact hb104_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp
    · dsimp only at hb151; subst hb151; exact hb151_hyp

private def rootR : Nat := 0x2000000000000000000000000800200000000000000000000000000
private def rootB : Nat := 0x20800000007ff500000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 157 ∨ x.val = 151 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000200280000800200000000000000000000000000, 0x20800000007ff500000000000000000000000000) :=
  (br 171
   (chk 8 3 2 1 4 14 (p512 [
  0x297ab4c25594c59253490a8296b342f59a7ea5ac97fcf49ea5632c89809552938b8487f9929318e0eb49615252b1ff2d475f2282f95a54d19a9eb247cc761aaf,
  0xfaa164883af427e92aaa3afd968d4cc52b324acbf4cf060d269a98c246499e58aa707668bf0bf09c1d4d141669e33119266c761a9b0cf2f479d052d6684999a4,
  0xaa3c6625343071611d7262d248ecc45ac057e3f54d2d23c4fd08f17494055a0a0bf4e2bcafcb147535486c2ff282ac935307a70b133d7a9f225e24748ec84b11,
  0xc530e79ac4669f2b49e23e54a3e456d359e932027e8f916ccf1d9969f2f211c1dad6
   ]) (by decide +kernel))
   (br 175
    (chk 8 5 3 3 5 16 (p512 [
  0x596825a6cbf19a5654d58c8c426564898380a5c4397e4b95e930f991a7cb0cb57a28acd4b5e62bc8ed648ec844395ecd21a435965ee3c7ccb48699a96a7d9337,
  0x927cd071e176aabe4fd96caca9a8aa0884cc501436eac7b0614166be43c663834865a12e4fbe44bb24988c5274c94ba1d977f25628c9b66932306b118a9f6591,
  0xf25345dbe6632d63c84a3a2f4a53252d3076186b2c7c9fa9a8f91f25293ec52b2b8b247c89721caf669314257e29aa0deeb2bd0af8ea6acbc087c9371d18a315,
  0x2c30d010f534dcc58366ac22473133ac2c36ea203314755548d7ebd1
    ]) (by decide +kernel))
    (br 155
     (chk 8 5 3 3 4 15 (p512 [
  0x719aaca7b456498356418c9f62abc28acd588f962bcca6b06a293951549ac8cd9e91d4349f52af42e4934db3cc29594f68a535454a9594853d11cd762b27036b,
  0x7592af0466495e5eb5c988b1a69150974db34a319aacabdf24ac5f96260a6d9e3e55912667959b7a8aaeb349f2b24693e872aa62abc13b5caca7aa55e898b34d,
  0xc91d706cb25a9c90d1268ab2caad26124b4b0e0d599895963caccb63a9b23a18b2d4748ea5aadace2c27cb2ae9594758a1ac9313e49a5d235e9012729ec2405c,
  0xa317a5b172588cd5e9ac9e8
     ]) (by decide +kernel))
     (br 199
      (chk 4 2 1 1 3 5 0x84de569574acaba15b595a71749 (by decide +kernel))
      (chk 9 5 3 2 6 18 (p512 [
  0xe12d7ccc4c914a1a5924d8cd51c1c5297c40662324a584a5c669314250e6b8fd263494b592292c2a6d612ba96cc5f29f0f92fe9f4d92e4e47ca62c943a4edecb,
  0xdcc958569cb8cd3e4933260e52419b5558884c3531649af710c98497a5ca626ba47612b369c09014c466be4c924c9f18a60865d0758abacd7c97564a1c05b5ef,
  0x2f561849924261eb4cf445458d84a0962adc5d6692474a498354d5598a3a3fc0f98a4993f552938378b34789fad19552ecc4b35153f60f594f65b6f192b0ad21,
  0xd35a0b1454d61849fe98af498b243f7165b5315a9098693561d415d6c2252ff4c6bb832a64d59a33d5ab087c9fe98d5561838a0a2457a6c84dac426fb75cbe7c,
  0xd3e572335754f49ebfcd71f2cbc759355084b4f07ba8668fe6bafb099ed4c404c5324bd17b07aa9f24050748ec359578fd14e98be5294d42b5ff4115a3ce1e3f,
  0x92cd3f52d9e96dbab5ea77f1155366283843672a099355baac2c189c8c133d0726612b5b34c59e880d5480cf6b2282b4cf44550740483be59a3e50162880ac4b,
  0x4f92bab0dd42aaf93f68a8489190d64dc56d439fe43545c89094067a2f57e21acd213615b6eb492827e85cabacd7c9754f5932d25a3f52d5ae92305234b7222,
  0x28d0e48e7a3fd7f971fa2127fa6cbbcbb5ea7495ec878ad20e3fcd74c723875a49aafd210d7425e27cd849084db35697cd743e47ce459aaec3e923c50f2da9ed,
  0xa72b10c995b5629a7de226cff1012e5094c536629fea6ab2cd096a37c93151498b24f920298a12335f29b17a648fd05f84d7b0d0eecd27a5fb3d37072d613d91,
  0xacaea78d84acda4acad2d72a6b4ab2b0898a1b4d78a7b6b60c5653533cff3f61217b0d2d44c57f8b41e0220f016489b29abd32498d661eb492156444
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000000200080000800200000000000000000000000000, 0x20802000007ff500000000000000000000000000) :=
  (br 171
   (br 101
    (chk 7 3 2 1 5 13 (p512 [
  0xa3159226c97162c92b90914acd2b284d348ebe53eaf0b94a5e627c9329494c257a4342052b10d3f0564890b25095250da696f27d532c33d0ee5f8bd4fc366327,
  0x2a627c8f98c8bd3f4f9c3c7483a02828c91ee49c346497b2921a5fac43a92e49d4c9f84941212bd2c49f08b82b266254d294345fa945ea5c4bb263a9b1f25298,
  0xf34e4968b12f4a582cc46
    ]) (by decide +kernel))
    (br 131
     (chk 9 5 3 3 5 18 (p512 [
  0x92c1d2d9b7ebfc46a82a6d8d7625c2f4b49e2aa91acf224f324e123c662425fe9b1297f96378aeed63fc58af2fd4c43a90215a2fa14a14d562cd0bbb1b15170d,
  0x6c61cc45d94f1318a619f298cad72314a59367fbf6a64ad4b3fca58f4bb4ead42c4bf33553536127f92d8286293aff05ec24de4e94e9ba590519b62d317c9411,
  0x577557fab2cd9a94d2269edf478a0a44d3d35b25591052e49d8990957d2c4c586b1a26bb192acac33562ce4848bb56a02286c23f4cd9e98a22c9b988ff68cb3a,
  0xa2d8a890c91fe89a96bd1e25ed05fa94949262c9262c595ecd292c5913566cf7d098bc4ff668ffa0d553d8287e9feb9424c114d61a1260992bd11964a9a1623f,
  0x57a0d6bd06f3eacf131e2214af3e8af2c4d6cd0c92e4adbcbfc7f9494654a42a85fa0857f98c958852859212d7a97186af28c4b4f195a4c829057c8b1275297e,
  0x320c82cad5a4727a25309276ea0a1a6c266a3fc5dcc45c9e22e65a988f954cb142b343c65ac125a62cff5d8d654cc34db260a3247f94af94a5190753cd9b0940,
  0x8894bf5355d916c52ce51d35788fda9832577554c5fe4d58a45c142ee7a9692d3048525b2b828548b958a5cbf30ca3668b1404809f2c51730545820abb7fd55a,
  0x7c9728ca1294a832d404a0a6a406aa2f51935884d550150bf4406aa8ca6a98972cd12d66a02ad0c91bdfe7
     ]) (by decide +kernel))
     (br 149
      (chk 8 4 2 1 4 15 (p512 [
  0x2c120a4a4b940505b49e23c529a695340480bdd090532e559a6bc6727eab47c9fa1fa8ec26522aa23b877cc249aa3aa6c9c25df2a512e2f93661b0484cc572f3,
  0x85054066a4d5fa989353f5053165a0c54c5e3054f4fd262629099e9053165a7e8fea64b53527afdb09093f65247c94bf4a4a3f3d187351f261a272d0f96794d7,
  0x972269aa5af14051d2bf2911d2bd133c563628c358cf15e8c529c539165dae4c3ad69d0bf6313eaf29be4628a16
      ]) (by decide +kernel))
      (br 181
       (chk 7 3 2 2 4 13 (p512 [
  0x4aaaa54d94d19b059888e9fa7fb24c515e7f906bb1ac3dd827ea6cce29298a6c3253656c05190c14dbf4a4be5e78b20a7e84f64ec5aedf28988cc349ec166367,
  0xd1f2848b64d9fe85146a10f1828971e282b059261df3391194593d3251d69e9afd2321e2b13dcfd4daf46794e106cf5f893b3d7621a949e3093fca49feacb04a,
  0xc
       ]) (by decide +kernel))
       (chk 9 4 3 2 5 16 (p512 [
  0xa32c11fa4747ec35365369626cbb1367722e0acf14b6097c7e98a358b4a62ff15a78c15761e2c13f5366704e535354745fcc60223a9b7e88cdf54d7cbcf179b,
  0x61609fa3f4f97987ecf4ce17a3395a7e9e6a9bfc828ea86c9efe335313ccff8fa5c98a1a9e90d58dfa21a7cd253d4c6fe484f14c5392a74d8fb3d760b50b931b,
  0x7fe0c3f626c5ab244c8b9ebe45097e5a41bc7c8fa8d367cb3e97ab13e3595333cf97f89b33e3e45a4e4c5273fcb19fefd24e7e9f2f323a406627fc7c17a7cd55,
  0x79e2c8494979a7282909415922aaac9fec17892d20a6712d84bce624145a6127f97d22e0ac12928fbf59e10d3ff2aacb04f3212828ad649552b5e38b08679ab2,
  0x240456c14c5608ad535fabb10525a82bc582555fa9b3388e89b2c612cd0cd0ff5669217202ad4da964346698b495fd3486a3a5651d8cbe44b58680884b353731,
  0x120a7fa4e46516cfa5991414a6bf454e1a78a5252561ac880b0d537fb043c5292c553849fe828b52b519435faa54d90141478a0a90a5a9b988a6ad2c93146b1e,
  0xd1825e56d5686498280dbd8718b6d9e8f120b13566d226d67679552273d7cce49a9864273e57b0eb6bcc232270cd8247c7e9e2c3435276784644e458bba697ec,
  0x95c501b3cd4b7a9a7cace316272d0bbd19133fe82a993d22d197c8f124ebb22e9b0d2ce1fe3f8f91f5b489afc90b1a80cf69a292beaec8b1762ec9f8994df2f,
  0x2dea9b34b3a42aaa7a2e4f13fd3659d17052329e9
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 103
    (chk 9 5 3 3 6 19 (p512 [
  0xca8ca5932568f1417362f50531478a2695b358618ca124c226c6bda97912df297cc1c52d8aa4bf69b2d083a9ac69597b4aca62a6b394e48e723c44ba5a6d471f,
  0x5b0728c4bb0418a4f7892e8b14659cf917a3ea8d3662d2c86955435f2619054d4b5324fa2c37154ca3aa79bbfaedfa3c5053e52b20a8999c4c6f68294b26de27,
  0x8324d0d649714a466a96f14345dad305cd9134ac90c1449a0a264c14d94630506f1618a2d8d671374b2c658ef695a97470b92559a8294b51d64bdca5f251c429,
  0x5313fde219c930fe33dff1e95292ad5d83e61278878dfd37a49fd8f0c35d99c336628c8f13e48ce3d2a2127bbc4f950b04ad95af45da524144cbc59a3c4634ac,
  0x7a3afeb19492b53da5b178f4d9134144560f3120b3d2ce5360f0d20e11331466724f858a0b6b86d2401e0f8f2963387711a58bc4c93e60ea12323f4f98aa4e47,
  0x65fb7f10d418fd48a3a4a4c121a98be672a31056495a3f5123f53e58dee13af9464fd324ad304b0ace8c982f19c8b39f29ace4c909faabf6962b4c1c5d245190,
  0x3762d841129b0fca36698a91066d8cff26ed62e696f142bf43c4a2bf42c93759d825320a4a9f2132f929478a85064e478a14f93a8f148c1c9aa0a8a91558d824,
  0x53b349d0a766c260e18a60ce4b524c4dd2d464542862b3941d32f90adb59722d8a73048d30cb54584f97e89c34338a67d5d883dac26ed6bb2d68b28d264a5091,
  0x59a86a160e4d42854d325823894d51b3486b1672f119a32521298ce2154678861bc4ad1929328c418fe7f916648968aa160f0518a4d8ce214669ff7fa694216f,
  0xa35acb914b556f3071fe5c8c1b4a6f4d26f591ee334f7bf8a39ba564550d21a335428ab046728c4a
    ]) (by decide +kernel))
    (br 131
     (br 73
      (chk 8 5 2 2 5 14 (p512 [
  0x27f4d9634baf42e612af7cdac4a48690d98b24c0a5af10b15e96a424c93c6623c572772fd360ff6f2fdfe0ecc185899edf8b618c90fe5fb14319f431c355ebb,
  0x154e12876494501921572529022949c9fb09279454ba1d8acb1123c42ceb7ae509c5b2d8a8b21219682af4f3c0858ad309525920bd98a13497889b25c64d243,
  0x16273494c44568a4a9055d5f2bd1fa96b2400c9ce057a96b16c61e267043ac64b7894262ae47ca2a0c55f6c6b4c15e331bfcac84a02425319487ed4d4725a3f5,
  0x1f309454f10c933e3c789928696f2d53a8acb496a0a649feaf1615e95e648b51fa772fc5e97ec3212afc09755650510562abf
      ]) (by decide +kernel))
      (br 169
       (chk 8 6 4 3 7 18 (p512 [
  0xca247eb25362c50106f28d7257afa182b1314256b166972f9cea93450d612b4b89ecd3157b1532464ac27c8c93e4ae204b92952e5797f51866ac501a4c250ecb,
  0x4782ab28acac5f94e3fd594da574b78814af94d94f0d1f2aca9a52d674667acd848609e2bd30c2d59a61a7301296b1ada182f9a2986aca75fb4903bac47e9627,
  0xfd5acac2569730ca335b14435e24059a2d48995c547c9929e88aa126b137224b562a7ac30c9c398e564dabc09d4d946bd30e0221cc922426cb688530cbdbcdfd,
  0x85264bf28c555398697278a7a989478489cbf602087619fefd3353a2750182a6c7e8fd44a0a2aa
       ]) (by decide +kernel))
       (br 101
        (chk 7 3 1 1 4 13 (p512 [
  0x94d9bc12f011e680ade5195eb166a825bc52902571ad017c85e9626b22ca33cd8a21a6b0f92c4afa292d98dbe0a3f4c525c2e6dec0c048093a274b14dcc59287,
  0x10133480a42a39dcbf21a6299aaf22a4c4f95e94a5f0bd4b8c39dd0119c9709e4552e8
        ]) (by decide +kernel))
        (br 87
         (chk 7 3 2 2 4 14 (p512 [
  0xf26d05a086499a776189b204c9284b9176509369d7ccb44ded656432987372c2b984a2a5ac4ded69cb34c9a48fdc787cd1e5a3344071eb0a6ec317eaca1ec72b,
  0x42772923361a7f0cd3150d3f8fde63e5413142c4e30d13966d24c620cb4a824f486a527720dfa55519a395920c77b1acf810ee1dec74961aec4493626dfa828f,
  0x1354144d50d3e4a758a83091927cd245e94e8a858b347e7fa6c314a3a
         ]) (by decide +kernel))
         (br 80
          (chk 8 4 2 2 5 15 (p512 [
  0xa4b44b9863354e711e213e5a85296a335821a75412ec13d3a5db0c7c9e2568f128e92b1176449f266962a510e58b253628c7c986c10b15e986f129658b25070d,
  0xa34ebc66abd07894a8b6293626af13f57613d6f1fc43a2a48d7a52bc43f97efd468c9102c5a08952f4b57c827adec32de3c51afd149438bd3bbe53b2d1763497,
  0x41177452dea6ac625d7695e3c4494a5ad25fa172335feb150451b0c78a924685891a9b12e56a0a96878a8c9129849ff012aa8cb349c9865251a2569928e9a30c,
  0x89a9c12ca5b1cac26ab178a027e986ff26aaca02f3182f91397eb2458947212b0ac74d5d5
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0xd7163fc775daf48492e7fd26de1dd412fd4d2827fd5496b14564cd106bb0f1a69f32daadec5254d504bd5f55a2b2a0cb58b2bb184b879af4a2a13554de2ecf8f,
  0x3218d724189d18ceef91723c4c53355a28ef13e552c35dcb42ed864550e60e92564babe57a30cf33e49b03e318ff4baec29ab1406aa2f24ed56b22aa448fb595,
  0xb791a4f1fcacac65a9322e51a519dd3a424f11464bd04565613cc586528561a2ca3947468c09fa77448c35acad8a18cf30c63b9e79b05698dfe3ba0a5e9e7412,
  0x5395ed8e560fe319fe6187ecd0c661bf51515a25844de251ec6bfe6d8361886a6cad799dcb3a62a396a1fc25a5e1a3c55a44af5774908d5e87e448bd4159a618,
  0x4c3bcc1e2b1505fe798ff64a14788f12da89a139b09d9aab291ac480d0536bd10d4f505275014dbe6965844c56a29d136b2f34b13164ab216aa51fac94288955,
  0x14b8b15f98653559b1cac7c87fc25e62fa2296a9b61aec3cc712b4775893a3cd4e21a4eaf46f5a8bd44878ac453be414ecd589dd163c53761c4d4b548d3686b2,
  0x57e4a9643f2723fc9584a6a8295578878b348297ec5b0cf9808f930c3bbc53a2c3674c50d9496b0ccf303f43b0c78d062a9b0f3669053f5f2a088956484d2d4,
  0x1629728d4112e5
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 101
      (br 67
       (chk 9 5 3 3 5 18 (p512 [
  0xe9f264c045268a939018c8c9464bf98e2ca69fa2bd1a2c9836f5c8b128c60a632728a93d352d86880b252112b27e62938b1305922564fb34c55ece49cbf53b05,
  0x670ca5c94b5313c244259a60a8a810c9424a586a5b315abe47b9faa69194f501b7909335271827cb144b946f724f01a98c93059d16260bf49ea92326634d0c55,
  0x959e6cd19a62abc8aa42ba99b5910254daf526fe5fde618a5ee742e50d62d26c30952862c353d2424f50da6ac2b9272a6af52d988b92c22bcb98a98296d14608,
  0x88926d6309508894042f646b14f8fd45401c4f5359a7bd145a4a113c24245394059a56612bd01ba2a129f5189f045588b98aa5b4522a62c255e09260a56fd584,
  0x27e8f7404a0a92a6c548ab16a64fa5c2c59a629922784af45ea1a648cd0f721b1566d1464c24249226688b1e6b22b3393f5695554d84a4d6218296d6424d595e,
  0x38b560a630d18a8690948d69579829780b248c90d60942183596b8a694a8ad14d75c80fd5cadf1566a527b993591932724e8aa56c529b3180849b34c525b5320,
  0x7745912930b6af5892911649c246b52886ac4894dc9d4fb3448d8b21298a02935891a05f014253ec5212294c10933a9422715e8498297a6a460616090a91bf49,
  0x2c4a5275452e42de565fa8496a070
       ]) (by decide +kernel))
       (chk 9 7 4 4 6 19 (p512 [
  0x15bd534a41dc977984bc558a4c593010cd326622f4a54b97f050bd98992b0a2aa6c352632464c149aa3a589924059d82a75090a4b357a648c9676c2a6c353f27,
  0x24649e6849f49ca3284d4c19297193233b8c941a7491cdc6698a334c24cbe44e5f29a8773e58a8288321279415922949754e3b0d4fabc94841abc64a5e02878b,
  0x1a0677cac4bf07ee0cf31b926d70d77cc8c979b8829e6cd3f47e91522afd1bb5d3a9f05dc85924a99a1dd32112772849925c57cee5aa1a4bb24ae4549b3347e3,
  0x9921f4ef0f54d366b89528c79ac4a69f27503e930c92b8a62d8c960c93404ee9b28a8e8f32027ea737966931609312da98e2d1d6297c62d2d9899b232628ea5e,
  0xc954dc4aa42c92945f992572bea98569730d4a479e3c8a1f4cd3f69a1fa86a62f93cc5e8eac5bdd4a12952aec59e3e89475926f4da5c3f45b43d9a8eaa63f466,
  0x895f798ae534fd07a379225abe482b152651af4be770f3668b120224d4d7e9210df09405e682b3536bf11d3cdf23cc9d1fa8c94d2049dc3a4c8311fc3c757a1d,
  0x6d27a8e570fc7ca4c4997224dee21aa3d4ccfbcc6e2710d1f4329025cd1c1f51935c9558dbdf243057589013f5e7234d8cd28c668c57ca4c26ebef30f74761a9,
  0x4a99d2619ca52eca95c8f32b2f9918a921e94a1b6751c86459bc669e62f5fa22c8127a96cc51d7c97caca3a33a8c4345896f2184ef90b17ca027ea6a89499460,
  0xbd7c9926523a96a027e85dbe4b12326b13901324798c5b7be4860955ebe4c245a4c35a42244a909eafc34b3a05361f2
       ]) (by decide +kernel))
      )
      (br 181
       (br 164
        (chk 9 3 2 2 6 19 (p512 [
  0x91fe615155e912c1126325353e53e44e1a4357b4d7e86497a5328c24d927f9462b4a324d2f4d1765e93a3149b2f4a751be45ecc47c87cd14c5868c99ab0672f1,
  0x9b4bcac668f22852ebb1137eab4404fe3f53a3e5359c96a7ba8c224f93dd154d84ea6ef93267279d2d7ac11f26497662a6a66a2a13eff0a65197a6485328d3ef,
  0x3ba5c275fa808fd3e66eb4a6c2269bc3b3eb7d2c4d92ea5aedfe0df0d1f298a12a2881c2a32cd1e67e96a7c93f5908cb36133d44c868cef72a6338de7989d4f8,
  0x434f31426b99ba6aa6fd6484f9628997cac8de9714e2b96219cf34f8de9b2260592e1bd374b18a3150a27ca52e4ce79cac798ce1e4b14baedf214a5897cbf046,
  0x222d2b9b851a7c933253ac59c8b126cb094251bf484a62456b29ebcc5090d2e52b2ede64c946bda6be44f8d72c6a2a35fa58840cd54d26a94a028d2c480a159a,
  0xbe96bd09f2be8a466b33d7983b93ef328c9913657976d7058a630d799324e9fe7e8673fca3508f34adaebd0a1275fa7bb247e89d66a9c6b866ac6989aef32650,
  0x4771488f72e513324a3509452d46497a5acdc868ff6297b4bb08af0b12eda986a0257a6c86932b94ac14ed74597695ac6c519a10e1ec910d51d62808cd959762,
  0xa148572fd0ff0f35eb362a9899258d5924280d54a9adaaccddfa3fca9c3c7fda480ab33784854d9a44d5ab1192fd82d3415e899756bb1719434a313e3395e5a9,
  0xaac54b8ab24c5292f602cd3248288a9fe456fe8991556c148acd59a64ce4668
        ]) (by decide +kernel))
        (chk 8 6 3 3 5 15 (p512 [
  0xf3859cd9d363cd774b2029e882cad8a464c512b44ec22f63267265f218a80cacac98b3726e629af3da68c90b9af95fa3a32a2cacc52cf3d798f91e69b31546af,
  0xaefd15941501669f233ce4f360cac585197998235d453065624cf3b390d3fc9f24c33a56299dd2ebb14a3cd4d5a52e3cd7e534f910e4f880ad4a55f61278cdc1,
  0x7fb09194c486a32b0ce6ce32547898b5295454566ec126e8c9933d2022e5426b9458c86714cbf6289ea8a7ea7457d2e5fa32b92129ecdde60fa98c04f913e339,
  0xfd0f3566123cd375b60385263191fe275e67e8f33f6c212e50ac2fd8cbe43e4864bb245161a4fbc4669e294a323dd
        ]) (by decide +kernel))
       )
       (br 191
        (chk 9 5 2 2 5 16 (p512 [
  0xcbf45f961babcc532189b0cc874e46183e8999c7891f4b69aa3d857daf86709633a72c1b187b89f21297628b9475e2fd12e28282dc68ab1898a969a9cb06a72b,
  0x82b94d89318a828fdb3826e0affa99052c57a975d8bd26d8f4b4404fd4dc8c43192668cdc18c1a5d76bddbc4c42757a9747d3626d1f5dd9de78b1e6587461827,
  0x2f4ad0ff40972c1338ff0de2ba6de6975d95f16a7e9e2a6c8c609413e5677e8fd1dde29745decb386ba1298d9d4d2cf6f186414a1a98fdb7bfc8f8b3bc5fa3fd,
  0x96915475713f4a29faf32468ad4e3e3f48f9fa3b28cb796f51a1c648b9476def31926099c54e727e9e6b7bfd2e1dca69f32d47c7f8d6b78bd57d673e49f2591f,
  0xac23f5fe4d8ff79dbc84a9a3bd4c2b693272467c87ca831944dfa1ff230fe439eea319d82203235bcff799554f4f13ff1e3cc908fd535f28a8fd8291378a74f7,
  0x26d1f3fc7f97a4d99c7fbcc4e
        ]) (by decide +kernel))
        (br 81
         (chk 8 5 2 2 5 15 (p512 [
  0x68b159d3748c82d24891ff1f789152753d4043f53a80967c4933492bdf29b2de91a6ab3a2e7202c228ee2966e3e5154e5756689d3165a4dd6f49cff5e9ade74b,
  0x22d44bc7e2a51d014e8911f289a6f472130135af5fa44cff30229ca4a3f012459a78b0c2bcff91af45e98a970c5849815e891a84d7a4be4202bd2928fb0c6f6,
  0xe78f1fe2b2a0b346f79c7c314c12fa4679a2c3c5158095a4de5a8f8c33e5161864fbc452b14b0a2a3e56a2154a4fd2435d9a5a96f3fc7f987054dc7c9aa8e426,
  0x2c2898f94e9ee809091dc871bca0be67226e9ed347ca1339608f93f4ff59de6bd1f2a6ac27883f123305fa79af4a54e9ef2d25a25abe3fc872bd2d9b9
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 16 (p512 [
  0x4cac3f4ee25d19358a6c349fcb89fb3aed7a0af6259a5a97aa6c2462585294fd84992c52528c9597ca743f4f94545be924eada8cdd716a6aec4de9a91d865b4b,
  0x372b38759f124342658a77192afb09099cbe459e2a2cf35506126b9feb6ad2454f92c36931eb95095f6fa4817f163364e971fa40a1225d725a44bae537c7961a,
  0xb918fd19fb37afcac9ea4e27c7ce5c18e1a8ce2d761619bc04fd07530e027ee3c9cac22eb591fb618a95991e1c48d15809fa26a8ac04fd508cd27d5f6721aa29,
  0x5375f2deafa3ea706f57f1e93af6c386b63ede2beff2c66327e3e975d91619a8fa34aa9277caef179b14d5d68a9485ea5b454a486314fd4f52d1869c8bf4f6c2,
  0x930413d37590d7834bdbc43526334bf484fda49418f8675e89b2ea489927e9f3491fb1f0cd2c536bd4bd9f16bb14d84abeb1b0e4063e0ae9b1fc4a4ff6f0cd3e,
  0x313a5161b675e82725cf958d471f2b79fed3ac6a3a6e5ac784db35211394862afd8f9615d56d1f27e8f98c8cd988fd3e6f62714e0ce93112b0ad27f29c4e4b4f,
  0x49169a495f8f2524ecb40d75980c7d9b6f2324549d5e8fd324456b29896156529a2be6921f27ed244eaf71e5263f67c5a6c529f219dfaa3886be4a5b38ff51d6,
  0x4558242bf480a12406eacd04e918fe5155ef915d5d6aab687ed551991ded8708fbf549b091f23e8dba860bf44665af91f36910f6498261a3ab9ac975564baad3,
  0x16f0b17e886ac4852659a4f5192b3611314644f4758c9e90dc49594f6c3675e894be50d3fca6dbe5ac7860c65212476722a9cc05418f8
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000200000080800200000000000000000000000000, 0x20800800007ff500000000000000000000000000) :=
  (br 79
   (br 141
    (chk 8 5 2 2 5 15 (p512 [
  0x10978095a324bb4d8f95c53140444ed298aec9bd1ab74dab8519628a8ec3ed465b29a3185b9194c649fa9b6bd3c3ecf6d5847169ada823f96f4d9f60725dae87,
  0x275754d4629ac944cab8cfd6e7a89af4a315baba26a9282919e284ac4b61e65b7d856a5464ac43ceaf214db5c498f13e5f6d1891b15792998f3cc3e6aa50a637,
  0x5d8c63db247c992b51415894d4e9dc4ca3e198991327cb149d3d89eafe7b0ed7697898f12d43db243f501609ea774dd5c66a12908bd8096f8a8631dccd94dc5a,
  0x12f875f9a30ec5b5fca6afe3dad6d19dc60d6b6297e68c2747cf62631f1da5ca614180ac27ac74589f2baa3f3517d5e96a6483aa5cc523d9b3dad8f13d4f9132,
  0x23e0f609c7b6295b1f298c5305f76f191a0866d35ea2034d568588ce69
    ]) (by decide +kernel))
    (br 77
     (chk 7 4 2 2 4 14 (p512 [
  0xb3f87b3cc3c6a6918f64954148612679ba1c4566e8997a0d83329892cc5a344c1994eae0ae2999d1e1628a8bd21df23a99c8a94c861dc60ac493454bf21cf747,
  0x934da5ab61ee271f1827983d9e6c1588ea499dc0f152ca62d99c7ca46b11e2bf5e88fa5b4b162bf2472160890a7b012c593370fd6095717a5694ab12991ed716,
  0xb15ac7899232509528f71d0fd649e3210362bd627ac4c6a4285
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 19 (p512 [
  0xfa267db04869f63048b0ee7da4f254e9258f91f21562ad10542532c510d1f725809f244deaa10695687d1a4a54498a5da3c5f69a4396244c835095a91bf5927b,
  0xa6d5ca31dd377ec7d8263cbf1416097e629e23ccf99b8a6a964f5b01f609e63cc89b04ce029c9d827ea27571fb4f4baec60a4a52a3a305254c90f6b7a87aa5a8,
  0x4852584a26b13e47c8bc78a72405e6529f241462a4b0924b13aba144de965d9f6a39f2216272d29621b5717727ad8a5265f6117574d49945626a126aa68a5788,
  0x7988485fa0241a9a4aa5e4357101a5c9ca5cdca49265d95f392ae579265354b3b8af43bf4438a5b5977251e226612809013f48ace7560bb79c24f1404b2a1668,
  0x74a97e53a3aec4b68e43a6ea98995daf63c48095e831f243c4ed6294f951c7ca9b5723c3e6aea3aec266aed58f9294b2aedadfa23e28d4b9394b9b93756d0f01,
  0x985ac75135f99eae16c4a8b614d2e52cb12fbcd390ce47c673d4a611667508f52258ac1162bf938609fa5f56c928c15e9e61ea951388badc9d1e2fc19ad62d66,
  0xb6f51eabf4b49394b479e6a191a2c789823063e2136f79ad63d50d2bc31c7d1d1422863e5f9218ebcd130b1414955ad5b8e92120af552c98cf63e324b5315838,
  0x27305e6fb0c949d121ae93c549d0fe58d042fca1939af3560856b04bf1eab51056097e8914678a4c9b90e5a982b12f85f28480b24f3334ab94cbf4b9274dc9ba,
  0x3b893a6ea3e0e4a9c8bd17a1b4e52e18a5fa6f254e45b2f80db1e6316c142f9609e339496fe192bd2b4c128c225825a992498ec56df26496d1e53d490bf
     ]) (by decide +kernel))
    )
   )
   (br 141
    (br 73
     (chk 8 4 2 2 4 15 (p512 [
  0x8df2bd5ac1c5f9462c4a5264fd11cd64048097e48af42f4ce1f2bd80a6e0e79a1c3d9013e47ca94d618af5406424a43d5295e973015f9254745090162be562c7,
  0xaa809ac595e2625095969a4266b3d5e89b1e43d4ad52c8452a8d724250117c6b2aa80912bd14a5eae57e2e4aaae263cf127652b2a6abd0a95e98a99588b13d42,
  0x28c7628cd6bf17a9b3b91d1fcc50c5334ba4b69e2c4f344bf46299a79c249e9e70129e4493a3486935be4aa955404f94b47a3faf52f5715a4f44695a48c854a2,
  0x6517e4eb1e3faf43ec6b468cdafc7c17a3ba7ade1bc7d1a54535bd417cb51e25ea033d2c6b618aaf358b123d3615a7997a3b1019f9626b0c59092a66b3c19b5b,
  0x17560ca696294d3c4a59a78cfc6448d4a59a146669e2fb1f58b
     ]) (by decide +kernel))
     (br 171
      (br 71
       (chk 7 3 2 1 4 12 (p512 [
  0x28fac5b292d25a1d95e5db353d26b6944af42b4a90a72d6691d535492d2aac25319eb3c6799228c9b42901255135d8bb15ccf548f9324bb6690735ca926e12b5,
  0xd1464da2454a262a59a44d3d5692a3d4ad3348e26cf54f44fe52afdf462ab6ca294ad176205366f1ec6344b247ea0e53553584f57c8be9bc152f52b4de3eaec9,
  0x4b47d3346b1ec78982669fa7ca74a
       ]) (by decide +kernel))
       (br 87
        (chk 7 3 2 2 4 11 (p512 [
  0x2a5cb2c1d4daaabe226d3091924c8a53254d628b932542243073d4cd066c1cf5b2a949917662a02bd318f52bbe44494a4f541ada0e404f913664a16ba18d9ab5,
  0x2e4a52f4c91628e8c9a692d94866932c94a682fd1294951258c045292962a0e6486
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0xfcf679cb479963417e856a525ebf5013d47aa7a96df494963252ba90c745bc812f5fa7aa85922c4bd0cf2f45edf5417893196cf47add45fa7a304c937ad6a69b,
  0xae5b51ad4568bd474ba448bd1bed615b1d3d83a9bca129ac12d42e9124e96a6093179af42e9123da65ea1f4bd17b7d172305621ed4d4c8f35ed54536ca8e8c12,
  0xbd848448fa6b19a3d4fd62899588992c5e67b27a9887b7eb3c5e98a18afd4754233d0166c252ebf0cf338ae6b8d72033d3183f98cf92fccf41c7713a5899e799,
  0xcf52ecf2129a8629f31d4d47995a60bd6423d62653c1858a4e8c15e91af52028e91db2912f924a9ac2546c70f320e9d2254a8082d9bd7a2459e0eecd404a529a,
  0x6ca2c51d35a7f03b31a5c334951fcc679aee9e4d5694f47ccb47f44af4298be2f4a12b60e244f915b07518ee2ec96d3c242f9a7cc4a9a9b1f096b34a63c4fdad,
  0x9a824767ab1808cd0f1628359ee0e98ac466a96122c31d404897ca8c9e8988fe519aea62b74d7c8add39294c5072b6aacfc4a67f7d0c651ab42129728de298cf,
  0x4aa12b8a90deb92c45702e2b4de1acaebb172508cd2c42e7b0b135c25e6972426082a64298b149d52830bd49d3348547c3ea3a4c88eae4deb1788c5090d3e3aa,
  0xbb1d4d74e8bb1d450a75912528ee0c96a628ec4c5041d6aa69969091ecd750c847aa3f3d6489aa3a7e9ac3aa921d63e0ee615091d4c9ed622c51f3242b489649,
  0xf51a53d173131ea89a8464ac45c962ad0b94f4c6d715c4d45ca154a588852c55b0723a595ea608b9254ad1be269e86f254f9668f547c8f913509ed8a22647d8a
        ]) (by decide +kernel))
       )
      )
      (br 107
       (chk 8 4 2 2 5 15 (p512 [
  0xc1e365588c690843c854a2f4a318c31b24324b1809fa2c4c984dd48e9623bc852e1e3214d82321c333f4529ea6329a295eaa317a9b2a65ecb67a2943f1bd774f,
  0xbd4a4257a54c9ea42630d64aa4223a72234baec7a9013c4f54b97664a3c32562324649e33d60d0e5249894690bd47a982f114690bf67e5bd4129abad4d838fa6,
  0x528c14050f6f10e304fd529633f064d952362a02404f33bb56324a5142bd2b63e132bd8fd4067e6b28dab43827b53bfb0e6b37a5c27a631
       ]) (by decide +kernel))
       (br 99
        (chk 7 2 1 1 4 13 (p512 [
  0xf7c85aa26f94dd3c7a8649e6808ee6bcd98104648a3af92425ea26f551867a8d13226134d91520283ac4adc4c3cd4689e0c7ac855f3f162c1a422435f54deb1f,
  0x498a304c5908c92f52d1325eafe02202bf294c9485ea1f2a2e5d7f1e67daff55c1d7c17b915fa42485922e5132fc8725247642a5325ea1ea7b44c264c54863b7,
  0x506ea7ad4c9a9eb5b0a12e5466
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 17 (p512 [
  0xc6379ac7b64a5c5c6422f2b8c85134b88d1ecf915a3c52dc7a5e9abb169a9a52919312a6a2af448529424b57e8f192a86ca284c5c971e324339f32396a6e9f07,
  0xadb7cd49a8f580a621373d78935b4d4c789fa404f1588c564d067e1dc44cb93ea623b0de31562529ac3369263c3a9bc5198c318ed7a0ec915283098a4a83aaf4,
  0x9ece4788bd9898a5e509aa8af4c5924e571272b6d56eb531fa555927c862abd2d9ed06de56d6951490a2a3e6de13647aede228c929ea5ab26d34d03e4ea57aec,
  0xd9432447aaac21eac4b24ada68c7bc5692c2adcd512064a139f5b4eb554c6cb492122c6aa56e9a21355b2a933d17da6ab60c32926b7d536aa55549ba94d4c555,
  0x4b2a6af515e5c4cf3d97e27b012725fa02b118a4ab24d64c480afd363168391202649fa28af9326aa3168375a990115e84a027b2d2788f14b59a51be43a95a64,
  0xed7e3c78a027ea6a4e4f651466a6b41536bf1f2726567aa29fa584f52d3493c53d2f2beb2ab4d566a1625da8afd2cac5a091560565b5891e05875147eabc4dd2,
  0xf2bd2843b16b9e8cd44d65bf9e76f29e429765e99c5153da4c04c6234993e4af9e61d936b59bcbb7a88c7a9492f40ccc63db46bb18a90e6c304219ef1a42bd69,
  0x5055306b44d693eee219c56c8d53b29ea1bd374f0fa2ec762eca13395f44d1e08aaf6020d2bd28592799ac7ea6a9b4386b19a3a9361daf4de1
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 171
     (br 137
      (chk 9 5 2 2 6 15 (p512 [
  0xb94628d0a25c8f508b15f9ec3054620c8f3dd2de22849d1fc6288ecc6de971062d8b145afc495212fcf6af7e864982fd0419ed2ef117a414f16494960ac5376b,
  0x86b64a47aa5b8f41587a58f1263871638f23aa69ea3f4b7a5241d52750ceb79eaa16489d2c5054a5835b3db069b20e928895085fca51d186c57aa1a0c64ca5c4,
  0x829fa22d7f4120b2960929484555418ebf490a3a669fa25282a3a9d6497a20a7b58ce55a18a5ddc4f5292508a5948bfb8c860f5b1314749897e4ea3efd32e7ac,
  0xbc6721f298b0c6495a9729ac7cb44c571a6a8f6f28ea69122c51625d76bf7ed2c1ae8b23d8647d1d5798b4b8a5afb4db784e98b1d2ed7e2428fa92fd3c4f921a,
  0xd2bd8658d7447e9a98d24ce7b0a530642649f227299535fa5714741d86bd11f4852d929bca0a1a1eb4d969694c54f8298b61c8b316cfb0e7b838f52425260a9e,
  0xfd3e435c1caf2c25a4be8399c5367ec797e1f45f8828391d2e304fd4e54d282a38a
      ]) (by decide +kernel))
      (br 77
       (chk 8 4 2 2 5 16 (p512 [
  0xd14d22565b597618656e2cbb8ea122ee7a58c942630596a3b216492d4245dafcb16093d4157a2e525304bb105929425ccc4829fa8ed6c415fa5698298af63ef1,
  0x1bcf6619de964045b435772d20a5a8fd20a7ecfc893a87b92abc4047eb137d4969aa0c7c4e9762253f58a4a2b602a190b24569057e8ad29e82bf47ec1d31908f,
  0xb95ebd42c5fa4aa5a8295330cfd4244dcaf7e952b12133d9290520afd4b63a1397ed2d01262496127ec144c612b18f84353956c14a6c94988a925e027e8fd404,
  0x212ba4a577250a184a0a9ac7c828c3186c4c154190882cc49aa83213f63e3049c9835523a52a850d20e86b3c52e528ebf443505506428ecb48094133e431f5c8,
  0x33cbd2c467a92509055dabb
       ]) (by decide +kernel))
       (br 181
        (chk 9 4 2 2 5 17 (p512 [
  0x5166b6392118c3316590a3a7b19a5899e8b5f8f510990bf484844c85fa476727b578fd4f54d4147e8f39ea031d056ce5071eb214b9ae3f9417e93d47c35775b,
  0x1d62a4e6318a4ca4e678a533d52589a7436de294284a254ac43d64293a3ac514956b3f36324c12428eb14cf339ec649053f56267a2d2e0c141e0a0caf590858b,
  0x9f298a4aa1908a5534cf3261b2702d325475432166993090ee6b99e4852e12e6bcd8cf2c57efd45e2c2c4ee678fd8e8a19391d478c1484b1314588ce5091e571,
  0x2bcc12425555b1d0324bd7a9ac834b9af0d10d484d657906bf2423f8a0c853f23cd7075d85c90725d0111906f5142c91427c955434f37ab349b8a531ccf1077a,
  0xa04e1a19a9ec952183e5cf64342fcb13e61b290fd4861b87a5cdc66c777a9074b8908aac9543073d55e47509478a3a3a58b150130cfd5f8a92bc8918aa32fd06,
  0xd6cd14cc515e50c851225c8f14e1b073de5c4264a6491d3d4d618cc34fccf425462746333d2e12ecd304b15f8419eb212129e866c9521c8848653914f6db8727,
  0x7ecd2e60e5254d1275a92e4f6731d08f2aa5393c34799ea5786f418a7215d93153498ce4c11393164b1d0d67a8b14f4c993c344e63a29a94a5e1afd1e27ea420,
  0x298693f2ab475364abb0a59092a5f8bf2985f9fb492aab6adf470c6b29f2554d629b0f4d668f5215728b1824194a298b1939fa23c5315c37ac52e14ca6a0aa39,
  0x4b857c951e1a48908ec392933d3fb2912cd41898c852523c504baa6955b29139f193872983d4a164aaa972128f869ec98a924a4bf33dea284c55555e1eb211fb,
  0x972bc84a1aaac9c669526ad9f92a4e057e459321
        ]) (by decide +kernel))
        (br 165
         (chk 9 5 3 3 5 16 (p512 [
  0x154c5d98a3d4a1649313e505588809ad7ac186c9ca6ab64c6c2404358f52b52e3d51e7529aa0a84f653449d130529b0d5d90920b3156c7ad35fa2e286d36731f,
  0x342e4fa50a7466a0ab12b6c50bf3147ae1c4e9924ca0263839ac839861e6cd31476bb57c84555839aa824c5832be0ac7880d554929ac7cf49ec1612424c5d34b,
  0x2027ea858b0913a58a62a6c357e282a6a844b9ac172f5314fe5f92e3b0634c8faf12d24c69a2d298ac27fa3e0c988a530ccf4c5eb0512e1d9ea6bc3576334c94,
  0xa9a98b165a584cf18b41a4811a8c31946198f69726aa0e1d832c24d4fd3147b4b8f94d547091412c5071ed2e51c35422854d20245941534fd4be2c50a5a58a02,
  0x4e48b07b56a627cac41ec84e3d313e47ca6284dbd2e5f8bfa6bf47ecb45286b93aa533d2e2e5412aa98c150d518a7a8d316194d16b552da82a1a9d0b21db3cc1,
  0x294bd
         ]) (by decide +kernel))
         (br 173
          (chk 9 4 2 2 6 20 (p512 [
  0xd49c10962962ad40642799652c4c58e9091e71d49d9e970cd404f590a3aaf3d8b09e6589129724cc50c549c1453d2e5796b1d5d8914251d0fd4759ac32c516bf,
  0x9a0ce0aad585751ea1ea62a5ca1609053d5e77f09782dbcf62427ed34f115b3920a3170590d05771f23a3ccbd31866bcd0749d2624cfd4755e20ef1334669e31,
  0xad3061b052ca20f554e61a5960a15a6197b7f5bc4259b4913a90cf66a2aa9abc4f54349ecdc9890790a1305a68bb4163b272829b9215d5052bcc730dea414af2,
  0xa690929b0d3155e19a33612f33c63b3d1e67e87d2a445cd57d5044d46b628cd554c580a62931415359a66cb120f415c98b49908b91ea49c1c2ecb12959a62992,
  0xacd1413aa3a52b240bb1466932648c92fe977e9ac5053583a3abb07b0ecadaad355f21056d347e9ea8edf642335498491d4d48ec26d3752aa84835a086299a93,
  0x69ea679928b4b9553f4aac343ceca4caaabec747eafa3261aa4a3b415d85b53f507170753d099a856d557d2d4cd19a7ca62809e2a118b49a6815b0d286528ea6,
  0x5c3597aaf84e44bb1fb1d3c4474fd505862cafd19e79b34b50cd7eb15263d42e5425718c339e6932fa265417a8c518acd49899424325fa79c74849eb41509ec6,
  0x41eab0916149841e6e64a
          ]) (by decide +kernel))
          (chk 8 6 3 3 5 17 (p512 [
  0xb59e4d4b157c9486d24628c93d51731829014e456c8482a43311315260acf8f8528df29404b116a3d49516b05434c1529055a4f1678f158c84339317ec757f8b,
  0xb1bca5c4b6c2af1ea49b3cb08cf2be6aa69354a5393f50129b216686793b352527c92b4758c94c1a7e9c8969d66aa6a830d8384ac1d1d2424ac3430cc983894a,
  0x929fabd2c5af0d23a4f521416631f0f1929313cd019085a70725193315888311d35bccb4c9c52962d78685566ab69e6a51fab10d2c929aa08c95d4c51eb6d3a8,
  0x8e8bfac29ac1e4230449bc483c857e3f5af251552860e5563a988aac757f41e4b272daa7a4a4a480a53693e4a9cc64e3d51d49d29908572f4cf2bc94a5dfa4a4,
  0x82bf5014f54f23a3f44d547325e29fc1c809e29c8adb2c16aa0fe6492661c1cc1628bf322bfd7e626bc8450a7a4993515b497ea5a29e67
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 181
      (br 87
       (chk 9 4 3 2 5 18 (p512 [
  0x54de42554636064e51c8acdc64ab4bb9c87f23de74b20e275fa27501929ea324a497a2c4bf455099bbf4a4a6e7a9155a55f4dd7b252b9150fc64c1c7725de69b,
  0x653d4f9a3d547a884b14f590d060e1e73f57cd3a7e4fcf7214752e1053d69aa2c1c7caa68e94d82aab252822434d5157183b2f3d12983d6e4ebb2927a9761eb5,
  0x5887d2a4f54059aa10a3589eab99c9ec8296215e4265c7ca2b554750592a7e23c90c953d24217e9ec2462c869a4851594da4b2906b79ea949095b431a5fc9643,
  0xa264e2c47a99a2c5090dd947a93a8a9625d1815889964a25fa5948918652bf4629427c9213e692c90a95c54984a0a2b45932642cd1125898b01192f592877324,
  0x24253515506024a4f554d23070c9b28f92e97b17464a268a9325886f4e404f93d4b2c54aa1f27ac85019f8f915a2c602cd2e4c944864b4e193212ad94809ea64,
  0x6714d09
       ]) (by decide +kernel))
       (br 93
        (chk 8 6 4 3 5 14 (p512 [
  0xd24acbd1e3a4fc82aab470ce809476791e41480b34470719a4560f5b948424f9a6c1ccbafe19b4d8383f16eb68f9393d4a4cf2530735c426ca9ca3a94c9d2ebd,
  0xbd2e334853d50522a3e4fd0cac1ef6b2a86aa41e0b252d2a08c17ac868f49083cf54ba6aa62136121278d25313e68e2bf470fa8395380b34afcf483c164a494f,
  0x15475ae2528aa94c91932735c3054a64a4e5729a7ca0a90b3d2ef5242a0925b78851928f9f8c95045364b6f11547cfc7e28315425ae48490d050d28231cfccf5,
  0x93c947984561b4d67a7e3c51e28b252caa0dfd3f23c7e4843c643551e2648ae5960f252428e9218a8bfcbcc68e20ec929a08f162dab6cf18252afe4e18aa599b,
  0x51c8990bf4f917f334f98388f4bc353111583bc44259a7ca7e0bf90d568e2c5ae5a4f9
        ]) (by decide +kernel))
        (br 77
         (chk 9 4 3 2 5 18 (p512 [
  0x1e962c682fd898a533ca08f9236ca808f352e92c1025d7d3aa4ab17ea02c9908a59012c6a71511db290e619322ebf5392028389d8997ec10139ba0e2dae5e2a1,
  0x6349909134247e9eb211fa7c98e548fd5e9eb25679dc8aa8eb4a821aea3c5509cb8aadd47eb25621f208f9cbd4fd609723f60f15a58f55f8d5be4b12e498a725,
  0xe30490a2687226429fc8f2b9254747a887c3cf478983219b8b11925e94d929633d6b96c2cb2547562a48aa92525d829b93abd7e9ea1ac9d1922caa94e972405,
  0x4b57acc4d7a38f51093e561989af470cf242237ad7efe43467a0223c8733cc940446f53069e93d2fe4aaf94b2fd01948f38eaf66fab0bd2fd8679879992f52f5,
  0x47aad43d4bdc3a0e52d3f50485baa0ac18a8b9404518757e9e6bd8e89ebe47eb247abc46bac4b4a0a5fb064a404cf282c12d6422314b61cc77a9090f93257a2a,
  0x64548a992fd1098398ecf2c64a202c912983a72f12c4849e2cf3a8185e2c74dc31e2a8e8ea672faf4a599e58a1228c2a4b183d2c789f33d41451a7a595e27cae,
  0x6792144e0aa0bd489856b3ca97ab24b12d47888628c43949294547eb5c6
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 18 (p512 [
  0xce5349051b0caea52a3a2c7b8a83de1cc930e1af59b897252519861fa83e6d87335715768e61cd7afc4c1ea7e8c78728c60b0e2b3729a7990db0b3ea3c9d7b4b,
  0x64509626bb044f5058aa3a674b85119d1e2e4a519d86bd0fd5856d575ea3f4305618abd549b7987af98724286aa6f5084a5e2b6f1ea98d1e0e4550d30e831f23,
  0x6bb0dea1794362b815143b8d7252774b88ac1cd74e5876f10d454fd829073f4d7a0cfe9249d3720a4b8c58e8b68989d33d16f52df495fd6c17e3ea142259a50a,
  0xaa32fe927a8bf23e0e4bc4d427b1274dcee6b9134793749c789fa83a2c7b4b913638a0bf4f19f89d324cf1721ae235299233cc941d1633ca9274f69707e3b99e,
  0xf3744c4ea2c62a0c3ba3c484c10fd5a2b51351b3c4ba02458c731552c91075a50d11d8aa57a8871fc8f099304f5518993d52e25d7e770438eeb15192e8319e1f,
  0x991ecf118b133cee97262a486f0dd3a2856248478a0c9167afc948fd6288b44d8231592162bf28cb627e649a45698b0108322d5a51bf4a3a6e31d0792c24ee17,
  0x9cbe106a1678cd1867721c6687721deb8b9fa8c275ea20ef51a4a6284f58995f4245c9627c94984984851eb273b95f24f0733c83d5b1c58a263241b142b10f52,
  0x735e4a0fda3a6e7790d245c8b52e69a406820cf3bc85254768e19c7733e6e2d5aef511e058b12760f132129b94a798871de8e82831b0c3b8c614d0f3757c58c,
  0xcf23c64be458bf454bc430458a862a183
         ]) (by decide +kernel))
        )
       )
      )
      (br 156
       (br 96
        (chk 8 3 2 2 6 17 (p512 [
  0xd10547c964e5944168e3e5059aa82f590aec335f2534c74d49d4144868e9ab3cc97a85191ef941494bc57b1329a282a6c5527325ea3d602485019a90944de31f,
  0xc94b2922855b16d9a82c547cc961252c9b16de22850593af420ecd4164a5044d60e6bd3c4bd7c57d9aa0a962634b505eb474162a3d5e2555052a6948bd829630,
  0x493d5256687c9ea1eb3761c56960a6a858664be6436524a4d8cf568ad21c8b42ac41ac9b83898d94c32664233e4f050b5554a59374d7aa0a26c4da8c21d368f7,
  0x534a08639aea32a62a93be47998686cd486b247a8f16488ad2d759a88aa969d335f34914d7c9
        ]) (by decide +kernel))
        (br 100
         (chk 8 5 3 3 5 13 (p512 [
  0xd20ab156d24594bd17b9166a962ec91d2dfa1ea7db364e4762604ed54ea92bf642a122648c7a9e2ad3f43d9365da5efe3f43c5f73d56c4de134b44d1e485e71f,
  0x3afd25290c1d2e2a49d25c57ae64ebb112226ca41cfd1fa84a0f655cac478a629184960e9d90898a43053d490902bb242f33f572494b16b890a6d4b23c7e9e29,
  0x1252a4753e4f116c4d92278a4e5abd45a8cd1d44dad4a254892c844dbf4f957a747e97a4955e4c5252b9214944e95e5cca60e2
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 16 (p512 [
  0x8d0944e0a48e6b49292226f5618f567a857226f3d41483a9652d054dd362dc8c8391e11f0731d8656cc71349d7a474fd19aa5c8c5d972cf13d4da965daf63ef1,
  0x5af483a6e11e9db2a9235c89a850726a1d55a899af4958907142cf15a6b9620ec9350d942860e4b9af495d85d9fb1d41d092ab2720e27a89a3d5561bd451cc34,
  0x6ba0eb4be466ad2829eb47252a9962849f3275d8809771510526e43c262a7e8a39494f51d1f4a576cd26eafa8e26e4a5134da8d07263237e850c54fd41e12f9a,
  0x55365948bb28c90bd49317649b3cfd126d77cb34212cd799f2bf866abe0e2eacd44d4227b0144cfd10951a26839fa9ebe536107a693d4161223cd794b3423c53,
  0xaa6d245491d508a14752535d3d58d945194d67c7cad941a393583a9652c8b5266ec38496157d4b4dc9bd6ca388d0a1c4b3d415ca02f50ad142fd58907849093d,
  0xe3e8b915e44d0750d951f5895225ca915e28d26b129258a642c692579ea54ab60a5251f284892a4f5255865248ad0449e0a535424ab0e024745cac4aaa962c60,
  0xa89926b2161a4f0113a7ea3a52c47a1a8b678afa8f412bea3c84fd2433761ca461831d6594a822ee6ac311a999089921b213f69628cfd89a84a0a3a127354759,
  0x11d1875f26547113aaa3f350bb61d048
         ]) (by decide +kernel))
        )
       )
       (br 131
        (br 73
         (chk 8 4 3 2 4 11 (p512 [
  0xfc043f4c35c95280c858a48490b14bd2aab17c8b189719eff5b30682d1ca38fa988c362c8452c95e2bb1413cc91080c86b651a84ad83f9863aaeeca44bc5728b,
  0x714049535b164226b912243a942ad0f64fd863e9724dc85e22b501202af202b89f262ae494aa61093a942c5489ae4f5b22a4a4c328296a9ea123d722e4f52b65,
  0x3c482c5417489595eb471e23c57f6f53c828b94f4416022bcf6c58a886ca5351eab28
         ]) (by decide +kernel))
         (br 169
          (chk 7 5 3 3 4 14 (p512 [
  0xb30ca494d7aa6e020d7652827ea6e8e14984a025adbd07152ca19241abc849e22f6026bc394968ca2a2b974deb727179304fd82aea3062a2a42b5e305c5a7b25,
  0x27aa0a6af94c49a99a9e898a6e96f114b05ed56969ea6de211e50a9651af47
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 2 2 6 14 (p512 [
  0xf26ab6ac2bae2caf12d92a2b6f25abaa0a3d4f9324b522abdaadec89a0a5e9834f4de6cb8961556cac194d505ea2c2b4be4b10f5b4850b3b55b2dee424c6274b,
  0xd67b23c484f69b57decb48f67997b183152da8ad3d614deac29f29619011eca6d18cf1ac47b0c6781d48f67d948491c5bd8b3fd3cf63f11e5ed295bcf6af5d8c,
  0x21176672bd6fb2882d969e9b1e63d58b6199e1f83bb34c11ac460a628495359fcbf23c798fe235d8609f264a0a90d54909927cda47a969baa0a7cd953606299c,
  0xb8b4e18f06b796b5522a96d3c5f8cf45856c96de1fe9f6523c3d56f2428aad6aa5e5
           ]) (by decide +kernel))
           (br 160
            (chk 7 4 2 2 4 13 (p512 [
  0x922aa4c06ff5b06941457a927a9e682c86b6b79495be4e555611013e4f15c8f93c6d22bf12b0d6d875be7ebb29a3d53d526c22032d2c458bf4589fa52c56df4b,
  0x52ca7a9e63d71260462a2af59e890bd43d50162abd7e2e2948fd3152279949c4c84485eb059f8f55248ac16de2c4789828b2bc9b1e24858a913cc1fa9726e42c,
  0x15
            ]) (by decide +kernel))
            (br 93
             (chk 8 5 3 3 5 15 (p512 [
  0x292114abcacb4d649ec79a6cfe284b12145301de2c4854256d951a7c98c9b1164186356936cf07a9938b90a2a971184199c5a58b4696914c649626b3da5f1f4f,
  0xda485ebc466c04f9aa880bc4b922769b0dee9a24a89dbe6b3f0be52d064d98303b14d1a52562f312152ca5d24f50f10ec67bc8eb654698c09e349ad42568996,
  0xc5bc66b6f2aa94969417162aa424f9a6e1e960c69730c3f0f6b4a9694abc82b168fadc9c2126322efe78ade30ef76330ab6adeb0961596b656e8a3c4b287ca85,
  0x989f2594232bcbf2268299e424f1b8e2e4a868f50bf84b0b2556d0d1fa78965cdab6302b6cb4f167973490f189ab7459494d14d96a12a2ca5012aa7ea9696be4,
  0x1492f4af48555109526aa82850d957d416434d023
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 17 (p512 [
  0x7905c5ab65e49697b8b918b0a4a42d24bd22682cb652c9a787cc8d4d1235ec041ede284ab44b5014c45899e46c920a9687cd9549cd8c4d54ad9ad3c78cde969b,
  0x421937d86d6c37877294f6618c92f5e74d4d430e9a9aade26b5bcde2e7e4a52325c910b0adb2d26349809062c4c712d3e9bc7b56bc42f60278906f91f2486026,
  0xf13f515a692d3c43397f4dc1a462e4f93c4c9c5a7a48d151298ac4c8a9e289cf44f5e25353d9083dd34f38adfc1e7239ea52253215f8c38acdeb6324ad405452,
  0xc0460972404cf508b9638a15fa46b6142b119a5697161d6f9aa9b5519b012f6d587ef3a59214c480be4b1052c24f966d347e9f25be5b355aa2c3c515a49f215a,
  0x69e3e428d5a67d2a5fb34a7a26b9b79451f33720b6f918405eac333cf93cc4e94a2e5e6809f2cda68c301ba4ac47f17e47942285629d0ad908772859a5c8cd58,
  0x2594875bc9bd3490a46af23cc7648a916f4dd924326a52562a326e8f01f5f8fcaaa9aa4a0a7a8cd7c88ac042c66a62c26de2966eaf3dd2c29a8a21aaac15135c,
  0xbc80a26a1479ec8482326278a12a1142a946896c05f2212f315c335e641a34f95288ab0301244404463b94657c8d621473553480be4aa8629e3013cc5791ac53,
  0x94d243e5154269ab490d3d58b91dfc26480b354d516465a6decb901aac9cb2a6aaacfc4a5656489d06d86294c92e45e1925ce3ccf375793f2469b99749e7a89a,
  0x5783f15258c04af1623793279a129143afc898c527446a5d4a5490124f3d44d5e8f16562886524a4aa45890c649724297e2e4cd325ea64458bc5438f4b94d514,
  0xb11627a9529517a15d62a11921f4853f499918404e24cbe4c6af10a4ca02c308d2c71e
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 71
         (chk 9 4 2 2 5 17 (p512 [
  0x5a5833d929b2b54d32f2720298c543d4ad31484a6e4b1d2a6b289b2b62a94d260a58432576f104e578ae3d9ae3d531a594b4dbf454969505ea3ecbba4b062747,
  0xfb5dc958221282b354badc9c7e8b56098a29b25027519f2194f53e4b2a527cc9cd75da02176c3294cf45c542bc84d959d92c759a2ca7a898c04fb79931595fb1,
  0xa6cdd258fb043585da02a0b35f630c1ea7dd94524f54062b61c5e1d9f4de96176809e2fb32e82b3f534de4a1159ba628f84255a64e1eab4b5fcc1d8c1863dd4c,
  0x6725e5b1321a2ecfd28d9a2ec07745d35877b56e273f6b83ebf45e946679871522a929f649723090c5b2b2d15abd3d46bbf62b4b9b95f109406974d58c33467,
  0x6cd22aafb5c84a5df6c587ecfc6053d7ecdd05ade5c669fa27a4f69afd4961a137534a54b20315848b924a3f53f5ea6dae8717b11b1e21b4d5054b48c1f8b715,
  0xec4e7ed725a404c93c64a0f633d263ebf6b63ec67a8cc323b8b56d16202cd324f12c696bcc47515c7d6e7a14d8aa5a9493186bf69737066c95ae8f8bd2d4f314,
  0x327a669ea52c8b26c634b95b1e27cc553d4b51d7e87dcf47d8cd5d8de4a534629932d15aa11e29ec962608cbb22aada3b3d1367da8c30de29899256c9728c5b7,
  0x1090d6a68cf1bd7645d7c4dcfcbfa7f5308ec059a19b7b52dfa68e12f
         ]) (by decide +kernel))
         (br 191
          (chk 9 5 3 3 6 16 (p512 [
  0x48f3494c3325ea7b1f2b798ecf17e2fca61ea79c551d67a2c79beef614cf32bc669e6534f93cd5e609ecd722a2fd052b5063d9261ea49bf4ad3064289b3d7747,
  0xe72d0b15f936a10b15f96c79a4c26c93535f24959a305e2cf22a8988914656d9484cb4b2a0b49928c3a4ecd3253179ebdf63e48e8f92b526a69866714c4151d6,
  0x79a5ec617e7b09784bcc4351f4bb040def319d2f635d8cd1656497a972fc87adc9cc4a028ea124859228df217f154765a1fb1547682324b6acac0abb254560a1,
  0x92e4329ea9c8dae3c479a5c79b3c8f9927c9ec90a3e1ec894049309ecf92a6c18e4a44d5f1f8f149a2d8f871e641464b04f3a6825c9966992f3a08439934d101,
  0xdf6bd8f13051f44ca9ade9b356af9268b123cd94cbda3ea37e91f22429dec8b1776f58c8fa42fb7986321c29833a26bb7e9463ede61e75f53d534da5c90921c5,
  0x515f798ce64a5c49a035b458849ea7eb04c91e658a9e4051d648fd78c845be924997a7a96f7da3eafe0c325e73d4d9212266197afd49431816535db5c8f92147,
  0x4ef62fd13ada2c7a97e82a2664a6290a3e15c33b0c9313a52889649ec53cf6b79f6648a6cf92a6c7e98607d4259a7ea5cc3798529e69721c93127257d8fb30d3,
  0x79a8c809e69720c79b3c809f23c4c98f8c91927cdd6de3ce9e7b090a3e7b4b8bec54f5484c979d6c679922276f929e63e458d3cbf4
          ]) (by decide +kernel))
          (br 211
           (chk 8 5 3 2 4 17 (p512 [
  0xa98a404f53a8be7b20a4fe426b0badbd2ea79862d936d72524fd6190a133779d6c4960a4964262e4e5bcc5c9d5f4bab62bf7b0af44c83c5d1d9749d5b3d9aebb,
  0x82d3d7b649eb8b20afb798c751c3f4c1a3ac43b9261ea60d1c9728e3058fa347ef67dc14f651d253f6269b1ea594f593a3e3d66e474c908ee7c4f66d951f7e87,
  0x8f18f1f26e92a8fab1055d5e6d5d3c20d5a594ee19211ef2ad2260a51e276f3dbec51cf5c58f18286790e19d3c4768eb7dedfa7d88ad1c58b5ca0c7c8aa0a4b8,
  0x4fc33dfa7b07727bce8f8b13a7e8f713056af4c60b1b0c5458b04495354068e4167ea29094d692455212125850eb1a0b34414af63b2435d9a94b123363b4f799,
  0xfd1ec25cf65189335e8c63826
           ]) (by decide +kernel))
           (br 81
            (chk 9 4 2 2 5 18 (p512 [
  0xd4f5134249ba8e4dd47b0b2efd3d4275865884957a3c9631580922c12ea899fa7a982b57c85859f9b97e82c55132de8f85cc74ad9b9aefd15a9b90e6bc95e29b,
  0xb7e2c834dde64a5fa35f156bd2dea8b17a588ee438a5985159b8332852e454896b89d27a30e96af99c419e68705ec0582c7202528f367a5c2754a4cb5dea4551,
  0x9a162cd3f49d12a534cd3f5867c8b95285367cb467a82455014c9f2335013f4789fa992c2f9a59f6a160925294871864c90ed733c33d4160b1cf313780861e4e,
  0xb65468a5a0961295f26329e529623c63e7b1e27cabe16cbd1de8e2f64e58e3e6f60beca38b1a59013ccc59f64066f3f3e452b5c3ccef272022c4b97d8b929a1d,
  0x47c8c51dcbfbd8cd44a6410e9347d8af129214ca4cf4a3a92896283c6c244d1d423351f2f55ab122a2c496b5c82a0287668a1314897cad64a0ee93b345e8f317,
  0x4df4a18aa9a2ab1512ebd1ae35e3a29a692564e1625e91b274bc24a0a924d6c2afa9b211412f6033f6682255248b14bf2b48a8b0a84954f5137ca0a22b0166af,
  0x1e4e3f494a031561d0948e9e252a6c266ef3079a5f0e49e8e1eaf3639bc89a0218f6f3d43bd3de647cf37e90108767bf486a9ef39b91331282a2b2d2be8e7b02,
  0x10123e21b3731e02a3b0c1dc7f17c89d1d864bbf44b9ae4c68e6
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 17 (p512 [
  0x29fd768b2f6b7916324bd22c9e4d4fd27eafb24326b73d23eb16b8bf192b093d475fa84d6c90bee6e1772110130494c85ea58c5458864abb7b2ee428ac168e9b,
  0x16cbc868ebb0ee1d94d51cc91372f9ad275ed862154914b96c144550d22b4fa5992f5639875bc86cdd7b14b5be1280bed2e28e2999c5719e3db0e49a5c7e9ea8,
  0xa6a97377da5c8092957e122fd4b7a99266ccdd7d4b7e884ac6932ca82a02415125054919b8b52dea2965364a5e4e2c4c11eb310cf1fc7b669317ec2424c1ddef,
  0x15c86cdccdb1f5f165c3a6f27a5890bd4475ea50a3e9fcdcc5a4e9b96f61d2729b372a927379434b3d8934fd2114d8091d84e1c24e1280909535132721242682,
  0x9473ec7ab1c649ea3ee4ea3abcf68712624d6221c934e8f532efd4266e14af51d4b1639012e49517a4ca6ef5212c9548f51fa80a13375083197a96c35233178f,
  0xf0f6bf05eae4c57a890bd4f6c7242d7ada4c0c52a912754944b5936f4fcf60cd404f64987ba5ac6fb93a8eaf058b147dd1cd62d90d56e6e18ac719efb4985b57,
  0x33b14cd2523b99a7b0772fc5735e128084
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
private theorem sub_10 : ClosedState 218 (0x2000000000000000200000000800200000000000000000000000000, 0x20800800807ff500000000000000000000000000) :=
  (br 145
   (br 141
    (br 79
     (chk 7 4 2 2 4 14 (p512 [
  0x3ab65785323c3b318909a5370108f2b579b7bf44c559c190d6697b53e435f64cdc80af62eb2528466c340ec9b80bce9ed71e28a83bd3c2dabea79e6f52870ea7,
  0x35f34f14a7c8fd3d6621f2f533cd5d2458b2c4492a4dabd9a2bc79b049d33d6a3e565272cb33c3b6284049d43b34ac9fc4053d0bd364bbcc465facf5e8f13d44,
  0x1dca6658630eccb3
     ]) (by decide +kernel))
     (br 103
      (chk 5 3 1 1 3 7 0x64a52cd47443cc45ccb45084baf66e5384daf52d648cd2e58f52672f1 (by decide +kernel))
      (chk 9 4 3 2 5 17 (p512 [
  0x3d3c5896f5784ca5caf31e9e87c771e54c14c6b53d597a84dc3443d3d2f870794389d595212c536484fd65901484c52c431a1d5f372b6aca422c55980b1ebec9,
  0x491e4fd4d89b01caf63a1e9e62d3d0fd9bd143e4b14b9014353632c5b26cf262f2e173491e4b109c33572358872c4539babc48443c35799ba0e9b3d9e6242876,
  0x3c98e871453d6d2516e3a703cbd5651ad0f530f516d1d4d91d21d5f6f9f8af20221b37a485cc84990a5586923c96466a14b14b854aba78d2479538335f2405e3,
  0x8cbc09e43ca9256d01315eb7f4387984db5d0e405451eea77f08729d376f878a2b16af32e872b266bd56515e7a9960f5c09e50f6f9b826d5f3729cc72b2a289b,
  0xe3cd014d8c3a5cdeafd6480a6e79901434aac1c7d2652e20e8757d5ecd2be3cc3d5ab2bd0ea557eb24c90d2bcf566a9c5893729e3a80c869ef92b62b93119631,
  0xb9555250d4b51d197150c23ba74c7a3ab14b898a1d8e9b0b13342f31ebe56d6f1453f6b21eb0166cdcc74395f79abd7a2a4c761caaa3a9712ec517222b014bb0,
  0x829093766abd4a1975b4c4a0dbc87a7ec71963bcdc1eeb266a0e8f15980a8a9c9555bc4ccfdea9729237a4a9685ca637f5bd6243d3a15d56e028719a60eb35f9,
  0x272874a68a8eb2c62a8aa1087d4d37a2ab7490cb439075258a4dcc5623f53f1bc86d7c434c729c99455371d16a196cd3d50e911463d9962629d29cc74dc3c43a,
  0x5058226ef58caf45269eb7a7eaf843b5c976685eabf3721ca72bdfab123290a1e0a753dea5ee1c5898b377ea943d66e9f860a9d365794510f3720ea2b149b8de,
  0x13750c050f1313d5fac11facd0fd25a7a9fb294d50eafb142b27a99b1d5056f25c1fcdc5f99b5f8089727365
      ]) (by decide +kernel))
     )
    )
    (br 131
     (br 103
      (chk 8 5 3 3 5 15 (p512 [
  0xd1725297af52cea597fadd24b117223c7721deafd485920c2fd3d4b890d90a62b92a4f10ee5e95a33531414ad3f6cac996891242799821f5224855a64bd5429b,
  0x88bf0ed227998e555872d172549625ea324668e173051e22e4fe2f81f5ee4b0ec5c9fcdebd16354d1e53946f54885cbd5e6182f50f53f58294bdc555eb215688,
  0x66922a3bc46189a94aa72548f2fcc36090d23cadb0c48afd72f51e219af12952279a3286a842e672aa98215c6948bf47
      ]) (by decide +kernel))
      (br 97
       (chk 8 4 2 2 4 16 (p512 [
  0x52bcb7a854e21d2a56537479491e4a48f256abcc72de9b8cd93a3cf6414b52b6850ea44898aaa3e9e4a953bd43f53a44962a116a3a9122c6871ac8f4ecb536c9,
  0xa4a2c7b5d6ce404f1bfcb6b64f563162ad9ee3d71f6731e182a73797b43887182a74e8a9cc46f5cdfc8090196901244c7add3d37050673d4c54384699aa790ef,
  0x890ea9d242a77aa6cacaaa556cea4ac61ee7ea54bf11e1f9ecb790e5394f3c4f75bd165fd673dbd47a99a18e8b23c6b29de23d6434920229e9ec047b0f6adb78,
  0xd24f59cd6c669725a8ee06f6090a5496a8731c43e8aa798e47e3c7e9ee809dd7a04ebd17a7723c549e32524b351630d509470d30108f31cea9d9685e99a4a9d4,
  0xb79ad631755668e8f31c2830d4a942458bd22eaa3d8f519aa7cb493cd602285354f47eac6af17a2855e7b22c9a
       ]) (by decide +kernel))
       (br 100
        (chk 8 3 2 2 5 13 (p512 [
  0x34854215279912bd2e49bad66231eaf25c8721e50cc466ae56215d210952a44f7aa1d4e1ec2850e58c57c795e3c5195950d4147ecd1622c4a53e94e5acc53a9b,
  0xee14ac11653a0f2aa94c6b629f44e952668f53f5422e48162a650e972923d4f7ad9e6a715e568b5439e63c461cc17aa3c4a65a90d559a10ef55c81f59a7aa1cf,
  0x63c1f8fd1dd0e52c29942cd086d250ec7c9c3e8cd11e7f80bd4f63f487096cd35abc3d59656ec614a4e8c5274f6cb1ac789721ad
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 18 (p512 [
  0x284ea8e5495e6596af32464212ec196be5ea21e5cbf52d1f23e45cc3e624092221e9b60a743d84bb35277cbdd7a22ca5d1c2f547b195a58853d1d0e3dc15e2a5,
  0x5a57996214cb3ccde2bb34c5065a9e93b0516668af3d866b04cb4dc3c57a929692d2bd3b477c83790ecb19a15e871bc85878b9334afa3be5fa142cdae493b049,
  0x7a15ecd4c4c799a7b9313350e23cb937af4f525a788605297a8f7653e5ee262b9172f158c144b66214eb92f5ea4159af34ca6c60894a32af1bcb7a1562143272,
  0x9e6a096503fae4a9379425a8fdbf848cc64af90f966b053b2d16223d0e3d823cfa25a5dacac6cd7cbdc589ee5fc66a453a2c45d334871ecc22c4fa263397cbc5,
  0x448a744093b054047983f1f27a9ee8e1fc8f2724e91e548eef93ccde252808fa86d6c669ea44e2cada3cd388f8088523d3a515635ec43c78eef943c3c31d297c,
  0x2e0a870cb2bc6595f05439e747a5af45c8f910d485e610182a4294be4de3cc4e9f68e10d3f9d4f343b34414f321d9b31658f3508414793dd1d5e19aa592e914e,
  0x341bd8f24ef53b8fe3147d5798f638c518aaf284d6334f565be43e59a2c61e65bceb62b628cbf35acf271f2519e74f146658f19caaa4792d57896abca30b151b,
  0x9ad0e21cf352e8ecd57ac42e4cd202972fcde1465a963014390112912280a1d463dae4f57c9e63c43c4f63587b2352e5fbd4439672c56565876b9087658c63db,
  0x7c894b14cd202a38409fd7240480ae5f248a1d467997e116569e61f28765b3432cfaac96328f4f28ef978ae6921fa78be542434fd28a79a4ecb0c50ea79b2c3a,
  0x23c8929ca109d29c5c94f65505ea96b04939963065ac518aad0cb28d0e578871ea62d2e4e4b69eb51724787aae4f915e8f1f2a94eb34
        ]) (by decide +kernel))
       )
      )
     )
     (br 103
      (chk 8 5 3 3 4 13 (p512 [
  0xfe0af74794759c2b8ee4be2d5b2cea39193c71690c544b8b63f8ee336a6524f52e451a7e8f94747e1c79d9f161fa3fa3cf3adc1459d7a28eb3e2c5382bdefe9b,
  0x9866b24752b44a5317ed6c52c79d9d2e66d8e4b58ba3c141e6adcdc415373bd1c977ec645194756e0a96a1b1d0c12e50e4b8c13c60a58e1b1518262cb293f674,
  0x638fc60a731f8c90543421dfabd305e2464a38a78fd9cb3e1c63d1d47dfa4f427c86cf5b66cb3a8e4657a8ea0a5363e28eb3bd4a1908f54154f28e3f47e2b8b7,
  0x68e4a26e530774b17260c64c9163a3cb5fa1723265afd495ee3ccd1ace5fc79a1c8f6494d1d1927eaff5b4961a8b10ec3848ca5217e8f74550d7a8cd2a6f5284,
  0x28dea909211dcb394de649d4723cb3d2672
      ]) (by decide +kernel))
      (br 101
       (br 100
        (chk 8 4 2 1 4 14 (p512 [
  0x787a7c434f679a1e0f7053cd0f4e87b3cd058090d2d2909e701272a681787887b3c155e21c9d1535950f0521a8e90579c052e21e21e730513182bd445c053f27,
  0xf50e972964a9313c60a434af4743c60ac5226021e457a1afd58829b5c82a0257a3b2d28afd4e9013f49759d058f8b121e3223a52a2ca13e5393f642274c55bd6,
  0xfd35e32870af5890e9085ca1c3d67afd1fb2186cdc535398290d3c5054e94f809051217ca83014a47b131af8fd2ba75e657d213c4a69825e94a79c1482c6482b,
  0x471af6702b9051e6021fd629b0f55160a2c63a4764248632afa39ec35c7c9fa5ca6cf52bece3d4f13ccfd1eb3900e338f54955e459313d536485393c69347828,
  0x47d2124287a828091a1fb0f484af
        ]) (by decide +kernel))
        (br 79
         (chk 8 4 2 2 4 13 (p512 [
  0x525b312ce96d7d0f868a3b34d723b15315e214544932bd0d75191659c86c54780d632fd18217a892c6c2304f592c54928bd4948b1f4998ab1458ee25ece66ef9,
  0x9dea58c646697a3c50d2f40e7998b21b670c23f5e286af52e3154510e9d19af118a7889b66ac68e474cd0435153af318a7898103ac64f0518a21c54a5ad718af,
  0xfd86cc4a7abe1354ea1b1547ece25c23dae4ba1b15c389d4764f0110d809fa9b837c3583211374
         ]) (by decide +kernel))
         (br 82
          (chk 7 3 2 1 4 15 (p512 [
  0xd8a894a3a51de71590be43cdea94858b1df30f060ac4c522c6b7991d314f94b8b119a7a9313d521465e648a1c6095e8e25c60c651d10d6698a8a8c58ebe66efd,
  0x872be9d4dc9093110e9d1624ba4ecd7997a92c1406bb3a1c9715915c7a9bec29289713658b1cb9a78c129e7d9bb5c584e2508cd589255253762d1c3cd8b1
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0x494f486fe4c4f59c8f592c148a9e61eb15414cda3a6e3d64b1922a629012ab155884b9e7154b57b1d7c8b920228e7b9398f050ee4c58e4c6524c5299cbe61e99,
  0x8a2748f66d949398f1d131465e656a3a92af45c88766ac421d464d901274875ebc60a06b25cc515e4950eb1d1de6f54dc1295cbccf54392e92d3c8aa629094fc,
  0xd70f37ccdc7cb1c336028c89b2760a2a4b5285f28f1f26290563a8c4f4bf80a3282880c54c57ca5e3abd28e8ea4e909275e9823d51f4758a172871014866a8d1,
  0x44d88ad9d37299fcc53d50ea3086e2c5195359155215729c9e3631534f1af378a8a33c4fd628b94351950a5df2066a8c9780a1c80a0a4bbce4e1dc81274869f2,
  0x73cd0f66ce60a2e4a135cf3172890ce3b9ae35d4586877434d721e62b129e3ce5a87c04202892456a0d78a8d7628d66f5492a50a3c9899ab398e12280a72cd4c,
  0x19399ba8ef94159a40541484fd1f28b18ea362c743f632988a11fa66a6cc72fc80a3e97a08cd588cd4a5193c41ddfab121d5319a7ac943c5ea26cfd3c66259c9,
  0x809fd364595e4ea3347668316727992a8719aa69e34793c14989363342527f66a6e8e638afa72cd6b85699a0fecd4dd1c51b1e0a5f9bc829464d87b26cfd0fe5,
  0x7efd0a121a871eca93355e07d26e3d9fc5f2b9390b93692c272050ecd0f6f14d85cb35253f5451e263dc52928b0d4c46ba8f1951be428c9b146c53cd725789d0,
  0x1f4b50b98aa6c2862ac5094a1a8766829d1cb5579
          ]) (by decide +kernel))
         )
        )
       )
       (br 156
        (chk 9 5 2 2 4 17 (p512 [
  0xa1eac9406329883cdeb318285b47ec647eaf5e661992292f182bd43d54926e0b31b3859d7a64c15ee5653114690bd4f32bc9e8a2a7acabe5eab6acb15afa3f4b,
  0x1ea7315552b44dc942b49731cf62e536bd27a4fabc63a8a4c4f1929635155b4982856a9279d6d7b1864b9e62bc873d94e29cb1275361eef545bf632c919aa9ad,
  0x1bc9f08c751fcaf16a2d95e9d051d4d1ea2c3dea28a63c3cf19894713a63c3c9ec563a9b5ebe4ad89ba997231d35305f22ce9b0b128537251eaa2cf5fa13d799,
  0xb0692414fd12782a2aa31faaf06f2653a78818b2782a2aa323cfd6198e1832745487314a14f95e7b20a8790f455811eeb258d494f59a4944b27ccd5796343dae,
  0x12a4a715b53a049d61b044dd3653879a2d8a57582b57a83d98b1543c405624fa6d5e2c44dabc57bcc3d68e4150f3ceb6c5116b385729d9ab51eaa289ebd5458a,
  0x51eb914e7ba42c114e4b9ee1830f27cf71ee975e9011f50a29d5ecd0af5cbf45e962b288f2f4b1b3bc5370522a59d3714e3cc79986a9adb149b850a2c9b4f90,
  0xb3c550e252c3c551d4bb342993729eb6c57ebcc2cef343ac6619461ec62dee53b0d27182b3986668b963cc3334a335af41ec3dbcecf49ad929464798f3264b24,
  0x51d0f454f117a988254a35ea9a47d49136bd0b97ad059a0d75b62c5527809294745c965b3af49f1369b93e101
        ]) (by decide +kernel))
        (br 165
         (chk 9 4 3 2 5 16 (p512 [
  0xa9474f1471f165a7992a108b23cc37aa3e51d9caf94f799464de5d4e3e4c97b86190e2f5f31904daf6628cc1466a5a0eec7af52d7ca8c29541325ea96bce8efd,
  0x4cc3b1e63d8735919105404c9b4aaaf5cbc9d6f57c50905455eb6720a0f55cdd59d1ea3f8aa5b4f45bcc5e9f2649e63cc9b192a7e3c79a3e0bef37aa9e97b389,
  0x11b0511aa57a8a164a9c63e4eafacef9161c385ec172e14a35c876097e64bd4a10a993af40deb92fcc97a94219a30a6f5cc9eeb8fb388abe42e4464bafa5cd61,
  0x5154f494a48b3d6d7250abe2a18f4f2cf310bd8ac9e023347749c4b69eaf829270970bd4babece5325290aeb5b7a858c046ba8e1ec8d2c40f6777a99b0593a8c,
  0x6be2b35331e8e6b9311eb0547ece087b3a8ef552450acf0d47de21f34747dee3e4f18c8d7145aad1d678a861cb4b1145a3ace4355951480b065a4c5e2f951c94,
  0x7bbd52d2c4869e230d1f28f2d82b2440
         ]) (by decide +kernel))
         (br 77
          (chk 9 5 3 3 5 19 (p512 [
  0x9ca7464f78287920b193ce3acd26263e027a8af23243bd44eaf49fc7dfa1ae63c04989f23360a9d96b24589f26b858c159a29247d9cc719a58c050d64bc71725,
  0xd4789f31cf6c97894727d0153c96cc4af137515614fdef1d3cc47a3ad710179a0a948877cbd44893e28dae1af157a8f553d313f60ac111f27cbd808b11e5495,
  0x61a6f29669474a50d31cac915435ae12a4c8f7157abe5824c48fc04f514d4f60282a1a47ece4048f63cb447d1e4061a4e95951652fd648d7263052b454e0acd1,
  0xa9ec35af2d0d715f0566a322852d98c8592f31eeac8f78e95e30d8f21d8e4550d475ae4b56198847bcd054a4439464ebe5ea1ae7ba6f6923f5920b192ce59e0a,
  0xd96b5cb0cdc35e027c91f56ebe07c617e96196a5d7a19aa2d94bd3d443a7b190b18cc7c51d4f8ca530515d2a443d054ea390d948a3c150d3d4a798c3c808596e,
  0x10fd60a427cb354a23290a628095d5bca922c7bc5c347ecdc62c876ba8a479013f66ecd4f8809f25887e9ea8ce2cef470de5791e8c84f949babe5195361a2c2c,
  0x1e2a35d378f8214ad7aae54e47c3f856e2a87a1a7eabd371aea12b92e43b35622057f5848947ca11ea10d7cbd51f53829876f907e7b1ae8692f2d2331f4e962c,
  0x2d19a8f8aac64c0cc6febd15b1ec874b94ef182847d1ca72ce4051e29cf2870af5890e47e0a13b4728f0f479ec3391e3da7d92fd2423f52d60894bd4668afc5d,
  0x638a751d1f13163cb59258c1400e9980a423dd7a3dc8f669e243c51c9f0de4393f7f8ca1e5861abd10d48931878a3af63a23d3ea117a4fabdf21722c55360c7d,
  0x8088fadc3d213c43c50f7aa5a
          ]) (by decide +kernel))
          (chk 8 4 2 2 4 14 (p512 [
  0x923d4a35d4f6af9ed9c2bac35191e4389d25c8f3d84bcb4f559d16f703f51a1a21d2e17a3e932a323c973d9611ac48abdf24584048753561579ecf364cddfb5b,
  0x5ca9486a92a1b3c841f95f4bcb480cdc406be4395f1dd8fa78f51463d55ec7a1cc7b3843c066e7b7995f28c8b2b23d47ab245f9167adfe823cc5f30c4292f2d1,
  0xa17eb24b394961cafd8cc759ca6f321a26ecd35cf5809e21e2f54b4404f68fa5ac92c60a10a51d3cbd57c7aa3e3d549ba8d7bfd9c18f7ca9e9e52541b3e5c2e4,
  0xe2dfa3dc7b82b0c828f74dcac9e262e2d868e8a3c55ea5147bcb5faf90f61ad0561ac64150d2927ac3c82a1a4058f2d928c5b0c87125a39ee4bcb41ac8f6190e,
  0x4c47a8514f1a3
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 163
    (br 131
     (br 103
      (chk 9 5 3 3 5 18 (p512 [
  0x797e59dfa59df32917af32af055dc64618761dd8f3d895bd4548f518347dd4eec7be47ec15360feb92742e5457ec14c5acf290cd5a5f21edfa1eecec1a3d7713,
  0xfef31557a9fa53e5b299bc8443a9617acd03eaf59b053cc2aabd4b59aa592d54be4829faa7b25094d8f1162833cd0507796942f924d1626d4f16a5e99c8f12a4,
  0x571eb4b2968aa6b614b57214e51977651ed4f2c424ca15c99af97888ab34fd2b4b0aab5707ad54c559ef72d155b394349948fd2f6b1cb449936f51ea9696b58c,
  0xc151614c49dacf622e9629e61bd43c4f530e9f293f5055d9292525caf4556129ca5a2f4bdae652f53f40feb966c1536284a4a9ef13f5619ac5452df29aaaa3d5,
  0x4c12cac99b8bd30cf529682bdcc90c97ca0b2d4e95519af30a92ed7a7a992f91faa9c151e9b19a5ee52438832ab494e4b14b4254cd4b4c17a962f325ab299a58,
  0x8717e30d0641493c5a2c499055fd16a98acbe5294dd872b16279a524b69eb183782aec799f34b336aa842952f933
      ]) (by decide +kernel))
      (br 73
       (chk 8 4 2 2 5 17 (p512 [
  0x94147a9922e56a3e85ebe612772fc17277278c933a3d36314b93247d5144871623d59204b17cc255e2125c9292e4fe19d5ef9a798319c4a9ec4aabc95a3d86bb,
  0x950e1fa7ab14f112cc3b5a2c425f27a87ec8492c15e25a462c159b1ea82dfcc354e2a25aa28c990a2a9b1372f64a96b0c2e8c52e512af54cac204f16586497af,
  0x3fbe536242b51bc96bcc4554a6290a5ac143d6623d6423ce2a7f0f95ca8d0e172529eab2b248a94a7a952c50ee218f53fbcc9687f428f59c952f9a7b2c2c462a,
  0x9532d55447b25212e4279316495f197c89c9eabd2627ab260a2e62a324f52ff250bd7a992a90a97cdbd15b5a6c2e4f33f894aa7050fe43d2182bd42187ac9521,
  0x3d56f23c62abca2c144b521505ea54c42
       ]) (by decide +kernel))
       (br 121
        (chk 9 5 3 3 4 20 (p512 [
  0x5968c31f29b1ea7b1861f8f64aaee1e12abd0e29892d50952cd0c3506c2a2c047aa023d6828787b21e96b98a84d976f94951528a5cd960a21c8796af9416328f,
  0x94d556552d417ac56c208af93d42f5eb1515594c945ac64455625ea5a8cc168abb2ca7aa9294a8a9b93726cbb5e86b26d37519632c6565f27aa743e68abb202c,
  0x195e88ca1296be51552d1496a32465153d56f5c864bd47c9eb311f24697ecd292928f549612acabc4d9215395ec3115669157ad3e5226a4a6aa3369721464534,
  0x262808f94264aa5e2d464045a96530d3af524ac55fcdc2d55e62aca2630587a125050f494568c1bd98a95cb48aad6af618c5304cd13a87be47aa56b922b0521f,
  0xb554959a2d2cd3169a3d50129b4b50452cb166c849ac6572233631e4b533a2f5295a5ea8cc553b6126280a56424f90eebd9296b4ac9097a9d7a81b8ee9b4ad86,
  0x7ac59a3d4cb648cb629013e51953c4b60243df28ce2c80a72595eacb09b669868b4e949252a7c3d411f3195c84dc2487a75632f2b9b588abd4b9a5dbcb491522,
  0x1909455055888ac24f92754a202cd414f55059222b3122a7aa828ca857225a80a0acd3e5822b3094150f494cb6291520aaccb496d248abd69f290c340426cfe5,
  0x22d91504a5a833126a7cc648cc3c52a334f2127c9093e5015552d6
        ]) (by decide +kernel))
        (chk 8 4 2 1 4 15 (p512 [
  0x51eb352266696a7714989ae4cd99d1ebb26e988ee928aaa6d358098f2d450b1e8f55caf4e85a9dc94adf695d88c99a0c14ea6d0e5d95f7b4ae920eebb406c72d,
  0xcad278941bf929ab9692a4f19096b54cbd92866c866f2b18a2f4c5334a9948cd2d4c5408fd5c8fd13aa6aaaa0a1ef51fa9a9eb5712966d254e18b292fe9d578f,
  0xa1ef1943d21c78929facbaf716252bd19a548a12a5ee80dacee1dd4e485254050f7a90f4051e9b0b94ded63d4a49ea3d50f4671f7b1dd0e1329d4051e8b1fa5,
  0x102c518a80a3c5257a335
        ]) (by decide +kernel))
       )
      )
     )
     (br 103
      (br 147
       (chk 8 3 2 2 5 14 (p512 [
  0x4a9cbf7ad2c2e60a948955eaba44d05928b9568b28ec53798f93cc7c90564a4c60a0a798f94e91353d7223e3a3ce52f50a160a5279d248e3e42b49547af46ebb,
  0x851f29382a128b18a4c95a9a96c31d4554cb1829197ce9c2f582495f39b95dac22d2b7c8669e25571e7b5e92519a848a742c16ae1165295b0544c2576554e0a9,
  0x1052aa2a663abb795d4332fe0b572127ca334f1823c4b9ab9e78f051c94cd829f22b482c94828fe2624d0945433a3263a0d16414f90
       ]) (by decide +kernel))
       (chk 9 7 4 4 4 16 (p512 [
  0xe4ee2e5eafd8e87b5947a98e62cfbb0a634b2436913a6498e6294b26ca29727731d7a465eb051726299292a0a2127bd9c6164b6122b055eca4d39367dc767313,
  0xf74e98ebd1374951898a4a28b592e4bf43bf4122b8acab97ed24a6bd60a3e54910953cf722b497c992424528a5275322855abd325ea3d60b259492b3d44d88f2,
  0xab8537ba6e571d0b0a12f52762a908c9063c54f747863937152653abd0bd8a98ef5929452e531454797e8fb2ce3ecbbb798346569b0a3c639612e632b4dae920,
  0xabf9825ee7e8f4388f9b853e927ad34cd53c55f32b0509ed9a7a8ad5c8c317a7aa6ef60c76495a7ea6d4f11e63cea0f7669f29b92af478cb5f62b48f3ed050a6,
  0x9252ca4fc8421ccd215e61828f4dcc73c64b090a54a5e7157a8c109326cc347af58d3c43060a79c64968c14a60a8cc84929e617ab1485861ea3f86f8b19c5324,
  0xc824ecf4531d363ee9f398c830536306d70524b0990bdc8a91e9b88ac94f394890d5ca9c94f3316494f347aa68753c305258485d30642c98290529e94c955778,
  0xcd0e2e4c90ce98bf479ce69f1920a3c44dbe6d6cd9f62aeb5a6c8b3ee522cf293e69618f053e41f85cb04b1aea962e44a4f9609729b47bf49489498f054dd5c5,
  0x79d847c8fd439e263d3c7994e63a6efe172f93f4cd0f35f93e8718e9b3d85358cad19a63a6d1f1526210305848cd968f9639495390519a949e2fd4d4993e484b,
  0x5ebcc5e99a56a6a3e60a8f1617cb1cf111e3e7032918a5e96126c875c9297ea621438b668f3165
       ]) (by decide +kernel))
      )
      (br 121
       (br 159
        (chk 6 3 1 1 4 10 (p512 [
  0xbf28a3f6629b0bd47a52d71f2c70cdbda1c594f5a2a524c55fb5ac22be9b2bd7fd1cac30367d195931cf93d6f616598d14c7b5c3c94931304af3d62b21
        ]) (by decide +kernel))
        (br 147
         (chk 8 4 2 2 5 17 (p512 [
  0xf063c15873b91e172bc334c18aa32324a57aa1d9660cc88bd32cf5c38a3ab9214248ac650157e2c5a56144905ab8f5c3e5e961312bd2582b2c4257a619ad767b,
  0x3c274b9479bd762717aab94e2f4f5cb83b21c15e962d896af15d649863d4d625a9c5e992c795858c543352657c150f6590c7c9163e42f4cdc19dc87518772328,
  0xc319a8f9585e99c638ee1f08ad8e822ba3c809eaaf6596b2d6cb30e2954d65abd0920284aca43896c3232cb9657da8e962928c983499dc0fcee338a6334ae61a,
  0xc64774e8a317f35caccb52d8e4553946480c25722ca52be4b5a2af460d57a5b0c8289d172bd1f2a510e3b8c592ac5463d557324c3866e2d97b5836ab876af10e,
  0x2ec5b3ed2b176b1a97651f260a344952b2335d275f260549809291215ca136566ac4575f28495a52d217a8f53e5822128735d9aa5196b29655a8f54c447
         ]) (by decide +kernel))
         (br 144
          (chk 6 3 1 1 4 9 (p512 [
  0x294f926ea69faaeb2484a0a1ea98ae48d8a8f5414bf54b043d559aaabaa687cc54c940498ac2b15c86b1f5310acc14f9439af154e9614966ecd
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 16 (p512 [
  0xe7ca944e97232e52b18ab34862c52917263abab08baad2a2b342c50e63c16d6acb46586962d761afc543e531bcabab48c71f27aabc7ca6e0a5f92dacc675f2b,
  0xb966c54628c5325f2a6c9562454a54149687ebe632c92328a8f91f3155c87cc55252c68a4245662a84be6c2bd0fd53a0a5f8f931c1fa9cbf8ab045854510ec31,
  0xacc5422b614a55f4b0c14c8c552b35f241509a087cd2cbf29652cbf5088766ad7151193bc95863e5055744c5014245654532e9a5ebe58a3e5824a4659429d15e,
  0x9f6988aaca5494259a46529424f95258221329928a6bf4f96482be9ecb0b23ea6e0ab10c91dd9632e9e61aecf70f0cd8aa9a60a62262cd2b925212a297a2955f,
  0xe2bcbfc18afc5d3c8626ca5324668cd305fa21e0a1738b7a825af4cd2bd260f994b04ad2f48f3fc546492d16f5eeb3192e5f2658b2cc60a2be9b5edea9d1194d,
  0xb17eb79176b61837109b29f34f131334c6299372d8a725a1c339255786eb382e0eeaf5f94f2bc57afcfe2bd1ecb10994a8a2fe32bb096c3138c9163494644995,
  0x6c4e23c773d8c5027a480b66c54c92631943ebc7d85725a8c9dc58afcb29eaa74d89c9f28cb2d5e2ce9b18fb1b06fb43853dac576b2b59167da1c5dabf162ec8,
  0x23d4566c54c91fb19439ecaea021f2b2a3ca4a9c8c9dc5194e4f6b829d7294d242c4f960993194d8a70cb7c8a331ede23ca727b5c19ab94a6923e45720ab18ca,
  0xaf583150a096298bf5821aeb1a9ebd7cc648ca2a6b9196099a19af93148c98ec1b2931a0cb43b98e232a31b8bf17e3f8fd4e47e5763c4c632774d8c52121fc4f,
  0xc72c298a9abd18f490cb3f5628488710eb166863b5cbf1627cd3c1268f7ca6c6bcc57a1424e99a40be466ac54a106cb1f22ba62a0a8463
          ]) (by decide +kernel))
         )
        )
       )
       (br 130
        (chk 9 4 2 2 6 17 (p512 [
  0x3860bdd534d843134cd26c4daa41fa950e7b478cb09c4784b21a1d57085ab9ea3d57645a9652cbb5ec4c92ac6f72ae9291d3d4bd659252f4cba591d9cc9de29f,
  0xee929fa24b318ea1e314cd8ad4d3a3ec4c69a26d27451061b90e4dd4c24d53494898ee566585aa4c7522a87d4d36431763d4c114acb28af9157a9a727ba8abd9,
  0xfa18265b3484a32fd11943d82c9a98430871358caf21e871f632c659dc873d8c921c9c1927d3ed9628c3db2ca7192ad1f2f59c88cb04c92b5fb452ae3a94b55d,
  0x192b2a8228d62fb2d70f438673ec3391e6489b879f7295bc6494b453c54e23c5a825906cb5895a23d4acd10ec97bbf48e8fb608cb40519192f59c92d334c92b5,
  0xaf754ca529c44b25375715e328b51967f62992789f62caf93ed0f478218974f06d23d9a6489d1b5f62f4c987a6cee5ec5d1366719a98a3201b2c4c57a64a128f,
  0x50f7c5c848e9273dd62f1658a318ec53c4a7a92c99c92120278c74b7a8a5bd9258de262ac55b4d17e0f64ad194788b51c946697a528a564b2c4969aad939ee17,
  0x24519368c8cd4754f314f922596a4ac48c97665893ad65ddbd4587af66229c628892b57b0f8ace47c8f924e95b258e2fcc57887cdbd45172c511da2adec9162a,
  0x8a7a87b64b1c658cd9385dca4c73dd3643c5c55254d9abd4b6028f23a7ca4e3dd271928ca959a4065a326429d0f993a7e7bbc418e78a9f273de4aa48a7c74cd2,
  0xcd147313e44d87b3e5
        ]) (by decide +kernel))
        (br 142
         (chk 9 4 3 2 4 22 (p512 [
  0x94985eb063351ef72c2fb264669255e9214b54f959f7011ae1ae335595e85e571526e2c4f708e9e19af74dc3c19b153f51918a819b89528d1e29f2b78a7df2cb,
  0x8f649013dd7a9b21880a26fd49487c24f148478cc5690bb7e8775183bbf542275373ed25628bd314fd47847bf536f93da7c8783ee034d58a420f7311627bc3d1,
  0x9888b26cbb50627159cb0c6297e4d8bd2995319253ab87e2272b43cfb4790925644d1e23d3a78be47da1e89cc64a35d46424c92628cbe4424fd3c5f3251f23e4,
  0xd7d375548993ac53d495b24f11ee84909aaa6e878f17a8c53e6034d0fd3d4f18ccfc5db0a879ea26e033192889d3d3721e7a9ef314244de4a988fd879eaf926e,
  0x9314fcd729f0fbd83dd5d0f5d87729a5ebe4bf2be9496a5e90e562d565157c5abe1ed312b5764dc4ca32a65c9133394f0f478574a97ba6cbb4ad27226959ae80,
  0xe26dee2124aa72bd315325357523cc191eacc3c272b15ebddfa15e7b17a9cbed46f919a9687b879922f22beb914d3db26c2b6a831317a4ca529fc64ab9eb31b5,
  0x5ad5553d2b48490a1f3f3dc84a0243e7f2529f3921f3115
         ]) (by decide +kernel))
         (br 101
          (chk 7 4 2 1 4 10 (p512 [
  0xeeb2a2ac45e9eaa595c543d4964d866c55454c562648b14a67226c6497a519dc8f7ec3c8a9192f5150f523e2a96cde1e78880af487264479e223cf121c56569f,
  0x10a2f59a33562f719a5ea4a286570124afb03fa1cd7138f65646299a5
          ]) (by decide +kernel))
          (br 156
           (chk 7 4 2 2 4 12 (p512 [
  0xd9167da8d3f13404534cda4961494c150419d1e1ed3a9f89c54669ea29eacd4d8653e4e949150a18ad253151c3c628b0a4a2e25961d2d4189a1e2270f4de92fd,
  0x53c335f6a0c9c4c549669827a8bd9294b26a52e4a90b041e5493
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 17 (p512 [
  0xad2962982324c55a95d424f75e847a56a4d84f14fc4c2a759aea5a7a9614fc064a09fa599b2b0f2a4a56176a4d852b4fc4c78ade2c52d98896d2eb2b1c65fb57,
  0x47c3d7af7498879e294c650917af70f722e1e959774958c909ee214bb5e9e293192b7a967890f5da7e5afd067425ea4665a26b613c52d4f8f51ee4f926bd4b44,
  0x5e94c4d8c395a1e8f28c29263478a6a588f204534d90c5897a524ee2f5467b11abf9462ec7b4eabd3e2cb2123c20c773d8d1ded1f0f28c8c83db0d921363dc64,
  0x2871dc914da96a3252988d64199d7a5ac9089e5613a316ba53d9444e92144675ecac22cbb11c3ca497a3b9134265687ad51e1ec3d9dd4f0ce90cad5e4dcf1077,
  0xb8aa33370235291311e7bd258af12ca5796a18a776096113a49c6484b157aa34fc9487ac617278dacbb53c8c91950a9f0f136315463dbde9214b8b5ec4ddac0b,
  0x762ab2af47d919899ef490bb89bd42862a7b8913071e14ec5c4d2b61dea21cf796d14314f6b796b17a6090c7b8c8950a6218f6c10f6c58aa74305ee7d98a23d6,
  0x1ebb2ca60706a9d2e4e17a629e36b52c2f6c30925b017b8c75fc939f64a9ec4eb14f10af26cfb5e98a5ecfb2ed2a26dee26ece8f127315f67b91578a8d262325,
  0x7b8a8cd404a1256f59a89d26e78c565a90a7c31ed652cf14795513260897153c6fe2f4c131462b5c91518bd5fca9a8a33b53aca264553fbfa3e562f4b0a8b6b1,
  0xa1a49495e9355ac54cd21e90a132d0b95d92b19d4ef517b65d4f879ee90c0423cf508d4d90ca32967d8872d936
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 103
     (br 141
      (chk 9 5 3 3 5 17 (p512 [
  0x715b1fa9bacc1cc71f263bce9e26cfd4647e8cd3f5494ddac4c5fa95a3a5a61353ab96562d4f2d6a723ac711ea7d5e7e1927cafb4f63d8113690b1d2d55ebf29,
  0xd0ab686b361219a5e9278363d537ea6d9f0b17c89366d3eae53c7c95f1e69b7ecdd1331e5b1d2ca5683c5373144e920c92b5394dd66a696909109669f3911f2a,
  0x4f3167da2659113a7a9c7c8f986cdc24d8ac7508fb28c456cac795a7da6d8b262c0b07132be9e8fd0f64ab24930aea54dcdc4da26c75e8a6bf4f1161c1a422f4,
  0xcd58e334606b24c51566af42c4c9c1ab2a7d266e131a7a574d54eae20ea9af483a2a55ea63f6429aae483aaecd96be457d4f4db1660c789fa7725e6e4858e44d,
  0xe93153a7d254e0fa50a629b44d8f60caa992556b2b585dad34929e9a9c829eb29ba9dbca29faaad3e0e2c42c4a35ed7d0729e89cfc4da2b532be9f9364fd26a4,
  0x1374552515fabcd49fa9eaf8a7b345f57d2dab852b357d30aa4c266e10990a6c875166afd1139f95f137535eb5649b1ea496513626c675344e9e2128744c54e9
      ]) (by decide +kernel))
      (br 143
       (chk 8 5 2 2 4 14 (p512 [
  0x6565152e429d1e638adb363b09213390c782c85861758ed6d058689ed154d4951d89d7c9f8cd7ea4a4963a1922c57278c153d44e421eaf38c8325faf33c67335,
  0x8ebfacefb119baac2b2971b3e2d3655d712e2aa9457ed3525a5e0c1bafe79a0a20d1d959575d8cd19b2524230ecd59cf3608bb29ca5b1e4b0514d829ea78c553,
  0x129895963c5f58c24cee4b977577ec74a2ab69f882a32b98ea4e56d212b74d4771e17d7f58c86a339f2c6abe1cb1c9f36f304b20ec68998913758ca77ec749b9,
  0x59d3d3173f35229693b36134d13f2973d2b497abbf4b38c77d9e259d573c5764c56717a60b1ccd4dc943c4cd2ee
       ]) (by decide +kernel))
       (br 142
        (chk 8 3 2 1 3 17 (p512 [
  0xa63c4c478abcdcf1414b1848934d44f63de668c4269f8b105669ea26593255dab7270f54d4acd4cc9ad8c94d56f20a1eaada9866bb939af31d635bd377da2739,
  0xb182b3455d425889378b25363c5ea5dc94bf884962bd9ba5a538c514c14efe47a5afb12e19b4faf91f5b14f4fd574c59a7aa6deefd2be4c5830fbafa9ef729df,
  0x6e638debd02957b099bb349498f19ca74f61263d199b98f2b2de2f5373dcf1b180dcafb0d4fab8a9d5cc75ec24f7958a324c6f21a14efb050d4eae7bcae12244,
  0x53c566
        ]) (by decide +kernel))
        (br 148
         (br 175
          (chk 6 3 2 2 4 10 (p512 [
  0xc90b3ce5376b52c4989b5e843af4a74dd1efb22aa7937485823369c9f3574dcaadac31ed71592cac7a8bd3d6ce7ba9b13
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 22 (p512 [
  0xacb0d4d72f51f2569093d47aa54ad4e6d6bd1053d6128c90530507b5aa6c95dc9c424f5aa99223c3d547393054b93955525590a92f6aa555059296d4b08ecf13,
  0x3d6aea6b025ec36724643f608cd41cc1649ec4250d49819f16cdbd5659c98353ad957525051f254d0a8492143542cd16f2b5e6a9a724152108da314c465e69cd,
  0xcdaa87a9f30d9c9190fd822b4b16484ebd4a6142789ea831427a8f529bcc82a1ac90f586ce5164151526f6b1ea7c915414f5418c7a0cf6f3a58a14e50d41cb88,
  0xafc82a339f5d8fd0f996943097d855deb21456564348c906569373f5259c8793f519495929b29a7ea7247becbb0162a1b4c26ae8ca2aa7cac9ca9e95bdea78f0,
  0xa8fa9bec3f5f69ca56425193f4928a6a6d09aba7f2b04dd5d4b84ce4426730d26e7ea0ec9b5bdca790e62c874594d4dd250f52859a54c84326b72d4d85f19c4d,
  0x7564c6aaef509099af5838314c956972f522abd84e2c84dee6e12145525b5c167f2b090bf4f9498fd435211fb31a49379694fcd88292e9bace5ca6c3ba1c829f,
  0x692dab8b9424b13e69e53d19484a7e2d875ef4e56c669fa32662325ea9b21a43521abd349296524ecf45b5aec033505c5a6ea6a7c247a89cbd509b5c8519ab95,
  0x466f27a9593c51e2c5529b64dac62caaa72c3498c34351e438a7b34bdcb4b11372759a7aab4b29627ea5ac91e23f545b59e7192129bacea7c853645d6c7aad29,
  0xa9f8ba9a6c334a54188cd25574dc9bd3536534accdd670c35b545245e2869f34910d536135719a529e662922f5aa8cd142429557aa6cfd568b79e2051669e325,
  0x1ab1dc7aa9e3bb0e3d48aa4223c594f61d7b5bf4e2fd4f564aadbc9c
          ]) (by decide +kernel))
         )
         (br 137
          (chk 7 4 2 1 5 11 (p512 [
  0xa62d274fc83d9d7631d7b1f6c7d9cbb4fd3617e4dbf484987aca9b270f6214f5615365145b1ecf5acd9ed629e4bd9d2529d4daf87a9eca58f6556b3675367305,
  0xb52c26392b55692c119295b1416f3ba6c5c9eed65dc1caabf4a58f693adf392427ba4e26e9631eaa31c49ede9fda7067dabf4d2fea7a9
          ]) (by decide +kernel))
          (br 147
           (chk 9 5 3 3 4 20 (p512 [
  0x7a9f2b1ec7ab0e4dd074198f55d87109ab91ecdb1e833da574ba68bd14b12c3e59a828ef16524a65849cae5eb4d12145492a2a23c5957298c168c5384cd576f3,
  0x57534c5d96e2566c6bbc1c141f32bb594b1eca58f6c93357a454a2c1d8b20a3e6d6b4b1e31eaf2b1ec3d64207bc7e2d72a2d2e6a3d49ba0e8303d60b9f4ded6c,
  0x33707a595d434acbc4ace6e7b5709616f3e43456a3cbf0f556ab24e96f51a0cf6a59154653921a47c94ad5daf6d64948b042d2eaec5acb7158c4c50d8395a495,
  0xe72a5892da52125692ce66a554c91ecbb27b0921325a6bd41ecbbc58cdb3ab23e466e2c78982bcaaa5f94a5cc343d9728698f214269a4ac4ae727ad54a9d9e6a,
  0x6495353d54309486d7392ceb7878a4e0e6085b67d07958c0b3e3d8ee9617d1e38f16d6395de567ab8f50ad5e9eac115a5fc957620f5b4948319abb4ac2ec834a,
  0x3b345896e5656cc725cf655d1912b255dd4c4265658eca4ae92c39072d692aecadd8caba0e8aad72bb48bb1772b45697352d216e565d854d46f530c7acd41eea,
  0x41d0941d2d630bb8699a5e8c52f509928bd55d2b608c14f52552deb6b08
           ]) (by decide +kernel))
           (br 149
            (chk 8 3 2 2 4 14 (p512 [
  0x2d357b3ce6f6b1690a747bc478c860a2d7159b8a792d25aad3ce428ac158f5f3427b8f1639538384f6af093ddf2798f93cc54cc7324a9bde0b578c882c1e2b35,
  0xb572428ae3e9af3149335453d60a1f2f1486d2416a60f1306623c4c55a6b30542433553425e23c4f53dd8e3c5f325098c26a719ab879d65194567e11e9b0f59,
  0x19b1510992a6296d5cf718f4f0416128f2ee4a4f62af9242a7a2aa2af6c7a0e9f8f541c24e
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 17 (p512 [
  0xc60a334b92c5058a9a70cd7ca0a9b1e250a1b5725b4f90d34a5ad679a0a564aca127abe45fbce4a1e76b52d4f8a8b09e2f54b43e5e3551595c9e2a190cd57707,
  0xec41d2c8a98e1734d30492a328acd53662c9b0cd2e96a79cd5223e4f10c379cd463915b7acf0541dad164f53946545272a4a323e91f575bd251f24ea1a7884db,
  0x514335fb05a98d3cd466d36435b162548c72caa49dcf564858973194c4f114da492721292a992124325aca8aa90b141c560b6b3d98f3e48a8ec90921a69f28cd,
  0x12159d196498f5fcf5a988a9eb0948490a328acd5e63f45969eb3e0cf319b1582e2c3ce9e4792554d361eab88c7a9892aa75782a6cee119a9a6cbf1fd2c7c94f,
  0xac98c878a736719a5ca72649e73125a4996b118c9868f950d3449a5a3c6aa3d4ad50cd6421eaaaa5a9a983091825c90a49a5a78c162a5bc4b69eb3c158f242f9,
  0xa1eac9a68849eac19a87aa62f118f7f263671e23d4fd6495a3f6738b262b3a9eaa95a9cd2e0a434669478b4d52d798aab340f98e3c4454d522f94e4f319a84a5,
  0xe29f9295748492d654d2d6a58f555e435f0b67d8fba794babd4e725ac82c8519116ab8c522e42c912184a1b6306297b09b5a43397cbdc63c93525fa5258b869e,
  0x90f65c9329b7c9252f5e2c710e09b8aaf58e1dc668f93c62aa4a33879fa3c1094dc9411f0992d4df33719230d4513d4c6e2bfd4dfa24cc190a5a58d0d3c452d,
  0xde69b9a909a9dfc3cd3627c79e3d0e7b1267c87b2f48114f5f29e1db173514f4d7994d29c53e0a24cf61fd4c1e6a7b2d7eff8729229e90bcc1e6c5508a19697b,
  0xf95143e54233519496925ecd55f28a3cc33a7e3ccaec5a1c525554f
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 79
      (br 97
       (chk 9 4 2 1 4 15 (p512 [
  0x7dad5323278933412a74f26e2ee3e95bcc4069a78aa6a7c9487b266247c95c9c8fa9c50932fd3c5378a90f1e35f54cf313257dfa798a951be450a4284c56731d,
  0x30bb84a32424f11ee9b22cbb192284f184d364a484f1425fa02e3b22c9bc3c41c9c408a73ddfa3c532671165d85dcac8b929457e9374da3c54ab6a37c8a52268,
  0x8a99a62992a73dc0970f59d4e7b8f751be43cca356df282c9e8a56c8acac9594655e4f6b78cd48a91924ef1aba1a33e67c67539763b119426ae9b17727479475,
  0x1f319799154648aa4e79a028cbe51e43c8b21e9385b5189b79be4b38a73debf0516779aee1a55cb38bb35e3e93bcc898d759d278686bc4d274ebe6de3cc3f5e6,
  0xd2117695c7c95c9e9af319a2f4ad448a714e4396b454e8a5868abcad7b113ab97cf72735b11e23d4e7b8a7455e3450ce21ab76f14b539ef0dafc141ea62c04f9,
  0x32f8f7ad96b2964d90d5b0d729e2686a1e8f25aa5a8e9b5f11593a3e136a735e1a3e4938de8914e938f54b5f2814368a3151f4348090f62982819b8f935c4dc3,
  0x3d4a587baf57160ce4869e2abbf45aa9626f1521a50c9d21608f11764da3ca5a8e4a5bd577ed3452dfaab94655c47bf4a
       ]) (by decide +kernel))
       (br 121
        (chk 9 4 3 2 5 19 (p512 [
  0xa94ef94642b60a7c8f940b048a8a0c55674d5057ca324d48aac34d4093af5a28f5202f90b147d9a43d8a8119a3d54a2cafb4adf31d2d6608c7a92cd84d366f27,
  0x427ca02cd5e96947c629657c9eb154645d9f6334b59f6f94667a4550fa687c9eb0f405199cdbd3a474bca631f52458a929aa62c52ca5e96240a922d4c523c814,
  0x524f986bf46b9364350160c7cb5a7226d4f4b5f30f043c3d9a3f4cd608f5304fb80c269b371497c9ea52d460f6a904eb532c808be3daed9a3d44c96a951f6a31,
  0xac6cd4b8974c4b5182fd1498d92b3e4f55ec04809831f11f1ae93479013f4f940b16822a43e8c21f4fb35d8a5ac935e9823d4f986c6c12640c046690e96be636,
  0xc4da9e3f6705bca9c1ac53d28c30952f54986b85e96a51984a9aca7af92b25fcc58a32c9b12a4dc6c809fb2b1ae7ea947e971a7a4a4c89b87cc51f6682fa4c2f,
  0xe69ebb21c8b62a9c304c521c404fd486fa3e66ad786840be51918aaf4968a136a7c349d3152518a20535275824d64a4d4f92763287878609ea57e1a62d354ea5,
  0xe829926c1abcd78d845caebe2ec7aab6af58c2ed9ab1e1c7ea1ad78fa5c69c435bdae871ae1eaf94d87ca6d762ec9b03721cc64d89b6bbe6b61ae632191b58c3,
  0x8e896be4c14e89e9e1f284c547ed3e56ab9a7316a314cd3876425194073e7e96c4498258a6c84a9b4f8d90d21ba74ad1b0fd46480a75968de0c31476a38fb5c8,
  0x2127ca631da781a87b7a9fa60cbe3b16d371b1fa18a814755eb190d4dc7c508af7c8a6a630106f096299c8a94d4f54147480a758a5bd416088ebe44d58a60a32,
  0x1010fd4ad9a282f9202404fa84d355e4f50d4c509
        ]) (by decide +kernel))
        (chk 8 5 3 3 5 13 (p512 [
  0x1d9633491a587b5d8bd47d59c281e5967abc69a4254d3c54a32d4b2968faf4b198c9425e72a0909272c9a6939464b1426ce5943d64a66b2449592b198d5e4f05,
  0x26723d4e334ab946b104e98afe4788f7daf7632be877b862af5651832b21a6293a4c4c55897d64b2c2059258853b356760aec3d93a435e211ec121acb64d340,
  0x96928cb86a33311825e8bb658b17d95b212fb0cd8aa629ca5ece11d92a3369233310b184a8219a5f26c4b93aa51769594b59d3666b244eac6631fab8c1192a79,
  0x21f3d23f5749cf71fa7a9e21fb41464f15e8fd3d4f11975bcf9eea510156d0d8d996335fa971ae4d9
        ]) (by decide +kernel))
       )
      )
      (br 97
       (br 175
        (chk 9 6 3 3 5 20 (p512 [
  0xbbcc51992669fab39e6c131eb7a2a455318ece6b635d571af530d78aa136131c1aea6405e6c195880a2ac759cfd1dca9a425656d609fa9e847b36635728e971f,
  0x25474869fbd4f315a44d5e4c464c74f97a9ec8bb58849f253a3cf31ed762ec479726721280a624c592c711e9f93d3056b6bbe6570f14e6b87b35d67167538ee9,
  0x1d1095eb5d2d23b57b090912c50b0423cbd3060284df442642c95858e1f2809eb1d9bbcc496cea6a9e31c8f1eefe799253f4f3167479e6bfd95163e48e9f244d,
  0x2b2626096531e2a84a4a244a7264409e2c114e425598aa628f7c89b9817c8f96090d5351d3e5376b2a627abd7ca624756590d6def39115475425e8ada9dea595,
  0xa98a8f7ca9b3516b4fd4aa6a2a14a9baf4b17cca64a5355718e5399c456128994a2d565bca3c4feae47d5453a2a90cc429d012ec83ab957bf96544d7b47be583,
  0xb6b90512d84ac689be454f4e54d6b311e294a273fab88f12a2ecf18e8f14769aa545478838a03614dc80976c93c4a73151ef90c978864bc56147cfc1a6121125,
  0xd6b8aff671f252d7a96b5e4a3dcd710559e4a90bd52d60894e35615c4aeae3052aab696d556e223af14a6436babc4c2553f2ed1eb594fcb9152ca5ec75291eb6,
  0xa58f9514cd4daf64a21abd28aa7be583290b92fe3a1939752cbb53a0a53ca7c14a3b38ad1472d2f5ae1dc568ef1d59d0513d3d4d6a7478a305ebe4f18ebdc82a,
  0x574cd4850d20ac110551afe2c2a2dfd4f8e9373c4cd4588090e7b18e868cd3c63a215f29bb58f94369725146b5a96434abc74
        ]) (by decide +kernel))
        (br 142
         (chk 9 3 2 2 5 16 (p512 [
  0x33f6a6314f5798379e7811767b93689c9486a269bd84314572fe59586ca23cd744eaf3d13787bd5f25c5691370f4dc53e1ef3147539887aa525ca630f47e2b39,
  0xc27c8de2032b44eae3f5eb6b64852a7f6b126a9d94414f995a26c9788a69ea9bc3c87bcd4f54e63252da8698a66937255ea27a6f519fa43d374f4f719a7aa1ea,
  0x9537953c793d4dc84cad134d90143cfd7a8a7be41bdf29d2027c8de8f628a6a7a5351e86c24fd0b1849379fa9b294059a2c51f2aebb3e5271f2a6cac848fd58a,
  0xbcc79e5cba07e4794759485136b95d27f6b7b88533480a7f1f10595919334f19fa6aa0dad8f105a693f4c4b58f9ae7bd4cb7a8313abbf423d265289323d422c4,
  0x13d43d0513b5747e4e262849f2579bb3449cc7378a15288fa4f151054f65687be58a23f150a30fd19ac97ea1485ea4ad572564d92b1fcdd9b8f12b7a86f12b62,
  0x11f43c2ed2b809f284a1e47e4ec51ea55df263a1e336f993af48fa3249cf543c48ac4bf5e95c7a90f2f4c54245e9ea4c541548bb31523052ae63a4ea3484dfa7
         ]) (by decide +kernel))
         (br 148
          (br 193
           (chk 7 4 2 1 5 12 (p512 [
  0x15e85ec1d9a495ea1eabd336ae41cf77ebe4870a769d7629c45a0e1ea582bbe44554242b3453c574de96830ee4e4fd8753c9fb0e21edea78fdab0ee8cd5d36f3,
  0x49c5652783b2e8320e92c4c9b06b4797e07c8f4d957575595554b92841d9abd609317e9bc4e9e220e52c94c
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x1d2182a833f10190cde56314cd414c914efd2ec21df229dfa1f2c5564c933692a10fe3dabc4d94f5bf4e63a6f2d878335176b09ad5ed620ea72928f5d9ae4ef3,
  0x4f2bede9bc24578f59f8f59bc842c4d68b4396f55cabc2455d9a62a0b5922a8cd3caca8a21eded5b169b86fa7e9e5a19aa5bd4fd4251929629cc769caf8ad3c4,
  0x263272ecdf57a9c142747c993212fc4dcbf90a2acd16950612336ae5a67f9b0f5848772eca790e9cae0d6146649aeb655cad325674dbd455e1285378f515e234,
  0x99a8312678a2b5b4ac669528a9e29b3d44994f5261e849ea95c942d70f29ec983a5652deefd159ada564355e2b7074aeca3c50d7ace493a561fb0752c52def19,
  0xc899eaf1614f95743c6633f2127b90f4b92893a126f3dc869124a95abd6093161d672ce62d94b3bddfa21aad2124050d5eb04519827ebe4aac56725554940464,
  0x2436b6628f133480a7ef50ee7a92b43e7f650ad1c6428ca4e5259b57077c583e6386b47af45e99266a14de27ef52b2aab149aa4ecd21e80dbc56e7ec9438c0c3,
  0x955722a66cd43b90d4557aaba5a6f21a66a1d82434b5c3cf718a7b96266c1cb2aaec19c9553c4bacae4a2f30f4944e6cf4525731296f713983d3dfb530cd5e99,
  0x2723d8b24a9c9467ed5c95a2749628a3334f720e639ae84d9c5da573f2628cd5d1321a8ac9d7a25680c1ca37a9bc638cd4795e406b60a524d7b0f3c5364de562,
  0x7aaf48f11ecd19aa71eea58ef251ee434cd1de92ab9575eb045ea1a7a99b392ceab92b3dd39a29ae5ee62fd2921fa9312749669495c9
           ]) (by decide +kernel))
          )
          (br 154
           (br 124
            (chk 8 4 2 1 4 16 (p512 [
  0x3a568abc42d6a14e8a13cd6a66b06922b292aa6a7c1c53c26ae2570f4865a20e6ba272b495eb4d05726e0ed5a962feb7a4e771e266a4c89abc1ee0e41d5ed783,
  0x8b25a492b495ea96883a4a7ed2487bd52d82883d3d6f4fd0f2572720e2fe6b26d1e52d5bb795b63e3de6871425bd5321d8ab58a76692749443de692b1462b349,
  0x5b29e9b2562158241d1e52c9b519577e8fd969be0a2ed2149d4b4acc725651ae490a56a724295a6d0f2928793683ab649c8aae6566f79e3ca591549d8b52d2b1,
  0x7a87d19d0a9694b6388ac3d212af2b49ed6f313a5c98e7893955d2527b073dea61ea6b24f2152ccd7995c3d6727ea32aba4a49d633d5252b895a3d0728c519fb,
  0x1074852520e51d24fd10a49d735714ec720e92a9e7e90f7a9193d527ab8fd96d4c4850f
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 16 (p512 [
  0x2a0e9ea0ac98c88c94e9b0c58acac5c8f54ac7b405921ea539ad8a3d517071093260ecd0c980a0b27439392ce5d94a56bd50914e2cf5935d731f20b2733642f3,
  0x2ab91ea7e9013f4f249d9a4ae963d57e57a08b7a3e6bc54f514666ab6a6a2b091274ae9a335052ce93e3e0ec90cd93a2a3d63ec19c84d98f0f2972d042bd5825,
  0x7ecb5835325a1af2d55453aee3e92896c554b958a5c54c99389e9eb072568aae47ab1c8aa57458490d24462c041168f26d5a5d9614354ec925693a2ac724e95a,
  0x8fef19290717aabc9d1921295a4f5b2568cc9466c5672424f123e78ae5fa224c7254ad11e8c88f92bd47ea4f571ee41e4a56e4f671e27ac34a6aaea0a331f29a,
  0x57a49527abb1caca0e5794d4e5257aa923d4af526ce2927a8ce579ac8aa029b478af4e483d24f5b78c930460a7ef563a1c18b1580992868c98c9094045260e93,
  0x3dd0720e87992851dcad92183a7ea68539a64af549c8497e41e429392149d735706760a128090d455e21eb072b4fd5caf4bfa4ab3a7e4552559e923d
            ]) (by decide +kernel))
           )
           (br 121
            (chk 8 3 2 1 4 16 (p512 [
  0x2ed69ba125ad415d895c5696f943c5bd4557c169b270a2e2d4e93ab65bd3715749f36bb10d29dae82b1f5ba69193245dc3cada4e35e5b0117305a0882d5e571f,
  0x7cac0f584dad4b92a564052b486833715a6698a454b397618e6f80a62f90fcc13357a45465e9615d76f928a9bb3431d6751696830ec6299aa5cae824dc12d412,
  0xc1883a6cbb136b9b5907b1c64a298f2da0863a2c4245dcb51583a6e9b0f1ea9685c93a9c905304cda6ac321aba8231d575147e961515f34d5067e65cd731d19a,
  0xe5ac99292d4fccd9088f21b0929284c552143d34185525364596bbfa7ef58a8868bb29d72f5326423152196d049698e5392d6088b2e6622ec98c1c45b1c29d36,
  0x63bd4af19b1518f2d22a96a1c8ad145e99a176bd28a63dc549172f5808f525a84b3496b147ab1e2e
            ]) (by decide +kernel))
            (br 130
             (br 169
              (chk 9 3 2 2 5 21 (p512 [
  0x63e33d5dfa4e52b0c24292562bf49899a60c560e2b4c5037926bd4a9724ad4b629ac2e5252b507379013047e3b0b2ce57a8fd6ca68539bd8204e6f92aee4e8f,
  0x6a1a5664a7e8b91934d24e86c947b93afd37880c955b3f71f1f1263398a968a6c0448c2464a123258eb38c74554ec18f8c72d226d8f2511563a4ab7acf398783,
  0xdc3d94f5155b257252697617e43cacaad6c7c99a16c7b4398e5dce46293a5697e63c957a302c90f94660e51ac5415796b63c52e4a98c65092965d84f67abc9c6,
  0xa70c99c8bd30460be62a84a5a30464c3d0992915989078cb1c5a64a5ac4e53b1983d9c988c54c6122746689b60ae2f183d5c2fc64a022b4fd2fcf75b2cf4b8cb,
  0x17aa4c54c898228cc1254bf4ac7b2be4a404953144d90abf2be2a9d136258f6b910f4dc3430498ae5fa86c645254f4ac66c551983a1222b0718f21e0f2b2ee1e,
  0xa7a7e9b2fcc5
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 15 (p512 [
  0xc58a305721e485244a3539ac2b3253054a2268790d5a7b1ea498ce3ba6cab8bd495579389387aecde2bc1b96a3397a5c9093255e6b2028a9673057251a6d0e8f,
  0xea8b24e8a8be41c4b359067b378950f719c7b7ab04b90b97aa8d0ec7122136cd315e28c92731e1229d824652557492a72609492bee284d35923d4854547a9923,
  0x84a4c92a4e49d25acb250f6f2b25c480d6592a097a1ea42a2caf5684869ac91835b5392b44d0f425154d8c11463048528d4e5c9ac839822155a4a90112a56a75,
  0x6b2bfc59bc3b95e6490645a5643c24aadcfdea57acb0765c87afef7232909fa26c9d1ed45acd9f168714e29de249e1a49eb65555b426b249e823d4a72bc49de2,
  0x83bc1c29d4d5660f3f1272712144c2daaa2ca9de3570f8f720e51a72b922692a8a49a923d4909735730492a933fa692b07c26e0e51982b9a0a9c78a8a86a3246,
  0xa6c1cf749caba727ba7e3dcfe93bc490a4a89a1e93c3449d411165dae4ee5387f0b925a9e5629e2622c672ec7b41
              ]) (by decide +kernel))
             )
             (chk 9 5 3 3 5 16 (p512 [
  0x3c83a33575fd1ea78b14252d11547d2ccfb1f3d9b8c578cae4a0877899b0735cbb0c5aaa332510935e1ea7cac4ae3284d5cada96f721e5da56466af2d455fb53,
  0x45b4ad70109bd6cb0dae1b2717653e565ad47159c8bd41d27ab8f12d29b9e29b0bb5883d976bd534dec790e14eb10f65d9bd8f21d0640567118772706098a1de,
  0x9faaef537d34a790d4b4a329f3d87a127b96153d153364e29f5b1629eb22baa6c378ee4a91e0ee9ba495ecd0b5a1f0d3dc9c3167b2b13d33612f58397110ec11,
  0x24e8993ac133539478f1324f510f7a99c2748535a3d4e182bd1fa9c94684a4280d5c63890a4b2b26d4f0724a86a2b3f10da489b136932ec5b5ec3c4ad7f8790f,
  0xd5c7aa1a435fab8ce47eaae21a7ac1c78bf495a4f395e9bc669ea3d4cd3f5213d8831eeab9ecfe2f4f51ee90a4c7ad5d8e578c13f47a9fb5b6b849af4af2e4b5,
  0x13d4344c5158693178bf48999a7e
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 67
        (br 82
         (chk 8 5 2 2 4 14 (p512 [
  0xf304b96289b09b5c8ca6711e1bb1c9735853d37c7c6c47a3282c9c864dc3f2bc4ba0e579944295ec73f8af15e0d6cbd3c145790afd0a95c8659373560bd53a7b,
  0x2441f02658c5434a966983297c83ed9aaf1f26691262b2d1a1f2cd4c54d1f2c796826ca76095e62cd45ca354d7a9454b4c7242b918e5c9eb4922acbacc145c8b,
  0x5ca84a2cfc2e54548509b29974d58bf49e93d84a424853aaea5a4352d9485397e5866aa6b1490942b9172a92d51af514998ade63866d24fd21a7eb2e5232cc15,
  0x2571565884997152a49d292969aea2996c10c549a5a4295ecd0a16299b2794be4b3a5aa58c532c9346ca733466abe52224909829d15ea7468af59ccb2cf4552c,
  0x92cdc65ca423d4242a345aa4210aa727582304af668a124d8a
         ]) (by decide +kernel))
         (br 96
          (chk 7 3 2 2 5 13 (p512 [
  0x76490958c3c7e9f23f535404f9a49313365a4fdea2a4f52843e69ea731c80a5d92102cd404c958c6c565624c8de2843d53ab92c52e1ed460c945d2c83cad4f27,
  0x31c40ac4c598f19252506333707ac558e9bcfc7c8f94e94e0cb82b35413d62a8c832d9a81588b113a525623f96a9b0fea764c1c4a5374d9353d853a6cc
          ]) (by decide +kernel))
          (br 90
           (chk 8 5 2 2 5 13 (p512 [
  0x7a02891ea4ad8a80a4ef919a3d602589b447862bd67a96c1e829912229d0112280d65655348098f217c945434a298f4127562122c54047c992c71f2aca753305,
  0x89d87cfc2759632c6b9590127537071719b90d314cd7c8cd7e91b43c84d3493a1e7ec5480cfd07a0ac40da44c051a34862b349d7c8cd7e8f53f4cd2b68d9fa8,
  0xaf08faca42a721a8dc0453a6c2ea5a9d139404cd8d9913f4f58c8fb26e1e891653d6369
           ]) (by decide +kernel))
           (chk 9 5 3 2 5 16 (p512 [
  0xca12c523480bd58e2e4b11365fb3448b14668cd31672868fb29c8697ecd316caaf06d588f6102b166886ae58acb0c95797e63cb42fa35c850f5c95262bd53b05,
  0xf241d0d5894549d3133652314b115e4be6cf6c9c584cb344ccb445c3c29803abd9727b78911f6359964dbe4359ec29d8a6484994eaf5ca651e4b43e8f9408b94,
  0x9aa34a7a5687bf5722bccb31453bf52d409414b50f868b921e81434a499628a949471543526cd1016295e588cd06956d9b15464adc3d729921a14eb92a45cb15,
  0x4854e61a435155659611b8691b44d2602a2d059a2836705ccdd26284a71365090a49274b96491b5658b65262b3a2a7ca9acb7eac4335626487d952958a345b34,
  0xaa065284be58a21e4ec55310b92062a9bc049ba4b0926e8095e7cc6c988cb80d1445893c55457c8a6a9656d1b3269f658488126f2b2132765ca48da6e49e2a62,
  0x531c66a7a08cee6ba8c8da1e9d0f963aa47a88da8d3d7c835bd60ea70a731e12bf62a64848718da4294a821962bd492069b154a4535972528a49d726b8af2e48,
  0x528d88125ca35c97e23c458fab92a42bafd262bcff156688aca4908f52bdf2cd3253a12e8d1927b3e48da1e8a9f33519214efbb392eaf0f522b355ca82bf7e88,
  0x84d2d8aa90af7ca522e4af1b4913f5ea3ec7c8ca94b143491a3eae4e220e6b47a9c4994e4855d4e48ca729088d8ad0453a2a44ca572548509465495f0946c206,
  0x8fa4ea0d96126c527420c5313ab6891073f7d8f58d85732c4adf3274fcb651527334508fd4e8c744c0492a1256c868db14659fcf6af12a405ea13b015790921a,
  0x31deb0121a10afdb299a9d042a4ccb4e93780886a4e0e9b21ac51426287ea749110d62
           ]) (by decide +kernel))
          )
         )
        )
        (br 147
         (br 199
          (chk 8 4 2 2 5 15 (p512 [
  0x25f284cd4f61822559dc5c251522ac7514628f511e7b5c949668f53354a64ca47cd644566abd378bd11594a6a60b3484b247e4f463c85293d49ea6e92c269b4b,
  0xed4520a5e94a479ac466938329aaabec7a99a4df06518fedf8b0cd3e53767d4d4b95e26a8ea5d9f3787e29cafa7cac336529b98e5190542450ac4c6213155145,
  0x9f7de6c6397653831d29aebef063354653d4928a90aeca4a9e5968a2729eae99a2c54f5255d65866aecc937ca6ce293214648ca3a82ca466a0283acecbab8bd0,
  0x59c4bb196f08f63d8c7ecb13723eceab87e2cf494f5377deac8fa9e0ec272af2923c8491e2f8ce1f94f6f358c72329edbd7f18f4f0adaaa7aa4afe31e9ea329f,
  0x4f51f2bc4de938312ec1d9c64897632aaa48c7526c66f2de5bd929b99a3f18e3e505a6afe04ec7b1d3c4b95ea298e478b9
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 18 (p512 [
  0x36384559a4adeb6b58c3d60eaab2e334b1ab919a5e2c4d4f564b1ca4a621ea8ed5c66e7c7acc6d72920e2f84eb35f641cc12128097a589acd796b9f5ddbcaf9b,
  0x8ccd2ec8e8bb669475753c55c4f84a328ad2f1653c98a2a83ab2c512e54946cd292c10b97a9822159aa50f54066ac99492129aa0957b5d2ca793ca7ad65ae96a,
  0xaba3e424c15248fc866a3ed655ae9a94b242b52e5db34dea50cd275f28086297a51c251f4866a5951f8a83055d55d7695d054953466d3d4b7a91525ca58e9152,
  0xeae971650c55ed8df6a313a8296b8aa42608b5aaf555252ebb37e9c4249d07bb291a8eb1c4850584a3a8cae44757329176a2a9255c5ed14a5ab2a2cf6d6f90c7,
  0x3551923d5013259b45b58565718aa1e45642588f58ed0421297bfa4335b191d554c14c5351f29aaaa7aa6309ab87dc152155c358976b2fe2e48a9932bb5880ca,
  0x59ac2729ebd52eb098f2b09741e56c910712e892d45ca7a5acacd6bd16c4c86b2f4ad4b8bebb37dac8f941658a0b3706474b148466a035920230480cdd396696,
  0xfe3d545cf8d66386b4bcac4792e274b15095abb22a2c52e6395e5d9154269a9ad2d7a3d42e4f54e962970f93d4b9192cb55d2ebb09d325eaa76084ba0e35d074,
  0x3d92ec914562af5766f11914c89909090d357097564b94de12838f54c51541e522250787a659a3d4cd1ea66a964310966a5d9222a143152751e4252ecd324c5a,
  0xbd45687aa13494959a589a45e94e7aa76ca3d4c93e4a75aaeccb98a6483cb34c9b3965a784a66af513a4bb344594e4bb2426af5335462252ebda58972035711e,
  0x45d857d4dc51597669819aa53671266490925d9b6f22a4954e5e91e17a58c25194b99757d2cab91d23835
          ]) (by decide +kernel))
         )
         (br 199
          (br 131
           (chk 8 4 2 2 5 14 (p512 [
  0x54655e28c8aa1a7b22acbad886c9519125809832d4d83b9ad4e564bda2c8324c66880c9519849dc92a328aa9cde19a9b22c84a9c9bb16b8886c250558e0c7f4f,
  0xf1824259a31445713014657a1ed6216f5fe9b63090bd43bb36aec3ac6bf9194b6de9b358a6a92b8dbd7f4dc90a6e5dd5c9492966a0ab1c18fc7ab063b85a4f71,
  0x2866a424f543e9b5b0be3390d466ae59f0ecb578358dc94a643594d367b28aab9655ed5b09365af645d36c6325452e45f91e2ff2d35a749315758dea49a9d366,
  0x14509617c674991e192832ed7b19d9695abc87ace478cb2ed57a6d8c2f8ce58cee0dd4e17c770ee4799d269b16755caaa92a2921
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0x2a1286d3466a972b09b3b98efb1f64352960852b14c9304ce2c48e3f0c77c92b19aa2c6e9b5f9b8f9426ce324fd4e5152fcc11012c62a5c632b92aad3d154f4f,
  0x4b98efb9abe4b1b3d8c66a323f466c75722f47aa127cda51925a7ea123d632678d858c552918aa595f1ed16f9252c92b2baabe1834d295ea649f31b6384dbe46,
  0x4dd457cd9c2850d8dd5c84abe9493d0df2bab94e47ecf5b4de7c7d9094e4465966055b525f264c3d8e4ba3e0b14863e8789c5be3e97087bef46c7c3aae244878,
  0xa3e9589c8791fb3aae2ae4bc5846c7d832fc766f14a3e4a929592931ea2c5823f53a6c4a486c6eae21253beece55c7ca372b56c7dd9c97af88dd7d2961ca7097,
  0x2405eb4d18213a6f4b866d36f33d0305ea6f4b8849eac13b8cd5fcaeae46c138d1abf4d8dd5cd18fb47d5f4bb376fc39592424147badc7d2955d37b3895a5cb3,
  0x6e12fbb3abc5bc47d7df256c436375f4b8575f697162808fc2260286a3e7d92bd1d7c4047e4057e4991e4050d28cee4bd6e9a4250f12f6f485839493526e86a0,
  0xe99a31d575e9bc1f27ad354b1097dd543ed7e90a975b296c90837da56a7af92d0a7830fd4254a3f4655f15266909226967ccaeae425831968dd7d2e32ca70971,
  0x9b9dc28cbf9b92babc745366f450ee256cdab91e638fc8
           ]) (by decide +kernel))
          )
          (br 211
           (chk 9 6 3 3 5 19 (p512 [
  0x39ae3b9929b459763e51d04b9595b83c1567538336cb5b43c3bbec80a12336531b518638bf2b4dcbb16517df65dd8d1b0c78e96257895a6ac735efecfd6ebf4f,
  0x1d3d5fa62e5a9b232d718e3f55f6bab620b31475364767e172d79f95d5c1d9ae31c95b5d962f8adb348e8cd2a4678dd5d6704e13a4f3bc1d3655c993249335c8,
  0xfd23a9fa624eb353626e4bb34be05d26452a5d9a3d5463254984a6cde23a5072e9baf853d05ae474a0a0b312b73f0adcfd5e316ad9dc8eac536572375f8f8c71,
  0xb5c770ee3f87c8b1949fd9a9b23e4ea3d9640459d635897c8dac6b38cd67d67119969b4b8aca12cd3d4d758cb591bac9aeb3a42cfac741afcdc3d59a3355a538,
  0xa87864ca43bac4af074d94928a5ad21a0c1c3b8968eb1c668f5908c79aa3a571f75fb1cfc7c9297e9ae92a3a0bf1b4ac426d6adca465eb2102bdb5ac71d6683f,
  0x3e1ebd2f87cac42b34966a8a498326aaa2b36ce2b28ad25459aa829b1ea58d8cae57c1c324f563865e367db1c97afa0e3469591baf95e4a6cecba5c928cd24e2,
  0x32fbb183d4575789c43539370f15eb78f552423b013059b6f1212e6835f6b8bb09abf6b69bb3c7c45905454cd4942752f6710553946cbacf0f4d849d247a98e2,
  0x2917a648cd9aa52af12566a529b0f957702485923366b6307cd062a4d58e94d65452b886d0419c8357a9c9a94528c8357b1ebf670aabe5151125757847926cb2,
  0x4d428d6363d144d4c75662a2cb0d90d049a93131e832b28226b45203416392e17a7add464a9d594dc6c334be2b4a719b49293396b8cb2425fc5833af5364d5
           ]) (by decide +kernel))
           (br 175
            (chk 9 6 3 3 5 20 (p512 [
  0x79596f3eccb5063e3e50913980a12bd093b5ab2b916b2057aa0b04326027aa1251a3c849ea33afc9085e9827d80880d5cf584a5e3626d4d213a32cb8358e9f37,
  0x6c4c563649829710c192f586a0295b5d4e1016ba3acb4ac90c6c8ed048dcc6ae26b5b14a589929b1f6282f54da9ecf1f2827e89323c4b6594db28335013d63b9,
  0xc79585cc74f95945945cc75ea7cb1e374f0cd5be2a90915534f58d858c051d29a7eaf68a8cddb51dadc3458eca8e95b65e0251ae5ae12c632ec5dd8c7aa0a60a,
  0xf2ebf9f7636386488f5da36af0f962992304c94dd6c4353c3c638a6a6af94c4555f263a631db296559c2f63a32dea92992c71927ccb61e29cc39eab90bd7a992,
  0xd371b0a53258e3254e4553629c314f57ca0264b1e374522a242b2b3b4d2434186863506de55450b5f6553862993250f9b2c858f6304d61af920ac90f96587cb2,
  0xe5218ecfc7cd058e1ec4069a84cad7fab8f521a95d5d5b4b91d2c27aa02c725e724046f183a6a83971ec5edfc7aafe23af5cba9ca0a3a4c54d848cd3d53f86d5,
  0xaf0535d1d588baaaf875feca504475f29c8f9b2a5a84c5498a128e88f40509c0e1c84d5ec23d4c92128edf48ed84a0b5d8f2b192908c9a090917af93252126a3,
  0x90b5c3b9af8722a90a0ac7b290d23c1fa0d6731d96af0a3265ae648928acd35412c62ad75e823df23e75e9fb5c504b984d9eca9b121829ae9a95729ca535e3a2,
  0xa656c7702cb454a094129aa09128ae1490cf612506625554d8ed947e89ad2c4694f4d22a64adf41848bda735511f25ac85aa1b4d4e63a314456123e63a274c9,
  0x7e93d928b14d541
            ]) (by decide +kernel))
            (br 43
             (br 205
              (chk 7 5 2 2 4 15 (p512 [
  0x725e9a16e5619b4d29b9f8f8404c9bfad6f55667e2027ac851929a4263a4c6332b2022350d2c52e5396fcfc7d3646cbd2d4f52f8cd5051905ca5ca735c7ec757,
  0xb15f8fc934ddbc7a9315cdfc27e64abdeac71925895e31c7ac1efea70b6959f6115b1ab2fb4d9593d58ed705b2b72b2028c95b65d6f86a6c64962a76bc7c14c2,
  0x2ab012529892923490d05ea9b282c58479850126aa09024cbd413d9a478
              ]) (by decide +kernel))
              (chk 9 7 4 4 5 19 (p512 [
  0x70ba6e6f9714183dfe5617e099326528ab347aafd365045fc5c1cb195e5fb1c608fd30562a732e3160822d9844f23acb9deb2b3a6cbf5887ed94f54ecde1f6b,
  0x36334c9305af378d8af0fa9b1ea668be6b2fc83a128ce7c63a0e41ed33f17a535074d866a429bd79af3719f578f54d94d4a5070b53d64369668274f54b8ee225,
  0x1522a7c97f161414d6fed70772eeb612f16555191ea84b2450b043f6ca8690d4ba82cd4d84bb34bf570fd4243aa4aa292ecd1f2c1324506728ec04809fa8ea75,
  0x973215045a59b15a6866ac4596debfa529ac95191295553766a1a304cd2a5eb212420acc2501b7da59b154d82c69aa2c94bf4644de4a869417ac842e34d4d59b,
  0x4f56ad19b18f519a1fdeb214653626aacafecb94c325fa3261a8c87534931474f54ea6c4dc976697e3619b011fb21136659597ecc47aa633f8fd5c7aa2a5a466,
  0xdc1c8dc7ef73f0a2b362a90824e2acd326fe515fa132cd3266a92865b06523d457a9d2517f37878c58f53e5964991e9b0c765d8e0e3d47ea0253cd63f6724250,
  0x3d13a6daf6f52c4b91f11f2748b19d1e60a0e2f883a3ecd3fa6c5353665a5ede162cd5f47ca62cb1fa80d06c60938da6c1bd8d4b5fcdc808af6b92e35c0fcf94,
  0x434b0a1b4d83a3e47df622b4d5ddfc7a89a9922847dac8f5213591f98b2fd269b19287a83638395e8f849b2c233
              ]) (by decide +kernel))
             )
             (chk 9 5 2 2 5 16 (p512 [
  0x758c1a51d2353d86a6c58e7aa78f9212b74fa59414c43f5912252e112cd2d2274dc6cb2d8cfb5ec4dd3d4bc191915bc0abaac8be4059b1b52ed631c4ba4eced7,
  0xed2e434fd13649887a6d1e5f8cdabc1cb5a7e1825c9ac7b5185fd3d06c716bb39f2639073e65a5adfa975e97c9ea3223a978d89b5ec4dcf4cd1f75ba7895a375,
  0x31c474b8383ba1e7ab1d5729c9b136a589b32cc724cf6136cd3d6cb07c1d3c4498a2e48b1ec8f7c87c8692153ac114b7aae60e2c620536c1334932b48f91fb3a,
  0xc7d4e24c478bd55d3a5f9270713a498cd479f6538c4a6aa0c14f58fe0ece9b0fd5f866a8cbb8d86b27a60a6d4e27e8788cf952d8e2035914d9eab35b12d4ddec,
  0x4992d61da2464a8a5cc04bf87f1dc769310f4550da6a6a3e4cd52860a533164a749296b8aa1e8f8383ebd49313211a756498357092bd49383c3c2b698bd4c1ab,
  0x26828ec04fdc18dc5ac29a3e7ec5866a346922c5e9b4669ec4b7167e901274cbc1896c056b958892ca44bf444c24549fa84dae36971729483ebd4ea4599eae1a,
  0x8398e7da5d3f08b83dac83a1eaba3e7e83151707b583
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

set_option maxHeartbeats 0 in
private theorem sub_11 : ClosedState 218 (0x2000000000000000002200000800200000000000000000000000000, 0x22800000007ff500000000000000000000000000) :=
  (br 83
   (br 124
    (chk 7 3 2 2 4 12 (p512 [
  0xcb34f122ab4d0545a4d3c668f58e95e3052149486a4ab11bd1d11593a3a4aa42ab1629980cfca78c52e5625255653d353f6422bd9a1e6c51eb2133462abd4b29,
  0xaa0e87cd452553495ea3343d64aa4d7e2aadce45fa0e4051128b15a9d044e5418094513e64b1539adc9c506028aa8a506420c943d055e0c933603317a880a0e4,
  0x149574c1aa70111d8
    ]) (by decide +kernel))
    (chk 9 5 3 2 5 21 (p512 [
  0xb2724e5e29ea8a7eb3ca4a1a3d5453f50e3d5179e88bd156290b24ea31517039cc6035f56c5898a949ea90b2493992cf21af15095f0f53f4f24056290b261f11,
  0xbd92f113d4059228264915c5a534f193531935f14180a2af1a4c5c93939afab64749b6794b2be7e9e2a9c5d870f37a9fa314fd8b94bbcad726a087ac9c80d7d5,
  0x5cc0e3a08aa4d3ca7c1ca7a4e8929e6295a83a923aa4e2ac9fa0907264ad4ac0498a4b29153474f21a51d4a8fd3352516662a34694389eb353ef520e3c9fa4ca,
  0xd1a3493e8cbd47a90eaf14f466525058a3d67b450cd80a431d1e62ad8ea17eb245ca4e40e7a524a126d279493249ccd4967212c9b29448c9d3e2e4588a9d3d27,
  0x740462d750da5a1c5a827aac5aa7254a351d3c91d40529a4cf4349014e5295590e952923c92940d01468d2cd19a54d4f9e98a9f7a85049f80a52cd27a9f90121,
  0x667e1e6a5ac54d9ed3c4fcf335a1dfacf23a2b2a5c94cda7a4e494ad2667e574cda088919b2552483c7542494f349d1d5794b53e7a0d68d18a94aac4c6029490,
  0x144fe9f1d4a5421524cd3d3f4a53929a07925d534fd4b5370e6ba7a529c91d93c0c8e98b49d220913cd3c8749e6294a73496293f19a334851a63aa6a9652d974,
  0x6c4c4997a87a8fd30603312bb296294d2c4515ea7543c7ea82a15c91d4a4a2a7a94bd6934f0f517260c0662163019cd7c2cd629494f4fd312629fac492ca6062,
  0x3d4b7d
    ]) (by decide +kernel))
   )
   (br 103
    (chk 9 4 2 2 5 18 (p512 [
  0x9faff20255b4727292292789fa96d6480b26fe9ba98b19b8c92ff4917f518549ad2f9b1e280d4c5d5374f4f1a4ac69e0a7aa749668cd19b4944537013f53f17,
  0xbd27cab4a92d4d9664049f50a64948fd4a53d64c948ab128e993285154ca4b3778d3cb7883e1e9262d27cd93d272f126a4daf5112032758898ae4cd2fc27b498,
  0x2d27b03252c789b9696621e06c70d69690328cc74ca5c6695baca63377e9013f52d2945591d518ab4883b2ad3f271593f92251b1e2449ea8d033064e7ea5c558,
  0xa8c97668a930439a64cd6494b56c3fb24971429690328592b92455614c5565a3ca7b27122668f3374f87fb052120f2d26e8390748a42cd4d9312965999212d37,
  0x29b2630daf9312969cc04afa3b3f638afe0d593c4439364fdfa06f01afaf66f251721182fa8cff0e63ea5cb9358872d93707ec7a5a06e3796c875a83b838879b,
  0xd61cbd262969119fb1c8e95d5ecddfab52ea50ab24da060b3439466b2acc7a929bbf8406b2cda58a5c04ab28ca69497894a8e9fa530d78b11e5586743acc369e,
  0x8a72475592c6ba4fd3906ebf2b58a187668ea55a3c8718766a7d924fd112c47fa3aa4a62c96391d16554e7b878385cc7515172c92b29c93fc3b366e4c498a3b2,
  0xc93c4a13343a99afd2a613701afb1c5e98a335fa8acdc7f972489932727e9
    ]) (by decide +kernel))
    (br 173
     (br 167
      (chk 9 4 3 2 5 15 (p512 [
  0xd25ab50b9608bc315563155e7f15e94b258e25b97504792829eada28cabcb8f2b513e6f1928ea7a9903395f3d4c60294bd5ae5a56f15d80a6286b147acf66ef3,
  0xe455e5c318f30d21e66cc4fd262909e21e27535b14a4956a696ab19e8fd3c4cd3d47e9eac594b245095e30a7f1adea28b2d18b3d5a84f5317a9367f4c8baaba7,
  0x3e1fc63cb8f53c8ab2c46b2b2bad4c96a3a9d5a9211e51d4c92d5049ba9aa0a1dfa21c90bfd3127c43a0e9bad450a1e4f9fa9926e25c7f21efe435ae6b628669,
  0xa7c8099a7eac48a915336ca52e926fa09013c4fd0a13e5297a9fb314c9013d48095d5d642b4b5c78c1cfd9e919484b296562cc4335ea7ecf56aff13a4692a485,
  0xd8a26c42aacfd5a8bd29315262c54cc74564bf242ab8094a2ad8a4052958c3c60901304c5294fe21442ad4999b87910ca53164e9f1016393e454fd334f94046b,
  0x32c94a6caf18c63a4e17879ac8f590aac98ac42157a5d
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 16 (p512 [
  0xca3a629457f94b4f6bb278a93119a4c54164c74b0c347e8f2404fd8390d2ca88992fda0949ae8f35fb143fd317e8cd3f511aecf4405fe26a9bbe4c5aec5562b5,
  0x874dd111247ad34d7798f52ee7f7faac43cd7bb9013e5793d60e1f3212553d9b95d4f64ec91566b9113d4c99b8cd93a7d8a31d6f0a0e0df33711d63a6f5f2025,
  0x88b24cd30a9ebd4b7a72aeaf66e284ab17a60aa65fbe45548f5eb34a599aa9b244b5923e43c95d3a23cd779938a323c21caf80a3a24f59bfa1e5754b26541908,
  0x60f011fe9bb02a4a225ebc421caf799fe454fd8088abfde2992ee8099aa49bd634123a63ade0fa9b1a364b5d97192c7879494e48ed04bd83898a0f4b4e6be3e4,
  0x24f5314dd4afd0bf9691d3fdfa294b97c8fd66a658a19b6532cc75bc60df24ccde2a1fa669013e58a8adde52324acabaa5b1462c5443b347e8ff4dd9a5e98a32,
  0xd7eb141fa7acf5497fb349e9362b8bbb25ae63c3c5b59a7f866cc4ff429fa222a4d7539aa92d19a4de62839ff655552a41c96c050f1fef91e6cd1fe8e8ff4759,
  0xf91ae2f58d939314853d9b92149d42243378e8c7968697ec046389abe53d93a6f151825eade3e66e2f64eb11497c97d29a792431d4b602405494a62a4dd3
      ]) (by decide +kernel))
     )
     (br 203
      (br 193
       (chk 6 3 1 1 4 11 (p512 [
  0x43cc5592e579392783879879e1e2af53e498855c9d31a0c056a5b64a28cd726d458bd2ca5aaa9ba2a4c5374fd294564a2028aa6e2e45c8bbccb55fcc9474d75f,
  0x14560
       ]) (by decide +kernel))
       (br 183
        (chk 8 3 2 2 5 15 (p512 [
  0xd4a662196c90cb26d5520294b247a946f343dde9e19b2d8bd2ca688aa1cbfa087fa63179e84c541c2a7b0728317a591713d559374f57f265554f312cd45e6f9f,
  0xee1ef36ff172869ea32d2e33a2e3c4f535b24bb9ea33a2ef3a7878929405ea81d3d259f925162875dd179bcf4092ce5537ca7b018392e0a9aac465a5930725d3,
  0x2329fa3a9685970e9719d2745e034f27e9ca9a41d364b883a6c976694f4fd7f9368c93a9b9b16aa08c0b2d8f648c93f62e3fd2e45c325564784eee1018ba
        ]) (by decide +kernel))
        (chk 9 7 4 4 5 19 (p512 [
  0xe6fd3d652c5648f31e7174944e64a8a94979ca579296a7925648ff335113cd039e888c5c978aa3afd0d7334a3928a9bfd392f5119ea2a1533269f3d8ebc5626b,
  0x2878c5c3064a788f18b93d48490bc4cd3f54a55bfc3e88d15d6a9293745c977ebcc669e692a2e45e7253c92ce652f94e84ca4afd334a792125d417e87d789171,
  0x4ba726bae45e93d7997ec11e66b8bd9ead4fe474ff1ea7eaca7cafe8e93d8a9aebd016a65ea669fa3f4f15e9f2a518757e9653d870eefd252f95187f4dd7ef36,
  0x3f15625b3dc0a724f50118ad7a593d35c7f9f2b98a8b09154a69252d7b4f54de3171771f38b68e9f371ea7f8f95597728c9b45cbf25de62d5ae78879a3af93c4,
  0x429a6452e034129621cffa78ef874b8f32f460a42c91294869ef5087a79414cbc5ae2a73d52c7aa8e4a242a58ee29701a4d3d531216051180ddc4069ebbe2d8f,
  0x8c846bdd545296ba87564e7a94b245983d60264d2c9652f36f91365598ef3a79450f9a0d2d9b83ddc3d67a10f0119343b24c9a063bbce9f7f43c3e4f3a78c545,
  0x74ff4b993455ae09d7552de2314ff0b9a5be454dfe869f2f1a48b307665a5deb8723a265927f852d3112ec92c98301639751e74b252798c9baa43416be2ca085,
  0x13d28a98865b25314
        ]) (by decide +kernel))
       )
      )
      (br 183
       (br 167
        (chk 8 4 2 2 5 17 (p512 [
  0xfb2866a1c438cec93fe06b1262789f23c43fbf5150c59eab325b293d202406fa8a85ccf5593f99a999683fd2264a1cab3cc7c9923254a5f9e67f2b29ec95eb29,
  0x69364f86b1f4991fde610cb4be64e7f89927e7cbd47c8ff27d337749d2e9b8a09e32d8bc54325174c67a5dd374c44c4fe1149f2b67ac90af43a6ef3202bb92ef,
  0xbd3244c53f5ea2f4b1654b6ab3d7f87f28c9f10c4d8c904699c5cdc35c9d177987ccc5195053f13f4c6ba78a547f91d4b6ab3d28c9ea5a92a2f4b55c04a0a5a6,
  0x262c912d49592f13ccc112e25ccb438f517c43a5443a6f3d10f4b196973f8b2a7e969374b6fa1e5928732ab89712f8f29f12da5a65f28b89fa5a
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x32e2b0c9d370c93fe028ca233d04d966f53fc79c9d0f875a87cc650d1462c4bf40e3a1e67523d1d49c58537326b365669ff012db29a094d57d3d1e69ebd64b3f,
  0x8bacabb412cac085063b83b0b0a7ad545e93a889eac3b0a4752732d6249d1d62cf593370bf566029ba7a26e4795cbf1fc7719279a1e0631537b29155853d889a,
  0x4e6831127a8a9571722aa0898d06228b9fd7a68d395351729a8be4c2c359a087eb35693d6ab8329a8baf2a0e7c3f4f58098a40517c9cf5e645ccd49583262313,
  0xc1d7720e404809fb5530296d85ff17a5898a1ac1a963c4fd4060f17afa5ca0ab228264c050d101accc7472721aae91d334f52ba7ac56aa2aaaec05391274c559,
  0xa2e26c87a1cc3a3e725ec8bacb4d54e522029ad54a5bfca6cc48b93149507a5e1f175f09ea5a27b812652d66d662e8e89cd543f4f1c0aca45e5b3d7f83fe0258,
  0xbfe7a20e56d546289ec04fdaa98f6052db09e2ff8b92d4644059b2bdff3d1fe4a501aa9eb8bbb86496250492a5af916aaa93db4b26030798d2c16d5acc561a5,
  0xa93927b2d13d80e05fe27acd5652d9893d88880cf54d080cf59a86e060e6045ea7c4449ee06033127a4f65a404a0d5531c0bfeff171924b64ac3a820c5a09ea8,
  0x992cc9896aa0a522031d3d49ccc48093d98d04475319ead5925045897a0fe57b24bd2c7461ef0f3d7fc1c6a4ada
        ]) (by decide +kernel))
       )
       (chk 9 5 3 2 4 16 (p512 [
  0x5968a889398aacdc66ca4809e3154dc5cbf94d4a54927f374564a3cc98a6ec926f254fd5d61c4dd0f155a852663010cd455f25898af326241e52c98b9aebf83,
  0x35d1d649ae02526534122a597225953d2336dd1e1caa8f53e66ea4a96c5aff259f9774dca5a6e9fc949fd74a4abac714992ca4aa8875aafe9b8f592c547f9074,
  0x98f0109c1eee5b5491bc8ca7ba314b2c60235cc59e93db6ddc465ae93a7a22a58d54c5594889ea8ccf6eeb51e2799497c9a33349b136c924ef90ee669e249df2,
  0x6b9a325aa08c59e89f0d6ff327178f2b8404ff3c6c27ca4b8f18125ccb446c387554a2894be501a4a4b8b2b3078b880ad4808df272031716a505f28b840c7735,
  0x14860287ca5f34f0972ad414b59210a4bcc5417c84b8fd7888710eab27d17c9b267b7f0d6c38d3a2f77165ac8bd5fda7165dd179ecdc292f9c7b0e7f8a32d5e6,
  0xd25235b5d1d17a558d628cab948ab3cc04949013c57a2ac9f6493d529297ea743f5019e8c594929a28404fdc3cf64ab17f8aad7417b4bbbaa72d24a96d042acc,
  0xc6529e8fd484564f2f11fa92a1f290d21aca1558d745d3e4a8a113e508ea7d45d2f0107bbba8a4f5563f52e43d3e9d1722ae6210e4baae7a94a2eb1648b327d8,
  0x12945c64a028bcf45e6622828bbfc54e827aa2ec99ed2c7fa822d6a65a62e87e1c80a4a1feaaa2f01bbe2d8f0fd3
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_12 : ClosedState 218 (0x2000000000000000002000000800200000000000000000000000000, 0x22802000007ff500000000000000000000000000) :=
  (br 167
   (br 103
    (chk 9 4 2 2 6 16 (p512 [
  0x654d96a8f07adafe5bca5a4e52e0ebfcc44dcff1626c2fd271fa8aa9cd74b18993e2de79b2c614ec14a4c7929174fd0318a4062ea3c96fe51cc718f4b4fde72b,
  0x3aa5cb5e75b25a4152931c8093ef10bd2153635bf54629ca33fc9e962ac8a368e028b17a2df655665a526629b8396f147969eafd49c94a425e92786936475655,
  0x4560c5394667cc7cf53749d164f4a14dd37632ac9e94655a8a4051d96dbcba82fc48bd525624867aa297596d2e0e3f4a48ff9e88ecb6df0751efe5bd4b2624fa,
  0xaac1dd622f531179b2cb6c69b83837a34b114e8c97e29c53c150720e41d4e5fe251a1455ca4ea728d626b27de74b20a516de9394552ca5af48ecb496d1dfa4dd,
  0xaa72fcd618f012632d0f54b602f11664849487ebd4d91735bf5462c53d4c40fecab314eaad14ff28cb29053d6aa2e4c5b1ca380a2c78a8a495053c5627a8f546,
  0x4dcc3dd4909e34528a8e9632714231e4a83a8c8a94545542484f3a487ecd5371fb45b7a7e9b20222
    ]) (by decide +kernel))
    (br 121
     (br 79
      (chk 7 2 1 1 4 11 (p512 [
  0x72566591755c548ba6efd15665c3df27f0ab3e90f1f36f3f9612d4b0cb45a62b636ba6f5b1054f5564ad1643c8b35d277c8f57e91529695d54a590195a2d8aa7,
  0x3bc58f2ab22a80b2c829fa2d4990ff65936d745d37808d
      ]) (by decide +kernel))
      (br 83
       (chk 7 3 2 1 4 15 (p512 [
  0x5326061f315a4d147aa2a8e9051d860ca5154d865cc99ebd5311dc60a6cafad88722f370f1014a5038291d41562415151014684cc0682f520a3d50555b269727,
  0x2d05a492b52c52c9555d0455a973d7ac544d5492332b80a7a5045cad32b1eb198aac62e4aa93a504ab265725895e6b90d98c046098b3da5c0c4d919454f97a8f,
  0x262a0a3280bd46b8119824a53d4295ef95
       ]) (by decide +kernel))
       (br 173
        (chk 7 3 2 1 5 13 (p512 [
  0xb53d8a8a37ee5eea31d05c490183d2c648a12a5565157741c4f5477cd74a95897f8a883a66530f09494a879692d638a5d04a0a53452820f683abe1b3dbba6f6f,
  0x18a7d197319527e8659570127ac962cb4318f24f5622ac7d7c945a3a331525a7e8ff2bcfe2d494cb5ae45482a2a7f25ad71565a932455ae1dd8f77051c16024
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 20 (p512 [
  0xf9b2ea314d72d2bab34a29ae63d8ab18a931404cd2028d50466ab2b123280915c3aff9381835d0e8bc554718280cb41af294067ea3a5a9b22a80903a3b1f2f2b,
  0xbc32cd65654146589bbafc3fe5280b1edf4b09b4b4cb4399318b52e5b0719c7fb1c7cc5cfe61c7e8f53f5474b32cb19aec397735cc7a58a5adf1545f16879ff2,
  0x32df27aa1c7712d3f4eea322e62cb143afc31281bd556518a38b98e1adae7fcb84f12d504f983a2a8b9fc43a8c6710729a2e65831b2c14d0f7711c6761d173fa,
  0xc5f2fcaf7ca6edf8b1ae2fa5a838ee4b5465f8a38b87728a5871e1faae4e21dfa3d51620ac516218e6ba1d177cc5503146438a6658cec393163bf4fe096a14a1,
  0x4c9086c723a565ea7f1275deca9692af912962abc3d4fe3e58e1295052d438bc5899a649fd5e1ec5c8be1fa1d7e3e516cb22a5952d9489ac5434cb60213c8e9f,
  0xb40cfe1ec8b1293d592ab1fa7c8f93fa6c8795d156f5a2e1c638f510d567cc9e8e4150322a7f43c51e0224f479890326c3fc3e837506b8d71543ed387cb835bd,
  0xd6bfa3907218649827ccb50f10733602339f241c7ae4e53470f54f50307f8343ddd373f896b0f470fd628af7ce4da310e7f9fa57e0d8f6f1ea8088717c77938c,
  0x6368e4f4725a81a1e31e2a58496c1c639f3151927cc3e8e1ff63132449927ccb50fcb8c1d1e527f0bf68d8322d0e26c252630fcab1563da8b8358d5e458d6870,
  0x94cdc3b90e4a4c93e72eab22c9e8f90cdc1a9329879192ca8199b315542bdfa7ab1529a296331ca4ca53d8a8f54a4fd404f92539358e5a5152935cc72bc9898f
        ]) (by decide +kernel))
       )
      )
     )
     (br 131
      (br 165
       (chk 8 5 2 2 5 13 (p512 [
  0xacfec5648fd193752f43fcfe1bf36c52829e98ab1569492bc96c04c1896dbd0e7fb16c75b0cda4aaa1e2f5559315249b62cc518a80a4250a4e81aac80c5d92a7,
  0x4155bd52719b033c9835844d57a2f4b54d56555cb4b7a5a9ac0d27aa8f5335177ec04baa5aa08ab3fd16524f27e8baa5a7d1fa3cac37916b3d07d4b95e2bc7b2,
  0x43bc52d4c6de0e6873fc96aad173fb24304c93fab4438ffb79053fcfe0fdc1adf65aa8f13f4789fa7f6483fccd6597a819fd5ab1141b09fe4b4cdb79054843e5,
  0x78af4578
       ]) (by decide +kernel))
       (chk 9 5 2 2 4 16 (p512 [
  0xd0c762cb480afab198dbbdbc4b6deb18a929cdf0fad94155482c041fc873366b5b2ee53ab70f4842149bb3d1f16058d4e6b31c7b7c9015a55362d6343d6e4f9b,
  0xc751d16c31521e60215eb19ea6ec75b1e221e8e3146487f9fcc1146a1bcafb6718a32603352dea39fa3fc8eaf58b6396819ede7f0bca39be1e2a41fe3fdc58b3,
  0x1ae1a3168b7f60d8f57f3e22c588c531ea728cd631c972fe4bde5966f20264866be5016592d25b054b8cb5196553a1c28c77578de515275396f438fd0bc3ca1c,
  0x60a8701f4a6875792e6594ec9938519ec869429b0eec5b0614eab62da31f38343c9ca288b53a5aa9156202f996945506ef6f8799d2032d51426c470f2023c88b,
  0x95050156cb457b2654ade3e42f50e6190ca74d843a8b6f2a5570fa3e2c7a9414a5011054f602872537796861c14a288098a770d6a7bfb066f0f22855e6198a4f,
  0x7cb44b6dec1c3c1aede64c9c09d819ff2128ccd3f88299266cb527b7b2c33569b7a6c8795e1eab4a532113a569928ea832755a9e0245d1d25305167628fd8092,
  0x3c4b5569bc0f2645cf140ea63067f0c57c8cd90a028196f96a1ec74719a49cfd4b496d9d590fe3e50543c3ede3154149f0617264bd50f26d4e1fc3f894c14a3b,
  0x7743d216486f19a78adf4540c7f9e264c85622de7fa1c6f1562ef553f50fb7e4da354e0226a45a8a87dbd8354e527f1e245d053e6de21d173e48bd14b7a8a7cc,
  0x3bbfd7745c3e50580a53832c27f858cf6c610380d8e5a9490117d7d1927ce4c80d8c58a534540c5a96327b79ac7c9e23e4f15e9
       ]) (by decide +kernel))
      )
      (br 146
       (chk 9 4 2 2 4 18 (p512 [
  0xabc480cb486a5a8a8af63ace7b03e3c4fd4b62ea31aec18d759c7acf5292538382b2cfe45c41517438ee4158ecbb784a586f55953d162569fa8ba8d034554f4b,
  0x5c2bb479498f0f17a789313c58a41487b24f980cb5962fe65c3d3f95e6c4a592b1a02196f1454a36b894a2a55b5d170fd4162ea31f228dae64b2f2e31c8ba268,
  0x8ebe4cbb25051827c9927ecb5e2cb20253aca14266bc42fd877ca0a4160393339014a59644d15a3cac4159a5bde251d6fbf90114b414a427cd77f98ea3a52f94,
  0xa1f298a8c55bd4728e87931b7992283474a71e819713067afd13af5a29310275924c98e0b0128315262304c78a992f9968b2a531540d1d2ce62aac27cab62a32,
  0x4f64143f52d82b3496b0ef151a6c80a621ae4e98e8bc04a3b2480992a3993b4ca61e07f6b98f013f5494dd1709f7f963558f535e6e0feb7da4c13f67af90f556,
  0x774dc1b4d6878fe991e24aa0a21ab4a38fe2032d454d6a31fe3fe2aa3864c3cf15152d457264a53f2d2bfa930f28e63cb457c5
       ]) (by decide +kernel))
       (br 126
        (chk 9 6 4 3 5 19 (p512 [
  0xac58c6501c4ddc3f97a7c9fec7192828b526305b7d9c9684a50ec9404d7176588b27c6492e639ec6392e31e2acb22f012c63367b64a5660d17809ac82a9f274b,
  0x3a3ab6c9658bd4049fb153151c7ca025fc9887657a6e63e1e8e8bb2f261bd9394cac529425e93d4893e4fd8f82a2e56d554065a1f315404808829fd3e959314,
  0x8bde58ba28f99a8bf45e0226345206f120251f1698ae56245d8743c8b92e45c9732887ddce6c51eb3151ca619a78d1c98b14bd0f14568e456c687be51724221d,
  0x6589aa02a3d9465bd4b3a2e80a0b2d20a45c9f65977bfc3c29efea6a8e325eb872033fc589731c8c92d43a1e63d1c579151dcc73e92f6f13d4b6df17c9e6c908,
  0x8f528c51c3d6fada9ca38bd8295d5befe465013d47fa6a9ea9b8729a9ad8c9ea6251eba31d471fe82e254d2cec9b1c849ea3a8ba5280cb42534da38b98b98f0f,
  0x8acda0a629688b94be421d3e3b84150eaf0ca9b93a9f3e8f55ab245ca8a8796f96b1f17658f93248b1366f262a31365f97a4550531d0e4c52d51d8cc3add1c57,
  0x56ee21d8928c8285ec75fec628c80946c787d6cb7996ad92d0fecb20b5b87a021327b56c8bb2d932926e4a65ac788c9456766294ac45a9218a878ac4a522e7a1,
  0x928bc04639ea3fc5eab43e4bd3fa7e6e2b66a25c9b92e62e0c12287588ee4b9fc58d626b18a8790515e4eac4d6c99e89721c908f66b45e02cb18a8087e7f865c,
  0x28d194dd030969ed
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 17 (p512 [
  0x867a18b0f94b249696790a8a10f15cb8a0a4263da5454dc64a43631218ae0cfe454c73c6b64550312d80b1ede45652ff21eb79271ac9f64a7a8a96f80c5e9acb,
  0x8d625793cbc4b50d73d6022e5e22629aa4264475789eac53e96aab24e878f5414850871d45ccc52782ac68e5a43c6629ac84b4935416432d28f0f808a3c3cf14,
  0x3e4fec720b670b11626494755a660b271ea3258a22a96c14aec05327cdbe5231e8ad1c82a034b1f296dbe2e2a45c93a9390128b313e8b94cb345c98295a42a28,
  0xc552724e818ff18ab122af9242c93ccd4908cd3ccac4149d5a9162cf4b35cff50455b242ad8a4dcbcb440e429398d58d7554d0349e823265aa5d560217d96a64,
  0x7352d2d70a5264b55c9572b1159b915283453cbc40b143cdd358a94b2a58a4151529464b056a263472a49aa8e98d8d4b4cc85f20ab3fade3398e5f4cd2fc797c,
  0x14c60a3d46696a556562c6aab34c7988ac89f93cc4f162c168e2e521132f10f2292f1a0a5a1e3212fccd9bbfe2a2f4c71fe9f0aae16c633571b78c75a723372c,
  0x2a6c414f59389ebd50125ac32c4808f6a3962c93fefe4b4789eaab2c5475b2027a8a38a7014f592c9a2f9b17a7a8a718b1556c82d1c588f18b99eff2b0c749cf,
  0x404ff05e21c143f8d61ae0aa3a8c4352d3c5928b9038
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 149
    (br 103
     (chk 9 5 3 3 5 19 (p512 [
  0xc9c8a7929476195d8f96527288b136362d5f474a29e247464e248eb1555b19632071d67d8b44ebf25081a5b474ddea28f03454afac70578b0d1e5155f5ede73f,
  0xf222202669257b92ef54762a5ee8a30d250f15164a61d8e0e79cdc89878a977b8386690161ded9354efe3348a85cc56021dcbd7b91130461b34cf7f29307b1c5,
  0x8b20e61ac23c6062a707b1dfcf3278c32ac48586f14a73e58d8f4b88ed6478a22aca2a8ec150312d649e2928b1c1587073cd8f5f12d30e8e0b64dc149519d8f1,
  0xb0de3471256195d4968e5395d4950382915090a9c875cb0c9f20f537a862e0ea5b0ca77895309eb0de2a9c1ec61e226cda77655032d4b1a065ae5c7aa06485e3,
  0xd4e486264d919404a2bd47ac44669ea4a5454dbceba41cc5090ca44f18345bd911a5bd58662ca2bde4a23c9289645a7c29a9cb4a8a0b3072227f31ef656e9692,
  0x314162c378ac27bde45f94e4d92510e278f11bb0cbf1863c64a9b2bd8c4168a7bd4c809114f97e40
     ]) (by decide +kernel))
     (br 139
      (chk 8 3 2 2 5 18 (p512 [
  0x8b34406f2514cd8aae46084faf4f9669153dd1f17a889f29729d722a70f3f4bcb1f156199efe24a7ece60f63062d170e2f26295f877ea5a404a5bf52d8fa1ecb,
  0x72b0d652d3f53179880bc56125b3161d13bf95314e1f5f2c213e53c55f223e9f13e975e9ee23e9b314a4a8a47c8fc56b2454f158b0cf731a7ca2a47c8fce52d7,
  0xc115d5b57a989f2cd0cd4c57a5389b58ae4a4a6287b0eff53145cba9656492a234ba38a994744d7b817e8bdaab4796c1c83aa73725a24a7ea5b1340696c384e5,
  0x5ed5e538c318a96a3e3f4f93dd2d6092d4151f56d14565871510e89843ae536539454b58667bf8b0d6457d150123e5eb0ea5bf47ccb5e747111a3860d2531c38,
  0x58478ac38767d9709fcb9fa53a02f32f6
      ]) (by decide +kernel))
      (br 143
       (chk 8 2 1 1 4 16 (p512 [
  0xec30d7659fa3f50f64897474d7888f1222a2a1ec9a08ab19ac91928f19d4e1fac119a17c9b47b2482a969ca1f115a87f51c43c9b2af0e8f35d8617c8f515e69f,
  0xd758aae22b511e2534779a2225ca3a5af344602111404eac978d049fa2258f0e4068e4652d475111920fa3b193017e8fd9c850bf50f88a9c21ec14460a4ab1d1,
  0x40d4b64a9429992182fd79ac6f2a713117dea5860231c8cbf54d2034782862bf501378968952c633474e4c98fd404ea50a9de635ca71478291543ea68e91d3cc,
  0x2c5e67ba84659fa330c95fc8f5597b0f13181b3430467bf91e1aec12e5e63c4b923caf35d92162f35086623c6f8799a19247aac828add153964982f31057a9e2,
  0x18a7e982ab12e6bbcc3d4ae46b24
       ]) (by decide +kernel))
       (br 159
        (chk 8 5 3 3 4 15 (p512 [
  0x3288c0caf61c7454b2aa09fa1fa88aac6f264b6f953a3c4a5596b9ea3e58757521a2911a0892d15415f83f562c94058e3d43153792a8f5f20281a3b775ff2ef3,
  0xc13f57a24af7558fd4bbe43c43bbe4c1a3b0cde504b549492a227e9ac50a022271182a06ab0f1289567e8279b4c71d9635fd478195957b0ca4a06888de444fd2,
  0x5f0916bc95871fa1f4992d50105ec553a80a6e4a494772bd2961d1c1aeab51ef6f70f74db2e494fd4a5015599b4a587417c89296a9b25c4764a5e9825aaac1dc,
  0xcaebdd297eb25151ae458c944e4a5a892bc63b0524a88a0b01558d769d7728235d772835966ca235d9b1d9ac47622968c92048735c7724aaf7a878c760747619,
  0x223134743d511438e6a71eeae8ee971697e9f25395aaf055abc77a387e9acab1dd4ec309b4c8fa16ac13f51a504a0a4b478882d4fd5660262d1cf764851
        ]) (by decide +kernel))
        (br 155
         (chk 8 4 2 2 5 14 (p512 [
  0x92b664af51e54c4e525889417c9fc485f35b6595b79a7c8e98a61df23e59a16388a3aa2cf4cd789598199f61cbc89ed8d4578d6cbb90123a4768aafbdd1e0ec3,
  0xdd597c9413d47ba227cce4bdd160e22b631fb4740d594848a8fd90d6d96ab1595e4a0a8a7ee8ca299b8757e8eadbcc0f7b1c95877c8809eec122a88b147ba8ac,
  0xf75aa943ddea88a3281a42a2b247a915515f2202fd444c722a5662264a6d1e1fa26e4a5ace60ebd0fd456c661d5d54e8e282f9446b6cb2b228af7648fd2a69cb,
  0x125334d71eaa2a8290915334
         ]) (by decide +kernel))
         (br 175
          (chk 9 4 3 2 5 17 (p512 [
  0xb16d62c54aea2abda637f15ecb1ae89a624c51544e976124241480a2b4b478f54c4fd79e2c3f5f329c3861d2c61c0c6bbcca5b2c78921989868e94b65e1d8f47,
  0x154758644556f11e25ed151867cbf4b5479e74b0f1325865853703278b515711156c7bcccb25a7e92d31488a3de37b23a61867444cb78c0c7c99729578619f34,
  0xfdae8c340ca6a92293214e4fdbc889c3cfd92a9c9ca1f5b839972931e24a5aaf4f38094e618bd30c4c5f329bd8f14a6063c498b2cf32537b18703589695747a9,
  0xd34a691d3d62a7ee1c5dd7224377989156bd2c7a8f5a5961909fb3d79a9c88a2abb92e13982d2d11135b498f150c97abf46495f0f538c35ed0fad90115f0f454,
  0xc9f22a456d2789fa90a629cbe6225ecfd4850f29688887a4307446922bb0f3c66b0120e09e4bbc5eab09771868f35d5e3c52143e233d6495b0f93d62b4927290,
  0x75593160e6be549caee63d2d875b0b987a422030731525a486b578f15fd6235cb513958ea6525724f64278c1c9ebf43d4c3a3e2a7ec95f227ac5334fd4563a54,
  0x1e23c5863713c9712e40d21bf9e6b10b916a8f6b92f152c218e6bd8463ddd8fa59535f61e2730735c4
          ]) (by decide +kernel))
          (br 135
           (chk 8 5 3 3 5 14 (p512 [
  0x4aa665939a2b249cc4682405051af1122263b2eba1597ba9d1513962854b1593411935d1117c9ea8a99a3debb7d272a2ae24157720a8ad1559bc945aed4eff5b,
  0xac55c1c3f7b907066bf6825a8ab83bdeee3d4bf2c6a2b143bc047a98616d0e66e1c41437479f20f555c1d4e5fbdeff532faa98f93268a2427ba0265ce44a672c,
  0x73f56a1fb451faf9a08cd92bdc4870e555f24c4f71fa7cb2515a298ea71ae0672de2caecf51513d0c59ec1df264d1447a0f630b633a0ecd538c93e43d50e6ba,
  0x20e8735d0165c10f
           ]) (by decide +kernel))
           (br 163
            (br 121
             (chk 7 3 2 1 4 15 (p512 [
  0xd7c862bd4cd515fb4107ea2b4535c45652cdbdc948a8af4a5ea484f550662183052f5293d43ec54c5a28872521438b23d0e4c4ce9b1fa405298a94590abd9b87,
  0x498262d149098eb09213e68ab51825c9213f4c1648f5528f54c9455a8818c97ad1516296bbbd5423f52135d623f501252809fa96c159b5d090d158b4b5ea6692,
  0x206c1121608f5585fb4b1032bcf96
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 19 (p512 [
  0xfa5a4a29698a1cd719954d15a58cd908d73d4cd22eba3d64b0523a989fa5048b495e23f6a6c905aa2d1582d1490a02455454844551e6f5a87e9e34b92be70ecb,
  0x92f72964b545928649d5255aabc4a51d516f6c355c1c3353644505438ab6386357afe6251117e55945575414d9ae22305639534455d57ddca2862bd682669af8,
  0x57a0658642968cbbe68b7925a90a06a29ee52cde61d056a2aa949e37b1e27a8df53928bd9d4fd2d47e96ac92f4142c9a5917412f696c9492a3a90a8a25b41485,
  0x4846fa5a063c4b94b5452429688723c78a8a772792117a4b57de4338f1bc972bba5aa2c0d861e5951e27eaf439c0cf71012fd61a59bc88b0e8240d452c25c94e,
  0x4bd3347a9197ea0a3d5ee253153f5f232464dec88d85e28fa588f3dc3270f1307ba3c675e94b57c568a22a88a3d8f1eaaca8b7b1e27cbde5b2513158992378c9,
  0x9a7da2a2b652eaa0d4c2f60a7a905485935d1eab48f544cab90c44444af092ab828fd485116495d515874dc384b586f1187450c3ae95db0905a2a3e077f1e23e,
  0x42ab22261b26226c350af55a8f24220b5d7e9412ff5619c628c547bc4559864552d242af788f9464c94168afd0ce16b054568a4b447d754178b06f630b454841,
  0xfd16b11055ab28744e2264a857a27b2d27b15113c28fa0a233af511a58872d62a96bf5f23f41f2321ea8b44e2244cfd8eb0c8991d415137e92d26c8b889133dd,
  0x4b522a7944d17110fdbd913226fd4cc75862268ea5ac920696c1496a068a94b44d421fd13415171116a44cc930cea30d16324f750b055644c3256aa08ea33586,
  0x1ea3e56a17af14fc4489a0a96a222bcd64b5363f54b4b5114f8fd464818811262a96864d2d034d87627
             ]) (by decide +kernel))
            )
            (chk 8 5 3 3 4 14 (p512 [
  0xf6c6c52c6a69051fa7cb168a15363be9495054514ef778de45a882be68a5f65a186f1bd861bc4c5cfe56b6282f71ea7ba62fd30eb514e929faad8ab7bd16a77f,
  0x73631567ca8af7a0858a9c9b1ea5154b1cdee7eaac9ea02c3c3d4c29ab93c54ecb925524ac8c3a6a8aa714e5e461b14a7a2e5e7a193492f4977b9451f230cf92,
  0xc95383e54e82cf501618c35e8c5484f72c27aa8a8edc45c90e88986bda08a74149eb0f0f6319258a22b19053e5ee4f55b06ba5bdd6a3f5863247aa02f129c9ea,
  0x3153918ec93d5ef4120a5390518ebea8aa7559e7871f27e9214454e809890def131d45a08a1315453d51d16a6054b7c88764de5eebdd6cc30c5589921e27bd14,
  0x514f74049e8c93e5ee3de8b6928b551495594aaa903799134c53d64a9cac878ab27f7a8f15967a
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 101
     (br 139
      (chk 9 4 2 2 5 17 (p512 [
  0x6a7e7a3349b19c5c9dede19b64cc4cd2fc9493da2abe8f0f0cd1e73d3268e2c315a9880dbc335622c45897ab916264a750e1166698a9d4f821b250f55d1e0b27,
  0xf3835dd530af335f36f9bc545c68a6b8a2d8593c7862cf44d83f4ae875989e4f55eb127a9faf947b3846bfd3727b972c29b93d33505a28cd5266347c3c842ba9,
  0x79be46698305a288fe5c7ca5a8fa4a1ac9ca7caf7f860a52fd24af9a2dbc66e1ea62c38717a4c9014ea522c3876bd64315729293d47d363e51f4155f45a382e5,
  0x252314b94bd14948c1ca51f7fd2dfa7ccb44d7068f880c7ca0a7a8fbf4b799d5259b690c5586024e5f2b57f8bb9af9710d66ad5693f6b24e52924acb96f4f949,
  0x5374b159c9aa613ab1c387553453628b147ca12b29eb157204da536f47c8fa7d6223e94a04bd4eb25fe26ca31464dabc25e0ebd23280a7d9b3919a25e3e27353,
  0xd4143eb368f6f079cf5350f39eaaacd43a3e3e462dbc9e8a3b7ca51f7f866ca541ac8cd8cdcbacf3d406ee16f2e4cd9e945336528fac44a4aea3a3eaca229d40,
  0x1f2a9cf4282c95791966d1c889539498a3e888ac4a9ca49bb14c1252b8b367a2bc94a333
      ]) (by decide +kernel))
      (br 143
       (chk 8 4 2 1 5 16 (p512 [
  0x2136b513daec3c2bc9f6499a94cb447b1e0a2c4c72f4c951c6699341066d05ff3920a6495a66c95117882f71a51bfe6e20ac93c478cc482c74cd0a380d052e99,
  0xa98e4443aa522ceb14f59288c95e3371114059279a5c879e2246a6a59011fcf3a089b3156a23cf135cf30b14b59a628d726de6b55068e4b9bcae92d298795699,
  0xaf35c7e95c3367296a8af3a3ad43c8f36698a16ab152ca3a3896bfd8e19aff444a598ea3c95e3411394c49f5893160894a7303454ce294b13ccab26c32672675,
  0x969398087f35c4b60a87a7ec64747ea02829aec93355e28aaf2acd7798478ae6bb2479b3537470c6519562967f28c9698b351573117a62ce6023fc7fb14bd638,
  0x43c87c0451bc4489494c50196d4c558b1a0298e35925ed2c549fe57c4ac14a358a225287b294ab25a9ac1511608ad14afd475115eb1c
       ]) (by decide +kernel))
       (br 146
        (chk 9 5 2 2 5 19 (p512 [
  0x351d22cb562cf68a58d2928aa9bc4558d7588ff2bad76296af91851adfe26deabd2a694b362a078e5dfe6bac4c5474a99ff152a681d641fec679b34b7d9e7337,
  0x5e83a3a3247a8abf4cd05ec462af54b68a414c92829ce1c60992c2d8c64bd427cc97cd14584f582cc4a2c7494b35e34713d8c8acbf5112747ea063f5663c5113,
  0x33562a0c7466982b18cd307027acc5fa13af52bc1f29b5eb1ccd13628cc78299b532029899ac59684daf49d4a4ab3cc18a5ea52f9a58bd3e6c6d71fa94b362a1,
  0xa1f3909caab0743edec1d16520ee4f19c7f90e6b92db3a8a3352d43cd72b2cad9caf83162628c51ad0e5fdbe7b5f094b34c982a2257a3a58dea1630514b64bd4,
  0x7c042d60a79a75ea4a496c159b4bcbb076743cb399a6b87e9ae78d2d0f9a9875343f696a68ff63dbe620f13f60e87dbe7231caea1f8316f879e3310ce54cc7b7,
  0xea4556a456d28735e1ea61fc5e8ae9f14ac733463866c04c735cfe35a9235e7b2d27a8a8d7336b2202a08d78715f173922a359151927c9466bb18d714656887b,
  0x94ab3ccc91113e6025293662cc5633350e4058e1017aa1c3fdfa96b242c50ef11fecd2fac79397f93e4b4ff4e5152b94b4e4d7a31157a99a655317f8474f89e9,
  0x4144d99a19c559325e93af53350e335459e94b32434633a1dea66c05292c6a2a624a5017ece6a7071365f87f2
        ]) (by decide +kernel))
        (br 195
         (chk 9 4 3 2 6 15 (p512 [
  0xa8b53c602163374f5fac907ea1d21889612c73d1fb192c6ac8d788d262a2e4c727d0f808c59cbe43e69252c95485ea29690bd4b12bdfa454b14053766bce8347,
  0x179dd2787aac2c501989018ca7a6f1faa49053f58a46602f320a3f4f58c9053167a4f64e9bc54444fd18af39b863ac50143e62f95a887bd4b540cfd3c44f50f7,
  0xf39b91d58c33563192c64d99b3d0c540592525e72720662a2b37458f54147e99a64a34204fd8299ab107564b14d69fa40d27889273f63a193273f4ea09680a92,
  0xebeb11674388ad9d071dcff5321e9896743d27649153f50f10df221a2bd0183d2d0349dff410c9585399baa64e6bf5d9edbcc9b162c6325fd694850f3367a3e4,
  0x87fd2d5fb0888a6b4b54d39b38595355064eaed4ca9d7c326067ed2e621533fe836749c93887191457ccde2a202f5334c9192c51560b193370669ff4b4dd0e41,
  0xf6a7978acdc809e23fe96162871bca5a4e324ff58d048e9ae3d5e65ea222a686a1d274dd6b15cb88a9451ff15596c737404908af4c602a28bacf6bb5fc19ac7f,
  0x101272f1bbc1d0f1013251109731e2a9cd4c86a7a3782ce7263c56a6b5b3a1f9760c2c5faa0aba2d57158c7eb0a4
         ]) (by decide +kernel))
         (br 55
          (chk 9 4 2 1 4 16 (p512 [
  0xe58f151157ca0666ac56a99139077bf8cd9c85f455e66ba3b41414253396b9672b58f5dad8b51664fbe49895b2d55da2d8c808fe4c652a28cd2d54158a6e8f0f,
  0x949ca2b5b08addeb74b1e2839019c9693c52d48483ce6c6f940c56e2a818ab1f2c7a3921bfbce82124f33e455a3a428bf63b3e1f2ab908c581c0479a8e559fe3,
  0x6751d410ad63887a0ac4b518e895287f414b3a5d3e8b2b64a68e25347b39012c5192ceff2f69a2cec7232aac842c68f039c85cbd4bd1473e58e48b14559fde62,
  0x5e8f9484b9528c50ffa5a72fd18a7ea07012028ea8e59d47b0a9a3fc66c85039cd746299a3fd0562b51fe6289b1dcb1a1ca2a62489674c6c6c7ae86099b5ba09,
  0xc838a91fcc78a98abda3907bfbcc8ea0a3e52a8191e3f483a062b9fcc78086918ef928f1d8a91d52d615e59f5047ac0c4dbf44d92a19cd73fd8251cf931d5315,
  0x53f68f6111580ce4b39fa9c9472058a456023f53955d8c534fd4e47ea0f77ad91518e14b4d4e6ce17a0f5b13941eb62aeee7fb1bfd0306b0c78aa434bada0631,
  0x10145428b1
          ]) (by decide +kernel))
          (br 76
           (chk 9 4 2 2 5 20 (p512 [
  0x1e8226c8b23d6af92b88b0ee9b0a3c056f0dceeab0bf8096226c6499aaf08ebfae9ec5e22cab1562ad376f263290f515694c1c774d83dae529578b96bd6cff0f,
  0xbb1d7c8c74dcf54742f5ff4d4443d5fe7cd05e2304bd13e2e529799639cbe59b1520ab798e49cc7578473cd7e51c25b14c9243012c462a72888c54547aa6280d,
  0x415aac40d632ae64e7f95a2b43aaad3921c2247fa098a13f2726c87458eaf308fa086b19af5ea4a4a527c5c91e8713e9ccdc4e66e9718ea09374fa72ff13751e,
  0xc14f9909018893d2f531335e23d44f4f9b7b152146683290c12a4f940d8a2e53d2f5e220a7cc6482a33216694724ea3d563a11d78bfcf3a0855922439f2c5335,
  0xa2f4c54751f2d1e6888f3629f339a091d1725ec14c91934178855bd4c527220af90fe79609e2584796292713582d9ca164d764301063d84b4b24cd829f219a64,
  0x508b82a22f59c8f3445f25263a414bd3cd4716b2d40c08b96a32871e5055ab249c8b588be42f6b656e6a96b1456ca3c9e5a81c76ba4748ec0ca924e7f92788a3,
  0x8744445bccff05c9ff2d83a234157452c845591d445922c245c84c1ae99b052825a8d7a5be4314aaa0a889552e68e8d5265aa990
           ]) (by decide +kernel))
           (br 69
            (chk 8 3 2 1 4 15 (p512 [
  0xab1456b63268f272b67ea8f37178b389da3ac4ad10d9ea8e8acdcfe32458bc4f326ea3bf478a1a7fc0421d8af91627fa4ea38bc3fd9a45547568f9519fe829f,
  0xf56a3d5053e4891e69392e43b14475fe62d04438f93d48f6099ab58aa94306b7ac6ce19258d6e4e2a5153152e4f5159b8f509b58c768e11f4725c456df377c82,
  0x80d052ec91f287a0a15cb931c56b1464a76524a42932931d6247c6440dfb37a38c531d1210e829e6c50ff7e99a82a0693ac67a3f44850ef919263ac682284c74,
  0x4758a1fea366ad47f862822954050e0489ed8aa92843a9525aa751e4147facea38ff2d5311fe98c150eb12628ea83014d9213f443a3ac51053f573290b9438fd,
  0x3ce52ff3e4828a37f91d4050d414fecd119455fab0886a45397ca224f50d4060a40e3af11e67c8bac50cd4d8cd8099756c4f515b8bc466c05ff411157fa4e
            ]) (by decide +kernel))
            (br 90
             (chk 9 3 2 2 5 16 (p512 [
  0x9a897a99a6d0873cc671564394dea3e59b491365493b1d5e9192433749c7ecf4465397fa3a3fcc5444bd80d056213788a3290bd43fcbd7aa747cac47cb354b15,
  0xac96294a41428a86d760b0f484c508126d9298982fd1e63cebacd58cf4449fe234809531120254c858a3fcfd3d58231c0da7fd9e0279a1df23e4cd137a3079a,
  0x9b8cd4754593d74324f37ed056347192445274850f3f4cd469113f503a98791ad5517a44aaa5fbd4cda08b9484c120afd2822a688a1e8eaac8ea448d7a953576,
  0x29651aad1da0847c149515e4a8ea7ca1c28e0a79ace4b4fd3a9775961e4163a4849ca4305476ba25483a1ef3a0aad8a26293b24f914afd1931d19a8ea8a4e903,
  0xcff25a81a32acb24bbc3c2f457326df27087a6d925e99a7fac6830118e2f4c9aaa9232443d92ab3f66217af59c8f3223555b5675248295f5ece6ba3ccc710ec9,
  0x329681c46922344451af33fc469fabd1fab19c8f357c88ac34b07ad2e233154c7e8fda9cd444505adabea995f5e9053f4cd5654958ce6ba2f4f91f23e4f35ed9,
  0xc866d0539475317eac47ea4e96931a6aa62c3319c92d4869259d0daec144147caf488aac2e65a909f27ecd481969c0881da6227ecc69640c82992ab10749e5af,
  0x7ea6290be5350f990c747c90f51a431107fbf527a592a50642c921e9
             ]) (by decide +kernel))
             (chk 8 3 2 2 5 13 (p512 [
  0x61469ee5e0e5a462bfde210da58ff518ad63d9c192f1a5c1c96a2b0fa684695a8eb25317e848bccfd668bd18a78bd4b93fc5ea1ecd122509525c96266d567301,
  0x229bb2488982f37eb143d57a6697206d5ec44fd4e51243c8a8fd41d53b1a1f7f1eab4a8a8790743e431106e3d60f3952d8af922a6498a7a8c72c4792443caa5e,
  0x2164cf47ea9a3f68e5ea22f10c1668a52f5ea17af5224b1434fd78c541fe8898c79838bd4dc446d2a2a3a87b2483b049692260bcdea2243fca5ad91143d559eb,
  0x324609
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 173
      (br 121
       (br 135
        (chk 7 3 2 1 4 14 (p512 [
  0xa19b0d19b3158d04a28c52e4cd5a87b4c8a0a7a3250e28264a9d363dbd6ce5047b0f9485393167aa0d14a0ca68e29cad2fd8e4a4c51624c8f53154f6731e635d,
  0xf6722627e9f2c11eaa2b254e9b16c7b0ae5782b94eee4f68e638a2d1cfe192b7cf51d1eab90f54c5826493e4a4ee57a6d4e59c53a8ccd8f9312ce3ea3a98cf58,
  0x1153144ace4b91925c8f54c50eb1a9c8a8f53
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 16 (p512 [
  0xcd04a0a9d5f21c2fe993149f1565cb04bda085ed067221d2966894bd5ff67027d4e2dd9dea5ee5c4e5415eb1e2a296a6c1ca6c754515694a8a8ea3f415765b6f,
  0x83151412e4b57a9475151f173397e91f09ebd6ce8fb062b634da9c7a846696f5475059ca8a9b9114156720b4d516ba233671ff4b14f45a084f97a8886b2bd1f4,
  0x9e93ec11eab98a8f5131a3d0452ddc83a1c8ab5c33cd77a9672847f47c98ace8f8dc877e8c7bd4fd283471eb1f8ad8cd63043d60b5d50459dea4e63efd0f547d,
  0x25ac555f6728a96a0e8ca429482aec263c053d8a8fd58d1e97411ea51e8a25c3b9c83998e439f6ba59d0d4651da08fd1ea7cb0aa4cf42e70b299095f4454b4a4,
  0x2a3cb521182669ae08c06ec52bdae4baac5ca1a9bb395d5168f1518aa39324c51d18264e047fa8b657eac6c623480ce4b520290c1c0b97a9929727cc78082ad3,
  0x118e7aa523e68b151eb2122a4c68a63bf68e4b47ea2a66973473fefe0aea39aeae98e446d2574f55a4468fc5462dea62a227c9197ea4339b388cc0455d153d29,
  0xb96547c88886d9d4790a8a21b671d62b3d23233562678c751c639ff637ece49e8f59098ecfa8b37272a3cb6bab50fe9692d3352e35c5fa426be44c719b9f7f91,
  0x566c842534782a3a88cb44b5ea8ec5451e429eb3f372c255907a4a3ea6856a32838d74b9aa8e1a35094db3bd4585eac50eac929b1d9c867c85151eb39a29219,
  0x5553d18f6327a98a0a4c6234b2729e84e99ef552511608fd649
        ]) (by decide +kernel))
       )
       (br 131
        (br 135
         (chk 7 3 2 2 4 14 (p512 [
  0x293aac6f1363d45fe4ef95587a9373964a9c3d4fd5e87a9faab6483e4c99c8f925b3d59edeab6297f09ebd6feab23a7ab254e475621725a4f94e4bd55dbe0341,
  0x404f722c80952b7880b0289bd4fd325552f67
         ]) (by decide +kernel))
         (br 83
          (chk 8 5 2 2 5 13 (p512 [
  0x75c47aa934720a3f6de3d64f3911349e72c994de49c91d3d6fe458f13d4b0ce4a6d14439869ca8aa3a6c8bb18fd0fd445457abdd294f6de3d47aa8e50aae9741,
  0x22cc2f53264ecf1565494233d161f4af286ca22c3ac156347622c59c8f93c4f51e2b79fa93b3c50a3a7cb168a0fc672c4c508d2adea648cf78d2c3591763a392,
  0x6726c9131c579f250bf43f6debf936f72c2586de4dd8c3de925791d4350588d1419a91438de4e5e228b7f5bd5682c9c33e428ca923f48b304306421f4a1788
          ]) (by decide +kernel))
          (br 209
           (chk 8 4 3 2 4 13 (p512 [
  0x2444f9485ea2bc119eef5b383dd8b8089ea96530bd563c4f745bd496b0269cfd7ad643f6723d52daca7b1d11162a528ed16de404c523a96a8af7296a2dbf3f41,
  0x654d22345cf8af434c565d6727acbacea6a2e4e26aba9e27fa4e4dce4404b19ca6ecf88b93d347c88ebdcc59cd14479654754511d909eef53b93757d1ef2c31f,
  0x51d1d297354dc3fe022ad8b3928e969ea9cd15270ac85f3d32278d36be08caf3143b95eada3901b393d5b51d08f80b163f58a7bce462a3a31ec286d16de5
           ]) (by decide +kernel))
           (br 160
            (chk 8 3 2 1 5 13 (p512 [
  0x9305ea4a702565110ff7ad2ca5ac694d15e23d43f58645b147ad9c88d2c88a3b457b8f55142ad4b0edea88b1529056bf4bfad593010b9648c33f58aacc765b6f,
  0x25634b0ff80880bfd5e4b53d31e45b16c62d2b195dee4059b1fe4b5523fde3632c6f7bb83dde3639b878c850125abbbdefe2b54b3dd1d4a68b9f043a7a4da52c,
  0x7aa3a45b165a43521a2d8c5ea02559ee2adf21eaaf31cf72ad921bd013fc3d9564b602afb39113e567226325565f8c93e4b557b14889f301a38ff404fd1e27eb,
  0x465012a67891dbfa6f690897a91e273775fef3812723d6228ed144b95231462a2c7ba6de21012bdeac33fc3d6431d9c8c9474
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0xe959242bad86c74733e7894790a7337139788a4a5af13e51d7b896a3b7ba3939556523e535147949f2fd1f290c358a58c7e8f1306debbce5552f7477ad16f2c3,
  0xd5f6feba880b266a54c3ca26f132673492ea31d675fef69a9751726496a62dfd671923f58a0cf44d46f53fcc75b5e36f9c878ce53593d34968c6cb5397a9538,
  0x80a7458cad4056750bdc80a7a7b90e4052955b245e95ea294553622c59384460a7e8bbb027ea8cb57a8b7bdd278e8485637ab14c149c7ea0ac9aace43dd92609,
  0x56751de2888a3a6d55634c780d8e5a4b43f672a3bc4464a49fb9d50bdc4d565788f988b14a398aaaca68a0d6cd12a5093d4d6ce2beab010cf789f2634a331cb5,
  0xc899fa7d1ee7e9925ad341bd617e9ef63628a1406aa3c54d4f4b39f3491559ca22cf28e556de55567272aadbd9f2916f2bcf72e5462e56b012f6536debec7443,
  0x91d4b16488ebd52d444518f544d1d55963050fd3d556c962ce4829297e9ee18ef13dede2264898f6f20b6318ec0bdc324cd565eab0864bdd7ba3a7afdce8a9db,
  0xb0d95551ee67d251d51d4d18a4b4ff474fd80a323152d90cd455642869fb3711d315477cd142b4b907982a23017a8b
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 191
         (br 160
          (chk 9 4 2 2 5 18 (p512 [
  0x55e9475842f4c32c4cd7ba2b197e8f519261af7133f5e2152c515e3d4ad62af6023dd611024795988c04f17cce413f1515ad7b392e35c7e9396bd9ec6456deff,
  0x731506d315ef452f687992ae9eb0143444cf5b3bc62225a8cc44b1a5ab7a8a28a8688995d1eab87b25fb4d21e60a228c9112f713555861931d0c17ba2b1122ac,
  0x484c31bde37bb38c911e9b1537b962202c92f6baab25a6f8784d8a355a1cc314564843af4f928ac3888b895f022f4c996bdc4b6e287e5edefd25a8ca1a9e9e21,
  0x50ebd55c3c4f5f32118a8f86bd9d1dcf8f54f4b128b1f13e61d9ef63e4bd30ec630d454b50db7bc4a292d19a98d1498a02f1bd8908de6195696d8c6497a618de,
  0xcad96a3e3028eacab95151f59e2b7b18a8ad8c7a81e48f80a7af759e2a18701202acd9d0d96dbc204b97a9f22c58b17b6f1eb535150e4f52d23a9eb24b10c53d,
  0x2e4575567cd152d28ab3e7cae94559
          ]) (by decide +kernel))
          (br 202
           (chk 8 4 2 2 5 16 (p512 [
  0x7b79314e49ca9cbea92c58bda2931b397d6bd761e0bebe4f1a283268af93d56af740447aaa89b14a29155e5ee5f8f5414bd51d15aee346150d57505a2d864f11,
  0x5a2c7d81b7d84b387e99d16273154da3e4e49ca5b5d78830dfb3d4c4b54155f47e8a35e1a4b51fb188547f3e2b37b5f49c98b712faa6d75790f9326628ad9d9,
  0x7acd496a8b310c97acf4ae864a3f5d1728aa02c3b7945b1ce5ee0f5b7bdf2e4e49cc6466c1461c568efd0c9414d79a8f52e2a4931315865c6f3399393922b4d1,
  0x18a11b1f0561887a328a9fe2d626f516a93c16f2324ff4050523e44d45b7d74a778880c9d5f2de89a4ec119a49d7a4f8de49d835d7cce47c986ae89ecb66223a,
  0xaea5b3122a87c04a2a5a8a92d456ba49d1529ef2f128e649fe30499828c98796f454ff1ee7fa2b01
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 19 (p512 [
  0x9488ade7f96f7bd36c7397e9014c45fa5a0cf539e8bd2bc7acc527a2c44b8880a225addd1da98ab29a8b09ec9dea82ad68a3d5111e47aa0a80d3553b7ce61f5d,
  0xc464915516221576757cf42aa5798b45336f689d1c82a8a9e86194689e2d313fece22c558a6c347dee312c2d349eaa60fd4e3d51f3e586f7b79673fc80cd47fd,
  0xa42f51ea82bc59e5bd53808f57c90196ce4a6a1a969199c850afaf7a2cc41ea87599ae1f257d14f135ef6898c0a1af54c6ce5c6df3d888f953501554b0d4ca2c,
  0xc1462a92594f51e62623e022c701315551eb13525827fbe6720b52f5ea89a0af7454a9cb4f10a2a328fb24285677aa0ac318d515ea82af5ee16a78c151f58833,
  0x664a0b6751d27968466debdb3c67bfcc919a9391f6798b010b3bfe328e9472deff89bc41d5ea5e89b668789eeb7a4e55bd4f2485452d6c649c5acb4a3b3546a4,
  0x9e4ee6cd495aceb0e5b67b78989876f5173e4e43a86f6058d585eab5273459386f1fa7a93956aac7ea2c3d5561eaab3f592a787d348aa624650593a025264222,
  0xe52d5c64f4721e414b517a56e75ea29de21927cbdd4709ac4d1f7b9fea3b0dfb45105a3ace5496780949454d728e7bbc56196905a293928b7d078cc59d3fe721,
  0x434415e27f8c53fcf17a8f51ae93bfd6faace41015194ef523a98dbc87dee73531fa485759ca624e488a32c3788fda987aa42b0c
           ]) (by decide +kernel))
          )
         )
         (br 211
          (br 136
           (chk 9 4 2 2 5 17 (p512 [
  0x762af709cb5d31b3a8f05b18c310e51be4f110542851e5d134159f61861b2aaed8532ab93880a827ebdc93be451b3d052f6093612b57767e4eb39679bb0d168f,
  0x137e89726e5a8ad9d77b7851e5a9ba7253b5c2d57a7cc4c4647cad4a755835e2a96be5368716acf7b88aa72fd0ab629e222ac32d57a30c9b67a8c475317ea024,
  0xf11faee3d4f15759e3196365d5d67c61aba7cad43b99e4ba65562eec53047ad7462a62b545c9c7ea2a14cd71f29bacec3156315fa87186cf518f93c49b898565,
  0xab13a789639b9ab0ad03ef6772fe8ebb860c0491182b1122a54388751c4f5bc9b85ef72bef928eae9870555a2c9ba8a9689ba5339bc861b06ba244f5475e2cf0,
  0xd6f80a1c631ea3d4a614d6f215f208e95a77b7acef71e2b3d1c47d8ad71397ba4337619151d421602b9202d70eead5a83f5427759caf26e578feafbe50525d32,
  0x609c42937b0af54d7bd1c1422fdbdee14a506437b9b8fc9bace6bddc789fa98a0a948f71e2fd23f1d416724e5294dcbf35e2a1dd4735e5a9b07e9f2679c9ae67,
  0xb3bdc33b2eaacdcc51ae7ea0231f61466c
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x8c97b946f528f2d7e896bf4ff4043062a628c52c5fa44de2808c97b9ec8fa6ea30a37a8992be022ef7b89be6721f31959d0d2031f1f2f51928aa1a7ccb6df41,
  0x80cb51f33dbc96a027f92d5260b6320a7cc9c7e8a75bc8758d9e4b4bd2935f82880d75f23d482a3b2d20289be64ea35ace47a9927ba3e58d37535672cea39128,
  0xc322c9691e3d632155b7bd4bd46549519fb05ae9053e4a1226619ef1f2bc7bace44d5f6794720a8ea2b795769233e3ea353967565012baf90a7559054055a226,
  0x23b1515f1ed677a901968aa91eada4c145e882acea3af5e251d8a51d71b1992fdbc87fbc4475478fbf43f632809ec8ca8cf92028ea3e7b9f21ea58a3f19405fa,
  0xe5afd11eaa9478993751cf722a8ca9a89a52aaa8dea44d012f75f49e9215ac75355551cf749e5a465011eef51eea3cb5fa514b8dbe3e1fe51bd4c50f58991f1d,
  0x45e5ea93a2a96bc48aa5a4b51561c0449dea968f549ca9cb6bb05137a69014de3e7aa524de8e4a498ade619ee7aa9ca39468ba294790831e3a3e5313c68aa3b0,
  0x18651c6
           ]) (by decide +kernel))
          )
          (br 81
           (br 103
            (chk 8 3 2 1 4 12 (p512 [
  0x71164da1d3749c305fa7a9372ae72b51faa3a4e23d0d62a9ef228a9896727d1f7aa4ec1ae89f474673049b18a609377928e8ea3eb392f5d0ea30d8a8ea9de311,
  0xd25a7e83c4cdae94f470f19697a30def6f1e23c4f5bcd7e0a24eb3a0af53f4f18c8f5524b7b0cb52de9b90593c645a9871f80ce45bdee30696a2a5a938b7a8ef,
  0x7ba8e56a3f051e30d082cb4f7486bacac04a5a8acb9459b8359314a68ac32d57a4047a9e259cf751ef2c3968a3de55d51429c99a5ca5354dc61cb63ef
            ]) (by decide +kernel))
            (br 160
             (chk 8 5 3 3 5 15 (p512 [
  0xf07e59d374fd347ea644daeeb0a8e9cbe47ba8e314b19caf5e3111157a89f11de227d325a84fbd5454b52113751d72f10a73de8e63bf43de6e8c96f8fce5871d,
  0xc9152036126e4b93e1031552cb9808b0a3e4fac7150eb457bbd47c9ea4c8fda6b042e62a969fa4cb14284b3245ea5c85cbd55e3d45cb0c9962ce57a59cc12e56,
  0xc53d6ce7ba8e3d5631ea6bc3e022f4c13166f3925a869391395c98315485ea4850d122c17e84f32a55a8b150fd66d8b610fd9ba03397
             ]) (by decide +kernel))
             (chk 9 4 2 2 6 17 (p512 [
  0xeaf62221c26f952f912c5304575eabd1ea93861c04fd5599a19b4749d7a2049d58c141425497cb37a99566c749b90127c8093e58a753710e93aaeba8abe672b5,
  0xf5bcb14568d72b5ea4fb049b91552d5d49d82475315158af918657c55a4ef560898987794f4b162c145253d80a8e4f8aa8faf93d6f25586b3f4878ea4fa74aba,
  0xc111f789f26f1fa8723a8291d4167251e9a27260c14f93789b4150e306235d58a9c8c8a5abb4708fb06f2ae97b054045bccd576629aa6f1d7e93d22aa2a4e404,
  0x58b3913749e72cd8eb0cb293626d159c95d0c533579afa4f393f60a3e4f133466a6ca3ade47d36fd8e86949c33bd44e96756b041af7935b16220b2d858a6b26c,
  0x4f51215166e969ae8f8f9a3ae42fd219ba4ea3945cab142f4f13165a2f66afd2f2464f53e5ee9ea3e3d62a0bef73f47bbd57244c8f49cfd1fa89de55d1ae93c1,
  0x7850a1d5f671ee1aef53167294c7c7a94d51e2a4568a86915bccdca3878cb521304f955515bb937cf89f51c4fa8ebd3072a306bb278894749c9f050bdf2aaebc,
  0x9b5d5e4a9a7a14299122c54393f392baa2a2a284b8be579609294f52d788fd40498a7296de4f962d1c438ce4f92d434fd486baca9131ea90cf43d6deae9af39c,
  0x894896552493e54f5137509364ddaf159c898bf44f5317a9fb392aa262d5bdd159c8d708b9c9fb315550d526f35f182639af1f0c5334bccb6732782931514a2a,
  0x18b019c92d1e29694727cb119abd939492f5ee4861f39232fd25a94c7e0a3e47a92d4e5f2c117e3d4535ca52bd2327a972305563053ef188a649ea26274f715f,
  0x10e55852d1d831127c2c58a6693f391ea474c12e4b127e727e878ae5272fe23052529aa7a4f5814c6ea524af18abd3d47a9566399b0f
             ]) (by decide +kernel))
            )
           )
           (br 136
            (chk 9 3 2 2 5 18 (p512 [
  0x3ade4763eab18a9e93761d345c95a991ee3c8c54dd863dd32bd78d049ca62292ad5386bcf4809fa4c4d79e8d749e0ac9ae8b5314aea2a9cbe45ea029ebf6830f,
  0x62c59687bcb5f2112c911347592c54045bd8ac30996294d96a8abd19251e8aa77e9012027bbf462c76725146ba0256a7a2b5fac528a7eb062a22c6ba724f549a,
  0xc116a7e8a9aacea50b247e93e78a3acfae97d2cf3d17264c643f54224a0aab6189cb248eb3c82a7c8291d678c94fd7516455670ab21dee3062b5d5e5f2a70b53,
  0xbc4f918315528855ddfa23af7568279e47cc4c898f32724ec7d9c3ccdd861eec916144d6761a3afd09f649fb051ee3cbe56a8b03a293394c5923c50d3f51d678,
  0xe7564846cc489cb51508161b1461b2464c75fa4c45bcb954ece3ab244c539bcb160a25b4b1664dd7a60bdc4c6f2c524ea2aba525ee3cc55f2b51056793e22694,
  0x3a1dfa3e44a5fa7ca0262d9e5a3e4316023e6270d4764e0cc7e9ae938fe48d9d1f82947145304c57c9fa8715d7c9fb3d24f058ab0c4ca72618a998a52e1b6724,
  0x29452a72fd1d45e99e64c748ec5448ad27eafb0513d62a3a131a5ac61e5427cd1caa98a284f9a
            ]) (by decide +kernel))
            (chk 9 4 2 2 6 15 (p512 [
  0xac321a0c362a530d18a9ea8f131429ea53197e9598091328b650c589a03395252d7c862a025ed86fd8e878a033918afd22a57b02a4a3f4b18aa6a7280d8dff41,
  0xcebb83fc14953d87f45b1c64a3a474cf276324762a4e55d4f6274704a33a0231c9ed9d47968c53254244d194550157a1c338ca47caf8ca7a25298a331f55a9df,
  0x4f5294ca0253abdfb5d0fa8c9138692d4351580878901aecb60a18a66c04b7a4e45901bcc143346499b2d82a3e4d5058c90114f137c880be5798ab067220260a,
  0xa624e66a8294ab51fea5a62314c99c8c93fd9a4161e9930a8c866a6cf99ca2a56a1e4c53723280a6480c756abd1562d57a33443a9c8b64a84316727c9424e535,
  0x83059e64c7caf7e8af7ca9c8aa2659ccd35d318092d3c60a26ef14561a4045aaf55517a525f2679ff1313580c7c20a9966993191e266992ad9c889ac6cf3249c,
  0xc5304bd9cc141233964982584c59889cd4d1d8cbf49ba629698af9050a72c178
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 205
       (br 163
        (br 131
         (chk 8 4 2 2 4 14 (p512 [
  0x8af517a08899eaf1484899ec9b57d2cb383f48a6b5bc7ed9d0e5e6ee3d47b4b55e5d56d2bc989eb535dc7a863dfb395052db3a2f6f2ca275294b64a90c3d378b,
  0x8c6f33cee22e0626c82916f13f54e146cf314a72c6f74b466a722f4f57e8bda6e5a9d10e8987751867bd51153bc64a1e2b3c4d2d8b88707f4d9814b4f57c9138,
  0xfd13a5ca530f53de44a47a99250bf6727b90196c9498c5c8bc843d4c161a6266a4a1f256a525ccb47a9f30fb783b1867cc94a778878cc5118ba2c6499e378f72,
  0x4c487c051111123c8933bd44a5f2808bf19dea4e4b39ef6f5a8
         ]) (by decide +kernel))
         (br 197
          (chk 8 5 3 3 5 11 (p512 [
  0xa5f2d712d6687e21efd4b57b31518fd4152d23a31c877e85787a0b0113e88888a3abd335f298bdc1eac36689fe1cb582c7c6390e4a43788a9498f257bb3d1e9b,
  0x7cd62262863ef522d4efd18f2f5fa24e6b15e96ca48b7c92d2bc6b95e6b29e0a3c48b24f8f67a8c10efdc38f69f9024e8770eef917a5095ecd18e29d9a67c744,
  0x573dc7f166c71253c8f73f9272bcf75a9ac88a4e618fe30d275a92763a2c47c9f2e626186234586718a774
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 16 (p512 [
  0x113d17af7186cfb792543e524447ea1e7b99a9b27377459873c478a4a80a06793de968fd18f518eb39ec27d9267a3c479fa88dfc9891133d1e5655e6bd2e3f7b,
  0x9f889034b5928b88f0fc776782323b1545caf7cdbc2b88f619661929b1364393af510ef13e6de8bbf88746443a32671ed3110e3da746188730c9d7a9f28b0a6f,
  0x9292dca90f445033c89ca5a9bc992d51cc6de1f29b296d7638d74c4a322230d468b78882a7f010aece5629688745d9efd23a444ce3dc5466a2227c0c3d48f1ec,
  0x8de494c55dc1f5bcf71312d9ca4a889fa45d9de2a30c1315257e87ee552566888d2e621869899c4e5fa96a068f7a9290889933d4644a51ef5172f94dd64a6a82,
  0x61628098a8aaf521b0d8c54d655ea22446424464f8728377cb93d35c7eaee94c4c89a22af4c6ce14c9899a619ae6b05ec14d7359178724e59e3cbcddc5bd8682,
  0xf70f1335c3f8f658c7bc69154b56af520a968c978cc63e0f582d8c67a0a8f1ed179324e2df15445277c8c14c49f89b8bdbdfa22e88a2a24af90ee37a2e67bf4d,
  0xe81dc9acb98e7b1e46327e22f91317e876638fd4c591556ee14e7895ef509b82a3c7e9053f6f28b867484afcac4c4b55d949e37720a96a2331b390519c8a9e23,
  0x64d762233423e7bb064a5aaf60afd1614647ea35531193a8b5809011bb0cd65985c9dc8710e63cb46099a1b93ef74db3c82863af4f14b64a2b262a5298af52d7,
  0x8f96b011ea4dad2638b4bc52d40d865a4b54fc44928c7575773d8a747c9b4f925136b55ec14298f5b387b26e261ec9b8f901315131863193ebd29aa9a52788c3,
  0x18292bd4
          ]) (by decide +kernel))
         )
        )
        (br 159
         (chk 9 5 2 2 5 17 (p512 [
  0x1cef7b0fdee24b4b2238718ac711c88c9cf70c154dea26c90e1ef65b67a8cb3826e0359a099f25d678f99e0bf679ac8b12e494ee1f9632d52522d2729e5e96f3,
  0xcfc38c318623b3a2ef77f0ff4ba4e0fc773f94b26c6f1111f8de44442a231543d36c35387aa9c7a99abba023f1dc43aee29d774447f4bcb9251dc438de5fd162,
  0x3fde28186b93e1c3c4a759d877b16c3c461bd54e4b916474c32ceaabf4f74de2d9e8f08b7b8973de3e2e569484f635ca73dcb79ee47a1c6f23f8730ecf11e14e,
  0x696871bc2ba3b98e7ba5b241dc87a58c16052d14a871ed36f97b888936929679713645913929864963e81d9c9e858d4e6b0ed13226b1a6e4b6f13946626ac959,
  0x64be5c538df1f1e293abcd6187771bc44c97bb90143dbc9286f8f86f21cf9809111fd015542b8df1f30f6fc5e5d365ec3b98ec320a5dd053e6979729d1626449,
  0x2eef761c59d3606f8face9b929177b0de226c3496de444f930d25cb84452728b0c21c776192f6f1fa3f5271fa93cf58
         ]) (by decide +kernel))
         (br 147
          (chk 7 4 2 1 3 13 (p512 [
  0x34f888a5aa6a0e1fb466b2cf8b67905202829f3070a67ca0af319e1726b799655069af5cba2c79aaa7b0d63d52d25a33c9f98a3e2219e8c9e26b44c789ee0ef7,
  0x5054d13d4a5eaf31e7071297a9011f878c1d4d9e91141cf396b3caa93d839ae3e50522225df2b979e5c252f5798c3acef321d9223cf
          ]) (by decide +kernel))
          (br 165
           (br 143
            (chk 7 4 3 2 5 10 (p512 [
  0x2f70f65edee638d71af815c553bca2e29cc30de619ac7b1fa8a94d7b98f2506f7a9fe4a65a2aafd5d4f198e5517b39114c5391363b92e3dc973dbf43db1f0f93,
  0x1871359c80a069719230c618df875bdfaa71134f96a358de1ad9
            ]) (by decide +kernel))
            (br 123
             (chk 7 4 2 2 4 13 (p512 [
  0x9acc6b29cb5125669727aa2c17c4f7c99e9b479876f09f5aa824e49f22c82a221ee278fb394129cc917a9c9bd8718e7b8383dca4f114e37c1d87c9ddc3c62717,
  0x5d3144d369f226819ec4f85735a2633c7aa6c8b4788abd5110f6aeb0f13c7e4c96889d955340d9e3dc1c438bd33d365f98e10e8b2fc9b5a8c95387ca1e822628,
  0x137131ea26d1aa9b3c3
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 17 (p512 [
  0x1d92819e70753847bf58f28caf103989ea8b12c9bb392d1ea79b1eb1ce5032229c94679a0741282639e25390d3c4405e279d067b075bc606de4a6266bc5f2f77,
  0xac14c6b7f9ede76f0f6b2aaa3fc3d73b4145e7a41cd78989cde4aac5c98d0445e5aa09e33d0f6589e2c391794a2b1306b16aa0bcdfe45e0f8bb78fd3cc7e835a,
  0x627174d8763d92e15e3bb0cd617889c5c976798f3927a404cf5965a788a52c501a0c1dfe3d4534442998e8bcb50320e132231ff174b88741d7e282c79cd07539,
  0xe4bb24f980a1c9ea624b5314e4bd3f6ce8194d4b4a99724dcc4538fd4d9173dbc8bcacf2516729d36fd40f0ecf8392d25b9741c445fa78c4e2e0f6ad58c9f03f,
  0x89f458cf3e50d4d88731c948f6fd10e63bc71e26c7b5789b2f4cf819130d6f922289b16cf10e4fabd466554115e818910eec9628c9538b10b2539665c5351f95,
  0x31ede7972224dabc14679d9e928884dbfd130fdbdb16b1e3d9ed59071fab1a268a9153f67acf3cf0e07cb1aa688e1c89d9c89c1c6bbcf2f170f11e2cf21d4e4b,
  0x1c6f1e38f3584b9161d937050f122deb1918b7aaf38f40d9e4c41ea5fc967acf0c767c044399f038391129c8998e6bac7255e5461ea67a9c9761cb1e3cb1a2d0,
  0x2ef31fe18e9b899e64b913c5e3c21cbf839e7031115ec61861c459efd47843bd4d7798f33c71e13e4c716731ea87458963d53630c61c4c889e76351a9c2b94e2,
  0x44c7a99a3589b2fcc792c1c1ea98c95365a89f45a3c31d1ec31
             ]) (by decide +kernel))
            )
           )
           (chk 6 4 2 1 4 13 (p512 [
  0xcbf98e47c7c8393d29d1fbfc5c63e0f87292949175bcf57ea5a8aa3ecf20e0dea341e1e43c87ca515c39074b51545f2e40c63a3e3e08c9eafdb2d9d174559f8b,
  0x4c5550fd476f2928cadfeb36f9cc1
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 69
        (br 77
         (chk 9 5 3 3 5 18 (p512 [
  0x3e4cb789d31eb1a3abe30efd679035bc7f51cfd4b602f3c592d3c478ac4a7a58c326e348a58e93ecf11db7a526392e25cc77888ed1cc74ddfb01202c5c3d1ec9,
  0x849c93e27a8ab0ccf5cc4562f1167aea5a29c8091d5d5fa90d1d3fbf81fcae6790f4725ca7143870446eb45a3abf7f03743d9de61e27fc0492a224142bab5625,
  0x4298646b3c7fa95823f4c5a3b2545c83ae446b048088b9ee7f568ad52b0c52be456848c1d9e829f2996685299c62cce47b053e3049ba9683c0c28d9e19ca35ca,
  0xc5a9645d1d808fd52d018a8c3294828fd469c454a028ba159e4553d33dfe444917c9392b4f920e7e922cf1ea2b587012026795a88c553227446c0462cfe35e5c,
  0xe33c9fafe2de60ed8b0c1405864c93ef511e79c0c809822e4b579986851e6b1829293cca393e799554c879a0f474ff16a5bd4404f7969fa857cb3483883d7d3f,
  0xfe2d4b19e8f4fb0420701465492150d8ea5a7aa9610e8391ea123a851258093e3a892c1d32f51824c972fd67867bf5012c48aa5b5f10f3f19eb7a022947ae3e8,
  0x2b1119e33d870515a7993a5399ea5a95ea2942761e79c542e4a591f152a58646c0479a9df24fd4b28a4de6289c4421a4cb0e22f9588730e77f3fcf30b3bce6ea,
  0x7728f076190d53b3c3cd9e8088abfcf381889275015088aa02c329c52b3c7999e998893d10a594f3808ff1e7418aa6430d9e4c8a79098b878bbb0cf30f35aa66,
  0x4768f071790fe8391251a7f8b52dee2a60221ca323e2b110f9274898a8f3539eea5206225e63e4ff15cf321e2a22a8ed1d074fca352dee99316a58ae51d7b8e8,
  0x6728c891fefd1ee
         ]) (by decide +kernel))
         (br 103
          (chk 9 5 3 3 5 17 (p512 [
  0xee2c349273fd623fd1a0be31cf717e2e720bcb3aad2ca697b7a9fb37061bdc7fc5d1d5627293a8a5be8ec50f56295f5170e4445158a6b6183d6f36353dee3b07,
  0x4ea716213978a0365149515e2b166878983657ac94468fd63946146cd146f592866ac44f1acb19654f6f3272727353e1c508ee3fd6288c5e963fcc305cce58a7,
  0xcc1dcd6186539dd8fbc866a1b494470e1ac538fd18a5cb0c8f3b8b2bd71f79186c5c5e8e3d4fd0f761cd6c31e3179b823cbfb2946f52c4629eafd2c640edeafa,
  0x88a8cc7a8eb38ff5fd672627aac7474fca6285031dca39272e496378ae66d947fac493a7c0fe4e49c26a94c9d6321deaa2d9443a4eb153863ecf5d1dd2e6ba5b,
  0x52547492b1486889466ca3041fd2cd652d66f15088710e53cfcb3a4f4b2adea0f70ed863d4ea45c7a96261d2d2214d3e5ecc729e3ac52325f8c35ecd63d4a6c1,
  0x36327a94e4154b17ca5c9c778b4fa3c294fd59c88bdc7a9fb474fefe334a71fe57111b19ff1d2c69f4794ca588bbc67210f47167674fc599fa8086bb3d2e5a4e,
  0x2cff92893a4a40957055ec955397b2f6cd62cc58bef72b9471ee3dccd7e94f7b8e8529425364e264ee0ef473f567bd9acb387ea54cda38cdbfe2d861ee508cd1,
  0x9c88d7c829fe7a8f53fd323b2be30c7ae3ececb91112ea1254bf4c947324b5429ac20b3925311c5dec5f9eab792d3d68a3342e622fdafdfc415924ddfa60855d,
  0x3049914e5fd
          ]) (by decide +kernel))
          (br 83
           (chk 8 4 2 1 4 15 (p512 [
  0x72f4b298870e643ae431572b10631728d7a9620dc737ea94d6f31ea2935f3d4888f164d2cce2d4c52f6404f75085ad2d6388b2489956f947852a22533d5e69f,
  0x8e0a3d5928709ec4ccd49ca4aac56b26967caf71728e8badeb38325ea324eec7d2d6f59e4eaf8c91dce61828090f6492952bd47ca035f2ee9391a58852bd60e4,
  0x1d25489a933f59cf993827d1d272851124f05a5af68f2f24850f44549a389ce2df30728a3d4495427ac1c50a8ef62e5492ee44549a5aaca5156af94b2531688a,
  0x3e4949ee4a515a38ad3d61e505
           ]) (by decide +kernel))
           (br 123
            (chk 8 4 2 2 4 15 (p512 [
  0x915650592568de324be2ae4e1319c5a95608d42444b544cab56a7d1e0d2b51e266ac44058a66be60e14a508c742c44bf09a3c56715cc789ab42f97e3b9ed874b,
  0x45838cd0fe1fa8ca2c1cd6c30fdc991ec99b8cd25afd22793088b0cf962a8c518c508df264dfc649568f9fdec3ba0a64829a7c97192c733849d5663b24638def,
  0x3c4cda4c1d0e0d6b3a8c8f41eee4f5074c496896b0e8e0f140662c3a68f1142f9a287ca0b25a4b143c5293e65a47542cd27a10f7f1ee22c9af84f8bec533423b,
  0x3d5053e56a8393f4956789a3c3f4ee5f99518a7e9dd67838b92d4a31bc3397251afc7f358f61eca310a588c39283e4a635d15fb7f111bfe8c1ad868296a3d4f2,
  0x3d47eb247aa0e9f992470fd4398e494571fe0e4bacc8e90e37a0a3c5f22314632622
            ]) (by decide +kernel))
            (br 63
             (chk 8 3 2 2 4 17 (p512 [
  0xfb391720240507a3ce43d68f1109f28cbf7a91d5c99a23c5191e6b1ea6091f6f6198f7fc549ea2a3263a0d6c37a8f92ccc730e923e4a531d423d4a14fbc6f737,
  0xacc72ade630cf341e074722659986177598b66197e819ecf316629a8d0e16d11346f328461a268f639133241ad8ac33cc68de6c73bcfc566de3f5019f98f28c8,
  0x5197e83a1d63222489621eca34f9ea3bd2df223c4f9eaa598e55a1d922e4772fc66a3cab11e3b87ea4a275eb11a5c4c134ce478ee1dc3d572670ee8fbd9ad861,
  0x41c94c4c5197e839a4569923f88892a5a88b0c94b16ab3b8fd40433a0ef9325421626b27c5379c5c7aa5a44eee4f9a70eef626241d311de9711589071624f98e,
  0xf13cc8087e8740c5a9637722a838c741d870f18390779d04c3b7bfc43a5a818c764878c1d0323edf6713e33a0e
             ]) (by decide +kernel))
             (br 53
              (chk 8 4 2 2 4 15 (p512 [
  0x11623c4c12560e518a5901339e38f08c809467718a80c1d1e19a6713c7703d7f4761b0617f4712f070bfa38972ff263f60e674388f1f241ca4c758643d1cdf7b,
  0x8afc338c7a068a8f9338ee19ca316a7780d1ca6c9d862a4a514a648c9d1d752e8f0875894a818b13cc3f40f2e2c4a323cbfa3c1c41d2e2fc1dcbf80962675fcf,
  0xb112e285628725421eeec7adeb38b1cbbccb30750fd86265012c4dea3222454a3bf4a3c45465
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0x141ccd619f22349f163e566a11670316652cab30f1e2d97b01c3d9e63b2cd8e378898a6674f863986c50533cdfa80ab4c5d2455a2679a0ea13b8b38195d6347,
  0x3ba221ec8f80b25560f63b8cf13618675fbd6961dc90aac43956c713130dfa3157b7cb0489a3a44cf93cd05908f387a4ec91924e51d33480b0ef749101334f91,
  0xb46f9888a38b8f3839311dc49ecabbc460ac513a7992588851a4af94165b1516a2cac96692d262aaa2b113364e61c0464b47031928384b20e5320293aef050ae,
  0xc6711e8c41c9f11ecd6198e58c62a1c8f10e9f3e4c72995c1b18e2b8abb1882a2283b16ee3e4c916a60a0ef543acef625afd414f91fa023619e648682fd1fa9e,
  0x537649e644c8793afd4047aa026391ec93ccae2fc9f31c5f98e7993e730ab2fd8a428de808ce2318e4f87ac1cc759c325723cdea9d4394c3258a0c561a0229c1,
  0x8cdd672ce9b9561e2b13368227b1361cfc21ca689c3ef6202b131483907899868f454334f51fbcc59c0e976f07727d8a41d0f7a87eb148e93ef58289d4049f47,
  0xfd1e2232718e3b93e8bbce978b11e5998e79ac6b3a7e31c9f2c5a3a5bfc88a5a31e819e6b1809ea2ee8bc549ea5b012ee8b9072593ef111e6698614cb327cc37,
  0x226672ee8f3cc9ba2a808ab92cfd6359c428b93bb1e49d66447474b2fe7c90359de64
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 61
         (br 77
          (br 76
           (chk 8 5 3 3 5 18 (p512 [
  0x118e80ae4ad2bc9b8d67baf5e23ccc340c81986893dd2566c547f956195150ae559fec17c90522a1fd86a0af4a0a545cab525788f928e43a82b91ae50bc59ab1,
  0x5d9b91194bd48ea6e89a9635c4d44ceef92fa534c247d373fbc57af708caf5f241606cd1fe898f33fc7f8f360a96673dc889e6bd0fe7f9e6877a8bd31df220b0,
  0x8eaf5e2414bd1e55a12a56d1d0740cf11e42b64a50e34928ea56b1c1e53721dea8ebf419905c5c3c416bb2164c043c47747dea7c8438f5afa96c33e60a414445,
  0x82bc4214518e63fa55ea3cc957e9033f53723c811ea7e9464f9427f0fd3cdea61a0a429f2895e8f30f34de8e43afa4b68218586f510a39be572186f5254fd2a4,
  0xc11fe648c992bf4609fb05192
           ]) (by decide +kernel))
           (br 55
            (chk 7 5 3 2 5 12 (p512 [
  0x50afbc5596ba62c133563250c7bd5ae3b8670c1bd9dccd2fc3bcfcc7d2dee2f4f51dc21e3be2d7b1da385492559d0f60bd63ec332e7c889799623e56741d86b9,
  0x5ed01202771615ea7ef34748fbfc296f520a890c23bbe43d6024b5157c93aa95e8f5334ab0eea2be4b3bfd822f4f30fd7e2a51
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x3f82e2cc3abf4b60bdcee51d3f2b27b8f788bd4ff1fa80b247b98e47d9c35c7764a0223deb050ee44d113d68e3d5ae63d5f808d731d464b51540d0147d2e3ec3,
  0xfc179e231d3726f8b18f4b808a5b1cc5cdcff6f1f822dbc649ea5e9a3a59d44a97a7e9375dd8b52ede182fd2f68eb12be496de3c4fdbda963f4a14143f4f5889,
  0x6f0f78988735d015191e7fd2c8e883aaaa4cb4b14847bbf68e203473de961f27aa034754e1e43d0d404ff10e63a027fc1c8fb7e2f1e35c9bc54455779f959a59,
  0x251ea41e3a88880a74b17e93d51547445377b84f19d6719278a1c889fc7899a8fb7947406964748191d90a4a2c545bf8bf23e0e23dfb471039e9ee3de3a7fa27,
  0xa5af130c158214c838a6fd1f462e5286c3c566523f55e50ac4879e29d02faf60235c3ed1d5e8194b7bc143249f809053f50d589154b55f4dc80a6e7dc5bcd9b,
  0xe98e23c87d653d808f13f53a2b50f3f562c929678a5a7eb167a90d44cfd3d4eef9115b38fd5d51354e3ecbbfc4e8c718f4b8f92d3dcfd02a3f2970318e569dc8,
  0xa98786bd2cfd1fb3d78c047eaa6789050ef31434a1444f18f882a7b2d3c4fd80a748fab281a3a2b60a7c94740cad3f4fa2990d23e5315a7d78ac59254c9f1565,
  0x2434f1589eecd09cbde963de3a6ba5a28a89c5494bf55e52cb11ee7e8d2613b93920a891e6a123a45716a5a0a79aa4f97a9130fa671fac718e4f51d7e9523f4,
  0x1925ebd43d4c15e9fa78c54989157a9e23f4891ad9256c04514f12254b7a94b7cbdc7e95e548873c5825f97ab10f34e54b3e6
            ]) (by decide +kernel))
           )
          )
          (br 165
           (br 143
            (chk 7 4 2 2 4 12 (p512 [
  0x5828af1e27e98f252264fa3d9299077a3a2a639ee3dcd7146629fb5f828a388098f477ea3d92c30a3456721ea60b5cc76196730c9c8b3bd5820ed8aa323d32ff,
  0x8af4569454f98e9c9fa59c5f16578abd1ec91ee3395e6387ec1546b11e27b90192863bc48995e7d64d04338963c4fd89a623c4a6bd4d70f529513608d744d8b2,
  0xf735cc725a4a501608f58
            ]) (by decide +kernel))
            (br 123
             (chk 7 3 2 2 6 14 (p512 [
  0x4d7aa63111fb13a0a65928f0cd1de0a7c8f13e47e97ab396f3c4c73eb2493b1683071ae0d67f31f1e089d1dfa852a4c73b86baaca9125c29dc3f8cf8f4397ec3,
  0x6b0a226f94153e5fc94122f5295131424fd75254c86d282913e94d3f46b87ad957b258281f6ceb7c4d271fa44c97515275e98e629ddf2444f9404fd19a50ace0,
  0xd72231359c414fa9
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x89dd03193019896149419b25a3d1480878c0592669f3312a64f515b2a0641d8140d32ffa085f2fc3f1dc3b9acc7113218ee63881253131f280c5503a3a3d876f,
  0x23f4c518a7aa03473be4c1e6220fcfe35c81915315af5935a3f2ec318aa29e68083157a5962b134b42f5fa80a2acd30ac69fa3268af1a387ce3d2db38f96385,
  0x1ddea62e02af0777e8fd4051515e0f8ef137ca8c7e992298772043c9ae2215ec5899253f456c45038aa3e8e0f93bd1c3f0fe20a86b14ee4471e6b051455ae33a,
  0xa5aa28fd3d58f4b593851eb0317a28e60b5cbd3b844cce5e98af93cf1ea328e25b476bb1c64c8f1dc51b5e8e9f19a7ab3e89afe4b9705597f13226772222b52d,
  0xecf250f1a390719a41e8f011acb1649f20a3a3c450707aa27477c95b152c431cfd649f3014c93941cde51d193f53f4345de023f1eb03798c9304279dd8f1fa82,
  0xa864963053d462bf4b6c56bf13226c287f5993e3e5154055fa3a38674f4335e27e92d1dd8a588f10ed1356d1d878382cdae9887f2cf474763833bf4c72267aab,
  0x8c0fe325788aabecef31fa2bd8a3d4c53c8c5404f356c1e8f4127e435151ff4681b56454d7232371ae6f25a7a9dc7ae3c78a8a4170e0fe8f59abc62962315fa8,
  0xbe4668e37b0e3feac2c4c51be0e41c83a1d8f20e3f07ec051e41de67c95c7e931d19e61437761e0e9920e6fc18c91ea1f6028ac445e93e63bf4808bd3f5397ca,
  0x445613f4d71e65719a6f1fca69fa3fe8c379592c33f5b632316f5b387ecf7461631127afd89d1c2ba
             ]) (by decide +kernel))
            )
           )
           (br 189
            (chk 9 4 2 2 5 14 (p512 [
  0xd61d9671a43d672bc609079e92a6b0ed0a61eeec32024551f3cd7a2b583251ae2f4c192acc8c91fd3afe494c3484c91ee8547e22444fd4963a4a43b79d05eb47,
  0xf20c52b9e55e8a915439ac4291e63ace3b7e898972809ae53798d759d0f1fa4b4fd64931315e260c960a15e398b2c9304f30d643c751ae6b0ec3aa1e4e457aa4,
  0x7e94c35c8762983250f93c586495af417bcfc41cad8886295b2d304aec85920a1889398eb0c64a734128a64a3b250ad2f58707788c92bd3710e4a9ee8f187070,
  0x3fd832736fb388a87f35b0c9f222d77b8c31ee61d9e4337232404f99bace19278c063e31d3759c7fa66de15c78a6e63c7431d5f452ceff928b3c9537618771f2,
  0xb07a484b46b64b0c88b5e9a15a64b0e8af70c37b86bb25051be3e3c443986f7bf8f78388717f3dd87075dc4ca4ab3b7d4c8aa821af25264c328afd40e7a3f511,
  0x4a49ee8c9ea931f29a9edbc4f5496bace5548ab5c7741f0640d834f6df2517731ca635b0c619f264898a5b2524
            ]) (by decide +kernel))
            (chk 9 4 2 1 5 15 (p512 [
  0x1d377c8874fcd782c956641d05127515f38f186439256b9dc246227e91d3b8de3f9ae314f509e30a84a992af49298630cf99b902c1089254a4a1c7f61b24d6f7,
  0x260be7e93a6f1523a6150598a6e22a56d943c5878189d1f0f6f0c1152c93b83d5213f622c7b0c7a9fac9a3a4e23c8e98262be46197af10eec99f913294d731c4,
  0x305fa31de28a9f64a4fcc115a63cb479c548f8d6f14c880c1d3f2ca969134953140559888778ed1cc718e40531a3d9d3761888cdc89d7c44d374fdfa82a1f1f2,
  0x24e4a62659d1c599fc6b8d7c398f1f64847d1c7f1157a9074e603412028a91364966995c83bc4d2724e61a05830f096c0515599196153725a5741c7731c2ccc7,
  0xd835dc8996c50577359df2e3c478c94638b657a430113296a4afd25ac3a39114044dcee6392e4150196b240ed137ea02c1132a09ae63bc63f3f0c38895241df2,
  0xd371322447f7a8f32530590889bd62a44c452b48aa268731dfb470fd8fd9c1acc9a3865d012bcd76730e4054347a0c9c47a021de3257caf4a477d18de3c50157,
  0x8a8fd3c4a2c4e3e90d7
            ]) (by decide +kernel))
           )
          )
         )
         (br 213
          (br 85
           (br 131
            (chk 9 4 3 2 5 19 (p512 [
  0xc3c5950165e627a921aacb7163d51318a809faa119278b063d6a7250f14b6df1724a89a8a24af544cf2afa583dd25b7a8ac35dc3f672969459296fa0e2e3b47,
  0xc4af5164a30c62d155f8b8f12daf50f76195e595eb2518694c3ca64e5455997b16189bf47ea4af70cf7ea225955f5ecf778a0b452ca3f9ef212daaf8fda29559,
  0x8722e438bd662aaa72622d696f75bd292024746b131bcbdd29c584e4e21c809ef8b49e1f53272a2a2e1ef45b7aa623aa2a2f5f54f17370cf3aa8a4b45be5a7ec,
  0x33e8a7b8c90a73f87c92eeef51e2afa5835b0d451727ad2c818f77a94ba094552d03c3989585014a4baa5341202b0e1c277725317c58730dc6f23ac725c989ea,
  0xa3e475bcad44394aa4c9467bfc7fc5e96121495868bcc5772527ad14a2e2eaa27290952808f796d247b9fb451f2aae2e3b5f1ea33dfa788fd1fa45c7f94ce51d,
  0x729865111a09d5690855a9329cbe489c949612e8717bdc3e64ab08cf4a64233d6f27aad3cef62b4b90d686a7ac321aa71ee94c96923cccf0ea7c91e2f8f92c4c,
  0xa32a4a6a98a4e52561c38a4a7a599fc989ff6f49e822be4a8b83250561eeef545cb0aaaa0c9d4f01013c389ac957155409c06de8bb3c326ee93889ad27addd2,
  0x444f922e9392d3c6dec922e7ca4b390bd89ab43fd2578a065064e7eac47991141493a2f55584ea61e4aa7272b
            ]) (by decide +kernel))
            (br 191
             (chk 8 4 2 2 5 13 (p512 [
  0x8a8c3ddea9692d808af81a3c4b60a80a06f30a0b02f7a29e220ac29ac871925c88757d59789e55efd33a21deeb4aaa2bca3829051fb3940d624f52d79dbe8f7b,
  0xbd272025170e5d6de3f50145d022379d1c4b50f6b93e45d2e43c8fa029ca1f8745d4e0f27e8b945d1da294dee284a4bdd9e415250f2529812964af1139604a57,
  0xf360c4e50f40eb31f146cf3dc82a3e6786b0ddee4b4f7808f72738750420325584a19cd758f7e87ebdd6f8c8f1524182f19c9fb0533d465
             ]) (by decide +kernel))
             (br 121
              (chk 8 4 2 2 7 14 (p512 [
  0x21a096af59380fbd498a95fb4735e2c4e547afa0ab790112ec3bd49ecc41fd87c2b1f4730f1718a829f23e50535b16c3c9e9797117b787adbe8e1eb6f57c4737,
  0x87a42a71be82f52429898f010957a8b92bcee47bf68e46493a2e539eb7724e8be1c7fdbc6b9353f545c392d12a90c051f7ad7c92a223fa024847fc38f5b78b29,
  0x25498a72fd40549252c395e87d1c5c9175bdfe53a4e1f3452c480adf4b19321af8732ca9291a2ba
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 19 (p512 [
  0xfa1e296939adae09f4b28d7521cd749c49e928f90543e4a7ee1e8e47c5b4956f7be2f2e314f928afd40c0c9a2c450e6bbdc1ba0626a371ea939ae5b7be2e6e8f,
  0x57a392e5bdef1f262a39ae8fd7e222e41935914e8ec32cc5f192bb84f2ce8e7ba1ca395a13e4a7bb5c96b3ea28c53e44f5ac9c0d74ba9887af9fe8f94b57d1f4,
  0x52f0eb790122a5ee73490fd11a5ee04ea509e461c648998618d2516d4eada396f29689c9ca3bdd3e52496a7289d1dae1ef491ee3f71b4787e2c52d0f58ca5a26,
  0x68f0f20a7b882d1d5556c9cac9fe67a8e324ad87d7f164650f44c92c14cf2268c9e25729651e261874b54e0a67a9c53ac67ea5cf78f9472e2a3dbc7b95353905,
  0x27f98b67b05e32514eb88f74147a9ef250cf7a942fda39fe938415015b4ea508c36790141467bdd2d4564a44c96c14cf7ed1c7ebfc928fe7b8c53dd0122657c1,
  0xf3e4909fb3d22257e427be2e6f390d656b1615b012267f8ff44d5a4dd42c17e8b511dafe2d13304c58035e983377c8771833721cd77a90114aad112cf4f46294,
  0x6261aeb51861fb3d8bc4c889131e2b91e2d78be5c45de2315fb472c28c9ea80d0696414afa5c8735ef65648b9af7b10125c478b8ff6bd2c404ee6ba1f478f8c,
  0xada594708727a35b0d138b98e4bd2f2e2b4b5131c5be45ab3ebe1ae874845aa2e579ae6b121c3a2b8b9bc4457d2e6b87eadeafaeef72be971eea3b5cd63c4cf3,
  0x8ebe463a270f07ba8e7721d8623e51c6b3f90f4b4de2e1eb1d45cff4ca8457a2a6b8a647c3f8af35a2747c594731d171138b875a3ae448a027aa8425cc789b16,
  0x12d131e27d1e30d097226b24c90194b148b8c58093256a5425d624489722478922bd2d55a282f1224b54a84b9ac535c97c9e9ee968aaae5223dcc5
              ]) (by decide +kernel))
             )
            )
           )
           (br 143
            (chk 7 6 3 3 5 10 (p512 [
  0xe3c54e7a8ff4bb3c538ce6192d444c3986cf18c6fa3815d8747cb9ee8f14e3b92e1fac314eb1489178084f25d9e6b8f7096b0d92828af474784b9cc5f44ccf93,
  0x10566a227ab0c8ba26c59866f11735e72ff08cb362
            ]) (by decide +kernel))
            (chk 9 5 2 2 6 18 (p512 [
  0xb98651d0528efd30b073a9bd1e3e4a30c347947256b8a70f553a635f0fe94a1b25107bbd048198fafab36f12157d4e4ba0eb7e1c2427f519fa6bc5c53c9de797,
  0xafbd49ea33028b97d54d17afa4e3d6f2670ce22f75a3e1c97c98bb91544503a3b0c9718d0722a4951118719a3ade4b8a383b3c67bdc51cf95550748c9c7c9072,
  0x59d1d9e414f92f4439d4de1bd2e2c44f5213c51558e2e1dc7f0eefda3b0c2792ea38972bf2951d226f1e27a8a3bf56f1fb3d463e43f1d467a2e45c4fa3a9c2fc,
  0xe1c67e7e4e2036f1014b94662c5ccf7f864a023260658d2140e8e3d4cdbba4e8757c1c9c9921f966818b13e47ab2467a389d2f4f97b8a744d2d49c5fbdca9a2e,
  0xe23d451ef790db0f6f2cac2d1c11c5d9e183669eb631ee4388758ef28bd7c82a2e1f2f533517a9ddc8b99e79e1cde25a7b8a725d0f6f5de262cca73cc33cf380,
  0xc5114159e29dee8fb7c4c6294e25ca786853bd4ae29c7e204c52c4495038098ab323c334f53fa9c7a9f25e99af72be97438b0bd52d5140f99b01166f7179b190,
  0xdfe504a7314b514f113064e8f27a1faa3111325fa4f60a8fa39ee3d64e7f9290df473fc27329a39fe8fbb83e52961ce4cf1e23f5868a99f473fc3f515618fd5,
  0x98a82a7a384ca2ef37fbf46ba5a988f114ed75dc92c55117a8f55158f5b55518c53c1480a6214f254c4f17ac443f4b91dcd715c4f61c6478abe8e29dee3cd413,
  0x5391724a98a9e8e3d47ac54b0a5d25af8a0a2e977f8cf0b9515eaa793bcc888a76bb0e679772bcf91dc61b5e8e30d415bdfea312998a4a19af38b9ee3cc3ba8c,
  0x96d553124a7a97f5f49c4958221ca788e1c5152d4b9ae
            ]) (by decide +kernel))
           )
          )
          (br 121
           (br 45
            (chk 6 6 3 3 4 12 (p512 [
  0x73791e32464bf4c143cee3257f3053f4394c1933f6ba2e40492bd53118247d925e87721cf94156215caf3fd168e27c2b91e68cff474fc45d3f2ba1ede51d9e9b,
  0x4493d5e8f8be4f94727cc
            ]) (by decide +kernel))
            (br 165
             (chk 9 4 2 2 6 17 (p512 [
  0x70d7519567ec5c4b946559ae156f5448fd2fc7e9dd8a0b53f46b90e5ac0ece83a42f55396341222456824b8b5504a096aab25df261e0a314b520f4153c9f2e6b,
  0x691fc2e6ca677aad4f92522ac8aaf4bf7a9053e4a36b99a22ad733563251477a9fa0b94bbd4cd4fd29086a1cd77aac68db2853c0ccf4a5151128c8ee5cbf5638,
  0x58d248bddc28e3298d1c5ab3cb096a67c1c5ad9c3ba0e1a4a2b149eae4888d35d2021dd334114a50ad5eaa7939651724f62a7eddc7321c7a8fd50cc4315ead70,
  0x4c14e5924558b410bb9a5413990e8b8a0d8d7721c6498b31b3ae49487eca6ee1fac92e51a4c562a50c5325ea5dcc963c878186095264bd716d7538405795aa2e,
  0x83f6ce9fa1c7a8ff509fc8b87ea31fe4b4b13f50ebf2ce3362e3371e96a0e97b787f0dcc7a8c4a6ce97679770d27eb14c90954554915f167300e64a1c558fd51,
  0x71dcbd14a6ba0b2d172fdcb94c25e2e25d17af8de3fd454b71e25ccd3fc92a8290a2f3d83a7e0de4793c989fc6ba7f672ef07167b19aea307e19c574fd0ebfa3,
  0xeed723298c9e8e3b0c97a9828b97758f1e3f443bfede484c7aeef54c68e61c7aa238f93893a9cf95bc629694854e9ca5a4954115edf0118a90d1e0e149629f32,
  0x2580b0e96a5246507a29877fdbc7e9074946f61dea4b4b9486624c51993d1c378fe31ed710737a0a3bc9d4e4547f3d5870f528e8296c9f2e3fc8fb78a52e4c78,
  0xf507357c8741dea0e6975c88a96af53264ea71
             ]) (by decide +kernel))
             (br 77
              (chk 9 5 3 3 5 16 (p512 [
  0x494e56672494589f28cce42ab01495ea66d062a1eb258792519b1796dbe8e59d17066d662e67d14b796f8088fd9c6f0323e47d3940ede4e51f33d21b3e1e6f8b,
  0x4a516529887e8dc51a0aa78f892d150520a4e5fb3158c3c829fa9492198890d7d31496ca3f5152037f4868229cd719a7ad25194c6ee29c7f162772bdf38719a9,
  0x2da297b14587a031f98880a2aa74959e3e45cbd498a92cd1453d6532d15e2e4ce10eb133d9a19a98ce47ad14f213a53abc8f56bf47a8cda29ae2034145d73152,
  0xd92770b164a1e4a23ea3b5d6723e9728e87c3cfc94ace454c91fa3d6bb4753a7ecf08faee8bcb6921ea5c992a747c53a0a80d34aadbe72564f9485052928fcd5,
  0x2d54acde68a5559ba325a5e5555968ab69030cd8ab2681d552dacdfc7e89d29deb67b7d1c80a8e51ecebf9770fb0db78c90ae4b8a6f58f8a2a52cd23ea3b5c35,
  0x99cdbc8fa0229d257a982988828a77a9d496c944ea0acd252f90f948592608fd4159ab11ea3e8b1af8b93363e2f51f15a289294ef52074519d5367a83a329289,
  0x4ec04f92638123c4552d4e5ae4ba2f1f272a68f53267a4e4f98a8c10c13267b0d87a9c23c87a9d1f9e8f55857
              ]) (by decide +kernel))
              (chk 8 3 2 1 5 15 (p512 [
  0xd4c990e1c578234b48ca0e957adbc56895485ea1dc3c59d0fae96a5744959d1a5152d24b311ea7ea36ca5153158c14878b54c60a2aa24c151520b2d80c9e8f8b,
  0x331588a6e1d8326b1590813d2aa2bd48f9172cf41555919c917a2bf4b7c9c94c866e4e55d5d567173151eb2d1ea5c993211ae7a8ec22672ba87aa8b598a88ab,
  0x7e41507454fd1fa8ac94ae8a715d6741d0e24af557ca4989ae4c6cec72cabb895a093d41d25a2dbe8e5318a2791d4c4f93584fd36ce1dc6f0df15518acd85072,
  0xd73991e4a8792c692474954043fceeb18f84bcf52d45458cd73c962a716260c7cae2ab3915e173174acf4b1b78fd0ee60c7cf918eb391e5e92e60dbe
              ]) (by decide +kernel))
             )
            )
           )
           (br 131
            (br 163
             (br 160
              (chk 7 3 2 1 4 13 (p512 [
  0xd2c2acbc5576f15e58d17648de2bc57c04f75e911079444f97ac04a70f77c9bd36053cf4c53dc52b496af525b3124a5aa2e468f188af5563c4fd1fa98b25634b,
  0x11d3d4f9404a295959d86968c94747aa030f2032
              ]) (by decide +kernel))
              (chk 9 4 3 2 5 17 (p512 [
  0xddef2524288a5b174d8fd40c4f5ea3d60a7f28a989ea4c53d3f6ceb54b458aa6616260fec9304bd7ac94788f188a5b17125789ea809251257aa273d3cabd574b,
  0x3d05036b3dea88c95175386f5186729c5e8fd7e3c52d0f15e94a49496d1577b1a1d5e2c4b93dc7c9726f0757ea06a719ea285e9f28f2267aa75fa275453e45e9,
  0x9898f3d59223b6557ef2325114058647511a2931404c990c3c474f161a0a262c35156a4a62e30d552e51d5688fcbcb716ab1920f167ce4c93fa0608d54dea98b,
  0xf7159d17b7898d6567bdbf482a4a07661d9511c692551850dbdfaf11ea44c7978abc92965304f57e8f55b5252db2917b3178d145a8f11fd170f53cabef721226,
  0xfb795e8eb0c92ad68a43c7ea0a26ccf415eaac9394863a1fe8b790c17a8f1a4a8b255383599e53b0c8712d4d9fc7ea42968c5a2936af8b92528c21d865850519,
  0x92decf4441dab4789fa4b6b23dd3943c7ba1c62abdeb79619052b549564789ea2caf582ce64a4b50f1d443d39b7a6e3f50f285492b72ac318b258e83a95a7e8c,
  0xde968f92f759a2c9490a5ab50c37a9e43b8f5305454b64a5aab5ee1ea4799d8f1255ea22214a97c925484f2870b1829311cdf26f87e2ca9887d4dea9b86b3dd4,
  0x86cf28a57a2230cf996c5c4797e5389d1ea90a5b292785e99c33993214b50e2532d378771fd9e17a57c951719e8bd9c9ca52bad1430e032db78a51827ade494a,
  0x2431129dea4b521649dc2532d5e99a3dc53be487b25ea17a42de43c9eac97e8b1a8b5382a1c9885e5f282af47740e8a20b2530c7740ea66f09e3dc09f797a9dd,
  0x17a4299a6713c278b963ccea70fd4b50f80a3c
              ]) (by decide +kernel))
             )
             (br 160
              (chk 7 5 3 3 5 13 (p512 [
  0x926c2c2f5464b9649777cce5ee27296a1cc5ad25a9724d8b51dc3c92eee16a9b0797ea5a5abd52743b25170d0adabd3247ac965a9cbe6022b4b12ca96c05ff4b,
  0x1590f59ca4e5d4ab948acc0527cbd4c7a8ab1717ea6290a4ea724e7eac592484fd3d5f23e4788f93f454a5b7155ac6c
              ]) (by decide +kernel))
              (br 139
               (chk 7 3 2 1 4 13 (p512 [
  0x29095e242cd4d53d3f696094b36b339514afe3d11484afc58cf96a6c809e257a2244d53a2a422235357c565017eaf6f63f4a4c04afa58789f32965d4b33e5aab,
  0x162f91f2fd18a9c8f1669fa9ec049c95fc7a2
               ]) (by decide +kernel))
               (br 165
                (chk 9 4 2 2 5 14 (p512 [
  0x4ac9b1a1d3664c48549829fa75111789fa808c550b2631c09dbc62c9d9e0d29e91af552427b49316ee4399e7782de40993d648f182a223f489a62c9afc9556a7,
  0x92f555c9457d6f58c9ec959209e58bc45abf443a26771e2a28f544ef20e76344f0f6f0bcc070f276781f8eecf40cde1e2b78fd929793f521b1b3c589924364a2,
  0x1ef67b1b3c5e8f77c8f13059e58d5540ece6f4d8b79350fd67d9e72aac4d3112d649e2829fb013325496a5ea227c85e9e3053e6721fa9e96b012724f603653e5,
  0xa4e66cd4b1d15ef87202678f159d6f434818de7f598ee479462036f57827477649f301222f70b5809935f59c5898e2f4b0acb852639f131c2e1c7888f3ba5b5f,
  0xf278089b404c9b18a2a4eab56bdc2ad7540e729a8cf3255341464a06fd9e96108db3cf49c8f5909fb3115335b3467bfc4d4d72780866c14fd0fd559373d0c998,
  0xa96aac24e90a35537a9622ac82992c52c5fb3d2c2a49655dd89446721372d7f8359572d1f3213f6623fcbd324cf2e66a4b4b0aa66b93c0464d715585c937310c,
  0x23d452bea2a6
                ]) (by decide +kernel))
                (br 85
                 (chk 9 4 2 1 5 16 (p512 [
  0x52721f339aa8acce69aa294d5164af511d33e42406723c4f5a2d248089ecc577564c77884895af13dd1da282cd01315ea8ece61f53538f72729ebd44b88ecf7b,
  0x5a94d248ea8b3d11dacce64a31c8ebdd0f06297abc9e33935dbc2be7a818f940e8a87ad458a021599c9ad8725a98b0de492d15390fd3d68b6f5dd539b94d2634,
  0xa2a93871b98e262b2d248ed1496a92a2a1c96a8abed35ee171183a99ed558512d9ea7379b78cf27b7923a9897d7ad347cd1461d0f7a9837cd256a11d7bd14a2a,
  0xb87619113e51d2738d92bdc9893192aab29a2d7caa8f76196a2def7a298793a423dd271875f0c37ba06c1a4f6f098c324af70f53f6de67d1461c845f37040e9a,
  0x5ee3dd87bbd14c39ef0f1924e5454c4f7098a2bdc35a02135aa1f270cf07c9fb1d4d56761bdc3e54e67adf559c861d6f61af3391593dede5aa4b2da696f0789e,
  0x1054d5955552507bc14fd80992494a167cc45eaeacb850d3662aa9872be4af506b29deebbc744c
                 ]) (by decide +kernel))
                 (chk 9 5 2 2 4 15 (p512 [
  0x75ee80a426714592864ce54533a1cff9b9453f55531e539255e6de0ad7a921a69df0f5f03be1dfa7b861d9525a2a42b7dfd9e61ccf24a61d9ec19397bd7ecf8b,
  0x724eab27fa6221e90ce481d36025f5ef790a79ca8a28490aa7014a49494a5e9bc90bfe638716f29e72a68aaab339949ee3e4f51f329a2c96be3dc7b9dc90afc4,
  0x452bc64c0c273799ea1a94c3ea6a72ee8790f0d749af903378c75146f7b8fec1a6e7f84e4fd1b890bc58faface54e6ec367e1cbb8889f33980b2e65ca729af72,
  0xde58611d7b90e7fd164b3716a2c51d2f24ed158627ab113d92af2c3ac84f58d9f532aaa68649ee8787a8a4c478c95792ca9ece47a885438ee37c3e924c4bca4b,
  0xb4d514de4a50ef728a9e93d3dd45ca93d5a6f22c6721e2b13dd0e7fdbc9c86f25afe1eef5bc88f242f518227a6d7ade4eecf1ee7f8cf3dd211ee671ef6319e7b,
  0x405250be48545474ee5f861a4b4919
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
            (br 165
             (br 146
              (chk 9 5 3 3 5 16 (p512 [
  0x8a2651cc77e8c778b3c80963578913f54e0fc57bc4d74646b9dc956194718a5aaa6a7679ac405421dc91514c57887aa27477e877678911fc89986fd53aad1ec9,
  0x852d25b6d2231328e9cd15e22759f35c80aacac94735cea566023dd0135d568f62be435c872544f96280a3e9b7887ea526ba7478c0435cfd31e02872029f20a8,
  0xa3aaa2449f36932fd4d8d70756bbdc7f142a355888a3cbf2cca31ae47a529925a8a8a57aa8a898a323cfd4558612233a3ca29eb8f1dcde23d3e9b1ee51aad822,
  0x22e1dcd61e2c1466263054afd1aef555a8c6b86712a8f35e2a23dee4a4f723d320844cd952d7e8c70cef728c6bc5423e2a7bb0c3dd1e5188f8a9bc3dd1547a7c,
  0x51108735dea86c546090e6390d18636b04998b89982bf42b54e8aa0267880b0d4166bc40edfa525111868295ecd78ac536564ad1aea2a2688a1a30c61b3d82f1,
  0xc4062e3f48fc051922e45de27ec143c515629eb11618c63f430cb53154e8f4b461a3e07ec36098af16786794544cfd6691160bc4599ae9d1e27ec356219e8bb3,
  0x3fb34948f7acb04a982831d7b014a4f18aa6c414fd61c4c1675099d8619b5330cb3a7d3644cb555c659e2b4618c389bc49b20a618acd1cf75e861ab5e2f588a3,
  0x1618892035313aa9a1c7ba029f0d631e3ec34d8c53c5190c354dea89ab296b0430d2d60bf44896aa95587ea3f471864e5018a87ab04a982a9c28e6b618beab0,
  0xf544c1e2c126542122c153b0cbf19a78abc6687f524b147de263a5a186f588a6c33453b051f1af
              ]) (by decide +kernel))
              (br 156
               (chk 9 5 3 3 5 16 (p512 [
  0x88ae5d4744e2ecabe56aa32328f96744d011fb195e8438fd3c5564dc4c7ec659259dfe3d5f2444ff2b296855bfdea3fd1178c7c66a421576f8ac647abe54741,
  0xc588b0c1f4c5335ea30e32cf19a62bf478972404fd1eb0532b116188fb34fd8ba6d4e2e4479726b1fa405113f4d6c530488a0a35cd62599e21cd7559675ebd48,
  0x404a4a7a57d4c3b4db349aa0a4159ac10d75170a3f626678cd3f50135b14a4a022f626405114b41e3773fd271e51c9b57be62e45c405213c59a629827a833bd4,
  0x1f913202772bcf9a38c71f3471314d8d78b15f67b78d731c7e98a809dc89a2a829aea294744d6fcae3f2e31cd78f9015249ac6480a3eb9172808fd9e90147e32,
  0x87ec547ac44ff1eac914729d9e29d92414c5325823f4c91158098262992c329c61b3e226b0ad7a97a609924d4bd0dc64e1c629d45f7eaac2ae2acabe56a8f18e,
  0x2862e1e0278898bc60a7f8ab1449b4d592655f2fd13a0cea2bd480c654218262a054e09f6795b6728f954d86497b67122a497aa117cf955901324c54563f1161,
  0xf96a22a90bd4f9172f14c8afa26b3b0c7aa027cad5826b11130519679131fa88b243f68f0535d565e50317253855c15e27f172c728a78992668219fc9155ab46,
  0x12944c59d867f9924a51f78de4a48a78aa3e29de206f5393ea3c14ff56e1c7a8a73
               ]) (by decide +kernel))
               (br 81
                (chk 8 4 2 2 5 14 (p512 [
  0x5b1433cc32adeb1522e6194733d57270ee2accf93cb6023d4f11e31751c60b3c1dca644e2e7ab16404f522681a08775aaad5a23ec349ccbc4d8b0ec89ab53f11,
  0x6c63aac47eb31780bf4629136787e98e90c4caf49d564d8871dc9721a5091f13a33d1d72f11faf928253bd43f586679ea57b1522132aacc4619774d956f51ea3,
  0x290ee4b92d2862eb1919aaaad5a1d4245f27763c27acd3c6322b2cd19ac394a631f1f29fa5298a3ea11598bcb68e10c67cb43f12f1f4f88fa9c9710e4b91f53a,
  0x4b58b01115465134357a20b1396bc47f88ab0e0233d011ff151af2d4d8b530d5635e82f50ee438cf5395d5dd7945cb2c84f9aa87725aa0bc48aa7b2121a669e3,
  0xd23691f
                ]) (by decide +kernel))
                (chk 9 5 3 3 7 17 (p512 [
  0x451519c3d4c93e68f014d85f284325013c58e2b8ce9b56b0c51c6e0f8968c3b7b3e5318e2644c911f262ad64e33d67112818cf7bcc4679ee4c96b134da7e228f,
  0x3c3f4f91fa96d8ede3f4ce1e57d27a86bc464c14f9488a71597ea5a8a9157cd1d1f49e022ce871dd271f2591e27ca44165e23bb3e5aa4e96b255647c78a3e4ea,
  0x1eb0116451d6aad4691f3dcaea82b518a3c49244cea50a645a942a72028f9ee539a5920eab52b57a12d80a2aaaa26b5202997caac264b52e95d167ae95cd64db,
  0x9194b4bd226a1559194d9ff411324fd314a53632555558f7969354650d0d655932bd4b542f97e8a52f4c51e25a9faa719220af5274753256a325329b0755395d,
  0xa9dc96bdc89a32c91ef0525d5659d777fa64aa8998fa2627ec347e3244c8fd8c6733c6321d92324c38291358c9f8dc43a268ca3ec91133ac14a155a9c4050d61,
  0x88cec727a9a8c5092c127ca1406624c46399e55a02c327a4f5475295e32b51ea98a2615d864651330d92324c38285cd1ca518ac9414528876488782a6c973583,
  0x667a2647ccf4a501618f54c9b41dd864154e7f5592d2a6186c92ae62b2bd56a1fe86b26821369498a4660227f6fbba1c182770dd36559193151364d1c829927,
  0xb51297aa5a4c58fb3b0c4f5e29f4dc44326f215cc919e94a028fa1ac336851d4ac329cfe44c63c6531115465ea4551980a063261a2e48cab60ac34d98741426a,
  0x3d4ff325210b5ae9872d20a7fbc432602898b92060a44d451fde26b0b12bc9695ea1438405054c90a8ab0c575389933c574b8c333c4cbe57e18e
                ]) (by decide +kernel))
               )
              )
             )
             (br 77
              (br 197
               (br 81
                (chk 9 4 2 1 5 18 (p512 [
  0x26697d808ff30c60b3c14ea3d249982a3e8eb3425305afacef10f55558f809013de62f99c8cf1628e99e8aa9c3c6bef70a782a2b470eec79472458278be64a6f,
  0xf5444b63b87758a9e0a5bdfe870f77898e1fca9a8f01245824059a24451e0248b04cd92887202a9bc451c4b43922c1335323d45b21c86a523d50e4bb354ecf1e,
  0x75a394e7b90fc790f434ee54d470f77ab5c9fa8e7ec3c1fac163e8ea9c04988ce788ea37182789525896aa7888b93051116aa6c9461cfc3aa0221e7baf70f470,
  0x93994bd46089cd7e528abe60a07f0f4b4fd11d16df28fd1c8a98fa3dbe024dc4a67292d7c7bd9caf94daca82bfaeab3dbde223e7a8f93f8cea74dd9ac321e21f,
  0xa3216c7bc642fc55f23dd151ee4e572f58e8f50f53f5ee8f8f53e62abd1f27a902204c75e87cc55729922a7aca6224643b9ae5eca431dff15869151724c5198f,
  0x1ae7e
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 14 (p512 [
  0xdc7a97b478286f334c17cad5ee24b151864f95701115274c36695c638ee19d9b1f13e445876a4cd15580b535f43a3f6f1fc21c6fae892c14f9066b5a3bde1e8f,
  0x9a9d13e172c3495157e87980842bf59a51cc782b3d0e0cda393ecf23a66a62f92d263c14b29f282a7e5ec6f51437a3aa2be4fd5e84f859d1cb6c7b3d9b251ea5,
  0xde0ea9cc04cf4f9154047725c4b98f1f1f22ae5a7e93f4718e8a92ecf828ab1ae82c0c30dfa35c237c9923e59a18f4782c048a8c31d4a58899222a32d1e0a30d,
  0xb7bc47b91f0f252d7de22c4c91eea9bc50e2e4928f18baf4de2ce50bd480b2424a24726f7afacef1618416f6c3acf1f5bdff7f23a0f98aa5a57a3897678c33e4,
  0x8aea5b014392940642c920a21e7aa5b01039c96525cc158229c9f1bd5acd23e1ee50a3ead0d68f9eec1af8a6aa70547d153fece2bef78893156431d0361a8b37,
  0x4951123a949112b572c32ceb7bfc416be9ba5aa39374f96f7f
                ]) (by decide +kernel))
               )
               (br 103
                (chk 7 3 1 1 5 14 (p512 [
  0x399b8f0fd4631ca3a6f8f27a9ba267747b0c59cf19c96fa3a7e47c4ece4829398fb0546a72ce12e96a3f7f07ea049d4159b470f13f57a434fd1b84b4bcdd4717,
  0x4552132451ece3aa42fd0ff5b6323fe3a89ce47b98e5191da3c443f90e3df1e2b87e214f51bcc113c873343798e4
                ]) (by decide +kernel))
                (chk 9 7 4 4 5 18 (p512 [
  0x787f35d868f9f8670fd4054e3f23c8b9177ba02a39dc7ba8e57e2f8f3fc09d48a03538b8ffb384799c77a391f539bca396f19b473a91551c78bdcff6ba1d477f,
  0xcf48761c568f6f28a7e9452e5f2f74786195c6f1a782c7c55bdc7c9eb470ab6ba1ea3a1c7c8a76187e3c50f6f202c38f97b878bdd532de4947543deef93250e3,
  0x759ea6347b7844962609ef4722aa39ef6f438bd304f937ae47aa727eaceb7bfcce59c648fd3e46f3586f0ea4cb0d9a4391123a4f5f315a2d1c40d2d10e668aa,
  0x98256d15ee2f4829bc37a7e3e35c977f8b14b44f51f88a0b151f23cbdc21c9e4c5ee57bf47c87f618af53899438877bdbe8e1bcb39422b59254cbf7c83bd1dfa,
  0x72626f7ea8c5898f05b3856bd44f93ac91114748ec567a3259ac310e445ee6687527c9d7e8f721d111129f324b657be747472023c5457a95e4945b27a98d8498,
  0x1a3dea0f78899a4f5f28f0eaa37e8335470508fa28669f192ab8f925454cd0bd438c34c53ef509d438f56485293e37c55f23e46f7b91940d868f0a7438de5788,
  0x3e6f45c789f287518bb93ef53c45153eb390f9fbe51ef722e4859211d2e4cd4791d4e4c1334b71519ac9c85f229b5d49498bdc0bd182d7c8adaaa8c33d3de2a8,
  0x972aa9cddc25c5ebe1dc4b21c8f9f8c745ea76f22637aa64f98731d175bc7ad9c8f95eb151a9c889494454d9498e444f99b81f31392d7d772c76729a47d3f59c,
  0xceea323cde45479559672028f54d3f1f0a3339924788aa3e447268ba06674f95651455532a2a3a78a073d16367619251ea8089f78a073d11f4568b8311facb1c,
  0x454a31fe3395f6706f518d722a871bd1e45501206948f98aa3caf5f2c621cff8aa5221d6751cfc4783f52e45
                ]) (by decide +kernel))
               )
              )
              (br 197
               (chk 9 6 3 3 5 17 (p512 [
  0xc5012838f4490544cd71fb4718f35bdcef9709ca02c13dcd6679277894149e8f191b9470f7afa8f250ea3d4c517244d8a7517cb0b2ea0be67218af7929acdea3,
  0x519f257886b98c7f11f526c26b80d1f0e63d5f30e9fc4c50b3d831393c5fa548c13c6034704c9ad8a2547c929889fac544983105a3abe92bc4fd3be14809f23,
  0x3f95f4fd213b8415139c9fac53c48fadeb9ae87ab5c7e9f2775aa643f6de404fd9faa74120231d137e99e35887c4dee2735f78c948faca908b0d758223ac333d,
  0x9ae6e6390e3f4b795f63c753588e9bbdc7b8264fdaf290b63c4c11adfb473b8771ae59dee4dd5f3b9ad1323e7ccfc7b90e4751329b1f33dea7c87b9ae02b5137,
  0x55f888b344dee2cc5abf489c947ba0a7c8b3888af2f5faf516797448c5226f73b87a8c5a0a52c944451e2248c144a8be93c055b0f13f358bda7e6b7b851e427b,
  0x5d1e262d48093ef9060cc64eb7a4a11a929ac5ba3c14609fa4fd4ec9438f114e5aa7e9b8b53164a6b2b5aef708fa5513315927c93913953d1d1f3160a28e8fc1,
  0xd77c9935980893a06a714e35e2a2d4ff35e033f1611bd8a3f62a80d1e0a870c93e55d4fd4e10a3d4f935c456a15a5b1f278c9424e94bd59e789921677ab3cc93,
  0x776b96714f272bc5395f7f24e9f14ed7a99274b493a2ab50b53ad14928eefd22a62a02afa3c14898fd2c221c44f93fd8a51c9fb5e2a3f481a2a1871540d7a5a4,
  0x3b95fbf9ae22a2da9c5c94219f395054e98bf4d7a3e1c45555a296a7cc9c649137898a3c4bd315fa192cf12f010be4316d5a951867f8fdbbade59cbbc056fbf9,
  0x88c7d153e4ff33c514912d41dd0afda39f21f35d57eef6f06d8f93faf91f57d2e
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 16 (p512 [
  0x8b0c61d6761b3c3dd0e538def916a92823a7e9adee4ad043f67b2564851ca79ebf58658d9e29c495aef7404af7ca3c62a026b9f235c8ea8afd1eef929a8e7f7f,
  0xfccf3dcf90a2c151d33de218a8ba1c77b7d1c8ea4a45cd796a720797eb0c82b5e8e0977ea4af1304f9af9ad462d5252c23c4c192a8b05182233474344394ef77,
  0xbc5213ca92afa38cf0a6206a71dcd614c774ab0cf721ea989cc4519a3b5c314d7a3a3e3e52a1ae6292b4729abcff111a3ac62c71129cff434d651d0f59a1d1e3,
  0x25a98d8492a2f457b92d4e47fd9c7be4d9e4b4f71e22c46f7ed143993111d553bdbc8c88a82885305e23f47898a79b7a1c90a72d7105514877e8b947c5150a4c,
  0x368d4e6b14e29c9eb34387a9e27ed044ddaf1d1fa9f2ce3d5a343d0e4fd2d6bb24cf09f9b892cfd536bbe5ee8f202879254e6922f4a2ac52d20264a550f8f92d,
  0x39669b8ff4bbf44e47529ca6ad4a8b551c9b9dc971f2a39373b9372399e1bd2e53518a7444ff1eb6f08c86a1eaf2227fa1a53e8d371ae324d7434ff4558a3250,
  0x744b97ec60f515ece2794d861e2c5579474ddae15e61c44fd17ca39412652564a3ac516758d86a72229bb5c495ae7ebe4d62847cb14f121e869f278b24678c35,
  0x1dc977bcdd8a2e45cbc457be4c51fa2e5ea504c5789f33925a5e9ea78c952a3d4f915e3fc5cf71867f8ff8f9dd422bc62cdd1f23f3915e3b9e3256b9ac4b9674,
  0x1eef53f4d79ba1c7f84ba94ff8f9726f1ea26eff1fed70ff629ea6babe3e7715e3f457e227ebd4889fec19b8a516af53f63e2bc8092e25c777e8f53e4fd9098f,
  0x62c7ca39ae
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

set_option maxHeartbeats 0 in
private theorem sub_13 : ClosedState 218 (0x2000000000000000000080000800200000000000000000000000000, 0x22820000007ff500000000000000000000000000) :=
  (br 141
   (br 73
    (br 120
     (chk 7 4 3 2 4 11 (p512 [
  0x30129a504a097aff47498931a0d66a7152b2525464c65221b492828692a9caf6023e531263014aeaf2712e83a929894967955315395e955504c1abebf4c62b37,
  0x1254ac95a4b3919a4258b4118d5c5ff4926a4d58a648f966cc49299a849417fab45d495a0f5710b499891d4c495d6466bfc4ba0ebda08bd4967
     ]) (by decide +kernel))
     (br 138
      (chk 8 3 2 2 4 15 (p512 [
  0x1272a4cad5380939272b9d3d2d2027ebfc4e6563f4b928d2aa2af59b5f1617c98315e4392dc1b157e9e8b1264a513526e9296b3cbe8a3514fdb5af4a2d7d9b37,
  0x4298a659a2f4c5264cf125a0a8af90cd95ae5fa1f4fb555452e6555737c9734f5fac51f2659fe138ff34941a2b349ca7a404cda0939b4e3d634f12b3fe524e53,
  0x43a557a5065acd12a1329532d455f92b4e4a49fe5ed0555272659414e50e2657ef962a7a51498a9484a7c7c97aa2a024fb2c6797a5561294a8c9494aad0f9a09,
  0x424a54743c9465d9fb5927251a825d8f921cbd809297e8bb4ac84c04fdbab153d1013f4fba492b1295894b557ca822c49cbe4fd425fe33eb51f345196
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 19 (p512 [
  0x1a4fcf54a475f2958485054f43cbdabaa73132298c9c49df267ce4b997b371e651aaeaf2622b722322a7ba9274c45eb3f1a970c92f493aaecf8093184cf61acd,
  0xf43fe7a4052910c80a7af32f69afd2aaa794f9b8b51bcb926ca78e94f29226cb9a2d5573949faf9588fd4d5312aa30f3767a630119e9b96264cf426a64cf6621,
  0x254a7a6ecf32c9f51c0662324a0bf494be47c99e9b1313ccf980cdc27b016492d6794a7c887abe64c0663579089ea3aa49f6f32921f5123ed2e214ad64d34ff2,
  0xf1d4a59e7997b0128229caab3e027cb252e3ec50ca4cf18af9529535ad0f2e34f21ea7c745c93e5e8bd6594504ead664a7ccfa2d5ccb2f50a15f19ec942d5d2a,
  0xef91fac99485ac35255767abd28227a9cbeca2a860210a5eb0e4a5454e4aba7a9c97a853f6aa9bc059e17b3754d5749ccbce541155679015eca5f218af90ab8d,
  0x7dd72e4df0633d2a306aaac4bf1529ca1a49d7e4d1494e50d58aedf221d92425391322954da0a8afd057d150949eea3f4ff2bd2726293ac4b9a8c7ea5b41aba9,
  0x9438fd4f5722acc52b4b557c1c2be8a2be4a1c61a8910d3a883b149d2b4852856223ac52b6422bcb943a5e02214cb15e43aa49d197217cb244dd3924a1e20e6,
  0x4528b2558892ac5214399343cb4b0e29b41234ad3a8c587c249689b878eab4909678cf4bd167a214cb27c4f6126d1494467a55e42cf1fa569573e856c75314d9,
  0xc766251509434fd4b8c8ab3454e4fd8388ea6e88a443587d9ba8caba559e4c529252a92ecaca9b253f643011625060ea699e54d0f5c8f333d333d14fa49794d5,
  0xb92c4a6bcca725acf125ba8fd42493a649395ea7aba9e41cfd90be493a6e5d89f4e8b1548accdd29506ba9c8f34245fc9454
      ]) (by decide +kernel))
     )
    )
    (br 171
     (br 158
      (chk 8 3 2 2 5 13 (p512 [
  0x8a89649d5fe5b4b6929325fe7516284c3e9e32ac9928a9ca5590d1a5b294aeeec92565cb068a41c28a62ddd0f948a5a0a1459a0eaf10a33d2a60d3458b2d9afd,
  0x1d42996b5199254bd66a1b550b366a1a98d1459a1aa2abc475fe57a8a66c9593014442c55a32e1a1cd8219267ddd8a25295b24c5878a093fa325a94a9a162ad1,
  0x434ad52d492f458953314b327d82b6dbc1a853358c161d8a52d9f83254aa992a7141989667f99e1feb1252a6b3cbdaa88ea14cb166989
      ]) (by decide +kernel))
      (chk 9 5 3 2 5 16 (p512 [
  0xc8b133c993784dad4c5648bcd14a0e3c66b2502494aead43268acd7f8ff33cc956a1493a4a4953e79887d3d415552598af4928f93ccff348f91fcb1a2abd2b01,
  0xc9444f30d09b262cd648cb214af15a66bfd622627cb26b23c5321bcc95f57b25a09755752527c6499f4d1f2648c994b0745193411fe5c9fab118a7ea643e53e4,
  0x6959b86d3e620c95569f310acad70d33d257caa6bb89497f6b47577aad164e53d31175a685698ac967c59c9d6279866ad4c5988c51d4b55557b1d1e6baa8afd0,
  0x5115fc34aa95d4858a5d4c55e8c586a1e192cd5652192d342d6d63e4cd5f87ccacbf4461e306b127ebf4523a3ccf9324cb6698d5a9253e61eb48b1335495e8c9,
  0xcc1d6264d248388528441dfebbb159e4e99355102284f9a5890dac7c9834b58a1e5dd1d64d3c33cf93cd9a54caf928c9848893e61f2ba295d48442b3b5f5a456,
  0xd6d2fd64898b24f928d5952d56304c51314d4fd789f2a5a147fa628e9f2a1678b133d69166c128a12345306aa958ff57be57b2518a2d4c57e8d095f4b19f6d07,
  0xe462bc69219b55342c514b7c9e34995d3ca79556455f17a42a950966992888a1324cd0cd46cd5e3312828e863305f260d6b5a53123a60be5621feaf29ca0a6a4,
  0x71457ea3aa1282c57cd243e5594754228acd4d6aa514335f35514b7e90966a8572605351766594eaf62cac2828ed252b4d5fb6119a96955a0ab25342ee96c8b,
  0x10914284d15411355154220f455c95343cf366d41448ad284c5658731426369aff49de2554aadcd
      ]) (by decide +kernel))
     )
     (br 103
      (br 155
       (chk 8 4 2 2 4 14 (p512 [
  0xf911b8a3a9b5df065c51d3f4cd9ac5458828e024b5ea5a565352b29aaf4fd4b5111117ea02c94d84b19a7ea1433602bd4b69f3d1314fa3a2f59a7e8bd4467aa5,
  0xaf0617e9f2cc8139af452d315cc4462aaa428569924092d7a1322e8ad64c7481435424c622970b5b353140a22202bd2b4c5102404fda2a9eb90bdb5b36961f24,
  0x192c1c7492ce478936335422b30d534fd40842a629b64d244f9394d83fade1fd2a9b0fea3258519
       ]) (by decide +kernel))
       (chk 9 3 2 2 5 17 (p512 [
  0x11f62977354dfa8a95d555537cd24a4ab27e969a2c1e521ff299ecb47e9f24a5017fa1293840672aca6b154a6920b58ac25019587fa8afd9e81fc25014f53f11,
  0xa8acd3c56da54b146b4cd44d53178939808a5bfdf2bd1f23e546808fb102f95568a90d2652a112a27d46566f62d49517e993348523a49696a37c87eb147cd556,
  0x40546cd4d4305f26685b2ecb329ea75a9e2b49313fd25103394d547491665697e18b013e4424cecd518cd2953e15c4c532519f2609fd3628a9aa574d2752ebd8,
  0x17284a624c55352d5530280a5298be4fe3e5154f501109a59e2c12b52e9b95af4606624c45d3261a9284298b4917586dce9ea591d4c5392aaa5e5d83a28c510d,
  0xa252cd7ce06621fef14266a17635a4460d14cbae656a962e6c7c0509a79a35cc6f4ba8c3291256a7a2ccbf3989d4ba7e4e2b4569769f2fcb587f09664a14d697,
  0x1949dc6688e95566c048eaaa53dfa84d1652565011fe12acd7c8a3a7d5428c915159a3e58a92d2caca52f19c878d65455a5913fc245457d97db4d3c28d155159,
  0x1be424acd3fcc53ee5227e6afd14d4d62a262cd45535949faf10cd29b39484b4cc69e28b311d4854d9397f860c056952e7a155a5b34ad0fba7912c50cd929faf,
  0x252a68ff52d8a15a4d96acd315930114f66b06a585cac62a5547f24652404c55
       ]) (by decide +kernel))
      )
      (br 83
       (chk 8 3 2 2 4 14 (p512 [
  0x62029494f7e8cd4cb25150f926496f31fa41c992c4f33e6521e6f98aa950eaf18264927a5931af9fa4aca59fac51394ad75a9be62a292fd456521773abf67b11,
  0x3a6bc04f964d245294b12c3f6484c93d2029ed3d53838f37c87eb349a98b3d4852ec914f7e881325f2325e6b103f477411fb496047ecf5925254118b297ca94c,
  0x24334fd64ca4f91f29494b151927cc942d4c57c993391e735142528acc54c12b252bf58a147595d48513e0f24f90acd37903011e65199a53d63297c941474a2a,
  0x3
       ]) (by decide +kernel))
       (br 193
        (chk 9 4 3 2 4 17 (p512 [
  0xaca292ec99fd7b154fcdc2fd732ee2a948a35152db087cc552dae89aaf6d2212cd9e8f927d5d1f3612b2b0c053d13d60b261a17aa0bccf12e6a2c04a0cf64b27,
  0x972be0262b24335625190e1faa326d4a22460c052ef32024052e639e9493cc7d8e62bd36571e62127eb047ea94ae2c4ff3d196315732e28eb2cae3f8f10e6a55,
  0x3f62244692f30b9a851143883a1d5e084d7dfb45254c54752ec90af649e65f9362bcf33e4d6992d29887e25cae35c9b0c52e55e5f9154b9ad0ebd809010977e8,
  0x789011834564929404c97cc943e6aaafab2b08469f25abfe2a3fe7b2d2e6c99f21ff2d4d53d27b0122b09b7915af90126a4067b7362eee9f1ae5694917511304,
  0xa5219ab4c267ab0d04a0a6a9e88acd60e6bd07c99154d569b7e2480a6a5bd711fa80a42b1129cba6a1fee75d26ad4da67b7718d5c4f32f68aaabe4808b6c057a,
  0x1694544f59a7eaaa3c48735d7a5253d51593351358393db4c845e
        ]) (by decide +kernel))
        (br 203
         (chk 9 6 3 3 5 16 (p512 [
  0xe64450ec984a8afd0d612d9228d2d1dcbf79b366e494aea92889fcbb12a495fe648b35d97328cff32612cd314a28809f7452834f9494596a4a325257fbf6a73d,
  0xd20fe852f4afb5d1527648af0c0a22354e6ee3f6e64e6df092125359b6d798b4d047ea025b68377101be92dbbe4d7f2523f6d28edae9e2e4af1671d494292c11,
  0x17701a4a5a0ff4994d3c21df245577277985360221af9406727ec25254b529272a0a5a4b4f93c47eb3509949394a6034fb7d2c425295059a2b501334bd434c52,
  0x9f6a2b24aac242e69296a121bcaf314b34b59212da7a8afd3c4f91016b9726f5e9011f264a02b91e280abd567f949012569494d4a45252b7cc54fe5dc244ad41,
  0x7789ae7eaad7a26c57aac3b85355af455b244e622a4845672754ac86b261221349a79396b9fe024ad5518a5caab4f49c7ca2278a4e09e93be4f1378fd55af459,
  0x353c53d73649f3211e76f80cdc96a4e55962aa9735356924a96d7e563148493666ac6722564acf95c9fa6b9fcbf0962d55e3e6726b93935cfe8707f959764252,
  0x5e1fefd13a79a6ca9a8cd729cfb348a97680880a8a62af4ffc88bd0967eb2692dd59107f98c045af2329a796b54d152ed0193afc658f1a487fd26032133e5f97,
  0x3cb597663c51c556ba787fad6c7ac495ad62bf4f63d631510126d5ea98eebbc8851d052b087a4a8293be4fd0928b398a1ea6a796b3fcf3325770114f3f5462b9,
  0x1394c4bb0bb5245a57a519fb1558d
         ]) (by decide +kernel))
         (br 93
          (br 175
           (chk 8 3 2 2 4 14 (p512 [
  0xce9e958fc3c96266abe2a9f2563fcc91937930296c546497b2966865b25113fc8894a26e2aaf588c919aa5c55014a86f0df0127d295fd4c9c935496524c6a76f,
  0x3d56516623f45e890ca539a4d3ca5cae0252496d3c508952c5564b54af93cc839494b69e1faab95af62a970cd9c98b5ae564ac65c94fd29298b26f28894b4ac3,
  0x32e4aa6ce455ad72b091959fa256cb92de462d2ba5a9e4d87e8deab0952c556bd444ee1666f5fca47994b53c79a6d5e37c5418c5e9f278d269e29e639594b5
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 17 (p512 [
  0x4857a5acd314cb29288ac480a567ac94f89497a9e9dc264fd29f295bd3d578c53b9ad560cd404c619d369f35ca5a7a22af14d8fc4267a80eac4267a93abdff53,
  0xfa0fd1fac53d3f9964f4eebd25ac929e194ad0a566d3c5e9929b658bd3ba4e97378f10d2cd254788f25ad756687ea94cb4b52b1509652cf425b14a799692a4e8,
  0x203394a6ee64d5e4dbcc4ad298aa7a3c65a4f6feabc7d3c3155e658a5a5c7f8a85cabd0119b275894f25a95a5c6714262966166a6bf67aaf32d9232c3b90ab11,
  0xbcc2852e66b243398b4bbfc29a9f3259a18a9f5f8cb306b2252acd2c86c3d62f926278a82a5c1e022d49ea5a52d2e5f8864b2fe9e8f1969966314a2cd773fbfc,
  0x8a4caca2ade5ad5d1e6bf4856fa487c9e6c12f4c996ca4b892dbb92953726484ffb5cf5fa31b555756d15d9298b490bd95a622fe5b157884b9bcab1316289637,
  0xc4253d8087e99a7dcf6520f33fdfb3d9a93d3365a41e4a0feff6bdbc5e90f486922c4a519aaed245e99b2d2fe968b5d268a1564add559b48a15349d32d6b157c,
  0x84de2c39cae222d47cca53d96ddc2647335c3998e561a37f9363fdaf615770f8f11522a972acb380992445252225ac55297c82f59a5558b012d2f9bb877b5c9,
  0x113f8c5b26636ad3e0ab9cd14fd6ad2eff212949fe27cfb41c83dae9265a6c558fd3fcab5e996d7064abc77318b4c1c3e55e4f4fd55cac40495b2cf32f67b55c,
  0x952ccc6a7c9496dacac39f09ca6b496ad
           ]) (by decide +kernel))
          )
          (br 183
           (br 165
            (chk 8 4 2 1 4 15 (p512 [
  0x99f27f15996d25011fa66c96534f2522e729335357e84db2511524a4b34a4ac2336725566ab520e80a45698491133501b69014b4669fb292536b1facedc69f3d,
  0x266e17392d6509a08a320f55585ff011e23f4cb604f9a4a02524f1406b284ca45c861692658bed66e6b55a5f24ddfa1af2d495e2454aca9339496022f4cb1927,
  0x3fc7fa121fe66ac4cef92d2acaaa96a4a3f6c2f31faad149292ff495371fdf25a6129f0b184b5c2244fcd5fe5ebc45e8f3a6a227c866c95494449ca2a64c
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 16 (p512 [
  0x159a3f47c90a5499b0179dcc8483f67aab80a2a66e4f3f371e63045693250b24f34446694941cd64eaf6b227e2a07721d04fb09290d2db998123b259cdd6a75f,
  0xb5accad20e9d57a92888cb52511588acaaa88c254f62b248497a66a922c25ee3d692d2a7b06e625cc53ec9fc9bce7a10184a3ac918acd16917a78d64f980a2a3,
  0x529493058a2e2c93050192a5afd9ed3c28d5e5098227c669c4ad26487a85925a5e64c62225c5892e4444b2b9469f29244525b5afa8718aab5e8809014fb34aa8,
  0x98d2faac9930d3f69301ba8f91fa7cca4789f24b509798494fdac8ff73808632be534122a2f287475292d315a4a5b31cf94132c6b4c464996578ff3269301149,
  0x998b25833d1f293a4a182b48fe65be67298862bc531948cd49c7c9965ece52980878c541f279e362b4117a789f331a494d1494c71abd3e4cd3f4938a316b599c,
  0xc4acaf4cb92c04669622e6b164ca682456639f25a424216024c883c052abd3f59a0cdaa92a92c048ea4a9cac4444cb80cc487a5a92b159240449602969398490,
  0x91557ca22a4a9a47652564fb8a851af4a4a734d24aa48aef922a9498b8505e9fee6ad11592a528ec1e8218a8ad250d4965b751f2325593ee5222493a4aad2aa2,
  0x3c4f94043e62a92dfc8497a9499223af992dcc494fd4c57a2f52719b2517b1180d04849fa7c91549e023c5012c6534
            ]) (by decide +kernel))
           )
           (chk 8 4 2 2 4 15 (p512 [
  0x97cd2c7ea3a3f4ab1fa96bc47eb06529e907112acaeea7bf4839622bd114ecf4a595d505315e8d74c6924ae23016492524a9ec05fe5252b53c4769288c05f353,
  0xf0c588a5a1928d5049ea4a5eac6520d2c90bd7e98a1dca14e4856b9727fb04629922f5727fa5c2e5927fc1e022730d49425b4f7fa13297889cabd2525692a5b2,
  0x7917e85292f1b5c0478a024a5424a442aba62c0494bc6923f53d9699308ec04fdacca4aecf57a4a4aca53494b5f23ed730c994a024b93d4f98c92a529eaadff4,
  0xd71e76b2821933dac93d24a9ece5
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 137
    (br 143
     (chk 7 3 2 2 5 12 (p512 [
  0xfa304963f28eef7b051b0f3f4b4d84b5fb4b28d575712128a62982b0bf425bc4aba587f5cd85bf8bb2ea1374bb9aff4dab8b3abe618fd1fa82b34f135d2f2747,
  0xf18c182c37e9e20b1504c39c9aecd358c32decd3c53625a9ca5cd73c556a3095648fd0de98a97612b464860e2d4d7eb0d7620a17d7a05f4fb0511c1898a7cff1,
  0x3c5675355
     ]) (by decide +kernel))
     (br 171
      (br 163
       (chk 9 5 2 2 4 16 (p512 [
  0xe955314a17eaac0c63f60a9a29e0f2b0a1295fa59a6d9260c1de4aab52c2d4c52260e60bf5fe12b83bf57a314c1554273075364a8ebc4b4c242c69ab4c9e0aad,
  0x9682179c597b073e42be4a9eb145e53d839f22e4f7508578d489629e42edf283d2672fd19a4f427d439360909a685d95e5fa847899a7d116c58385a5fa59a2c8,
  0x6f13653916c35c89f224bcaab610bba6aaab94e88958484c1d560f942c64b9554315f2609e507a294b4ad2119a909ac90a56c518241d6b559e86296aa48ff7cc,
  0x15ec53c8bba4862b045198a88cc6120c9444c6b1314bb1bc57946ab0c1334ab3c54e28cc15c8af629e64f052320c65b1acf2292c9c458a5d84496aa72bc7897a,
  0x9b9d34a49926193e9d1835d78c94214a360a428398b52d2b3dc92a623c860962429e60e51d15e227260ca612cd2429c8a378c744e54192a3a988b9172aaac531,
  0x17b074e42bcbd8390279304a0d24628c57ba4e2d4bd518bb7fa5228c4854b83a925f92
       ]) (by decide +kernel))
       (chk 8 3 2 2 4 16 (p512 [
  0x6d3e45976677bcac4365aa290daa866dacbb9ca222ed4919256a1a669054acab4896a8517651af4182f98299a424f9959773916b7c966a690528d5666c967b27,
  0xbd3c29d82568a699a5686f9cc1e4a8ea123155915e57d057c96a66a9caaa8afd1fad5cb67a122fd1365c9f43e4f13053e53b1531142584f14f9761fd7a3f14a1,
  0x762845acb5a74a752d367c8516f6315f27fb0c569bd7614f2524b4b2ed56f14343e51660ca7378913c557099488b28a7e9f25e4eec34b46187c6f1793b946ab7,
  0x6eea29f292bc44355a3058a88c26de324f153ca426d396691112252be44f58ab498339928fd2d4531678ca4b4d96bdc84905968ff484a5cb5fa24aa0a7290bf5,
  0x7fc85410ff5350d7eaaa9caecb5a5b6f10a90a12a7145495e2869212fdf20cd7fa4af15d852
       ]) (by decide +kernel))
      )
      (br 149
       (chk 7 3 2 2 4 14 (p512 [
  0x286b9389f5d8535cdee4333efe3dc16b4d2b6225ec9c7ed143164e5edff262be96644b919f6183d1c25aab51efe4e6d74f13d7e9092f53d526965854b65e5b5f,
  0xa718c669fa96c1cf71692d6221e3112f5821e31156857957272c345c386761ca
       ]) (by decide +kernel))
       (br 147
        (chk 7 3 2 2 5 13 (p512 [
  0xee045e8862ad9f73b5878b35494446289f64a4a5797b055682b339b9bec3b0c667d2c3160aab51d1c16a416d2c133c29be6e652c675fcbb0a355a1b6b92a9b4f,
  0x2232961d3d1354a6223dc6b5ccaf4f4ce4f4f71ac7895ccf1fdac33cd653a8cb08c1957112f6fe3e41e69a59a2c3caac1927cd355d888f15
        ]) (by decide +kernel))
        (br 163
         (chk 9 6 3 3 4 15 (p512 [
  0xc4a6bd1f6b48f1908fb5a4b7cf4f14a6bb49b5822cb094dfb6b19cf13162fcb31faab0fed749035daca6bdc995f304f10de45be450b363c4f922cfb9cdcd46f7,
  0xfd484fb1faaba48fd3e4849fb612227eda702cf19a78a96086a5ac484b3ec373b5e1c2e4f93c6226ad732981fce4585212e4c57ea4a78c443c5f6314c1136f93,
  0x58516494495f278c44cf4b60d7fc988ebc4889398491122339789112fcaf7e860bc4fd55ac47ea724e5213f5162f4b32fcafa5856c94c93f556c51937e8fb7c8,
  0x5e83e672cd414f14943c60a28d8b11186bd22283aec4fa6c3c60aab57d2c7c92918c4b24afb1e23c55f851095ea22cf19eaba59315cc9b14ca3bf8678cf55979,
  0xdf656717731e24d5257e8a0a53257c8aa8c95566afd494a08aacd5fa3f5394960aad13d326c97ea4ab50ab92a7a94a6ac5888cd19b290c5324ab4d54192bf4f1,
  0x15af1415353f4989357ee045b4b5c5e3c3036183b5e2c2fd0cf3e5fa4c5e3491fa78ad311b5ce4a4a22444b5a23397893563d4984d747e929475e2474fd33
         ]) (by decide +kernel))
         (chk 8 4 2 2 4 14 (p512 [
  0x98b59e251ce4ad32451b357b0994896bc4f91ac17a977ddac619777f0fd4e586a313978a92a597f4b57b52ee652c92ce464c76d76f078a3b49b596b51aadef4f,
  0x3eaf0a0bf4cf968bb27d5e3bbd89adc5094b6de0f92864a41cc54e4334ad83982c3176c9969072d74552e920bb2ae0e7dcb56b4757af10bdb3d9a20f7b1576fb,
  0x44b25393e87cb350516266a8afd599214b4b5535816acaf62888c24fd2f52daac1c8494196a8a3f45d9832d83a724b6422f57d929093e50757828d457ecb4519,
  0x2ab093e426ed63e4ff435461470956ce52566ca45e5ab25b5f1738f618c6182cd2925bcb8d24a12f5677ecd4524677c9e325b5bdc8895e5e8af448cd5397112d,
  0x3f47f98b11222af2d6146c1146a4dbcff7ea42212fd66cd4214c0aad457ec943154666cb418aa386a424e4445392f546c52725f8c956c95e2
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 143
     (br 149
      (chk 9 4 2 2 5 16 (p512 [
  0xdb57a2bf4418e62aefda6a94a5c555e17b091124985720dab7b905445012f884c14954d84fc150957b24a9905406ae2ad5ec50fd426ae3eabe4f95f79b352ecb,
  0x534b97c24cad1bd7614d2e7319233abeae27c8298ccf25c5d945244cd338a673bf857aae66bf5e7931056484f19d365d9874982586e334662ad375719d3e0416,
  0xb0dfacd1fa848aca6acd254667b94d2c6cf33a858357272a28aad145160294b344668ab17ea5af30be5e848bc62222353608bb2f4cf25c254ad4f8fe418d624c,
  0x2952d3dcf10cd2239f29bf55a4b40dc7314e3fbb92d29a84bf586338ab40572754c4a2a6a26e124165a14598a028cc1496aaa9ec253e253096194d4d45368aa9,
  0x878b35114b97b3f57d584618cd4be1ebe1fac3a394c6294ea4a6a40a7a4d93d214992c4a654c2c4a74519a30cbd94a9432505a2a5e9a17d3f593093c62233511,
  0xb919b8767cafa6cf754ca6a23632a6cf2c44b68a84a3a29afd446fa3f5393c59a3057b67
      ]) (by decide +kernel))
      (br 165
       (chk 9 5 2 2 6 16 (p512 [
  0xf5194d27c7e9dc2027ed368e6b619052e42e44629b0caf0a64f833a0d9e9e9054b4ad4069aff16da2a7a0bf8b30ca3679acc58e6424972f4b127a9fa6b2eaf93,
  0x729ebfd3e27c649e292880d359b537d9253585990157a0c39a5c4555e4b5374e5017f88099c62af6af848af6ba7d9606718dfe6ba7c6f17a6b0f17f99afb19ac,
  0xb98fe9a3fc7fa7292ac6cd06f415096686f1ad2e0ed4e9b12e7e9e2ab51b3c4064a88880c951134878ab44947fa9b0464c451a2d49ca4acd272f15889ec44c12,
  0x58860d4d2e5994e4f84b66c3f65296a4b5304dd1ef29ce2cff20a9ca4ab11761ccff66b0c7e27afd4152d1fe6b17c4b1fe6185d632fd41525c592d13e9c8e6fd,
  0x6c1415014361217c1ad9a62b0c84a0a9b7b955414c59688cd1d0d3156723268d67555732d4b36698b3919231261c85fe60cf426e737d2aa4848abe98b2d7ed5c,
  0xfbec4b4f8d70ee0c1449ddfe4953d8297c5c89f5f5fa9755894a5afd4e4183093ed05668c525296b05397ed341f67f6299a17d364050935c5586a32528293919,
  0x869a4e48297a9cbf50917a3fdfa84a0acd8aa7c5692e4893d5889654d390a6b34f15ea6c25d6227aa6bf4cba98cb31bfcde4f44895260d62ff02fd4ccebd0637,
  0xac3983260283318c555abc8485f505926292d2ad151fa39c247ea72cd37a5c1b9055787f89ba98666725d824245990596a6e2c4c13367a4bbf43fccd4eb3655c,
  0x3042a68a99c4f37a6cb318737a
       ]) (by decide +kernel))
       (chk 7 5 2 2 3 11 (p512 [
  0x197147466a42b8e1693939b878a8282a5b2519a889253260a3de02c11e2fd262648cd445e2455373de03930be404cd4b95e1fa96a7c39a5ede3f5017bb2ea6fb,
  0xa695996a72fd32e4c519bdb27474dc6789ebf4f1c39fe2c2fd1625ea8ccfb19252eefd4b49f25c17c63798fd18cf34f8c561a8c4f9467e901799216
       ]) (by decide +kernel))
      )
     )
     (br 149
      (br 103
       (chk 9 4 2 2 5 17 (p512 [
  0x53e50119262a02692aeab0c52f5e22e6028ab048a8f9315624057e998882db344099262860b34c914e8e273054067b5728e2fd012032520339ab8c988dad5b27,
  0xd252df3638487ca5b5758d1598c44335e22955654d6310a114912d4849067ca84a4cb68e324cd4067b5728e4f4912d4a110abfabdac19d066186750af5824151,
  0xa6d9b07848a1202644c123b0150b34bd8a8c50abd4d3784b365aad02ba0f6352e2a51cf99689ec1c5355d290a15ea5a2b33d455f282b0c44972172f15295a9b2,
  0x423b37225154dbd82ecfecd9c85d94ecd5ac56c7071574f52512640525a4c159a8e866a0a852f433a8452cb9668c5828c530d559ece4a49579aa8a9e8a710aa4,
  0x65591d4550655d2d4dd1c279455f827d1e7b37bd8ab19a40509334bf202f925ddca9953ac8cd4545ee2e1240496c55729ba59052f33919b4b292a2c24a28bd2e,
  0x3c543e54754eae33cf65ac10851c722564bb2b3299ca8e334694749e97e668cd474e2c319a8ea6e122647899a4dd1e5a4f47d19aa10bd82bc52d2e63e5013c51,
  0x13571454d59a8a899294f7424f95c9533e45f212c39499d42086cd30c55c76b19ee9b882a13575ac7e9b0a3bc66a92a2a9b93aa15e8cd105aba6d4f0953c4cd3,
  0x9ec259a5a8b18f24b629314e53d4d5251f2808cd4f6123e572c5212b528a6299a314cd1726699df24c60219a4f66b57294b54561285a4963425730c966947516,
  0x12d3c5593351d2624c43ea62f1202
       ]) (by decide +kernel))
       (br 123
        (chk 9 4 2 2 5 16 (p512 [
  0xf26a87b0e12c3fbbd8d8a304bb29c1ad265daf42fac4b1a9e13e78a6cbb5e85f26d62670cd49906cb52862a534f3349b2fc4f8cd32466b2d3d8296a62b066357,
  0x9d4d7ea7224af10ce2c4ab65a4af912a4297a92b042fd9692c744f87e649f38b3e92532c4f9455e9964d9f25c956c1508ab29c3f32c32d5658860ce51d4b6f34,
  0xa9ce6621537ea0ac93347ebe44f60a6099b311926687ca02c93369e172fd0c29143a843794f19a87096a7906a57e87e91641a1c5c94a6f368c948b152ecb19a1,
  0x57aa15f95313a2daac9b07eae5f266860a4e5cd247c95d56156bd4da845089e3e4c1848f952b150e2f6aed3ca2a5b530c0a5b0564d84558433b8ab18a66afe77,
  0xd49456ac69ea399c2ed7a3f1fa7889f5e87d7c8f919c3f3c6125cb069217cbbb0e93ce54d24f47b9dac2adf260814d2718c4b5caac8b629362e4814241c4fd27,
  0x5cc63145eb052555d3cb99274b463c98c121d1ca77f25221347213392a7457e89edd44e902993c5825a42f2f9a2bf4992f3251fa7d98a92d3cb4d1cb1880ac2f,
  0x4a5aad1fa6092d494c15282b5e29f1829b0a6ae4817e88760a5d7a10f5324c2f57645a045e95ab958848bc5452ee636c2305e2850f14f9723e497494c155af42,
  0x334f1176c1093a
        ]) (by decide +kernel))
        (br 171
         (br 158
          (chk 7 4 2 1 4 17 (p512 [
  0xad74518b1d7cd542f8cb44516878c3414a2c3c61cb5277ccc49893193982968c510a64cc4c10c1bca635314f7d849753147c98b45555facd2129a90fa2aa701,
  0xae126063a0932547f5c956f90fd94a9443df34520b1d5794d41c54a7287be455a52a2a9afd6194d18279be64ec51698497a888afa8b097e8c5296b92c4cfca4b,
  0x1fd6958a22beb24515fac12129683e5095ca4afd4b51d649ac20eb55
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 3 2 5 16 (p512 [
  0x4c150120ac10f13064a8ebe4bf629694c460932f95d84ebe50117aae945294ab2e69a09d5b051f31d588bb16292a4c62a7c30d8301117093e498a02c5bcd9b27,
  0xbf8ea22f91615559152e522227e9ad62a584882c26b21f3052aa52df30917e554934160e56bc68a334aca33452fd1d22230d1d83b165aaf186475f278a621316,
  0x536e2b6afea9842bf50922926f91e3310b5334ee5fb2307a2b0c186f9ac9362ac9f2629b8297e41cf91f2c326d9a212cd3f58b2d0f15f8c50eebf828cd2fd4b0,
  0x9889f64a0e7c9e6cd20a8e8f341d9a284433045ca3b4d14b6499aaaa0b077ea6c57652a4866bc4669727898ac99aab21f2668b52aacd2fdfb758ea623f462e96,
  0x404888bb648f94960e33bc45b453c269619d0782bf44f982
           ]) (by decide +kernel))
           (chk 9 4 2 1 6 16 (p512 [
  0xd4e45d5faac9558ec243c4c95095a1faa53058b4b212989e26095a498ad28b070c552982fd273096188cd15554c5094e5f2cd0c366ab264cad3f4665fc3d4f29,
  0x9f33e5dd8637aee9e4d6b25de3af107e9351d62852a0eaf22c9b588f3508aad15395a49cbe527090cda2cc426d9a57ab232cbb4c57f0fd5862c951d191476eaf,
  0x57b0c7c972a28f1ac8f11127eb0cbd3e59b395d87c9821f260de4a12f262aee97450316ef71a5b22b4d3c1c4cd838cd0bdba9c4c9528c326d8230cc13e47ce45,
  0xa72f9668f918256d151d23a2e4bd15ec52868a53e6afd15e407222869eacc3c3c478b368b310cd2b69619b4553dfa26c7e94c879fa273f856c1c9914f66bf50f,
  0x89cc254543eb220efd4251d212f943c41d09565e24bb14b95f82a58b7556487b24314c9a2a72f14a8fd3c47998a78a5d09119a6ad287a12a51e7311457e9e684,
  0xd4148ed14f1a4883b34c5304515e27ea974d446721e31d20e6090552e9b394457243c2d65cc3e8aa99e25b57a3050761c151d98de47e9e29289b5e98a4255e87,
  0x398218682ce4c17890f445023f5093e4c15c8a6af48b444f94bb148788298261c3e8aa98a4b0485265e253ed28ecc443df2788f14260e284a99867cc95096091,
  0xcd3051123abd21ef921e8
           ]) (by decide +kernel))
          )
         )
         (br 131
          (chk 9 5 3 2 5 14 (p512 [
  0x919309a588ea0ac33e68a315494c511066d2511538c53f4cd29d0e3f487608ad265113c55ec31014dd9aa298228b913f57b78898bc4cd3053a112935caf62b63,
  0x4559a28aaf84c06b29e81e31557e5c82a9ea777a5945137514baa7b7706bbc93d5158aaf4986b284a2b158bcbd4c446c34bc3e4c929fa4e4a0ae6a4c76122b33,
  0x8a9e6bd2e278a6a9cabe5c8fd27a8aa1ea709192798c5405f245509a98f928ef324b5358d659b4b16920ab4aae8e4e51113d21255b0b59a3dec4d62a514cd1e2,
  0x5aa2a27b692d2ac91535e5c4d8ce3155f472ed7a1f250ae4c542453bcc5261278a0a292f15cac42e58262a2a315e6a51e22d284dee8e4b67abda297b4d478a94,
  0x2a493d2d66339af89b2621f33d27a8acc6728e8b4af47898b81a2a4c4f4cda4b162d73d454a2ad2b59ad5f97a9e1c9ea0227b2d32ca492da3be5fa196fd25af9,
  0xe9fb298a8ad1fa438f93faf443b2e8a4b5453f42aca7439fde22e4495e2aca123365a56d155f4711d2127ed554d0c3516d296e468f3719a5568a9c8b5d2465a8,
  0x96b0ca705
          ]) (by decide +kernel))
          (br 101
           (chk 9 3 2 2 5 14 (p512 [
  0x58c9334f93f545a988ad14b0c9eff874b4455f28092d2fd5f7bc984d89b5cd14a998a7ecb426cce6b929404a2b155f152d266a8aa096154ca2ad31580c9e9747,
  0xd9454543321843d155e5d53d63c35c434f8de13854d8fa2a1cce1f28757c570e515694c4a2b34628cd315825166301938cd4644395e5159a62c14a2898d85375,
  0x495141b51da29093e652cd17f0f90f55a5ac51454b8fd5158a2e49d6685cb364f5328a4f4b96697e0b14450f9ebe450a12cd5ecde2a9313627a39a2282a4d0e5,
  0xa9ac59b8575fa5aa8b09a985aa8a849053cd096698b3110553e4e7e8f36694d62a5cf9809451229ca8b090cd9898a3e5311fb5f15f9ea4b9f6b866af57f0f949,
  0x1627722cd70c95287cb2506244eeaf08122cb97c8b106e2dd4c633b8b15f832573054b9bc4049ba98c90c931c142c55efd4ea7c272fdb099a21ef928afd1457c
           ]) (by decide +kernel))
           (br 191
            (chk 9 5 3 3 4 15 (p512 [
  0x56ea66e4c4565b7ba795d5657d5852dafbccb4aba6057352460a9288e1ec25cd8725a8ea624470f61af95d20a814754518a49c3ea6514989564de1d7749ed73d,
  0xe282939525f3591f2305255e92530542cd8a85edfa929822fc8aa4ebd8a6c1c890e8f6b10e565565f91549c8aa5b452e6c8ab3612195928b694b7263356b1014,
  0x93a39492128aa5c5594f7b51cd189b4be1c53c3ebe5307e306be24c53c3d0e93a9e53ca4a236349eee5ef5e21293c4449aee5d8934baf41d5e22db497ca94445,
  0x172f914e971f2bea8a630ea7ea1e66ae63ef1ec30bd8299aac887b05259699729c6b21f1f4f8a8fb4c4bdad25d5869890c4f949514c65d8b4a8b2724ea2e1d57,
  0xc98ab3112b572b12a68286694f58c5453d1dfa1369f2e4871727f26250a9d82c328ab093943d7a586222ec3594eabc98c6c9d454252e5f4183359c9fb49a786b,
  0x501126398733c536444ad4b9393f44ba22acae481809631bc335e240a4d761faf12e456d658abd0974991d8aa8e495630ce4e304fd18224de2b1c9c35a1d025c,
  0x51c3162a5dbc451d2d285fa88a9
            ]) (by decide +kernel))
            (br 201
             (chk 8 5 3 2 4 15 (p512 [
  0x94c414dfb451820f18297f692d62327b596117eba945222c0d8697877998b5ae9e29aaf304aec4421d09b59151f3114999cc0a227e8fd8c8af516d296bcef747,
  0x9ca4c809fde2bd5699c5252d7c9fa5260294a6e1ae27a94ddcd74b5aca5e1f2e08bbb9ff560c5222a7bf6eebdd2d4ef3212a292d169789f311a9975060bf6bb0,
  0x119b94c27ab16285cbe484bc57a8289498abd334f106bcddf2788a5be4f15cc4532142cd2c64a509b485e9fd294069ec7aec9716266a7a82a9d82405114f48a8,
  0x5e2af15e6ba9ebb12610692cd5ec54a797b53d155794f2922a2f47eb2e88cdf0e93cf467d05a2a520fd3b8febb10e93a9ca6a8aa7b0e18778d272e2bd4f15b19,
  0x127149648bb5eb0458e72bda9e3ec214992b
             ]) (by decide +kernel))
             (br 181
              (chk 9 5 2 2 4 16 (p512 [
  0xda3b3ebb84c559afaef3951e223f4414f99ca045e9f2b92027e8fc669095a5457c94564884d7545a395d5551d5172f370fd4268e554d75daaf0e101c0d864f3d,
  0x626bd762a54c3155e55c14b4afccd938bdbf4f3a288e8fd3ced31520b4528aae95d88dec7c87cc44f3b4905a2c9c86292cd16a425313ced31520b45d7d1c15f5,
  0x19af9609534c53788d8ca2c9cf38a95909652526cd949391f278d2449e230120210315a9a52c89299bb357520a455279ca6f73c3e5c6689b2bc5557b7b11d26d,
  0xe932ae0a3c4812ad2a2059abd8a911334888fd490d74c51da6a935f53e52bb26e84a624de9e3f4c1446c64464e414fda28ab0f9a2d3d3719a3e4ab5d5fa3e64a,
  0xe678795fbd880c459f5cd4f93a9c609fa49e22534af24f1128ab1a7349bc878c454915eab292a2866e870e526bea785caf349444cef91e2a49a1526b235d3907,
  0x29363f8294510280bf5251e6ad66c542938757d7a649e66050fac8c3d150f5f8508a1c398753df264bf4ad3cc9bded9b290af19e2a64855be43ba225790c98a9,
  0x444a2be479a62888f343df38d0f13f4f95e9e65ccf13e6b2314bea1ebd3e46
              ]) (by decide +kernel))
              (chk 8 4 2 2 4 14 (p512 [
  0x4981a2884a8b1557d2e8e0cd9c866ce5498aa4c2134bb0d1ebf871692d2f9b08ab057a74abb084b17ac32af0f4718aa7a59011aca751c51ca2c0509a4ac69f27,
  0x152e57d3e6138f16984cdc119294051525b5935cfe454fd53ddc57981525115cd7c579152ef29a4a5b4fcbd2c4a6724a55514184e5e9619aaec5545043afcab8,
  0x29612a28b9a7bf54e14ec32f47eaac848ec3e612969fa2adae272d22d613af111849814b68a21caf29c398ec7eaac877b0c7c24d7b0af75fa38fd2b3292d27c9,
  0xc9272cd084ce515b9a9c4b5f27ea528094f4f0c0af68a424fd21311ae84557b451757ed742be8a84b348696d1c334a2945aeaaafd4b6ee0f288c545089ea52c1,
  0x1153f53d202
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 171
       (br 165
        (br 123
         (chk 8 3 2 1 6 15 (p512 [
  0xc3e4299397c97afda2a1a18d4e682b0bf65a3044b4cd2f5fa608c129ddc405fa60e4e6a13645ac54119ec7929ac9f252b0e4a0ee6306c33658609dc5cb2d574f,
  0x61ab4a6bf59a2e58a8b338ab2fd978b1160c161887354b692658b5314ab32d29b9ddc6694d4a5455dd59608789fc732ad664a5595b4b90fa59d34ce1dcab65a6,
  0x4e2eca73589f29d57a324a949298490955dcc5c8836185f30c12cc311966cd4588b1dc96993611fa96afcd6050c650653a4ac326a10719a6d145994e6b13ea48,
  0x8c8a66b14e1fca7418bf17292d34a7450530fd69419
         ]) (by decide +kernel))
         (br 163
          (chk 8 4 2 2 5 16 (p512 [
  0xd3ceaa9e8c9c054d6593541593534a29e2f9928cd1962accbb9cf465c648c89f3158227cab65c147c94d5d716b9c94f24145d93d4d6e6cd3c4829e34d64d5b27,
  0x645998b3d20e78ab65b6d0c54642b67a9cc85fa82d84274454e5f241c61b14ad2ade25042edf2c5b0dfa40432dfa82b344b5f2304cf7eb0eb3251192fc82da54,
  0x9ed4d362aa9e98afd232f15593d4159513efd4b420d5e4fe2c285929b1558399e16267a535550aadfe4b6b373105649074f4ff66828d9b19405e20f1324cd67c,
  0x62d457e883b16f92d5093149e98afd96882c844d4fd62d29908b7cd5e2ff0c583a5288a0a4d5fb093c91941c96a42fd2430525af156d5433d865543258667ae4,
  0xf954d4528a51643792d6b48cabf545414f9bce8c62a529e862cd52984a8a27aff
          ]) (by decide +kernel))
          (br 183
           (chk 8 5 3 3 5 18 (p512 [
  0x46485999307464b589a7ea1a92a6ca289da7a32bb9a85153514ecfbbad34f15a5a4f92be9ec0c944d4c52cc5998afda78897cd243f59e2f4cd7f8bd57c6652f1,
  0x9eae4cd2ae127fd55fb35232869195057a304c57ea123e577514798fd3154f5dd04a0d847cb367b2d14f94a7aa9ada4a507a2929192acda4a7a52f96194f96c9,
  0x25ccf5d9e66589759be569a78a54454913dbbad34f61bf47997a67a0e2cd8f6284359279adb3d669558294f14fbbd2430e9ea494953d93010c933612bb9ff3d0,
  0x5797a15d96cd1955d59a4e5f25f57562c354508cbe54db3967c59494f54e5dc7987cd251966a1253d1484aeea2d06ea27aa556545ca87ca9aff5dd8a5c58d4f4,
  0x9caa6
           ]) (by decide +kernel))
           (br 83
            (chk 8 4 2 1 5 14 (p512 [
  0x2435457e91194aac1ae1a9391152450b24c5121bb962b97ebcc808a142480ce59a28cad3164a49c8895f01828c111994a7b111e262a1430652a12aa9ed35fac3,
  0x7b24a9aee514f15f4ad24f8d9a9214267222321203279e83059a88a4a56c0652cf20294a228492524258ca5424a53d27d0921233c444f8cd19a159e5160afd22,
  0x4d457c8460c9d3d099306024867a212a7a64d6404a14592742488cf53e3c5273
            ]) (by decide +kernel))
            (br 193
             (chk 9 3 2 2 5 17 (p512 [
  0xf035906f394e2eee28458652f91e619a6aacddf26495014f44265280d56d2c310a88b1616664d254f22283b15251fe84d566a18aff2229aa4a4964f6b9ea5acf,
  0x3c6b12d66a6b8b79c9c969e264d595159a4148698a7886b5794166c064f25192aaa527e8afa7b16464629e457d3d8b5d9214a5014b5164053d22cf9176799fb4,
  0xf92c24aa0ac928a849737ebcc7cd567b2d17abe89b2e5827e8bb3f41fb4f5d9f2c9d247c8cd5fc6652f12020912e4ff62df2bba6b015d833b46bcae7018889f5,
  0x101a7ddd690b8ddcf9a7d14baa8b41948f32fcb12e6d1a7c949410f31aac50166a147fb47119e8b89114f6eec9ca58afd0bfa4a3284853d4a5eaedf2424f9c98,
  0x334f31663050764c0460ad240435d3c9ed559a0f35058a5e9833d7cca4589f20997ca82cb166af9e93d9a89a9f30105798cbb3249f7ccf58a3060b21192c9a0e
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0xecb6723e4888f19aa43014b4264bd3e542406232926a9ea5a53c5ea2280cf653395187c8f193d15351569aa9ab08f9a9cf44e5935654f7e862bf4f961ca64acf,
  0x7ea23494647f291fa414fdaa894b26033d9a98d18a7e9668895a166fd305093347f2941e5a445791e27e8fd2b5112f4a28fe7b29414166f129f2980cd4585119,
  0x9a8b5be54d0e7a39ec164ebb22230cff3140fe02fd94a0e28a4a95a629661dd111fbf4c10c93150788a032117a8298b279e94f2aaf12ccc549ca79a1a4a32554,
  0x4cd2e53d12f017ec3419a4abc8a12cc55b1462a028cbf5392d32594bc69e1e6cd4343154f7998d92cf45ad414967a22279d153d24abd435f2436ee9ac047ca82,
  0xae55f2bb9a359d0554e8b3d9683159692cf45155594ab25acb4515f28ca4a50521bb9414d4b5abab4ca5459ebf44e53d174ad66a4a2eeb4b05077ec049493531,
  0x467aa4834ab130d9b014468aacca505909195f55519325484a49015266a1fb773e4a69f3251f3552ab19a2901acca5e23f5933e45f99b191f2acc34a086497aa,
  0xf939b084dafd391f2a6d16ce4e49ed149eab561567461dca15ed396182fd93a4ca53d5566a4e5454f4406b2c3928659554e5f2808af98a88a4af9a2cf41f2af4,
  0xb9bce52ab0c57ea5a2acbf2ccc5be65226b294f459a0efd80862cf49ec1cb384a2c669fa3f509949353fc929bc3eb0e024b4c32ac59dff9b1562f4ea6ca29f25,
  0x59bf5252fa94af2808c312ed36724a5fe2d070b30ed8ba78b93f5fe6f09783bcc79ae6598a33cd621d4
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (chk 7 5 2 2 4 13 (p512 [
  0x4b34f94667b2704db36127e862cf4849facd2124f54566c845159b31588336ab294e5097c85ce7acd19b3593d1ca2a6a5da72263359383360f31525615ce8f63,
  0x262cd4d53926266e0c4f6529cdbd1916f94da45a6529abf42bd9a539fa4d7224d6b251535c1c3c6691d4d6022023fc91b
        ]) (by decide +kernel))
       )
       (br 165
        (br 147
         (chk 9 5 2 2 4 16 (p512 [
  0xb5f284d3d762923e55694c544e86b55835b365217a62be6c33d1297ccb72e5cc5159a629552b25eb362b0125a8ca4aa2877519763155ef9a38514a38ab154ef3,
  0x2cd63e4514b5ae915b0e1c809013e70b7717a314c0cf4254739eddd3e458de0de449f2cd28abd4bd9c66a4a33525315f225c5ea92fb9e90996ebc5595e13f494,
  0xc917a40545284a528a976492266a1c58a329e8cdae49180aadee3271924b2124acd28a9aa4a4548ac958a66c068ecb0964184a5f34945a3225f3e3e4399474f6,
  0xb047651d294044b68e80c96a635c80a5a4d53d928f135b3c92860c950178d1d561871124a888ed4ea31ae0a53355e5f98c2f4c53360244466d1492c860a9f5d8,
  0xe98aad456c3450bf5ce1b358882458a5e9e2555823c55b1130a2cf117b973a3cd455b033d92dac29862a250d22e2260c630f962a2c4059e3ec6333d3a86c9441,
  0x19b494298ad2854e4452e632221b18a569aec3092b17474047ca0299889ac568d6c1bec21a4650daa90d404c51925
         ]) (by decide +kernel))
         (br 123
          (chk 8 3 2 2 6 15 (p512 [
  0xe5475eb2d9a2b4c1444b561cd4466229284e466a99192a74743af49ea8e7c8f9a7a1a829612733d53d1984b24b8a8e4e69e4653d53c6498a4dce4ad84aad972d,
  0x8345232608a3d6603295e8acca587252522449b1fa88e8c7ed3ed64048ca9e9eb2596305012d58a182f12ceb6a7a59cbbae2b187cccdbe936b13a8683f49143c,
  0x7cbf69e1229cc3414a56bf5925ecf61221aa5534990971aef2a690d51d0143af59acb181445856567a4e6b20a59eb2d49a7e4c2c6b99376b6799621b694f5412,
  0x6f4448c99c42622565455ea1c4653d5e8a2ae73d1fddc55d3c14377454b93e4ab2f511a2d24a9a32a49f260a2a139a297a
          ]) (by decide +kernel))
          (br 83
           (chk 8 3 2 1 5 13 (p512 [
  0x988846852a2af329ea3619ae324c366915a0bf424ac9b0dfa648a388bc693291464c899439367d892a1282a64ad64892a9466c54334d644a8d862c4c9485e6af,
  0x8642515153c50592d243f67a3160e2ce8497349a293d3c51590ab28c8f15664b110cf3ce9e3f6123c5f63f55608db3bf47ea7a808f13f5451e339acb0c5698b0,
  0x2028cae4f11624f99254ce480d049a89d92bec3f5159aa4aab18a788c13cd86214f36b8f33c4fd0c579a0e67a862a334fd101849de7a4f5412
           ]) (by decide +kernel))
           (br 103
            (chk 9 5 3 3 4 16 (p512 [
  0xe27f1383f91abd295111b97c425073fd7a6f0965693c198466aa80a12bd415f20cabd2846b66a5d361161be127f8a392eff17d4f1ddcc51c30e2301629ad56a3,
  0x4497af19c97b225397fe3c50a024a96640672284953f47e9479cc644aa5b3d2fd9a3f358f930430c6ef119a0dcc105e024190c4d5251a4f95ea226b0305fe619,
  0x3b13c6784880a848529e258df09598ff41861b152d1478c98b390964e5860cec396d3c404f940ad4968ff30e32952c661a7a808515869aa9ef14a64a4f4bd0cd,
  0xcd460d6b9aaf461a0eb1cb68e3fd4f182a6a223c6323c6924b69e6794e4c58de20ce83bf57a4a5053c692242f1968f11e2c52b4fb61c9405a9e4a480a8485668,
  0xe9288841e6f1120e1faf130cc5336922b71f352f64259a7ccb62a48441cfd4264311214bd1f220ef93f68aa9cb47ea127f9015ecd67a0c39e93dbcc8441e6e8c,
  0x8ef12d51b150f1469f2ab968ab115789931109bb5af455d3c78a029e9934928e142bb2b53d1ff01a481bb98f13152d55a366b0716b41e6a41d391fa3f66b0930,
  0xde9b11113e41b066e426e7771fa4a501455774e6934f9a8fc59a920bc4ddbd9a4553d22282945aca7349908f928a9e909aab2eb195558cb78369b46d1c13d762,
  0x9f290a4bf56fa7cd4599395359a1392e4f15893efd4149c9e29ed26421f6fd334445497ee444562227a9b2ed7b3922a7e977a4d3e52223371faac9114f8ae4de,
  0x203494f4770835d8d6458a4bf6
            ]) (by decide +kernel))
            (br 163
             (br 131
              (chk 8 3 2 2 4 16 (p512 [
  0x6af13d554aacb48b7f8964d90e5cc629e335243414b49b98278a34172f120a52acc6b11a1c23942358c9599cc849fa96a6cfe2424d52562c04b0a3292bc55eab,
  0x4c6586cd618a82aed01242cb18a60573668c584ac4c625896bfd59515151923990ef112c92a7a12e5af90b1438c628a635dc254a202cd454c54b42e4637caede,
  0x9ea4ab0bccfe0836497b633baec6087cc44cb58937172cb446020dc4f4e93532d2d3785ebf43faed154043f962808f2f97fa6c419920d8f131459099b1b2492d,
  0x99d0ecb1fe4565a658c6259ac2c45e866a2ab12f68acb12cb594a8b338a9a1dab0668b1ccfeb31665ec4f1cc461f86345996bf1060cd6b1f265d63445925898c,
  0x1a6223b883509fc17a80
              ]) (by decide +kernel))
              (br 201
               (chk 8 4 2 2 5 15 (p512 [
  0xf28a5164a55a32a9d9e5b970ce404f332ee23cc569823f5e71932c79b0a56a5a25aaf65c96ce0f37eaf696d75531294b6b288aa725bc8fd4a44a70288c66c38b,
  0xcd5e1f2cd414fd35caf659194a448529b5aceb927a9097709090a2a9ea72f93f4d649576c388890b3525455112228a996fd24b05ce85d9253cd83c4de53d54d5,
  0xcd1322bc1b88e2fc4ea36192d79af4d622a22a8733c852d6596720c62cb4438e66b9accb7e8af4851522a21c9e608fefd55cdc28dfa829e24a52555976212a33,
  0x668f97e94529a88a8d35b1c941bc6763cd6f307cc852d17a51bfd0e4b55e6b8af92b2c3c62a9aa029288abe4c930cf396880ad45353d889e696b143151596a4a,
  0x12d222c795f091fa19e5a90d143f6d260e047c8af444ce969113f52d51c64809154b55e
               ]) (by decide +kernel))
               (br 121
                (chk 8 5 3 2 4 14 (p512 [
  0xfcc3588ab5dda49e982aac55fa1dc1f10f6f0bd9ea6b150c9334bd32cce890cd8aabe0208328c4b3b90e4f5bc670775dabc35d4657889284c5465764389df3af,
  0x89153048a94235912c350602ab13759cd75190e6484059a96a2aaf658aa8ee50be5764845287f60bf5564315a5ce7a4a535564252c31b63262aaa9ed34196872,
  0x343f97e43bf4a69297c99b2d0fd3e58a9683fccd449fc5897a77519871fc7fa0c9ba1d7e6b32c929fecbaec39919c599a19b1528af965abc8ca4a5a682454c15,
  0x4d44a586f93
                ]) (by decide +kernel))
                (chk 9 6 3 3 4 17 (p512 [
  0xcc44828cd19af94168acb20a2021973d495f282b14789f2bd88c555e27aa6aaa4f632fd414535fa82e0461e9a4f62a6284f69ab154f027cc244d66e92db6e76b,
  0x4427ac1a6894c262292996bd5988cca5250fa3a9422e4ff5a59222ab9285257884566eff7cc4459d197f8b7bfcee5fb2c862ccf919a78c944652578a02b49257,
  0x7c8f27d8d787c08874f49bc647cc94439763f57e1fac14d8c526cad1f33d84c447f85197a87339aecb0c53c4a618a3b94e22a9996ab13882c84649f2414f984c,
  0x505578fd55d149a9fa7c90166db45c8cd5552d5ea0b598ab2c4f89f2b8ffb790532490a525fbfc404c94397e2253e9b888c11f6f92d27c97e06c4f5e92565e8c,
  0xe04e871b8e61f2cd3fc4959ac557b362aa66cdc88cf707870af809faab9093d4d52941421ac38b4047c94a1f2ff33501c1aa655525306432cd3e5f85c93e66be,
  0xd334579fe5a99a5e8de4fbe65a3242e505a29feb1082b35593fd63011467730608931bfc8659a7c314a5a2a5a9296a1f2b53fcad24ac5809554960aaf18a0bd0,
  0x478a0315628536082963292bc486ab0ff94a024a6b24d53713d94a6b6f06794a6aa5b48c909f3384e871cd9b2deaba68516329eca45dc95f24f49ea322369af,
  0x3eaf5f21426d57d9a4b492b342027f1dd8637af4d6430858893e5086b27235a4b535e89f17b6f25b5382acc52a227f8c60c6b14047f8c715219664dabc8c8f14,
  0xa748913acd4d8849864f048a02c31bdf27735cd624af13e4fd2fc7c81b61cb4a108113c857c89d66a6c45489808ff419acfe271fe369061dd2d2848c92daa942,
  0xc503b7d9365fc4443a844daf417a1e8b2c33b9ae6b1426b97e09e37
                ]) (by decide +kernel))
               )
              )
             )
             (br 148
              (br 120
               (chk 7 4 2 1 4 11 (p512 [
  0xaacf7b2034fa28af44484a9ebd9adac35e92524fb2ac809ad462928cab461aee22177193169a28a7cd251192e4cb9a5a3052d334f9aa830cf9aacb66e5ae4b39,
  0x3fd0125a8965ca4a9e8c8c38088956bf43478317a35e46ab1129e9a9f3252026b87eb56ff2f62a92880d2492abca
               ]) (by decide +kernel))
               (chk 9 5 3 3 6 17 (p512 [
  0xec438c637be4f3658454545d4d4ff57ac47eb241f2a357b261477b96b0c2d6572be1a4566e4267a5553d2750151af6722d2a2ab22c5965a48ad65455ebf64acd,
  0xa528dfa3f62b491fa30e6a5d682a12425d44b8cf6753d76af2ea7c8f921375aaab32d798849fa80cdc3cca5658cb5e879aecfd7fcf432cbd7ec669a2133d3f42,
  0x4e5737cdac2c2f918b013fb06a384af4a091a16b54daecb7c8675cd9226aba9930d2e5194057a22a62daca34c85eaed0132562405936189731484a64b105698a,
  0x8cb282fd6baaa96d3caad147eb023f68b397c9533149530caca6e4bd3e022ec60e1a9b9674dea61af37558589f26b2ed22a2b2c9cac2a78c59b89a992c131602,
  0x2162fd90acca2c9602c90571e4ab2ec4e97610f832ecab7fa8ac114164b159614a8a96655b5c325af35516d6534bb17261b16725192d25a5dbf4439225db047e,
  0x9b16823047fa1287182a6a6aa2ad31128a25c53cff3fdaee627596a1222658cb59a9a85588952b26055960850b054da285368a9742bf490b146b865bf4c52be1,
  0xf8a3515094853924a2847cbfd155661a14a5cd252da79113e672fd40586c5292619f626a8d908bb28a3fae4d725a50b0d3a628bb145426de5db2ea6484429227,
  0xa7b2c3cd02147736052152abca795e6bd25f2176a08bb34942fd234909f28a8cb7eac465921808bb1633d1f2a0d25377eaac84a2a6091129f494ddfa48602997,
  0x808b131e46562a52145da55962948c8bf86a2abb27279a765a14afd0fd8a8c392d3c79a4b45a4be49a8a12132d142b1213417e85727a2426f0de87848bb3f573,
  0xbaa8a8addc5248dbba82ff1095bde65d966ab1762540c36f51a765a4d4a55087d9cd0d88b0c46a823ec6728d86285197fa64b797684a227d966b11fe
               ]) (by decide +kernel))
              )
              (br 183
               (chk 9 4 2 2 5 15 (p512 [
  0xba0ea7865aacb115ec33c94f4ded61630966b142ac6b5adfa8894983bc62a415115a4911498485daeecb33ab9d3d92fd454654a0bcc60d5612cd0b166b167b35,
  0xcba29552c4c355865bcd72c17e8a4e34fd515811fe598a1609735c8ff136c35ea8c41e925ea9f6b78858ee6ff1e68897b01504234b921aa4da612cd15a86a9a9,
  0xa4a22fd3c6b24244454d7ec04f113dc0a2325b5cdc83a8a0ab8397659ad479a0f45628cb2f4a2a0ea7ae4d730c519865d9962f49f3ccc34e8c9424b127e6e424,
  0xa0efd3358a2f49d1826196a4ea8c892e4cb0f9556f63e49ca9a92d04b95ab3453e4a4969a15d5583bc62b2d1458a9015b5453c63232e5a1117cc5501b8841e4a,
  0xdb083394660b0ee665c56b264ce459d39404c153d6d7c94529e66b2dfb3d084b24cd3197a504ad55863304bd1fa82a7c5ab35965556157de641c608753ed4fbb,
  0x325073c47c9e20c5acc04ad0ab2f6b2f36187f404f16b99b151070f
               ]) (by decide +kernel))
               (br 203
                (chk 8 4 2 1 4 14 (p512 [
  0x35ac5ad59888f396e4c57a5ab37d8c322b2d558aac443e642c518b5353484986156426a6f95367315359935a424b557cc544468a84c0424a672be428cd670737,
  0x358a2d4a3444156a335cb93f976c11254454683bc456682a99723ccf9cf886973415ab362b2d17a649252f602455254f92161864a9a7ca85154b496cf51629aa,
  0xc38a95f0f97ec242e44e55546b14c988d14668f9a2a22266137d9e83c64a9ec56832120ab0a8a1e70935e8228a6bb2ea6485456689f19252a1aa78c16b972fd3,
  0x1502f71f590a3ac996a4ae6f918666976c18a9e33909c98280d14d72236d7c953515fb3d08157a92162cb3ccc3525760cda28f35cac43e68a9f222a495e1ad46,
  0x3c47897a63c6b29ef3618a4be4f16b99b
                ]) (by decide +kernel))
                (br 193
                 (chk 9 4 2 1 5 17 (p512 [
  0xd4864a15e5ea4288c5480a4b0778d0460a82a78b3af94157d2566882a8261bf4cd62860bccaabfd372e42b6aa176aaaf60e92bc45e8bd565e67ca8292b362b2d,
  0x8c32bc6b31eb9bf66e166af2d6f9334a7a8afd9e86b89dafbe5598a861cd5115f55f78c94202b94454522aa2e25759a9451f25157d28a6b96a52be61a88c553,
  0x7ea42c916380b162218617a43a4bf51117ac99463fcc0a92bd212c983c05e3352223c66a9099a82888bf5092923f59a8897a242fd424aeb11923f642bb9ec646,
  0x29e5cc60c06ea90b0c4dd8748602b4a2b897987fc05054248493d4255566a021ad8a20262cdd0d64ac45d9828297a808bb6283198b374359377839014f44dd3d,
  0x311b5c5415f1e0fdc7be5015f59231ecb08d625f280b255ea48af961a2a12c518a5561261bf6233d1fe5da928a8d712f7717a5898630cbd5db060218301484cd,
  0x3f42a4f98882b56
                 ]) (by decide +kernel))
                 (chk 9 5 3 3 5 15 (p512 [
  0xfa7cd7c83d067b2d7995f26a4d71b813c5111ae5069288a5a305016692d61c546195622261a4296be4cd3f68b3d0ceb5996635fa505e228b2d3f67a80d3e4abb,
  0x3d155b3abecb5259a3f593391fa3f5456353960a0e9089f50459c6698a45bcac74917a65972669fb4f8a82d50753d9a62c24659fe88bf67b350cd5ab1a368fd1,
  0x33a0eb51566189553c7ed1488a82bd7c911524a4c84a092a908bdbea92f9060d9d9683c15923e418df30766cf65a1fb1132ca691639d9c0b27dbfd453e59aaf1,
  0x4d730dfa32e437910a304f17f9861496698aff65818339a4b34c531ef15e8cb41e231503f61b094859262883bfd0d1fe61bf59b3d9a9490bd2accd3fc1ccb0f9,
  0x842a22fd2f4cd96cf42c596a495fbc9fa196cd292ab29288a7cc38a8a6b343fd965798ac930cf90cb514c34258a425fb119e8a4b0457c846b986fd28a64864c2,
  0x330cc918a64af66b092829bbc41dc79a496683972524c12cc85186bd7884d60e79abe426064a88e3464a0263de6889113fdfa44501314404f966abe423e4fd92,
  0x39956a292e5cb0441cc35ec94a4857cd60e599f3210f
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
        (br 121
         (chk 9 4 2 1 4 17 (p512 [
  0x1c6690980d17076f20216acd40672526ba52492d14b0a035d28a84e05fb3db58fd23a7ec052d0c523b214d4fd4e692888908cd92a8ab11579328b07a3daec737,
  0xca2ad2624cd43937472224e42d4fd90d2511cb8d655435a2345c18aea4c9cc455552652305831f27ec94aecd4526bab9a9acda3e1c222b17ea3a4455d80a8a5,
  0x5046adfaffcb935464f91f325b38cd98aec25b6f7c88b25a84a0345bd945b5c1c59df27eb2e484bf5bd4528b07b5e4ec74715d32465a92cd1115255d7e9f27f6,
  0x4cd15ecb2ac865a4cd3e72727b58f9444b14b4fd06ca49827f1616197e8716260a9c505257e9f298a5a2c531516d6454fd63d2dbda6c35dfab5aac485fa3e64a,
  0x53f50962894d15094867a35cb9ca5214267249662f9292202cbaaae65154fb494524b6f9e92153d49253259c9074566a14f7cd14b4ca662cd0bd2ecaf7c99a45,
  0xca4b7b5c2e58d5a4c9406521fedf4f0775190f271278abfc4e4a509484c90c9b498a7dadf011394258a304c528aa7d35152729ec847fc95fab122aa48579af1,
  0x92a5b7da0a8af93f45dad665d1d3352d7c91d7ece496cc48aa722737b3eee630457afd1d21b31a48a4becbb5ae4f01b1d3cb7861ca6b227af9564cd938b57f88,
  0xdbd1d13bf57b3f8a4be42c531a28c8da6e6a4ca44968a9a866a137d43d152339b24b69a4dbc9e9093f68a516df7b04a67a92be5154d4a7b9c9ed62e335504868,
  0x58682f94c416ac5334bb8a87dd26d29c8c19aad698c045c89e5787723a5cbe61ecf8f993847b7864bf5271ae93972f904a5f2af2e6836f1392dbb8b7b3e29296,
  0xab
         ]) (by decide +kernel))
         (br 155
          (chk 8 6 3 3 5 18 (p512 [
  0x9c7f06e574d8ad4b8a54f94d9f6b0f956622569e227b154b72e4c4f9111acda48ed744f69288acf4765c3c4cf9c959878fed622a3e67a930b4be62aaee1d9753,
  0x5ebf521307063f9391fa60d3ef301090bf52729101516b266dbc8a9e2447067eacf470fd6497a7c8fdb7cf69216c83098c44bd5891a9b292931e29f03606e278,
  0x94d641217fd14d77c9457ecf62214af92f4cd19288c0432d69b0abe8795d43ece3f47ee153966d1c87a2b4d21e27e8b591457ea433dc08bd304c1be466bf47c8,
  0x35c66a029c8fe8710e404feb33f68ea312eb7a424a61e325217e887d8c5a456e0d018aa72ff4c415e5a973217c97a80d14bd8b48fe9aa631559d63472734d272,
  0x2031115e224ad53e2ac324215f8365e2a22ac53194933423088e5d87013f4fe1867f
          ]) (by decide +kernel))
          (br 169
           (chk 8 5 2 2 4 14 (p512 [
  0x44fa8e33437ac34d13f63679113f5154b8cd3c50f1e288bdd47598f11153c57a62c44515e2ad13d7c9e294b072624af911153460c55297c8b9305fabd27d972d,
  0x42cf1f821cafa2966294a3ae56f35d7afd28af96589eaf4429ee255397893d7c99ca290e5e9ee8ab2f2729196929392fcbd78a224e4cd0872c51582b2cf17bcc,
  0x7a3e5392e6f120ab9945a0dfc4450143e7b9333857b0eb3304282874e49f7f8ff57c5597250f77e95a4f5ae43864a4cf95786492afd3e5723f59e28efd305011,
  0x9733c2cd477e996c93e4b5bc4414ff58a
           ]) (by decide +kernel))
           (br 163
            (chk 9 4 2 2 5 16 (p512 [
  0xa37fb2c1626d676f13e4c50e13c3ed7af16fa69661fb4f565619ca6a444f123aac9e2b0ce5353fca6272ff58c2c62a3f5732919a4693f3524a525e288cc6d6cf,
  0xa4b30d7566738743c669932765939272c6ab3272324d6c2ace1c9ca5a4e52d92acefe35c33945455e2ff1fe4f86702d267be2c7e9ae26d4e3fd311e27b9fb490,
  0x90f255357a28ca7dcccb50c9ed64b4b5bfcb91463e65a50a8a64c942869296ce44d5392e70e7bc45e2b330e3c6b24647cce5258e8f1143399392d49d877f8ff4,
  0x5fe968a74b47fb798cb792efe2f462906438de5252d3f94ef90c65297acdb19394d5294c492a6a98d8c23b3d4a5f266a0a53dbc6497221e0af719266a0a28a5f,
  0x53526b271f24dce6e76b03e7fa4e49c77499062f5ae11acd3f50e24c7735c369465fa1ee6cb13a2d45ac14f943916378f90ec5288749ca77c98d4649d6f23a4d,
  0x1528d721c92a9c8e9ae93282b1ab32710278ce5f3731453f64a6089b2ff16516ce3c443bfc5e9fa78a34f94c6225747ed3d672024c5f30f19a629e339a490f3e,
  0xeb0d052949c88abc66b6726a98c44514ee278ce43836bd0f9319865ecb49c9fa828c32f46197a6d7888aa7293a5ac32f582186f13f5122c4bd21494a6a96a4ef,
  0x7
            ]) (by decide +kernel))
            (chk 8 4 2 2 4 16 (p512 [
  0x5341b796f7f9214b44765296d35750b982ce5eecb26a93a72b794d25c877b8c925cff7f0c196a6a2df394d460bc4ff33b3c1f30f33e729e8c924cf993daee74f,
  0xf7c89aadefd789394a49cbc4fd2df3d3e58349b585ebdc13a0a4f52d7b93534eb7b1526fd292314c1066ade938a9ee789825f61ce44e5722024e5f32987a4e2,
  0x5c5833931e2450543e6aa0bf692155a6be5313c65a4a4f920a7c9ff3d2528acc47eaeb3517145652908b8ac3455a56f65a6216f3de0acd0b37bb245cb3e72273,
  0xf1a4c5531182788a75fcbda099a988a4bc5ee3c603252e650a9226ab7d25ef3926a4c462b5a454f9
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
private theorem sub_14 : ClosedState 218 (0x2000000000000000000000000800200000000000000000000000000, 0x22820800007ff500000000000000000000000000) :=
  (br 141
   (br 79
    (br 83
     (chk 8 3 2 2 4 15 (p512 [
  0x936595498ed3cada13350a6d3eaf2b30f3967884b3c55eb661e032b21a928993ce3a406834f30e61c3796e9f15558b4d154929298a8b5753c2ad6243bce4ef9,
  0x29abf492926272852648f66bc4809e29589ec2501516ee3c57e3c70727678fb2bf152ae95962fd3d5e71d040926bf3990e4544a97e90a6af5608b0a32732128,
  0x809314d58a4dbcc4d90e89aaebe15f4dd5e1e4f49b18af12aef5a9c444056618aa52acb31ea668f13353256e7ea6484b115fab8cd3249b988cd60e7b010cd496,
  0x50bf501050c554d2626bbf682529ea2fe6ac5086bc64e091319364349b3ca43572135bbb8a52c52721c404939ae7517e90a86ae55e3ec1798c53f47ecc5131ea,
  0x1314ac9ea1a87cd455e068f9354ad1f3a94f8791f
     ]) (by decide +kernel))
     (br 127
      (br 73
       (chk 7 4 2 1 5 12 (p512 [
  0x53e4b17dc9c7c9e63791924e54912c53e5f617e3a94262af4fd3e40de3babaa6cd84a5c908cd3145f65936112cd3f4a0ab6f93b8f91f2c52c496a129caf52f4f,
  0x1ecbb23c5f11f2c4c5848bd218becb26c2259a7c9dc658cd2d6b6a98adc245f2d4ce2547b23cad0ad5f8ecde11f0e404a
       ]) (by decide +kernel))
       (br 147
        (chk 8 3 2 2 4 15 (p512 [
  0xd80a1219a62c04f1a593d4948aa3e92bc66a5a4b4cf45ad099ea8a9cd6e3a0bd9aa3af1326225d45eaecb9977152629ca8a5ad6c4c97b1fa989cc748acd5f2b1,
  0x9afca68e617a2fe92aac053d12d5053180a7a2bccb84e8d8b5d94d5cd8b1154f6127de7c849e2334f99aa2377ad87899b8755c42595c7d4c78c454d8fd2c494c,
  0x311e34dc1b36b58cd1f771524abd3484cd6b73d1539283b292a6e2d732aa80b23538fa8c5eb066093d5d8cd2d6bd1ea5154d7caec9aa7a43ad8ad99b15404bba,
  0x1453e54910e5ed4d8356ca9ce45e9e2c1a131f306556b6a0aa6c5119a2a83152ee5a5
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 16 (p512 [
  0x26021925ebc4f562d367b4f14b5cedea99f6c1897146cb27a9b2629c899789157e95b84d2c2c553212789633d52c58aa62967aa590ede31466c54f5add3dae87,
  0xab3fb5c2ec2f663016498a5559a404f1325eb1d2623b8ab176cd3252e5cc799fdaf4117a486ae3357d1e2658cd4b6bd6caaa62254bf4b9258a8aaa4a98af490b,
  0x52e62d72aa52cbf5d896a64ab17ef517ebd988a348553506729780896a62a0dd49ca5b4b05f40f5628c51a978f40e721fd6f0fed796a5e2a4553140cb8ddc295,
  0x5a356d3966c245897efb13d4c57a326825a57755d1f848a32c4c94cc06a6971217a85dcb462921a699152e825acc4475252426927662969dca6ab61fd5b29b21,
  0xc316b690a621635b27b013f8632bd5c9e99a2ecfd56d15a694b56e231f848456eef93c4d77d87527b4d19a5362afd0bd5191547dfa992723245db167a4f5fa4d,
  0x23e5012a5563e59a474fd648bb23e8abc4f91574f59b013783a8bb66cf4a692da0c0444eee334779eab6506034b2ae0c675a68c5336831f4c89aa8b5b1ae7edb,
  0x52f502669a599d52562bf42654d849e2294b33f562cd15b2cd9a78a623356301125404aaa0321a694dada6213abed6ccd282be99b1f1fc8fc94b16bb267b571f,
  0x31682a9cc48c9ea504aebd4fd96a12243014264b4d8f87ca65212d25aa831dad9611e22ce13493d4a08f18c9fa3c541a4c7e6a11259aacbd4c44453217af1445,
  0x26ca32623da024c52da9901a09fe3f4b2a6649531d95b6583dd070ebf8dcba9454454d23e5a3d4c1dfcb78af8b98844cb53162c5aa4a432622897c7b5d83bd04,
  0x44c44e2a7a9fc7a98a5697a529013c83b1ed876693d519250f69919abd58d4c44d154044d8f75b3f8fd4543fa825a9fb2d12d66a2b39141789fb35b7877
        ]) (by decide +kernel))
       )
      )
      (br 121
       (br 147
        (chk 7 3 2 2 4 12 (p512 [
  0x518af96685d927013054d29af9588f54267a19e49c04fb51973212cf43d3c5da22678cf404a32ec5e98a58a84a6a6a67a55f252433cc63d8da51c245dc059b4b,
  0xd21280bd4a0a062830140ede424a3b5b344ca7a3e531a089e94ccf84a061f2404363b425465154140d8f4ac5060284cf4bfd973f571418099e45446d0498c24f,
  0x2c4f94c58a60c053
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 21 (p512 [
  0x94f5239fcad9f63d8fe6762884b350d304fd23284a942a4afbba025dcfd40be4218cd9b9ae3e481dac9ba5a81b7d069e334ad8993ecab1567dcf47f9bb161e87,
  0x1df633414d8295286ee095505115ec05152c4ab3edae35d413347d2f8f9212508a13d9aecd57a5c52612989f2535ea2c4a4d044bb3ca0a6b3d6690961d310d72,
  0xcd5820cdada3f571fd123d54b3d9b8cd2f4a54d4263414d58a66d5e96103010a64dddca6e4c29853d390c4c6021ea40c04c54b4fba68d3ad6cd306835ba7b5c6,
  0x16d84a222baa0b063e5894d2f4cd80cf6ae2ae3fbd43369aa0912608571fed6314b5408a388c04184a9518c126d9a335631f222a0a03210ad12a7d98b4d5047e,
  0x44785f62bd42760260a1253672cd9e94d26b253ec4dd047a99a3d4cdbb85c1d94a7aa8e3f3717a4c95963d312652d8090919a8fa0256d1f98d244c6024c5fb41,
  0x285f9a85e903014d682892121dd9e1cc570c25a99c3388f8780a4c266b6678732ba744c68a4264a2029b19e2bab442a863a081425253bc0682b1668525836d40,
  0xe70910953df2a56281f4e6bf23a5198a0ee498ae731269b5fc05217a8730b54258b5b09b15b84aca4cd5ceeb7b3c1fb654059e238bc399573f5014d95c4098a5,
  0xafa78849f43a8a7c259e33576194f6bf15b1e5214ae024863ea117629a5695398bf26a1aa3ecd4d99caaa3255662176ca1271d80886a03092958226301101254,
  0x4055e67862b3c7f16cab3993d404f51eb834d90128e3e990cd5a8f54244ac938496ac50f95d8ca52a555e2951d2d75b10198aec58a327c92d5a97c5354180a7a,
  0x2630147d3d0cd98a3b4d4845652b66a3a7aa321267b2adf34f111404e65ad114d880d25459583e6dacf9a87d4c4cd9ec24176cd1769b306028f9bc6698a
        ]) (by decide +kernel))
       )
       (br 124
        (chk 8 7 4 4 5 14 (p512 [
  0x54b2cc539849152150966d3464848ad509496569ccd423c95668fa4252219b6129b2bbba9f1d93819eae4c50193ad466a4253c735f9430919a5a9429126d26cf,
  0xcd9b8cd0ce3366f7dab91d33693651494ae6f159a92b4dd4f23a9bbeca78cd284fb9bd2484a9f5719b0110a4acfa2f57e1f52a1f53747543154b891424a78b64,
  0x8ea2247511b28473351d8ae1c52e2aac95928c3be0e3a4843c9e2629de627f9b85ac44fd051c04fd5356a4cb3486a3a95acb09ab84b4ff3719a84d5c9584dc74,
  0x12b53c57cdd492ecadade15e4bd65219bb0e3157701306b78a7a56c52cd2e9bc546152ba5884b04969fac921a96a069e1cd4f26c6694f
        ]) (by decide +kernel))
        (chk 9 3 2 2 4 17 (p512 [
  0xb54966e96b343352688a4602334a12fc4e6a72553de3276789ebc4fd3d4b509392eb1808bb404f543e7a1212c52f01afb2449d3d4de02788f148a264db3d571d,
  0x777e84b26c9889bc193b57109bbadf8766cdc53d7e4a87d09688a444453284a5a98bf58a15b091f4952859221a2158a55d430966a269714260d2b4f484a4aa48,
  0x98a8a96a224254d2574553eca24d3512783ad84ca12cd2d4c59e9dc24eb254a2253d77848b11e447648bf28cb10eaa7cf4598ae90962c97884dafd211774258a,
  0xbc5621eb2726d7e49d0f5183fa4a968b326ca0a5ad5b5eae3d64e2f4992569685d2f011253f92e5353120284d06ae87cf592404f126aa2901cf9cd4f078ad359,
  0xc18b0978c9eeecf2de4ad9e4c5354049a936cf23e2c5924259e67ab93144ca9a64cf1759a898c7dfa1d5eb094b8fd5dd592033113180a42ab3d66f5f21e3f49e,
  0xac99ae80a1e439273f50121e963c50940493a1c5a9e27e8fd84aad62c913d439fac5901989311dc5faba260c584bc64e14afd0a3628e64f50e0f27321dfb0944,
  0x12626bc04809ea294f55f8c55884ca12c5aca97270f549de27e8f13f4b522a7ec25623c4f52d509109939d5467dc7c0f3394d48f275ea7e89b0f6609deaf0f1e,
  0x212f
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 73
     (br 83
      (chk 9 5 2 2 4 18 (p512 [
  0x260234a2a8c9e32925623c998cbe64e594fb4d4f1324809e27cca47d9e31d47e7255d3f13f7e8c93c5327308c5fa6ca7901abbe451aee2131d3e53256ca642cd,
  0x858085baf9f67307686a7e8484ad0daad5c80cfeee4b0b9324e6f11726495a86a6e3a3249127ea6a9f1d1328a91f2b14daba2b352ee5ae7ea7ca5f2585013c43,
  0xa9be45c87ea4ac93e532479624295b1d1ea325365698a9395f438c958c4556f12621a6028a8c926b0911a429fa34c0515af9018c8993248d7895f2124fd5353c,
  0xa1c56421d2984972f362ac5f257c7e897569f2c9222132b92959e43b1642ab17e1fab97c95b272694f4a5236124354d4f495222a5938a53263a294c912a21499,
  0xb3c14af333e128e9572824a9cc79a1d8a2ee4abcc8e94f79cf5ea31458864a1a7ad653da7bcc5a9723256221250b252b1d087afaa711808c92d40b6b5a98e248,
  0x3c244ca957e4a92b2e44464e7cc049fbf50e9e8fd29e4d6aec1a22b5ad27dbe48d908f91091b4fd1c501124957c93294a1c7e89556933212224a95a26dfb3d64,
  0xe9929421c678a94b7322a133013d6b32b1724890e3e53252575529ad8a15b0114180a629ca5359648359eac540444a62c99ed3c474fd4883f54580c7457e9e9,
  0xfd14d4c5923d58b0129a7e9eb1527a80929a293d868c917e51541bbbe47ea06a562d5c4c8fd57d5b27af54c592133151eaa562c7c4058b2714a3e5151
      ]) (by decide +kernel))
      (br 127
       (br 167
        (chk 8 4 3 2 4 12 (p512 [
  0xeaf490a72cd588cd1cc3092d8e922c7176308c545532975fbe41ee028c8ab4a642668bd5342ae425e99a994b87d080af66294b1d7e4c48396ab917296aa67af5,
  0xfc0480a124a4b12f45c962fd15b9ec24ee162fb1f4bd17a9ca823ea145890a378fafd27a9cc252e404fd43b343f67e98a821dc47172549129721d9a2631d5d48,
  0x4f440c85292624c6829ec2484a52909299eac4a09315889912e63aacb105ac75572d496422b6911a4875
        ]) (by decide +kernel))
        (chk 9 4 3 2 4 17 (p512 [
  0xe4fb52541444fd4cb14f50bb62ad6425047aad4911f23795c80a52773c44294679858bec7da08f14f4fd3d5194ca5c9389735a1c4068227a67d548f3bd5d9b3f,
  0x3d6a5a55d49478b14b91728898ab50c55aa4afd9e84dc95453f51530f8311580922569252d7069eb14838b64385b21c7d98b3dcd85f5dbc56250480a825ddf63,
  0x3b816eb68f3385da3c77239bc232a69ad7367997871fa7c8693f5013e47da08fd4d4243551ea333d84a5d9b570ea554aaa3b012b5199281ba0852be5f61dc873,
  0xc735faf43168a9a9e2b1096a4aa2dd57a6f1093c4bd9494d507162f597877c8f90d7771ec5f14a8f0d64f519314ad1ed5e2251d2b5732ed1e2f5966707ca8ccf,
  0xca0a9b2528aa6c748ea9b21262a09315064b878090116241d01c3b148097a18b3d3a91d508629633d56c24508a15ea64808ab234a53ec95e22431d404f10ca16,
  0x50fa10a9edddf656cfd3e5322eefd1de1353036849f63f509406a6514f5424a393b0f1f4bb344249533962638848ec5f4b86741d455042eccf3d13297c385aaf,
  0x38fd09dbaa7abd09d48509aa97656dfa4b602c53d52f1f0406824566a405653d68b731acb98de2b8ef1f0bd23a91535f628a9ec04f55a82b8ef77236135b9394,
  0xa92bd80dd43d4f118a849ae0e232f14bcf5464d5313ec474ad9aa4a9cc545dd074e52578cf4a28f15051d516ea5de7b0158d4c588de3c6b67aa7a146f53f5876,
  0x3e56ab12021e32716b0767878a3a5e95b354043e50162d1541ba88c9e2a08f118a5e9eb87b78b55fd41bbc1c33cfd78a5e7a12ecf1e262892a12bd3162a2d448,
  0xc53eed2f13d45fde27c8f93c6124d4c8b133d535322f4c55aafc5153d6289d5e5e2
        ]) (by decide +kernel))
       )
       (br 136
        (chk 9 3 2 2 6 16 (p512 [
  0x92b22fc5fc066e8aa3e95a422ee43a13379ea4ef37aad4a096a7c851a1d5f10d4664eabdad6210978aae7d2d431d0ef9ac97d9e8a2a1c94a8c5cd0f594f70f53,
  0xb962a2af910e9e8af58858c05925ed1410ef962a2b0909faaec53260327799312428488ac257a64be42a58a639924053d31c4f6ef3717f27c393d7dc759e474c,
  0x3f50e4da2a097774767acf9b89b1870d297bb936cf8f8f9474b5ab3373ce4e2b41b1cc5ea42b7b14594bd3f59e58be4a685fcd462cf59ef1abc248098e5e8a48,
  0x5ac879f2359f6c54388ea037721d2717293bc4489274c4c55fa42f9678f1504b13e4af99ec5558f547467c8592992b231e92a099e8782f443bccfbadb15152ee,
  0x1fa1d457bf58a4550121df2f33c4a288713164a6e6e4dd2e26290a7b77474909215bd5f8ea633767bec429278a89f95eb5ddd3749dea18e3b83ba8e4f771cd8a,
  0x2b301
        ]) (by decide +kernel))
        (br 103
         (br 124
          (chk 8 4 2 2 5 17 (p512 [
  0xd10978afe0e29ab92f4278fa4cddc27c1d0e3f58e9b1925a9372d4a33f4abc2455e6e2ab5784a3296a52996691d3349bbf4a2c2428d6a9289aae4cd4cd5d8b21,
  0x99a6a52a91029d3f59a20ea10515ab347996abf848cd1435b51a1c2656a4e878a84971275e99a9d5f8bd152ac92e4eae479a850e2fd7721ccd51a442a59a5587,
  0x3acd16a6289905f9b8ce8cad4bd66a8c1dd6a28d3a1fc7d93293a74b55c93725d271cca38485c9ec6b17c7383afc5a9f68aaba809073f6a62d66a274f15f84c8,
  0x478ba7ead5073ec596628a90920298c75290c9474735a88cc9cce3ba3c62a655226efb55d
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 15 (p512 [
  0x8aa92859a334c74dc24848aca44b980942092fd648399730966a6466922799464c866ae4a51929129ea6a65fa40cc92aecd28612b512b3ec3b9cc9b4cbc6431d,
  0xc74dc061a176cd2f42f9bcc599c334a3bb97e971579e9429c8c992c9c4aa129e9273ec66a1251a7a4b4ad7a57d7f377883160264cdd5f0458087b2b5922e45c9,
  0x203313bcdca78a153ca3848992e5fa97669572d45693728a9899c97668b91f6ad26e7b0112efd648b2a84568b52b57212ecd19abbc249fc9d4224e9bb34a3548,
  0x291458492a17a2b34f3ba457e405092445694624aa2a4612bf7ea7a1cd0910939a9f554b44da123797d4d6aa969dcb093f19e0296c9c93a7e848b78870913d39,
  0x59a2544b8a526c694ccc46297e5e887508beb14cd9e8c58ac248a99a5545fcf51584c9de21525e90f3d10ea32aebf20278993311fa536caa98fd2b4993bb364b,
  0x526d9216a5194acd31512fd24e9b87326d1a19b8b26c17f164d9edfb350b9628c52b4bd1453253584df45f7e8c91a44d54f98a72404610a92b47a819ec69aac2,
  0x1933d24f1512e55ca33d98a14254a4acd24a5495b0926d930126266897274c
          ]) (by decide +kernel))
         )
         (br 85
          (chk 8 4 2 2 5 13 (p512 [
  0x931504c93164b01ac85f2bc8723a8aaaf2716b9ba9e56c43d3e2a5d8c92f4ada7ea322a8f80d649296a42a125da02184b510a578ea522e532b126e64c85e6f9,
  0xf6524762a5a87aa1c286e6adc9e02324592647897a3164b2923a5cc04939092669f155896b49cb54fd4f1394ae0e63d0428e4e69e9f150bd49ccb31d6a4c527a,
  0xa0c841161a5a9097eac5925d53d3f5414044062a50512b50573694a263015c8f5449f4438ee1b4be21cb92bdfab10b54798e3ba658af310e21ec515537a12ada,
  0x31c25d5a6584bc06eab12724052f3d18e2829731d6243ca132cad90d7c9e8ae2a63a9aa324dc7721c972344bc257212b4147d2910e15cfda0cf42b6ca
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 16 (p512 [
  0x54771927adad8380cfc962c473129648b1628ae2c4b656c42461acd3ccec71724a592528c958a5cd6282cd07f64933014d43267e879622c4f5278b53fddd3687,
  0x88cd5ac7b63c5716b1ceee6b0363797d92970999fa6e0a344a648e5f96228cbe1f3253d46698a4c6036b3ec3f4c9588b1505297cd3c4c4fb9497749cf58a85f2,
  0x35a7490abc19abd57eee2b98e5da84bf1092a59a5eab532252f90a111cbf7a8f966a64455297a93d4559b09529152bc114c6508ee424139426b9395e15cbecd5,
  0xf1f4f0c54a5f2a6d5d5e324315f27a86fa784cc06b2a323a8a82b9adf264ac58f27044bec7d284bf808bb45612284bf214a0c54bb7c9274d5ea129505f26b49c,
  0xe2ac72e64dc4a5f684a9546338fb13f48a8aabaf4669ea8485d369f210484ae4a94c866a4a50a327c9ad62a33b8f916144a3a7cc050369c3ecc5669625705f19,
  0xe462dad4f9f87d23d12af808c54fc95a4a4cabc3f4f5bb8de5fd3e522bcf51fa948b9212809fa92b149ca5af9ac88ea62bd31541bad3c3a9f2a794f2d499bbcf,
  0x1e3e0ec6697c096c5a78be7f1728f5190903f57e9f014f4588be575fcdc4d495a6b095787aa853f1ea5cbe47b27e2fdf219c7f0d67b2eef925d3cab94f7c92b4,
  0xf46114d8094d848debd1311cd3651a643f5362f9f226c4da64ee16c9b11d1f5799c6684ea72bd2e47aa642b8b15e9fc2b8ce4e67a8f8096f2bf0107e4c4f53be,
  0x3341b49d24479669
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 67
      (br 83
       (chk 8 4 2 1 4 15 (p512 [
  0x8faab7a881234994a45a98a57b245297e558d24c434c2652f51626491a2e5ea234b10d258d345899341358c14dbf44c549ac97e5b4fd2fe8294be69e5661ef3,
  0x78d2588c10d295a3c94e1ebe13d0f5bd3f14f7aa1b0110f4058a7eca461eb289c544292a5a880a2ac1122455ea8f24e47c46b3537caac4958a0d65ca34691298,
  0x8a334f18a866965a4c05fb290fd3c572284f92cb131555c94b45bb8c5324c3cd521c18f10923aa02fd0b5958f99cc54b2ab70daf89cc35012031593c4480a7a8,
  0x9a8c5a68c91930dad8b98082ccad018aa84a4a06285032033f19b48c9cd6404894d883a12b1259357c8789f33553451c943c4f99a98718c7128c6992dcc80d25,
  0x14d404ada035360c1f46299b75a9b0680a14434fbac9023150d
       ]) (by decide +kernel))
       (br 121
        (chk 9 4 3 2 5 19 (p512 [
  0xd3d46b1f27a91535afc7ab5c64a22929f3014e8231724716c770fe1f66e31ca53dafc3da3c4085e3e9ad8a4dca7bfc92c05110c58895e3351181bf48abe56299,
  0xf47a9fac91223f8b97e88d5ae4c649722e4c97e9415aa844a5eaf915ec3c960256c819fa7c92725d12cd066be4a7bf59e2fc9728d12c11f2a79fe7f8a90f3e4c,
  0x6292760d3440983297c88128c853e52924eaf08aa7b414a537030f6338815195ea112993bfc425423695e9766ac430e9b92992a7a81c259a44447ad4a528dfa3,
  0xca44ae2a929534d628629130921e3ed099b9f47fad453d154ac3fddd8aaf24a5ac0c94a6e424ff62a62a17e9454351524e45612869f75912a7e96a49c7dae531,
  0xe4564af93d498a227d11a1fe353d90f2fede43cc72fc3d97f373f87a8d4d70962866a14a167a94274b526311524a125e1a5794928450c9464a7e408fb88c3446,
  0x7a4a949423e6134b13a40cf450a55924d5095fb1452d6f93a1e9e85e3f97221e2448e5be4ec52e49392750a3d92af19a7d8cd1ac6099a9d16a7ca127f8a9250f,
  0x3d9ba1e15b88cdd0fc088dcd93743e6a3f5ff091f2234f950a5b251f2505092a484c9cd788893c45fe2b6ac9eaf99a8f51eb6f1ad027d558f5212a1274ad93aa,
  0xab5a8fd1fa9b25c4845cbf53da696a286b30115729648b57a8a966a742e66e9f925a594f08e304da25ad447aa5465152704b205eaf90c788a3493bfc93cd4639,
  0x434b92852acf0a6b248d84a1a505fa61da192853d2984a4a63bd62aab136514f549c8d3fcacd05564d4a3146c13259e334bf06d5caae2a11af5324cf9ead43f4,
  0x26c4ba4225d82a91094b9f24784d66f49285362854611a1dd115ca6dfa
        ]) (by decide +kernel))
        (br 127
         (br 147
          (chk 7 5 2 2 4 15 (p512 [
  0x5b2e025d4848e65ab3d978ad4c4f602648f9405f6202913253225262a45ea2a7012c4324c6535f632480abcc72d95c5fb3d6a29b3d1967a858ad545aab36735b,
  0x226b2d6de2ca5adbd832b86b31ca360d9e1305b3166bb799f9b18b444d609935c04c967d2c8490916d929c851a92cf4fc0b1ec9715c8399fb79ac1cd9e35acc3,
  0x16f1ac0f6912d6dec1abc67a8c167250c5335
          ]) (by decide +kernel))
          (br 131
           (chk 8 4 3 2 4 18 (p512 [
  0x59ad4c52962678fe53ca63f6123e447b347f4c92933c5899e54d7e478bd4250150d243797cd61fc629acaf28c4e8a35e94a6360d963c4fd1eaa0c0494a755691,
  0x6d96454cf0fe67c043f93d7eb24648b1225152b8f5ad95b1f27a9936f3f99c5e9ea2f457ba992ad99f7f4d90107cac67267d14fd18a6799b808ce7f3594556d1,
  0x5607f55b07015193d27a7d14492a8a2ca7cc954fa6a825ac04bd8f5a796aa0ce426525751fb414d45ce8397cdcfc18a7f5999e28c9d3d6729883187328cff6f5,
  0x8bd205427f2feb78fe971295e96a9b2dea68c5a0a8e024a4f95049ea83715ecb99464db3eab4f0ee0c9a6a6b2519341358b496b013d59759892b14c126af93f5,
  0x273095ac628c5649fa9cd0467cd498a724055ba09159ad7c848669eaa133989a6a82089a4265e6c9b46ca55b2b741252b11965e9eb3d6482e46d2f54d46
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 15 (p512 [
  0xa9fa202c5334fdb7b5c40494bf539a7b1e121ac7d858b34d6d731c35885294bd8c9ea3f98a911ae33cc53db247a9923d726455877c87b1ac7d214f550c053297,
  0x7b28f373f7d95b0ab42a061eb39136cf19a7a90b013e8d77dd3ca09f73f378fd2fc530fda7a976f60c7e8a75f16f5cea77f1f65587eaf47ea84d79b10a5a4a38,
  0x2f67a8f1112e4fe6692533562a31256292548515788510a3251f5faab9fb5c67896d95ae7c8f1454f914701a98a51aec519b01a08f92444e96250c04a3162358,
  0x94627aae964f410d9ab125a3d9e21e3157ea6c588f6314a53d4fea30f5ad8f527aae9e24b1519b01058c55013e9326b1823d4f14f62a589254547aad6029b306,
  0xd530fd59b3f373f2aa6796a7a98a2c47ad2c5f9253d652a0d3c62a427acfe02911e20b5649633d334a3808cb6284c9ec20355d1ab656d42424b53aa6c1cd0a65,
  0x5648b52eaa5af45e95b5593251b145eb2455a5264bd6034f11520264a84b97ca6a404c94a5ea494f56287d7e8f52ea98851b3d21929eb010fa809eac9099731a,
  0xadafc58ce4c909b678d64053918c378ae5a84ccfadd2c208ce2adea849312972956cf
           ]) (by decide +kernel))
          )
         )
         (br 103
          (chk 9 5 3 3 4 16 (p512 [
  0xd19a2055980a0e2f4c9928b384d4c938fb6694292cd498a5a4b66a94bf5f21f72d1f6f126eb296a25d92fd19278cf45c9f67ec047ea023f4bd405f262a662291,
  0xac28d8a52e2a52cdde24e4fd1925a8c9132f998ae60213a84b252b12b4de12f116a5ec064f1118a4c8cd29f253ede20bd62bc612335090994256662b25fa4b4c,
  0x2133180a56c7928f14d5253244d57a9ea265cb145ea27151012654242a8a90a5acd9cca42c61a2756a84913426728a84dddc639584867e96c4d3713d9bc25fa4,
  0x4b44da648523c84a5e6b2b0fd5ca12212c19e8853f59a4d454a0221466c052f7731e56404cd0cd9ac24fb21280b143357251612fd649591474f13da7abec94ac,
  0xb654544c9465160e3bb34a58a3668cd84a6ea618b6545428477a9d2493cb66b392ee17a9b17e6092f5f258c61ad0729e4960e9b23c849367d9329724eb5a98a1,
  0xb5b22a96890bed9a16d7d2fb7760d59989314b4a48855a946cd12d215f64ca4a9b25a5259a4da06a7012ca435154057a5765a4c498c2498a85492bb2daf852d7,
  0x304f14c486a8a4a98aa126e93a634928a5152598d4c31542aea125acd45a92e4daba92cb44d93151498983535e83e9f70d5085ad3d355765
          ]) (by decide +kernel))
          (chk 8 4 2 2 5 12 (p512 [
  0x98495952c18a8f215f26b5a92735c258c56b98eb59f851ab35b2c4c78783f6028acdd130cb3592b63a6e4ad97456b70906b809013143d6035928d219bad6bf11,
  0xf4af062c9eb23c47fcbcae2a0f5624fb6f0f52c5272e4fac920e5d6b6cb9bc51ab29c92d5c939216621bcc993ad4314f52756a2e4f52d4fa8180d4c8a87ad6d2,
  0x724092566ca95892b4eca4a495e424b561d3795c545668212d1aa8230b264a1727ad6cde52d6b01212aea9e2049caee93b2484caeb24ac62c954129a7ed2e522,
  0x3250f19287bf42e5934d26ebfa573513595a
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 175
       (br 83
        (chk 9 5 3 2 4 15 (p512 [
  0x11ea88a2a45672a0caca0931bbaae32434ae60215cc967dea730998a895b24c580abe965654b2025c864bd480d269b312962becab9d043d6b251a96a4ce69ef3,
  0xfa52cf580a6e22ab1ea1eb1f2c262ca497ea139a1e4dcc6ae92a7222a8ed3463d047e94d476922d672a0c84535412bc964da4a3e63ab10d64dafe56077c59f6a,
  0x62bc4c93d4488c57ca3a648c97a858be572512821eb1d3e6ee324ad4d91d1eb2152e9f01948c3c847c92b67b0e8faae3c653131f244ccf3e4abc84a233c67d5c,
  0xd24f5ad8b93d602264fd3d6421427ac4c50ac62a5ad0953c7ab244da9e3262690850b14f1adb3c485ea42878ac495a7e38c854301292256a13d5397cc563a8f8,
  0xeb98085292d37112569c86f4e63a494c52065212c52e536b23aa54284094a336533115944df23e652474f980d24668a39cdcd434f29e4d8c9898b2b148390d58,
  0x25254b89ca44c5fa153a2c0509669355089b3f46354d1392c7c7c9e22d945476421ad46242adcfd1f4c464ab64d656f9898425fa7cc8425c8925afce60c95897,
  0xd4e64d825cae268526a809454e486b0f3f508ada025fa14e61dca129292cad0d89854e92cd325371d06354ce64d4529029a92c4484b39d256b428cd254912954,
  0x914ac95a736521b0117229b2b89922a126a4
        ]) (by decide +kernel))
        (br 155
         (chk 8 4 2 2 4 14 (p512 [
  0x64a90253d253d8f966898c445cd4d849f6c7c7431d57062f47cddc8ea6d571528a426425dd0dac87aa6c1b558ab93147a2267c043b9eaa30eeab0cda0a5de71f,
  0xa35a880c94b544662a29013c48f2cdf765c596f5a443490c053659bec5e8e688c242e75980d76ee564c714a57539ac8c5554a55943e90935b252f1d3ce9ecf13,
  0x8a556022f4aac75014b532b28f9475390f12aea6cc70765928bd4441113b93cc7c1d95f60ae4467247a6cb3136971f6b584c91e578889b21251c445f5b0cd928,
  0xa3d36334bb84db26828ec2439a652e3e49909d5492f1d09764d046392ea084b7c8c723d92435313e5251331d58d644c99279c844b8c52d49957c45570126aaaa,
  0x444c91f34f1ea15264c751190cac5bc9cd3c73ac99a53d7ef30adb346686b4aaf47aa642126695d7a58afc64
         ]) (by decide +kernel))
         (br 121
          (chk 8 3 1 1 4 13 (p512 [
  0x8ab69591d80c256b27e398b128d094e6ee3fd8f154c8f92b2cd0bd669325fcb44b4c7adcac5ece49ca9a1f2c12ee96b2ecda5c568212b66b24b1264fd3d63e97,
  0x6936292a6cb52b2624ca5aa0931334ce64a6e0226341131a096a5299e678fd5c80a2acb880a2b31486ee20331ab89b18f15406564c4a5a7e33e5652e5a9cc049,
  0x5892a509ae9e5dc8a9097ad3d4617afb265093243ed09629ea7757d6cadb167f8809eaaf2b84ccc45ac867f8318a2fa4a245f2cf2629594b504fbbb95e8f1328,
  0xb1222a09f29fa8ca092152dfe1bc
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 2 2 5 18 (p512 [
  0x94849ccac7f9f2536933119219d13a689cbc4c54063a305451c4fd22ab2e1cc77c9f4147159c9fa28c7fd2d135265a474a54548ab1c8ad946698f2d98a659f4f,
  0xa4a58a1589695ec057622b4b44cc93fc0be17c0480bfcf18ed6c62a6252d13a29221bc9125b45948f540c80be4c91ea425f264c1e42bb559132b248946a599b3,
  0x99678c79c8c73fccfad8c741cc195e992267f98e83d2c7c99f2b8adac8aa265aefe5dc7aa0339272218de3199eb614b9ca5b150cd4c61261d2d1ad851ed6b4cc,
  0x99e7ca24448f6314f955d04a5b0e112f9325570989a645896fcd9415d8b0a62bb9fa96263095bc60a64448894cadebdb145295e9d13f8395ebb55844cc52b226,
  0x23e57214aff33d82206ff33d93210bd47e120d67cd24f547dfecd3994125a58d4c5897b012028f8b92f463404d3571963c962ab578cf3d467dec2aecabd97455,
  0x315d504897e9f2316027ac8455541a98f6bf1f278a022433547471848c52868252d758aac444a129c9093f63e7a9214e60ecd7f86294acf142cdbfc3a94261df,
  0xc5ad9418f939aaa1a3fd396695b47d7751dd4bb9fe4560e20ef933536658cf9587eaae234ba9c244ad017c8a5256aac74cd0cd64a4309679153f4f50f59ca3aa,
  0x6a484f51ff01066a25071ff0132e96bb19a889f27fb26625c48a98a7a88aa52f93d68b4b31e723248abe4a0c7432539bb98e31e2a8eb3e5626c9cbfc678c915e,
  0x8a9f4529426483a99ac5455e27c855d2e02162fd1f25cc551f193011525694a69c7b58b34deff1ea5b4f51eb5544eaea587ec1d4b44d1fa09494a59b25357456,
  0x176f91878890d7c911
           ]) (by decide +kernel))
           (br 171
            (chk 9 4 2 2 6 20 (p512 [
  0x997aaf7f98715a2c5365794153556ff19a559fa5d89b7f8ab26e22cf3b92d0eec5bf47fa12a0a222bcff7e8ff28deb4d202648a34850933d114d8ffc5cc58f1f,
  0xe6ab2fca307367a3c14664ca5017f99c36176bf4254b0eeaaaac69dfebdd0535262d3af6cf1362cdfe334c9a0c06d76f1463c4568cf5357665a3c7b26c51592a,
  0x98d959e2bc9b21212caeab136318d7011363f4a362c8f26ecacf63e0c98a820f67719d3226e120f7072e677808571fe56a1e5d9dd5660d3533e424b580d259e0,
  0x5871a28caf4b6aa25b135644b5f24b5fe77558952c4c90d633abc8392566a3e02494991ec27f254263a88a6c9faf2bfac2a28809915eeaa40521c5a234d4d53f,
  0xf5ac44b59360ad3392a8f1dc809fe9b92ca452d071dd6a5fc9b4ad8b52e4b656792b1dc9291347857c94ef2955aec789fa2c68a3e5079f9314fd6b4ca1217f25,
  0x694552c669dcc780c949a935516523263a23acd434ee63c2536cf1361b8809ecbd4784c9ec64a3c9b1534795e318f701339253fc4ae4a5a95333a3c771fe9b08,
  0xfcb587352e4a5f8acc74ad51ca451a6a19331a2d9716594b9a56c71315560e959555852bb2a03090a64c56a6356512f17870a6a56c55966379bb87fbc56b20e8,
  0xac8388f808b9ace4a2129294bb6aab6528b2914594dac4754252e5b79131c88a2b3729b5e5c58555ba8a2b272231e02bcdcc96a6abca937f7f8839feb34ad3f2,
  0x41d13324c89136b1fe3fc51bd51d15f135494196a
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 16 (p512 [
  0x6dfe324ff2e6cf4c898be4c9a0cff062229b3f4273213d936404f5a991526c4dbd4a33f696ff1fe3fd1164856bfdfa24aff7a8578be51bfc3609effc3aae3ec7,
  0x419f84dd04fb15c3593667a5bfc509664daa6429469f8b3136869669cc8559809fa29e7fbf4a7cb696cfad92d4a44d911265564b59e3e6830122262a2a6786f2,
  0x4d89ba791e26ca31f74f7f87f937013f6634b678992153923a515694e6428aaa6518b54749b9f86f2d457a5be4379661ed36242ab2429b35898afc7726ea6485,
  0xc9b67956a3a9a3c95a3a22a7ec94f5426524558b54dfe1f496be43fcfa48921245f2ab1f29b26296a8c5dd21c58a3b9cfc84966136f951d4c136c923e3a88cac,
  0xa4e6b7417f85e95c2b936598ee1328c4a5779b1361ddfe2ec9b44e9a598ff44d92ab9f9130c5ad8be80936f919a4069aa58cecf95884a6c55a4ab29ff4b1155d,
  0x63352956d772ca28b252d57b751293f46f1b884b344b672f133d3c54c7f88e734b6781ad419faa7293ba8c5952d9aa022b68088c7726d564c4a692d5acd56b22,
  0xa11e4cda989093e57091299c929596624c73e0fd3c5e8b4b3e37489493368a3fe43251fea7adf2d4db3c52d9e0af531ecb5b562457fa986f54d6b95b3d36bf0f,
  0x574d935125acc049aca4e6285552de314bd9f9adfeab08aa5267a7a960bf4b2544946e52cae7b0aaa3ac530484a272b0a689e1c6e77166899bd5645466a2a5d4,
  0x1ec571762ecbe102bb1ae9e2f626304b5202
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 127
        (br 167
         (br 169
          (chk 7 4 2 1 3 13 (p512 [
  0xad7146c71767c841d666baf71e2128aa02cd32466be692819552ccbb325eb3917a64a027e8c917af17acc43d87b63a4abf13d67941335763245ecf5ae2fd8f2d,
  0x504a0a7a18d664ddbc78b3c668b127f195067
          ]) (by decide +kernel))
          (br 158
           (chk 8 3 2 1 5 14 (p512 [
  0xd9966bb268235cc931b293cc81cc69afd292908b92a4cd262c53d8d79285ca53215f5250755e9aef10c54c96b55272a4b263a25292acaf1171aac04b8cc69af5,
  0x1252966d735a9764d049095535e02529322aebd1464e57acd495157886be4c4bb3466a0325648a4a145eddd6562d34ae899a488d65a5a2c452962c518af12e22,
  0xc44e5315ea922ad7765b2490b145683aaae96af44898584b15e2243096683356635d8af14064b29094d250319a6f78a124546bb14bb40556335e6528495e3071,
  0x3ed391568a8755e8b325cbd66b
           ]) (by decide +kernel))
           (br 88
            (chk 7 3 1 1 5 11 (p512 [
  0xb450c5524bd121aaafac8a72f94563a504c8ca4cb283037ecc4989092a5452fccd809e22fcc727313948f118a78c54cd15a5f99b01a08bb06d4560375485af25,
  0x47455b2d491197ea85010f13f696504fd526433f16a2d4f94062aaace424266ca539809394a5f2425f
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0xeb29a5894932a190c059233c48652f909994cb42e652f50b93e6264a8f51e24b6e713cd9ae44d4b42547151725e87acb515a58475714cbd54d18aad90c055697,
  0xc64c451cfd4a0ef2d2150319a78a859f1d4c8a13c4cd17266a5a2e4fd3e4ff150fb94a9ac5a083c4fd4759e7d1fa7a8cd3c513486529912194a630925a848969,
  0x1f235cb4f14fca5cc4c6bd7d87e8c517abba2ca466a9739848c527233c543dc04334a344cc618b2d214a122b6b6787ca5afd42496bd47aa5b2144d4b290cd44c,
  0xa947898f67ade3c4789eb75486e611b01a5aad4707131678a535cbb3d8cf14667af44c59ec58e8a6a5af9252ad3c4668a17c8bf78a1496a628e8c17ca94429e2,
  0x28deb93f9ec6099e7719e7e9e25d8f18aa6e26203153f4456e245556bba599a226a598c52d316291d5149ce2d4b3187b2738b52c66cf2125c87d314cf5696f48,
  0x9304678bb56d529cbe44958af118a94bd5564b4424fe5dca5662d456a72bfb3c5360294a74bb4d8cf19e244d65d8c12729fa82f90d631a9af1559fc7e8ab2cc6,
  0x2f2eb782b4f967b04f13cd36252f50a5c057a5c87ad2c8ec858a6b11d3cd8a07d62c8513639fc4058a78b3d567718a6787e9ea2d283095296a33d5a2ec5d8d2c,
  0x7b4db1c3c894a9435a64cb2b642316263c4bd6b9011295965a84b3c0f58a505e27f0bd788f3475093d58b3103ddbd4ad709980b1d461927b31cf34d99c2f47f6,
  0x7a9924a4f556cf614ab9306264a4f911d555f27f27eaaa5a4055ba6a82404f594c84ad99e7ad2d565f8fd62d091fa5ea12cf518a588ab04bd7caac648c942a06,
  0xfb324f307b26d4b212cc3d4a5c554aa3282c9a4a4844adf4751fa96d06963259a6f14a
            ]) (by decide +kernel))
           )
          )
         )
         (br 159
          (chk 9 5 2 2 5 21 (p512 [
  0xa1628aa5c4a6aeaf14994bc457a92225422a4912847758c045d992f9a095722b530f62bc3b9ec3f18a58bf57b35dbc5092e7eb3c6791955480a332535e0d46cd,
  0xbd2c4d70720327578296429749c429f3357d828d5d7b2bc50c844a6eea998af50baae95e92bf4465fb150fa629157d8c5aebe5320a6318b31be0e6ba3c319dd6,
  0x88a6b5d0b335d93250b4b26fac9927c3911ae94d92ad5ea3d4b58b53aa65250f362ac44e9573d5138392ec97ecf4678de24e7a9e2bb35d1e3b8bd0273d91e1ec,
  0xa08f17d8c92b64a474fd3d454c056a52535474fb15750c959f21326575215164a255150aaa5d2762a2afb57435d8b25089b5d014764a5ed5de24e5210eaf15a4,
  0xf13b78fd18e4bd7463a272518ab5679154d52733cb6a923f87f226ba5a91567a64aa93562867be5353f56325c1a8cb0a923d60252d01628f11327cb0a949535b,
  0xca9b3529a9a87758c9d6a654cf0c9314f1809193f4f1326524a66ab192e0c7aaae5aa2620329b9aa62827ed945ece49cad4b9aee524f56b901838d75ad2c6ba0,
  0x6d13255ea127a6be53120e6b8d7b7ab6f518b355a8f93236b15b98ad44c6de9ad05fb4b16998a96a691913ab144c8e9768090162936f9ae9652d2b14654b11d7,
  0x855ead47aa6235c6ba4afd3d48cce53523af91e27c8de3e4637d8bb4ca5e2a3149b1f298a4afd11dcda5d9f13262202c77c9e2314f116978bed419a9294556f5,
  0x7584f30bd7c93507d2b58b255748aa5256d045ea65e231cf922a5ec951d54862c068a5d1553c57a64ce49287d5bd15193411368ca64bafd13a4a99e0eeab628,
  0x283
          ]) (by decide +kernel))
          (br 169
           (br 156
            (chk 7 3 2 2 4 12 (p512 [
  0x724b011f31558884af4c92aa49692cf14641d9eb5b7dd49a9153d60e2f5ae5bccfbbd2c25abd495e2554f10a378a3ac0a136f0b584a0377668b9444f1325eb3d,
  0x10749c5ea9b011258396ad595b15b5960ebbb3d156697f56d7
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 19 (p512 [
  0xd3f4789fa7c87726c669f26f658f13e4ad3f51226cd72eca35acd501202609e27ca92474d72bcbb66c948eaaa78a4a8f8cd19b71a0c9c808fd3e6969ecc532b1,
  0x3a7e8fd5aaf66aa093d22afb146b514b7c98a9eaf66217a5da63350de57ad4b79768fd064e224a33e43c6ea66a3f352033122b410f110acf314bd839af3d928c,
  0x296832d0914d98a479014baaf3164862a451d202a09e3251ea6797b310b32bde28ca3a42662c983cf41deee6b87ec74ad224bb18efb146b50cb1e48916cc5849,
  0xcc6ae33c5157b91166519faa2dfc5c9ea334c55eb5c4b9092d480b357a1768ea5d9f57bb8cf22235bf42ee12cd2baf5109ab96a5999f252ee3392e2ee4bdc4fd,
  0x298af478a027a99e4b541a599aad04bb3c849bd7a424f52b54a91282928c666b5e3ea317a2f6622e4f509747d9a62af5ae1773524b1d1fa8497a7899e80d3467,
  0x8dbe3f4b10725c3b92ebdb79091e260a62669454c61296d957b2968aa64336028907626a672025b93a0eb56782f662a0c053535c9a94ad589741d9f753f8c7a9,
  0x2a426e64556542576972be4e5cd071eb791719690798a3315bb8d750484a2b350f522a7aa54bf80cc6de50561334a0d5c17b013271eab95ec9c9d312ae25c9b9,
  0x82245455965a9383f59f3551541c8a5c839574b8b94d880d5d7a31c9292755d7656cd5011654659eadd1462d06ea4047731c67c9f3ebf25ab2a6a0f58adcccb2,
  0x10993b3ca51ae23b013e48fa0341938a4a82a69ae5ec05153d65a24ebb196a5232bd9aa3c7707b93a0ecf90747d7a49d92af1aeb2a
            ]) (by decide +kernel))
           )
           (br 165
            (br 156
             (chk 6 2 1 1 3 10 (p512 [
  0x14522b415acf51325ea922f4cd7c8f9649eb872125a976b589b1468a9eede3263e324f155b5c7ca6a2cb4d6061245682202b5157093d6df0720256cc93d6eec7
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 17 (p512 [
  0xbc84a8576c925a4b527a2c04286ee2ef3d5155e518718aac59a47c52a3c7728c6492d7988ab155631663014449699a6ba2a4858afd22ac12023159252be56b41,
  0x293d2b461e7a2aca58493d4cb1498a7a62ac43267a41c5758b3d5b57618b314d6b7772923e512848c5988c5969319adbdfa243090975d8fd254a96b97193a942,
  0xfb44c3d51a3d5f34d1f335988fd31d270cd5d9af3558ad435c6baee93a95e2588b5b36d71ae6347749c478eed73eaacbed342ae6af91314b55694c0498ab6f36,
  0x1553edf23e62a8fd365a3e4c515ecd1192128cd953d678f962d5c7e9f288dbe6a3e47ca123e66a3e6228f1dc79a8c7a8f996a129ea6aab0f29697f01938f949c,
  0x64a565ae9072f70b3d2ca838f931df745bb9a33ec9ea2a84a0e7dcc6de32283bd480ae27a9f6c2971a6cf47cb474593dac9088fa35fa7a83bc86221f2aed5d6f,
  0x39462bca31aef13e45899e7cd566acdbb8cd4c4b49e77713614b2d4c49b3db5edefb2d288a9a535293f53d9889e93d94a9afd29acd84888c54f509744576679f,
  0xfd64dde8b0922a669e23e5354f45a5768fdcc28c84a0297318f78717647d479f22a2ec7b9aac64e6b8a349c51893aee2af90f9aaa269e9e251b14c90f94ba8a9,
  0x1b44bc854dab88cb3cd751cd59a15d1aec59497b3118515d629d490b36529acf4838bf6790765aca594f944d345953d9ad25fa4043ccc9555fa80d5cb8aaa808,
  0xf91e2589963e65a4a42c6b73d27aadddd279a9134b51fa6b342233d13d6297b8f22a889c42f66b4d78985649317c95b33c67aef2140c65aeeb2d345c55e2b519,
  0x1fa58b15151ea7ecd48cd343f4f5406624a65a66cbbbb9714064e
             ]) (by decide +kernel))
            )
            (chk 9 4 3 2 4 20 (p512 [
  0xd4eabe806788e6ceafd4757d405924064a141b29126b3cc62aed033d59a3355518a990c0aee757e92966d047ac44b4c96ba50490b2aa29ea92a251da4dae7b57,
  0x410f16794a58cd464a4278d35facd165929326755a2b6cda08f58895d2d2c39eb1d1974d9090950693010a08feab1fa7aa94cfbbad39b1ea7891d1328eb15092,
  0x3f5624a4a6d051d1e2f5b9c941ed622caa6a3b8392858d6d4da0929535ea47447952a52f4d719657836594f6b1162c9849092c462d052d798b2c95090f3266b7,
  0x50456d8a33e67a0ec514162ab6124c8425873ed04a0a9a992ba15b2ee8284c84fa96b24ae92d62a6ab57e9ea7518a2924d4eac547612485eb7d1ae3c63a324ad,
  0x28f901464fd13180d056217583a82a6c04f98ec942ee3262aaa165a6c7dea4b4649e74123a96c4602b523223b01908c5495012f57e4955281c268a2e4b13255b,
  0x1968cd5c4d755478c7cc798f62c2419a78d6d8b412125a87aa625ad7509bb8b57ca4b4d9a866a5b013f47c96224e5899696b36028f9bc4045ed5652968fd4068,
  0xf43f5625ec992a58a7c8a96099a2f6b180c9478c7e822f27c9eb251f27ead43e6027aa4b491318f9fa7c99f80898c7c4cbf5113e54a264fd79898c7cfd3e5574,
  0x523e5e22ed012aa8c9eaa142490c948ea024057a49509aaa3279afc839ea5f8f93d632b5a6856a02f119f5251394b345f8c929262b352118a5d8c55d532bf94b,
  0xdf6b5cf73e1e27acd44d49adf435bec99789eb3d27a7dce6d211d80d24218debf639192fc94c068a0f94649ec059a8f2fc579dc7aaac1dd56b15ac9c3d51db5a,
  0x14d3ed4528a9099b0906366a2741139575351659ca6ab5aa8cd4550940682d717f7e9eac726a2df353d69242478a131d3267a1e27dcd46856f7885da3
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 121
         (br 167
          (chk 9 3 2 2 5 17 (p512 [
  0xcd342863a649f2325294767209e825cc50cc4fd2627ed0563590cf629824688d3252a589152e2fda0d2c2aeb9c058a7aa8c475ea3d7263f4f5203393acf6eea7,
  0x7ef96094d3e5036487c9568ebd4770ee534d793cd858992b9294fd2ae509f3290ee3f4509fa2050ac5324d79b67901282c12acc90fd1fb293e58a64b3f4e1929,
  0x94a55450de26e37ab296a3b57678271ec4c87b84a044e9ae6f359415db34ee0de58d6c3f2ec3f9761f90167f1ec933812d7acf10113b34677ca6c49cd6869411,
  0xb5c9e9763fe6cde314f52ea7cd04638ee0f0a3ac9bf4e4e493aeccbdd47a9633d202aca7a5148aa4f4b84a4b29c7aac32ec93f99a4e5691fb2d25acfe5cde282,
  0xcfeb78c9162a59fcbb49c1eeb7771fabc578776b94b9b835b1cd764880a9a9487fb79775905dd5cee9bcf484d2dea1dc264ee6389df232456d8e95176b911d7a,
  0x9171529455769a969015143d5af3d948f52c51d3346698e819cd6cc8b163eca594e5f1e2b45e86b93c0431c5fad8fef51294b54160bf4dea30f656ca5d5c63dd,
  0xf562334fd94833a1acd3f73631c3b88131c5f35d6d6f08ecf0f5102779b8b16b9feee1ec3583cbae5d6f202424fd94b3f4e4f4a54b5390fd6694b4d109669fb2,
  0xcf1bd031dcc89093
          ]) (by decide +kernel))
          (br 155
           (br 160
            (chk 6 3 2 1 4 11 (p512 [
  0xe649364b8988fd649f37718a57ac9392eea313920536bd3241a46b2ba5d9a26c3f5fc04668c9808ab6290149cc535ed6334fdbbcf4ac9312249728d9a28d8b1f,
  0x2e451bf4b1334bf0e
            ]) (by decide +kernel))
            (chk 9 3 2 2 4 18 (p512 [
  0x51254da4e35d27b2d34b2cd4215117ea022c4976493593b3ed63ed09404f510935dfa7a98562dac425fa7a96a4259a4e58b4dbb9213145e90a2060290b363b3d,
  0x25272652e2c4589f692bf50167925524993147a98a80a2365192669116ba4eb124e49d465f888c069249c58a4ea32fd8a3f12e1ddfa809924d64ecfc7880a6cc,
  0x8ccd52a3d46087ab04c9b2cd6421028d2947aa8c973f4908f54c4c1b2a9286cd59a3f4fb0a392a228696b4d58c7c5364e53579425ae162fd274f5405362c57e4,
  0xb59835ad4b0c5a68fd3d58b5aeaa5a4fb2d7112ae9632657cf8c3a123f40f070119e6294d5545ab3c55b16b2424fbcfd6eef6f2ca3ec7bbb8fd678fb16b771fa,
  0x52729a1574d849f612e791658ea9a7b2ac9390c478ff1e565271924bc2447946350fb4be1d9f01c184e53647c04ad92e2fa4e4d6cacf24e1624e91e5780e0d4b,
  0x657256a6d1e2d45addd270cd2f4bbd36b240a230156c336b625a6d46cf18a7d9ae3d4c5808cf3e4894356562e923d5739c862b5c730fccfa58a6c073e1fa88c7,
  0x8e97539ac902888fd3351d2b9114bc04b5911474af5b02f4ea8ea5d5d215fa26a3d90b554e59a324cd6253947603094d90123a7ea54848cd254e69728a7e9092,
  0x3069b2b8acb1565c7becb58a2957593270725a6c047d9114748ea66ee939572b288a3a2f6137749c8ea66021d4cd47484a6a8ee2eb6262a2c34cd12166a8afd0,
  0x16aa12c256b144093a889771fd5b51911479094baf42d58a4955b426b290aac238e67c84bd64bf5e93f5ca663a19a58a8afd139bbbd4a28953999ac90c92c6b6,
  0x28c5899288ddc3fbeca594b7a99ad70ee848fe732fc559624d8b12f435d623f518b11fb314b5457d83f6aaa32c52d4c8f52657e5249b
            ]) (by decide +kernel))
           )
           (br 147
            (chk 9 5 3 2 5 16 (p512 [
  0x499e95a59293e43154b9699ea2a3aacc0494a3a9a93567c25463e5622eea694d3aa3a2fbd67a13d98d045dccf1bcd633cb11626792467a8d2e5355f0940d9b57,
  0xe50144464932f512ac730ebb8de4250167a8c27a6bcb86b5daac39abd6a09292b142b9090d6574692b5f4a6a227529aa1bbbd54f4b2021795ac9994bd418b019,
  0x7d92d0de7146509a092d88a447ca5a929eac7212888a0abb093e6ee37a8f2e19266a454524ac70a17c91584a5c809314a53d4061213c66a84954ca8d9e0cd8ab,
  0xe2cae4651108f84e7c7c925a0a6a889eb451f2a09255892a556ef6928ac396928b55bbe2c8a99a7aa123ed09a690988ebd7644484a4af5292f918a92d0431612,
  0x1f6504594f53599f6b80a8c3d53223d6a3e6b3110af0a3a0b34e23ed923252e3353a4a4a4a4b6933df2b11771bd125dc809bcc7c595624abbb3e224b155dcc7d,
  0x304cd0c94a59a8e9553ec2ac993899341acc04b093522b4166ad2f9
            ]) (by decide +kernel))
            (br 135
             (chk 6 4 2 1 4 14 (p512 [
  0x517e7b29c7333833b171e2947e1cd6b63c645f260a22132bf98a128cca498a92a0c7f160ee53bf51f0cf3d4d8f92523155651c248f8a32af0699bbd5c4a6b6c7,
  0x4c862a530929c669f2993b88
             ]) (by decide +kernel))
             (br 159
              (chk 8 5 3 3 5 15 (p512 [
  0x10f98a9ea6b09998e0eee3eca367b1c5591f6b8c70fd3e66a80aef5d1ae0b17eca4cf5096b525f3694c8d721a7e98a3268b014d5211018e8cd37ca498c7e8357,
  0x844c5fa7cad6991316686ba2bec6695ab5bd4ae2f50347cde971830f2770992d9565b51dcbb061f27eb14f53b8fd324f90909f6b7453d4f6af25cae37829d2d2,
  0xb54347ea7a98b25564048f8ab80ad4f523e3fa64fb51ddcb9b4e325152624843f6429ed359a60bec0a590b34bd7e91d7c8fd64a645d94b4f51daebd6ee11acd4,
  0x2109688992b1129808cd4f569ae8c9928fb32435bf4f5b5a6c3249b58a7a90911324bd485faab1394a4ae8f888c04c9a0ad67d95d0b580d044cda4b7bed361f4,
  0xfd3d51d1524049d60592cd193
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 20 (p512 [
  0xf894c042046f9ea6b0927a80c76b6475095551f2028ecf69a17a51c04fd28a62ab2b198b349492d4a55eaca42404c566866a52733790119b294852dbbbe68357,
  0x35518b14050d579314a54d162242c9a6a6b09aaa5acd2127a901b4c767a15296c34b5262c511952531949294050d0bf3162894a6a628d55917d319ebf47ea1a8,
  0xeab6bad8d70f65892186af24d6ab091aeb5a68c93d496d6495dacacad6c50d7608a57a92d3d58b29182909218496b4dbb9d488962534cf33a6a5f14d84a6a535,
  0x6989297aa1b7713562a1aafa5864ca51daac244666a7aa02b523b2d3368a5ac60912424c52948f92ac9468c53dbd44d93515e8cc24a2894a6a3584e0c2129b35,
  0x255f5b7cd345aa124269a42486a8cbb21aafa5b366a47511202a6a229aad65a193294743e4ab294b1608b1485931919257ad60e64695ef53f4eb4b26a404a725,
  0x4d2484901a587a98aa712984d2c84d24e6f917c7a8f526ca3a683d697294cb366263c425ea3d58b291facf21252d8a5d8fd94d251f067c253147dfa3d9093164,
  0xd8b1326829726a5dd7fbc8a6ad65a3156d4b531a0b5c485ea7c9621f2f547602334fd4758a26d9e8f8fd404572530933c534894a4fd43473bb95b6bd2c35d8a6,
  0x4ad312842b95d4dbd54115d1eb19538cd7
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 103
          (br 193
           (chk 9 7 4 4 5 17 (p512 [
  0x50ee638bf274c95396b1d2222ed57325f27ea9b352273d222293114d5f327ae8f9064cc622a70792fca5244f188c9ed6334fd263015249a91d4d6e6abbe64b3f,
  0x738e9f2334f917a5ca6b1c868e656a02bf08ea8cd62ad1eb529a22b01424f188dac4888097cab23e3b2593cdc222a7898bbc760247489aef65455f2474f99396,
  0xc2480acb1d23e4f1f277066c74d8b5bec891f2734b8bf16314f115980992f90a95a6b2a59f2b08a35adcc51911848970fdf76f1f62595631d3613bb8f90a4e44,
  0xb2612162b2bf4f118f4460248be43b87e2f4271d7d8bd4241fb651cd7a1930150c764a3351d0f14d4cd434893e6122031d928fd3c43bbe51d7da6c7c9cc5a856,
  0xa022f49aae296b24a5a5a48a9301162f188949514bbafa4ecf4b4a0220349436ba849e25a67b5b8ec9c7ea2a6682963af117af91352963acd162334bd2863a7c,
  0x88acb24bb5be6a2bab92665b77abbe416b55a6ab6b4a6aa29775749b96884a4a9b1e2b9ddc4c535668cd2f5e2352767b1d17a55c4255653d6d9219266a1357b8,
  0xc394eada6afd3c49e9729892d143313160213564cf5e35726a96898c26ee4b51161d354947ea1a2766a908a323cbe92e2cac9618
           ]) (by decide +kernel))
           (br 199
            (chk 9 5 3 3 4 18 (p512 [
  0x34ab929b4a5ac5ba89a8f18ed951f21329c89ac92a1224af94251e94894ac5579f07ccb68a3152d3c63a4a51d435099ca8c848cd12596a9301193097cd2e4f53,
  0xbd9cad34f2fe426ee33529a7be46497753eb25fc760e02b369464ceb917d620dd9a12b0147956b30634b95658cac7c894d3ed29694f78858bc45152e2154559b,
  0x7ca5c969f6c7a7d2c7c939515499494519b2d40c7d93d96a066b28eee1f3391f3756390d212b489ada52d8ea6c4a53daeaf295a1377ab9095dc738f9094ad770,
  0x6f2b63e480a1a889118cad509a290953d1d10994a237b16984cae7b5713d849452ad097c92d2135b12b84cf6ae256b542464a6a42623370bd84cf64e2127e9f6,
  0x28484b936c980c75154a68a2f4b33ec4059252c767b4f29e4d89b958fd3e57f44d8e41f3e42496a334f4dc334c926e029aa226b28d2f5b0c54d42da4b8ecf66f,
  0x3352f092d47899a7c84c4050994929405f2334b9a5a484134aecb1d4566e4850124
            ]) (by decide +kernel))
            (br 136
             (chk 8 4 2 1 5 15 (p512 [
  0xc6128e8bd47501be8bf579e84b94a48b14ad0809e27ea5cfa529369915762a9c3f94ab522a5295a23c991fd7a3f56a131fa55e123c54a18aa724f0948e6d4777,
  0x2b2b49b58c549aa2a49d3758d152da58b0a973f4b48f827372aa4766eab84dcdeb6f91574fd72f19084c5f6aecfc5f4962653611d6737058bf4f14767ea71553,
  0xb2a6b619f884a734dad8a74268a182629e25564f3f127a6d6c5a8fb2d67e95cdc5aa1345ac927182988fb575f33f8996f3e426e025d93784a26fd24e98884abb,
  0x59a6e47ae452e6217a8a95a3c67b091017e993319b85697298bf4f1aba6c98a1a8a8a5456b22f50d4057e2b478cd6972721b1311998864cc4aac9c8ea6c
             ]) (by decide +kernel))
             (br 205
              (chk 9 5 3 3 5 17 (p512 [
  0x1dd4a7e7ede5e4c13e59f41f26139605498e9af0e4e4a7af26b4ad152629ca2b4d1572f509668bb8aca6d62ab1d2e6f929af113d4b4f994d2c4b6528ed5eef27,
  0x3aaf63b3dab92d4542ee624c54f8a884b34fd9e87cd3e5b29a5ddc92a9ebcaca94880e45759c8c91e27c8ee7e16c9fe8c1c57935ac5091034b447672a4a9ee6d,
  0x1f28ece47e8473d4b98f2d080ca4f99c8a79edce9e5545f4ad2d4642d48397eb22571d90d3c53d3194a1a5eca7ae7296363b3f0a72eca31cd4f668be324a508a,
  0x94dac5563a7cad64a5137d8f95cd13434564e70347d4e2571d4a58e5a5153c4fb434564fb435078e9597ccc49ea0e41e6295af43f9467c939477260c9809fb1d,
  0xd3c4052b454cbce69ea59213367e20ea4d64bf67ea615792a2a233495a4789faa4a43579ea564852b0857ea9f2e63d3ca48abb2331a7e2d390b316dfa3e58f3f,
  0x2528fafe7cb0f572f2454fd949f29e9295a4f9a48265293e6635965c65df28ed2573539315a49ea72b4a3b492b373839395258e96
              ]) (by decide +kernel))
              (br 82
               (chk 7 4 2 2 6 12 (p512 [
  0xc9e87925894b2494a42c517b097e84c90a51d3c81a5686cfd274d44549737788c999b29206cf8fd92a568a9f6f12ae3c4b128e6aa2c242148f66c34aacf6a71d,
  0xb4c953d9b8d14e648fda78cd2f4c923c2f4fb4890764d56622644cb264ef118a8a8bd314c9215fa25cc9069aaab59b0927aa7aa61327dcc509263152132578ca,
  0x2155a4ab34b91722
               ]) (by decide +kernel))
               (br 147
                (chk 8 4 2 2 4 16 (p512 [
  0x1969254fd2d53539788f92721e27b25eb266c24951093c59a4ac4b1ac95a1a9758a9c29d094dd9a10aa758ad42ce025693726ecd3238b25a8c849095ecf6ef1d,
  0x5766972334aeaf58547eef3d849554f4abaee4e4abc266a234628b342ac68a7cb351553ca4589592fd725252228a5ed657d5260228442c0caccfd094d6aa1930,
  0xfa43486cd4c5b29222d5454542d592959774d5e8c52c298a8a8528abdabddc66997a7a4a4889aabab5bbcb45c89ccd5f28a840d9b6b455e219a55eaa5558b351,
  0xb2af48692bb2d5cb79092e49150cd4454a7314992d5422657a0a32a56a4caf59a257692e34b848a2b3498ac365ab8648b3297653257b252628ca02cd48d4c4b8,
  0x2e50922a4e52b
                ]) (by decide +kernel))
                (br 155
                 (chk 7 4 2 1 4 13 (p512 [
  0xcafb4f1652f6b23167b7318ed5dec96314cd5cc66ab32d0a7a6d3525af6571d115668cd989925cc66c0549ac84c57b0159557a582f4ac8a9429b2aa95dde6b6b,
  0x3252b4045a8c998a134b192acb344dae68487dd165b35121c6aba57539b2b0214fb299a5eab7594f6e613c07bd82df55a
                 ]) (by decide +kernel))
                 (br 171
                  (chk 8 5 3 3 4 16 (p512 [
  0x1a9caca422548566be4514c5948f95eecb1d9f94f2655d54cac97d5669eaec75352bb29968c51faaea021625494e5192e12a7b345f19a8088488acd5ec767b77,
  0x8e9f37b56d92253555a6d731a7901202a6a8b1d2b281a133595898bf41eaea7ea06a7131514fd25a9f0919a90a565ad32a7895cd49ad1612f9a5866bf4286028,
  0xcc4a4b349fd94f99297b405559ed3c2cb8b53d9a5f94dac8f8aaa3b07464465559495b35a682c59b015fc096cd80a1298d568a334284cd5ee3a7ca322cb1d4a4,
  0x97af14b63a9b26a90a569290d28acda7a1210a3f5591dd3217ec4a1612cd19290a3256a8aa11fa4648959555669e2334ad1dcc784c94326022caa2b34f97e8c5,
  0x4047e866bc63b251fa56480adf31928325498090acd5389e94ea2b25351595c6962f4ae12564669927e
                  ]) (by decide +kernel))
                  (chk 9 5 3 3 4 17 (p512 [
  0x734f61d13099aca26978ec0e7e3351d0fd64ab233539788fd2e4f1334629e2fb94921564cd1824ca5cc77cd3e5a44ccd1fa78bec7eaa709226958cd25a9e3f77,
  0x7303a79151333954d3117233533292e65cd329ac744a57289a1a9a9818eb1c89a7286a622e64dd966a26af9406524ad733c464ecab9d749aad63aa119a2a695a,
  0x8ec548699a8ed140fb31eb38b56e3aa69294768a28b299eaf47e99a9e88498af9474c90fe8e9013e52e4a58ebd9cdcc668de3c4c9166cd0335fa4cd66029198a,
  0x3242cd6f52e924f5454848ca8b4919b7383898bf489acaa4c958f4f1f25cca71f222662c74dcfe536b17a2f2f9426aa2ff032f6a63f4a1a58ba99286a0f1d0f1,
  0xb4940c3c4fd3e549accc47cd14524c994cf69f072a6898cd44d314055bb7959515395cd2b28a31d195a5074952ba4ae74da79314d5392445966266a9253e1e7e,
  0x49391655253d98c76fb4f4be1c1f75952e7e47539454a4a7efd1faf908ece52b5894775a7b1c19a5ed25659a99217b55464669fa772ca5e9931dbf8a728d1d23,
  0x9b23a4099281a534f136454c9514813e464dcc9ca5264a3b490cd3590a56c0e9e2e67b29c4e59a4e9fa62840a84bd949397c9a3252a4a1a7ea066b6
                  ]) (by decide +kernel))
                 )
                )
               )
              )
             )
            )
           )
          )
          (chk 8 4 2 1 4 12 (p512 [
  0x495c9394eb7a6a49d2a518bb4667f1506f3d982658b5495467a8bd2852a49d3f4e5312bc06b20af5dcad3f0a995a7e93ca4bb84b4b995aee4e49d739fc0696f9,
  0xb50fa54c2562434490d726e7af509b5a93b015395d931105c90329b78de26cb9808914a4c554863c9c37d3e2a2b68ca2a20603772e65deb7275189398e5389c4,
  0x45808a74e5ea87cf449de22927eac53d1ae93bd61252d0f3f4b15a8f11272d85e599eb0906bcf4a37aad47e1fb093d4a5a3f271763995e26c8098ad79e927136,
  0xf527437c04bb31432d0780929495fa172ad28295a7e3f54301baac486976539074fd
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 149
    (br 121
     (br 143
      (chk 9 7 4 4 5 17 (p512 [
  0xb19a35d6a619f78724ebf9277d9611bf0f9b24fa79f98924229a8e882d351daedde8b5735cd3cfeb64b4d7192618f52028195c3d457bba4f9b4b8f56bcfe839f,
  0xcd6083fb0d92fd589ac57a3ac3aba4467a1215396b4d474cd14e6199b292874629aa728a9ed772625ac3b0f364a587474a526a8ee4f4e20b7d1aeb55544ba52f,
  0x66bed2e2aeadbd42be4c6794a206a525d9228af53f5820b9bcb26bfc86b67519214156d72f532642a1538494844487d3ed720cf4724c9780b3511172a28c9cc4,
  0xd5c5a952d719340d9a33cee4fdae5730e1feae6b99d3617a7735c464de142893b8fd2b8f5415419eb2450b04a3b3727558a1334669575f0fa636beadd04404fd,
  0x8ab156d73f55b25ccf2f905243472427a91d3a890bd68f8740cc5ac2506062ac55a3aaf26f0e97af93c7a89ec3a4e24e671dd266b8fe274259866d33c24d3267,
  0x720b7fad9294846795e3d606cd44593262505297a95c5a857c84ea314b96684ca8aaf7ac9c2495d2d59a574c31fdfa505ead70572ad321facd7d8fd50736979f,
  0x42b97a88cd1494bd5fa173451414a55f053ec4855efd1035eeee67a6d9a1624cabc6795e124cf2bcd22b9623b2f22d59a9bc987335ccd223410a2dd60a8aa234,
  0x3394735d9b5d067aba7f875a9f7930cd0cdb0d7d3fa0867b35f6970773c95f3ed8aad8f53f5921726496379464fbc9a9c478c1b287f588a0a074528a2837f4a6,
  0x89366bf4f5af8a6c146293b7bad82d5414a6eeaf9fb5c6783bb0d1e6bd1c5a8a5578a6df55607d95c4b578cd61dde7e32cc3a3c9c2e60a7a8d393f5719658d1c,
  0x17d5592d57b0c57d5e4f99c13e55ddd6a0e6ab6189d324608c9be
      ]) (by decide +kernel))
      (br 83
       (br 158
        (chk 7 3 2 2 4 12 (p512 [
  0x34854118ab97ab04558b4be501b09292aaafae70907d84d2e222c280c264257c2be125593a88d847eca64ac922a314f5242c921290be68e9487ad1e4a49e3b45,
  0x90b5a594794a3c55df2818f9297154e5035c9151318aa223e6aefdb08476af09574abce6522c3572aef593b14a4a228094d455013e6c230cc53e65249c93a7cc,
  0x1352c8ae4493aaf5528f2
        ]) (by decide +kernel))
        (br 142
         (chk 6 3 1 1 4 10 (p512 [
  0x16b215048f285352060e2592054d58931505454a9454c45597298ac4bf7c9ea0fe45c55030f9b0922fd0f97ecc5275060ac5
         ]) (by decide +kernel))
         (br 147
          (chk 7 3 2 2 4 11 (p512 [
  0xb67a4a574fb5888b24a609154958b5d80846a83052551533b210416ca69aea9aa0ae5ea126579554c643051822359ef54547ab168a3148aab25891590d35f347,
  0x20a496825ce6a5a59b5dd930113551505b2915a697d42545a0bd47c931515ea9a9351117a98b5d1924458aad2b29aa76035729a9a9355060226b493d62b4f08
          ]) (by decide +kernel))
          (br 162
           (chk 7 4 2 2 4 12 (p512 [
  0xa424fd809013e47da1c950af82ac68e2aa2c5167cc1494d2e9e30c51eaa7dab4f930642c92927a92929535459473d6b27cb14a585adccfda383e6127ed1d9325,
  0x1152e2a0d548ca3c2aa98c843ea9af9505357a8fd3d692c1252ad9f
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 18 (p512 [
  0xaac29cbe53a3f43ca42444b0d1dfa82c0443a7281b14a38fd102b09a4f95cc55561b4c306761aca589112333135e8e2869efd2ae80b14a797f1529e84be652c1,
  0xefd41490a2a0c35869682c55fa1d48720a90a6561809a54129a7ea2af95c8f535c7a8f545943311ea80ce4909fa3f4874162b6526a1acfb3a88732542c327c9,
  0xd4a5a424462a2232134a82222f518735808c32c4c540515828992542ca3282c545f90190a0a6950461a06b17e817599bb81758b3ea092c588fd16214ad14d909,
  0x22a28464ae4ab849255f5eb4baf880a8f25454446eea3a0a90bd60e3f5394d46499ef535c2b6127eb16ae1726b95e7ab146baaacc9eb1918e6b8cf51d9325a7a,
  0xe52a9efd1fa42559389093f55b2564ac42b62a3e4a5648c56b94b484a595d90a82b97a9493d435d9321147849eb251f28a9217a9156b8ad242f513862c56ef87,
  0x2d2c466129564882bf457a0af52fd7207d849ae24b59a4a82c990ab44c4f97e9475854931c98bf4bda927ebe4af99e83ce62a1fac72ac55b0cd792909212ad12,
  0x22848fd21dea8298f15a597e2947cc148294a991f2529474e8fd64c5293a6b21c83ce54150bd642b90f584a2a42503122fd5f88b203253c88b222838fd274a98,
  0xa98a8405152ae126bd7c8a9093f697471f2678fd40e2b4f92b1440e2a4247ea127aa2c84a727ac643e5fb15829091d4f51ea790fda3a1c9c9297aa131914d7ea,
  0xcf1fa0dafd8190aac87d09f989eafda595241c879c9594e4444f5a5af6425012b2f9a3863c060ea11428398e3d5fa9907c9eb5952d4240c934cd3c275864f98e,
  0xfd4251912f594844ec14a683b7e8a590ab23ed2582ca4
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 158
        (chk 9 5 3 3 5 18 (p512 [
  0x7492d35f25350564a4c4150115f452ae2a84d1d624043e59a8aa0a8519a7caf4339014263a649f29314a57509295164a95a9728a9b94b4dc763e4b145a7d9f27,
  0x5c4c505506128e93f20498d5d457cb147cab28ec552622a454fb80b350517a455574855ef90f5405058ad168e1562cb1d9bbe440541535156681f77763eca4fc,
  0x21af862c25210ad2c4c58493a5ca02cdab97721282d5e8a1292c48366c24f54066e334f5444a28d781a436b2be6bc967f1d1f23d55652e2a137acabb6b5cd315,
  0x4a451d07252b1404cfa5c24a3d659242465d7381a7eb5cdc40613296690926e9f94a4eac49fca44ec55ae296aea523eeb347a2c94bb9032076105aca5b0ded9b,
  0x5849ea30d03a3abecd1f255433d1d9a8889333deab912d32caad5e12a2b264337147a5afa9ba06ae97b2aa6bac64341058a23097c9375654726ef51628ab157a,
  0xe7d8b0b34c1324a52b464ad68e101aca0a2f7093edf3478ad149f8fd554a3d84bc8e75740e127d855df258c2503618fd18a49abe96d5d036b8f93d5011af2915,
  0x7cb5cfe2a3d54d9092d4247eaee83c552118a8acc45896a8491a7c8f98a91190a4c315fa80d1ec2132848fd4056261c14a3d2c6b9eaaac8652ab16b57509aba7,
  0x73612627a8bf5743f58a25d7364d5d0784a060b1296626bbf4c5608d717256893b294acd1555c9aef50f584abaada7f6d3ee432915f5fd2d62a028194d1ae4bd,
  0x6b90128e51e126bbe464a025696a296f928efd62c451e48511222829054458620b11b28a3c54cf7cc242d62b5911561aba334fd3e5363f4f9528f93f55d58cc5,
  0x1052be60d2d3940c88862c1cd75a95b20298d7ed3151557a99b210f98a99a3f4f9484b19883f4f96096315
        ]) (by decide +kernel))
        (br 148
         (br 167
          (chk 7 3 2 2 4 13 (p512 [
  0x582905187774951d66d146195657a1224b151777ea126b22b5bcb863c559f4b18a66a6e6b94b1fad731c335ae63d94f58acfc678b8a84566ee639eacb8aaaf39,
  0x2e4c5066c14fd3d596c3d1c67d9a2aacd84a335720a33d1d84a323062b5d15d4751
          ]) (by decide +kernel))
          (br 159
           (chk 8 3 1 1 5 16 (p512 [
  0x74451562ab44860a7e888cc55922b452b31d62ac48ea429b8b12631d32521619374868240505ae93741d1592b348a915aca22292adabafd0bf7ec56624568ac1,
  0x2d8aab0c3bb90e20a90b24c54985cbd462b0eb6494c3186c52e68eaf0fd50afc234f564888a3afd22af56288ab15f2a50f51eb1562a424452164aa441d116490,
  0x1013e488b2461bd498a6c3d6224863a18b4b8aa8483a22115445fa9cc14aea8292d
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x17a9558e94d51c9098a8ea1357ac8c55f965206526aef50cf1979f84a927ea9a2029365f0f1d4e481a732566884bd4153097a909acc44a3b0e88c947ac669737,
  0x6856d14fd1fa82a125797e3f50555b0c25501829fb5d1fa172fd988f5ac8ad18afd84898bf6bb111fa7a8fdc3898bf6bb19abd2c52985b689ca4ccf2026793aa,
  0x3133d922126ba8afd11ac9609313168231498a8a6598afd454649fb25589093d58d196c17c8af514a13d4cb2fc3d561578af262589b4fd53484d85871522b256,
  0x16d9cda430e0aa2a62a6a131d0849ea7517d7d30e0a1fa90a84b6ce6d31120a5f9494cc66af5b2427e921bcb0e849614243ee9a8297f111fb25628f511290b0d,
  0x67ab24a28938297efd8cd5c66945484c0962ad242cd2424448f19a9b2aed245632c311184d7490d068e30d09212cdb5ca29ea4256d525322acb119cbf2bd8755,
  0xcb0ccf272b489daa90967d42b97a84ed547e8fd4e6129aa627ab2498931415faaab043f47ece549828fd5fb1622080c84fd0d667ae60b490b92b60a62d163a18,
  0xc6d256461b0e15e5c95af5566f75553545506424564acd0b18a9052f6cf64884a8afd31582161829fb2166d74528932c5591af494e60a182334c13e6ab05a287,
  0xbd9fa989eaacb1464aea5f8ad534b1acd14aa8fd649f3211faaca2aa2b04187093e42bd3265a
           ]) (by decide +kernel))
          )
         )
         (br 173
          (chk 9 4 2 2 5 16 (p512 [
  0xd51d013d55948622674cd5147ca8a9bab2c58e9012bb11263216787c9ead751cc70d74c6c2be8aca63615f6bf6b131475fa7ad7498aab450c535d4582d3e2b3f,
  0x3ca096b45668a299aa0c24fd57c6299a9b9374c5fa2853133e43578e90757c51df266c255d31e6394a2e4c7516934f0fe51612aea9f4b8aac419b315068e20b7,
  0x6496128f096692e2fd47aedec9b98e4b8774b9090916b2d60b2103ba5c4672cf21251c67a230940592628c3505112babaa4228ac3a5d1c98a72c57e94728f053,
  0x4651120b4b19b956188ecdcc741511ae9015ed19a79051ea82ac2b90c3a5cdc4b897a585764c644d92e9b98e336f71d848668cd476124451d4ca6c5359a9f25c,
  0x5bed7c7ad74b0abe31e6b4f8a863d1d7d29abea8e8398f5f2c2afa6b4f0cd3e68ea7d158a55c80a2a98ae422b094c68e83d843d4fd43a033788d2c88a3a57d57,
  0xc97ec719a90cdd4225b459890141c7ca62a6c145860b1162d5caf9094168ea6884ab33726e2f5093f4969fac93bad3798c9091458498f470714b54d51ec24c53,
  0x925c979a2b362a4e42ad86bbc551d62c1c638c5186d75f4c728e6393135d73778a9093e4c74048a8afb158f7d5163b4f0c19099a26c95136b523a7ca22b9358c,
  0x8894d8ad849718a3d484a957d8ab1c3162a30cbf17a66c54c5a2d1c6397d5091e5e5212
          ]) (by decide +kernel))
          (br 163
           (br 155
            (chk 7 3 1 1 4 12 (p512 [
  0x1928fb12155916c141c96be4628c343afe0248484bf4cd35d634b084c46965847c8c990a23772436b2074f8084270f2540c90bf563931863d58e56461c26e6cf,
  0xcd48490a8aa69f38719a2bb09908fd81ac4c51ea7ea5a3e51
            ]) (by decide +kernel))
            (br 85
             (chk 7 3 2 2 5 12 (p512 [
  0x746592424c32358262860bf44abd62a193013f64b450b5424ea22516928829f4a14c431caf21e2a297154fe4a60b160211961a0aa0a1292aeb4518a65cc5fab1,
  0x11fb252ba60a3296860c9d034feb23f49898632711c5b1c4264a7ed86961fa92a9a82b1d6190c045a4b498f4b4146ba0afd628954842950e83ae5eb1520e4b52,
  0x3d4292b55048d82ab31
             ]) (by decide +kernel))
             (br 88
              (chk 7 4 2 2 4 13 (p512 [
  0x21f4b9585552b53166862983011024ebe482cc62a41559484639363a95e909f25ab26323e51531501849030fb15504608bd7ca2b4b5d5fa1ad5522ac74264b45,
  0x72ba5a8c98ca2298a9e9d1f28095d4847ca3280a43615c93f5358f15192668aec9c93a12c963c941f260c85255071623292d769e4e8b918e8932d4f98bf45a9f,
  0x2bcbf24e428cd48a968953c5759b61045a54b92b592c
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0x55f4b081405f6ae8bd848bd32d83598a8910bd7ca02c53d4cd0f95660233e12c920f419289b0cd7cd553111566972c3504608cd9893167b245a9f284a964345,
  0x965ae7f25b0b3c25af93045dd06ac95e5fb0c809317a92d52df23e586cf8c898a02cd17ac1069829eb911867d9015a8cb40d4a3e50132cf5548fd3d4cd569614,
  0xc7c58b52b54f26c4dbe48099a7c9377719a424aec9d6a16b27a78b521c3e5015a8fec326d1e14f7cad28741d3a63c549397e3e59b352d6488c96393a2fcc757e,
  0x4c4fd1f3013264361212808f94641acbfa5c5484a621875d52dea2bb7b8ac8482a327c91e1dc9c425922af2753dea52e2a45509486ee2430546890d2d5742586,
  0x2fd29a15950a0288b0c9a96aacc9d8a9899a9d1368489396aa5be5014c8f9528a6ab2c52fd86b9202c719aa58fd1fc50b1d16575361f29932d7ec18a85c9f2cd,
  0xc045aa0a30632848c190b2716c724a5ca623254b56484afe224260e494cd4d5033f492c26020e29524eb49f224aa6af602cd14a278b640488a1d862d596c526,
  0x2a61a02c17e8c1648528bd295fb11494ac85c952c32f696af8bd14b438fe44b04c57ea131515e2b8c54c809d2da5bd521618c12f4932647a98a750af93bb8c5a,
  0x10117e2fef7151fa62d5c8498a2224f19e2a5f91557d2c26caf3e5ea9899a264c93d4af80c84a7c9c14b050d753e
              ]) (by decide +kernel))
             )
            )
           )
           (br 203
            (chk 9 4 2 2 5 15 (p512 [
  0x5193269e42488927a6bd484a4e92b267220a7ace48923aa6d3e638b6391d2972d3230948488ab28e9016699123a66be65a16b495ea64c44cd4650190d966ecf,
  0x84d5d5f8290549e024e62b31c58c3454589871120261d34315eb1d1f692a1280abe8a89320f4b57c7d98692cfe2222af5a685cbd63b9915d52ebe226ae1167ac,
  0x304f93d45a9fb8b5caacd71520e8a915206c3ac8f53e47cc550110e47d2e2220e93c569a255192626b29f154063a20357454aba5c83a232714f93aaf49081986,
  0xa78bbb4f3f13faca9682d3d8e1128cb04528c14aa42f529e3e5ae938c108f5297af56385e9329d19ab14b8f94dae450a327a8f9414fd6291149d8252c9fbf58e,
  0x905475415354f07f9318a4791264c944fda793a9e8b639771ea8499a90cdc84a9a82d3d0e15f5f0b9d06b290aaf375ad7d22292a434d2be84d3f3e930f583b0e,
  0xc34592ed3d5d7f23b4f11dbbcfc8e91dacb3e889115de9690cdc52d3f88a123163a5f60aab0abce572474f5334974866e48557a693122462a6267a78979f
            ]) (by decide +kernel))
            (br 103
             (chk 9 4 3 2 5 16 (p512 [
  0x52babd8fe971117ab1c7a985b5a9e5aee7278a826361292b924ec782d942859a88c54aaa6280bd6421f36505cc15217ab1cac9777ca434525a5660290cde3b3f,
  0x1193d64a6a6a84d2d21bc9012925ae02a7d64f548449cfb888b9c471f4b29666866c76423e65b57b2cdcaca627a864c9cae9872d2bab9c9482bd6ca16b6129b4,
  0x19135536d622cb152f16c72323e62a9d2ae4644163a8cab36529abaad69aab315498c521d86b993d3c9a84d6d6bbd664e969112c32d41e969088eb3453d3521d,
  0x6bbb986c79c89f31c5c98ec308b4b91e25c8fbe8f530d8f77a5d7cbc884ae52db2880a4c9b2763a404b2c25151057a9923244693639451865ee9a30e6ac7439,
  0xb57c7d2c23cc761897126c7bb84798ec326c9718e4bddef65ed8dab88398e7ac55210c33d58f0355c96a2b3512db2cc69a23d350b2a0e4bc16428494925e2ab9,
  0x9ab96525a84c9d071f6ae939b288f25aacd74c33ed8f110a5b284568b2731d8640515ae9f74dbb88f27c8725c4b2023b14da2a1377119a2a1230c4ba6a5fae6c,
  0x4648c9599ca9ab912d82962c716a18f1da2a7225ac3a6de484a3a2f27d475318c8a5969611315560a90c45359c8f54142968a63b0c909059cad69b650aed950
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 16 (p512 [
  0x8f21535ea424b922d2566884b352f5f2ca80a628c827d494c59b27a285dd0e24f05555f2c53d5560a57eb5c2bcb65ac9c66bd57208ba4a5b0123af563d3e2a93,
  0xb4f43893a3a5ca8a7aaf4ac9ea7e88d82961515f24163a28488a64ae9f68b132f949742c51f2294a2a02bd11e5cad48b20325a696b8eb340e6c75ca12579ae1,
  0xa437711e9b11d4b91ecd35839b14cd5fd967e2d69f2bd2d4fc63cc482ab25fc6466c269e13b59484cd40c83aee7c9ea66888a42c91fa92b14cdb2cfc7c9ea84a,
  0xb36ae424893e43e4b93264e81ac43ed2e84b34a692e7cafca4c866e49cf93d42d7599ba8b1d2eb2528acd19b211f6aba0e2434541d5e4c52e31531638c53d48e,
  0x911474b2e9d4bb984da7c3fabcdc4785720a5f9fa41e922f51d2ae9a732bd8e19a88cb5394244ca13214b882c1d45534a6a92c90c5244b95abe45152e4756a84,
  0x5045163a9a91d425213cd5c9a
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 103
      (br 131
       (br 169
        (chk 8 3 2 2 6 13 (p512 [
  0x5475868a9ee0b14e8be93b654d60b2553515109525927aa0b1d93aac51652a59053367a13c334f19bad2322cd5d717298482af695559b658e882d953952e2a9b,
  0x9afc7880de128f8ea0a4e4174a547b34c123a66982b593837438f194a9c334d658a0a8e97e595251263c53592c144784f49a127ac764e04f93a4cbe3b094bc50,
  0x127415290f9474b5508f54154a8f1824259262b1c28452942c518ab5338853c4c927a4c939f2948bd1e2a5418f14
        ]) (by decide +kernel))
        (br 181
         (chk 8 3 2 1 5 16 (p512 [
  0xf69b637c95b4c6232713d334bf2229b62c7a93d3d62321aba2a445153e4446023e9f2f5bd8f74857ba29152128a9873d1e359b187ac855929aa2a4288be64f37,
  0xb25ab8a2df424288d36d25720aa6a8ac7bf9794c48aa2255df2f120ac7afd8c909591019ec96ae15792cf6c628ab2cd5212434d27aac8beaeb3d5164a84d5c4,
  0x4144f535848b495448c75a9054d547b2b0cac8b2cf555526129b1f2aad164b572928a8ad2aaa4cf622415110f588c55031f345a69974f5590f59ea0b1127aa2a,
  0xc453581d7c3e6435b0c949878c15297a851652a6a0ac3628a4bd4c15145098aad155a2a930513a53be59a2ec9a9ea4f535618f54dc249ea0b591ea81cc62219a,
  0x161101a69e224369aa92188c0c90a8ab287a9e25fca47ac14f9aadec82a221ea4256d9e889a4c8489
         ]) (by decide +kernel))
         (br 163
          (chk 8 3 2 2 4 18 (p512 [
  0x92524a5ea649f24f094972cd8e9ea88d5c13df34b0cdab94b27a26123d47ad2cbc8c93d51184d5d4e2ae96b34f552dee08f554ab84a5b5752d3723abfd164a9b,
  0xc25a1ef6334ab444949acbbc4c87818f53c421e4305a5a9c2f50e58453a1cb0d7e9661896a74f10f578c44a2c74afa8b29abc944b4ee3352daba2a19b1d444f,
  0x6334bb222ab8487aa3d87132065f9267b8fe18c6724c9624cbf3dc5f98737033b0e428ae2d168719a788f1bc87ca53215151d618f53c4f919a7ca2a1725d8eb,
  0x9bcbf908a114c6314a509ac5163a2e6429684c8ec8f1ae064a549bd884dee2a8b242930a55f91e56a0cce3d5294443c4ee6096a4a68a514f141dec9ec3173a5a,
  0x2fd1124c3d4f15590655c4f3dcab9ee8b49c242c58a7aa5a5f8c53d438c252d8e87a99a6920c0dd8a6092a56
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 17 (p512 [
  0x7399b2b1c4561211627b3480aa5158ecdec618e4b1e28a9153c6229aa9c3e4ada2af11f36188c2489a12c58f9334f57888d63c942c536898abc25257caae975f,
  0x17211117a99209b9e90f11848909eb0544509cadec4552194c0c9e905325ea4a53dac87ad655581c967222290d5d4d115485864f622445257cbc4446723c6922,
  0x30eef9b1eaa491d4444dbc6ae3e65a55c90a5a82b0490dc4aba5aabbc8ab33488bc537ca867425118adec7aa028988e95590b0e528891143c0e7a4c49ec245e7,
  0xf1bcaca4462b6924278a1294d5c172cd3263a94c0c96aaf25a49014b4c5c846463a7a85faaf21aaa9b7b9b9214b49891196a429b323771254753690a5a30efe,
  0xe4768b55ad83141b55c9c5397655d655cc4545a58c3454324cd22ec71d296f9135888938e91d55d6d299bc2430d11818b2cb66219a78b0d093e48897fbcb2b21,
  0xf554c78e9114a51d0c588893a14f123a9a95a3fb36d296cf490d149caca18b29474ad4d67b55ab893c74c54445cd2d3d622f122255cb59ca3a1e255b14ad9e98,
  0x56c629aab2b2a6a8a9aa9e965154b66def5b15a3d5599496a3d43d673652935912782a5b4d0fe90cf6224c5452fa3368a98a7ab58ed5ca488abc4c7ac9451268,
  0x228ad34226b2a681a496c73c622a71454f63a8285153d82d658627b592ab1d53d8ca594952d358091131d873712d3d539417022cb1da2853c75374e5112229cd,
  0xb4aab352
          ]) (by decide +kernel))
         )
        )
       )
       (br 146
        (br 175
         (chk 8 5 2 2 4 17 (p512 [
  0xf9155aa3e9747292a39093d64251cf588830eaf0919288bd652525850f5a4c0d3f8eb1c8ea2235909aa8889f3094553fb583367b091371119a8ecfc96b1d1f37,
  0x592fe2cce182349565c4692aed30910982c453627a7c956214497ac25210f11e2f9848f188d8c214d69b53d5c3c5f2909294da5a3c5134767e07cb0e1289a2a9,
  0x13d11f534e48acfd4b0f94f47ca7e78c7586424f13350115678a52c3298bfa92a5b1e4f539389eb094848491d1633d78d8c94a3a909
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 18 (p512 [
  0x50c8a728ea972726cf1bc8a3c24f1c58c14758a4e565b4919a6c144c8cd414b15942c5423350531d1e9b84ca4315e241429ca982943094b496a0b1947be6af53,
  0x50c25f21ea55a55758aa3ca3a9a596122b28f7cdae4ebf96958c415824158e56a5267a788498e4754b4d5094564e3d6c68f9b9935a4f127a2d28ca3d9a78c24f,
  0x939619f35784a2a4567e11547af4c97aca5471470c3abca429be613359bdac64d2d45461936f9478a2b04a5a8e51e322d280b35053d63a52d0520b1d23a62a96,
  0x13eb2949b48f54a5f216961ca4f98ccd478a929f9275953f40cf125280ac60a29b4790ab21e2c59e862bc57f11ab87bc54aca2a808f1564f59e97f110a798a29,
  0x17ac467e13f5258e78c147a8f53e68a40e9211e713d5454e482aaaa29dcc71864153d51726b4a6c56a8b4f84ca4609096395a515f242521555861a184ca53747,
  0x89553c58e5368b27a3b3ebf9653d42faab31d8a596aaad132aa8cef928a9cca69e314a4a32a3ab48f1861e2f58aca47d93d3dd1ef914762ca5b0aba4f58b1f4a,
  0xc5788b1484a647c448eac2639e301058e2de329619291eea2a5a8f2129688f49956c92124265296a42a2bd537570c714efe93d3c9e823ebb053027c8cd4f54d7,
  0x54b7260c3c5b1d4522682a23615967f7f29211d4659b0940581c99f20b69f1563724c8291a7c9054454d4753ea77891da282b63b0544480ac58e1e2f92acc70,
  0x165297612967f0a1444a92ae963de6eb52aa22b273dc931867d9267bd85557ca3b45054be511b0a527a9e33f0f161a0ac725a909f29aa3a89848613
         ]) (by decide +kernel))
        )
        (br 136
         (br 175
          (chk 8 3 1 1 5 16 (p512 [
  0xa3e4b15e8a5a7af58a8a51f3095765b311e251e424267a2129ed8cce55c2aec77d1ea53bc49eafa67bf8fb4255740d3f47c7421c975ee128197bbfad64854f13,
  0x1d1e416d6870bb4e5f25f60a5750e1f243a3e9627e7ca96874f62a23f5d7889d574b527a4ea6434ab42f90e7c99e4217c78a6e531f29719d3ef52ba2ef7d5867,
  0xa4a7b5712e6394e568f92c57218ef13382652162cf4abddc8f18f651bd8d8b162648892857a56a6c42982318933
          ]) (by decide +kernel))
          (br 199
           (chk 7 4 2 2 5 13 (p512 [
  0x49867891e81a9c2429f225421f31d4d6c245921c599eae44c872c2b4b1a2c369636f37710925a23c79d1b1779525e22b5494d6c3570a7586af93938c35fdf747,
  0x8b3d788aacf6c22fc53948f11e294ce478a53492526074629b273dbcd5c12d3c696774787944d8b21d9317f78c0c485877b3389b4152d18653136788fc1ea9b8,
  0x9e90925d7b9b81e66e78d2c78a3eb0a6f0993a3c7c9ea1
           ]) (by decide +kernel))
           (br 71
            (chk 8 5 3 3 5 13 (p512 [
  0x95ad3d415262ee573e482c9c3753816b33af47c8b5a3cb542c3147338b6930b5a69032d67aa735831d7af1324989933f213377d94752d6367c7d9f261cfd3687,
  0xf8c320a819e35707cc24f135cded61e43ca2e8e1e29b9f67725c2b8ef6b1f296d1d373d252b0a065949f51cf928eccafaf59395d9fc4c3164e9b98e2e47a972f,
  0xc38a9f3471092e4c92e875a38ad314568c67508e31912a5bb8ab49c9d0f11ba2c8197c1e26294e69be8f145ddd863d4b1aaf611e24dd1d3f050ad27f3729d862,
  0x1ea7ca12c3084916c37a878916
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 17 (p512 [
  0x719e3e3d478ac24ed748b4240ed195c95b4f5e2a70d6c71e24b67a2b6421e2aeaf24b106c31d9016394c41716638f129909213614b536618f131d8b33d1eaf7f,
  0x29ba38c30ea17e4e80a3ac920a13e75286122935902f6b51e42f556d5c4f586898c730c8ce2c9bbd863521bba9c5662a90b1c3d531b5aba4c5f6539f8f11e34,
  0x3c54e4f94c52d05b28ce5f84994e6714ec11195e9217aa65e24058b3c58e14a42c7535b0c9c061305425caf5e23c501629213c5ea29c9f29b0c98929485ea96a,
  0x35b5950142c1478a022d2c520305589274257e2fecb352429f8f513225d569bb1494a0b650774dc9b3e9521dc7ec9848995e6b2416633db58f54048e8627522c,
  0x525987790992149f31c6b2598612e4f92cc3bcb147a9864ca6c2f284ce53f82a6a1e3094fd219e890a7509295322a50142a9ca618a60a749fa624c4f5139bca6,
  0xd67f3d24ebf1e2909eaac94e6f6b12782a0249d21264857a860c15011869eb149c90593a42f5bc8ada529ebc4aca525cbd4b2b1e123d53114a4b9870904ba94b,
  0xba18ef54055b472fa6354dada03399393130c98a14ad10193a63150fa988ad5f642f528f3d0577a9e2619f624ef598898a4ec53d5f2539f830d3a78c84ac9ea3,
  0x14ef12d5134a4875ed8b19280864d75213e47898ef54c6f62bab0a435b4547a90a1925ac14f93d69a17ef144d055e8b92f463bd6
            ]) (by decide +kernel))
           )
          )
         )
         (chk 9 5 3 2 5 18 (p512 [
  0x111e9aa9244ca2c557af919a19a82b0e067c9ee40482a06a7056a6d9a50c2484b0e3e14e61b2681c154d2033d3e643572063145eb362a212cd3163e89ce652c1,
  0x58c84a9ea6b3140daaa98b455cac26790d5c9b93f478ce524f54dc8fa28a75fc3fa3c675a87adad3f898a1314b5c4e4e3d643397c9214f47bcd42033545632f,
  0x9ee8f9fc643d51e3388f28b474de332d2261e26730e8a2d6672a644ed68f5a8a5a6ea9a3d4fc7c9c19e5b211ea525659a8f52f67a49d4f1ef7908097ac5d164f,
  0x15327e4e909153d513968ee31e06c519a40e4284d7cf19c8898b526a8f5094f5acaca96b57a87d8de8f3c57b151157b94b22aa4bdc8abc68e23e6e5fc3eca18a,
  0x1a394519ac3b585396b454c49aa63093dea719ab95340c2ca42f52423edee8ae2c3a99a8aa8a564abad7313ed3a3d4b119d536382f91666a272718e61cfd1e83,
  0xf92d47e9a31c9699b091064f962a71525d94c67a394728aa3bd6d652d474febf2112a458f5334da27506555310c34268b1f2f4a615993a129f478b54256119ab,
  0x937aad63e3d47aac32d19b311927acf49e893a7b7756e1214b09618c349c6725c84a9d356683243124e753361280d4f264b43ac25315ac7c25a9898a3fbca3e9,
  0x7aa42c353d1544d8a4149944cabc24f721282c559b2919a638ce479e206793a969fa0661c65ea18ab93342d6ff2149d139684bb3447ae463b0c259864859aa71,
  0x66c545ea9319159b5cfcad8f755507570eb5f29e1ea66b14f74f612808bd33633271f6bb98a1eaabdaeb23d45c99ebf2122613289a3e28593094045f2e5ea3d4
         ]) (by decide +kernel))
        )
       )
      )
      (br 79
       (br 142
        (chk 9 5 3 3 4 16 (p512 [
  0xd2164a0a41547a7cc4f955b2c414fd478b15368a9b9273f5e20c58893758c24f19e94580882a6ebd315ee23c93bc537514a2d343e4cd84a073d08f7cbdd4b25,
  0x4f7ca2af1077a7a83451157c9fb370b89915749d32a08debd5f8cd2a4629e2b109982a0241662c91325fc44ad90552a2a2962309a98adc144ad7c314fd82c544,
  0x5364893a7ab12ed1f788ad2125a884bc4fda98d726e8eb11fa96c4c52a2a4dccebf5e90320684a273d3151f1118a23d374c541265920cf4f55df222c33a3d571,
  0x33be4788a54559a132f18294747c9d315921770544ca4942a2a6f152c2a2bddf28f0f590a7a898b144c2fd86677c95f27496cc42c513afa8e4866e29c852b53a,
  0x30c4157a5898b310778089d649ef6b19a3c56217e3c62690d1c62a9d86670f1a38cd19af1425860ba82d1d924b94ca48af55d49a3a5a525ee0e64c4a178a6f47,
  0x1265fa9d092f553
        ]) (by decide +kernel))
        (br 175
         (chk 9 4 2 2 5 16 (p512 [
  0xf8a8fd3c4539778fb056956d1519655d7a29ccb21cbd4555b10eada2aab9ebd465a3e29cb147eae55ccbc3b5c20aa730ed7478d72138752d96192a1abcc62353,
  0x7a808a755e1e61c1f43e2a8f2eecb7caac8a91ead996b1aae32c5ea0632d5f4788cdc4c4f10a54d6ae4bb0425e12a08cecb8f8870964d8b119d5e1ead8a714e8,
  0xd25f252e2aaf78d1c808f57889e982fd40489bd5123d662176fd404f54b84549778a1f09494b51fa9296b7d5e853e1cd730e53dfc4a95953d5c2ec3c4fdaba9e,
  0xe9a8aac489af4cd9415e864c4cbd21d63110cb2591e19d87b5884a2289aec318f250a92b117b152182fe925d96357d7be461d6c8292514292c454a3f4909e496,
  0xf15485f29d0609fb139ea02264c18a889a425262aa756df2f122a2c642809318896b55df247d1319a54c25030fb319874b31e7e911b4c551e55d9b18b60892c4,
  0xabc7d1310f154042854e456b6f919243885538c395
         ]) (by decide +kernel))
         (br 181
          (chk 8 4 2 1 4 15 (p512 [
  0xa47d788957da7451626888992f466aee122d293cf57544e2a53417a5b21b27257ba3c4f64a7ea9a4f521b493d534a6b34a2a4217196bfbd945484d77bcde8ef9,
  0x128aa732728afd9e8c13eccb1966490a608aba4f79484ea32d133058b17e58bf489b369a0f2cd494fb455322fc8992a7b94ccb5ebc460a2235c958c8692448aa,
  0x532d4c1089305fac990d1c6297e564fd3d4bf5e927648fd3267b012ae4d493c95118085cd8247a6f4d26f118a86bd3dfa18a5dbc545126ad862c942e5fcdc60a,
  0x93ab6f12fcfd0cb9eb24535e22966e17a932b30f3f62a27a9bbd6b64564ec32ae55eea898bd35c2f4c584cf455dfa84a4b132272717abf7889295778cf5377a8,
  0xabcf484a2a
          ]) (by decide +kernel))
          (br 163
           (chk 9 5 3 2 5 20 (p512 [
  0x962a8f7e8af242c5404a28d7415e32524252443dede34f65830c933362a21d8a15f4b22293c999c53e2a888cd242c50ce2f4fe93bda96cb0d724d1e60bde6ef9,
  0x8a292c52f71578c44a29e22f61228abd3162a88a4d1e524bbc54a4ac2a2d5c6298239810d865395f577899c7b94e19b491e5864b4c619b19274f144526514a5c,
  0x6293252c44618cbb343e39b043c98a6befe1e7274533889a33491e47b9e22d4f18aa274d0b5849274247d98e8a292c5465e2226849eb4524ec38ac942d3155e9,
  0xd6c52c79479967ea5a30c8f98a5118aa94b5e2c114b50996b0cc49292747c55561fa6735cf51ea47b24314f533b0e6f1124e90899305e23ee8a06608bc545ab8,
  0xd3154c3eceabd30c8a8c9b09133d5e3254e8cb454fd1aec1092574c192b2460af44959656a747e94118a44b05e2b0a05623147a992f12f4628ad524b1325e2a9,
  0xd4144959242512479fa9aa94c1067609216195e264bd89aec609252ec89304c2cf592a702e64c7c298794787f2fcfd17f855ea0b15789613c4305e28b40889a2,
  0xfa8f55a2c65a4e96a420b12aeae24f71566a6b0c25214072649c55c84c5af24788f52982f1a6c9452d0e6355792862a1cea29afd49d010bd82a02c5b08929f74,
  0x2c5e8b1439097b8bd15d78a8b5732c3291f64a2a8f668f1205093a92d1828a9d58555bf478a4e32c733c489a327ba3cc632d2632cc11ee43a7465bc562305611,
  0x46501484484757b98a3c4ab58c24558bb4049b2c59aa71923aad447a06338cd1eab53ee8a4c51578d343a9214c81e2b1668ea99b096140d013c521abb
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 19 (p512 [
  0x29fa5da028fb244558649c8fa5aaddf52514b0f24f0164887b04d72ac609355064e177579e8ab93a324995a8ce3f051272da1dea4c4499e53735c877ea3e2353,
  0x149a8f59eacaa50c3508bf31101414bfab95b4f515212970793f927375e8fd23e93bc41830978af562671ae2ae4e3d4f14541227f9eab73720b1f3f57acb15b6,
  0x8f84c6af1f8ca2a8f7e8bbc543c62a80a8aabc9c3c5ae9386093d524cd1993118e975784927a08c12c4677ec7d960c560c3caba9b3d92858cf4829faa4a6b1f3,
  0x9ee3d56a878ce2635932419cea4652d66d74a29ea87ab26699309abc7c9886716a3a90966d5e3e29e9f7f6091f212788c1878cd8c8813c4cf571825284c6af09,
  0x584d5c3351182c7eb644d03a7dfc788a93250947858b362a4b957056bdc21d277aa9c809eebb478abbd58b0f2722f4425925d956989af577bab71924e5ec5496,
  0x9c466e2227e94e14f570bc163e8f11f23ecd5f5824f5357e93d3c6225e5017c893c7d1521c53a4e43c443064ef9b18a696ac1293112c278a8a53222536f22033,
  0x8878d340cc5f78c4487a23359e8c13e5118086b94e0dc67058f94c889591fa5ea0a4dac3119ea024149b8ca1e1768a94e55d4d455f2c122a21d13b0c464e10e4,
  0x5163e43d1f9eb049aa7ab2bf4788a760a63111098
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 163
        (br 131
         (br 85
          (chk 8 4 2 1 4 15 (p512 [
  0x1572b51414965a80a26c1172588da4fd823050a8745892c74875147ea2b1315344e4aa2d2c629114869741578af44c7aaa6a2ad489a3b2513f494f778d055305,
  0xd51312164d4e5a9fa9687ac8493193594b6af793a8c29eaa9bc4f74752d4864a24af12ec90a7e5664a7bd2e821417aa62f1404b116b7e92d445e223deab90c5b,
  0xea3d602af22680a22425792424a9eea1494909ee898f72c44e976429dcaf23d13226a75091392bf5923247bcb4bd40d154445cc85eb1d22621d134456a47453b,
  0x3244f52d56926c54544250e89af45c45aaf6961865ec26ae90bd48a9867aa5b010c344d8a4862a142c3325
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 18 (p512 [
  0x15e2b12627ab263a9295163a828f55164abd0af629927e94578890a7b454764a49505565213f682f99f84aa6f1d12c873c4a29e2989257ac14c599643b25ee93,
  0x8a8296a5c93630c9b5395ea9909454b4fd4a53d3d49487350b2464896c25e3118187aae418d62c85ea9296b11222c98ea5960a3c51d92b245aa424451d30d8a5,
  0xf927a94aa7812b2a9848fd1554b6ea9eab2f94164a2f52d0c32e4bd32612f140505888af93a88972c341484b254524a6195e30cbf62a8abb29a7e94582a22f11,
  0x121b9d14f54b64a1eb2933545053174b5afa8b6b4963a1593d69a9ebc494a3b691e32d888f125af947490a5a8e9fac5222b10f58e91329a0cfc6496b82945968,
  0xaa49015fcb6ae28492a42f92422f63a56d142fd21514f911d3e58a4859273aa85159a5ec74c9446d32924296ad2a492d8892118acd8ecdef6af1eaa28f12757f,
  0xcc8455cc580a4219aaac0d57948775ec768b7b1fa7aafe0ee26358f13262228b092ab251292f553849454a6ab1d171aac447e8fd949295de9a889295163b2123,
  0x9ca6be5112124862315b49594943691e20cbfab90f11788b949494a0210f2155de311159849fa8a9731dc58f90f99ea5a66bd44f52126cb1adc766e4f5595545,
  0xc50cebd0e64298133612334a990c74788c590c457e1f3453c43363a78a228f18abf96d5c30303254fd8e86294f1d90a2a4243e4f58e98264a2321456aa3d4c52,
  0x8caaf244ca56153c86d21ea48cf4bd226fd1eb2111e2e43f51eb533b49b097394c76be514fd1eb2128aa4a132528a2a47d39acb1d1e2b087ccf51d90a0711aa8,
  0x14f2140494894aeb214b5457e9217a9011364792953b34bd0e6f533c747c8f9c88f90b89eab3132b2654bd66c744a63b03226fd1164d97278
          ]) (by decide +kernel))
         )
         (br 101
          (chk 8 4 2 2 4 17 (p512 [
  0x494147515948993d45ad15153f63275829274543d64e4569696ad464ab28e95d2d4c94c9d4a12b6a59012654341888c124e64bd4f11ea304f52969b054764aab,
  0x8da6a4a7f1e2474b2468cf873dc589524146ac90cd1cf0e82a527b9aea555e42f914240d4a3048cad40fe6bc8527a79194556b613f4304a7c551d789ea7e8d76,
  0x44aba5a19345809e2324bd1ae22d25a2bf4928bd80cb4f18c84b1ee4dab27aad414d62a1cd73dec23de6e266534f14a588f7a7d152524b2d8a96b1e32d888404,
  0x1af1f44843b3498a425890ec93d4bd5288d3f421c67127b0a52c5a79e2ae89d5aac62b051920b582b24f5192f19382956305908c52d4439625fa0a7e9e2bd8ac,
  0xd7404668f535d923c4fd5e94d16264c9c58bf419a5f9ae1f0ed6321
          ]) (by decide +kernel))
          (br 85
           (chk 9 5 3 3 5 16 (p512 [
  0x95fa2344254d4464f2d608c18a9d4789923254a4b53f2a58223af1a6c9481889294fa9686d2954d9292d2a5824fd1527f4188a2c4588b494f74556aa2c060a8f,
  0xc529dfa66d69615eb130a75752716b157aa0644c5ea26757ea1c24b1532424b27649e6965651d4c67b018894d1823048d5abf4594a554eae4896a11362a245aa,
  0x9fc948e91d29dfa3f4f729e0a8bab94c465313c6260f19fa964a212bb3f47a9faa70577a9fb1519222af59287522a98bd4fd2828e9ea8b3ccf43167a9287d1ae,
  0xc15354a4c116a2955e6394f110ee3786d305fa16a8d2c49f8daaf1e2a7182c916abd88a3a23b110af968af3ebf54a7516246864986f1515294769a1e262c1511,
  0x51d223791fa444fd45cc60247d312b24c51d7ea02c5202c10b53f4ea578c58ed143064a7e9253f6f22e47d2b6c98b160916c588a3a476624451d8fbc6fe12d37,
  0xac29164fe4a4f4c33249393f9e8c590e6e221924922c57c148e8f19fa2b25304242f1438ef113e88a9e2414c53c4873a8c935d171120a8e91121a7f2554860c1,
  0x60a3043b95f112231d848b153823a89a95fa60b254244c7aa2711096398ad11ca76083f94ec12962305458c92f4968f588905a6b043c4c93060a88cfe4b570e,
  0xee89a425d8bb2c513404f5226bd88a845753f1eb278886494a60bf4471ea304a593a271182a2c90a8a49d2108f11608bd0a982a22a53067e8ac942763a4446d3,
  0x14a1f60a5e94efd18e2271d648931f6122c54f111
           ]) (by decide +kernel))
           (br 97
            (br 171
             (chk 8 3 2 1 6 14 (p512 [
  0x23151d2023f48761af8b127a8cc9c899625dbf45dcb57a4f51d44c84af4425fac1948732d4bd4a488bd4969e301a69111e263c4c629ea3d642969137e94e7f25,
  0xb5822fc8997f1147433c848c8b95165a89ad6bb13d90a332917ebd8b948481534c12e96a66ca6b127a3e8f10ec43338a65da9dfaf911e788f117efd1f480cb6e,
  0x98bd43d5352f57680b04ce0f289bf47ea7b010fd62a0260ac267458a7112d693a969a89e962bd5c61217b094d56a5353d3d6424065a48489a1233b3466cd480c,
  0xcd2e8e73114c5ca325d65215acd5898a4c5134797f29a94789fa3d626294c88c53988e44bc5011134854a
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 17 (p512 [
  0x6465131f6ae90349e2643c451e4547ad1488c84aea42516f2534f9aa90c28a88c567a90888c54cd47cfc23df2668f9475e22f4cd212bb12c8611ef99fc9e4b6b,
  0xe3211e3270b97890c78d6c908813c489a164e486f6f922e2244c8b29ab4a429b853d364ebdbe5823c4c526ea29fa1fc88abef6222a93f4579f67e3c4c193be4a,
  0x5758b7891d638a11f2c698fa39390c788f947626668a0be59d3eca73f92dfcbaa261de06bd8f14a57b669651eab50ee35c0c66dec8654c9ea437b7cab6574629,
  0x243bc67a18b3f4252789a3c938fd9f89eb157918b597894d5388850c5509464bda269f9595d53d44d1e56513c5d348996244cad99c534f5e2a9c458211f731f2,
  0xc3bc4cc6a8abdcf4789eabdc44335e293c767f25212ad8a54551e9f8a661c8aa3c538997b119b2ae6d7af7454252d2c2b2a833f7c8f11e2f909178d6c8a9ea0f,
  0x34a6a63f4b5af8b0ad49131c809f35388845696f54042f6b29eacaf9334a6c741e34b1e280d76223e63a6690ef6315150ec4b43157aa9d158d7ca3b73938fb49,
  0x7543c55fa4552944c2d6e646682b2a5afd0f17ea5a5662b119f86d2d44550e9aa271193be4a2a7e8a9f25147c9e315172c58995b4f6231d16a528c52795e2024,
  0xf22255b80a2c7d9458ca2621c4f61296a034b07921ef652cfe2c27ad2d6b151e31388887465131e4cd9135e9423c9447d1a789a13452332d182a69656b83b539,
  0x22a4da12f53f4969153c4fbaca1c948c766cceacc4c22b4b49c9b3ed0f012c29b9e218a4ebf43b98ec3a7ef58982667b15224
             ]) (by decide +kernel))
            )
            (chk 9 5 2 2 4 16 (p512 [
  0x49115e83c60b1d446aea520a585457c99a3e47b8f982c6496c457a17a7cc143e5ef1952a3e7e11af51294c9e27e87327aaf2b27ba129b18a5a9eea547be62b25,
  0x11ea2c60a948ad1f67a9454b51ec92f54a4dd450a53f4e6c51faf112d80a125d9fa1cc6babca2a6d7a2ede22bca728a7eaf453a958a8f7c8c519a62af45ed656,
  0x479d4a164878c24c9184b529c3691264a856224ec555c5d94e49d571cd4ac94584cc84abaf5590c5a69092d57ab105cabd7a4fd2d1e2ab8febd22aa59ea3df31,
  0x56eae2d4f10a54a4bdb0c244a4bba094f194551ef90fb8a9057e90927f3d415ea2ec5fa828ea0aa5075286122848f4cc55e248482d5c6294e6d11a3d5092a705,
  0xed6324f1478b111f3f0bd3c4812d5622f51e891f63dc675891f150ad30aa6588ce5ea959a54cea1cc4554f40c4bb5aaeb145c14bd86b57a9e7b8c52f4f1206fe,
  0x3dcb1484909ee8c9212c4f7466ae3dd1ea50d74c50953
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 85
         (br 175
          (chk 9 5 3 3 4 16 (p512 [
  0x526cb9085c9e24fdf2fd0f94560f2918b5b8987cc5454d5d030b58acfc7cc8484830deac5324ad908f99f8bd3162b070f19097a7ca06cb0a755e1278c967b1d,
  0xfcf93c47e9e25eca51f17b1527e849f2839078ad65620e25d213575fcbf8f553976ab94c2749762861b1450b25154c850b24f52e55b0727e6495b110d24e8c54,
  0x4fe4a405215ac1c426ca9c8accf5ea5a9fa4d44e5ea7ecf4fa8096522460ce488ad62a8f5384f6530f4b54b0d74dd8a80c8596f922a849f23c4f9659299295d4,
  0x93f9bc5456e1e929598ac051e10a7ab151513a39a72ada02425217aa2b1109e9f959abaff253f49caae273119ea4218a7d7e93927a94c249ea73217a93925357,
  0xecb92e3f480cd4a929577298387e95992cf43c6263f5112730f4de7a9ad6c9a889b14b4c2484aa70f3f67a52d25102a994a5abb1fa4b91118b256b92544497c3,
  0xca036b5dab65dc5ac89bc576b0a5d0121d5bbf93d31489cfc62d2c67d8689895284c17a9132c572bb04c976898993680a5ca597950461cfc37ada1c4f51387a7,
  0x7d9ebd4a0bf61205d9f67af5928263535f5eb3d2c56a3d44ba0e43963091ea65ad480c96964a5a71fa892d626bd26e17d62c4529abb4e305115652d1ae35d52a,
  0x846093d789aeb11a45695b7e8fd56c83a82792b653a1c439a5eb4b25a3d67a58cc4a594b4fe7a948c2cf5292a563131ea7890716c8aa7ab121c8fd0426f41196,
  0x10941d2d2c6b6a1d0112d576dab1d4cbdac7411ae78c
          ]) (by decide +kernel))
          (br 169
           (br 131
            (chk 8 3 2 2 5 14 (p512 [
  0x4be5ef0f27a87ab23d4f15654b5e83f68a524bd98ddc30ca778c9e0b1526e4a41cdeebabf53dab95914184b244ddeebabe4f54164e4953d554555f29eb168b1d,
  0x7b092d4bfc14bfc450e282b50c57cc246867aac8f582d156920b27ad98f28a1bf0e61e4f0120aacca4618663150f3d5380ef013e91ef528218a7329c6286e8f8,
  0xae09bcf612f94144f6aef1cb94513d415e35752d4f252b2828c720aacce4a5962b5063c1473565262b4f920a88a754f2542603273dc2baaa5645cac6ee9393d2,
  0x2aec556cc3a9643bd441462a733d52eaef1145bf89b2be
            ]) (by decide +kernel))
            (br 171
             (chk 8 3 2 2 5 13 (p512 [
  0x8a588fecb7cc263a444c1222305110ce0a4aa3e1f3d06f828bb9522e4a1bc8a962c24b518ea525b318e8474ff778f90503e1fa4337b5c5747878952c14c47ef7,
  0xc4c588905608fd10960a9a88a630512e9547814984a5d27bba630565c7c52afaa68c30c560e3ca69373c8968f2f9c7a3e2244426ec503349b2ca784be54d9281,
  0x24c62bc4bbc2424dfb312227eb044989ac1482c451d84a3c84909136a6c9526cb06f0fe0a58c3cbba624
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 19 (p512 [
  0x3b2c4266f3d8892753c9ea964b1d0e63f5110b09fb05bb98e88b2ec620a4b4f728b4d8eb2e9e444a50c53dc93438c35387b8f79ca5a8709343bf5f288a3e1f7f,
  0x2471f055664f118fa3c12eb9789014149116aa54c59226a4f66f157c87a9e2454a53ac14a12f4a2ad68a92d61eee9bbe69a16a47bdc6b91e1fcdd877e93726e9,
  0xad8f953576444d70862c86e5b53cf418afd4960a950d72291a424f5c98fd2b6ee0933789ca8a8543c24b513984b05f2f7878989932712764b2cfd196f724ea70,
  0x4b3150d77bab3191ee9eab30122a27a93b1559359635652749ab7119b91122a6b8f9454d75d8fe29377ad84050e21d278753c143e4d71bf0ebb8849ae7ca9b77,
  0x63ecb0f98284648a4e475425ea7cc15ee2d4888bba5be4f74162a4e4f916aa08ea4882b505c787ebb29e96acc4488a5a51582849458ac960227b2524e7a8f74f,
  0x52c48aab29356c3d62a0fa8ac267aac8bb83c9227ec2539b1cf526ad8757b9158c8cec565af99b880ad4c7131265934d2b698a96608f731d6afd24e49f1eadc4,
  0xdde20f5be8eaf7456324a64a4043dc972bcf5a69773de7315495f24650910e6bad43ed14263193c5ee809018aa4d252b21e21a4c782a1c62a2ab149c464e192f,
  0x87a125eb04628f560c943ebf46b83050f01939395072e3d66e58e7b11084b
             ]) (by decide +kernel))
            )
           )
           (chk 9 6 3 3 6 17 (p512 [
  0xc973444b9b15032b2f55c887414f960c5420eae9f2f151529ab90540e2a90a3a3d47f2ae3bac2f9888773d40588ec52c69fb064b3d0a13d503a7a1e83c054f6b,
  0x6cac94553d078096353d078a9631e237d5e7abbcb89ed5c874dc31eae9bd6cbb1f23e5779ba268f3f8fd3c53924eabc84aba1e4451d1ea7cc94a329111789fa7,
  0xb263a0fcaf47457c54874062327ad88f3f4571ae2bcf4949334f5fd771828aa23270df070abbd67b37109549134158a1e2579e882d34478d71d2729bc464e17d,
  0x857888bb1acaf90b14a6a0a8e8f13f622226b69de433d20a7ea423f51d15e43a6f21628fd223219e919242f13e5378acfc4d6ae4f4bd23caf0dec14e5f23e437,
  0xba0cf6fef91ae7cac6a78771bc829e260a7288d646b9e283cfc6bd3e52808bb921414fd3bd5c9faeed79e8a7c0441cc17ca033d9392124284a3aa921241e269c,
  0xf612a0af75b65c93ae737839410c1314a32927f1503eae5574294557a5b3d7e92710a66d5983d5c7e87d144c142a3c426ae47bd54e2030723cfd0f15e66aa695,
  0x7b79aba83072024d5fa9ca0e41cc78790f0fd5398e8794c808c50f160c9cc2a9cea87a3cadc1cde21e5894ec13150743dfc49c93e5c5d9bc87479291279092d2,
  0x55609fa8f8bb49e1e304fd214ea531ae87a4e3d453a72a691f4a51529c76c1ac83b94e43bf4fa0fd5d8ff1343d1f23ec14565a2736352e028f0a912143e5229e,
  0x1eaaab04fd0de93c3c5d98a9398e8b0a74a5
           ]) (by decide +kernel))
          )
         )
         (br 181
          (br 158
           (chk 9 5 3 3 5 17 (p512 [
  0x58a87888eabf214546b62a4e18147652a6a2c6babe8d77ad8f93c4af1270106b83aeec52721ad5f152b68ea0e5ea9a536bf570f92b90f2721290abf2961f2f37,
  0xc539494c1a2c9c7a82f7c8cd528bdaaf1118a7a99b25788889e266a7292a6488ab642514875de4e2237b1ea47a0f3f5cc1af4d41e237706d485ea80a1d5f2233,
  0x8ecc5113ec90a227d87c88a3a8f11f1517b8a9fad77ccfc809638e9f22d2f94e515335014e86f23c8b062a0a579aeae5ebe51d7888b2b4c13c46b5c882a031d3,
  0x85dbc5217cce6fa4855515b0532482a4b1d56577a2892c25770ae41d1192a3af1a9d5c11ef18a8f11e37d1fb3156455d253f52178bd622252f53c5118e89322c,
  0x5fa18305242f99c8c123ca6a0f2524b110d656c7f2b91e225259cbe492c75e241c78ad397302548f1649eb5b1f2cd2d2a6a2303252889072521faac841e2c182,
  0x3927153e521bbd8d5b0f14a4674c1bdd24b0a53038388a8b53f4ce5f56dae29284c1d39c3d7cb49121f3254452630511ad8cd41511818ad57c1f444c19090544,
  0x474b4a822fca73791115d0e08f5d8ae5
           ]) (by decide +kernel))
           (br 173
            (chk 8 5 2 2 5 12 (p512 [
  0x14c194a033908eb16433788d5c4c5197ea0e3e64219afd0fd8ea0b2162862c1463642669495960afd3e482ce62a485393c49cbf478a727eca43f5e29bc56233f,
  0x4a6a2426f608c1272a4c8498c6462a334d233358290559498a8ac54063a2929bca53528a9b9454decb1d2ee2ab213f6929ac160e49d311094d5125a9fb491214,
  0xa2c75354149be049aa629c921a6915aac44bb87e4394ec128a5353520e93b2915406228b0f94060e5155553d4d9a94d988f9222c59caec596528
            ]) (by decide +kernel))
            (br 93
             (chk 8 4 2 2 4 13 (p512 [
  0x2608f1525458e945182b9205f20c1a29e24151d5c93f88a9e2a18a44c1c9fa9288a727ed5c449fa9c8891fb575395f5f1f288a7ec12ef4f9491d14557c564f21,
  0x84a4c946baaf39107aba7ea7c76b215cb288ea7c750f10faba7e474ee57c1c1e260aef05aca02a76693f55c3c4fd4d539ab8d79fddcabab26bac6232920e4c53,
  0x60a63054448ea22a7292af83925444b121292b347cb064f150671bcc12e5f26490718278a0f571f60f9254251544d7cb2a82fd0d7c3aee9faaf398288ac1d195,
  0x21f315966b5715f879078ea22a720e29d72a9be44ca225160e23d075166233f5353d4560c9c479268ea1ea79113d4f19f8cd3f4609fb0529f1d27f115393f27e,
  0x8ea13630f1829458e953514f19890f4451d
             ]) (by decide +kernel))
             (br 203
              (chk 8 4 2 1 4 13 (p512 [
  0x944866bf5252626084dbc4df57a792540466c546091392be6732916949ea652563137592ae8aa4f0521cfb8089c9654e4af5794927474f50991fe2a49c866f11,
  0x394929b1d3e44d8d683a3aa7af8d749ca2a721e2fda4c14afac71da791d9b85260b6367c3e6cb27a9c5420a8c9fb45ab890c766e126458d707282c124292a1ef,
  0x1073047aaba66a6c7d8c1638f55cc8490bc412d272705f49a2c3d4da5389b136a722e0f1d12753952459212664a5247f6090f9cbe45251d29e0e9
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 17 (p512 [
  0x99af57524264ad49c0433693150d64e652f520e19d0740477a486741d29253217abe4ab8f5454bb1d0ae87a4a4c5594e67e41eee41cfd8096320eb98ac4536a7,
  0x72668992a60e7dc7433a4a7d80b60be62a31d0f3f47ea4e829acfb10f3f44d6ca6bab8f51e27aa267e3053f9cca49c965224f15c90f4fd273e5831588841d314,
  0xfb10a50b047e8d67dce5f2314af242a29ac893ec87a4f310d6c119a282a29ae0e7dc74514cd23e0e4ca723d47ac852760be60213256a0ec513a47b347eb0435d,
  0x6024162ac508962bc517072269090f514fd328fd639075c82f7074c4da3111cd6485f62066b3ed822aec19c866bf4478e8f53351d29efd49478a4241d9a5c9ac,
  0x945096a2c9ca982a22242a2c9d0f26df240cab9ac485fa829f223d949b212908bd7c8f143e0a89948a4a7f5915b2117262c745697212d8b058a84295201c9d1b,
  0xf1fa872f8770fc571fa56aae9b2199c2b844c1456b34829f24959b1510543905335579295b014d8893e4a51f3014544dd3f43c44d68f292a2a82484c9939524d,
  0xfe22a50c77e88ea7cc455cc77ec042e62215b112e5e221d27475053f4d72158a4759b150ae21c66d3d8733e98d5d362ae9395c772229b912873583327235dfb5,
  0x1ae63c15111ae11d3f53c6388f05928829ea474
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 175
           (br 191
            (chk 8 5 2 2 5 16 (p512 [
  0xea9cc392d4552a81a4c7aa5a8ab1e0e07ec1e0357454a6a92c7d7c748ea7a9c91563d6c18ea584819a6babac68f14d4c66aa0e2cabd85822634956c98d363b1f,
  0xdc4c5c976968c3aeea78a8a9a9c54d2a60d8cb0dec4554f879e898ac2952a689e1ca9847c1487d4ef2c10bcb061f01abbe465c82b1e2aab8fd2964a1155c9154,
  0x2832d10e26c3118c8f24caf539770f066ab60284875788bb29d83151e25660e14e5dd4e1e3c5098a90f98cf4cd898d5d155
            ]) (by decide +kernel))
            (br 142
             (chk 8 5 3 3 6 16 (p512 [
  0x98d648652adb260e206c917aa592b1c9bab68a9292eb1540f0e56e82504a6ae4c72ea3e54a648f18999a8f20abdaca5fd5dfa207695f441d0552b2478cf64b3f,
  0x7aa4c241273d504e65c5571eaa95c8a14ec84a9a4363131525ea4d59b1553c1c23e7a5244f65278c0c3c67a4f60309ab937aec944a531528c947a2a415210a14,
  0xf35719222d722eca918a315730320654936458e256a552627b574547ca121eb352057255e524252d64aec7aa0a4aa4d1e4057e2aa96a6c5251396a7a8fad9492,
  0xa6c552d22aada9c2534d595694d54a5f5
             ]) (by decide +kernel))
             (chk 9 7 4 4 6 16 (p512 [
  0x790647cf4899213b90f21e90de5827e8fd4b52125b0192aeca99765785491f05898f13f64a9083d7365f8a52199c204ce512a65241c331ea9ec852580a9eaef9,
  0xe49f9353d4a52765253602a127a94d254e4fcd704eaecc16b8bb9fc4c7e889bf5af152b73720241cc15caa70f17625250dccaf87889bf62a41d3f92a9d1e5f45,
  0x951e33f4247e9419fc4d1f5b18e4c4a5a9c777e96342466cc4879019a8d731e5a66d4d9eb06af1f16322d7689906c392913f5e52d90d6d0e4b53f5f909243292,
  0x2123d4af0ce1e15e3d89cf6ae41cc14fc504c11dc3c35c4c6090f4e5097a8b0b24f1578f1424b949cf4a495f1509387a2b0147a9ccea724572a113a0b15159f9,
  0x494a2b590eec989a3c4c61e9089cc85259490f4e67a4a53f4f6928a92149466e1f3129359499214fc87a9684c9444ce484bf489cc4c113948487d660e9898301,
  0xb21287a4e7a4b43597644982336632143e03570f17aab227b69848d71aeb954c574738099a629769387852662fd4246b9318398244bc43c4cd8398f018a86bcd,
  0x8e2a87887485921ad3131529203217a93f2530f15b15aca4c9089b64a6a3f526bb27e83883c850f425262929fc850f44d7643cfd988d1c4c6ba1e5790f39aa6b,
  0x22c3d67e871875
             ]) (by decide +kernel))
            )
           )
           (br 169
            (chk 9 5 3 3 6 17 (p512 [
  0xe8fd98a0f1d28acaa5abb91143d772625291e2baeea720b970cebb9ebe6ae55c3054e8887e5951d3e69e43d1dab90c5391543c24e7a8ea2aa723a6b37c1f0f7f,
  0x8a405f2515113e58b27a82a22c52854f0704b8090553a3ec78788fa1e1347ec10a787a334d4c4879253146b9ec1c9c89a5fa7a4c498d35075c4ae404bfc7c449,
  0x9ea2b3718e4391d29b058ac9cc88de9e98e578f13f52935d5c93a7b87cb888ddccbe550918a66949cb9aeb7071055051d4447ea130120b1583a3e2b31104f7aa,
  0x10593c7418a66c9cd68f01762c78a1e6fab90ed3aef29127ac97e3c4cd828cd8ec54c7939424f1306aebba2a0a924df2c7a2b8747577a2cf54e27a82a0311109,
  0x264c3c879055667311948f54445de73711363164a951257cd167a4f4629e3711a43aa1f058a89e86b80c247ac54fd1f2abd163a30e49c3d270932861ef918311,
  0xe1830f4742ee1e8ea3d1105f829f2878a51347f771f2b6ac66697e1f2d73d5fa3e52578a3b4d0f988a3b319ed5c4e58aa29925148723e1e78a127e9050bf415f,
  0x35b2bf48e8de6085391f257caee98c24306227ece45d8ce10d4e0fd7f0f9486095a4d9fa538c137c1437c74609494d54b889314463a44419afd424ba6b4d8fe3,
  0x15cb88aa226badcdc2646f6090520b11a6837a96bbc1496a1e9ca22f921e889fb4d4790f1fb111f9112663a1fa82a5b11426622ef1147482863a94c98caee889,
  0x63c7c64843e229cb243055acd4960a2220ee4b0129288888982bba5a0a66c55f32724e88b0f1d096ac64262b3d889274463a14ac5405271851f5017ca7a66a3b,
  0x1590f95d9273d0d717359316228731c4151129d0e4a48731c7e4e43f4175d9370537e1c
            ]) (by decide +kernel))
            (br 191
             (chk 8 5 2 2 4 15 (p512 [
  0xa4f67e3ec3b94e8f0bf24ca74064e87c1c43e7a8abf4def90bea8a8f41df266916444f93ec8b14d2f62282c1c3e5363fc3ec6a79591fa7ac44f953c88cf67e87,
  0x8e454fdb09e2b144cbf15745a7e87cf45fab289979575410829cebaa0d36fa55d2745d6c7f1107f5c9e229d0a4f51e2e4f10c53b94e7127a858393d41d0f455f,
  0xf1608a731dfa4fc8ca2ac114eb298efdbe8c131e1e26ca7839bc629e27e97e898789fd719e8f134e93927a6df483a4e8bad8c70fb55e9aa49159fdf45658a455,
  0x8fa26c106494a8f60c9c3151f9f83f7231f426ae465572af5b47a9c3f62a87b1caca6aa0a1f0710a8a8a72743bd14c7232f522a
             ]) (by decide +kernel))
             (chk 9 5 3 2 4 18 (p512 [
  0xd509516537928a416224848f555059ea0341ad89ea2a50549b9a4ca693d456c67aaf75b19a4b50f486023d5352b290c04889415ea6aa6cf58a5550f94be66f07,
  0x314862222a93c460b4d0f54b622a2a12222b897af141484d867b41b193d3c5352aa15762d54bd4b67a556931108ad1511aca72315013e545a69459a8526427eb,
  0x81c45090c590913295f227284bd50588ca490a262a511848f9446f33d5385fc3c5367a96c844b6029ec45262ec848c1585719ea0234f7db2c4443e7a5daca3c5,
  0x16a88abc6091144e7a8092d4a494bf5111fa94a233dbc89329caca6aa2a526b22e128f7cd5c88a265790f138a2c14f927288a924469b0107d4799f57cf6f2414,
  0x3ab28f10f82a4eac9623f60c045e5126095b14cbe3d4c523d160935357662a3c878932a4b11990f4d8fc8b6b92153cf6222547f35c3d5aeaa84cb1501889faa7,
  0x25317e8bf9a8fd48579172bec25ea23c479b482a2658b5cbea9d8b2915249a623f562aca122ec93176498cc9b21e8f5c89fbf6c31f1ea2bb2931e6231ca714e9,
  0xf511a3ba0e8a14ea94b5599fc7c84952968bb878f129e4e23cf58fcf582172cda5b1f18235d4a5fca494cd44263e87cf5fa2faf122d61054a75325295578a1e4,
  0x4d404cd1fa88ab6a782c7c404d63f84f6b26b14d27e8a9f3399ea4caca82454f184d6e23371014793d4056a81898c850f21e29c8b8191e5ea0278ca41dc93b34,
  0x4c1aec462a454574fb88a4c454bbb094d7890f3c652d7113a6a523e622a79ecfca6a9687a124147890e82c462a18eb0c4603271051f339608c5202b0ad6235b1,
  0x871fc1770f3c519829117a90566852bf5391f6f9087aca0a3d70e15943bd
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
    (br 137
     (br 79
      (br 71
       (br 127
        (chk 5 4 2 2 3 10 0x1562d9dc3da7415e8ec5186bb1823062a14252dfa8aa074747d7628f4b47c5b6299c8a9779f (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0x8b24adb360a272bd1f2a127303788bd2d49ea6b451397c9fb5740e221565ace50f1117ba2b6b7a9114c49ca62ab1f345628ab17babb255b0f1a39871133e3f1d,
  0xbb226ae77089334c598992325e2a77e893b3c33df663176518f53c4a393ade7baac4eade1e23a94347939ee7b17728efdaba4ec388c7c4d541649253f5f22c29,
  0x4252d1f32761ddc6795755a5b5f29630a9e9eac52ce8eaf9ed77111573d4cd2ae12a08abb25e227a7a98a66c242952a275126698b31157a3bc5824c4f155c878,
  0xab53a02d99e8e7bbec67a9610ef53f5050b67924aada390952ca5cc6beab098b24f926292cf68e8b539610fd98a4ec324e988f2ab2c27ba8a55c94f128e939ea,
  0x47bbc68e26abd0a29ed7af505ed05e23d68ac515628f25435f21eeab7ab3c2ad053e58ac39396b13261a243d925a3cf4f524e16cfba3acc51d927a986324c393,
  0x6b6f5e8c1cc607477e9471fa314fd5249ba3833d1ebebb24e56d4b16c3eaae8e52ebea7abc145beceab9777b8989fa8cdbd0317a4c5fa28a92c65eaf724aa2b1,
  0x36f53ed730cd275ea33d155ece47da96305315587da92b5b09e3251f645956a315b3ee723d5413c64a8a820d82cf45632ada3833e7a8ad7c2ec773eede26252a,
  0xd1e829ac65420cf3d98b5d937477ac9416c8ba399e3dd56a319e9a93533d31af8cd4548aa6a98d2c8a879a5a6e8efd05ea7aaece6ee22d6733d774e6963c49ab,
  0x1f64a98a63d579ea7226d2798d1c16193aaf45a3abf415e95713a911ef0d28e67ad4ee3242a68a36af4a514aab8a55ead4a58bd49cf1a3a9a9adcc55d8fa38a2,
  0x5bd4b14e8a862d24a12f515a39452d539678a4a2b477ac9c6b9ee93a8e51d6a18b4728f3dab860a634b
        ]) (by decide +kernel))
       )
       (br 127
        (chk 9 5 3 3 4 17 (p512 [
  0xdd8277078c44c152e827da5cf651c889fa4c8989f7055045da6592136993ed827b15babe0c569125a87b5298cce5043c4d7ab8609dc97a5aaca3bec4cded471f,
  0x2390c7f3d9f6c518a40e8eb383631492a72f11577ebe442b04feb12069ca4a52d5bab93d4baee9e672f64c56f1764dd2d7bab81fe82f13f5252827d962988430,
  0xa4abf3daec4d98316c2d917050b687198cd3044448ebb1824d9fcf6b10fd455219ea6a4d6963f5494851598b1462a224a98352d36264ef03a38b51f681d1c970,
  0x4554b0535591618cd7a5966870ab789fa77a3a8c305554e62a098aee9a4c60b3dab96b2e74b29660a24a59213f5151d4511fa8aa6d8618292d5f062551519a52,
  0xa7d28e6f219253ec599443b16256a5b4b2223ec9962a1c628c54c9827da5cfe282add5c8a957455fb4f5d9eca595735d4f222929fab126225e9ecbc54fe3f521,
  0xb22a4396c77272afb58f93c4c5136458ef5bab8fd45431623214d6974722aa795718a870b357862d5dae3f4f9334ee2fa3851d0f6b1ae6490e56d8a52d5b51e2,
  0xfd5d8869721c2c4bb5ae7a8ad2c7d8bd314a
        ]) (by decide +kernel))
        (br 142
         (chk 8 3 2 2 3 14 (p512 [
  0xc3f55b3ecf65bd9e5d8828bb78ce5253384dbf45168f25538fd2ad7f28d5f4b8f956eaf4f2624e5491f62bc0c7ec3e8e1414c716adb247e8f1a3c455625d9f1f,
  0x311658afd88955176c57aa742b4a1142b33e67219afd988c9192bb3ee4af119e19ead6293d1668aaf433d9288dbdea1669ea62c9829312cca0af5e23c47751aa,
  0x4e49cbf464c143edf2568bd31462cc521193357e9454149ca62fd929394845e9
         ]) (by decide +kernel))
         (br 136
          (chk 8 4 2 2 4 17 (p512 [
  0xf49cb5414b1a38cf8682eeae30d463dbf430c7b5dbd53a52cbb18592acec92f5e25c521263613c414dea78c9c7e9e34b1faa3262d3afe55d4b3c57a67d7d571f,
  0x412c453b260aab24a293257c9e29da3867272a394792a1af9678299464b9093ddacbb1164099e524791212d4faad574bd558a75d8f9304b52f53b477ac9ca58c,
  0x465217e99ea3558f540c31561214bb7e99381cc4a5c947cbc43e4b23c6729a96a60862dad2564c853b4732ebb878c345d91622d8b77ad8929254e69a5ebc4569,
  0x4c4f5629490c93e58b3d3d42935f534c1629ea4854b304b356957a0c94bd465e23d49aa8282a965ad85505e3252c233c7b3c8f5186f156c849aa06305fb31242,
  0xa724af724a27365586cecf2ce2428cbc6ae5199f772e2314ad4153a5196b24296e344b4bd7b98a9aa7b7112d5c6aebb19ea355d7c829fa
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 16 (p512 [
  0xb087273dc7b8c14c42564a9898a9d5e925334fd1fa92e14314955e99a9d2d44aa050a132314bd3f5e2409ed5f47177938feafaaca396651d4b5e87b7ab3d46f9,
  0x9e243570bb78d268f317e935494fd0e27a91253d8460ac2811bc40a6a7a87726d82ab1825ebc490a629283ea9ec549d562c347182814e9ec3d95e5099d321fc8,
  0x3dd2751e4a2fd167b292679a8852bcbfc143c68f390ee57a1a2ed574107721c9da396b559ec8a8c121cc9a399c5d98650957211425bc50b064a33cd466aee9e9,
  0x53b479c8a49153253aa0d1d0d2acf6294c3338ab9425ebc45d9f622cf69d1f66b92a50916c32ac514913d8cecf939270534e8f347286423151924ea3bd57f292,
  0x1789928ca6afd2969a8f11e2fd98967250bd78a8caba4e78a8a55c5dc9edec110e4c9464daa68e15a3b862c252e7b0c54ba8d9eab0f1a3956a79153dd47a0832,
  0x117a579ea648abb06068a9314e5fb194e8abc9ca097645c9493ce44951f9e9252ee72306624947b45b2466ab65daf5e3470a4d5e7a51a2a24e53b063e49d1513,
  0x2a51bc50da58a7a7d7c3ed0da7a9621a4b9ed7fb394e424bb52e4ecf13d2c49ea9e7d9ed925a9313059a0cfadb05ea15ac13ec49cc155d93250a73ecabc95833,
  0x18a51d2c8ad3c9e8bb52eb252a6a8c92d4d51f7e85dd2c5dc9e729d434ab9572aeada
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 67
       (br 127
        (chk 9 4 2 2 4 16 (p512 [
  0xb9ed32244305facf1fca09820ce7f33e529ece4596d6c3d1d460c52caa4ca5e27edad5b253394b4192589ee725ad237b22aa0941648cfaad2c9ca9aa0cfe0f4f,
  0x38833249c99e67314b585ea0e2a62d9d3d26a63a5c4e64aadd1dfa3c4c912e9126a7aa5b7f24a495229c8c56487edad62671360d8fcb7a065ac64a6c8bb38fd4,
  0xf2192fb6787517aa3be5051fa81b2562088bf4f5a38feab28e64bed8ab512578a42454f14b6fe2cf6b5ec649f458ad681a2cf64558740c7e51d4d4e4c9206b13,
  0x1723f5159c88f47055d1d0725cf651cfd624552d14af50a535e2a58b04fe8b27278abe495a723ca39fa0a2e69f88f28cf18ac95394168efb28220dea3046720d,
  0x563410b1b596641c4eabcb323cc619e9135c2c5ae3d522c11128aa5a7eb147e8896293ac93d81fa82ac55b3268e7b2d80da0d3f0f6c94da64494ab7c9923256f,
  0x73f5ec60939272b935d561bc37d6c419ae929ec444fd494fa5493f52daeab09ea974778a5a494674b5fac9628a38c527ac93e8defd1294e48ac968e243479fbc,
  0xc53f5052629e858c66722c68aab15f556d69b18a7ea22829ea4a5450c17e9eb211af155588caaa82dad37871e23f863a0a225fb47c593
        ]) (by decide +kernel))
        (br 85
         (chk 8 3 2 1 4 13 (p512 [
  0x7946d7a595b52c43f26a5a4b07a79251e29e8849f47caa47eb06425965252e625054b96b241727a912509f2c97b8b7b254e3e4a958a443de7e51eb6b5b5e235f,
  0xfa1523ec9d8a304c54ebd42c64a53929ac8c912ab12755244463c94fa4a62a2447d98bc45243ca93073064a98bf60b471fa92a7a8aab62bd5b908af4c5253dc4,
  0x4653e0e28c3f8a73f52c609fa3ea3d0720f4f7cddc326926397a18a9ed954124a3e96abd25292b0dea24460b246bcc4bd465fa4244ea1458952c12928f15f070,
  0x1277bacf4b0a759d151fd6fa58a741c911832956d15a7c143c652a6a2a26296cfdfa43d
         ]) (by decide +kernel))
         (br 103
          (chk 9 4 2 2 4 17 (p512 [
  0x35aca59f62a4549eaa72ccd2c914a7516b649869b1523a9667b14e7d8b63da0d1e25cc3192fb16c294a9358b68f28c94b16478bf0712e548a34e8b3479ed2305,
  0xa60dfcea1f2c916c25cc349ed6a39acce2b68126e0e26d462e4c50f55cd1c4d92ec90972a572673d8c341c449624a92e5f9667b0a7315fafb12e12d8e9b4186,
  0xbd4194b4894753c5f94f5b1929b0b39ee96afa8e34883619395ec9ec853220cc953c443d9555ea8c4683d937473257b257aca4af8c77e8a7a3a4e1fb2549c325,
  0x2b65b40cbdab61875b3ed0d5dcf77f18b56cfb4c68e64848cc5fa818fb96a3cada9616cf6a39f85cd7a5a89664d2d0d0faad8b62650d2748f3dbd64f110c51dc,
  0x6c7bb9254b47edc4f5af95b3dcf53f50324a18ec52f5ee495097aa061f3317ed2c2d49aaf64a819fb5d09eb166339296d898ec2a065e5699ca7b21a38fd3d4bf,
  0x92e9927b18e11a5ea84a947a0e63c838a34e8b347d1cf74b1395e87ec95194859228d072637b41a6c51c84a657a62bec48672494fdb787b107b790725ae41b94,
  0x7e99d072cca713993a628f24e9e9fa1fb474e66a20e7ed1d3
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 17 (p512 [
  0xee928b14647bee7e146bd3c45eb5cc928e6b94998a6a90bf43264a90b069656e9e137072b68acb478c943f5259ea520a3219176f0c57ed6ca76bd2cadd3e0b5f,
  0xa741d9249e6b6f0f18ab1e9e29cf922262853b264e519fab7d2c52ede7d8c126afd1faf18acfc3c5159692d3d65221f6f83d3eef051367d85b2635b2e641d5b1,
  0x51f174b2965161217cbf7ecc423c90946c18fef1a3c9452d21a6a6283ca44f67eb3ab72d62896a1b4b21a26b47a5be64f1107f1828f5bd3da5a2a87a0e56c9c8,
  0xcb7a5254d1d921eef559cf941dde9617af713d48582648c18cbf492bc452deeadbd47e8bf9e27b1aea37b87bcc5219e8c996dde7e28ca6945add1c1f245a3a7e,
  0xe0f7707bbf4c3bd43f6de9b18294a4a5aa6283a2ed63c4f97d8a0c8531ad8f52736f4c4648c13dd197e9e21ef25485ea326523c4fd06b58a0d7b47147609e259,
  0xb6299220e9d1f6e622a62a535ba4a2c5a8b516a62a8c8a96a8f92bec27b258a98a41e52f51ea13d629823f9ea8b28e87a6cfb5189b28cfd1f4fb4796f62d7b49,
  0x524bd17aaecfd2720ec28ce7b9ec594bd47892b14c13f492a62bd3dd2c6497a06d92906bd326969b14
          ]) (by decide +kernel))
         )
        )
       )
       (br 175
        (br 143
         (chk 8 4 2 1 4 15 (p512 [
  0x17f9294c62229b295dc414fda494190cb433ac3315d98d1477abfca09870528e3f6e33131a4c45ac4461b05ff93a591116198c944c576588b144a640de0ef757,
  0xa4ff2536530c4798296a524a64b9316520aa7a392ea367858a7a98d1c90a5c7a87dd149715e7a3274758b3c61d317e897519ee78aae234b1fa988f5494fd2c33,
  0x8a88dbd0f1facd8c308f5d965474af5598626b25aee2d9bc387ab0e1ead8187453da1f8b56f274707b6bace4c4f529a98898de4c95a83bb0cb14cbf5fe173614,
  0x145478f6a0dec829fe41515a6a
         ]) (by decide +kernel))
         (br 167
          (chk 8 3 1 1 4 13 (p512 [
  0xb52ccd9097eb3d2e41c7a97394b3d257bcb4485f27f8515eab9a068487fa3af540e7b212d2515ea78b0f29242949fe78cb60e16940dee57a1f6b0c97cd2e4aab,
  0xaccd28a30b45bd90945476c3c1da79494b296bb28a454f5948f590a747bc364acf0cfbda0661d35b390320f7b4b9354a696ff0ff0ee24284aed5b33b3e0e0deb,
  0x743068a1217cd155d8ecd5050c97893d18a86bdd4b7ca0b2521e2ec9b2f6770f8763dc7bd2da70ed0f4564a29b4941cbd41583291fa3e4a3a3aa6d150d90a0a5,
  0xaf4
          ]) (by decide +kernel))
          (br 171
           (chk 8 4 2 2 4 14 (p512 [
  0x729aa08af90cf43c4d73de4b2927a5f8d72fe4b31103207259ea8ab8a63056197935cae9213c58329090d1dfa51de3317f8cb9495de342937760a9b293de5b4b,
  0x562ad4e1f2a2cf529578b122c9b13645b0d7f211123f5567f9253f4ff2aee2162a190cc6d74724aa3ae23f6424957a988d731b3d0fd6ba7b31484c6983297c8f,
  0x24af73d56578c745e5499288f7e9ea3d552b7bfd56292f92acff1037f956c120b11302c398db9aaa3debaa487ed267a5c43c5faf9a0c944d88e9f2b1618f5325,
  0x49585651e2609faa69054764a4170f3d1f21494c4ee37aaf078b3fcac8778391eb792152662494b0cc5298e85797f213f47ea43317f898bf4f559498a4a4a5ea,
  0xc6a83
           ]) (by decide +kernel))
           (br 163
            (chk 9 3 2 2 5 16 (p512 [
  0x1476621424c54183a3caf24a771ae3b93f28a48c95296497b1127e7ea6292c75e257464d14ff0777fc85150b93266a92c743de8a48a42224bd928bd88ca5eaab,
  0xd4a694b28a7e9dd9f091497ea131543d7a24b652de9fd24214f9a4a528e9655eb0de33109f9dcaf1fe296b15059262a7f1190853aaaa0a93354963a44549222c,
  0x1119497267c78b0a4aa13ba074b09b3b8a13dd473f90b3c6486498b454fd628e8a2b053f7f9111f260d6b4259f6f4a48aa42ffa487dd147bd6eca11e8903fa5a,
  0x9494546f515eef92c309928cd575090f992a0e2f4f58a96b41cb37ba0688d14b0a96ada23691eeb9a9288a8e520bf2ccce3be1d03316bb30e9b27b5b2227a976,
  0x84a55f6b0afc5ab73f089579164de1c1dcaf35e7a5ad29b08af30deb4b908fd22b25325111362be96839ae03c6f3bc856aff0629faf9889eaa49492924f62a9a,
  0xd324cd3c6531d2969f9695cca38a8b79738aca53f4d45ae4afdd39150fb9fc954552eca3371141c83c54789fa2ed3f1ea7cc545dbf6de5170f2544822e232981,
  0xbca1305e32514643e0e136bd21f497bca43b851b14c91fa7898b3f07d5e9927ad2c84a2ab5929828f1617e98b5854527f257c93f2ea9ed8545908a0c95e21eab,
  0x1872aa62cd49fbd49fabc3157e3254e29d5e0a362a
            ]) (by decide +kernel))
            (chk 9 5 2 2 6 15 (p512 [
  0x2ef765c4b896e35713b87f070f5b89e27ea5a8f5d878a52908fd58a82c953c443242d59f212832d8387ed0457aecbbb3d2eff077a494990a5a2f4c992b5d574b,
  0x7af9176d4ab62eca4cc45dcb5faff6b85964a2be427b9491fb214a4c103bc1f1a57c9576f92ca5f490c94b50ee4b9ee98be44b9ee96d047b8af789fab16483b9,
  0x48453a4b8d6489ea8af5b8ca59e2ec5dd043d97645a82b7e1c4c6d61ed5ba0c1c5dd9dfe13d62bf48aa7aa6cc4305e2a0c94b2ca49289a9423bc969224a94a3d,
  0x3f571538649ddf24847a8c992e35315c484a5a4b6624c507b8b1b051fa7a8a2dc4c99a8a39f847b264a2e27bb24fd989772ca5abf65b1112e4452d1ee81a5a91,
  0x5310f9b0a3b41ad83049751bdc8f15d3be2c515e27ea435b88aac5e99a649ea4ba062d91d495353ed6725f4e62cc59257dab6a71dd1e12eab2635b51b3c634c1,
  0x124af911e60ae5762d408dae4bded16293257d8fb9e9412233148490beeb6ff1e228d077c9077f8971ff0711d788897ca3c6ba8c649e224b4941cbd7cbdf164b,
  0x725a6687dc3d25102d77c8a0d6c315459087798c1c4dc963aa30f99ea2a23b5b1b892aec789f28ec5462a835b6b8ad35cee2848ac9441d7686c754e8f12e3d4f,
  0x4847bcd47e8fd6bb0f1d1170523a475253bacfa72b64d8f5262c5be47892d98cf4ee1f28e9037b27a77155a4a6c56c3f4e9e2828bb60d5ba49ad4f0
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 127
         (br 167
          (chk 9 5 2 2 6 22 (p512 [
  0xdc1cbb1354b58a4162a1accf19f93298788eb07304f6305f27d0c129a0e8b0c17a9e2182f5417261825995af53c4ea458f5525f29918a90860dade267a8d5697,
  0xc5596065cf0ecf252285357e9827c8a140ce20da512a53ab12b69e88328576589296092161d2956b246495a4d8b9bc88b0fb15325420fe471435762c1cf60c5a,
  0x62ec4556b949f27f1dd3983d1c378a50c52857fada642734d60bec5ca2cc607d2b7073597645853339bccf19894d5d0326a9e98afd0c18c8b9bf4c54c9f6304,
  0x39b0c12e5ea94a9a5eaede208cc118af17c9fe0e2f4c9094e6de281ac49694b83a06cf3baac7eb062e65ae4b294d45ae4a9ad14a4b3739b7983179474b39cdae,
  0x42f27d942c378ca45bd5bab835bc652679ed627707a9e2ad379163582f5ea4a98a6b5181b946cf26c8b2ec192f53e4f1639bc8a8c5284b35c939244c51395568,
  0xab1d161176f33c4a467ce6967dcb43f87b67a854627a55c7b609fd36672964dab61167b0cd7663afc41de23c59290860993076787ea6c7ca822aac328e0e67cf,
  0xf65a97c6f1f21a4f9378f67f4d86b13a2ccc78a9627f4f51707186cda960814cb0c4f525529627b05c98a294d6993db07073f81f2cd306aebb14225a509fc6b8,
  0x448ff150fecf0fe8b0cf1ad863ec8b3186b18c9e33cdea309485095a968535c98a993db06bb3f8de638679ed460f161987c7aae1f8
          ]) (by decide +kernel))
          (br 159
           (chk 9 4 2 2 4 17 (p512 [
  0x98e8fb4b8fb14d3e5578bcb86f35d4b3350724a31716466964d536fd22a444af6299a5049b7cc868e3ed872628aa5b6f3d42adfa3ed2e3f4ef739e8ab25d9ea3,
  0xfb56e2292b5d1e5bc476b6c34960f3d2dab99935758a3c5765c4315fb312e662c86b64c6f62ecc51773156d3d176516b69ec850354a5b571ae929f28395d9a8f,
  0x1d0b117278c54284f5ceb12c5908c52e2f54163b41adc1cae9ae4b9f62bb473ed8735e9692845c4466bec7e9ea7daeeae961928fdc19032acef471e24c52d7e8,
  0xa627da4b473ba3ca0a9a8e860b34f53c51a3d4a6a83392931d5c890a4a7b23c8a858a2a50bf6429aaac1fe425a88b586823c4fd55e2c9b1218ca634ba3862a2b,
  0x6a293cbbb066b288c1334bd296c52eca5bd4fa3f4bdcd92540d155484d5fa9ca831556d2e1e2bb0a5bf4f9618bd4bc549aa635b22a2b58a4c52d44aadae1038e,
  0x16f52c8ea4aaf1bc1fd429695b1667f1fa06d733c556ba929ae772b6970cf3eeb65ed5b4bacfa72067ea2a3d4b497
           ]) (by decide +kernel))
           (br 163
            (br 125
             (chk 6 3 1 1 3 10 0x4e461c5191ebd30541928a19cbe42ea7a988a12f53d4c565a28c930c62b1c58c570e4c511a5894dac88a936f52e72f1 (by decide +kernel))
             (br 69
              (chk 7 4 2 2 4 14 (p512 [
  0xbaad764d42acc13e6729ebd62b4b060a65294145c8feab88921a48c18a8fd33494bc542b10f13d9ea4551e22ad723d66182b15586b8ee7b2ac9b23e9623d7703,
  0xeaec908c70b6891fe2a1fc2daae8f28c55d766499c55b1f1619c449ea88aaf6bc1e1c5da8a3d42b9ae3fdae2b6f1ea3d5e22b43d65298a3c2fe423247e7b06e6,
  0xbf1323e956b49f26b97e1d5052acbf7
              ]) (by decide +kernel))
              (br 165
               (chk 8 4 2 2 5 17 (p512 [
  0x9445077a95b18c3da25390c94d53d90a63717e8f53345dad43f59a609e2b1828c5324fd4547eb045d98a8a98ef51460d2f52be0e239af6718a1f5ea54a855741,
  0x6c339353a9ad8e3f47c9e3391154c5fa60ad4509f255e536b6be1c3e6422d51f88a32454678a37ea9b219a905446535d27250a2a4f51578a222b6648ad325833,
  0x7c9ea671dc5e9923b9bd054d8306629ca6afd242f555ad42ab21324f619e8305c471fa98a2abb08f33d423f4ea6b6189abf56a1fac91325ab053614c14cfe33a,
  0x26a7a95ac53264281890cd4f94c58217256a6b21465fa11e55932ba9194457a225924552160bd4204bd5d962f1242305e233dfacd2627abe672c307aaf267618,
  0x3d4829eaf1273150c5305397e9e28acc4629397e9038a93d555eb2127a
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 17 (p512 [
  0x13e9555068aa489cbc4445075c8bb60bd49e8af83982c50f53383dac30757966cd9088cc8457642b12223b9373d47c50a927ccc5fa167213f4770f590a6d7f5b,
  0x368f338c315cf52ba7cb0f69417064e43fb3c429ea6499c988cf4c672aa8af1827ad55698adbc325fb57b58c70feaba422bc7f638b7bf4ef6b55a6c619624157,
  0x6388eab00b7215195f6b3d8789ea82ce5355fd8e243354a5af8bc39392ca9cd25031658a95d9c9ec57aca5aa6a2bafd1fb0517694bc6738b0ff73b7e6c298b3b,
  0xf8b78a8c9ca2a2ec5bed6c59aeaf070ee1bc77526aef5098c951f3e8c9c3a068fd5aac47929414f53f4ab0ce3babcf6252bfc86e633d2940d152bad74e44a539,
  0xa7ac84bba634911d78aa43d46f3e8fd51878acc78c55ae23e1c31c7f1de721e27f33c4735d052bcf58adbf16194d7206770ee4c71606edf571ae608ee35c358f,
  0xe495311213c64a3c542b10f523e062bc7790aa6ae18a6f1fc2ce72989f4a91253e952d711f0e4641f5fa31de3310af78ca46b9fa67a2b39252f5b79251394c5f,
  0x762a0a0a62a52c4fd339fca0a9a94abcbf9086715cf909e455393388e678ae379ae26a992b4b991181e143c4ea679067d479930d68f3fb0f56bb0af0fcee5491,
  0xae2d9ae33d663b8c391540e52895948a8af392067757dbc4ca4a0bd860fd338b8d5caec5305623d56f67afc9898712561a835719e83987504c93dbf6725dc92d,
  0x7f1ae3facc8295a3babc9e9063bbf42e34509958c849cbf55e1ae3b9f4a95189d2c4819627d59d5c5788a972af33cd62383eacca36be1cb2a
               ]) (by decide +kernel))
              )
             )
            )
            (chk 9 5 2 2 5 18 (p512 [
  0xf9a867c84f1454ad99e3f498a434d18b111927acb556b50fd609e25c41727f5d8789fd5aab1e2b1bb896a62bb56d579e89690ac39678aaecb8a7b5b62d060f4b,
  0xc78f82edeb1f648adc7d151f2c1176f155878ca51f58ce682224991ea51d04fb1157e9299c946d7186c722a575463e4fd28daf671ae4552d59c96a2b7961b0f6,
  0x7e93d47c6191ab51fb6b3ee0a3152978cc69a5253140d211058fcb43c6524a63eada42416634d1e23c5314b59311146ab8c527a8aaee624c65afd25a7899a8a8,
  0x5150d743586bb1154352161d6e522d633ab6c75b433d9d9f39063b0e7288855d799cb0d5d7ea0b1f2520fd908eec35aeae414f9242fd6bcf43145d98b1f2ef3d,
  0x2b3cf99c96b988f133e5ac711f6188f99cf9b2929b591f156cf3e494cc58e7707b55d6f22ed6b29f69788833515574c578a0a2f505888c97ecb49692d5597a3c,
  0xcbc512869f20b955dea64b0cfb3c47888adbd1f33d867da8c66932435f22b5e2c19c8b925a98c14fd27a98a5ac52622c652991ea60a2cb5ad4789ea47c7e8ce8,
  0xa0a5f1698aac9cae6c35d878d04bcaba1ea66bc4a9a0ce531ad8f1305771053f662bb9ec9888ea0b41788f50f13e953394c6435b2ed375720a19cbb619164b44,
  0x8a8f06bce682b39ec58662949774d6736f0ea588c3505423252a5355a1fca363882d35ae183414c52e111a0ddc674c4a09faa68c1589ea648c13f52f8b14d0c1,
  0x2
            ]) (by decide +kernel))
           )
          )
         )
         (br 103
          (br 159
           (chk 8 4 2 2 5 14 (p512 [
  0x2e222c38b31663d2d5ba395b51f07277ca3c4769e1153e4d6c7a5b1630431542f955863a3e18aa7888b9b1df34b222464b4a333924e60c46bb5b18263aae8ea3,
  0x5d4652d3abf45396a9297d61bd6222b4cd464c924a325252a52305434445255dbd63a4d5312625a94f472b7832322ed6a52d7360e4af707d2a58392a6b152ba5,
  0xa7c74f94945b5053ecf9c58fbadd1f4e7b10630583929315743f59223583479c8c30fdbb986acaf4a3d24f58c87b4b4ae92262992c38fb574c3abb83be9772d5,
  0x4b8c5bdc90ae7837c94715a888c5da5335d61d4f317257a90520a7ee2d1d20b7b0fd61a9e53d05bde0cf924e7ba3a232aaa4a777e84d976777ca0b47c98fb30c,
  0x414f923e8e877a3e6c3dd61ae9f75b262909f259c59efa86a5b5d88e0d7b0fb
           ]) (by decide +kernel))
           (br 167
            (chk 8 5 2 2 5 16 (p512 [
  0x1df325129c4803b05f212e7ce9c50aaee651e073993dac7c8aebf4b7a0e7ebe481a0f059a8326c2fd18960c165a41cada5a4660f059392149d3d2eb054764b83,
  0x96297092e4a37aca5039c98d48455cf5451477ca928694552deb2927b051297b882d1e921f2b37aa0739928f5284bd4a41eb453245ecf6521edf3071099e93d5,
  0x3551490a6af920a17b059c9f327add1c516de908f9948f54645bdea9a9195568b294160e7e92121290a9b291f25c6536f2423e4f540e0eab9e8a59f3350f94f6,
  0x54bbc98b5b838b9a0697d39ec3e573d5b277f1ea0cd60ce65a272b8ac2a6c24ada9a424f59cb36524e4f53f63aa30f61fcb7dfc7b5d81bf56f5558bb93859bd5,
  0x21225ca4f91dc8313da490596a6c3e5215f66b4b176beb377329652c82e36f25bd4b62d6cb793642696828f53f48ea529b5cd4b23a4b
            ]) (by decide +kernel))
            (br 147
             (chk 8 4 2 1 4 15 (p512 [
  0xa5453d8494c1a5be5861f3196ad69c1a3d764e49ca22f927223e230522237a3e52d4e60bd6b6444478f67518b250de9491a515292528d47892e147d3dbd55747,
  0xb4994452559892a06b37a84c925335031b96c7cb0d1e5ac28df31149461e4a948f988a3c82929275f2445772ff26b58470a1b999ac3479ee965ccc587d52cb9d,
  0x3e6729ee6c889294147cc44829054448a2f88c519823f9c9ac265462434d51622156cbbd47e32f394f6e67bb589ec14f920e8f8aec46ef8dc1d6c19b29275462,
  0x2910fe726b2ee0e24288bd4cd3d888e6cb0b34f95185dc14147119c976604f6f5105478f6c929698be6f241443622f931c9ca227ca8eba3e4970deb7bd4a10f5,
  0x535292ca82a7a94bd46351147be44160e16a8f5d89141d213db24516e2aaa7a28c8f1f84153d3ea52f511e4b8f6f9558b2c450535dac415f26399a3e40e
             ]) (by decide +kernel))
             (br 143
              (chk 6 5 2 2 4 12 (p512 [
  0x1a3c7b7de2d9b64c4451f834847eae69cc0c848988f6fdc1d6c82a2253831a34ce30d054a58e243292224467a63a72fd518c51053d59b84ca428cce47cf7274b,
  0x554c28cd9cbec4268a8a83
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 18 (p512 [
  0x1c5fab34558696b4bd4649253f5394f462ad29d8889b18b585724e98f4b7abe4a58ad4f456a0ec5272cd7a9927cca456ca13e57264b329498b56cf9aac764347,
  0x1940cc3a06fdb58f9476b7390466adf25b53d3dd9219b0519a9abf6064445a9dc9296a115f29aa22fd40c81b1d7b4b0bd82a4a69567475fb1598939665614f43,
  0x56e733d16251c541eef940e723e68a61c7abdf16adca63a1f2829f6c08c9549ee3e4fd5dc447ea0b032ce20b09c5d947cd6c2acb0afefbc3b22334fd8c8b0e1d,
  0x43d4cec5508bba4be6524643d4cdb4b0d253ec888fb5d95629c5851e829f6bb232abc58c33eeb6fd0a1b0c0c7e9693e4335f6fd40e720fb7ed84c5a2cd43d503,
  0x909947a0ebd169cd94b5f9ed4216fb4c1d4d0d23dc458af5212c69f620e92bd51a13922622a4c1562c91ee60b02425768a91541925455ea0c754a2a5faf45cbd,
  0xec3b9ee8a915509ea9d1fac7a58ad1f6c7192ab2c211f612c4c75ebf60b399293514b2eed3032f484a070552430ca7145888cc53b3572122b94c96946483922b,
  0x15aa8235d9091ed0764cc6cf771320cd81ac60a455f219ab123ca38486098ac71f2849fb4b2ba8a87dbe68a051af4c57b9faf94153a2ba7ec15573d149c38453,
  0xf29c9114e549b58c718d4f539908f798be49aacac3ad70511582a9e0e5aca74247aa8c4a4a254c85192524a57a428fb35146608971ee0a838c988cb4a6884ca5,
  0xca54d90a326064b3911941c94bec4628b65454fa4a4f7252bdc2cd4334f95c51594cc43f464cc67a2cb55455719a8f90b4c45ea7cca49ac95ef6f0631ee22325,
  0x1550f5a6952424f76687a
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 97
           (br 163
            (br 71
             (chk 8 4 2 2 4 14 (p512 [
  0x98c8c5176a7464592d6c593662dfa26cfb51c3c50c55f22ab8b464a0ade63c3d034549cca5ea2bcab2b456a4a6f27e335f252a9c264bd5d94d40e529d455e31d,
  0xf4f15da52284c18f8f928a98bf493cd4849f3256287896a9faec9d2963f54292c7c7ec645a5129c8bb28ac52f5e3297ac4420ebb9ca823254550511628bb668c,
  0x40abcbd24a5197a7952652c50fd338a218a3f50a67145767da9c409fa5855916ac1504f1112c59283ed42a0c96731524a6094e4f5298aa1ef524a558bd16a8cb,
  0xcd0952f6522f4fd988bd938fd0a126d7a3b19e4a11492c250f49d6abb14255cf2a4a4e928
             ]) (by decide +kernel))
             (br 131
              (chk 8 4 2 1 5 15 (p512 [
  0x71d83b9f8371324283c1dade07d6f59f068310a56866a844e775d8c52ec94dbd3f18a5fa049d0f93d5023153b1d13a495e22ec9d7ac44f63146287b7ac7556af,
  0x524ebd4314c90f86eab8e8326aea2a425cbd464ab451b1622a726a94906515354a4476af6b4d8c5252f50f56299a7c81b50c7423ac57a8c578c4516bf129c586,
  0x7264962668949eef588ab44592a5c9461f45e96aa12b6228927e3d4851ea7e9dccda0d76495294d9252d76f58529a489b51462a74aba729f89b87a42f914253e,
  0x5c9027a9763e4f58ea546091d2f5ea58992668f978a84b49e25ae62aa8f92ac7ebc490ca543490f59495622d723dc7899ab10ab5e99b29508610697caed2a791,
  0x28cab2ec5c9564c55594a6c
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 17 (p512 [
  0xca229ed843e6736f18e649572524b297a83dae47acf4cd15db2a8a7a8f55967e7cce5292733127e7c9314fd9b252629e8f94c5295e8b12b49d4a59a8aa8de31d,
  0x114a9295b2ae7e575214958a8a97a9899a2222647b4edbc4969b4528a7eb3462a7e9ea6292b2492a721fdee6b9314e58e5caf44f58a92ca5f21dca699cc70f99,
  0x5e8a0aac9d5d87d9ec94a29721ed564cb14bf92192ace1127711c7f3dc7c848f7a2aae2ce9ad2c9ec854a13d33a24a4a4357ad93d0c7b3ad278b0b4d9cca5eb1,
  0xcf453572a2cd4a6ca58a2647b946bd29c9398a9087f3d9469d11a419124e9096489ed3419cfd2962bc64a5a4c70c17b83e4ce3dae4c14c89aaed3d55c84559e2,
  0x263b05297ace4584452d49fa7aa515e29c7c5d945294a19895a4c51f2c56a28f4ec10a32e662bd1852f583193c5fa2b53947d455053104595e632ade2516628f,
  0x992d5c4f64ab085cd41b8a5325508a593b251af3d5e87e97142d5c6b98e78af6621fa4c97b254d492cc692091b4a835b27afd2ec78a6a64c945098a5dd2d5e10,
  0x529b4546457a62912a317a9994c949ea4e7b96a5e93d0cd7b97a2e49d5acc5fa948bf0c578b16bb22cc72426098e789fb4b296514d75c5e263a8c849ea629e32,
  0xd4f514d2cb3f27eaf90a625257afd0a3a489b1eea35e9ea3f592146c50fdb8a9b4914664abde25ac711ec6394ec10c71ee915e98a78a8c2d57e3d94e62a653a1,
  0x17b3d5148aa9f2948466cd45ea
              ]) (by decide +kernel))
             )
            )
            (chk 9 5 2 2 4 19 (p512 [
  0x42bb1ee7eb069b9fa4e20b8b262a0a0b5b15d50505ada6eaf118f8454d63fb1c949dc4e51594a06a70bd1de5290853aac90a6e0e4844e50f94a6b0737be69f77,
  0x8a3f5e21fb2149d397cc547db069a93130eaea637160cc3b07592427bcd62228d1949e9b3d9f95b13f4c716add5c9e8d71dcc5e446bad662fd2824e6de2e6fd2,
  0x89b2ad5235cf729b58a71bd4661482a12c28c796ca51f6725aabaaa09cc51eea0bc49abe62327a5881afe5f9ecbd9eb5718a7aa8c98a6abfaaef90fd40d2d609,
  0x60b6bab949111576aa6b9ee1835556d035c672a09393dcbf7c929314888f551be6424650525288ade446ba90cf4bf9882fd8a64bdc772b69e8ee63c165b570c2,
  0xdc7f9ea2a7d18ea9828a731df2ab37d3c839769c89ccf4c14c53522a3267b2d82822d4690a92f108f29e9aa4b26222530529a4f5398289cc16235b2ba4e55b4f,
  0x3538ee4a60e1922c5e287ca453a4f158295729c3d916419460a9429ac9b539291725ebc45ebe4fe1f05ca8d07359f62b478c1ca345b1c54a7292925788f103c1,
  0x633d1463f4fef93deae6f1395160a29c3de2223311a6a7a4f60ef92b90535cad378a73dc6f416964a4a686b141839466f94c15251ae66a433dabc9c629254e50,
  0xa47a8f57b9fb4d4c45564a273294f5ea7ea6357252b4969495ee98dbc5cd8e6b95e4e4f74a555ab83d9172513992a6357b7878d5d1ef9092bf4a33d5f24c4a6a,
  0x4
            ]) (by decide +kernel))
           )
           (chk 9 5 2 2 5 17 (p512 [
  0x651159a9a16662b266a41c88ace933910714e6297ab39ca535720b5d7aa2a2d5419089fa62b92f49cb265ec444e60aa30a12ce7240e4294ab49c9ea7ec95e31d,
  0x495788b3f9ec92a12939252d57a648bd1e50741492a4293bc4fa326d3417ac44494ad40e72a2849492c1e725250f5566a494a29f682c94c5fa2f29498a82a224,
  0x1f562a0c85197e893d24c72b50726a9395a929a493c1493a4a4247d2a7362d52525292a4f9b5ea34a48c12f55a2ecc5192b291aad132459e51e0fa4c95c7718b,
  0x476549253eb14a6ae46093d574c1274ea23ecf1f1628fa5220b4d29290ab64a65c3e972ad9e8ad2c53ac910584af5e22f45567f3529b3d27a60cc41f4b5426ca,
  0xf5647d9ca8af1839255bd82f51724da724f5ea0dc4a9e277282c7928c1519773d4a5a8a94bc51583aa484a065d925424f60f70329b270eea958846a8250444c9,
  0x68b3b7962c978c945ea522144d9492f4fa77648c93c4b953d8a1e287c95154655f0724a29b274a5e21a5922f41ee065eddcb1b7b041dd29449662d4bd92824b6,
  0x49d291032f67aa4bc43169a94a62a31e262a1e4f41dbc6628ca6afd1093f4849fab1649315345
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 143
      (br 165
       (br 103
        (br 81
         (chk 8 4 2 2 4 15 (p512 [
  0xd187470669e29b84ce6535f03a9ea44b058e444fd26c304fd2acca8c9376518a35dec1b92e8099a89849892f5294446698a559370930d32304cd182c39c96aff,
  0xa55949de21ec618ce53bf493bc49ba3c4480901a68a53c64a103017e92724e4db345398662bf488bc68f2912e6398651c9f9889b3d4c39e878ce426e12b1888f,
  0xc53d19a56527295eb4d18e26d4e3052efd03b558d63c46e3046b23cce51d8e4d947564892d54f253124fd371ec9930c9ba02ace2431cbefd6090930c1daad8a2,
  0x3c4cd93d1d594
         ]) (by decide +kernel))
         (br 201
          (chk 9 6 3 3 5 14 (p512 [
  0xf89f3d53d88dee8e4944ca4b214b480a4a406227725d7665484aa6af8a7a3ca54d524fd1ea29dfa29de293cf419e7a63a4f250c94b96a61927929717ecb60b57,
  0xf647a6dfe14d9ea6f11c192d5253d1093dbfc26cb327cf711af93d4e4ff36296a42809894b5fa26dfe5762379080cb5828892d1d5fb7101bc24a9a9cc74d8c77,
  0xb54864e1fa5a9f68f538f563878cf4b2a6e27f2730c9ba3abe7b8898767c3f4b18499b4519228b095ebd6532503cc24b923c5f49d921fa7aa5c3b98e15c7725c,
  0xccf471fe2729b1cd2e3be1ca68a9888f52a6972ce533726ea6c9e124456731d0520a47bfc60dfa977d85c8c72f8eb651cc11f394fd8e9bbd47eb15867b11e424,
  0x977471e2969ea25e135f1064d976ff23263a0214f874fd9751cc77ec1482896a4e7fd153da9873c18c915c4192ebb27cfb88888ad5291acfb9c99c1d5fe26c3f,
  0x42463a6efd12d42586938c74d
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0xa9fb2920aa2ae63d6227ed343c6caa6ce49c94221278d14fd0cdbcc8716cd8ff26cc714e638e6abbdd1c7e8fd829214c4fd4b68e143314dc829fb6588e0eb757,
  0x222e5374453d4b5fa25afd8495218b2d3d511808b530c7ee2e72ff2f24843fd836744463c947ab166254cfd9e8ad0ee66b0cb52faa9c94fd96c169a4dc4268a7,
  0xa9c3c53e6394e9b82c95391629eace828a4c164b1198884a42cd3151940c425924c53dafa8efd121afce4a98a3aaacd3261325212b8a72b3a4e566431116a81a,
  0xa4b599c85ec0484986406cf05105648a1a39ff2913d94a0b5f20b590a9dc6ceac853d1cbb30c5ed21a3aab0566bf4648acc06a6a396111261db5670893db14b0,
  0xb3d2022ccc9848a9d1eb329929013f47ebfd839b820a9b6694309156b530c84a0acab5294890c24c3bebf480a9290c965a57c2bc24425477ec447899a96bfca2,
  0xea2aaf9e6224b51533466bec55ad4c37fce419b473fe0a54d0929caed7c21253bf4c366d1e5214988aa619309cdbf41ed92b3afb051fe3162249e0af19e849e0,
  0x66121ec539f6928d63ec4b98e331acf705b285f0fd3ca0a84bd455b1586495672135f1927eabe339e53f112c23388d30d4580a0631cadd94b8ab6c3af87b30c7,
  0x64b1e4a19ca71fa92a12c8b0c7ea7e1e58e9b49e8e25d535945f29a96a6c3f58ec3afca48a986848ab5a86448984a5c571dc4c86f377ebfc7e9924164a2a47d5,
  0x92a64cc54912301b085ac9c77558c95258e1fa7349cc778c945d9863c4c72e36117c44d8cc33d662534c39e898b1c974dd7c84839a6f093ecc331dfa29d3714a,
  0x49c6d1f661b1c64ad4a3909106c1156c5989e21b44db24c53c67afd060a4464ad6624b53f8092d0c15e
          ]) (by decide +kernel))
         )
        )
        (br 79
         (chk 9 7 4 4 5 17 (p512 [
  0x33245ebc672615374c4254ab25d825299a8912ebb18398ac4849154d9065dad4ab8ee4d976c30c1536ae4788f5588f5d9534b8b13c4c93d85199c978aa65faff,
  0x5bab85dc24c543521a6c9c0ab97f26b3c159278cc4939922b757325e3416085ac14f11e2a6d042f49978cdc51c99505e33d0c584a03310c364a430d8886598cc,
  0x4d56c8099a3369b154c90145464878b14cd56eae6718a6694ad70cdb0a9a64c9e8210142471b0a8f571011de0a2ecc36698b4d0c5a699a4b56555de3372a632d,
  0x5794522aa2a82f14044950164a12515e347938a11fa2acfb26e0a8f28c7e8fd51a434761c4455e0a808bd8aaea49d374c69a27a82d1c80d35f63153d51c8099b,
  0x764b0498bf51e5185314e8f56c47a6c4b3eca3afb0c62a4a1824dcf5395e94d7e87ed355b6482acb13e98b090bd44abe508b1c258afd1930198828ebd8abc501,
  0xd0abb5caf9e93d93bc56347109a68af2ae51b5d27658c92034d0a764ab3319283ac255d1af257e860b146bbf49396d30af158662a6c9567a3aac4e95619b3107,
  0x484ed5d2d6684493acd92866a8a78cc5fa3f525b38a9c95015144784dc94cba99f73117392a8a66c9c536128c8cb98cf5921fb8b1fa3f66293d4c324fd98a8a9,
  0xfb9884c727575164ecb0a566893a12c1535595244e92d59d274258223d4f31212a4cf592425414c56325052c2662788c15349298553612a2cf592274f158bf48,
  0x9b19367017cce53a6d272ed939310211e5acc53d4b5934d2ae42592193615367a2c45f5ae4bc24
         ]) (by decide +kernel))
         (br 175
          (chk 9 4 2 2 4 15 (p512 [
  0xe24a6ba6caf0c93d5034ea2a3f515538ee8f1ea3f5152e4c56b8d753a8c9ea5a24ab7b02c95d4485829691f012c3719893150425b01bcadac14f4fda6d5e0ac3,
  0xfa648fd9ecc562ff26266a02478d71ae7b59ca6b2647a9298a74c9ac4bb7e8c93f42bc77a3a3c4e9fa66a8e724043d5398099a3d5fb4d096a6d39809fa5de4ea,
  0x2852956d8564d073623cb528eab9ae456fa35d422bd014f52d5ad94988a14793935d464f5157891132e034155945504b0a82a2b0466a2a2d5fb392727ecf460d,
  0x896b258e3c478b04fd6bacf31a9898c454d334a9b2c808f12ed8240cbb9c8f148622c9a08d711e35d2efd22265c845953dc9d5c5e8de4c433c26a6b51963c6ae,
  0xdeab50be7ba4226e122bc8fad8f798b24649472f4c9b0967c28c99e9394f5f611e51a24a51933d19658e7b835a8bb25ca32c2a6d5d6757488a2b3d2ba849a980,
  0x28cf11dcf71fa569761ccaf409413c5370911528cf77ac942c
          ]) (by decide +kernel))
          (br 127
           (br 160
            (chk 7 4 2 2 4 14 (p512 [
  0x899ad0d5de2c11eaa687ab14c9426623267a4f5e3112229886330d9a18b57445e253498c45eaa314d4b48a98264a3c8a982a37a8c128ec3132b16687ad6de339,
  0x19ab531e4e9e9c55b20b3118a6694a4150198d5c35d9a64d3455d4d187056689692da698a90ab7577a8c91679
            ]) (by decide +kernel))
            (br 156
             (chk 7 3 1 1 4 14 (p512 [
  0xd8ee8f0d6af2ca949aea32aebb7aa1245521808c128c64becbb66b0c619291774d5d43b9926ba64af18e2fad5ea8488aa42c3809e2ab0977e9e21864bca59ab1,
  0x2ca63304f10fd4bb241925d98d11b2ad4fb041933570f64
             ]) (by decide +kernel))
             (br 88
              (chk 7 2 1 1 4 13 (p512 [
  0x3a02ad19a7ea1ac3080a3266d7555a3a64fb60ca4c9a2225e2a64cc533488ad68a30461d168f270b0d1cfd7899b3d084a0690ac260c15920be9112e55b15fb31,
  0x16554ca3404cd434a9d5c5968ea9bf4889fa32c89a38fd32e8a26d8551419b553
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 15 (p512 [
  0xc5037a87731dfa1ae890a388bd5093f6cb4d66d6a1fa5acb5374f47a8c71ddfac30a61ac95478c363a2a1ddae8d11e809460eefd4550384a84808a363d9e8eab,
  0x18f5222773f51e29b2d4f47eb0c8aa9a8d28a444fd98aca8aa9b7d1e24dd0149cee6ba86123f44058a64cc47ea0ac114235c5da3ca361d35324653728d3d1114,
  0xa9bc6221dc29256a227fab91ebb31c23ea63da5c5c96a5e95751cde5d98664cc78aa6c6293a5a912a37ea649ea5a989114b5ea534c71ddfa1ec4a8f67718ad75,
  0x3253720b473267a85b6635382d5c22b2d668bb18a5dcc5ea414254c996bd4c580d3431602788c351e0b2960909484ae87928e2a30642f520a6090590a12c513d,
  0xd1e14d64b2cc35788094a6735c62bed4620c530eea323ca98893d4c16b84f3b9bc3a95d36b529a52864c150126e52c545859a80d36a63ec98a9a40593531ed1a,
  0x61fc64a3e8e594b2aa7374f5314062249d474f430cc980b1452896c050948582cda6bec618cb131ab8de673f9090de528792bd4c44a347e986bb2c26498288be,
  0x4f54546b2ed5e35c7728e63aae888917e9314a4b96b9ad463d4a30577ad5c32496a7b652529ec353a1bd76fd1474c58e9ea6e3bc447a8ae8f4db0c808f131ea,
  0x5725c98af494b258a19b471764b936bd44bf415c976295d788f1304609fa8d5e898c144ba4ebb64c44083abbf5ae3f43bc14809e427a6e938b93b9ac60aed1e4,
  0x1651928094a2f62b530ae9ea6e2ed934d06fa9844af4a519265936ad526ae294bb1365db247ba6b040f68f4b9ae23c
              ]) (by decide +kernel))
             )
            )
           )
           (chk 9 6 3 3 5 15 (p512 [
  0x1e220c17896a47324c76583b8ded77e8f51ae5eea65b68232563314fc2bcf530a9f91e4e4da3c6bacc808f563d364ab394d1d407c4f8893f92a3d6753c168eab,
  0x891529a8a9095754d54c2bd5d449523254e3ba3cf290bd43b98e14253b0cfaacbf4519ea2d4a7575fa33aaec94f593c041dcc72d69a2d55727aad8a39f9dc51b,
  0xa68864b9aea3c78424f73c4b935966c91010f564a9d153c9ee8f1364c5923c746cb24e7e9099b9ee515276594617a62d0537127a2a6e32e0259ac6ad2ee2b8f8,
  0x9425391f5716a9c98ea37ed1c929253f57d0fe9a02f9b49964d341dca7c696b251eefd4794d3dca6d5d676594d55d46404938ef25454fd0d75167a94a4ecb24e,
  0x4fd51e3cab91e1ad153ddea4f4f731dfa26ca2a4e7e8cb9e4fd3162a8f1faa3c7c4484ace2a55915947c54f20f7939087ac54c94e6022023ea6c26ca13ca3c5d,
  0x12d2a447b255932617635c9d1e55d674d927519414c53f53c940ee9bab91e51bf480a82404c1a6a2a31dfa21293c9
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 103
        (br 81
         (chk 5 2 1 1 2 7 0x29c26d4e4ba7e21b3755c97968972724bbd42f9864db36435b (by decide +kernel))
         (br 173
          (chk 8 3 2 1 4 16 (p512 [
  0xc9013d6621325ad5d479bd7642414670774d89f5a8fd4cd5c335f6970b5809f651d574a642accde5a2ba5568e9b9dc7da5c4dd4767ce64d9872d26f219fbcd27,
  0x2f671677dd667259c933ec8f25e6e29c4bd9c4159a7ed8ca48a7a39372eb452b34926f47b1880bd4cd232aad1eaf790cda288c972f5324cd9a8c13249ad54fb9,
  0x84c451e30697306c71354e55b67bfd8c18264c15394451f3f147a2a629ca227b0c1414cd17df6404b3a8f31b18a719b4718653cc4416bb35ab89ad5cafaaa7d9,
  0x2528f11e9318e3397c48527111673fccf3930612d4c68ebba6efd3fc3fe8eacce4
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 17 (p512 [
  0xe19b6098b7327a414a160c246497b30d097f99b2a6529902bc9cc7b9c94f63fd1d5ec9287ad4d83c58fd0a72d8777358cb3cdc143c4c5b98663c4d659a551eab,
  0xeea38c33344b98f05478a7bf83052e6399305192789eea65846499a788bba3c533cf3eb3d16e73f7da6c61ca71e2648cdfa0ad82d4cff1fe59e6e4a15ac71dcb,
  0x259ff031e6a99fefb1fb091637aa13274baeca3aba5d98692905335831e6b3dec53b0f6306093dfa4bcdd532e69b84259363638ae2a682b34f14ba3c534774de,
  0x85c30ec6399accd9395a83b9288fcf8c3359e7573b888992b51fe9327c1868fb1a4ab388fa989f20ca9ae68497319dea8fcd8c1125a9aef573cd3fc5c0e4e13f,
  0x779d16e73f1537f939848965ed8b2c606914f376340c6619a5cd8cd68f7d83251a8f2c47b7989f1265cc9e8ff9ce6e4b03ab8f320cfb2c613c4b5ed6319d264f,
  0xaa3d3d4a6f75327a31c9712eff1fb1125a7ebcec63dcdc4c44956339986cd32439ca57b0c661c451e3f463b0cf6090c16ee9779882d84649e266901446fe24c9,
  0xe87ecf5053360d833399e67f99c3f60a61b1d1f63066bf5118ea527f8ffbf96379dec4f92e4d45f3399751d1e2fe82c95353fcfd0a725d9a2630964a3ec64b44,
  0x23d7720a94a7a3ce73870737
          ]) (by decide +kernel))
         )
        )
        (br 121
         (br 173
          (br 83
           (chk 7 5 2 2 3 10 (p512 [
  0xadee43291193ec62911a6a92a17ea0b3122258d0d5ca3258d0d8a9671255922458ab2c9315fb39112314c9305ea8e8305ea7e98b452e6621128ea6260bf6530f,
  0x28c7e83ebd4fdabc8490c54a38b93248cac68a19305434fd1417
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xd9764bb34416034728ed71ae404c16694735deb1528a6b8c12e482a65ea64c867e55d47090c44c93b9650471deee39a24c59b8669215c9834513737a3bd61f41,
  0x1ad74d567b7835976cd2de3a886d5cd751d2967d6f11ec197698b259b01105565157aa52c1968c1145abca5352ba66a1a96a52304b919a5ca5abbabbd4c99084,
  0x2d26f219f9474dcc1262528f626f47475ea4fd2982d7457bee1e2f698bfc7ad84aeacab0962671354e531669ea978aa646698aae9ae3145ea3a66bd6723d47aa,
  0x983052847aa0a5e8c162a8ca3b365a1dc974a5370bbae92e2d4444b93a9435d7ab049b905186d759d31286bac92622d68e9ab36424dd834149bbecc351c82a8f,
  0x9191fab1a7f475789b93a2b95efd455051395dc8ecdd9a977d8fb22aacc8449956578af204cefd4156ab11559aa622bb05a4a6e25c5199262d9ccd9c8fd18aa3,
  0xba731523280cb6c630c579f8cd0de1eb38a520a988adb3b349f4b88e98b2d17266a6223c9752992fd9bbec4fc2ea73573b882b347ea1a3f4fe6ba0b5d908d78a,
  0xfdae304c9101a2ac27f9fa8ab344d5fe559465855ed714a609354b6ba67a390125aaba3a59ebafd1ea66c3c2959a1fb3527ebb219bad49894a4e5fe335390fe2,
  0x51d7e729fb5d670579de322bb2113657cb4bcc66ae4467f4726244a1a434f55e6433729a9ca5a25b65476f24552111d80880de66b492ea5d49ac86f2aece4aec,
  0x4b4ae9d4608f534ebbaec849698aa32fa1ce0a7fb343060aaca52326424a563988fd454575faa319321a4959242acd54
           ]) (by decide +kernel))
          )
          (chk 9 4 2 2 4 16 (p512 [
  0xe4c50159c47cdc4860a97101939fa262fd4068b470fd59e4a49df67a89749cde1dc9729a88c04fdbbe6c66ace4b858d1e4a8edeec65cc93a7a6f12e93aae073f,
  0x1d1c51d9a4b5826290107f2b9464fb0498a95fa136c109f88bed256594d3041feee4bbd41dc043fb0eabb9cdc5c98625280bf505bb929504505924bb36a3c064,
  0x539050af4528a5c98749ca780b0c5c9feb11389930cb0a6c808fd43d928f1317ea9eeefb161444ff61aeef5262304cd589674b59161eee5dc7a8f560ce5ff7bb,
  0xa66d147e99b39c392918264d14cd8792d2e6f6fbb995f5cd2d49492c157719a808d723cbbe0d67232465636118282d156a40515203455864acb26251536584b1,
  0x2c994d18339c3b2ec7570c190a327e9213f6723d662132c13d4a59482eecd98d068a4c44c59262d154e0cf1514a8a9fb77282948ff8aded4d19a29e024a4c2a4,
  0xd04539ae2821de2cef7716a53e4c608648f532d9b41526620f54dcc67b8301ea5753a6cff98d9ef623a889feafde4a6ac221b4d0ab6092f394c70f9b16b7b18,
  0x949f5a8b520acd444d5bd642bb27298a6a4c4fb2d52d82a7acb1ea326826b84b1dcae88cb0e6b8312f67c5941534508beab28a93e0ca6e6eee1967fd747a9fe8,
  0x193214652d4f46298298c04808f53fd01648b529d8248539b9955484d6ab29229c669eb152
          ]) (by decide +kernel))
         )
         (br 125
          (chk 9 5 2 2 4 16 (p512 [
  0xd4dc95125486c260a22b1146c3111528a34f45896351c457a4dc3da8ca0a5582f120229a98c9e0a51c92c9c9892af19e927589451dd3750642c911d64ce5fe9f,
  0x4d0955ed645ecf59224b3d4b60b1d0f1888ee2c6c99babc51cf782812e124dc15928e9e331a98889830149d4720a4140712a82aa63764a3c274fd62a8d862a72,
  0x96325a9dedff4714630f09295e28091d3f5092fe47a6d924c492b24c582898a0278b264e18b3d3f49e9377eb249689b2c2816498b051374d5e280887c447ecdd,
  0x67518bb425014148298684ad433505938ce910cea34790119a30d82a320cee30c28d8628d4acd324ff631153f91547aef5325a888f149a72cdae64144b60a5e,
  0x90f6c556d4701888a356c56d46c50c37e8f680a62c93c47899632d6256d47111964c4bd0f67729d361dce7054989ac5577614a68659828f668c75893d616e727,
  0x587639b87b09add56264b1c2c505928b3b1b27670af65901478cb24b9fbdcdea6ff0fd3d91e9e9151faa56689cd6c49cf652b154623c7b2ca5a98a3ba8c3d92,
  0x15295048498e24ec9335834d14d668f163915b3ce51117b47a4e6387b9ca5eb619b4519647a4d3911d9ca9b27202418fe4b93d19c6623cc91dc51c04c60ee47c,
  0xa1578f74dd8a444774dd835314a809fa8c893c04fd64884b244fdfa3264aa71dd278284960ac9192c74de228f2721e32530539a4832e7a9ca0acda686394a64d,
  0x1dc9f9ee3bbf43b8c553c4426a98bf414ef77ec76b75f0feb3a6e414774dd361dc
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 16 (p512 [
  0x6e59ddd3158b2430aca4f98624b35233474ea2a19cd744864a34b517b3d9969d2ee425ec4e9132514a61c8461d9d2a263531e2327574dcee4fc956758b0536ff,
  0x5695252b5c51d773186487d3d8b75719a7c3f4ce8f37b2ea61218a92e59ae4a94949894a84898c257af113e4b921534ad32d3a19c19e0a78b2c789ea82a65122,
  0x938832951e6386329ac93c55e3248a9766308c64884aecc62d8cd3e1620f695339fc3fa3278992af12582a7a0fe33af4bb31882a7a89145649fa7b16c669f0d8,
  0xf314dd6a848c159c485eab5163099c847bd4aaa6357a0d1ef619c98b272503c5fb054f6625049f60d5c2b4de61a3c0feae4792d4d59a55ecf4d26235c789ecfe,
  0xd254546090547e2c33b369387f1ec67496ae25c7b30d1ebbb98cb2ce65d04cd27221345524a4c743d6bb419883587ec125c9c92ebb32eef571377e9960fd32ea,
  0xea4e8f052fe2bcab27c7899ab08cd284c1c65395ad1c7e892bc66a55cdd9624a84d349ca4f77139bb9979bab8c328e55b2d9b0ab30d7665b04509fb4d4787edd,
  0x37530abb99362ed5f47b0d3e31c18f315a94efd182538a53aa7f5716123d455aa12b9d34b19663c41e25ed4eaf41325965ed3643c4dbf54d32d569f08f5a976a,
  0x5dac6af9379b2e67eb364d9eca694d3f45aa1e6389b668c77eb06a68f61815ed72829aa8b271e27ea5d961facb04625d975709d928be31b5c55a9c2e08dee419,
  0x1eaab68c9b1093f59731ea78b47b0c4d8c13f6ee1930949f1e1dc4b9ee5d9ec425414b88ecb31665a3cde23c7326d4e2a492a1eab24c609252ea6c495564ddcc,
  0xad2ec7b8f1494fda9a8e26caf24a65ab43d996fd58aac658fd6689d3c49ca4afd28ead589ee9f1ea8790f7e941af84e6af7322ab9aecf6
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 155
       (br 121
        (br 163
         (chk 9 4 2 2 4 17 (p512 [
  0x262c265a8c884a6acd3164aa332c1825e98a889fe02ab838c51830118e47a23871569496231e435d16f1fe03091294e53153511809626288f08623b9b0e074b,
  0xd6426685f8eecf31490a323157e61556b17e9115b4406228cd8c8c9facad94466ef5d968c5186bd2120c362c04fd968c54b64b117d8530fc7b2420d8cd3da0c2,
  0x92a530fb5ae76f2b659c65d6d3d4d61e4249ec4433cb188a62669fa87d8e4a19ac50f931622446b2668fd87d8e5afb07d36abe629ea464c54a6e703060c455d2,
  0xd80cb6f262d6c90b2e0e32ccd4956b2ba4f6423f64ab187d8c7e90f628fd15d33f1698aaaa2a4b211ea65afccd129494cb669fa7ac3ed7871254b61e4954514d,
  0x3d45559a3f53a4e55d4a4c1242a29facd588fd4b509629eb5b0ab7e8a0bd4c933642222b165909192669eb21496d623d190f566c849e87cb352590a2c4b6420c,
  0x4e6525a706fd485251f258a8a7e92949596cd
         ]) (by decide +kernel))
         (br 165
          (br 79
           (chk 6 2 1 1 3 10 (p512 [
  0x61f325466de570f95ae4a909117f9fc80a1a90a325dc90a4a7f888b1464ff21327a6cf4485f662d6c4058a66a7a122c527acd3d8bd48490a4a3158698c45f6cf,
  0x2ac819fe1ddf649d5
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x9e9b3d1fb29b58849eb290cd809097a98a4047a9b4c5c1d3488a9acb85653580c450929b3d67c9c5191e444cb3f99e33c4260267e0c969fb6fac94d93bef1f25,
  0x5a314d7558b165cf43f55666909548fd7dca43150ebf2b9354844d6e60fd872710efb67883c9cfb3f441cfb6498a516223ee9b012422f60262967486225a4b0c,
  0x27a96b14d63d47aa2d9f092d68490996c449693d4b4c57a8b166d372f270ab4454d809962c4ab948b14a53566880c24fb3f49ac9d8a5353515a6b98a5eaac629,
  0x92d4256b809354454d5adeaab2b8849867ca433517aa2d64518f52b54d1f32d88911405854b5598cd94618c5146f515751cb6128cca42b529316128ccf59e1ea,
  0xd3f622c527abd26acd96bec2ad112e4c7808c320230e5a9ec258a25ab5a6aacc056a4b5652333d5e85654d4d5864b963096687ac24fb0f96295a5e88766b0c94,
  0x14645a8b590a32a331c84a3c28e428ca9e7b16b90a129ea328b67c1c2c61a18a58b2c52d249aa63117e884a2264bf4cd19b35909292d45de52b2a9afd27230ca,
  0xc985908aca12568c35758f62c349ca4231612f532efd162bba1acd94812e60e06d29fca5110cd317074d1af199ec0c8c92d564485eab597a7fcd54d8098a10f2,
  0x333516a40511336134d0aeca582988f508697b0953cd70110988b17061eac353cb2a9b772eea6a238f0c352946192ad3d8b545a0c88dcd9f2d1355a484adf4d8,
  0xcf315014253110d618997e895554162a5c2bf4f5648ae98545932fd55582085284c386c258a554ae8b130e127ec359b290cf7e99a9f8669eac2b3d01909012e6,
  0x2d5fa
           ]) (by decide +kernel))
          )
          (br 173
           (chk 9 5 3 3 5 17 (p512 [
  0x544ea9532cd9487cac4cd0f941d3166847be67acb1624094a7eaac438b5c24fb5c8732a54a4745f21c65d3c65cc5fa53d9b292524f5fa559932d62865c75eb0f,
  0x7501444265ea9aa8286aab218387eb13214d5312532d2f44c5217e8c396c45f73f242aba72a683ed7b1d445f2305fa1f70d212c94742948758912649311264ed,
  0xc97aadac7c8b11466984c74aacd642cdab9590a32eebd7c89b55ccb669775c65b1d23a336f2405094da7a65a832111d80c66c7070cd8e91d156b530c7ad06424,
  0xb42b6cf4bf0bf10b3d62c75190f9c19ea4367b2d09732579aa8b1a0c8412ec190a324853d96d145064296ce4589f225ccb26d3526a7ccb5454e63a0b1aac2433,
  0x266b165a4052d25afd12d1b480c46523e63b3d31e4065a9eb3484d9edefb0bd7c866cf67294a320c55ac743359e629294458759222446125aa333d27b4f96864,
  0xa8092127b1d66ce466911679ea8082c49784b34f53f42af09669ea7e91ecf8e890c0633631fa5099619e9f18a67b350114662bf465c863a44535272889facf2b,
  0xe048ea42a9111aa864bf61224d01a0a5c4064219e4d4679a63b092128099e2ff47214989a91d645213dc247d4bb343f6323f48099b214c4da8e8fd62d1433de,
  0x5f926fd3223d6421eb214f4ea19efd121a0c3486a3309b3d7419c86a4dfa3d490d554d8
           ]) (by decide +kernel))
           (br 125
            (chk 9 5 2 2 4 15 (p512 [
  0x2a4f98af933e7b1d2d64fe4a8ed06de3f5595051d2127e93ec52229685aa1c3fd5adf0126a486928890111d80c8466bf6ca18a92993112434919b1d9eb3cff63,
  0x3b3d6791132c51b1496a2218f2d4e6ca5667ea795919a979eb3c12e63d554f6790f2b8cd4053125a9ea9ecf1f8c565e0f2e2ca4064b3d2c47e8cf1f35967e021,
  0x7ea5a8511d61c9c43a5c445624458232d2e7e95e7a0fd4863b494452d1373f096b363a9aa5c7c95a302f95dcc59691d2228ea6c9f7ed94849864f8cd4b945486,
  0x525118092721aaea92fd9483f4a50f33f076f0cb60529c2abaa4939495fa4058132e4e242fd3e52549e7f3d242938a0b34c998911608bd4b8c11dcae1dccb4b4,
  0x9fcc0c9c5761e90a7215caaa938760a4e49c43b07672035962ca4446ca445093f64a1fb1152652cf242888fd484f99492e253012629099a92bf59f3f093a3abd,
  0x1836110e4fa4c62982c9
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 19 (p512 [
  0x82f5326424a4ae93a5698301b38a6a6b292031d2df07669672cf5553c7a962b3ca55624248a0e88a4d6f65c9c3f539276b27c8575cccbc18acbf4f9b7c3ed78b,
  0xfe9b808cf424fd12184a3b010fa5a5414c6436512e25d164a501cbe1c3d54f3fe1a80a32a28cd2022029b66d55411ea971419492e33ccb5159b8790c1cb88aa9,
  0x1fa99495264e9770bbb06774997e528b947c241fc9596cd036ac4cd7eb261f6b292a68fd3d6ae24afd16255a2ca6b0cfe22d8fb787f26b21254b7a1c2770625c,
  0xaac182c5282f53261224d6f4d49090949adef54665288b2e4e444aea922c5214967e32eaf29141588bf19d9394a4a58e333d7e8b39fb0d0fd2accbc197ec5292,
  0xf586639ae0ec5111a288ea0e84b14c102bbe52660dcc53ac8935651d9091160d35486ce2f48488f41d8a4fa02f920e608a0c258af59e89a9097cb14b3a42f594,
  0x84f583b3433e02cbade1eb0966b04335ea33c9392b246685899e8ea0ecdab90133caac1d1d7acf42b24e4c13b95b014a4f58886b4443d65288b3c9edde121594,
  0x23290937a8a498264ca55221a4c95784ca47acd423b01509ea3e89ab0ecf6192e8b32ca4a023e9eaaacf59b2183851d5448d9c7c89930cb119f018484056535a,
  0xa566ca49298a495290a58e8fe67a4a8b66888b3c8099e9d202c1101509ea4a596cd0cd80b2642465250b1aca2d452ac628b166a025164a8ccf47f858b34f986a,
  0x90b349394aa6b14a09213fd257ea0e495f221290be4a58e9034b5273fc7fa828e9f3771f243c1d8b63116495ea848b141c
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 142
         (chk 9 4 2 2 4 17 (p512 [
  0xfbdc65a4a5ea533da9d1c64d4f30dee3f45e9394574f87a98771fa60de36326c598a9a6d725964a3f55a96b345e8fd56a540f14259311b1a2a334f19ccf51ecf,
  0x3e1e2270ee1dd32a323d87111e27c8f1162ff30ebf3907f599113c53e1e2f929587252ee98a2afdb18ad32cc5404929fa4051eb19975911130d2630c35e22bd4,
  0x625f36f1e260565bd8f9a4ce4bca025556553d77bdd167a28c33cf44f1457f93f830465194f4fc3c6ba72f71f2272f923e22c3ad8f120278962146c528450bc5,
  0xab19ebfc9f9c93d272cba230943e4b530a6a7259b25eefd0f131ccb3f62a3c48a939495e2c3192405864da7dee324ff19228cb37fe44f728a9ca92c3668f1161,
  0x478847d7cff51b36724c49e93d93be49ebc44f54a98b3478959405f24e6636392b0c7893d3e45a8c37bc548fb1a1e1e29f96866d8d5d4b49ea7d962b2f93c416,
  0x10ee3fb359647878a72cb93a4c90862a026723ec63dc932c49d2b48a915515e2bd202c92024ca9a6b95b3d162aca424572287856c5602c5b582b8f6afb14a2bc,
  0x599acb84e962f1404d78716560d3935c9c16311534ae139275e2cb93d6c17a54c553d7c9e230a324a99eb14f14045792e4fac6223343c68b3d929159cd8c6692,
  0x4a428b615348aa423bd7caf830cb18cfa40545d
         ]) (by decide +kernel))
         (br 125
          (br 103
           (chk 9 4 2 2 5 17 (p512 [
  0xa7a88b04ad223313f62a109c3a7e8722a950c93c50f110c95e9e2ff3dc9686e4567ecd92852e6a7927a953dc1e27e9ecc388d1d1513d3fd66508fd56a0e528f,
  0x26fd1fa56c5484a63251254548aa5d82f9a98c5335530b325ed613222830870fed7870c5888cd0fed74b1154b44dd2e02ad7f9ec7e8b92849ebe4fd5e9822f4b,
  0x927314d84cb14ad3058666c96d603eb12b430d6f88a921dc97a5c24cd1264a54f21c4b926b9202c3b5b1e514c3296adbe7062f1821e36b56e229fc98c512d2e7,
  0x1298ad944e9e2528c93c4995995b119289d3c4fd909254a47ea54ee5327e1f27e95a4ec44788b39e3113e6123f47ed2509a7ca4cd08ad2e527ccc4888bd0fd3b,
  0xc4f16c851fa7890b630bcae9b1e2909fa3f6629f12161a6215a8d30c7bbc652931e292a6229288acac91e2c59499b3519a3c4c915aaea2a54af49fd26523e4cd,
  0x16c2d8962fa0ca5a42424ee1dd0930e227f87f334ff60
           ]) (by decide +kernel))
           (br 163
            (chk 8 4 3 2 5 16 (p512 [
  0x145699767212cd9289f9ccb6c642409c3e62a3facec65af02b2cf4b1a229aaf7834c49cb0729c385a98b0109eb153578ca43159d536e2336723c65298c5696ff,
  0xa6939286ba62cb2125c97aa324a9cb0e52f91629882ba9cc550992d9cc2b36d6a98c2a73154248489f13c84b34f18a8cd59d822721214ca323c9eb305a9e8bd3,
  0xcd2629c8d391ec360c065a27a398f158c252d4045acb6c78c52f5af150bd1464dac61280a7231e9e9626bac711605658a8bd296b1c565ac31395167ab39595ee,
  0x98a032d494315e2c90a326d25849ae98a024e52564a4c22b455658a4d484a8559050ab53d5191f2d252a6992162ad275832578b0c2aa9ec453917aa6b5d4f182,
  0xaaa7a
            ]) (by decide +kernel))
            (chk 9 5 2 2 6 18 (p512 [
  0x9167789154059aff1225ed864e6ceacbe4619f27f9114c49f3362a424669e248bfd413f462922f99ee5e4a14b92ace50c244f58b592b30123c5293192be65353,
  0x90d555bb1e0f2e3e490a62cb434cd23c6689ca9af165c9c7888f88cfd26ff1fe32e9c982ff0c53e4315225aaf67aa5c447cc3c07b2f726c378a02f796864bc55,
  0x271714055f319394950124293b02c3a0d8c9090d4053db2955222b2d043049940622b29fec65550107f90a5d4d252a699b65c3dac4ba4ead88aa033d0b49f52d,
  0xb5f59535b1c97064a44b6c694a83150c935d8a0d63fab6c5788d794a62808bd165c1d8e5b1113d58a521930d336b73907f626d6a0c975619a8f1862f2724f69b,
  0x514d78a636129652ecaa2a7b6396c4427ac590a5a18ab12f7294b5e21af294c53517a4b622f1b099a3c5152ef2da6b2caf901aa9455a484b369a948b0cf5552a,
  0x8c449e952809159c915b0d2c8adee522569a58521988cb1e284d34b0cd64e4548aa4ebd5245862b2d1e235cc90c351bc58a868a96153d94a62808f95b48aa9b6,
  0x328490f214f82be52addac4e8a157a3c2f62a628a5a7b2d40e026b08abc65298894a2b6f486b681a4eef11057e7ac515f62bc6220a962c46c21f217c46d64547,
  0x52969477721e62a2a22a87264124a184ab329252106572128913fa2a9b3d6289d60c95e235c2515e588f2593044cc85317c83167a3dd3d13ac17899280c94789,
  0x10927a8f14247b0549115929159c94d56d15c0a929f16f22b6363d6592892acaaf526735f2
            ]) (by decide +kernel))
           )
          )
          (br 165
           (br 163
            (chk 9 7 4 4 6 18 (p512 [
  0xc4bf33d6a8b7f89b5143d97a4395e64bd4424b52bd8a485fa7abfd570721231586658ab3d44569ab0d7488aba464c10c1aebf62a8485ca2284c558a8f7fa0f03,
  0xac4f32c8a9eaaf0c64e487578af19d7e48419aaf52a8c57a2298a32bf075bbadb2d3dc2422a831cd0eb516a9aa2a265094b5157e9212bdea9b1ea6583dcb6122,
  0xcf9694d0c37ac550994ce45ad6a2f5314b5459283b925284773fcb6422fc5fc95ea07b294f996c25190d6809eab50b584c945a89b7a9e2424f5564bf5cc86221,
  0xa9a7c98b3118a8ccb56afd131262bd2e45c99e7cc8461a42f17a8a6a026796264c650966864bd48aaf45e9f2679312ad62b5425fa1f30919a84c043d9462d49e,
  0xe5f88c339def62428cc448aaf53e3149a98b2925a648c15894266896aaabf27cab62c851984915192f51217aa6509ae91119e55d34628c52ad967a943211699a,
  0xa1f2bd3245e9927c96a4b4bd66b06134d11280858c559688a1215d7cc541e256b167a2357f11908a6bd6621867cc555d4247cb0653612e6988ee4a54d22a5d1a,
  0x65a90921465ea4b4f55589b84ad47aa02454f578a623c52d22a78ae43cb24969e2bd2324665a514adad655dce2ac16191925a464f58ab06ba3046562a88cb56,
  0x1d4aaa62c14043391e4b433d2950b0cf6658b1aef3d4c5f219f2d80b14b5a7a658a3465157c92d80af494a32988f14f4bf4642bd9356a7b2161bd42aa45c
            ]) (by decide +kernel))
            (br 127
             (br 156
              (chk 7 3 2 2 6 14 (p512 [
  0x8ad424c32d69a8318678d96321f315115b3d341e37961d965a90b3c4459e1153faae7ed6c8ab3e123d49eaef5b242cfa7909444c14548484dab62acf28d8729,
  0x4042f6026493a8896290a635b54c41864d354f4448aa2280a6c5ad6c3d69a888bc9ea228
              ]) (by decide +kernel))
              (br 103
               (chk 8 3 2 2 4 15 (p512 [
  0x62f2428a8b12b4c92f61223c7b26d865a8cd26d152022fd9a64c244dd3cb58394f0e6a7acb552d5fa1facd3249745a0c8a86b5ac8b48456acb2d88a0e49ea763,
  0xea84d6d5613283bd53612d88a2b554a5faad0f61cc8b16588a525687b9f89e775597e1ed0e2aa575eb571ea9f8e6278f513cee13d0e7b4d82d60e4397c7a93d4,
  0xf556d012d715bd89bb288b5ac444da2a244c911c80ab77b848454feab5a8f946515a7c1c9aad6a9979315212435564bf454d4d849867a8c3426222fe0e13c771,
  0x4d52754cbd0f52f603191458ca629491964d344c992848
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 18 (p512 [
  0x90ab6ba023f5639aa0f4f3592113b2912986a12d725288c04425015ae23633f85a8ce7e884a22ab809576bcd484965446032917312efd2ae6abbac283d3eb7ab,
  0x3d3d6e2b1a0311b083166b012ae18a66d5d627c99dbb97749e9b090f54651580d3e0e0b12ae7a98cd48ad341dca5fb5b084d8e6a94ad661d6d45441e02b1a230,
  0x435199ab2c9396d5c61280af311ab91925280a23154c44ea5327064be64ec522a948cd608a2c561220319aebc69a0f9426e2cb1ea1ae80c551e1af1565d343c5,
  0x982456d6326122425d1cd8a991f261a0eb0d3cd7011019a91524ef13d49e9eb29129c99e379595862e32922af9849010b995b27486128ccd48ca1a262aab14d7,
  0x160a232d043788636598255ccb2bafeab2920e649e245521b59294d6121874d22a6191e4bc4516314773d48aa5a8f26a88ac21de9ac10c35de9a4d4b183c248a,
  0x150d595925a9f486aa4bcc652d88878a4f15a6cf4669eac28f13d4ae2c49923c8190922f0a54a1c84aacabb0dae264c321a7eac4f51e2c5648bd3d54d2123e4f,
  0x1651f284d3461aca7ab629a88d3d4cd968af11e4ba2c90a6caead18d30c9da6b5cb18cb1827f3f69a9f15a3c5033d5fa6a6ae41e329380d76b30cab62861b
               ]) (by decide +kernel))
              )
             )
             (chk 9 4 2 2 5 16 (p512 [
  0x4e98a12c924a2ccab9396a84ab43c56226b2726eca7cd542a642b8d8ed62b4c92725c9934d5642cca31ea8b25ad4479014f566849214057e4c5376bbbc460ecf,
  0x84d569b252b25ca4e9693153d2564c644b53d808cd3f5250ab7a92d50b06ab2124a5c61298949cb89b1923fd7892acac9404b5d1880d955958f0e3d53149c1ee,
  0xb2c44555012f6222ab0931b1194dac25b5d4a50980d4eae3e43d56a9295222af93d4adb896baac4427e225687ac46ab09a69632aa808f51eb3d55501a9896c04,
  0x5c45fbd41eca3628b52fdeb8d1592a51e5191532473554b5a7cf6bd0c54d6023dd35648f9324f11f309bbcb4619566484561280aca929edeaad88880ab240571,
  0x14f6e34d14d35d592bb2ea9c948a896a1c9f2adeeb9865e02788ce47e0cf71923255578a1c45a7ed611e404d783bb88b1ac3dc26b71193b0c564c92ae0284a6a,
  0x42519086c1def2724e3e43e5ef273f493bd56a3d50349e4a22b2715a94a7af53f613110f19387b5e884b2cfe9f13e316024790916
             ]) (by decide +kernel))
            )
           )
           (chk 8 5 3 2 3 15 (p512 [
  0xa64245464d32a796b2131265b26a7b065aac5fa849212c5e25343354d9b7ba382bac49f18a631eaab1ae1ecab283153f83ebf4f1a3dcc7a9fb532aea3d367aff,
  0x2e1232430d7264bd5090f647bc49c8c37aaac55b56cb1096590930caea9b85196d599cff73948fd444a087d7ec54b11194b56a505ea7894da7dcc456cf5322a4,
  0x7c9087b3dcfd559963f4f7405534fb243dc9b3c509a98c954c8f26cf15def6c309ad8d3fc18cb5358a498a6e0c7f22d9a2e4c1196bf2f6cd197217a94d2e3612,
  0x7eaac2d5fa4249b78a
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 159
        (br 135
         (chk 9 4 2 2 6 14 (p512 [
  0xc9152bed631d317dd7c506624a521a48559f729486d648493c1862d044457296c160e524fb5644c682ae8c97dd168e4c42f1f2ab414219ed8e2649b7aa1eb6f3,
  0x45a391d4c483c57363244c9929b2be53410932ecee638949ecbbc1d3c6392da3bec3ba8e7a864e52a4d1d0d28e2650d94c1d3619b29156c741e9f6b0c98389b9,
  0x43a6c23d0e3d917731f21fd5f83a7abb21ab1e5f3659c4a5315ae8b472aa98b1c324b956531262cda382bb0ccd3fbf5f65f547262c718eb5176579074c62a307,
  0x2948f592d168e9b1112bc7f34f29838532ee61a4b45a3aec49a8e15d0e3e5150fd5b525a2d1d361fc9898b47418ab252bb0f9989eb4729a2ed619f3b96307e5b,
  0x49ea07310d73f98e5385dcb53522b3d27ac5888cd53ca7dcc60d4e721155ec4496b051ef961bec5dd0e638abc1a8e4c4573e43350e41443b34f9948cd324f924,
  0x6fd3d41176bb9aa62ec5dd7c8f21ca782ca482cf47ea0259d57b18fd406d6ab173a98f51768354ed7470ad8c53257345888f718a51a4cbf2075915562cb5394d,
  0x2a69bc58f
         ]) (by decide +kernel))
         (br 121
          (br 125
           (chk 6 4 2 1 4 12 (p512 [
  0xaa7a7a2929ea254f5e85ccc54b17b013e4a12027c8f9a393d9a943731827ccb45c94349668535353d53c63a8aa5d244c97a2b70296ab256541a4c04a4ca58b15,
  0xacabd2916
           ]) (by decide +kernel))
           (br 173
            (chk 7 5 2 2 5 12 (p512 [
  0x198264c8490b071594d0430c9b1736d13b7d3360a24ebe1113d587298688ebd53526b674354228266a0b210997aca62b6b18262976a09a78e894bd496c062b4f,
  0x7cc451d0f594a23151f2ac8c38a8bea1b153e4c990862a6b014863a4746
            ]) (by decide +kernel))
            (br 189
             (chk 7 3 2 2 2 12 (p512 [
  0x23d50d0975dc04b3ad329908cd18663d7c4795641d2c44501478de43d8e2b8310ea795f4a6d6b9dbc0a6ff51421e96afc56d6968530a68b121b595f92d16c747,
  0x1214543fd458095f9ec954f2cab4866c75119e88ea3c978adac2d5fe57a5aa7921b9d2cb39428aca48694f80a5
             ]) (by decide +kernel))
             (br 165
              (chk 8 4 3 2 5 14 (p512 [
  0x2987551f2574b0d05297ad26224f53122a82b0c2bd9a7c96b7aad541909812037329a255872bd855da8f6b0cce5e8e4559ec70de4f4b0c058a4f50164aae4b27,
  0x4a4955515731c197715a7c1c33d4780a524f489404af7c997252cf7a896a92525f30129ea0bd58e504a4972ac95f612c2a4be56a33c4060ecba8f6120251eba8,
  0x491eb3119aa11497a95e3d542b51054359b250b57f95f879081eb6f80c960620acd4c5111eb4796863a2b2548444602a3bfc146f58a8bd92cc6822ac6f4f480a,
  0x9930d7a911586b329061bf59e8694745451dfb870a5446535d086ac255bf62b41cb83fa1e9e161609929753d0d41cc4b58c92bdae88c940a6d86c698c064a3fd,
  0x28f0115661c449ea1a0ed5643549b38a0
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 17 (p512 [
  0x8895d1e558ee5a52e6b22ab4d9c5c94930d257fc8577631053d501b48f98aa42223054f51527a48591b4a834d928f55a488d66622e628d16932eccfa7dae4f9b,
  0x5db251d406e6ab0978e8b655dac838184792e4153d1daec22a6f7c99282a9e20ac51d8a7b2ef93596f1acae4f5152825553dae93d2c692ff282a788f5adbc23a,
  0x3fbd46698a4b95eff57e2a5047aa0257bfcc6d7c64a4c4a6de49863a42f5a089b314cdafc56d62de9ea221fe2a4056792a6c41e5260864bd4cd80a0b731921d8,
  0x5058a905908c518b1129cc577272523e94798a1a43449afc97af9255250d4f482a0331b48a3bd4f9a083fa6a57c14618c12f682f58aa6c669119e89ec9541908,
  0xe2f4b4a949137be4495294f526a390151d3d11b2556101b4a2b3d1932529e92a0249682a10b58a86fa78cd92925455399eb1492a0e2c2a7c5521a0d9c2c6223d,
  0x10ae61b146199e3f28e829dd03418ad3e4c10b95295af525ca62d35d51cb098ec5115b0abb3d41c67d3ee6414a0aef154745155d286d24ca73252c29ea824c6e,
  0xc13162af518651d1582a02cd4594531c5327a2ed1641b0caf7cc1ca7942a095d4547c92588a0f692227ad058a0d2a0bd4f96090320e8abd441526f919f016691,
  0x4b73182832525f9011fc97359050f5a0a9e61d1449602b58a9672cf47454c12823b926f50ee49c06421ac3fee62bc98a4b1562c0556206b928e49a0660a02628,
  0x994b976ff23f22c3a2c808a3e1430e1b6194a4b690d792d7c324fd3d662929294452516af52fece1568735e9f4107725d763d4c92a4970aeab058972ac8b8ea,
  0xc524ac912ea3aec35c876197659d2e35c97
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 142
           (chk 8 4 2 1 5 15 (p512 [
  0x28287bc94fd27a8c9fab9405ea27b11202fd3463dee6c587bcf501b5976b978849ca76194af1405073f59a54c8ab35013dc336a605c2daf576808ab7be6d368f,
  0xfd665cc579fa4bb3f6b03fb5dfe67acccfaae598ecb9a6f367b16b949490a77bb25ea25ac924a62a624abf5563f4bb58c7a94e2333d5255e2eec76ba3c1c33e0,
  0x55936771fed71474a5564da9dfa33c5553d9aa4af1262fd88d5ca39259eada3fc7fbf69e54c495e262c46fe30c7f18a80d1ee62bc1dd5e4bbfd060c92c5ae93b,
  0x2227e9ad4a5f62a29d25598beab1862b8889fa6d3b92753a2c7a9e2263293153d528ff598bb67a024a4c918664956f11ee67bd5010bb67a7b395689b12931565,
  0x3fb5d271113595e3fb0c933163f6fa92925
           ]) (by decide +kernel))
           (br 129
            (br 131
             (chk 5 3 2 1 3 9 0xaf1532e52764aac4a6d60a75ddacae4392da38479475695951522c325b415e87bd4d92f1 (by decide +kernel))
             (br 171
              (chk 8 3 2 1 4 13 (p512 [
  0xb8ee67d56ff8ce6c2acc3b59364967233cc35d8c35389930c7fa6dae3c44959e31b6b60d538cc14bfab298c45ee0debb8086bbfd5333cf71fa9c9ef114051f8b,
  0xf0f1b3aa61e33db98d1ae6a9d7459d737fd061a0e6cf32e6bbfc4c65227a3bbfde280c464a51d594c4538cd2ae8f05186b9aa6399569296754e62cf32e11ebb6,
  0x76808ab30d17731fe2acff8cd3c2fa4a35d0db68d73fece27a7fc669e33d01b987f99ebb07d7fa5d06222f735d667b21ab68d7106ffb3888b0cff24a6baa6e68,
  0xff30c1ae59906b130e336d1867f87720d
              ]) (by decide +kernel))
              (br 191
               (chk 7 3 1 1 3 11 (p512 [
  0xd1af254558651ca3bc50193882dac98b3cb58a2dae7ac30c57ed4d1e232c933cc328e33d474153da2ab2f1186414fba2a7b7328e1f74578a0251d9b55d4cf711,
  0x29ab394ecf0debbc9c5dc92a72cfb591ea9867b055323c47bf68e23e7b19035e8e61937317ec5457a4a58e626b93
               ]) (by decide +kernel))
               (br 71
                (chk 8 4 2 2 4 14 (p512 [
  0xa99b151292ed3d60c14415faa29055da52304a1568f1252fd48b3e324a48715a62d14228a5174793893a43a443ed0e9e9052755aa59194a453b04c548bf622c3,
  0xe62a2ac4985cbf4c18abfc829ea55b3e3214982ca4f7112cf19e29ccf6098afd88a949c95a252fd4e4f56093d788fd33d0529c86a5a98ae62a35c9328e6baec7,
  0xa77eaac415110911b9ec5b6793614ef1404ff55a1c5d95a4d9f67e96362dfe2eccd0ec6b21c732a6ff678446027e9ac9b55a4c33dfa7a9565c9e21567fbf456a,
  0x29cb50fd9cae5018a8ff12792b34fd336731258292729dea7ed4e32494fb10152d8a3fdfb6588b3c888a28bb7f99e5ec44b9c65e21834119f9b1dc62a022bd1c,
  0xaf115465ea78aec82a6cb1a025ce722e5f62ecfb1feb53f736
                ]) (by decide +kernel))
                (chk 9 4 2 1 4 17 (p512 [
  0xd935679ff4fa58444fb0540428e86bf5fe19efd7a8c388880c44b3d968b2928b251059c99a20325cf8b324a94a22cf1aec319aa9a8effb4886a4b11a2c9ee67b,
  0x6be8dffaf1e25a5824e52535cb34f6321af318a88ab5c5d99e9ecc5ff4fb59312b2b68b0c64f54568e4b95e6b84395e41d1dffa30f5439867f931a39ef671ae7,
  0x26286a1c972529395f62c4467911b8c968a0977eb3c9351c10f2567857a3d1507670c1989ea5993186a8a30c8b1ef254d4558fba390731888d72ec4a68e0a329,
  0x68e4b9257b93117d66ab13d4c68e92894a7b271fc33e8e8759899494fd418c93d47f3f67216261d856d1f5aeff22215cab3fc59a8e4bb3c6ba8e80cc467c95fa,
  0xc83678f712e7b89ba3a4b05d3b364946782fb0ccf78c44f51254464e1f6771fd862cb3119efba387c446ba1fb474067a24ecf2bc871ae334f12bdf6c3b0dbc28,
  0xab0d251114590727b9892d8d4712c419254451727d191924e8cb05153f69ecf1195ce8e2ecc36b8832cc871fb4798a4a1868b10d55dcca6e2e4eff0371fdae61,
  0x24b38ca2aab1167d8b364c62de27ed4ca3d7d56325392b2f715b15232314f7456c292a7ba31afaf2e23c64e6b9fb7361c441ad1105ea76191925288d864e3d47,
  0xfb4e494a7224a94944a960821d82f74f63223298bf62ac3126608305eea3b
                ]) (by decide +kernel))
               )
              )
             )
            )
            (chk 9 5 2 2 4 17 (p512 [
  0x362ab58bb28cb2dae9a4366b2527a594c1ad965b5ce5fe27af90f154a9228cbd28b3d2c6bf52df3254d529414789395367aa59492d6b9a97257c95d82c668efb,
  0x61a394716b5559d29609558687aad60e176b59ed348396a46455c460294931a3d05ff2724a494cd5797a28d393044564a9c95df232505bb890aed290ad3e5013,
  0x8abc480a2a37c1435be60e59c549e21e2c326428a024c9e48748a3c456c2b396798a436b1ea202894c986a308f28d7256847b3d560c92ba0a8f5dad42eed7071,
  0x2c3b3c442bc8f2a7471bcc77c99a2cf115ccaf788f9414b3ae68f147889f2f122b530b4c46e6c76790151c7c9e387203671f267d3c3c4f9406e6c955c96d6324,
  0x5dcd8e58d833dd86594c6a3ca355d1ca39e2828a3a2b194d59e31c3260a455f28f0fc33df2a355d4e4a16786a32f9414a09054548cb3c90a32a0dcec228d312e,
  0x251d870797c9634385a602c93c68e20218e5adddea2e5f35d678a99e305176f92634761a3c7a96a28e67c055633d86a388878c454d2027a9f2789111193d4f62,
  0x3331a08f11e2ab202af901b0c450d4865a1e252a6211a559fd771518a7ad6c484bb8094a465654052d20262aad42162b2c557a7acd69eff12d82965464f54f5f,
  0x7af9192193112832d82d1c456235353c485563d567524a1534b28af3d67ab51e2909217a8f5c89127e8f53f5215acc6d6064c34f5ad9478c963a4c845da227aa,
  0x26c4064a90a
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 147
         (br 165
          (br 121
           (br 163
            (chk 8 5 3 3 5 13 (p512 [
  0x9274b1076cf05ec5511a293db4a3d7610923d12b2cf52525a949195867b9728a504998ce2c284c5496e6c5aed5e1727dd14a0d843ecc915ec5a298e50c956af9,
  0x28cb9eb094552d11ecb98b34969ea5957a146bd444c93d6c265c6798a44512c721266a5a5ea8e622745499e8a96262b1c6394745928bd4b44797ab0a8e7a2e52,
  0x5947b8cdccc2abb97242cbcf6ee4f49ec542ed5627b7365eee8b23256abaa122b25a0bd420b154248acb602294c5252c129ad717180a13159e8516c290c55099,
  0x243314b4849f67b27a5553db8a43650fb6593d5a9211d51292ac60ac9135849fe908c92f62262c39c252522284af4f65cd554953d65eca2529694e98d544a52d,
  0x115415112f4cf22b254c4315162f662608cf4c65a
            ]) (by decide +kernel))
            (br 83
             (chk 7 4 2 2 5 13 (p512 [
  0xd9568cb268a172b0c246459d55ad41f59b888c54cc5456a2aa6ca682f510a535291ae4a97655a4a90a2a5aa348a89e5c901b092194d05ea4044159262aed5f3d,
  0x7ab441e6a98a529d2222ad3133e4a5ac58ca5652029aa4aaf82b24326faaea9a6254d484aea424055d60d966a2e48d31453572629acbb8bbc05724558aab2025,
  0x1254451514f9aa4a82d74514a38890a5
             ]) (by decide +kernel))
             (br 103
              (chk 8 3 2 2 4 14 (p512 [
  0xea132910e4f901669927a9114252945b16e63e4f5404a6acb6121329cb935585452e6cdca69f2d17a7a8cd3d5fe425199485abd4bd0fa294b55c925629ae9b3d,
  0xa884a9e92c05150cd47aed5a18a4aa84ad292a7a4365262116a12f69f155c8c2cc5735248ad3e533516135b0aa4a6a3fcbb84a4a3e484a2b350a17ca135919aa,
  0x2d4d0ad80915b2882c65314969a1f31141eb2187119484e95ab54944656a92d35297ad147a898b04b553eba3fcc35e9252bb110cd8391309b29074c47c98f4f8,
  0x5d444731297a8fcaca52aed5c7aab217af54954220a7aca55962a0c829eaabe
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 17 (p512 [
  0xf78380d84829ea7c88ad9d8555967486c34d0f50ce58b0a6b84a33299e8c53d4ab96acd0cd3d4669ea9d8a84a5eb09629ac8295929b615aaaebb1f294c465b97,
  0x8b828568df615f5eabb8091908cdae2a589acc9948172bbbe98f012228aca4448c718e44b065dc5682a6909324cd94bd662213493077321283a02b93064146b9,
  0x8ca224662af917a66896d851953e2a528c59ea7d6abb1126098aa7961a49494959a1966b30ebb29e40a22a4b15ea2f443bd4cd19b250d212a66a3d6a614cd929,
  0x9404fa509ecf96684acd5411ccab295eaaf142425054059a9f908a48af4124a66a3435aee1fcf449549c3a0aaca6a5253568435416128ca231521288a0a9ed34,
  0x49ecb45c55d8289762e5258c46ae41482a4ab10aec33d462dea64aac669427c8f54453a3e5114145cbd54a1724ebd556142cd589014f5929725218c5f20e7710,
  0xc898c251194a445c8fa62a0a9292a2334153d25649411527d5ed15ea04ab3505a0a9b154641f282b0a51404658a57ae7e124a632915167a2e4a2a62c90c994bd,
  0x6a92a22c53344660a7c99a96ca5224642558a8cc045e8a4b14c18aa0e31622f904fc05961e47d57b3444602a6c968a4a42f62a60d05352c22a52d305564d5414,
  0x62c1c19b413c8ab2be52b2e2eae101a0bd52d12db0aaf3d13f2512d4d5569291e1dcad23e7a1ec8f8ac1f3e572b2949250e2889f240573154a6821f3159a8bd2,
  0x1eaa2aaccd22cc33b9352327c9df1e1f22e4c52d5eaab439012c494c558f4f131628b9a33154f5f2564a4a630941d9a2d34158d095758b7a92925b1918b3d162,
  0xff1214f4ee3151eab282478ff50a5c5a8dec7162404deb2880c951923244a4a3344ef924ab1c79415244398a8bbbe2c80a526293d4d4ffc787efb186
              ]) (by decide +kernel))
             )
            )
           )
           (br 127
            (br 163
             (chk 8 4 2 2 5 15 (p512 [
  0x64242c35da2de58bad8bbcb6aa16b05425112d6f51ea9a98af998d34486c2a694dc3ac61d519b9977adcf45c585828cd3c5855762a3c4c92128aaba7cb069afb,
  0x119a8cb4468b5d426b611990a12c126a3d4bfae8f533d155ec44609875ce8a5ed86ab0116a3d4f95e955969192e32d2d65aa127caf6ae3c4f9b0cc44852950b1,
  0x15519a8ad74c32aac1b4641911618cf304b1454cd182f95ad14ae95a55d11b9d047c8aed56af2d0f58899a659563348fb08c34d41eb
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 17 (p512 [
  0x71114cbd4a2a5a838a14148566909649ea7b1ea9483dbd4c94b622ab568f53c5053048aa32c38a355d3584ad65c68b071ea55d2964a0e41cc42ed7a7acf69acf,
  0xa850a224471b1910188d54ae91213aaec4507314f6d620a895946297b1126b0726ab50c588aac4f66a94866c2461cb56b4f6ca2ad3520d6b5507acd623635190,
  0x7aa1329a6d6ca98bdae894cb6129a8f5908b9414bd18a5eb0c64c2478aba849154d4f53c90e8f0bd80e4e222d23364243cd5538395d19262aab2d18a66cd5535,
  0x20b291ea94a64aba02ae95a869551f35da29013e662c30f99ac24c685d956f957509414bd9aad6222e290b1478915849564560f3d10d62a23311ea8299345192,
  0x30116a4ba1253490b3f091ccc6bb14d203092d576ab83e0c989054c50d4244153221b3184b2eae0cb4061261c850d306558bb1e30118a78d5613079a8c11eb35,
  0x291a7cc1c5f559016197e3785fc053eb52924c5615cc98a937194acaa6ac60f594a025faec64ae21f3614c6028ae8c8a898a6b014544794777aea138b8882f61,
  0xd662c2aee8acf484862cf4b892162982ab2c47ab26824849eb14b13047c99b099ac1ca2ac62e283d152db0aaa504cd3e6524552142466a42cb2b67b4d19a5e82,
  0xf53e44ba625dd7394a2b05478bf0aa5e88c29a8373283875ded711232505ea66a42869f218c9f41488d048298a56b0c889f28ca6446586b5af603571ea669414,
  0x13119a80a4521233451012bd3245a125f85e956
             ]) (by decide +kernel))
            )
            (br 163
             (chk 9 4 2 2 6 17 (p512 [
  0x6abd53662f524a57a6a56c5056abd7a98a58cc73165a494aed6d5b0188854a5b1121412d82c953d44a32f10c3246230125a5848d5964a11e7b66e2294bd59eab,
  0xa96a909594b490b2eae5943c95b094644c613971e3739292d32d3d49465a4af125a65a4a46bd69a4c5252a52d1154853592bc422ca7a2a825348aa9abd3264a1,
  0x4251e1e492a7b15a2be48ca9a4262248511abc15764f50522a84a5a7888f50a0a9ac95f69f17a4c5410c9459f7450cd3253353262f1222908c9445e32582b2c8,
  0xa4a84ab622212bd32428e2a90a12c109950521426ae584a9c652192c148a92d62880a6a4cb153a22af94049d514f15ec444664aa2a42232f140622ad3d888911,
  0x1be65a82905446624466ac79290141461a131126a31cb382c944b60a4b5354a5eabb56b3c80a7a454b1a2acf9290922b2d82864d8464d8af12c28cc1496c0452,
  0xb632bb8888acf47a8c115d88a2a8f7cd144f58a4151190905c2bc482a2208a5ce2af9a2905445e29d15996b1a9892d82d4c4f54d33498b049578cd41eca37c85,
  0xf5a2a7a9494e848bd82c647c98e50a5321ab94515b29eba94bd47c96b2d06d7a8a9454b55e9295165b010aae2eee6198b7c8bf9acc4b1a2a132f59a8aeae2f54,
  0x5dc257b251353de4a2ec629325869a2f2a13157b2517a92a6b317c8bd25ac522a4b58a568c5649ec3150e51561b8a528b80c447c8f59ea624b60a30c82914f90,
  0x42478965b09579ed346492d8aa122d4c54269a4b45151e51932fb2c25856ba294663c54
             ]) (by decide +kernel))
             (br 79
              (chk 7 5 3 3 4 14 (p512 [
  0xda62c32bc989354c5535591657b260230ca34347b9424797e635154d53167dadf22cc4d6d6cf56c7b8a0bdccf4d6d6adaac67a3226acfb5a2de3111015160acb,
  0x712a8f202298cec110d2869b7728c92896c953d8a8a34566acf1013068ca42cf07b80d4eae2f52d0a746603532be4b052628690919c7ba98cf2f44d6d641aeea,
  0x3146
              ]) (by decide +kernel))
              (br 103
               (chk 9 3 2 2 5 17 (p512 [
  0xd4f188a0b5515382a22559e2202ab3c44ebe6ca59def2512180a2a274cd7ca534f9a931404ab9eaf11ea78be4495eab0957212c97cd3419280a1521abca67b6b,
  0x4d4c808f558507020deb11aea0e4450756c06323d6aaa79013245760264c4555928acc1484ca5150c95c55d7a9f22f57980c4662444c917aaeaaf014542ca80b,
  0x73c3ddc8385ea3325574a2c55811e6022332541c83a124bb24f666c83c056345556534a2d5d764953124a3dd0998acaa2bd48cacb5722b2d828c942571535159,
  0x52d4a5050b2a2dea5ee2ca49eb7388d7414f5b62f36414a4c4507aa929252ab5686b80c26ae415112929ab0b7d1655ad14a68f55d6bab28c6d955da4e2caaac7,
  0x9191927ac449a9196495aa71e27cb0c888e65a911485762fab5485924452956c24a2ae24266251d769a4151129aacad4b2a9a5d919b9b0c325558c80f6b9a2bd,
  0x34d20a3dd654f496c472e9aa9ed590553d11c7d8c29cf94266a6759362ca315aa71f2829e2c317a7895596a6294c24829357a9862327add5f2515292f5475d88,
  0x35ae96a5ebd5764944e98af913ab11eab9a929a9354e88cacc8b96d959229cc31932d080d5eb64064b355655b11105669257a8aed5d8f6491127b8f26a98d5ee,
  0x4944960f012024560e1e2f52f64a40496c1d25acc1433ac3d1582628ada62c12f4c54b66a2f6b22f4173
               ]) (by decide +kernel))
               (chk 8 5 2 2 4 14 (p512 [
  0xe6020d6a7b39ee1921ae038310655a9c5cc6bcbbdd0f6b19250aaa2b576454d64d50d177551167bc66e63dca7b390542486ad5452ba96a0b57116a3addde22c3,
  0x4284be6ae19abd2bc11ebb5e9ee284a0a629aa64454f28f2bbe42ad15233055d94f5392848a027c9ac7ca0a4c529abaec53b2e55bdc7ca524c4c131caf29c7c9,
  0x220877aa1ac9262a0c1483a6af90f1326224d5f291b49191194c60aa7a28258c67cb243e511479ae5693cbb5abdc35e2a2f61a9ea0a29c64c65014848099a96a,
  0xb135c3d60241d290839ac1f92d0f1155e0aa728aab95765e223e4b3c064a1297c9014560a8f1daec4b6
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (br 173
           (chk 7 3 2 2 5 14 (p512 [
  0xcd325629318a9f82869325e3616584f58a5a93e2d582f932496ab42cd9a829497cc748e8aec1593191827fa0a53d493e63a80882b3466b2632b109f7cc3e7347,
  0x2c920b294d67a27a82b34c528a6498af118a98b069a27acd12982b2446505b2b02ad21aa6b0672ff0cd1dcb561a12878cd7fa0a4c464bc4475157f8cd3248e8,
  0x525454147c905476cac09812255a60ce4789054068a94a62334c52
           ]) (by decide +kernel))
           (br 169
            (chk 8 5 2 2 4 18 (p512 [
  0x2334f74044959a6b619313249330e8e3dc58a2282b2d3e3dd0523282a12c10c9809ea4e4c982c959ebb1679ca8a304c933576584b0c15312ae888bba4dce8eff,
  0x72aa4d5458390d6097313153e1286b044795b25828c1494f115acd9ec60a4a8f11e494f751d494b73635c74b3939a3886ce549cd9490ef172955b3c1ad298299,
  0x593070fc9620b31cde2c1dd0e4452e18b1d3d60e294c11f91f737baac88ae6444f72028f1ed5665a7c96853deaab828b5bc5571974953d4a14f968cb66c16634,
  0xc94bd4355919218b0758c76022ce60a0ef13d42b85740488a442bd152e16ac9131a78eb054390547b2c262b0acecb3060a196c92f6225241de0a88df56711d4c,
  0x43972578956684f23caf629ac65895415e232d1d7a8a4bc4cb425620d648
            ]) (by decide +kernel))
            (br 125
             (br 163
              (chk 9 5 3 3 4 17 (p512 [
  0x8b02a2b0b3d2feaaac29ed245a67ac29312df2dc4931584849f287cf43e67a82a1f97ba8829f33d2c331a6d8c2cb31314f94f62a8793d2028cb2d65aedaeeef3,
  0xfc405058a86bc54b11ae3bbe54628cc33250e3357627b188f2ec177052c4b9adf3d7c93566af44050f66b2c94a6287a32848cd9aa86d620abd3248496182d54b,
  0x5ebe53517b492125ecf45159a5e8cd969454a67a82d6445501a4a1e52585ac9255c60a4148f3fe7b65d78828bd32e024670b6125a466736f14960a2a5298658b,
  0x4a1b2dae72ff10e1868723d9a17a5706c5c93a4097aa331df21464398e49be458c154a1866b836a3609252c45057a565459e8d796be4204a12c5f2a5036c1138,
  0x1589921f264ad4b9d157ab305fc54bb7ca0a18f15a0ad63e5192f68ac122b319284f62aa331c78b2cc11257c9e23c55d5c5964953150dae9a30c30d62a332c2c,
  0x282ae2322cd324f12e33db584599b012eca0b036bb1941232d8a8a84a92cd3c42f5355c5464793d5c6ca454b1314f1b1973596d6f918a424f1314cb528c53e4a,
  0xa892b3501648a113d5e9e2628c76b89eaf4a1529736356531cf622b45285672509ed36cb397c939494f908ab2ec2bd196a514565a4a649ee0b6b2aa4051da4a3,
  0x618b5143454f976a58ac9416a63c24335864f8a778a8c6693ec17c8ac9e2b0a45673916f9298e9c89abe5398e91547882996c90b592a7278be53f6310378ad28,
  0x19a64a3b053c48ca0a8494531eb2213613c4c7b28f94158718f59c286398ac696aa2b0c
              ]) (by decide +kernel))
              (chk 8 5 3 3 4 19 (p512 [
  0x38ee9d19a7c93e3e41fb98cd65898a8a4a49d9ad97262e681162809f29d10eb92fdacb0880a8c87c1ade24c3f21ed66b09e93a952c53e4751513eaf80aede74f,
  0x4b0a0a80adef327c534f9575fe23a65c85e286d9482c0c7f9862b381b794e81b2fa39edac4f99a53726bbbdc829055ccf99c8c92fe529f2b913e52a2b4505f4,
  0x4d109669f22e4af23cc091e6b12caef3c182136162bcd4e8722a2c49e9838318247996bb7f94e5bde69f26a3fcaed9503a0878a323c57192a62b0d062a2d34d5,
  0x492ab59a30cbd7cd047f8f9a098a82a6b4d8a8d720248962ff274c51318089d1dc82abd76c92c2f99ebcc5053d16a28315629830179a9c798ff3cd8a18af38a9,
  0x1152821e27c88f1acbba6abb3d4b42c5153597682a0341928a0dbcc92ed963e53529b3d9cbfc9a91d4d6923e531a09591f280cd53115a20282a2
              ]) (by decide +kernel))
             )
             (br 121
              (br 167
               (chk 9 5 2 2 5 19 (p512 [
  0x79562749fb7e6ec6405152028aa74ab06b55b166f0f9455834fe9c53a2a8495f470de23b014553e274ab0fd5e5f41cab83f1155c97cd62753e3784749b3ed6bb,
  0x5959f2eab0b14a5154059619d060a6ab5381f94e618f563a2c18a5b7aaacd68714e9f2724a67a0c784d5ece2738b31f0acfb5e6c4f8b14d541c5a8e405070de6,
  0x509697ac542c5925c8d67cc6422aa727dea5367dac087c7ae49f31d260ed1510ecb087417262f98eb7b2e6b26aa75599e18e9305b1dc7ab1cd6c58acc1d4e615,
  0x9861f8f530d0e6b202a730b470514c758a4caf4388b4053da3b2c42452a2ab97a9053d547648c960808d264553242b14c17caae523e4518de438c741c24334f9,
  0xaa72a77c8f53250e4faac8c97240c80cd585559013e4ab4fdbc406e3459e8671dd0f232af1ea589863d4aacd599c993d21aac9a96540e128ca2c9abe68e31c63,
  0x99c91910766c7535a282adeab98bae2d7d116f533455be70a1ae4393e9329ecf411ea4156f6587c93e80d9d1d41557450a2b160298b3b358a8475ea648934548,
  0xa710fa389ac049f27a5351d22b6131d278f22a7a98e43cb0c572747b1b16cb30a2ada721e127c99a6082f4cda0c26623051
               ]) (by decide +kernel))
               (br 163
                (chk 9 5 3 3 5 18 (p512 [
  0x51eb0108355d461732143d96cd98863a4af561d735050f19f197c87c8fa7733c6729c0fb3122ceecb0ee2b8de3d484b351e55925539ac2ac433b941abe0d778b,
  0x4af520a7a8992962acd43b2c2c51592a322ab652c464c659e416ee08c94a4af51ea1ea5ed558301558ab4543054d82a2b191eaa2a9a82c95962caa09714d5930,
  0xabb6bbba3f463d58f27a8cddc1dc60a9a52d84c77ae5c669ea3d4cdbb83054d296c26393d94bd72e10eff6b3595d5ac6282f5cd771ee0ac913a22c9ea9b93b5a,
  0x501596bb77bfdac8a9ae6388abd501a0a4a23c639af15b59770776294233905404cd47d8c414cd4051e3bdaf2e31d6b0ee6b86731ed6930735cc4e3d9014c4a2,
  0x65319e3791533d774794e0dc22ca7339522d5f24953d62d872e6b5d8530cd479266d2f2af30a4c64a508d6ab20c7a99a4f4932bd76415562429ee070a414cd3e,
  0x7bb9573d5031eab28cd69c894e652639af261931155c9e9ac485eab2862cf4bd22ca160846bd54b73558679f28f142771163d6e6cb8b0cf52511e67e8c7fe5f0,
  0x9d06112a723ca6106cd28ab0a2b3db9893214b29317cbd43d663151199cc947c8f540d06b9cf453cb9550f566cc47ab0b3d15a6167b7309307ef5358a6b9a079,
  0x5dccf19ebb85c6788c644ff359254f6e7632aa509553d5254f58a1266723c874c8953148f31c405627ca
                ]) (by decide +kernel))
                (chk 9 5 2 2 5 16 (p512 [
  0x5df36b9e9351975c9ff3d29b3926a3d67a9cb2e5319a2e6ca5e59b5aeae25ad5bfd61a49494d531a691d5345354984ab261abab92b4ab8ff23cd76b9eaed9f63,
  0x6f5dbe4575351414d6ab210754c97ab293ec17a94d55c90962ff5bcaed84242b93fe829abd45563a5c6830166882abc9aa0ef524a84a6a90b2d9226b4d2df655,
  0x8a9091ff157a89313a4baf60242484cd5594042d6134112e52c74809624052116a4eb2ec22d4b127573155db3455d4e55d4a6351d43ede5654d212a0ae490d85,
  0x6122ad8a342416025f44f90d0484cd5722ecbd13f3541582196b94e531a6bd4425629a892d0498cd602126cb2ec278bb46d3460cd5eac911e5c8b95896116cb5,
  0xa5750f2d6a3485ea3d4bd176b0ad6b97c8a3254bd2325dbe5821722e569b0880ad4f948577491eb2566d042e4f966a0251cd42ad46b4a93318a835e929c97d4d,
  0xca0a58b058a669114b535ab9052a48ca06acacf071f325109b3d54ae95541d59becc6822ea66b56659634156483a5b1d10f35a485aa1ecd28c83949b49462c55,
  0xfe65956414cd649eb5d1721eacad55672d34d2134166c84619f21aef9aea07191ea809f31d2d2829093e505558c9534cb2d32194941b7cd67b6b17a9a9112cea,
  0x90c1cc111920ac180ce45360f35196838a730d1150462c760345aa98d2ec5ec05291fe80a829490125355a2bd43d652b2a8b3520e7a941a2b36623fd7d126cb1,
  0x2428cbd4cd2834913e41c83d1539243355dc042aa6b98b9bb4cf47c8bba2a7235e523e541535390cfb2a8294bd6ce1ea
                ]) (by decide +kernel))
               )
              )
              (chk 9 6 3 3 4 18 (p512 [
  0xc4af2c4779edac2ed1f730ff1fe465827543d733b8b1d355e1737bc14ff4051eab1218e88b3c5fe9f20a4445a9d4a155a523c4166cd8ca9298ac4f57fa1d9747,
  0x558cec1a794f415191e3111e2638ff4456641b06ff4db58cf1266390e45a0ca493920d824c622bb1e28884e222cf1f888b3c76abcd85d91e19eaa11705989193,
  0x17b3182b25093c44f9fe9e8a7bd59e17aaec152960a028893d44663392ca88835bd5112b6aa51555b98829e2c19ed5c94aaa2ab054a511988cd3d67a20c1eab3,
  0x26256a8b4d186a0a9a788a0c1662869559cca45154132eeeb4dcd6319e58d1db588f19aa51774d17731658b917265bc6733dabbfc585eab1931888f723a7b95d,
  0x73db989ca22abb06bb111aaa7a1e33dd1a0f6bb1883b16aba0b7326a3c67a4f6721ed654f55b6ba7b3ca4ae65a5412ff4d0aba4b0a212bba6b2c3c69b399e945,
  0x6d54ab2ec8095a5db0478c15259e9112ca92a630524294ab3971193d60a3d6524055b67125359673d9c82eeef454e49ca1a9a8ae987454e6ef2925233525b4b0,
  0x2d3c8384b1ae479ede2424f14159b5727a809014760e41c8b2ec4f82e9f73105b59732ecb9c16af770f5415354466246480901aaa63114968a5a5190c52f6ca8,
  0x13a228ebc43794a9aa8282b3437932182f18
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 169
          (chk 7 4 2 2 3 12 (p512 [
  0xd41736ab047b0dfa82ace3f69ebb19a7c8439262756c8ea7c2fcc74d90e136c93e5264753e4564a7b13e3fb58ad92d60bf422ac366c749e92a668bd49be51efb,
  0x27c88a0c4e63a94a224460e9b11d8391
          ]) (by decide +kernel))
          (br 125
           (chk 9 5 3 3 4 15 (p512 [
  0x4dacc0a8a31c876199a5bd15b1af72d28a45591b5cc6ee454c933463a6a94be50924a669f2b13d8f9196a4d3c88c240bba7b05fa7ccc46297698a8a66cb6b6f3,
  0xe4539493f9063351f6b192182f9335463351f6314e7303b1ddfa19a77498c3335074f29292a5a3f59224d9a2fc7f2d909514cd25a1c4e4f5151fb452aa3f69e8,
  0x771f298a1c7cd3c7c8ee3e69e17a64c450f45ada4c668a71dd3625af94387ec94b7cb463cc6c64d461c94b1d2494a2b310cd4c5fa87b58671fc8f25a29e8aacb,
  0x8bb4d52927b397c87c89c669ee3b7323b0347b0ca4aaa80880a7b4542592094a4aa56491562bf63a2e4a2a6b1128a94a92a7ce45f8bb92d964e5354a5476b7c8,
  0x8539fc88a1c29cc521dfa26a98c452925298ce5f2172c513acd8e89c18a8788ddd4608717be51d17e7c98e43e9ca29113f98e0bcb64190e81dacf64458b25a64,
  0x528f6730aac753188a02564bf102cb18aa3305f3451254251d7b8f95f8871fc8333
           ]) (by decide +kernel))
           (chk 9 5 3 2 6 15 (p512 [
  0x2a7ee606e83cc45a98e94abc27c960ef05198f3b3ddc8c890c15155593f4f1e63f48b24ece4f90e830c394a728288ccd5eb73b585d536648c35258ab14f60303,
  0x6198b31b38cba7b1c4c652b7879a82abcc7465369f0511964905306629ebd6f620e909824d70eb51593f6334f18e539ea4e5453d56f44576c30c388890c1511a,
  0x197391fb9963a52a2d3e635b0c5478c51924f60a7a9058a92d20a7ed3f06243314b6cf450f53165a22b0598dbd9631468cc588cc4b3ad2446b28e8d1b0e0f290,
  0xa8a5255d466534fc58c7121a2956335195894562c245ad8e22b81a2d048a849aacbb1eb21a283763a9c7ea125397e1094c94acd32536334c921ed25dccba2ca4,
  0x59ec242c67a53d647ca0ebc8265f2bb415092ad8b4f948c1524f5212a492d7aaac84a92a79ea7b638316132918a4b5ea4b59b450c59697294d244565a94c6462,
  0xaa328fa288f314b9334b1b7925232464c1a4315316623f4f592d1483a6a8cdbed6496f7632323d5099e890c254153ca0b165a13657a9ccd19a59c2c91ecd304c,
  0x52a29f2cd6492124c60c54c57a8cb1eb151eb250857e9eb6929b212ee55b162e5973963cc4588ab19a92ac5150b1294fabf24a8ca5b83131908fd92d9c928b98,
  0xfd3d64a495299c929464659f28cc5539b7905b4d3ca48bd8a8c2a254f2fd8a2aec54e5217c9213e4415361329b53d96a4ca455d328a90990ae59a28a94c14416,
  0x3e59a82ca466a53490a2986b7bd66a949fb191ea9087ab34c58a96f4a69b251962cf358c8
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
  (br 153
    (br 139
     (br 141
      sub_7
      sub_8
     )
     (br 127
      sub_9
      sub_10
     )
    )
    (br 145
     (br 141
      sub_11
      sub_12
     )
     (br 139
      sub_13
      sub_14
     )
    )
   )

end OMA.W315_119_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 :=
  OMA.W315_119_H4_R1_H3.closed_to_goal
    OMA.W315_119_H4_R1_H3.init_r_bits
    OMA.W315_119_H4_R1_H3.init_b_bits
    OMA.W315_119_H4_R1_H3.main_closed
