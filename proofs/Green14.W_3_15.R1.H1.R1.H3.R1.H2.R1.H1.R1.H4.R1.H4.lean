import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H4`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H4_R1_H4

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 119 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 105)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hb104_hyp hb105_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr119 | hr217
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb104 | hb105
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb104; subst hb104; exact hb104_hyp
    · dsimp only at hb105; subst hb105; exact hb105_hyp

private def rootR : Nat := 0x2000000000000000000000000800000000000000000000000000000
private def rootB : Nat := 0x7ff700000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 119 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 105 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem a_sub_0 : ClosedState 218 (0x2000000000000000002008000800000000020000000000000000000, 0x2000007ff700000200000000000000000000) :=
  (br 136
   (chk 7 4 2 1 4 13 (p512 [
  0xc7a89dbd4ad0fe53c14f70b565a831f14d7aa7a32ca95ac54658c9c4b47257882da062b53b64bc4bd406523c4cb5ec5b1e32940d1e0c95aabc973dc789ed56b1,
  0x7d0b2a663c056a2f552414f53c47aa0b1f60a24619053c45ab369d94efe206f12f50b20455ad56e206c127f5f21cb73da9c14e7aaad7a60a160ce94dfc7b61bd,
  0x47d0b3e4f53c42f48f85a3e416522d5e27f1e26384ab1d7a1fc78a0aacc
   ]) (by decide +kernel))
   (br 146
    (chk 9 4 2 2 5 17 (p512 [
  0x8956b513160aba66c34609ea3052a3c53386a442de168f92b4cde280a75921967b2a70b1e29ca665390554e16c945c6497aab5789915678a1acb10b19a3d52b1,
  0xa4ab23dee525298f9291eac32ad4e3d4a72dccb8b8a730e3a14f9494f54e028ea2a7ab34ab858813c4ad1fc8f0f61b8f53f9053c4f23c48fbd9753bb0429d2b7,
  0x78af642ca77f101819ed3253416d92958c985a1acd1294343764a2e1eac342e0ac10e682a16b55b87ab245aaf556a702d4ad52586f13360a3d616f709fbd5494,
  0x59333272a490578bd5829d0de0df0561864ca461bc480a1653bf95f21c19d2a47ebe43b250b3d90b4a4949e23242a5829497ac3c999ca0864b0de27b5686f30c,
  0x41ec8f6698e5a8cb52c05920f6c914b65c7c2b4a564ccde2202c9454f12d54230c3cab3017a8c93d4f15488fb242530b31d1f64c043f986f113d47c40d0e66bc,
  0x22f5ea324bd54c0494905649863245a92a5e966c315e599867b16685a1c324f15a95e2f491608f699809298a9291412f47b4c91f0121715529fc829664e53129,
  0x2d4f5043b1c952bc969e59
    ]) (by decide +kernel))
    (chk 8 4 2 2 4 15 (p512 [
  0xa4cbc74f578b2596404f9454ab20a3d51d8fbc4998b53e4c3788f155a2e9d2fa52c64b0cab7899aa720a23b3d525e28aac496839c04ad7a8789eb3d8ed4d6f39,
  0x5331d7a558c764be4649f24ea66f5166cd09d23e94aacb3648f547586f12a67888bc16764f63ab1568b131c639f24e95958b343f9337c9056190555bc480bd44,
  0x61903a5ab655a9c0b15ac351d64a2f332bde2b705ec55057c9414ec45e0282b34c9948f927aadc052ba99052168f275ea101619628bc14a0b35e24f4829424ed,
  0x1eb01a998f0b0794849ea3f05869312adea4b59a6386196d4b16a4ca0a3d8df5b0f558a3b3378b2c16685b360223e82a0290b261a47d56304ada5acd948c9264,
  0x47c47cf6c923ca9b2a998f54cd1e4c50d4549ea7f0511f333def623e56c307bbc553bfacc
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_1 : ClosedState 218 (0x2000000000000000002008000800000000000000000000000000000, 0x2000007ff700000220000000000000000000) :=
  (br 85
   (chk 9 5 2 2 5 15 (p512 [
  0xab241f5e29092296a0a42d3b62f262bcf55ec45253d8629ea5495cb19629929c870ada153f2ba0a5e96210556ec6433d50eb505ab160a85c948292e92ab51ef7,
  0x9541622b50f13b95d0ef8b8887b65c942567aa02c9298e65ca663e2a6242a5d3e86730e68307b80b1cf985abc928579f84c95d4b7033d4fd49a991185878a7a7,
  0xe231499163014a448602b531d924f4997c9113148b9325b98d131627ca9e23cb18b90c12e43202b76482558a80a14a997ab188ad4c7ad8cb5dcc712e4060a2c4,
  0xbc4789ea7b1e28fa18c9192645e26390c2d4debb95259a730b296a096a2d52b1f65878b2c8731c8f23a23ac97890e7919263cb45050f3f10e32e3e47aa622971,
  0x2b726423f43789013c56e324f14cad4e69d064adce632cbf8a19f93a73c19250b665b1c4e8f19ea96738f8c50f30128695b1e16a913d415e25258e7a8c93d48f,
  0x742cee47ccb14f11216809019f878c9501d3b24f61e29abe47cc555b42d2d0f296c0686c723e1f96e658ee1ec80c7ca76484855a7b4043bb2d8e192ca9eac519,
  0x11f111266a70b202648f5406ea3255b47e5a3267e47de343132404f2192f1317019f8f5122c996adc7892d9ca4a1f31f4185
   ]) (by decide +kernel))
   (br 91
    (chk 8 5 3 2 4 14 (p512 [
  0xb65acc277031e253d72c5aa74b33941272a59115ce52a7404b61f22070b3e85792b35960ae81d2d1f245861124e51d1b616cd47c64b0ce62750319a85c955e7b,
  0x2e4340c8b9e21e27ccf6668196d0b30d1e2167cb3482aea668cd2d97757bc457a4b0d41b2ca588b9bc8187ac14de41d2d4e54c5393a732ef0313a8186e162250,
  0x274c93d5031ea1f32960c2cb510b6096b2b0a69490699bc43e5e229a1699a062d886a4a94a
    ]) (by decide +kernel))
    (chk 9 5 2 2 5 17 (p512 [
  0x83d50360bc4404a14a5036098ec953856b1cf51cd0354e3f4b08f08fd5a2ac147cfe638c92f6a191e81b0440de2c753cac56a4a5e88fc154e2b4f1a1bdd867b,
  0x3262c791423ba1a42d1f3e932b192abc4a99a3253205e85a653a264fe970de5041bb24ae2c481a64fe18f6756e168f65837a867f11e59859e2d43057478cf976,
  0x292070b1835b1e27ad2e9e53d532a7013d4264c178d2e4a1fd5f0fa5b02f4e5f264a9e3fd2c648b1444c93fa17250f92b9298587aac4f9336821e23fc150b3e5,
  0x3e5062d4c952ea70b10b4e5ea7c8a5d7c876490d34e16e869ca1ac91eb0ba08a096d03216c5aa621673a1abcc7888f52f46098e8a96294a1a3047f78d055a0ed,
  0xa60d0d720de6794831cc1a18bd4a4cef93d50e6592e4a55b19a808f952d734332d660f5a6a0a6f28618f2544431e5a60d0ece0c792d2d11bbb0d1e0bd66d3d4b,
  0x5284588cc5354a3e5735098c970f9182bd2d8f52c52e2965b53accde8990e39d6c3e45725d1f1fcde65c58b0460a9c81abe3b0c15391f1dd0ccb61cac2b8de15,
  0x4a3d45092d0361ccc63095274ae40c96219fd1e5785b18e82a3f39534a54bb2c2725cd4d58b04de438ad2f517a187c93958d66a18f915d1e6f65cec7ca1a5990,
  0xc5cccc71ea5e81994d1356a9c5e94f2f4f51e27aa9eb38f153966ad61d0d0323c3c4ce6190510669316751f22c4c329ef94a8f92c5426f3fa2e0ce2f5f24c9
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_2 : ClosedState 218 (0x2000000000000000002200000800000000020000000000000000000, 0x80007ff700002000000000000000000000) :=
  (br 136
   (chk 6 4 2 1 4 9 (p512 [
  0x5a497cb4c1c0ca9b1c4b8959ea5216f65608b727ca73dd6af11ee64cb79ea9229cf19f9552ab6354ef22dcb5284f18bbd44dd3f25ca16083d546c133de315
   ]) (by decide +kernel))
   (br 138
    (chk 7 5 3 2 4 16 (p512 [
  0xd3dd1a3fc9119a57b043790ea927e7f8cd8cac460a952e266b194892a66bd1e646562cd26f1724b2950bd45b92f28c51d2c528e69f146164814e8854ab3d82f1,
  0x312d99cbc5495b65e934f07da457a5ec9150b3c28caf5894a5cc67266af5e99f1713f8ca029782a4a39fa5ef33fc799ff1958a3a0fec13dd4a46445c9140e02b,
  0x68d3365d7
    ]) (by decide +kernel))
    (br 123
     (chk 4 9 4 0 0 5 0x1254be02cd14b8c8b556e6f0b (by decide +kernel))
     (br 99
      (chk 5 3 2 1 4 8 0x1371824c8acd4ccd2069d928cd4bc8f2663a42c4b53e5ac9 (by decide +kernel))
      (br 134
       (chk 8 4 2 1 4 16 (p512 [
  0x610acd5988507f28d8266a944ba5a95276a780b3c5ba4a968c14b60632444a63492a53f2172d2829d89bdc541a4ccc25eb699a169166969117b4aea97cc5eabd,
  0xcd3f8c8c190bd413260c0ccb5a897528b716c694a8b332c659f6b156ca79e89bb2e6610ecb1ec609963d8ff034ebc44a94a6694e32c975896e534b729ca92c54,
  0x90cdd3b03137819461e642d3d1711ea3192538de2166e1fc397713a85cdc7dd3d5e40c35a6615d5ef39f8af214a532d2ecd16a1833d4dc8bccd9219a5a66f0b3,
  0x4b4cb14e971ccaf16e43aa618254e1c39cfd371fc974a8973054a3052d484
       ]) (by decide +kernel))
       (chk 9 5 3 2 5 22 (p512 [
  0xc4a54b89d29542c12ca5abc5ea11ac797b4f4bcbaa6f252669bbd59a12528602cd678caaf6fb2cc5994a99c945baa64bd37859374fe6625e9bc2d2948bd59319,
  0x4f818b367b25e20c93cd3dbaa5a2de424b6665254619eb74ce6e19cb7979532bd522cc5bbcccf29e7e25caa8c94ac84a34ec059b1d19642caeac457a7e5649da,
  0x6067b0b9bafe2b2799750795a99ac93c64a96c069e0fea760c5dd3b92ca44953d808bba9f014a72ef31ea9ebfe7f030909622d67ec980a7a2dc4be0256d667d9,
  0x541a7cb59a0af92a6ac94b439b3de2fb12d4bd7a2b7374bc57a66977aa422ea25d964295f4f26665cbc63e9f252672d16a999739ba52f566c2ca5864a76b9c04,
  0x59acf27e9793327e28e9658a42f54960267a522d47a96a5319c52cb549582a3162ad98267acde2ff2ca0ce2d52e30552bd14f9994eaf17a51a9433e6e9fc9453,
  0x90972bd3f53de665cce7a139276b62b6b532eadb3e7333eaf28e9ef3968a3147330d629f3332d5e51ac4489469d9294ecd25e22f5b59bc4928a345c9729c51c9,
  0x5e6e9795d4ce7e25ca128d4af327e4deba4dd2f988a7af65a2ce4ac90d65784694690bce6e979333267e16ab32ba9c8a50d6c6ac4915a9414bbcc799172ce42c,
  0x2bc5087f2
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_3 : ClosedState 218 (0x2000000000000000002200000800000000000000000000000000000, 0x80007ff700002020000000000000000000) :=
  (br 81
   (br 91
    (chk 8 5 2 2 4 14 (p512 [
  0x55aa325092914242d3c508ce2665b014450378b3c12af35a87913260ad4a7a358a40d2d1173588b9959e314cf265175894f45d4f117891111a3c6233d455eb0d,
  0x451d788a161d3f22210e694a49931b15ea0ce6151a5abd49fc0d9aa72922925ad3d374fc1ae5aff6694f1123b81f8dc67969ade333125214a740d9a215030cac,
  0xceb516a25246c0537668bc6698b5de220c578a03119ba5e8b8f51ea4bc57a5e8bd6de31113fc5bff062d458e2a94809ec52d69e97bee22f1cb9ac8194f19c8ac,
  0xf10
    ]) (by decide +kernel))
    (chk 9 6 3 3 4 16 (p512 [
  0x34c87898275296a1e0c97aa6534f316cb1a7ccd3e52d534cc335323174b94929588cd8ed3c4299658843b1460a3a5acb45a8b166a146698aa1a78859fc059eff,
  0x3dd2c7ac85827f0cd9690a29e97cb4668ee8778897a42c1234b57accd4a1eab13cc295e27a983011ea668f13d54a29c789ed63291ead58972d4cd3c54a3d5633,
  0xc472e162c5296534f78b3c54d4f406921e74f54dea252f14fd033f85b0a67f538f118a788817aa9c305e27f3d94b4fc6094f4a5e266e5c2b4a9202b92d5e210e,
  0x35b4544cec74d52553222a9a9e1a466032f22e226c6284cd21a80d6e9a22b1116a669330d4067a524f744687371596288525b034454a4f45099696d343aada81,
  0xca62c54d5549f842ac4b35393d3e81d96643cfd315ac0c8ecb44648f58a8440e4a96ca59a27ac514e8eb1ec18a760d4352f0eb52921134986a23172ba8a8b4ab,
  0x1445191e4c119a974f8a53348d3146099ab5206a116a5098a9cc4532f514e4552d24606454a92d4a7398b50cca11d49fa630316af73292560d614b5210ca97bd,
  0xbcca284ee19477439330a9aa91e7d91a651dd3e1e49521c7f0ca8d529033053918281a4f2d4cb1494981284acad5034359a6089098243ad4614b8b53154a3352,
  0x8923a9991ea140c99abc8e8af4751a1f52e9f15b358af216662152ea510d12c7b4
    ]) (by decide +kernel))
   )
   (br 89
    (chk 9 4 2 2 5 18 (p512 [
  0xeccd86a3a335428914f1964b1c336825397a3c59e29cad19e6b0a7265927b4f91d3346496a53549192b52c521aebd65e1738eb25250a5678b56694292bc66ef7,
  0xbd3260278b06b622f5b29ccf27c304a1316ff45d115ea3af5222aca96f10af669e2a58a92540c5e9374bd0acd14b27d7a53d4af585ad4428a1589e625c8716a1,
  0xb04ff978085967692b04cd097af486ad297a42c96090a33cbd66c042026b67982f1538338ba4f95e3fd9657517224f542c046794e32c46b2499cb8993354af10,
  0x538991bc8718230532668de53bd616972063fd0a8c932888854443f8ce8727e7a30439a06c93c490bfc32de227a92cfd2f438f11fd034fb3c398f52828ebc464,
  0xc92a2285cf4cd19266a3466992a17a866d6c66a9de2af13d324f10f19ba5f412524c8c978d3eb633426562f10bd132f17f9934fcb8cd19abd3cc202c17f9e663,
  0xc4c1928f52b46b8bb2445d9eb93f921304789e6135824bc649e35d2ef25bd8cd90bd497a7eb4c5421681bd501649723d59b0d53aa479845e42cd0d2a56490142,
  0x3369322f62a85bd4f150b040e701668cf14e3ec843f94e8a87f7fae4c1789190b133dfef117a60bd5429d1013359e65c7a99cd619e163c47aa42a0a024e456b,
  0xa7788413d452a447350c847fa4e14f01a093716e4b7b1224453909e3f9593cc2c4f9275387f929214cc05923d4ac99a29c929fe7a2b652c93fde2465152223f9,
  0x29c7891a85284ad0a18099c3e9921f4a733c0c509927893e16e4a33e2f9f22e56d0133c429ea
    ]) (by decide +kernel))
    (chk 8 5 2 2 4 17 (p512 [
  0x1242455274bd822544a58a5ad3c4c96a7dcdc2d8a623d6a5ccbde2cf25ec194f4050d7892f60d41182f50f2f14f8bd31480bd454de229cbc3c9eb3743b252ecb,
  0x2788f19b8fb939fe630635a90d9ba1618dfe8f3f90b63831847a958242c9f13f037a98356de2c911127de227ccda7a2eb757897a070119a1d5ea9f25e27deb1,
  0x2552d4f19b5b57bd4858de789ea7fa6e9393747b2e4382dd1ef1278cd19a6340c789ac4dde26682b8d6b53d62e8f338cf28416de25090c326aa7a9e253085456,
  0x49c60a5a928976698ac70ca25d9a9f0fe9da9653ab62c53d182a73369eaf182a790124e97a76972854e929
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_4 : ClosedState 218 (0x2000000000000000202000000800000000000000000000000000000, 0x20a0007ff700000000000000000000000000) :=
  (br 97
   (chk 8 4 2 2 5 15 (p512 [
  0xeb24f929a2752d9292223c8728c67c54ff45d820752c9822790e9d4fd175a8b530672f13f87cc551d0f943a3c29de2a3096c04a778cbcbd6385ec7451c0dee9b,
  0xb1627c90d45c370f932ccf150c145dfe86a3ab57884e93c3721a80adc7a99c2853f3c4c97abfc589128095a2dc65aa480a75931d1622d63abd8190314a5aa1a4,
  0x8719c3149e33bd5170f5808b578c744a4c578be54632464a73011923d546a911d478f24345fa691d9c8608f296d9e4af11827887896b018ec54434c578be4fec,
  0xb71063de5e5b8869f2f15188f23eff1ea8196722af960ce43251e51c944e52578adc3c5472f11f979f2f735d2c4e99e1e2b51ea8099c6b438c524ef13d53e252,
  0x2d425b2f518fe9cbc429ab6a8cc997a72f723a7c982
   ]) (by decide +kernel))
   (br 101
    (chk 9 5 2 2 4 20 (p512 [
  0x7d8b0d0c1438ad3153f157c88f20c309064d96ac95bbc425d9a18a8f25c87265066086f464b198237bc46695a4de3aa7847d8266a1c6f52c546091e4daf5f2c7,
  0x5449e8ea5c651e1f6435212769ab13c88ab16522d492a7c4a84ac34ad3c8605630d2d4ad4d883479fc264f24791d40e9a1267219f0d19e7597a5d9207d6086f2,
  0xae6b221c3f92e43c3452ae4585253faf6c62945ea4b2915292cde9ec18abe4869828a935474c14b93612aa9c35031b8b92da2d5064d9470d04dd24fb589ea8ec,
  0x8b95d314cf137435829cc651d26e9f64bd4466028b894a6e8c9f68f27cb913e479f67f139548f34e53e5854a971728698b2f15e96a8c137c5d9d2e21c8f98a3f,
  0x96a2c6322d48351c4f4d8cd49d3e3344da42b5304fe33466ca5214648cb055e3350d4dd2919a8a8cd43a752e4645188ca3c3ec35532a686a8d83036788d304a3,
  0x9938869726f21c9f14b2113f274b90d496520fe60d8416a3c996c23bc0c5262a81c9d8af312e494a12c53e17a86a5d0e4845a97a8717a9f4d844abca95bb2466,
  0x3796b61c3a1a28ea940c9b1f681a752123b0d2e55e51c4397a4fd84fe1f69d15eb
    ]) (by decide +kernel))
    (br 81
     (chk 8 4 2 2 5 16 (p512 [
  0x7e025ba0c51c1fbd5e66b1ea9b81d2c5b93e8091d978b943446be47cca43edf23e5727aa723e4fb2853a94b0458b1c7a82bece9ba5f013e59a3358f217999f5b,
  0x85528c5ac5ea16e9494b157cbcd1733d9a4bcc71fe66be51733de29b1ea7c92d358aface7cc548a8994b96a6b6698e30ea7b3c6094f47cff5892919cff7893e2,
  0x6292d97a72f9788798d6af3c4534f98a9e23ccf98ecb59a81adc2494259c33b4f8b284bdbfe062c70d4a45bbecc73ddf24552f20643a5e40e420fc875b8bdc0c,
  0x772952f25a23b2d284af66932454c533460cb49698a877cbcc4349aa7f1525ef10858ad254a00f1558bfc455825c897d3dfe4b5e69f25a3fd594f52d7c8a6c54,
  0x5096c
     ]) (by decide +kernel))
     (chk 9 5 2 2 4 20 (p512 [
  0xf316f911e5aa1a43642cd0c17897afb3dcc797879a730116221a94bcd9b1528e9da7e2354d4b51d25a4353727583256488094ba6a5a8fa429ca3ac978c0d6e9b,
  0xf556bc67259d0d1fe6799b1511f3d562f30a9073c5abebdb344657a64a6e94bd5e6789293c53d7fc0c19a8c99294a1b033e5e6af2027c9fec719ef79297916d1,
  0xac281c866e242bfabc324977ad9c86ced4f21a8a9f35b94b35e632427df2fb1fe9487f8c92f67623716f5819010a93ed3a94c559af319231df266ab47a8c7334,
  0xd9b03f578e64ee2deb03089294972bc579ea8ebe62a15f1d2c49abe503325310af8aa07214e8b532453d415a57a504b181a422f4b18ec04578a54bbe61a1427a,
  0x611e94a1b157cabd6efb1fe7891e21acf3fdf60fe4914aa117a1fcf525e1a94be49097a9696757cbd5346148fb3afe4ea3f613fc869fea3a7e405195e91964ce,
  0x7bfcac98af353853ad4cd314538ce5652d40c67a6a72c114286a5b2f67832642f31e63c67660a068f10e97638605210febe4fbcd5e1e25b0cecf1374a48f0d8d,
  0x7cb7a796c5796e52d1d6293f57ca7a7ca77a8af2dc58a3b2112ef53e447603276698f3b0f1398fe8192f2648f7c8997f84b5f30d798c1494f10ce93a5e4bbe49,
  0xa788d5054780c0c7f91e6290d7ca7cb70f9305293fd0d8aa067a8aaa1a7fa
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_5 : ClosedState 218 (0x200000000000000000a000000800000000000000000000000000000, 0x2002080007ff700000000000000000000000000) :=
  (br 85
   (chk 8 5 2 2 5 14 (p512 [
  0x4542ad11da4cee72f7286889354158a32d6a4043ce8e869f280b24a388895df2c590879a22c51975b1e26197b478a89dc449d45490bcc79a222753f8ed0d4ec7,
  0x972659e7ca3ca650427d86c53d423424bd475629e2b551857478952f5a4a6e8f9d8a714e61d6c444f53e5af20a89a22619ed4162a8c4c97957511ad9f6324bd2,
  0x963150533cb55194e9705898a435194e1eaa74b8c3324a712253ce4cb14e974eab4548af62d1318d6a27d4e2d443a084bd04a730cbd3d88c93fb0dfc8e8ea968,
  0x8ac446798a3d532298f67309f1dd86a087cabe227d8588f6a0e144d33e7244447a2f053e47ca029518aa55c8af445835056aa313f67a9ea085ab3d5b18aa090d,
  0x4351ca7c1482a5217d634b47cd6d2962905
   ]) (by decide +kernel))
   (br 97
    (chk 9 5 2 2 5 16 (p512 [
  0xac86a62cb82d349689ac0531828b164cbc8b82d8f67f29e0b43788415464fb2c658cb27ca129e0aad62898a328a90556cbc828f12dd0dee1e35b3dc9f28df34b,
  0x83153f8b5222978a0ad44fa745a9824dc0915465031731d444bcb2b0519ea14790509f1b60a88c54f24549ab1652f151b2c828c69e433e0a8aa3c32e8f82a8c1,
  0x1fcf90b296ae5465e9110b259bc5827b8a8f123a90ce480d0c788ee20294bc65a5e9ed8f5b067478789ad3e13e59c04478864f98d2a4b53a92d24bc4c10ea5a9,
  0x8ee599f32d1f31118229d3547546a13d84154660c051314e20a88bc65e1114e52253b14b5305466b0ee608c159839cbd4e2ce6e7b7b860d0c314c1445e27c9ac,
  0xd8a5a8f18e92d454a1292a73de864b49cc769aa325a649194042853f477bcbc9c98250a3a2e4c59692f4e47cafa8ec448299e09197a72a3629832d3590d1dc51,
  0xb11374a60a9eb25013e42762a4556a5ed0c788ce5e850bc5034787b9f25323d3ead1033d
    ]) (by decide +kernel))
    (br 99
     (chk 7 4 2 2 3 12 (p512 [
  0x394cec112c12b497d3cf75b131a3858d1c433d8a3c545891e4b9ec7d8bd20a52a9e5ed1de6cd809e2cb0334c6fba3832a946295b18a60d1c975887ea710cf6a3,
  0x16728e5b28e29d21398f922af350c7b60a0c598b5a38de4644ba334153c64a9c8a8fe5392d978f1a1accf74b053accf63ede620af3628a1accf352c539f77
     ]) (by decide +kernel))
     (chk 9 5 2 2 4 17 (p512 [
  0x11f24e8991ad720fe6ecd7992f11565a7c7a882ad519265e24bcf15992d89b3c7a905265131ea82933290d6b966bcc4c8b628278a64f61328bb34f14fbe696a3,
  0xbd5053c5624066ac18ab2ccd678a12943c480cbf169b897d1d4a7b2723fa2a9f2861e4f7304af4447ab063b9332f1437da94f621a8abeca1c5d3f5b7c853abca,
  0x60a7c574b53ce8eadabc5aa2279a0a3ccfb2d59a2c6b527de2978ab2c509037d9133ee5e196992d4fb4f90d454f18b91318a5a89e488445234f2d6062d48b88c,
  0x92116cb527b4b649e7471f6a7d6d5e31419abd324c13c6027f2423e8c94047aa456a4f55223288a45e2cf13e27d9267d6d2e33c67ad4304f35a9057da3c669f6,
  0x27b0cf13d6a4ce1cb9e8cfb02bad59ea38b519e5a95cfe3d8cf4cacc444f3a7a6e335a33ecd62a4b69f8183c6c248a64798d6fb0a1649e624533212d48b85f3d,
  0x166ef7105445f315ae8bd2fef107b8896d6319b4ba789da23433062f5b079a64b516ab30bd4ca7e0a2447b10c20b4f52d9eb32964c9f69f78866c04f1504a098,
  0x5e27cb54bb347b9e622682b0494ab4f7430c1334aed4d3a16c7b5c8cd86cbc66982f159d2cb9a762d8f74bd157a86b5fd432873b5a90d414ad20aa9a0219d724,
  0x8bdfc8ba8211d5aa82f34460250653a70ad6ad9a8894f43598c54f5ef3b1ea7c8915ca5244d0527457ca441532a787f4f9ed9a17294be42945b1ee5228e5b12d,
  0xa2e79b055e831055898a40d2d9ca863257f3d57b26e4c9f6a0b342b93e5789f1ad47669ede6575474a45484ea3b2480a827ca0acd060bd54e78901a099a44563,
  0x484cd1e21b4a1325054b464c0cbd609e62849109fc16063e542334b55eb04f3538324f6a1
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_6 : ClosedState 218 (0x2000000000000000002000000800000000000000000000000000000, 0x2082080007ff700000000000000000000000000) :=
  (br 159
   (br 85
    (chk 8 4 2 1 4 15 (p512 [
  0x14997897b251253c58a56bec8887c992ad4e9eefe33c6792d415925e98a18af192ad4f91632198a7c8bd1115a5e27c90e4aa9478fb49492b3c9b925bdbe546f7,
  0x6a3b158e44425e2250a9caf1f2cf83f5ac7ccfa1882ad44f54b2b89d224565015aabb3da3882ad63ec912ab95bbc43255a1928a98b111f278c958e5752e5043,
  0x1f494a77cb148890579a867c853c550162c848f8cf1f221ab14759e8f2be539ee2208092347649f28f0c564a428aa5212526562aca5b05a38538fc455e60ca73,
  0xa71524e4a9329
    ]) (by decide +kernel))
    (br 81
     (chk 8 5 2 2 4 14 (p512 [
  0xa9b15e16285284af80901638314cd3d90ea710e7f0873fa944446b1fd82c38a8c3818c710a88dcc669f242a9457d2960b0c82c0e8efb19e27642285f27d972f7,
  0x915a7c8492925948aab05252ceaace4c515262ca5ea18b0d0f594aa6cf80c0c35a7a8094933cf34462a143153cdf2494a7b3cb716e92a53032424e91ef33e59,
  0xa519557e2679be50529e59c047a9418f95e1cc3f3db347c8b33d91f52986c7186638f55b549a
     ]) (by decide +kernel))
     (br 97
      (chk 8 6 3 3 6 14 (p512 [
  0xc482da566b7a58c12d57f2223d8b53264a96bc4c57dc0c20aa70a792a2b294bc58d1de230433d6a4ea3b3d223471255a92d51d82f523e28eb57a952b7819f32b,
  0x416efe3d93d4565e5a559524bf9f6525934be2a25f7b9ec451d5abc492ac662efe1dd7f5ebe536f71692dc8f7a9052a5e28f860ad44b582c5936f116953a3e3,
  0xa4a1c7c6393a18a5a97fb1a2711222c9789590b664bc563538ad0bd608a12c49ca9cf61eb195265e5dc5ea93692d6870544c33977a1be6962d49d13982a429bb,
  0x14b4848891e44452a0ac1538fba38a72225c97a7b0462194e3fa3c398ff437cc543e4f1538f1a194717a4aa9ce63c49d45478a9d47a5c
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x8b0e3d8b516af15044bd4eff7b125324cfd1d2ca5a8e8fadd36041b3d47b3925afc0c15a7ab3d4f81a42a09634bdfc6793253a8215d472becd2a6d2b731e76b3,
  0x786b3052925286bd62a5064217a9095d7b98e7ba1831d5d8285b67bdd211e69797815f0544d927b7887aa0a8323e416d27b5b8579ec928b72f40c7f99e455e67,
  0x9eb254e18a66ad462a6a8299ab16789b88d19e73829e2cd24a23d6219cd1a3d0e88c0cf94dbdc6691e495054840c7538fef9324cf2bcb6fb3dd07132824a6cea,
  0xa5c9da3e908fe242cd4561a20a9dc0ca3c5652af79a6c3f8a50f6a7c989d1927fa9c7f4183ee8e5b16da39053ed5e4b9ec58df6a0c85e6c707b648c525e88a6a,
  0xc22b0566891789ec3fd823fcfe14216de2c12f59e0e67b1e2cf53a5cbbb26af7d9254e4506529bbd51120268e8f3b0857da822d4fb16a86a52cd8a8c91f53b81,
  0x9e2b519c7b1fc538ce3d8fe67d7f0aeb79485794b48adc7b8fc94ae98b52e3e4ee8f3964892ca4304b55893b809e2c988829ed2c12f478aa446c553d7f866a3,
  0xd2a1823d4358bc62213260bc65e18a78b048698b1125e7b3fd4e79a5c2dabeaf7da0c29e323067219c1fc8794a7b254e5624e4a6c7c335629c89ead5e2a75b8a,
  0x14f4960b2b14a30525489f71522a7dc84cb95e3fa422ba7f932cf4b8284a95b95f039d8f1414b499c2d9ec3c51e334
      ]) (by decide +kernel))
     )
    )
   )
   (br 123
    (br 81
     (chk 8 5 2 2 4 16 (p512 [
  0x1a836362858e7a491d5415a9411f6a0b143aad64228e9891378b155f3e65a41482a2620a7710f13619973c5f63e51d3ee82c59c85a99e455f21de02c53d64aab,
  0x96cbd254e63af161bec9292f604a51fc77888f53e45348778a0263892bc478ab73d828ad415f257cf994b0c7a8f145521829117ca943c5ea50b3d829b2825046,
  0x7f1cc8733e3f94e592549cad2bd94b371dd863e49f07a9e6725b4f58ab0c8ac4d827b0ca3b8a192d40ec2651dc92913629674dd292654a26e43c556a132a52d4,
  0x889f23a8be933114e572455821e311404c1468454a797a72c51ea7cb060a5b47acb4352f13d4be3ac556ac32cc5aa0a41511969139c9113d47323f378aa7cbd8
     ]) (by decide +kernel))
     (br 77
      (chk 9 4 2 2 4 15 (p512 [
  0x6ad6228f0ad9296a3e51e7d9392d29cdcd932825a9419cacd213ee6e305e22f490a7216d7b37105b494129aa0c554b5abc58619a2857af92ccb1a228eb0d8f2f,
  0xbb8df6751df2bd17ac720659d4752d62cd28e4de1655b3e4a1f6b10c6c2ccd2ae4a5abd455bc42358255be55a26492c54fb40d2d31c3d62a7da06c115678a069,
  0x506feb35889ba9b7b0b1bc529afdfcc78ae316f1296f92731daf821b04bd58e6f936199c7d99e40d15858b140d0b506727c8274a57cc2cfb26ea38b52449d828,
  0x8735ed4bac8789ea4292ea53eb043ee0a7cb355a7b2222849708d9294e7dd7c818fbc9afe40d3a870c73d98c306066f5e8a5b04bd44464e6e4dcb54ec2c5ed5b,
  0xc73352d5e9e229c81a97253ec80a96b126e57de2c32965ed4b61a76f90af7c9593d4fb0b60861bc4f9063943154b7262167da5b9339a06bd8882458ef9242a5,
  0x186f125a2acf37b4a47ca5347
      ]) (by decide +kernel))
      (br 85
       (chk 7 5 2 2 5 12 (p512 [
  0x23c4b93eca70f14142c4cf7a926ce3aad62a2d5a31599eced5319278d1e5a4b42bdf214d8a858c567d2c1e5154b56abdd1c7c93962cde4a1bc4b622b54dd5a8f,
  0x32929f6af0f2bd97b489051f278c54a4c858e3ecf14be4e225753b1e3250f9326b2294fb9320a3e4f162a4a7aa74326ba29d3a7d97a97569ec62a3a8297a4152,
  0xc0c4453672fb2cea6a823ee73530f27d9211f6929cd324b492a755b4711f1
       ]) (by decide +kernel))
       (chk 9 5 3 2 4 17 (p512 [
  0x826499b372bb53cf9ec5ca6e334f9399eb0b16a16b052f5193d5927c8f52e44158e5c9e582092be4f6c754d5b4b59cbc8aa064159e2d4a1a5de214e57c15928f,
  0x62bed0b90a9c638d6859013c4f5538914f8c93d43da168714978a7d82233054543da2af156d2d86242c1264265f27ae7c82a428a9eb630269089d334c73c94a1,
  0x152b68ae5d0b13a638c9315f6859e435982858da3ec60ae4ad42e421427a9e3810836095a792d89cc2d533c4869f27a7aa1610b1ed42be9e6720d7054545c9e2,
  0xaa73dd7c80a0a2f4b54fd9c5e8f923f0531a5aa2b3d0f2f56095f10557da4c70c72266697b253d93e5a96d0b56ace97431823266e788a916e72968fb1e27ac85,
  0x515afb1ef0e20a9bbed0bcf8829057dd7c80e1d0b538fb44c3d55a3f4fb0c4e98e5fd4e26ec3cfaccb6218f93d482a26ad12cb0aee7a9053249f29d5a2b4c120,
  0x59282b0c96314c94143ca7cd5a9c649323359f2599e837d8a75fc57e7c608ad445927cc2c604c78f94ec33ecf695866b048530e41582b10fb568f6416be8f8f,
  0x9fa3ac62629cb049c932cd82a0df619e60a16b313961d7d1f05b8f91f5e756242c1bd91319f9c90ec1619eeb77f10e7a967948c920c7aa8e8729d86193213d43,
  0xfb4dd0b05ed7d8288a16a70c531d5a60892d7d777d95f182c58e663882b05934b539ec9f61e4c3e5931ed53a38526735f22a4947ba3a1c64b2e4b6269f2720f6,
  0x4e4b182a16c11f229b7ba39eaa999f33f4d2b6b6b324a3058b539213568a98289ce6b6c308ca223eb260a788ce678
       ]) (by decide +kernel))
      )
     )
    )
    (br 87
     (br 165
      (chk 9 5 3 2 6 18 (p512 [
  0x96b53d51e52c351327a32529928b5494b7a68911ee7305a386496b251f33920b438f91323f0523eb5324649f22d60a85c84224654ac79ad495c958a5ec558eab,
  0x418e6b54db24f38189916a35c151328d173cc588b532de68bbd49cac2788a14cbe642b729a486b692a9e485668fc2c9ea2a1465ac9543a785ab2d133e539ad81,
  0x8abcc599e63cd4f0544e872118ba38f6ad827ad44c96b0d4659620b17504ada26a3465252d4226f93d5464db045aa828b936f18a83368e9b1ec8f8da5a8f5414,
  0xa6466c5d3e5855b29c80a1a4054f670cb66c5c45e027c87b414f9588f90f7054c85992c539ed4b470a95898252bd5e64e47b101414b566bcc27e2ea0be5460f5,
  0x2404f992a82b1092d1ca714f0524a53c6497798b34daf4f6334315e625df28cc34608ad3cd03b49465aae42cccb92a9af14fc54a695d2834d4e5324e4415629c,
  0x7356435327f09164c7c314f52cf3979a9cf6091495927990547d4f3ccfecb4f98b53c41bcd47030fe59883588c165a5623cae314cd0c792be4202f34e49b539f,
  0x9fc9107f31e0a5361ab1065c150d64acc1022cac5471329a928489fcf24e53524a1e672f9518244f2cb167133da7c51ca7418e6414f3272312f358458d05334,
  0x4
      ]) (by decide +kernel))
      (br 129
       (chk 9 5 3 3 5 18 (p512 [
  0x14d80c6b5a3a3e23f3757f3e18ececb0378f91285a6d0630665a16334db25484f612564a6c130cdf6b716e334a3adc63047d24994a59af316f114d93945596a3,
  0x3de69f06e1f4199dc8fa3a3e2c51f09d3b8c69122a94b3410d124e90d11f195886d94bd422479398ee318b148c044ef06f119278a220b14561a4ead541a3a172,
  0x4c9f664d3478a827d933110fb82a03392169ba728aa3f255890524ac912564a168aa2251e73930fe18b39588a3a9f0b47d367dd4c326167d9ccf609bc18f75f5,
  0xcac809e62035d4b59a62cecf6632ba9c8c14d8a751ca7a8e889fc9498a91197212232d15392c7c5268e53a3f3964bc4494a13f89ba84fb90922414c918c82905,
  0xa534f390a724cc048a9153f8f390bd5627b23e32c9b5891f3147f669474ac95a9d4f7a847b2e0260d1f10116341a38d63263e7d19a64a643988f66915314a77a,
  0xe7056499a997987dc6462a173922294cb494b343cc7f23d1566c049c95527b394da2a4a656f55e8cb3cc8ece4c104fb48f323cfa33b34628c519279b349d456b,
  0xa7a3ca53618a3f92e76f3033a22c182a024e89bb2d4d1356599b019089d3154142d1f96842e4a629f63ecb353c167214794a3f051474ee02cd192808cd47a940,
  0x4840974747d06958c91e42ba3c8f8cd197414b68e3369f0d080d04
       ]) (by decide +kernel))
       (chk 8 5 3 3 4 17 (p512 [
  0x7de23348f0d6a31cc799e29b5bd6c7c93e24a5ba0b4f2d5972b20a1f33d4b45c96a8ba8f4188905a68f992aae2a28f614e45c9828694f2dc8fa3c551f31e1763,
  0x6828cd4951f5b8b396eb524a7994a3cd6f41a38b913e799ea585f2cd0aef1a7b2c5c8fb1174fcdc30ae5f22cd7a0c651a7252c04659f6f913ebd66832d7f88a,
  0xc159a56d8ec516e41519435628090566982638cb2022694acd7989b45d66202c91970519262b1d57471e6a79089293723e7a4de823053e3f9e6334f12be0ca73,
  0x8ba328097b32cb38294711262c7c5cc0431511559257ca8c51b1e5a1e30d464a789dd9d1731de656e724ed0533486d6cafd969b0116e9ea222dcf916f17ad85b,
  0x4b4558ab969ec314a77a947
       ]) (by decide +kernel))
      )
     )
     (br 81
      (br 129
       (chk 9 5 3 2 5 21 (p512 [
  0xd24a7b26e8fabe57ef6cdbcd9a297670cd1e23729ccf1f0c182d1d6e9b14728f1161a6e25a9cd1d3d1325398a94a6e14e8e8f3475bc45e26688ca634d4960afb,
  0x9c5a9428cd3cbc98b2a76d4c6ce162f11ea35aa7298f925a7b3e034b16252894ac50112558c7c82a224ca9c454f358a022854b20b258f90520b5353bd58219c9,
  0xb2cfe1bbc4cd5a8b51862d672f143572274c10b16193153ccf9287fd9e9a2630547d299cbc5152624c55f47e9a798f1948999089759d1f9cbd58a3143154ea3d,
  0xcd62631f5960a79c9482a82788cf3cc9298305468b150a6482ac279d3caca6a1826735a0a3c54747e9aa76686b33d1f19e529629711e8f94a4848f2946b4e847,
  0x92459e94d7d379cbd49ca9e4154f9e852a5ca18a81adfe86d35258f8b2a7acf24a3d4a3d853a4a89ce5e7aa794b050a582ab496c35e23fc3081f57533a5af159,
  0xea2b0558b344b6be4b531a79012532d4569a3064a304a906360a654133453d9eb51054b51519d8266c9496a2a577074d359671354c54d1d58a66d3d373f96703,
  0x54ad186b919e61a7290b14f21e467929a3d343593e62c94bba6ea3a322c63e8ece49c98a3ca53214e892932c119ebba8e3150a9ab0e5af109f4845852931547a,
  0x33ca6a5229ecf9aa72651dc6190121a82d3486c443e8ee62a032509e7f98682ce5822
       ]) (by decide +kernel))
       (br 99
        (chk 7 3 2 2 3 10 (p512 [
  0x1c563f4b1f64958a24ab1608559f2a530e5a40482a267f92555c7c30e0aa7a59411824e8f74b3ec3cdf63d9112164aa50a14445891253bc582c325aa0aae2b7b,
  0xf9872d105ad84c8bcff658c34d94755c84b389966865a9478aac92b0c48a82618b12acc38a8be8e1ecc3186a13cd4e1ec658f67fac492aac82986cf84daf9fec,
  0x23e7f986adac4ab1567
        ]) (by decide +kernel))
        (br 144
         (chk 8 4 2 2 5 12 (p512 [
  0x16694145c8292e50c5582f91e2555291e4f158897528c13c5f23e6263e4a530e790b727e0a8994b2d06e3f9ed865054d50ccb0eec1a865b8dc9696ab193d56c5,
  0x1758a853a3c45ac053d1328ba832996b343c88cac55952853c143e94e65a5c4ca859ac1132202a15896e27b4922a4bd1551cab82b2c97cb5e2b90cb8a89d45d4,
  0x4d2944ca1a32ccf25ea1e049a52a269d0cb7f8ff554a5338cf32d131325994e831
         ]) (by decide +kernel))
         (chk 9 7 4 4 5 21 (p512 [
  0xeccb7899a2265994af15899c608609e4a12d59630cf67f1f2a789f60a5d7244c7aa26a7a324b94253a0a92b342b4adea4f5a1a4a5352560bc4335f286ae65315,
  0x2d506863164b13788f92bf2f3cd4d1f225a479067a996f91f2469e3196093c7c8f13e47cb2d82669fc335e67ca5e1a13a4f2261bad5562848fa86f106196c539,
  0xcb3e51944c4169ea08b1505ea2a58a45cc37cb05fe2034f464a09f32512f51e027fd342dd0c82867bfd053e51e1fc3f92ac13c87f4fb2c3396e2696a52acc5b9,
  0x19e8ba268fe7d69152cfad253ccb668de864954127abc95a92b04ac9eac59c917232ff44e9b291ea7ca2629d9a25af3414f919e6193e89b051e2c4b513e5296a,
  0x4b71dd83504ff19f2f96e3b8dcf2037828a3a3f053ce1d0d5c852c14ff1451305f658dd6aab11328a029885296f0566860c15174058a292658b2c165ac5196cd,
  0xd7cacc8f98aa393e2c51f2d482b1672a68cfb148f86eb127cb62e4b724a4e60ab13fc30cb782a9c6167a56b14f7130898994a0fb053fccf20aa119ea9968a52b,
  0x72c699e438653fd1e0a1e42d60a4cb3c3fa7e3e2d43599aff3e50d8cb2c9c96a16b811e48f99eb729a929259aa8656e72b117249543afa960a14382a1a92c7d3,
  0x368b3054650d809014367a3d497c056a9b02c9723f8ee1bc0439a9e7fcf60a3e6327b1865889ca5a80b3d7709e4f865afd6c0ca6b4355bafcf410ec52e4f34f2,
  0x8ba1b4d4e433a8e5350c9285aa3c792b24ca7a6d8293d8687f33c5b18a8ba1a9e8b65c9b48baa65a2b70151c478f2c53b830602f58c88bb15052d50a6b20a0a1,
  0x10d2ba
         ]) (by decide +kernel))
        )
       )
      )
      (br 75
       (chk 9 4 2 1 4 17 (p512 [
  0x6d826398aa78a95520a54a6433e0a86d35390a7948cf59e02f30a732e1a7f8cb47865d35613fcafa1a7fa3d6a14ef332d4f54bd46387aa02cf5a8b5a7b16074b,
  0x13d6ea3ccffa498a32d0b26cf3608a52ad0163831e5e9cbe45c98ef3196a51fe86a7cab3ed042e4ff1e72d669824b45999e859fec12adeab5059e1a7fbcd052,
  0xaebcc62cbca786a8232e3289a162170d64ccb4d9491929cca4c514a32d8a608b550d2f29d4f64c04858c5a0a9ef9638ad19659b04c719e4a5665598f431e62f5,
  0x1624854e65a9e32d0b29d32f5162c517a0ff82b4ea7276f364b1c314a72653b648c17fbc41e6c7314f53c54e6587898ecb4c9f69d3dc0c5c883265e64a4a7598,
  0x7930a758841b04a95e90123e3993ab5256a764bcc85992798a0b263ecb4d81bd3ab52162becf65906c102a4d75f679fef113d25499af97ac5478a713253c8491,
  0xc59e19e5e98f4f4dcfe192809e6b55063ecb1416594e7d99c2da42434875a92154c2d064049d0c98f8f19bad54153c4a47f29de73b1930b598789bc789923fcc,
  0x63e244489e6a52e42b301649ea3d4a59b8bd2553ab509da7a7a3ccc97aaa43049a485524f9010dc7947d2964bc4d6182cf20b6709f4e9e253d5321a406a6b53,
  0x12d23d2f29c42d562cccb978993ecab79c8464cf6978a720cb326c4da9479aae2b7b13d161649eb55a795520a34a3ab54a6be9b8f1405375
       ]) (by decide +kernel))
       (br 129
        (br 71
         (chk 8 5 2 2 4 18 (p512 [
  0x895b253ec465eac18d6308bd7d866e0d37695ec60922c33391d30d8f5f1f63c41fc62ad6ba8a9f70523280a72f3a3892bfd05c184056a20d052724f60bd61737,
  0x1a30d8b111863365a1fc4f4ec743f99ec396f0578d1c3c49b358cf2d89b30c35dec4d99e41ad48089b3599e3713695af62a49d26c835a9f628e67b346e5bc385,
  0x95972b51377b0cf1e705668dcb61dc505e6cd3058e304f3086ac30b6099a2d5e6f52780f2c531e0266b2c4e8b123465a971580bcc58c44fe1fd3916d5653b4b6,
  0xad47896ac13587f2ca948b58ab3d960cecf29c539ede61fc608b592c2d374b18e32eb14d90680cec4d9f6618fb4ad6a09b79982cd1b8fb29c4151130460c3596,
  0x101202cd1ea9b30c65a0339062
         ]) (by decide +kernel))
         (br 78
          (chk 9 4 3 2 4 16 (p512 [
  0x716e7310b609212f57b66992670ee324cd659fc3d996c78090120a61c948fa02548cb326739711f649e466a42a6ca46196a8f9521ed2d569fc948ce3fa95e29b,
  0x7d2542d4a18f252b4b732cf39484de32a4c947f484909e67d4a45b98290a9d9a4844a8a52f49eb517a8312524aa5609491fd9ab116a3ca52a11423faa5ea32cb,
  0xea0f68fc14a6b2e244f23065233d6acb78921334a7aba3c64220b5da3ac4509e2cf2ba52cc792a732918266c0676b321679a3e465214e50bc091faa8b147cf24,
  0x1e290b0cfe9f13b60a8e2d4c10c1339ede632c8088d485e6649e27f1ed3e83232539825c9192e4fa2332580894a332529c4e60a5089ac124a60aa432d015ead5,
  0x542cce6b216339cc78882b04ad3c5927b61a1c27a961bc7893ce6484c9d3cce53c7f3d8c99ed8e202c71cc7f79a9c3b96ebd96a1f9e6398a78ae3c5f62e4facb,
  0x484c328e8593c334f53c47d99c7d9ed9647d4f1e27a97a7f216b71822e5e280992671e29490
          ]) (by decide +kernel))
          (br 51
           (chk 9 6 3 3 6 15 (p512 [
  0xed9a52b245399657d66f54448e982f14186f1925ebfcc31e22f4466d290b05ea3c55a3d59b932026099a5eb2c7a8f55997af311d3d5924a4ff3c5065eac536a9,
  0x2a3c6fe4f515c9a6c639e2b320a7abce9e2f6a698f5352e3ea714b3274f538f142cb74399616ecd47d4f3c43596e870f5648b9789fd662cd4153cfb31ca70b33,
  0x8093978b048a8cb8f8cd3fd8e6e27af12e41e2b135a16c131e9eb320a7a9295359a3cd8e20afba993d5ec789eabdc95214e48292992b34609eaf3a594b4ac92a,
  0x4393721d6e53d9358dab42d8ec32165c9e23f98e7999e31d412de3e16f5d18f9733e7630501474c30c78294af13d49488ada57b5898e8eb36be18f0b1ac668bd,
  0x8f515de247c7f20b154845ba3e82bc485a028f9e21fc455623fda64a3c5054cca4245255b95a7366866c04c12b440592789fd8e9b1e2193374a61626478b3d0b,
  0x414f13cc48458c14f15290b568fb4cb347d96280858c7d150f2528914f63f377a
           ]) (by decide +kernel))
           (br 91
            (chk 8 4 2 2 5 13 (p512 [
  0x53d49bc1616a58f53d84f0cd82d1cf52be29ca91b96727d2d6633de6217010b5808dc59cf11b94b20a66d1c9ea71ea42d013cd9a29cb582864ad48d3ca253673,
  0xb64942acb0466a8e628a5434c533d8290a532d7a84d89b9d867b0697671ea5a9669dd1de232c66982305ea0c17a98d1278a6c1ea78d647d609ee6e4f28e628c,
  0x2cf635ed5f14ba38c65994e32c9f52c954181787785ac4869fea74d89b10b4d96653b347b03b2e529a3c046f870f65652d4a90b5a894d1d9a7f8ff13633d
            ]) (by decide +kernel))
            (br 191
             (chk 7 6 3 3 4 11 (p512 [
  0xf1925e97259cb4f67f0cb58e3eb393e3c55313e7b0f165d35253ce9f9f03058b013d4cd4f8599cca793cf61ec9f798c91623b93ca7af6f316c3d5fe78b2d3787,
  0x8994486d3cccb419bc415821eb0b47d9620a78996c13b88f93231b2cf344a6c4da9c334f13586b60c1e5e34f598b519a78a9f2d58d3625a2d6bb4753de65754,
  0x6
             ]) (by decide +kernel))
             (br 201
              (chk 8 4 2 2 4 14 (p512 [
  0x1a8e324fecb1127b7a8c6a3f374a4f330e3ccfe63c043ce1af52c680a53151e6534f360c84455017983fc057a94cb59a1fc4b4fec930c29ea747d8e969ede29b,
  0xfe7b2da7cc70c179a9c0dccf8bd2c59a7f658f629ef353a0c3056223eb14a596858f621679638608f332e430d2f51d4b602162224a74ed656093c649fc379862,
  0x12d1e44f1ec3ccb1153969ec6b29ea9659f66180df0e488b90f2f124258bd552404f166b2cc39
              ]) (by decide +kernel))
              (chk 9 6 3 3 4 15 (p512 [
  0x69fcf64dc80b1cb987c58cf27f29e3d582b1a033b18220c7b7a8c195a02a70c62d9150de9da2460a9c53a2a8f985a3c149e2a5391925ecb4a7a6f633fa6de7a7,
  0x29ac8c596a42f105eb052d64a1665c049083c652a742e0a8a97a62a03391ea2c6b2334f1113593c856582b131d362b2c16193c32de2628cb2b59a17a3259a9b9,
  0x428cf16cc7aca024dc5b31e42830c1d1c6499a80d8cf27f5984168e1d19ab19830b10b1f0f263c0420ac933616788cd80cb485901235eb154d896b0496b34c51,
  0x86f66887244a3a52a70de53a25ea4f11f649012c59a0a52f59b0145464bfc9dca65a3fca91ec911624a47d4f4ca40b34f27f4dbcc3589e3c44dcf2b193c16cd6,
  0xe8f87b39e1ca5a3e7f8f59b9fd3e4a47f2a43049e3fa0cc5a5258cff3b060a76c9639ec63cad4e47c9f3248f8d627cc91b97b076a713e6494e3739e1c305628f,
  0x51bcb67a8cf2c49db345899e8f93b7f93b94bd49e14b012c447d3780a0a790a55a98e5054f3fd2947e5a21c7b3cb242a8f2254a14456a48af4fe21a5b19e5a86,
  0x3f9f3c46e2f58e3fca995d7a9923bc2c8290e48c7c8f9ea1bc78c7d0621a249e1eb0d202cd31c3fc892a5927899b2d0895a99a793fa6c1ecc980919224639ed0,
  0x58cf24057a9f669fc1811e4f50fe1cf14f866c052118a789ea66cb44a9e2508679874753e5ab33faa44a42e4f260c151d4450b40562c706f1de168f94b4dc37a,
  0x9b8664959a489e220acd23e67e7cb5598dc8723ea78f60cf5abc50d5dc6698378cdc829e23d4f137d3d664f06b268f224a3ca3e5c9e295285664144124495494,
  0x15f92a421632566a7c
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (chk 9 5 2 2 4 15 (p512 [
  0xdb347c9f64b4f955b146290544c969667b60bc42be3ee729bbe5863ec7da9c7f41878b0d368f0629e295d1d0b96861963474dc2c52f7ca0a8098b5960c462b7b,
  0x8ab62882ac51f3158228e8fc952f61ca4a2659b06964bc5588f1372f5299b01156c59684ea9cc9a5e79ab4979661ed864bd369b84d1871355672c11629294e4,
  0x3f8cb29eb3d6e0b2d0f930d36658a0cbd4bb38c930eef0b097b2e024045b26d0b1e2ab8283c5230196d1c4e4b527478c353520b2d55b16436320a8c92f8f9058,
  0x4c54186851d56cb23ca7928c3978c921a5729e9a0c32ac86b14651120292c7e72254cd2b6c52251125f1f968cd1e66090c659e67f09b65a6e97c34978f165cd4,
  0xc7c9667990529cf33d97ac141892be5050f6a5658495f2828b1b6a274729c7c8fec342d1e42c4191a4152f5e99af9046b0586f14d92d23e5ea5a58be4f155c54,
  0x4ced92658cb78897a76773c61a32ca72659a50c304cb5caccca9969b202a19e2ab96817c147cab4a762c8450c3c6863dbe52f6191f30c7c9e63db3456bc56629,
  0x14e4969286a8e4165ac3202b324a4ed4f0fe8f829fecb286414ff6287fb165aab1324bcf327279d249
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_0 : ClosedState 218 (0x2000000000000000000280000800000000000000000000000000000, 0x2020000007ff700000200000000000000000000) :=
  (br 161
   (chk 9 5 2 2 5 16 (p512 [
  0xb8a887c05290c65b1014861ed3aef5b16a574c13361f0b1354a4b58597742d574b7a8fd52ca58cd87af478ac5762969099b0b0c6a70e6274ad96d3e87af55eb3,
  0x6b624b012e621d7acd19688aa467a22f11e2ab948b510e5aaf45aa3a5d42d485368b58e90c36a459b01444404cd6598232622fd9e8f14a42dd826698c67aad0,
  0xbd0cf789ea5897a534e8c5276888f2a5b3ca592abd08f78ac5762ecc9064d6cf24a8b78a9cc5894d5eab15a8e867bf449eea5d5fa894960252d373fc56c2c93c,
  0x99e37b0e635b88f2f50b1f66343c4358aec29ccf5253b3d51624243bf50924243bc47ea4ef539878a252711178b3c7ac2c7e8e68594d5216a78942c91314556a,
  0x567a16305ea2dd9a8f1124556eaf39b2c9db0e25488bc495b35f64d4cba58cd42d414448099efb1130f03c9830f3799e535e853e02609e2cd21e57a9f211e2a9,
  0x9eb245b17719ea13fd0131a9c80abcc799eb72b67f96e67867ab647a2d8226f832dd5e6688599eb512a3249
   ]) (by decide +kernel))
   (br 169
    (chk 9 5 2 2 5 17 (p512 [
  0xc55b4047655a9ca48fd3057a96ca43caec2b6676695b2a4549fd923357ab125296c45670f1924a56e3d6163d45bb3495ad87f2d4fb60847aacc64249f43d66af,
  0x9132ee64e5255acf696212c92f493a5afd0650d70142d925caa45ea7556b30bb4d9561367aaf5113247a90b5bd6e64d6ce64e44056e438872ad6a2f5830b0f53,
  0x33c575939ead6fe2ee5f9b19265e8216b414b6161ea7eb252d9487f292969eab59ee1cde4bd414e50b4b43d4babf6932909b3d60294c949da12669224ed09334,
  0x99a0fec12b6b733cde9b29696aee1633d093f498a1c19efd64cf4649e21fb2d4f59f4b559cc19c1b649e215a7f0cecb10b64a5a2d45ab04fe3252d1ba6c9e8bb,
  0xd274a16692d7aa3ca75d8678cfc3b2c648772921b8cebd2847ec4602112c933e52fb13d278fe1f7014b50925af167860ad480a1a9513d60bd5134b4d8cd23c84,
  0xa706f47936cb0489823c65afb679fe3fd4e27ab755aec27afd679fc52d311254b5facf4783c59e950a
    ]) (by decide +kernel))
    (br 89
     (chk 9 5 3 3 4 18 (p512 [
  0x6cde082f53fb044d8c6bb14e94bc4405eb1158c3c29d929d880af4f34f8d19093d466c90c92d85b45bcc0d301649e69f3c6963343344fd0602c918e6e29e1eaf,
  0xe6a74c8bd0435edbd5b1822f59a4cc2c42d631d8862dd16a74390129ccd202bd0bd4d916b707f46a1666a1d4a10b29c8b5ab247aaf5562b66f0f52dd365399c5,
  0x26cf584a5abd2c696bb0fe1fd4e948ada1741276a737880ced3756d295e860c2c8590b19d3c29cb73b5b885d04a717653ab694af43d61694ade961ea5bc2cbb0,
  0xb24c15c84ab0480a5264bf49d5e8853f419d4e85ad40d2a712b0b6489ea16c958b049e884b04fda593abd7a9fc334ff2f4b14f69e97b0e3f47ebc437a6c7f1ea,
  0x1429326f0c94f5fa319e25b5399c4691111180ad4ad11a96942fd648852027eb24f3050bcdfa859e27fb0460a753e0a17eb24ad2754a15960bc56210acf1e27e,
  0xd85850602c92452d080af59a50592b50b1648de50aa44a6def1438b52c50b2443d5016486f3c54a24562cd0c97e837b0e9ca3b012750b5aaf5361fa5a9e34b0f,
  0x343fc8d78a745b864c2d12c11b84267a444ab8a8ab15d22cf2def308eaaccd67d6c2159e2ade6a793a2c19b73109406972f678cf88850932577982d4c980a12c,
  0x90901454ad5abc44050b648872dd32c1042bc4cd678f3538a7608a71cd6e1fb7884c04678a14452af110a5b8cf1930b16ea5448cf216952b485a972616e8979b,
  0x4493a1574b1569d4f8b519e634749f0cd80c2d363716a404a7202a9648fd5e853b3ec931c9c85867a166f11e96212c96552d3d4216023249933e12b50b64a501,
  0x2e70b2ac23864aae96202c93366e2d4669824045e9f29c3f6f0fd3c59e
     ]) (by decide +kernel))
     (chk 8 6 3 3 4 14 (p512 [
  0xf0d25097a4b419b41ada24b653d167dcbc2845aa4296ac648662a6a24a5668a9334038a13f917012c582039add6a54d6c3f916c11923f98266916a57ecdd36f3,
  0x2c2d9f65bc54a78c93360202629dbd0b2da2427ca77d99a85a955e13d4ddeab53246495b578c58a94a45bf5564b4ab63c325394b6de3f8cd0fd64ca52db99574,
  0x2f5baec509f62d616202b53ec334c180e0d0bb98911b485b04fd11d8a9015290b60880dbe22b50774b511c9bed6e256b507cfb16a7dddd4e2dc52e7b01282a74,
  0x4bc9f15eab16b835e842616c93c424552ab679013d4a5cbc6797aab5ba6c0cd9aa359ea087aa5a7d8ccab5e99b33e5e2d4f58587ec955b14b66a4285d3d2b297,
  0x2bc4fb3c242b56787ea24cf27c92c2d9252dea4051510e8ad657aab0ab448f54047aa2616334f5
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_1 : ClosedState 218 (0x2000000000000000000200000800000002000000000000000000000, 0x20800027ff700000000000000000000000000) :=
  (br 133
   (chk 8 3 2 2 5 13 (p512 [
  0x1474f24784bb15762555e2f44b4aa8f3315a8bd1124bad44aabe863247b25ea67312525ca764ace1e2e65aa64f518f4458a485928516a4dc9742a1a88acd8f01,
  0xd6122d45a9e5292a51621453ad45abdd2e212b55eaccac90fa98acb269631ca5966bd4a8a5af4a14384496ac72ecb358d0c4759e599ea314f55f52e3d51654d4,
  0x1e43c95d64bdc3cc244462a98aec4c69664857b25ee05ea5b5b3c9768987d4c4e4a7638573dca75a848ad525968ad2
   ]) (by decide +kernel))
   (br 127
    (chk 9 5 3 3 5 18 (p512 [
  0xf53d2d5114a69b5722a9296f2d5fb3f22294909294b5a59299087552d722aeaaa928fa877d1d56292943356289ca9698aec4a486cb9764451d5a94b4cb15eaa3,
  0xaed0c92ac4535439eb46b5ca5e34f16a42452962f113298c06824b4d4a9e61612f1132a1c06534b27a9694a27a56c5531929154b622494cb4b44c64b49486521,
  0xa0a272514192ae74f2629a8cba68377ed2c13d2fb2d9e33e3e2c4cf88d0d6a1eccf2ea5c9524459efd0bca6a22536831f0cf78ddc92a4298a865053d0cf96dcc,
  0x966324b98ebc56222b1f56c316ba92bf422d1f78d2cc718a52d8eb17ad0c4262a116a52669623e88a3b152c501a188b1acbba785da273d15d63e7a89c544567a,
  0x54128263b24286debb95d2e63ef1898b52e4a08f64f85347d0e89b242358a504875a899325522e4b545bc46296a23c639e27929c0696192c72ba9aa26569298a,
  0x147d53a528b78c4c16645b3d011172525253ab45ac5439b14cda7e2b522791664563e53a1de23145ca548724a9d2ca3253e468c545682b51e2a097262aa5fa44,
  0xf495a32a931d924584092a3c9127b2828f0d652c531651eb92c4b516a6f1625c98a315f616a8a9a4c55d823b119ea2b3f5389dbf5154b63e9713b3f4d28a9422,
  0x4fe027eb249712eb954854bf41750a4393265ad4ad19e808a740516404a53f55247ca74bb24f5908f52e56247c5ac04b13d58eb3125968a928515a0921504872,
  0xbf496bd58a404a94449714e80d049f648f55ecf43261295a5aae8c53d66a1fa80b14c925e834b3267aa025693a4945f15a970668b132849e44488b53a1d6a32c,
  0x1494d464a7c9ad04505354a90e25a3ea24792a427e2254
    ]) (by decide +kernel))
    (br 157
     (chk 7 5 3 2 5 13 (p512 [
  0x84b34c49d78a02404abcc6a73d648c916a7eacd9e192f133c33d6a7ec06871d16e27a96d3ca7888b133c809fb1d2e4bd59864d3d41282fd14e5eb1e863de2729,
  0xb8cf4598eb309eb24bdaba7e8f864c7d2d4f5e31309ea26c97e97933d1f788b719278a429ed75ea0f53c61f3da7d0c7aa7a5b966899e22e6b79615be26f72cc4,
  0x119314fd15e3d84babcb54c53e63b2426576b703f4f18f94ec94
     ]) (by decide +kernel))
     (chk 9 5 2 2 4 18 (p512 [
  0xd2e465aa647d5340546286a9bc4fb4b5fac567878a8cc92a4bb2e4578a928cbb678649e27dbf4789fb2d88d4c59a26116f13259f6b0af10e4ac44a3a9bd56f29,
  0x324b9789ace63150118acf51d4c4f62659dad6f1d15e8098e31dea525fa3f4f51fa404fd63839a65092c55214f5a5ee629628995d5ec9889250864752e45a94a,
  0x5279e88f44bc5464fe278327e658c090b578694a1eea5085649e2b52ec62a8e0228c96b14c944dfb536787327480d0d130fd62a8cbb1ea4f5135da0267966404,
  0xa7acd47b93aa97892580cf5921e3574b455d3f78a02a92742d4acbf4fb7895962d0d132124b6029a884d5de2a3202444fd485577885aa0321629114250128442,
  0x486a1e1249ac3d2d7a90f5052b7e911256fd27542f71627b8f12d2b7bde622c64a0b5a0df4a196c044b5614ac87bc5ef130a73d432d6a5787487887bdd2b29d6,
  0xa50cbb44c78a8eca14d43deabb132579768f8fd808bb539ccb307aa5576488f215287399675931e3c5771329a9f8fd988f196a3ea3a9adc43d097e8a94d5ea3f,
  0x8ea727a7b996568a9868af2ccc77aac45a9e2ada829883f54d59d8d314267a27af18989731d4e4d53f27af558c7c283317ba7a18e54d045a9fb3d96c05935318,
  0x59c3dea4352d3f45a54db1a273512e0f639abcb52b8b54fc9d3112e5aa5a2bca939a622b698bdc951faaaa7e989cc4a95f439e850a145a9f684bc626c51ee4b9,
  0x5708f50de264a26b10fd28de2649ec5a8f71ed16213354e422dfa26b5753d272c73978b154649e276b0f77da3e434fd808b529c2d49e9cd43a68732b4a72d6b6,
  0x1b49fa4ef1425010fd5a94684b151526ea195d50d1354976
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_2 : ClosedState 218 (0x2000000000000000000202000800000000000000000000000000000, 0x20800007ff700002000000000000000000000) :=
  (br 135
   (chk 8 5 3 2 5 14 (p512 [
  0x253b10d0a658cb30460d251d265ea3d54a195949eb092655ab1379090dd2940447481849e47ab16234da8e9ccc15b85aaaa52af44053b589353dd7a52b350eb3,
  0x43c94af58085787ebb98253b346093a469773c92a66bd57a15a638be53b34648c73061266bd562305492628ca925292d4f54980a3b3b203290b57aa64928bdc,
  0x3125ce6298cd1cc80adcb15d9165fc8d15c66b245bd4f43a5c4a9ee335923d413deab1438c919c8b5b90c5b85e933631eb4d4492e734dccc9499713279295ea3,
  0x3f92e0fd9a7b16e5792e2dcaf25e86264b70b729d9a62a24669ea405115ecc57645853af42dd7a335928925c4c84cb347aa135b4492f534d9cc3796e4b8b716f,
  0x3dc
   ]) (by decide +kernel))
   (br 155
    (chk 9 5 2 2 5 16 (p512 [
  0xd5784bac487638605833b0955ad6496cbd1d2b2476133d2123398e2950d324bd1192d4ea54cf4da32442b1d2d2d63a27c87192853052e13ec93045757b3602b3,
  0x597ab242d5414ca222127964adc4d96a5b8c98c8912d4874f49dcb58180a96068b17a5a96eac9920a4439a9912b3575eca0a6b2fc5844a844499eb58e86496ab,
  0x80835b353e970a16685b19b6bc985bbb90110ec1193094ba6c294ad64a225083b2832f132878093319a9984b1de6a1827d36c12e4c5262262cd25602109c1b43,
  0x53d5e909465625247992f6b55d92f516b608c16498e534f54b55766c04ab8c1336034f99a6c218756499e33462b04a5464a115719d1916911e027ab24d6b70cd,
  0xd3992ec1424a6a3a2851113c7325c58b26b2182b597903212b5b067af519e5053d64a5a4b69a1e4378e6a6a5ca55a9310db0148b35e632c5a9937119a1e76b29,
  0xf52e537ab2c528af5892e508f7264a5aaba325d7a202589e4a515584a0252ad42951aa1668f5202790aea48b531e0266cc421a5c9d97a4c94b2c5eaa56498312,
  0x16c7f1ea18ec928612202c9a0a5c294ad6497262a3c438bd509334b8b71926f0735791e3351a4652e15ef72c593031920aec939ccc2
    ]) (by decide +kernel))
    (br 150
     (chk 8 4 2 1 4 13 (p512 [
  0x48b6b056ea14c8c1166575579d9e697ab2c91ef1d1313cd5964a3aa6a956a14a7f99b4d13d334de55e96c9928c1202314cd266aeb7bcc7b8ff55d8298b2666f5,
  0x2d49648b19675b534649e6b1b1e825a59b12f6399cbc8c9594d4aba5f3b5c59225d1d3253e5b939525012ae6f52c6092f5a5573359240cf352a5c6299a2bccd6,
  0xae2cca195ba0a67575dc7fa631f16699955295e665ad52ecd12e6955d2c625d5ea0a66cdaba073d18262afa2a69b58d922d4cd50dfe50ca6cecc719b6dabd2c5,
  0x8698f57555491322952e5a99245b1459ac24e6b6a98b34eca1aee6f16dfe57561505334ecbe94a8cd36
     ]) (by decide +kernel))
     (br 165
      (chk 9 5 2 2 5 19 (p512 [
  0xfb2423ee21458254ad5325354926d3b4d4629323f96b315885ea1458b14c114197a9e29257a6c98acd8226d1e53d2520657d75754c93b13279d3d2f45b26030d,
  0x5e2ed624c54ab57ac54205826691a4c46092f9caba98a9c4c52f599312957145d3d922bca51534ed55b88bdbeb246496ea95a8bd234a791f4ed3559522ab9313,
  0xbbd5ccb8f2b5a525a879936cf1164da94c1808c12ca94acc50d3d59abca57ad3d932526ab88bd2c4c52bcb9284ad5a8bd61466aeb311fea7a5f3929a2864a98a,
  0xcdabd34653d6639b354233ca09e6116abc0cf32ee12cd3042c491609165d9e6137033cd4af50cd5e99eb35a8c11ec2d44f31d32a495eb32129d9432ced23d501,
  0x566f517619e9b3cca6a339756d432ceae2f5574c65e122b495784973556babd1eea513257ac4336a1c2519ab85ad9a8d97b25eb3527226d532cc7aa44c76684e,
  0x631f3cc573dd772134f9eb24578fe4ed325683fb24f612e3f9ac7b798972057d43af415331aea9419b29ab92f48898b34c18cadc293314a54e8492931e3250ac,
  0x3150d3981b245aaae64881b2498a34e6b74595708ea725cc714c63dcc18e976095e29c6396c5395e97649ede60cd2b49994a322d54f29c6695a794beaa4c6ba2,
  0xbba9eb329ef36495b6bd195d4b514a8c982799934f3fe02cd13184aba47d3b4e50955d921315e9625b25d6a204aba5ec911f66a5eb7398b10b55ba52735d8137,
  0x2aa16e599e7414845dac56a15e56eae
      ]) (by decide +kernel))
      (br 160
       (chk 8 5 2 2 4 13 (p512 [
  0x62b66f5b943528bd24b4d2963232ca18b5abacc66a9466866d5d2f21ab4a3a6f598cd52dcc5a51223e6f598cd52e1c57a6619abd2663a23f5d86a5d923258b01,
  0x98298ab655e6a2f63ac91572d66a408bb464b3589fe27c37a6d922f4af4c5e62d5578fa5c989feab93117b192362a3263aa117a4251f4bcb327e622c53d476b,
  0x22a9aa675731c6597a26cbb589722ed1d0b18ca871511f37cc55b448bd59ad49
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 16 (p512 [
  0x9b341e8ad5891a204ff1ecf30b3a7a9ab117ab491a9f2669897aa57ac542a4a4a9ac1454f722abd29ab597ab21dd9a535314cd354ed622f4c922cbba7c352f19,
  0x7b8b3588b14cb04de4ed4f0a72f1ccf73d845bcc589eeb332d3e25ef32c45a94abd43bd44d97a529929a99e33ccb218cf2f47b32ce62c45aa7c9ea027a9b4af5,
  0x4a69e2aef52529cc047aa02a116652a72a6a62b5a989a99f575be66cd2b29a855cdf537a97780866a12babd4aace5294cc5de033da7b270e12f4d830d74ad192,
  0x45ecec5e963355ab348487bd4d6314f3bc28b10a7cbccd7ace53d406eec9b99955353560cf70cb2daf4555978484a6026d26480ad50d9e97316b3d1eb3126359,
  0xcf7276a4a72b505a982b33ce5e13579cbcb6bd14a535391cdea81a6a8a89a9031bd364d517574e4c78490922c6794a6f153abc0c53a9e73508909eb4d5c459ce,
  0x99670940d2eaf08ba18b38f93306f59d0d3bab84589ca777325d6699bd65ec71925353d4ee0655cf59985f68de65249e9e64fb2ec5d5d3b2ae66d3d661e659cb,
  0x1b4f47c8f9ea81dcc5b2668e88547e127aa5d362e7034c46794ea127694987929619ec049c8b3245314ce52f52067ac349490d486032f45b3422d663cc9f09f3,
  0x2872113190892d3d3d1e658bd612b501b095338e65393e6f1e686a0242a3a2b53e9759881a
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_3 : ClosedState 218 (0x2000000000000000000200000800000000000000000000000000000, 0x20820007ff700002000000000000000000000) :=
  (br 157
   (br 121
    (chk 9 5 3 3 5 18 (p512 [
  0xf4bd56457726c78a1aca42b716a64a76020c9b4b0aa6a4b017adbc33cb4c0480af267d26de2a458ad4cdabeac4c54d7ea221b5414b8bd1624ca82c13fc7e6e9b,
  0xea5889791921d3afd2c4ff99896b04b490e9d4e6024044ce5e58c65418fad4809fa4068219f57505393d65a1fb414b56acd4b88c943570f6589427f25c4b8c13,
  0x5abf43fbd5822831f33d9a15266bf48b04f7e9ea7f3787ecbc98cf5410abcbcb199a83190a53f4f599cb47ea064068232499a82c140e3217b335065aa92bc529,
  0x5996f33d1633cb3234c9a786104ea65492059297539553168219e50c04f519e9f0a0c04f5aea5d9a314c947c4fa5ccd5788cdcc29d92f5639ec47ccf648aea82,
  0x47f99ec911c4bcc625e5325a5c09631cbd2e23dcd4e2d4a116a578b54fc042dd929698ef52260da60c053d5a993731598089ec44a13259e63cdd8a8b0c93d52e,
  0xd4b766a7c999fa64abc5796a0daae85ab0532cf233337e857b24cd869378eae60229ecf12f332843048d5ba5e63b2429582f516e7a99a4b8b93353e64c053a30,
  0xb8b53353e4f5291379ea522d4076b0b5bfccd2e2bab50fd0a644b359e2ae6f4bf2e304c927e9ba352f2de4cd050eb311d2828e91b6f9b8a519a87b9adc7a9122,
  0x90b26330132eabafe4a69e404b120294c645acb435a3e5b4b91f4bd4fb9881962c914eb788d16f2eb9c04809fa4048d5aa5b3da5bd44bd9215c306325aa351d5,
  0xb3d9b3d25a4f452cbd416494166ca421d9a234996485b4b842b345ad6a29497a48c14c95ec90cd649832d9e8648b6fd334cba3e16caf64d05122bc43a5e4965a,
  0x97b2433c9d9ba331f1322654e5b8c12bd2f15f4164864
    ]) (by decide +kernel))
    (br 127
     (chk 9 4 2 2 4 18 (p512 [
  0xd9fc7ea5a80962183010c118dfaa720294af437ac4b63f48fb24b14da5c648a77a9195063ec75996f0f19e8a76386159ac92c52eb3a19412525896e5abc62773,
  0xaeb0567014da5c4f6aeb7890a529e96ecf29e9e93d7aa9cae9e27aa7a9b8199680d2c3f9014f44f65abd2dd7629ea0c64475bd3f14f7ea0223890962851ecc12,
  0xaf4de67c057627acf27ea716a53d577ea063786b4cd9e89aec37acd1629c818fd89913678f558aecf63c45897a67897b04c73317a50653030f55d93a58acc7a8,
  0x29d493c464a828525a9980814a6f18cd250b34c513a5f54a508cd2534f8c862a6a5ea53332d65a3048528682fd2325e8b12071937a5af51ea9e9195e831a948c,
  0x47ea02cf4bd1655d8eb311e53867a7b4f47d6314f5fed298d5d6689aec78a325dc0c335625e8f5318f54387aac4a73f67a3f453c655d3c4538f135a65418f921,
  0xbd9213f53daba3e40
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0x1065bd686969fa32445a3ec13c5670f0a0a2e0659a9f378890353c32e8b59a06c91762a4f10fd2a59288a2d664fe27732524d996176f188c3c3259e31cde3ab7,
  0x5e9922d9650ca79fa57acd1302f679ee1fa3f59f33658b7962c959a5c090dbe02c916a90b3d67378ea7c1e2325a99292afd59a263344abf513b98b532cb316cc,
  0x3d83f5018fa5cbb5e842a2d9f1126e25280bf5927ac75672f0abcf4d67b9019b8a0a031f2c4a71414de3e5894ebd2e6cf598819036499f374d8af2a450d2e549,
  0x899b2cf12eccd44d2e2cd13b9cb4242f12429ea2d67378e88ca5b294342f51f7e93f1e280cde3a3c622b34db3c2ee3a25cc6266cf89864bf4404f58f94e14ec7,
  0x5162cc3c56664d7f10e66fd658bb2cc59976b1888599629ec04cb93d928b3a7a4e242c5d3ca7a7e29aeccb4b83d8cd2c4b6b3b982ecf729a5e66f12022ce9e93,
  0x4335fa4f44ba66b9b35e2a58f13f5339688ca9eae8c917a4f519b2c9446a9c2dd3e96264a7b9bf466ab56612d3c48981a66c112e59b2452e0699966cd2d653b1,
  0x162b31664dbf458bd459c043d61e4da9c405434b8b39bb2c2d8202c18f962b31ec80a86cb4b941282d594eb58794127ac9314f59baf
     ]) (by decide +kernel))
    )
   )
   (br 151
    (br 89
     (chk 9 5 3 3 5 15 (p512 [
  0x4a5b8b68b5389f7bdcc8a879d35095ae3e53dee55c8b11a51bfd1153a5e32454f718264d3c40592a694d7fa3ab59688caf4a50c95252153ab70112764ca696f5,
  0x223e896699c98a0240612ff33cb589716c52a12c97ec44136c92852d66c756abd19a7e89716e3e4456b8084bbcd624e65231c46bcc3ce9a9a86099a472225b1,
  0x8fcdd414644dd198491fa0c06ae488a14648092e98a9d417e85393a8abf501129455fa3fe0297608cd5048c99266bf5ee12e29d9aff44480cb57647c44b34c92,
  0x4bbfc4059a1ec6f26592202cd202c9a489f19e4066e7eb345281b80a6ac950890b24648c9a0983019689916ac933425d929bd74648c9538c92c683018fbcc9b8,
  0x75366efd26b098e852bf47ea3e96b34c714b1194b244684f8b6fd4b53764962c1162325094065223e5d8b150a5a4056acd14e29d8e8fb26e60a7406a6426d6c9,
  0x7b4b480a5b291377e8f684901d398e29d6b080d56e64b9a
     ]) (by decide +kernel))
     (br 93
      (chk 8 6 3 3 5 15 (p512 [
  0x321a84845d94b178c4d2e3c4b1379eca9a1207c7ed4c1d93662c9b0fa8dfe67c671dd8f29cad8ef331163fccfa3c66a9c4c2958a60860cc75b8899aa37d8deb7,
  0xe3118c8fd4751119a8e97288bc65a136f112a54d4f4a5e33344c47a025d5fa54d4f99a26cd7d83f509b9a8e96cf2a67f8cd19ef14b4218d6538fd1323eb359ea,
  0xfd16529c9b31c04a3a6d4c7d88ca84c11820954298d2e15d1f01668a9a26c12672d2d5fabd0f144c433793651ac4519335094a142a34ce522aeb58886344d331,
  0x2aeb1cb51f19ab5101adbec23e692152e7d94c6099a2d49a4282fb07014cdf6a312f1315b1194ba96
      ]) (by decide +kernel))
      (br 91
       (chk 8 4 2 2 5 15 (p512 [
  0xba9a8c44488d4d8333ce61ad730b6cd95b47ccf5ec33dfa96c866f1151d8c0c556dfec1aa6637dccc4454e94929629117e9574a52d3fd1d534fd334cf518df13,
  0xa119e8ce36967dbf453a22f5948968f1315375a942cf1f6ff8e8332d4fb21a3c5ea314f17d91540478a2ac52aeb99bc44789facfc1860a22f13d47e94d7fb1f4,
  0x3346788e379cc430fbad8fb538f130484cfd0e53ca7424a7a129bad4a16782dd34a6a9cfb7f9193ec7f99b2d1726699e14e
       ]) (by decide +kernel))
       (br 77
        (chk 8 4 2 2 4 14 (p512 [
  0xf4990c9296032d3ed12266fb1934158b356a25a5ab34f53164cb24608ae193093ed3b8317aa7a027d93d84b3c4f5ea678f550ac47e89d4044ed756aa0c7e6ef3,
  0xa780899bd54126701868b1404b1c661297648142975e88cccd495293217a58a5d3f7ab0447e022151f90901266a4a5cfb6089d3d50184b2454992528ad92e8fa,
  0xaba975293e4c8fd7dcb582212c9942970cf9f8ae3389d2965acd1492a52ef55e86f0de8b09d33d7a5087ea02cd3067efb12914e99c65417e8a912c872c5411fa,
  0x60858866459424cb05fea30fd6099a19294b3c7899a324cd11a9ce611dc59fe6314f8e89687ecfbfd4c7fcfe6651bec4352e28cf50f545942b1a5c42942fb04e,
  0x454b178b3c9f296ff23a8f91f2847ecb4295e311
        ]) (by decide +kernel))
        (br 101
         (chk 6 3 2 2 4 14 (p512 [
  0x356a5554f4a93d4565223d5544486cd5838eb3de2669eaa31f67a8a116a12eb578c759e1cca37fd4c25c4b8be94b3c6f3fea6c929a2a70d55d1522b2960d9f33,
  0x2642965a589f621c848c54
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0x9e4bd3e662267b3cd4eff51bec7e9093f59a2129d2c58e324fb0dc4551f404a17ea5c2e5158c8eac75390923264b1c73479014551f1b45b09750bd496b353ebd,
  0x6850a5acd25a3f6529f9e7330cf24ec54cde6648c589a7c142c9898e679a9d163f4459e45898a8529c62862a9ac12d6032d0fd404ba4088158a844f7068e8788,
  0x11125ad562335113c5420cd4bc27071d0f54b52e55cc52032d20262b06f55a8cf1ea4c8f540c04fd508315fb5d405418fbce6ea314e33ca74b90920535244fd6,
  0x65a1eb090f5ac94b013144b98a4f9726b29d6af32027e90196a3225afd42652cfa58994048b2850908b425e250b1417c8b7ea124f48b3f5e2b51013c4cd18d6a,
  0xa9ec8aa1c4a499809524550f192d562ff050a1ab12659a535493f63214b010a57a9417eb065af34b84c96b1f12921d1f6691f07de25aac41dca16084ea2ac131,
  0x4d6b1d27ac2a92286a699ca44fdfa9aafa509621fa8ab06531914256878c44fd57533608fd3356b2d05ee66358f6f13e9321ac3d90e7d14c998096a2655323e8,
  0x3f5e296ad6223c4cd9ab044a51f22b11789e67a8871831f7fac43c622809013f5e67f87e912cf45a7cb61ec9518a3316a62a6aa48fd31512752840eb11202a15,
  0x35663231bf54a678538093d0b5528c6fd33c3d8a701b9a5d4e8b19a29d6b53de221d42222c12b4f62032d464872327b7991629e4e6b28489d8e91af14b4408,
  0x32499cb5fa0ee42c260252c7709d454de2b9acab864a943b94d2f33638c524e57202304c596880b3542cf06e1825ca5eaea7ccd3e314294c9152a121603731ea,
  0x15b0a11927eb06124b464a826b63a5c3d5923d44a902c94b83ab248563a9c668a15754125a58b352e9f22a9b8c1
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 79
     (br 127
      (chk 9 5 2 2 5 15 (p512 [
  0xa9f743c1825e5ac52c4334b796c04fd0b178879c74f19696c2c48525a6b1e65b4bd5c7d9321e72d8e93d2c6a74f0b91acb116cf34bc7c4d4f12c51d4bbd666a3,
  0x97a196c1e34152931589334b8f84ca5c5b1e2fb14b16d6a4326a96935a9a86a5c7c7882c52e3b32c78becea7fd590914a3b212629e280a2a424fd6156f9ad2c9,
  0x7ed4e969b157799e23584b58a7d1eaf32c4304cd58a652e3c4b116a504b57899b150f1a094da9c069652c3f96ba5932f150df61f484a865aac47abcca6a12928,
  0x99a335ea2d61315818a150d9644d337d85b96acd16a78beccb80a2c649961fc80d3c8b908b3588649fd01b98c9357574cc305155a94f732d85a93392b25f6202,
  0x6a14c16685a8c62da14999e94d90c052e4f49d2ae6f07f8094e29cb66339acc1bcfe2dc3f98c9d1d4b60e62d9414252ec1799f67b1fa52cf5335098a94e334a4,
  0x23e47d733186b18cff0314c5395735a8644c21480c84b689ad478a74fe334f5282848f5425631f25a3d4fe589e3151fa3f4f58c9e29d09
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 18 (p512 [
  0x39ee6fa9878c0c2c56a1ed3284a8c50b2c29a061e32125596206b551e0c12a668ccd62024c9eec9598f67d858bc547531014ccfd19e35962b51132d66bcd2f1d,
  0x8a314fd3d65a2a422516cd3d66ea10b5255137ebede626cb305aa8d034258a136a54259af35b8cb2021ed9ef109d0a6af0b52bd929ba7bec4d8b35a93a2cce69,
  0x30b6a32585b3d878a86a32cc32566a19fccd9b9ee26b73ab8a18a3b7ae7371099bc9c4d56a6597a5093757c1893b35092cc3f6225994a5ecdcf50cd80a432d1,
  0x2fd1fa66902a13db14ab8ac962b50f32d66a5e820759ea3eb514ea145496ccc8484853784a1a9cb3d6a96b344cd2d2763e5388b62bd66af305196cfbc38fe117,
  0x7a06132cf4052e22c7b62bf422d825ebd67a23e58b064337889114cc685112be4e99c542c4bd172b3809254b5093f542cd162889823f5f611b0944421c051613,
  0x69e21cb11dd43012d58a42446a4ea10b55897abac6462cb5ea22c5acb44f59efb25a9716a808b7bf5f6c52625ebd49c919534b2bec60a5dfa9687f81a1211fb,
  0xddac8f9621ee58a02aba5d664d8aac7c7b8f76498b015ed4c5ebd43d9f6b715e564f64d83d2a45c9013d9474927aaf147330fe9b529272027ea7b3712f2d6683,
  0x318a7bf6e73d788c118ab58085a95afd8ca8c0d8f13f8314cafd29a3166a4aa722b6a7b14b7a9efd182959ebc42aef15ac65464ac4258a18a5b5aa8c97459f64,
  0xb150cb9ac6486064f59658de28b26c214ad31acc4c88ab156a24337157
      ]) (by decide +kernel))
     )
     (br 121
      (br 155
       (chk 9 5 2 2 5 19 (p512 [
  0xf6b2c72a4ab98329f5bc598527a537065ad9555a48b130a5ba72bd9988926d42cd809822844256e16b3d6094264a6263bf50102719ab1519ed8a4e5253163f41,
  0xb3ad85ed84f5c1c053363c74c49219e8bd4c5112233d22293ab2a4d945ac75fa3162bc856b575314944da4af58f84f4f584a8d8b3512e2d67a21c7ecf4b11253,
  0x96254c056a9b2cd7a555332cc8929e175362d513013f542242a95265a25acd4f4589322931144852c05097d867b34fd50a8d8a315ea147091664b47d9424ca8c,
  0x262808b651e6c7ed948099a12f01437061425ab3546b19985b9f7594c41fa45ad62264a62f519219b4f7dc058b4d0b7b7ad65c92b5a85cc04b1ab880962988a4,
  0xa570b128d57aca960e709c1864c26b6f51622d2b13370749808f52c4cd19a98c963e22225d0347d82fd2f5251f65a94f4e509a4b344d842692b15abd67a2136f,
  0x7eca11a97b5b047d9463d992c57e96b16222c9ca8ed61fa84dbe9eb57acf462d89594cd7e886a5ac12c492a5acd22229498d55657ea5a929b4a5a5a869525899,
  0x1014244655b0d23dc048cc7c7db15fa465497a88697af59c95b96d6447c5ad959e61d927ac8422cb31f65aa3e6050325cb514fb7b02cf4
       ]) (by decide +kernel))
       (br 165
        (chk 9 5 3 2 4 16 (p512 [
  0xcabca7c947ea627ac64a7cb65222a9ee5cb2dac3f62b8f19acf07f275fa7a8b53d6d7270cf669933f9a8b11825a97a2f62a66bf49693149d5b5bd3f64c0682b3,
  0xc53db242d4814387e5dcff325253067f992c5254f6b1192668cd57af603410809b5199895e5a8fd4065a4e52527290ad67e65d3121298e3e4e3d5014c5394f49,
  0x53a2c469f696a8dfa49cc54652d7acd451992146b12f62a9488aad58a284c11833d2f45e99b151322123da64817d96a2a5925eb15fa4c42e58e5495e284953f4,
  0x32425e5a7da8cf511540d82a71ea8c9f696b1c6493f5288aa8572568fb628c956deb4d7f9ecab96a234fb518bd3255e33c53a7a94b24a14b43d88aca58e2aec9,
  0x539315ea40c3d6b6af33d9a53c60b1428c9760992fd15ef5968c72ba971466395efb10d4ad923d436b24c598a5b572ae17ac93ed2d14ea17e95d425eb27a68cd,
  0x24ae17262b3ca72bd1b0113f20262a35928cbd652256968a56494e66bf4c5c0429d92f527a454cf29dfa55daf809014adeb4d7fa2ca7903314c926251a85fa42,
  0x659b291f653c60c64b13ee52ff1fa3f4f59e92506b67d5e024853140480cfd2727a7aa029fa1a98a354a484819f6648c50a763a9499508a4d3e5afd18a668a13,
  0x484fb405252628ca3427ecd849277da32b125a3ec81a5a8d1f6c57e9ea2
        ]) (by decide +kernel))
        (br 75
         (chk 9 4 2 2 5 16 (p512 [
  0xea943d50146a831f1f62128d475facf0c99085ab24bd318c167bfc5a8f547ca160846b24fb4b59a874d84f0b54d93a26d4a4c9bc8711a8e896a33577eb3d1733,
  0x80a427eb3e9a2026ba0867c253d9ab35f640466a02235014c95f0919f5d24e94a3f4164884c051f575eb3f19e264cf669ea47d8b3ed0e4b51911a508d2c90d28,
  0x96d063f5b2024d65a5049ecb44d6327f96a9693d234def51ea8088aa0309a085ac065acdab896b344347c33501599bc80b3e4f630b140487264ff6684cb3c65c,
  0x5a8bd31cfda0cb44da825a8909fb3d088abb214ae7a27af59893d5966a15e58a533d21b314d682c90a4a9b01ae93d456822d59f2dab931203494e4536ef2d21a,
  0x59a4057b311114a489a42c99ea622c5494a5ea4251580c646482537764cf48cc55fa49c336924c9313351fbb9fec9466034119e4c866a64c97a880c74accf535,
  0x1292433526a33d35888b1576423d6533d2bb0127a4f5494d
         ]) (by decide +kernel))
         (br 55
          (chk 8 4 2 2 4 13 (p512 [
  0xeacc29cc714e95648a7509ef36334669664a56f3d2033927212c7b9ea9c8e884992538fe9b1927ba0d6ee63354913c595417e8cf4cd9a4754154a6c99b1df74f,
  0xf6c92caa0c648f91540566b527a48632968cd8e8809fd1f202a7a0dceae7da6c8ea8221f1e3fc32e99a2e032d5059a19e8ea82b725aa091d506b225afd25af59,
  0x19f9b35adc8ab3e89846b251d67aceae8b0898529fc6b47ccf6495b19a90b051350acc242a16498ea7ab9ec46a829598f58ee63d4fd165a688d1a5215992947c,
  0x3243b638cf5756cc38692032d10164d06ae47eb67f21c59597598a526466a029d233152561da3a99867ad4c9
          ]) (by decide +kernel))
          (br 160
           (chk 8 6 3 3 5 13 (p512 [
  0xfd277d966b11393d96ec51276688e62a1a8f856d6616cc744b365ac913d64a645899a25a7db3536136cd59af6e619a8b0bba6cb35a85cedf754cd925b3170f01,
  0x7b730a95193d6497a22d6efb6294efd25a2dcbe17c8b629325e9922bc4b53957e2d274fcf621496820542b12f62a2f50d428af2f52acd448fb2349b2cc9ca4e4,
  0x13d0af2862a28c60a648aadd8a2f44d9468d2667923a9aa62a14494f49e7afb0b38a9150a3ad9665bb9ad425299a4efb61d823f88b2f4c9192459
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 14 (p512 [
  0x4d0d2539b7965474b2a3ab5add3c3d88b2d59216acd5194f438c716cb31663e9ec8ea2dea47b988e8a95245e94b4da7a4ecd26a4042b33db7952c1a7bf5f72d,
  0xca94d669e2d4c9193215d6022029b1ecc77a8a92c6a319aaca6c67acc99b262cf37972672b5b8cf203574ac9ea92535ea66a02293578ead4119365b893cf5fa4,
  0x9efb2625652947dea2f60228cc14d6664cc8a84451a518f73d0879eb269efd7d819e5bbf67a47e6a4850123d5c295277e9eb4fb9c64aba663246498ab52f69a2,
  0xd367b11d6687ed6d7534ec78b7b7d24d610eba9fac53f866c247fa534999a8c998af305913fd31127b98afc7927b2c059a40531444ae8c13255e64693297ecf6,
  0x599f01bb9fe9b9f818b3d94a6aaf5ac3f47e2651680d8e4e2bd4920240531bad342655e25698d95775bd646490e589152629cc753366a6c2b6cd5787f19c66ab,
  0xa87f10ea73167a8b23dcc27a5ec06662e6bbabc87266265775799e8b10e3357721e02584a6b34c15dd6233466a1cc15dd32a3159b790e3f59e17acf274acd343,
  0x78cd486922c559baa6c6698e7b1424a84eabcbb98e8f3d90e19f3d4a42767b014584a562af5249e962b333c9fa2d364a5392529cdbe9e18e3d4cd599ec66a1a9,
  0x8d25480a66bb8fd44d1a8b1ccaca7e6
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 127
       (br 165
        (chk 9 5 3 2 4 18 (p512 [
  0xdcf478a7b730b8bf66266a5b6f0fe65936424fd5188e29a64bf52f8f8f92d4ac133193c4c929e623265b1f7a9570cd2557abb12d6499e9b2825899e9ea8e0353,
  0x13215032c5e2648cd80cf43c53151a2664bf6836b26a84a929c8fd9faae4b5312d6a0bf50925a5d937af2324d97b3f1925cca36597b7729a7eae69aa13579e8c,
  0xa33de6c5383ee7f7322a669ea8fa1c439e27da947e88fcf51578b3c4fee6359f6b751915899154d84e54689e155d4fc9f8fd3ee629cdde9a4a48fbc452c04949,
  0x8a7a7a8c19aedea3f5013d41cd823052f034d9ec1e3133aa525190315cb744ede504cb8f8425464bc0d4344d9e30ea75bc379fa9aaeca18cf2dcb6404cd3d52e,
  0x4bb25a2ec655731578a947d89fc0d2d455e216c818b6f17eadd161297ec0d9214c9e929589321855358b2d4f4cd5289eca54d26466a9686a38094f5dc5b935ae,
  0x52ed620ae35c0c732eca3bb86c50a5a16e58a9a69285e21fac14b4948b6f110e4244b6865b3ee52b71f61f735504ad2531578ac44683fbec9978a954629c4bae,
  0xb11e8489ea2a6491594adc9745c0cfb14c5a9e23c509284165e2b19a9290ff3f5bd0e1e2b5117293ed6ea301e25794a7a8b819f65d946146cd1f7153d45bd473,
  0x8b2ba8f17ab7aec9
        ]) (by decide +kernel))
        (br 61
         (chk 9 6 3 3 5 16 (p512 [
  0xa1e44cae4c13341d4a13e8cd4ccb490a7a608c1b29eb1920651982182fd336320da9996b3c485e27aac576243031135d9f6a5458cf64847e067ac853d3ed3697,
  0x2787459f6206c14d9bc96a7a6793d284ba398b94f5138aa3a1822654a75285fa2c4679faa119e52a1467cb59a2c5211155891a96b343a99aa580899206a1ac5e,
  0x94b258e2e4c14c884a02cd3d42759a3354a19d6219e4c91f572af4fcdbc4425016689930453b354a3c5013d562a15d890d042364c5b40d430cf3247aa075759a,
  0xeb364a5a4fd6ef5c396c669e2358c13f9435b860bc46b52831d9a29d47431925196f13458c730536fb1926084e9835753cb6304fe46433ca766b24e62c4404a7,
  0x59a334fd4e85717c2f99e733e8c13346099b9f5387ea5ac96391f33c4d5e24a63f0927a334b1a199e4fcf123632a7518a728c8991f2dccf598a151bf46683fa3,
  0x3c4a11f56f031cc3e933130b733d9a8a8c72d33d19b2119266bd54e324c14cacc25
         ]) (by decide +kernel))
         (br 169
          (chk 8 5 2 2 4 15 (p512 [
  0x98b57d8ad4bb24bbae6f59ea6c809fa3367a89901534fd1fa58cd45a9631d16a7e862982f122cb46099a4b66a58c659e33cb126467bf458c2496c0460a6d0ea3,
  0x68f119b788c92e5fb3d163131eab9a9e8f982a719e58c58d3cc13fae663a1cde334a71827e9ac4652d668cd7eaf45c59a5eac52eb3101475927a8cb2dc5487f5,
  0x31cb5848c18098d13668cd628a5505191355aa831326a5298b3d7ea5c1339fc24274fb3992f016698a2c5ea8f16a5e9623ed0e6685e99a318d7573ed1ecb1e29,
  0x16a47d4af1404b10f19ebd43ed12608809bd4a5b9013d47dbc67a47cb789a9c5899e9688fa026f19e
          ]) (by decide +kernel))
          (br 205
           (chk 8 5 2 2 5 16 (p512 [
  0x10df1911f37ccc4bc0d76899f6066a6299bc652cf3ec98a664fd3394a1c1e25bb7a9e5b8cc53a66294fb9480d46253574ad3f15758c974fd673d4cc67a8d176b,
  0x589edcc3165a9719a5ca828710eb7518b75cc252c96595a2b4fe33d0e6f2e64706f5897a9759d3c4bae69e8569827e9bc98a7a97ab9292c6b9cf69e131504def,
  0xbb4b8ee3999617a81aed1e40cf5266c9459634cc5adcc92a1299856accbb8e9bc23b335d83367af151a5d9e1338eae6a096d6f570f125afd19a5e9cd735d96e6,
  0x7d8c12dcb19625b96ccb8f94699d0c15cb747d7619e972dcfb51dbc44ca6398fb40c81ddd160cf3f96c975985b464fb51cfc293212f53d5989497ac12b459a06,
  0x2792e
           ]) (by decide +kernel))
           (br 181
            (chk 8 3 2 2 3 15 (p512 [
  0x2d9a874b9137dd045d88c88ebb324fb27e56d3f176c5789927dcf46693f518f12c4a32dd5b5d9f74127e222f1324fb9ed3e5225e560fe6397a60947294ad3773,
  0x350e972229fa26fb0a32f8b326cc6257634cd6e1773311359a064793757378b326c4554666a94326de89bf50923e589164d8cd2c5766f13d44e2a315fa4cc6b2,
  0xa533d67a8de21673d445132276522a9e9134f6ca3351328e5228cf588a347aa7a88ac63222a58acc8b27ea304cac51f599364fd4f51ca478a327a859b24f134d,
  0x9b12b9f93f4f56344eaf19266131a4ac56527b4d1771dab89ed5eee6f29e58a064d8b116250a3f3306953a3a58acc81a2659a2c2cd6267a6ca4a9e314b1334a6,
  0x2ae99a2c
            ]) (by decide +kernel))
            (chk 9 5 3 3 4 17 (p512 [
  0x9abd7d89b8fdbc67867bc5135d90e40d363d4cd51cff0e2c44b95d89bc4519e264a6c948477899220267a5e7e28ccb1476f9ad5cfb56c3f87da3ca365d0ee783,
  0x8b149446aab4962a3a1ac76f7d89aa3f031fb1301b5d93646451c04c628d0319a81a6610f463367a5c8f8331768d39a660a329d5c8cc7d2f633ec898a4a84525,
  0xb1a1d4644c9fc0d164fd571035a83631adeb1aecae8f14c59e3d4cd9fac6a38c929648b11ea90b04bd3253616945947430a1a4884b357a2caa326cee09729cc6,
  0x3d460a5a8e8854752d59b34aec4d7a14f9099a5e8a799aa535aec538bd35976b30fb62a8d329713d679621731d334b133e66898532241d8d62d54a4c98cb7af6,
  0x55dde22e56a314c130a8c3348590a2640ca74f513335fa50e028b1829b528cf4b4c50a7599134598afd0a78fb345a98301648cd29d030c131642468c99ea95ea,
  0x7a8d99ae6a1d3df66f19a0b978bf6222e4c11e2848cd5d8ea4d885305173546844ad45c8bb28d9a56a363a2d44a5e28d62826bc4c14048529e9ec0c5c9824d48,
  0x593d27a3353d8ea83034ada31e333a78c919253d3346b3521b18a0967634ce0233c324fe6786498e609fcb6b344d0316a29f1953aec649829bb988b4ac2ec9b2,
  0x43bb8bb65cb2a52a0dbc66d0d7344c66a8e7e2b7652caada125ec74b2ca421239d969aa0846ccd476307f2dd477307f2dd465dccf45d0e9efb17622647936f1c,
  0x521a7a6c5bb3e3f93f08734a3ab7518c1324bd4da9cb77316e33cfe3994e4d8b728c9b2d8529a380a8cee3357a33c528fea3424cf946a7a1811e53bc4c745947,
  0xb328c335925e957899310b364cff26fd40451ccc23d9629d6651d8c55e062cd2bb1a66b71664388f27a6090e9f8775ba8c4f4feb318e6093d4a
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 91
        (chk 9 5 2 2 6 17 (p512 [
  0x8c441766fabb2c78992818677da7e878f5406229b08794ec9668cd548b919287b34e6b30b5789ea3161ea3a99295bc2f54e2a6a74dd52b33ec2f5669b4ced71d,
  0xea0a4b14c156672f53f462ca47ecb61ea3a9c4422e7e1fa7b13daba7e9ba5acd2a56640d574544799659c06868995713d50d6a66cdc509e32d518fb3c4809ea7,
  0x51a87373ef0655c631ac790f53256a6095e39a069b23ecb1f63d4b51ac795d95e43ccb3997381d6426e1eb114e7dc4c3f61e60acc2528fcf52d7885567294bc5,
  0xa8e963c4c9207314cc426e73f5bf0f6b0fd5dbec32cb364a5a53d430b378a023c48f3d44ee67d93d2cc59a868b0b1ad5fa3f612a39b92b03c6b2b286b58ad4a1,
  0xa7e27efd4b69e3c6137310352d096685dd3c40de34b9294f40e5a26cb31937324a84d2dfb53064c0509047819faf19e827f0366909a9acc1319ed5d153f54f78,
  0x3175713fc596c50de27e94353c819433f3dd2c52d6dab
        ]) (by decide +kernel))
        (br 142
         (chk 9 5 2 2 5 17 (p512 [
  0xd3c4ac94a4b48566aeca725a142f11bd2db9acc2cd92968737da6c3352d4b98aa380878aec42acc649f65d966f70b92cc59b349b789ee62a55130cd78a8dfb53,
  0x80c45350c68abc4cd5a85aa23013dd433751e0c599332d5f61624aad4a509e9ee6b424abc35969721a436e6b3142a7176649669b0a54b90d66a8de21bc98a5d3,
  0x8f6589e8979fade95911a1aed3327acb92153543254b93252eb9b2de27d9332423f54399b2d739b89ebc4fb53878977574fd3650c44480c26ae9395766a5c132,
  0x8cb64a5eaf431664d8565294b94e66c0c66acde33f16556eb2335019e864a22fd405092f49697acd09e66a7e3367b73203935996f61cb332c65bed25a1cdc4f4,
  0x44cada6292a5b394d480886d5d2b5a593789f73d0977e9f68087e9969712f6f4e42e27266a5a9751810a819fc8f29ccbcdbc4404355994ec91462e596484fd96,
  0x8aa5c7b2ccfb68e9f03
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 17 (p512 [
  0x2d4eb37b5a8c9b2cc6596695868cb14c25d3762a8cb38abc56204a98a7db0606a726cb31fabb1e256812f735de9e50885284ca1f48b44bc49095b2d62a8cf711,
  0xb39e8b326e5ac907f5d94e32c59aeef744cb62074f13c459373f1376b60df6286cb12d4556ab39b95eca272fb4dc51c553d26e5344d4ea81cf5467d8a532c25c,
  0x1228c4fe06a1bec36cb440cb35c9464648926f155a8c12d4a19464b4290d2d52af126e28ccb1964761c47cdde2509f6c5116789f65a89bbf64262a26286cb26c,
  0x1ef0d1431516a519eea52725a5391724ba6a149e9122d73d2256a94a55e2152fd2d4a79eef127a89dad9240c8f0f740ca578a02a362826e23cf546c522651bf6,
  0xaad5985b25c3298a92d2c669031950162922a114b61d9a4f489629032852f1f11f7e85b22a528899aa344cc7c80a849766c65476b18b8aaaa29d6a4b851cdd3f,
  0xdc94809fb2d1fa4944ba953566c6547530f10fa7d972fd1f6ad5d8f13347e9195397625c1bc978cd5cc68b818f199a2610e3d97614af126ac9818c95ebf4335f,
  0xc9479f643c9596538cd13261e4a49696fd44c7e9e309598a58a5b052afd15a3c50142576cd17a59859b24f1a59f7251e225cb3808f17da85360ca4bb3484a844,
  0xa71099aa2a80ac58a2251f5290122c65ab34f9689fa9efd24a8a89752a6acd8ca8c929e23347f18266a553511f257e8f1848478fd4a88f528c52fe4c47a841fa,
  0xd3d963043f9fa3f58af13362b431192b59a3f59210956b34c623463254334fd3c5928cc945ea023c5973d0f17ea032dcdacd1311f7e90326a408971f53d9a404,
  0x14b1317eaae8b19a7da5abb1fa668fdaba9c478cd53cfb78866d3e5a615570586b2fd7dadeabc0d1618c64a975747c3c4c57e
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_4 : ClosedState 218 (0x2000000000000000200080000800000000000000000000000000000, 0x22080007ff700000000000000000000000000) :=
  (br 81
   (chk 9 5 2 2 4 17 (p512 [
  0x931484a5a60a6ca1ad86096c6b2e4cd29a50d6e963d44e8a114b15465eac1619152bcfd0cf52c6433e127ead4cd658f52dc32b152e4c596d2c22deb434e5e337,
  0xf9424cd48a5319608679eb090997e8c28ab0454cff84a32cd5a819b0c7eb0a8c96ea12d4ff186898ff3c8f9454b7508ff5ad2d732d18216d6a508b5182274d8b,
  0x4b33e5e1772f3cc5bbf4cb50897a26f1284cb3cd9a2749a9358fa26fd314cd3d47fa64a09fe5654ba69499795f30eafa6d3161886b0e26f103f5e2a5ac8f19a8,
  0xc353526a4e89b619e27cbd5821f34914aaa8b586a7a9ab0572524938cb295137ea359a24c8e96f1f2528ebd4c3297131fa9aa527cb2d9f1929619ccf4a5fa44d,
  0xb4b798509ea831fa84a722429cb04cd3c69a3c66b4b6794129662b4689aec78a6c52d3652de62a576f57fad4988af47ccb0a5a58b6a0b0cf34a41e2a57ca525a,
  0x5ab6a0c344ec745dbfe3f1322a0b6a0b05fa1828aac48d29587788c10f1af860d054da5d6478abe0fa95ea1ea8fab70d2e46688aadb0d294c12e6922750d295e,
  0xf46194a9a9dcffa58fd4746352d8724cc9bfcc3b3e3e16d5f141295822dabefd07322587437a82c5ea50b06a4b3c3ba3ec541aec41a722da822834b20e1a574a,
  0xadab46b26dfa4e5153f49b9a88d86d2c5295f9794ba196f59d5f0ee3f8ce9b50d82f51153
   ]) (by decide +kernel))
   (br 87
    (chk 8 4 2 1 4 17 (p512 [
  0xa87cb2cbb9ea26fd418f927cb729a7aad62b2d04554d4b54958612b7218c949a861f2908b184b24cd1063149d1830964ab68ca7c285f227d822dcf98ac2d9737,
  0x2cb9a0c545e9924345dbf4f560850c24fd255f23d47c8f9aaab632d13a6ac309a58aad35612ce2a4bb0ce7a89bf48e9f25857294c86be32486942f95844e90d4,
  0x247cf53690a4e8f56085f61a47b056a2c5018c8799f2c93048fad6908c9b2464a335f65cf49517abb183137ea0c7a87aa0de613a86ac5960449830958e1af34,
  0xcb744ad458a0266c66134b0f5305968fa2632c3ce1a4ebe513060a9b0d275e689ad4b6198f5336322546496ecb24d131f2bb17a337e91f3d47ca525b0ce435f1,
  0x9f19af90fd86a534164c7e9132c4cd4852960c64649393f5824ead46489b2d6428c89b2f42c5e6f51971f0c565885bd516f912a3cdea3c
    ]) (by decide +kernel))
    (br 147
     (chk 8 5 2 2 4 14 (p512 [
  0x14254b94358262bf516cb618fd12c7e99abb27c95b0d7a176294cf18abba4bf62631489324a520237ae464802d868b659ea9d79ad41dc56cb6ad306963f656f1,
  0x386bd4af964c61b3c5da925ec245e99ec3b37362ec65879224a745a265db0422d965db3c305927ac2489996cda5c642967319abb678cf454a5a946498b011923,
  0xc332ccf2a694d055513e3d5e68998630c7a9e5214d51321290d5494d05fac13342d6cb3d4b9334730935e98619afd4e59ebbc
     ]) (by decide +kernel))
     (br 93
      (chk 9 5 3 3 4 15 (p512 [
  0x919af9485962fec99eb4d0fd4f4cb53582f91ea52de25a9134bf26c30b5465fa8aaf41f3315b86723cf97e99616a8cbf4cd5edbc7c931a689ea635365e1e5b5f,
  0x966797cb42728e936f10fd78bfc7e94328793619f2f51fa5aaf4ce2d44c5e28cbd48c9271fc38529e2fd1397894bb5b271f4645b8fd5ab26adaf6de424989fb1,
  0x4a54a54cc36288f5c8c13e57aa118ab52828ccf5fa3048d095484b97c98a66a846797ab5658f93c4629e2831f278d2c2b536cd17a479163f4f12f76758d0662e,
  0x9799925e7a9fa5aa7452d4a9ea6ab990c64669ea2b2f93362a9094b30ca544de22f490a9689bc4b55b8b744c94b148988fa5ae4679825ec64898ba1f3555b875,
  0x29d942bd41ad42345297958d1af9276a385b2d70ea5b3c5e9495d5125ac4c2d59b3d7e8a111ac14c49a986f140466bf672109a497530509a9ac79b2127e99b4b,
  0x8535286f578b0cad9863c54a4259f13a58ff2c513115629e2335013c53539a274b22661d070e5ac8992a6723c3fd1352cce44f0eb721a849872f0f15b8dac520,
  0xde862dc52a3a6713ca5a2a8eac441b3e5f1f2962dd8a2963fc34aace467cd5822dd2fb1cec979625b94a28ecf788f147cf5089456124eaf4a099ab71352258a2,
  0x17652c54e5552424996260c543f52f528c3629270d25e2c4cd3fd833519a33562182a530dfa08958b052119acfa1bd4226f9a4a6a254fd474c54d672327872
      ]) (by decide +kernel))
      (chk 9 5 2 2 4 17 (p512 [
  0x64341e5133bbf4a194b7ea1aad022b8759c8945d2d2ba1afe2c51ef522a0f28f7ecb5e21421e57f21b044dd6a33906c309d39a3e2d7a79bbcc272b147bc5367f,
  0x4a13e2751695d2c8360bf42f91630452e8679bd6120676099e0e625d0c663cc8b41d2d2b7e842b04ad20c4ac6ba5bf4858a52b4471547ad58614acd324cf30d2,
  0x86d7e5e4b426cb66712f2de964f43bc41823f6ceb7d2c62a16830c5a69821829d7ecb58713021a84ad2d94e22ca1046a71424594f9317d061e647a86f547c969,
  0xc7432ccd7e94d505eaa58a88481c42602b722ac113e64b56182f561e4c84b3e16b516e11e5b87d822925269a9cadc0835a93b4b7e96f439081eb615a72e96d2c,
  0x2c92651230d4d304a75283d2e4c513561a3acb67861b3c6192f679127999c18664cd58244c046099e304c9a08c9a6bd61214af36694b1fa66a5a7aa34c3a5a7a,
  0xcc54fd609150832d8eec11fe30443b14b62e5269f13a9b182a77992d3244058a4edfac11fa96b35963d44ddf31516f79a5ecd85a8429c4e94e7333826c9d6598,
  0x1252809367ab344a497cb4b7a0294c859b0b14e678a53d4870a72750e90c258252d39668cf14a3ab04cd0c17e92f66c251a30e0dcf22de12c141c648a8a909d7,
  0x12d4ec499e661a9490b3c968cf29dea1d49da1aa53d433f0e7a9867909dada1dfac
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_5 : ClosedState 218 (0x2000000000000000200002000800000000000000000000000000000, 0x22800007ff700000000000000000000000000) :=
  (br 135
   (chk 9 6 3 3 5 17 (p512 [
  0x653d8096c4f2027c9ce6e54d19131304aae5d2ba6a7aaccb51d0c1b7c5726162890af2959a64c051525a4b4c91bca6a868366be49688aa75f26288366b0486b7,
  0xb120cbd7c9724058a8f61a1c438a63e5264ac60a5b0125af99487323d4f182c308a96d9a818cb39a4d7230431576498e70125a9cbe6a61f28324c24cb132d9a4,
  0x11a4bbd55abd18219592b05ea66ac536126bd0e67da3c45d0d4e2b2c11691e53d6095b370ad5e96246b1c4a4bd314cef908c8f2f56098b012628a92d10cc7608,
  0x103011355d936f5136849ea39b245696b3dd433242fc96628aa4c4da7a499ee324936385364ab14f602c31fe9c314cd49810dea14c11f4b336de9dbd5827c939,
  0xb31c9bb5925648c93e54a53668d78bef53e48a8609f3532d5ea305933d05d9274d849f2cd4a87a9f29b1f27aa4c3d59645b24649f2a50a6cdcc17ab0dee2ecaf,
  0x58459972580936c9256f9528c7135295834d13d31cb9a6a522ed8af90a6b04cb7a96b01619bca7893326a65c82ec933f8be5554f92af4b2a4a29c9b24efe126b,
  0x2d4996a3a2a69d98ef53e6721ea9b22e4a5344b16c4bc0413ac15d94e2fa0c4190c669ee32cad94a764c5252b5151f93d1b48917c974ca4d624646299b011264,
  0xf5326963049b92d3d1372e52960be43d52d60c052a262608c163bd5eec30c712a7bb0662182f78c8c332c14e9a64b34305ea66a56022f43052b154adf2a530e3,
  0xbba998ec19abd4196cd255eaf90f759d3d548f95c9673dd424a60217d15928952855a9319a4de56305328ea523e4954f52b4768610c459e4cd92b24b3972106,
  0x2ecfec1196891030113620260aec8126ed6
   ]) (by decide +kernel))
   (br 155
    (br 128
     (chk 7 4 2 1 3 13 (p512 [
  0x25792d8ca5d1d1315a9297aa244954d60a8296a524a45e962c12159a285256289898329326a1c95925654d4a5190917acb494b354a14b191254b582c93156f03,
  0x19a5abd52d2e2be98e3d586335f65c462ca65a3d4fba68a9a9b259eb046698
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 19 (p512 [
  0xe587250a17cca582f70a5bed82a7a325798e4e52553dee324f922ac1182a0ab47ba5a40d3e6789ca83194b58230454963153e55b5727252d398ca5af3535eb0d,
  0x9a3e54abd0c37ca62c5928c3274cd24a496b24f69ef9058b36127cd34649f266a955a283572cb394f45a97a7c98a578f52f4cd42484a84b54d9f6295694f441b,
  0x504cd4e4acc952d84a2a456caf53566796551e9ef98cb04a696216ac92c54d17a9713164a52a52125890acf7a9297c8f5464f99e87a99e52ac45a88f265197c9,
  0x30331d9219ec30de528f29b13a8194a3cd656750bd450883b596b0f2a17ab364a1fea1206c9296b38a4d2d67212b3a862a66a5af9949252aea99394c682bead2,
  0x2c543b1c7caca11e5855d7f8a5a7be5f632aa78bd295eb4b17a7ab354253424a7ab3af4a55a8b121c1e98ebd1f6c5302b59fea7c5427b81a690998a722c56b16,
  0x6126f5618f919b09458ad3cc8c8f359d095ea9af5065b362af922a7cd2e8e4944bac4a51f2465ea9684ebd509928f556af425acd84ae47c8f31625e92e9322e1,
  0x50425965ba5afb4662af916a29a94adcbd8a8cb4b84d95abd32c4bb25ea27cb709316e47a37262e5424b8bd64c25f2af14a4a8f5478cb12d65d9c33632649ad2,
  0x50cad4daba2c9889b5e98a9e8c95884e99319232495413257a62c256a1932915233c67a664a45432502cf5689765c244da744a4c933e132d19e2c5969cc659af,
  0x10d267f27a27c40af5596595a192f332d362c4bd325269712d32d03928b153e2a325195bcc45b9854c571216debd8c925264e4e062854122a96dc503159b0ad6,
  0x40a6c935b8b156c548a99e192286ae96b3ccb10d36
     ]) (by decide +kernel))
    )
    (br 128
     (chk 9 4 2 2 4 17 (p512 [
  0xdb0c4956dab9577f931b3c869619acb196930a53e54d799975725a3e5127aa32872aeff4b84665a9aa5d4d4943ccf952986a58f9305928c959192c15ac865ec7,
  0x29b4a9a909fe4852958894b053d465930997a5c6299aa68f344867293670fc4b21e4232c6b1264588b60996431165f24aa68f3494f9536af9b29284a8efb3784,
  0x194f853177431f69f21c485928c9f2cba7894a6b097f865b24b10cb649630917665b34659e632c90b053184a7c6587abccc184a0687b39290c9609972d17ac99,
  0x64e0631440d4f64ab2c13345ca9e7fd0c90ce662474ff0872f61a4797253d431fe623d4af60c0d4ab519a212b5334c164962a69f23e4c92d4aab2ea6c747a9f3,
  0xaa992122eae97a6d9a464a124a4a5354c6ce97c244670f035d87cced1d53423d2960c2466906a592186d1d5f2d1695ad9210d168ca425794953cb7d9ca997369,
  0xa837a96f5479730927b21609f3191922e4f34966244a9a17ac91ea8b24222cf5b398b0360841adc93127670c94f9fc798a6a3a84bed57232435ba2c7996e4961,
  0xd12908a7dc258219c5b894bcccb50d4154cc41393e4db060616ecd14ac113b424f566a0793458cd11e949f6c13e55ec91969088f3261cecea7c953d4d43d6b29,
  0x17a7fa626063a1fc64cff3b2be42c
     ]) (by decide +kernel))
     (br 122
      (chk 9 6 3 3 5 18 (p512 [
  0xd2aeb38af8c9675dd4c264ad6695f29848c91925a820d0f196092956b0c495a38ca6dee4554d167678c764c952f24ac3106f3061bfedec9a5e30329b3d0e5b4b,
  0x248691a64c65296196716792a528f4d9592f5390c723c2b287588ea7c9872a2c2a53e48f6794f51d7a59d574bd9b198a86095f192ec32ec1616327ca2a98ac29,
  0x97d05ee19a3249f33e13572328a909466c6bdcbcb09928e8cf2c709978cf3256347687671435253d7c92f4ee3295b065a970972be329288c92e94b3ca3abd163,
  0x554336aa97c2592272c118f090b52a49bab9414bcbd8a8c784ac4424bd97a1c11b15a0a76cd196274acb04850c1ac94aad8a96184d3e3230494a5f4f59ca1929,
  0x6c64c9b09158684ed6486b368e3369ec10ce2fcbc33e32648c1868c994bdd063e492c656f157969598c9eecf129959434ae8eb7e4f0f9b1094c4ff8aa3a59d29,
  0x640c64a1250b04a0a1294b3536494c15d9193fd0d2d68724b3b1f34da3842526c726c58bde5e62cc909e9e5254f294f945423d932d19a4654353f3e43bcca486,
  0x72285825fa090d2a6b6c94f71ff4d50c7c98e94850b3d4d7b9768ad5c7fab36f24aa195350c5b678c994d9e5b8712964903478f34f861b24b5464c71425f33d1,
  0x272ccaa75719b6f6789d4a5a35bcbe838c931424948cd37c643cc8c9ee8ead61a948ad22c9f2944593ea6ad4de22c4fbccb7b2d0631c2d4dead214c15090c66a,
  0xa111d51d925abdc9896286a3a0cf7b962c92d43cd7a6090d5aa7466ca465962434c7294acad47ba858255cab9974f51d39669bc37a8e14d9a438cb7b887334f7,
  0xa51ff414755519a848ff92a3ac9147848cd988f3a0aaa
      ]) (by decide +kernel))
      (br 124
       (chk 9 5 2 2 4 17 (p512 [
  0x7286555314ba2a46a944be12a5af421c6b4654a2f61290b048a97ac36392f50d3124a25e76bd7b816e12a58c131d7b251573cd2b50c5bcc47fd5642cd435932d,
  0x8792a7b094858216eff25297c6497aa73d27a51d55b1c3490cc59a58ca121a9f19a50d1d5e30229b4759df650465b04af2ed2e465431516e2ec9f32d2f215c89,
  0xad2f50d64b1c48596a5865986c10cb52858b2caf9a8cb9eb34469972515d928cb66af632f72969ea5e2963ca5ea1455298487dd05475256f24aa4bfd59050a54,
  0xecb604934b916252cb57b362b1922a09c6ad7a58997154c68e90842515439769729c9bb38af33461b046595e66d6444e2a4bcfb66c86321364eca72bd574264a,
  0xd3a9e93d4bd812ca97c4cb10ea438bb65a524a4571d48f5788d5084f9f69706a8513eaf252a1569295954725f636051323d7a284aba5cbb4eb04ab996ac9262a,
  0xf8b727d1d4f8a8a18cb528bb49c552ebd16e5261226d8220c736592eaf0ad5c8276cf6153e7a7f8bd1354997acd24a24b473a848c957aaf84a1ac9116579824b,
  0x4a62c259666a42254b0a4a3ca9289c55429db04498306cf612c75528eb2d3d96306920b165a76cd9a94932e1ab912f1064799e3badcb3a5e9351e4a2dc33a4c2,
  0x5265315264117875b8f352915659674d676cd062d062a5654f2
       ]) (by decide +kernel))
       (chk 9 5 2 2 4 15 (p512 [
  0xc93d5e9ff2d17b1910ac949a5c59e825067a2c3439692da68c91725094753d7b652dea7d353a16e3ed715e962a6c953d4aea62c4c91e6fb5bc79a5d8e3065331,
  0xcf4593d41bcc959429bab9ee32c584ad3057262d0c5dc4c9092d32572a9cf6ce3ecad32e9e0cb2ed7262d0ca0cf45dc4e5e55c52e5aabcbc60b2e322c479af44,
  0xfb079aba532d252f74d85bdbc7f26d6b0b74b53a94d9cacb3f2f5d841adc5baae7993d535832d1362e52997a845094e25e60beca14e9577fa1516cf28616a27c,
  0x2e48727cff25a7daf5422f487264b98cb045881395eb7126bdb092f53d539e88a98aff31cb95a89d162cb2b48a972c18c89f2f44c97ac1535428916e5395752c,
  0x45addf65aae453d96578ff5a865ae4c78c95ab117a4f8931f68cac48727d9627d5aa11e62bd62227412c51a16e7fc957a1295ad2d4d9f7252a73d6482b59329,
  0x1f64ea52b7282bd
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_6 : ClosedState 218 (0x2000000000000000200000000800000000000000000000000000000, 0x22820007ff700000000000000000000000000) :=
  (br 127
   (br 77
    (chk 9 5 2 2 6 16 (p512 [
  0xaf4b4fc51a5e5ec12d65abb0a12b53d9290a4bd2a27b258a92d1465897b254ad212aad394b4869a9cc55822942b51592b05e217b096486091d64dfd4b28d8efb,
  0xfb4b0675b94b1f13a589259fc8480a3e9dcbc8a828d4246a3f154269647d2597b05e222a4babb2f4f44851f518f23e62a52c519f2a52f52e11aa6c55097883f6,
  0x4bbc509648ad2f48ab0c4ed823c4863f04494ec360a8c4de2a8f08929c6494e325128a90dfab7a59652f48fa3a56b24a11096091d9fbc5630305ba2a92a773d1,
  0xd7d2f2d24251557d16979bc28dfa58cdc108612d46f03c6319e5e962272d88b4eca69760bcc4e8a74d44c8895092efd9088b78a7a5e8a10ee53912c113a4c512,
  0x258ad4ce4dc0b26920451a596af15183f15c9316a868c99b8cd1e3f57a7f1461e3154344b4c93c47e518ce962d506c7029497868cf4dd4154bf59228c95c847a,
  0x19099c4554f436972f13a84a423f44054fa5a4af11ea7e9155a94b78cb419d0d47e963e6433760a8c52dfa788c12d460992fd183011825abd6ae212c94547a8f,
  0x9e5aa7496c04304f28f07ec75090eec
    ]) (by decide +kernel))
    (br 93
     (br 151
      (chk 8 5 2 2 4 15 (p512 [
  0x286915808894353d7e8f15a8b1cecfb3056e5ad8621280a52cd58d045a9e221a8ae2ec23ee8ed791f0a6ab68925e12b5242fbcf85ac35090f161d6cc1a5e9f4b,
  0x8365525e224c475e35b54d6e1f2cd25365588f92a6a6a8e96acb1d1f3295ebec2267518c994053b508998f8534bd50d95017d880b34fd96ad409949a771378a4,
  0xa64751f318992b52609966a2a9358a5c19cc7498e64584ca94b74ec334a522d12a141880b341be268fa9ef12531523a86adafd0ad1279b848f97eaf52f2d1131,
  0xa514ac50a624ca75293b4a494b15079b0
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 17 (p512 [
  0x9d34534c17896b5729a23cf16097a5abf65a30ef12eac3cf429cc52d51f789f71516b0d16a7895f47e9a315fb090f12d5fa44d093e4b554e9a3c50d9dcb696b7,
  0xf93c69f6515384866ab74da7d25f629a41c4ccd2031d0fd629633d202589016284f63a90c0d1f78ad4a4a72fba0867a069daf4908cd5d4a999f4f7d96a485e28,
  0xcfc7d9a4748aa3a456c65367f5f908add353b20e2624d3b2c71f047736838183d8fad4a6b167a27b0917a3370e3c4939c8c52f67a1095d69b1d4353db7845906,
  0xea5a969b132271d1134ad827a98a09c89d5d4aa114d3e57228d821e25320d133d59e97172b57e9093e48488f1fc7cd5d9a89b048996afd5ecb48a884a9e56c94,
  0x29a953226c39cad4fb51d2c31642898ad40480b34b53d54a7c92121228d4b8a87dc864a30e3e30e274d316898634b830e971547ccf788cf90d5d822e53d095b5,
  0x856378a95fb411ea1e315609212b41871544d8241bc6ae29c972f478a0cc3b5850bc47a9f6142f17e8a12f5493d55b152ae899f70d478c36650944d1f2ea84a8,
  0x82484b124de22c29ea2a8f28d9b252a6162cd49ce6ca17ac119c4e526a30a344a5624e7e8fa4becada2a86a02619ea44cfb1e2abac4c36083c62ab53040df134,
  0x572deabd270e2c45aa64ad9f85895761d7c9760c4c588831f48f23a84b359e62a2a7c9153e48a9f289b0dfa44d532b71d9ccf466884a3c67928bd1094f57a2f5,
  0x24c9fab64a0ff1f45582b10f52d49d1f64a3048eb35628f076b5860b35214b8cf1ac90846972d85f58cb5ce4fd30666ad506a30de5288f45a72588819469cd1d,
  0x2651d23e8e8fc9a8ad3f63aa50b9568fd2b480d8d3fab893406ff2108e99a83
      ]) (by decide +kernel))
     )
     (br 81
      (chk 9 7 4 4 6 16 (p512 [
  0x5125316127714d27ef92e5098a965908849dca0a532d608a1215214258e314c114b2d4d4628ef2578d846393f4059a455e34f24a978b194f4d4d52f66cf692fb,
  0xe27ca9478a7c2b54ab90f1454cd31894c05e615a637cb042962a3157245444c24f16694d5a9093cc78ca497d058225ea5b34c17cade5a0b78aa26cd1e23ce12c,
  0x335039b906995088aa52c32843e42d53a49bc5865b20e268b09c8ccf34385a98a8ebc56e4fc972dc4bbe4a518a31612459612b49d5cbc5263143cc932d5522b5,
  0x8996c4c4ad3d69624c49be4b5c742162b095c94b14ab9306064fd2d2063f501a5af6cd23a33696f122a456825ae3af55a89ba974319a5aa3a7c8b5305eacf14b,
  0x43e30d034f9135bbc45ac10a3d1fb418ab0de2798588f13f4f51e29ad7d4d618c38fd0c8318af3508a3ac53510164e86c3242f35a87cbc42d4fd78a1a629f2c3,
  0xf31ea9c94d4dc62c4c5cc8
      ]) (by decide +kernel))
      (br 65
       (chk 7 3 2 2 5 11 (p512 [
  0x2142549629724c12ebd4b4c56393f01798f1334f31928b97bec4de96499e24b53b14e80b2464b0d1319a968cd67952fb1923c49da96cd678b5454a944c0d16b7,
  0x6a90a7cc32dbcc2a5e23d43f5922c49f2dc350179cec22a9f31c84a4a53b256a4851314a5a9423c50980b2586494cd09f66a3e068b0fe4993e27ca722c53b1d3,
  0x16d925e96afd17a5a53764a9e1
       ]) (by decide +kernel))
       (chk 9 6 3 3 6 20 (p512 [
  0x5ac9256a11e2b54e926c315a2b4ae499faa70c116a649422d4de9d619f640cc927d4e8f0c625a42bc53e4994cad83ed2681a76f13e6be1574eb0cfba5ade268b,
  0x294ec4b59a64c759e0858ad253badbec7991d505011fac329afb968fd9d9e2b5296a1a6e3694e33ca75a93f62dfa23b4378c0d6e13aa507f789fa26456b047e9,
  0x618c1296c95399c454cd608cd33de22d44fb36128f81860bf48a89f9ad439687949bc41d5257e894a8280cb612f31e219a97a4cf396a7648427a9d7cc550d1e3,
  0xb15a5a3c4b4f5908f529ef18a921456132f618cd49414e95a5d82619726689d29d42274a75ac8460c551d14143515608cd64bd4509270922a8e9261573269721,
  0x96090964a7c13b094559a18cf352cce2b4773ccc929b1df62132b2568a9ea86d2c64a133d11d648326ae7a9e35b4ac799ac649e24f9099c424f15a87e879789e,
  0xba0253c2592142b924c96a7e6e18c8a94baba76c723ca58539da9c869ea6687f11ac12e62a9f5a91d30431be4f124c609e63352610ac1a4a76a715a21a8a91ef,
  0x9afb4b861af630e8e8f50c668fe23ca71e6cf2dcb6a115fa19e697818788fe86bec7a9131ade3039d84b9ea78cad8e9310d14c509129f31d8219a9731c33d0d4,
  0x7c3393e13d217886727cb72dd2c3c5824f86f52c92bcc9b88a9934b60a3c9f359fc40d093c4d6c713e7e88f3e539484f127df66192d172969323cd433c456a9d,
  0x113274b508f398d66f4dcb72
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 151
    (br 93
     (chk 8 5 2 2 4 15 (p512 [
  0xb59a5697a1964f25d623c52d8fa4f0910d65942969fa24e3e479613eca1484f14fd2d66ae63a117154b4465f666bf4b09fa96c24f194b3c7890116af18ea96c3,
  0x528fabeabbc478c6626b704d5e2cd8c8b0974c13c64a27684a2af12f4acc64464994bae43c612a18f829c564e224a4bee2622d3f232969e29f9facd22a7eaf44,
  0x616692ab113a86a0215aacafb097d9fa0a7153f5133ee32bd21aaca3a19a4f19cc525a62a93938491d19b2d9082c6c555d1d266bef119a5e915b1a3b198f9492,
  0x18e46a5a7d8914e91394b347d84cc7e1a8a93f89bc49a94a8a9f649d21454419f6
     ]) (by decide +kernel))
     (br 137
      (chk 6 4 2 1 3 9 0xf1294315822dd9a9dbe424d434f99a334fd67a5c4b5e2c331c7e95b1671e2937d9674bd251f7c99ea3 (by decide +kernel))
      (br 125
       (chk 9 4 2 2 5 16 (p512 [
  0x50b52e53b32de262b3cb719e2ca9366952c93e54233d61404f319f6d19f9996c744d8fd19e52996c98e850b34c51353f59af323af94b87312e7ebcc66be64ebd,
  0x2e7b9967e8cf3f49f19ef7649e73b5a8cd1e266912c93cc678b1669ee33ccdb2b2c22cb7cc9ee3dcb5648cf6bca766ced721e6cb2d4fd3dc3de033b62901314a,
  0x190695298a7895984ca52e4ecc93c5eecf1e628c51bcd625399e4ed6e21af1109789274259a1170d65d947899a19a93568ad7bced9260d5522cf3404a5324b71,
  0x2b624d464b8cd304a750693094058af91260b564c848c982b97e89ac642dc4f29cb978c3484a42c57c826d82a78c12e632fd18278c265219a7c98b0909ab35f3,
  0x55cd2426e532d7e9012cb091732766b04608b1524a71725199630460d252d16e51ae53a2954ef186896abe19697a7c643cd472712d4f575556333b668305e327,
  0x4d93f9d92ea7bf4172a35892556d8a64c251912d62851ca43ba1a4652f3b21a5a98a848c
       ]) (by decide +kernel))
       (br 143
        (chk 8 5 2 2 5 14 (p512 [
  0x21ee5aa5d931d04662ac18089ab049a95a5eac72d0cd4d996b50ada6d8b7eb261a33466b2d7225c808b51f26696ac186a6cb951bcc658a9d6d09454fdaf9e6c3,
  0x4cbd8c9752bea4b15258488180d4c5697a7b862a944052e9f28546334f729526b91635296217a84a5d26c70498c54bbc4c74661b3b16a2e480cb5190bd4bbddf,
  0x64a5c5aebeaaa5b6312621d0924c41abe9f518c53349913e4cab46091562aa52ef10b12
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 17 (p512 [
  0xc5371d25a63942648809368bbd996f3af8f74242d8c132602535151525aa0c84d0c455fa21afd60c046498286bd51605b60bf460a1af55190d2f4c963bce96c3,
  0x31cc184bd4cd79a5c8484792f8b79a1a4fd2e4ecb157c5967bd98e0cf45b2e4e1371d7b90d5aca7886bd4bd22eb633ca311651a94649e32965865cf539b5863b,
  0x8b80c5696404669f30921a52cf98aa94a0a1a6087ca3c7984af65a27645b0452d5753e2af98cb1de60b54a59ef12034113e0a911eb986a2af10c178ca59e182,
  0x4cd10250af52e938e84fd5c8c86e27d2c68e135f0b926a524e53d13a94cb5418a89d2244253252ab48aaf59a0cd8099f1519e5c919474c947c256a971012c62a,
  0x931d8262cb44ca0214af526ac53361a28572b551d2c649e20a566841a4e1b1915a4358a96a332518b217c852d7cc91e290a5c788f147a530913a3c59e7c81cb2,
  0x853e6b16d434b84b8df5753d3b6394310d80a4e29f578ab1c20cba2392a2b90ea71422e5152af0d5a8a1216329f458294a18aa121427ae2d0d7eb0409b0d19f2,
  0x46515c5b048ca2a66ad54a19309455624b4f518b6093b29cd658c651d5ea5e1a058c35194bb24aa8224cf4ba8ea7c3549968329428abf632c194a6c4f8b64345,
  0xfd16a9f4759a2958f3b1921ea84c64809eb2d6085ec256a192334c95ac24f94789d12a67d5f8cb04449156693f60ad44d68255e32a326a9684255a5ac8592232,
  0x62cb51909716d4131d06c11194b8935389f9830963b24242c96388093b2d2e4c551d6c464b94f9413254e29c6494c16a3d54e4fb04bd86a3a8315a5ca4d2e242,
  0x5b4356a20cb5
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 157
     (br 91
      (chk 7 4 2 1 4 15 (p512 [
  0xe9b59208b98907032eccca5a24258d84cd4f6068fbc59e19a4f5e2894c61f1d0c9679361854c5e6fd26e9622419d8240de2cf2bc21ecaa0a3af37da263f61f29,
  0x33b26275254655efd2aeaf88fa589b27d4127e43e6e030347c2d47da960233531628a6a024193681a7efd206f11e2cb045a7606658857
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x1948668c94651e932ec304cd5dbe626cf1fa4d897658f732ebe08f7eaecfb19a9e9ee0cd8fd356252b2c65a262d6cb4e45dc4efe938a756cf7a79bc7da1df30f,
  0xf4c53e429596669eaaab2481cb46099a1748910efb528c97aa1a589f22c460b364f1902bbee1a64c8464864bf552969768c88cbf59b1d01192e49c0cfb8ca42f,
  0x5ca3e16a5cabef13e5eecb3cc2c5e22af4f49447b4641cc5fa23c7d9e29317247a2e7279c0c3c60611e9fbf539668f19ec644fd068f858c94cb3f63296aee3a5,
  0x334570c18ca3445a7e061923cc664e4658b8f8c90b129c9f41927031931f7a8f722cf32ec176f1aac7d2719a0f32eeaa9fbf63e24a5dbf64f197c8b15fcf916a,
  0x23159647bec1fc9729c4cf77c91f23cb90cd90d2c419365e822d3a538a77ca82c12f5fb1926226b1926d935a6be47cb42631960bede69f0c9908c125e3220c93,
  0x92828c9f2a6c764e555011063e41824ea95f3595552f19202404fd2bd92cd8fbcc7a90d6592740e4a11eaabec9732dfa3045492658bc4af404b19823f55f1923,
  0x62a5a4b41b1c13b262788714190a3a556cfaf4191923b3f2944e9419fad252bd6be68cace2c3053b6713a47d7c874ba6e063d417afd7c87ca832118ef54f5831,
  0x3d66c3245790d94316525ea5b410af25d4160c6466c75fa638af864a823267e2c541a5c044f25a0c3790e138c1d792e4994b15c8745a9c25cd623d5f25c25d62,
  0x8cb2c7e9198fa023dc869753de3e976588f4fca3a4b19898cb12d65bc4af7d92912614a5ca5c3f92e9b868cd80c7c628f11e3258cbec22de31343be48e9227c9,
  0x3c47d9eea38fb53866c0d36fd0ad8194e5798e899fb250fd3d5357ba5a0f598bde1a
      ]) (by decide +kernel))
     )
     (br 91
      (br 135
       (chk 8 5 2 2 4 15 (p512 [
  0xca6d921625caf689bc4454cb66ab2564cb2857a89be4255962c5039fb241e59a57a7e2759689d6ed63c4c519b393f4bd0335129340df639b24192b54db0ea71d,
  0x5496d3c96d8e9a3f6724b496a7aafab2bb176c395d4c669164b49d3c57615efb2ed4616f4b576cd4d8cd2c5963f46597b32d6af1619311627cb2c225e27ca2c7,
  0x532d1152ed128ca5644d31ada7e5bcb94349f96f1e2cbac9771544c9bcae9a2ab0d14d2949bb15fb3144c45c56536b1924a54f465592757625abb3ec2ee3e96a,
  0x13922665bc48f97ab917a19a78becc32ee2a30c4dc34b98f90d65a574d2123f57a9c884c3484bf539b2931176fd65ca430d3aa0a1a336
       ]) (by decide +kernel))
       (br 137
        (chk 8 4 2 1 4 12 (p512 [
  0x222cf98687eb24f11475b0b981caed62be57ed67da2caf1f6a31e2464f17c8fd67aee8f1d049af4c114645543c999ea3c2460c64cd7c849b14cd08964c75e329,
  0x39f64acaf3eebe55d5bb5a2c07c8b13243ad74b2384592d0657df6296fd495418ca8c30df22327cbf51e22cf93ec29d16c9788af1fa4b50378a2c47ca17ca8d7,
  0x29aa388ad1d3a2cb4786a42264a123f5f7886799a608c178d1e32bb19252cbbc
        ]) (by decide +kernel))
        (br 143
         (chk 7 5 2 2 3 13 (p512 [
  0x219d362a6f1435063c4929fb5312da9b2e6f8e8cd1199ed4d4d1e28c8cd19af16792d61c76bebb121849922ec659762ede264c2464c36a657c78993094c6834b,
  0x257214c465a6f0119341095b3c17af9371d0c57e99a4c82246720d964dd7de6093958d64d90619d7c64cde3aaf19a61866a06f3474465f35f3c536a323
         ]) (by decide +kernel))
         (br 149
          (chk 7 4 2 1 4 12 (p512 [
  0x6be59f29286679654b42bde7093f62a818cf4fd533f56a33e3228258bcc2e5157dbe47cbf58a284a09f3091f2fd5e93f1f2679f632d5e33e070912566c65931d,
  0x2ca13ecbb908b915a4b5975cd3d37177471825da862a19ab2d84fb26e67d3d311775314f418cbe422490b04c5335fa176c9bec454a18c9657dd3d317c822d826,
  0x2e5375044fcbdb29869b852c869a4de82fd176678bba3a7e504c33
          ]) (by decide +kernel))
          (chk 9 7 4 4 5 17 (p512 [
  0xa18e94ab97ed946689bb3502285734929a949094366ea3cb443682566caa4929c18a4c266e274aca3a9088ae4e12314cdb2abebe13cbb0898aa32f1a3be546fb,
  0xcf2263ac90a5a432d60bccb0ab28e95942543c1862c54fd25ab2963a7a788a983484bd41be6be18a96a4af9a9abe525052960c3b9417ed7c5c8a1334c51829d0,
  0x62d1ca18cd19c78a0d5332c32895a3a328b67a62c9819535952131445881ac48b25582f11824e8bd4548a98253a5a42589152975351d8a51d5f45be4495fa1e2,
  0x27c49adb0d1818a8c18c862c55017cd7d530b94359a7e9931d1e2a3a3290aec8ea2e82334fd084a861f0dd1e22acd3f5261723cbc4cd45d7c8489509e2db35e2,
  0x75f8e833e128c95f2519a29cbd3c5f217af957c76a6244b0a3ab1c544f21a96a321b925b789e4350919b8713e3a4247ed944659a32e96f90cd969971d45b3e8e,
  0x2a92cd8aeacb151594262b25afabdf234ecd16fb293d50cc9ab74fd3abc212c92e5e27e879db59633a8cbf5093e409dc0b34c579c555e2f48318c668f95eb3d7,
  0x5642262c18c8bb078d35315a9725e895162b564a2515136a58ed0449a4a4554a57414afdb2c8484c9466a1a7ea734f5792114fc1b3d5f22a4845ec56be86aecb,
  0x624c58b1164248b32c9faa49e9177d17d6a22d72cf7884a9e266b2c78986bb969311068919e4aa4254d4dafb2d920def10dec94dc744aaaa435593f62a304fd4,
  0x4dd960c9b2ab2cbbf69646452b2c30d6562dfb4b949432423260298a122c59acb061c852564a2e9a325874c53722b4d4a4a4e2cbfaae9b8cd32e52274fd36f31,
  0x20e3264daca99763c6d75f262a18f13f54325909a9d2c4c5590b641abefd
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 163
       (br 137
        (chk 7 6 3 3 5 13 (p512 [
  0x1d7c284931e48b4fde262aec1bdfb2b618c364c64bec61cad3f1d1311fc83106f94a5f6618f930e964a5461992b51e2caad8abe4fd0fd305f284a73192d576cf,
  0x1f0e2ef374914b518af22576186bb92857a92a32ed83190c145a86c9125456e23269a19325a4884c957a146c109d3efb0a5789467d8fb5e83f47f036488f28c8,
  0x142a34ac5188349aec172c3a5926336c3ae2935dd94286c3176832
        ]) (by decide +kernel))
        (br 93
         (chk 8 4 2 2 4 14 (p512 [
  0x1336861677ec65093ec60bc478c8459cfb2c52108b65ae5e266865bc4f52af9ba1c7606157419968e8de4a4cb19b1dc5a9f199387c89f835ec19d7c84d2e56cf,
  0x88797882e1e64e518afa8c9b162c3cac8cc9e3ac30938aa1a8ca6225b4b2c549948fd0936697b654b63a52cb11627ca52f123afd658bd32c27596f1298f10c6b,
  0xbd4949c9726592532d4a286424ad8ac94cb3357afb1e26685954358c95f72b12a5
         ]) (by decide +kernel))
         (br 142
          (chk 8 5 3 3 4 18 (p512 [
  0x522a14afd2b51ecd11e5d4952b606a77d881b0af13d460cf714df6518a349cf765bf43f45323ccd7da4f39bd90326ecb49461c26561f254bdc5e96296b3536cf,
  0x24f52d449bc61a28cc1b26a1d5c2aab578992568a316dfb871ee17ea68381a2a17a8a98bd7a0e4e4c4454fd5cbc4989e21f278a4d2a23d62a904b7884abf53eb,
  0x9e34f0f9b39bc5a97d86f7061d36072baf8c90de5a9e2192f92951949c34668f18a95e649872b9bb2c4494a13e892944e2b5392ca96bc464a7cc77cbec5aa623,
  0x7b84dbdd868aa064f8a6a4c7895e7e8fd49e4c7895753cbd24c5f50d2b988819ee8b28d4a484b18ab0c60c998ca1a7885b95be70e15761d349893a16b614c421,
  0x485fb2b498fc93a564ad62103afa6e9698a6b26d460fd8acae86c30c9
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 18 (p512 [
  0x25157e9fc425e233460a7c9b1968f8a84dc565630424e2a8cb34799974b45be47ba86c4967a99097c8a7c547ec65e3290b12e5e22c286bcd43668a75acd59efb,
  0x2a3e430b1566a3c5862a936586162a891dc1fc65465f077458c92b4c11154356f66ab27f4d84dd2442926a5162809f32525b2951cfde653446592a6bf495a2a4,
  0x31c7347b2d0929c930b69b1f24c9fa529821271549519a48ad3065aa307cb2ca7638c53042d612993f43c982a516a49d154654249d94a09f25a9832d5189c22e,
  0x40ca78f552e06192f31e2c384878b0ccbafca59f2b065e0d46147614ac4650d6097265bc4be15b3929ecb0fe4f88f4e99a50d4e2e484ab23cac492a9546f1498,
  0xe9b0fe23a9ca1847a2c485fac96085f10e588872c5828f78b0c9487f334af1e2abd65813d62acb7c8469e2c132c9b89d789fccd1161f3614dc92a967f79c24f7,
  0x598ca125d716b579e5da3a5c9c5059a206b1949194a4f5379255051931ebe19284bd42d9193270a62541948a7c5bf696242485fb03233099b8c524c8ca521fe6,
  0x2529f358cb2df2f70f3668c37b861b3f3628cf3bd8f10430fe17c3bcd962326485395f6131d0623ca728cd61fb1965bcc28cd64d47ea1222d0928ed63e6d3191,
  0x3795e274d8d1abe64d370d5bc908b6b7d2ef6f3186324f53c59606ecb2853616b65bf4f1426961ac9b50c62992252fd2622c26512c5495f4f7ed944dd297e9e3,
  0x8b6194623c8b30d9628c4794643e1c7f2d845583194b422b4122ab18ca436166507971857a9fa35f315370e56587d5cde9620258a2a21c21eb28b2be3286e4c,
  0x8bd1d2d4308cd2d5f7e9eacb1068aa322dab532428258d664286d7c5787ac8420d3a5ed663228643a090d2348ad065b8711e629314e9197ecdd96
          ]) (by decide +kernel))
         )
        )
       )
       (br 169
        (chk 9 5 2 2 6 17 (p512 [
  0xb17624d967dcac3f4cb5d9462be8f4b5f655ccb95a6e3acf1f62c44e92ef1334af6587bb0ccd11e65936cf7e89b49c1facf2953a336127f2be4a1e2cb33d469f,
  0xa7a1b31b38f19ea5c5a9267c91908f49b3498a55fa9c9371e21fd9a939292553beccc8ee5854d4e6124aa7e2c4fd3d57a3c55f3ec93ce4fd66858b2c7eb3572b,
  0x86884a32fd3e5823c4afb3460c9d764da8e521ea7883266ef93c552f707ebc56aa3192325ea28df28f0f14c478db4bd7b87e9e3614e462a8c95ac8f11e30d40c,
  0x7d8f11fa7ac9c9a9ea96c34bf9f27a9e3192062cef73e61a12e92bf4f18cbec25d1e9b15753e132b1627e9e23d4182838ca5acd25a9581909958f53f64ebb24e,
  0xf9b89d78be486a069bcc6731d212788c13c4f24a850a5b0946546618abc34436faaca6b2d19a86c6576435ee3364e3c4f730c96aee5624b1905e98aa4ac64b09,
  0xe9e2a53e5362ee563c4479362068fa8c8e3d5075f09b3dd2b53cde23cf728ebf8717a518f9225e27acdd962cec53d4c3bdc4da8dfa56c848f7a6bc426e1e4350,
  0x3d4633aec19c8f4b423d3a5d946fd2cb3987a6cbaa329e83fc26ae0f30f1fc52cb150aed1f2b060bf4bd8c8c11ee609fc62a8e3e47e56cb0a54c56a7c98a3c4a,
  0x3dc84946f13251f21e4
        ]) (by decide +kernel))
        (br 103
         (br 148
          (chk 8 3 2 2 5 17 (p512 [
  0xa9f278b2c7a98278b0c2f4a13c5969b7b8c989dac609ee425253f51d454f7788f13d50d3dd133ce5a3f4f91fa7c89d508f192dac81bcc2c54b57e0689b3632a3,
  0xa8fd22d0665a9611a849ea8b232cb648c908b66a9665c65e219af510966a2af1212c919b379590d5647ab35192c461ace0b184d9d963c6874b2ee4e55c8b1267,
  0x3dd2661bf4f52127a9fa8ea32f165841b0cfb26c81b2e9608784d96b61fa65b0465bc44a9e27a99b035d8495270315792a86c3958f90bd7cc954389d7c668b17,
  0xd0d4f49d82fd13795ab696b344359296bd490902192c511a234c349d167cb05fa24a86b252d6684dac4c54b5eb9b1ee788f95097a314f1818465eec10c94652e,
  0x1674842558a21c8a
          ]) (by decide +kernel))
          (br 181
           (chk 7 3 1 1 4 11 (p512 [
  0xc8490949cf74952b648b924ac53f495b2cbb78a26f92124ad2712584a1b396490d8c8c10aeacc7c32e2b2b49c6591f3ce1ac90cd4aeb31944c49de2b7d2df335,
  0x40d0d23efd20684d7c22e133717184d2
           ]) (by decide +kernel))
           (br 205
            (chk 7 4 2 1 4 13 (p512 [
  0xb64845c0d2b47c529723eede86c85e6053606fd3dcf149bec24de67c9ea78cac45a575b0fb2959a64a6c40d194b56f669ea40d1f788fd19a51bc4b952aee3b5f,
  0x53d2b40c96c7c7da4e3edf2315fb6f1f21f68b52e12b914b93a3c93cdc305f68fa6f0d2127e9213e48f96862927ab8935ec266e3d6331d1425d9f6898f
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 20 (p512 [
  0xda5a8fd6465983959158f91f89cd4465253f59a969ea30d094fd2122c8aa5496a7e84a72cd788aca86cd2f498a737b1f75bb78951e4b108f56aaecd5cc75775f,
  0x3f354644d51e7e87cc250d62c740f778b2d5b5a99a7ca2cf31f23e6c278d2d463c4f31e666a8cc31e622d3530e132b03cbe596f7116fb4d85ebed2d47d130cb7,
  0x324929217ebeccd1e32b8ec0d1630d354351944c49b261317e9e25292c7a9e2934f59619c315fa52b2c24d9619f077b458976bcbd27eb61e2932d6af1d7b8812,
  0x120d2a972c42c5e284a3d9632c671ea78dee571d8188946443a7c5bd3f669e29306649878a4cce3e6decb182c18cd30665c76123e5f72b09ac85197ea5612af1,
  0xe212cba789ee04f3aca8623a32e1af13f4f30f94551d65a93093de9b377de0c84a1a465e68ea9623acb95a260f590b2c84cac90a9695a734d06499afd3c52612,
  0xbb3c66aa6d944d4f38ad25f20fe8cbcd1d86d3c033909eefd3e596798f92cb15a1989495439e890d0d552873d12166bcc799e2658cd5dbe66b670fd6597a2f6d,
  0x7150e3e79b2c7baf64db0c4269f2b14f8e864be63e425e695892bc478be4f361d366e109464bd40cf17e8c91eeb92545a992f16585c9fb09465e62ecf1196798,
  0xa68fd5363af71358c84ea871d788f1b1c7ca79034fdfa79832e9ef1a6dec5f5e2d1a4e89aef0e4255707ead573354644ae2a669fa2749f26d928fa32f9a58849,
  0x25684bc519232bb44c1e2bb26dfa0f190a7b5528cf71fa51c64425e28cd5d43212259ef6765c74486063e6328ebcd2e59d4f2ce564242f1aad3ca34663a97232,
  0xa5564459974f1eb192b25291f2d09697a50d66123f633372568683f921b3b35f65850d969213e63256d473522623ecb22cbb789e6
            ]) (by decide +kernel))
           )
          )
         )
         (br 121
          (br 165
           (chk 8 7 4 4 5 16 (p512 [
  0x726a5ca8263c8463c968648515b38669fb15a79212e5354251950461b1e564547ca328ac34b2ab651ae47c90d59642cea568ad347c8b190a62466568ad05f75f,
  0x573556e9f9b2321924191e5cc644b8f58cca6ce4d4a6a864ea6a65c6f64c245c851bf65319171a6a333793dac406329285662b612d28acf682135669faaca7cc,
  0xd49d714ae9b3713e17cc729a9f4584fa2c4fe1e06455935ed8725c41a9c5719a80a329f9390d18f2921a28e524af278756e6e4a465cb757b792b15795ad3932,
  0x202c53f430612c90acd958264c66534f186086c34588cca50d31ca753e0662c57ac3271f3194fd5c8c919a79927ddbcb28fb868fd324cd92851bf6323e47da4b,
  0xc09ea4568280a33614a484a3294992252b0c24c74870231c4595deb972c222b43b28577ae7c8aa327c8fb22a86b1c4e
           ]) (by decide +kernel))
           (br 148
            (chk 7 5 3 3 3 16 (p512 [
  0xa3366a32c3f2c62ac10c7588fd2c5f6618b59f70d0b14861a93a5d92112c93ecf9455723e43254efd455834119629575565f72d19228c0fd46fd32446c058319,
  0x2cfd43bec4b86693931ccd9bc0cfd868fd9288926ec31f6b190b2462a028184ca1cb17d83ee1ac7112af64ae4595373261255c65cdd310952b94d65921a4bee1,
  0x4c96309092ac4c5254a984a024054acd18e1f9152
            ]) (by decide +kernel))
            (br 155
             (chk 7 5 2 2 4 14 (p512 [
  0xd908f5242ad996cd8fd04b78cd65893a4acd3f43e63a17a6d92ac61217a64c7d2d4252524b03808fb8686087cbed630924b01273039ed347e886b051f4068319,
  0xfd8a2d65656a92b34c55ec242d6130d0c56685ebee0253e1a17a25e5709406bec70c17a84af07693e67a424162cb66aaf5b4fd318e897869593129eaae86a06c,
  0x7da7c9b13a7d9169fa5acd1f24b880ad6ae5665a142f94
             ]) (by decide +kernel))
             (br 140
              (chk 6 4 2 2 2 11 (p512 [
  0xf51ea6494932c525697ac0ca7cad83350cb24258a3ec17a9925c8c32f495bf5217c845b042f5f6f94ad8e15963946f53e66341
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 19 (p512 [
  0xd22a9f8cd12164d061a23a9a9935f1ea629424250164a0d3b032b24fb4efbb78a79bc9aa027c850a02cd2b7a7a7adefb40c0b92e5f54119a90bd65651d7d8f2d,
  0x2ecb2832b326be2031548480c7c80a135f0afc0e43350fb2859a7ac753a17a4fd57bec54c94846283edf31566cd61a40490d04324a33351d809f22034d475369,
  0x4f1f23e4be98f0993a0286e0cb0866b43153f6de1fb612429b2b29ea43a7b38b0937154ae7f4130e17a6397315494566c29ea4ba7b385cc255b4369f35a4bec1,
  0x83357b154f45ec35f2305152f4c57ed947e82bd3e639fb15b385e98f15c1abe2049358b2c8a9129eabe93c068258d6f2127e9924550943cfc4253d3f5018aa1b,
  0xe8772b6da5eb2ebe404589475f15f8aaf67f811fa4853d4c5252430d648c952d969a2c4c50c18aa4e95be48abf427a4db34c78aa56939fabd1616162a62a5690,
  0x2a42485728aa1b650af84aca5ae742859a31602bd9a87cc548ed7d2149cb18835e864c25fa1594d5f29c946334c13261219252b3642224774adfaaf11d84a1a7,
  0x90484b163be5310bd486c2b7c2456702adc068631486890c26ca27702cd9e863c2421a4eb34c7285f27ea6365a7886a2acd192c527c58686aa969afafe93b2c9,
  0x212ab25849690cbafd3531495358693d24281d3460deb4118226d5e1ad634bd7c30d594f5fa668b7c0481c36be56446c04f9434cd9aa7424cb54f5fa66ae63ec,
  0x45458bd60625c93a3af595b1c59c814d6123363a306425b5394863f0d051c049966986b9080bf69ab4a820de65d349ea56b59962c58341172959353e4b15059b,
  0x66c544bc9c49c976698a33657091963792e
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 175
           (chk 9 6 3 3 5 16 (p512 [
  0x96d2605690b92fd047edb4bd98c3d963c4594cb2f50d87a3e465fb3121e29d57648acc3d7a55de2f90bd9970f7ca122b2b5595e23d5fb4d0f93d61e9bc56731d,
  0xf11e27cb269a21b013c6836b1ea4d91678947292627ca9a4c682fd29e4a50d21b4d3f54b0312a1e252d36072b0937b8e6285471f19294a1a26c78a8cbd7c93d4,
  0x8ca1243d7a7c98abb1e23f4f17c878c0cfd52cae4a3e56b1ea7c98a5c8adbc4f943e262e5138faec7ea7e63a4b2ba18c95045ca1b9728ca69f21725780a94ab8,
  0x193613c56a11eb5a2c78cae7e9a9293c49491ea515278c568222c1e361329eb4d18b415199356d2ba794d4fc4c5935711e51dec7ba1e43e7e2f4c940ef69b152,
  0xa56252a6a4b4b4ac28cc13de9695a16ae3dd7a28e3f1313626d1e4182258a60a8487af62622653936a10952c51350a1e8f958b93163ebb09d6491e87890ae5e2,
  0x61fb312974f948cb8c8fd0bd7bb2e5b0f1463250f658d62f4c94d860b2c31542a3a082e582cb56e6b1f0c9196f1549821632918af187cac789ee152c924ac545,
  0x7ec6486a434d24a8c91986a5b351092e5214c54278ca4a78a7b56c14d91
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 17 (p512 [
  0x2ae429587459363d53a51bdc9891243d157aad478878a7af752a62153694f55d9f8c551c94518f532d6b4310f78a32848a1324f17c8f198a2b3909347b1e6f1d,
  0x78a6c8f6585de4c5f32c65a725da870f1197a9925b1fe1c789f2628c54aa2644c62f26cbc38bfd347ea831f44d3dd7a0f4e116959ee106f1c9e1d3e1ac5193ab,
  0xcb2fe3c4fd2b61e2b4cbc3d0c43cf15aa728495740c92aae9cbe4c3afeb3bd55a19d968f3785199c6f1fc5b28651aec5fd6fa694dc9a6c2ba2c9ea8619dfa64c,
  0x18c7ca5513478acd353916a9516af74d90f23247deabd226849fac9418a521e4547f392564595b0fdee4abf445967c587f26c8b878f14193d2aebfa3f4d2f56a,
  0x23e27e671828f22a94b2e1e2530f3dd27a591f49d0f1826398c7892760973293792b3dcc94f827ca3c1a52c113294946cb8ccd4178fe19ccb4587ad0d76538bb,
  0x3a1ef70cb869ea9590992b266f4d21e9b9fa254f744d4a44c8132d827a9194dd7232de22332550c87bf47bb2c5db147eae44999658bc47ba5623d0d93b04df29,
  0xb13dd82304cb479be1e43c7e9bc43d768f27c4f63e78b2d06434c72e4cb9bc9291e24e6555cab9d726c9142cba86f1a590d43c56ae487a560ec6b93b04a5b1c9,
  0x86479463c5971523f0d1378a93339192324c118c997897afd2963aa3228e3e95bd447d2761c61eae65bc4de32cc113689c344dbf463bd4f70cb3f5e286976638,
  0x32c2f6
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
private theorem b_sub_7 : ClosedState 218 (0x2000000000000002000008000800000000000000000000000000000, 0x2022000007ff700000000000000000000000000) :=
  (br 139
   (chk 7 3 1 1 3 12 (p512 [
  0x68310e50c43e4d8254d371fe9657864b051624d4b16a60a2caf659e2b326a8883f6b6a79bd663e6863045c906a9d0d8315358acc65a4e16126b93c4add4e56bb,
  0x594cada024de86434f1438872dc62bc516254a1af6cd6595532c4e9728785a4c294b73ed2631d4c3157a7c94354e7a1f25750c9365862c04968f94da8665b061,
  0x58d7f29e65c053d10b5
   ]) (by decide +kernel))
   (br 133
    (chk 9 5 2 2 5 16 (p512 [
  0x2d9a7d3ecab1f85ca6e9494a7ab34bb0b15db2cde2de88a648b29d8e0ce528fb16c435bb3445b1d0e4c4c953c58e8250e9ef913d525f2ad27b1126288bd5ee93,
  0xf0129622d2d9b956f55b85596e60c154b1963de2221d82f50fb60b3458d9660a067dac47d92965a2290be58a8314e659f632ca788fa9aed032b8b93149bb243,
  0xeb327a7c847bd426dea81444f934e7d89d4dd2923cde2232923d0eb126e47a5240494936f93d69e335f6a56085e97366ca4536e6b7ded63658f555929252205,
  0x8f5414ea41529448f520b41589323d4f932d4aad378f51ec60a524e860a75ea548998099c829ea8b5b81bcf61f8c722d6ac92f5562f431d82f51827aa3280b35,
  0x59cd5d114d87a880b244ebd486b745c0c4a83753863bd4569ea40cfba71f9214b440d5d2918e94ce4414f5a7949a0ac45899a4df2652860ac4f55db2c9b8ca94,
  0xf3dea647c7b95c7a88e27b7aecfb1ea3e45dc14f7b78c19b84364a2c7a99a8291d274234ad6e404a998ef55890558d6f2b4b7a6ef529f3919a335053d541608f,
  0x14d2025c88fa5ac14447aa0a4
    ]) (by decide +kernel))
    (br 91
     (chk 8 4 2 1 4 14 (p512 [
  0x28fda9a532b0b578b2d771108f89913529494e40bb2d131132be0a78b2652888b3129ae8af64c4d118f849a525d9054a4bb4454fab8c9b4bc43393a81bd67b1d,
  0xf457c042659b295dac4948a75767a9696310efd4058a4b44b5f6aeca41e5413c5fb3d1160bb1606252c1598a924caf28643105c6a2c5785c5a93d96252f13146,
  0x56bb262598c5608bb1f4948c133a9c609928b3d9291438fa9a9c92694bc481966c127a8fc351b1309cca6061e2b52747d658b1b2d5e4a478a52b38994d4c478c,
  0x2bcb340ca19668188b2bd268d07d66a3e95826d39539272981893579ec2747b9488d47c6d1ec9482f0165a
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 18 (p512 [
  0xa1e33d253391363e506324f1106c72d8f931cb545c45f616294bc4c91163f48b338a73dbe5662dec1272c92c429d825ecf447905588fd538f19e8c980c460687,
  0x5475e24b51da0a321f2c919278ca4649f23e5ee31cf194b14265417cc7e7213af925a6393a5b078cf63a82a2e86ad89aac116ad3dcc752e825388b116b531e0,
  0x8b7d87912d809266f31d665ad3f53caf8f19eacb431ea3174129df229a7cd5e0b535d847cad851422655d505317cbdc0b76b44c7c5aa825058a649f73d132489,
  0x5f258ad70556c4c31e820de41ad68613c139416386f10cc77ba4c2bcc7132f96297a83b188fbdc6392e930987b95ec52f6964b463be4c93dc31c4994ec9a1906,
  0x34b93e90d6264d3c2a498d7d928b6585791d45b25f6f70bb22c59af4577c89e966f9474f7a0ad629df640cb3464a74342848b27e45d05765388b26566f911f4a,
  0x4c448b3e5f7831f2948fa458bd7e8b113d5e9e229572f9324c1c745c993112ae26b634e63e949738edac5daae57d57a19923252bb1d04176f91f26f57d7a3e43,
  0x5d16cb0c7abd92444f92c48e9f2a726cb632516fb11e3f6529e89d29a5fd11406d76312b62a024a51fba96333d042fb3dbad3c64a0a8b6588eb243e8af118186,
  0x223393f55d22c50532a7d4c415922f4c98889ba33694fd5a163059e8c980c0c4b49717c2f533931213c51117b2d29a9d4cdcd7617578b255f1
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_8 : ClosedState 218 (0x2000000000000002000000000800000000000000000000000000000, 0x2022080007ff700000000000000000000000000) :=
  (br 159
   (br 143
    (chk 6 9 4 5 4 8 0x4c98f1118ec28bb1ed561662bbc6822ec87c9890a0abb5bc4c8988549c97829250af4192f052b293d059af3 (by decide +kernel))
    (br 121
     (chk 8 4 2 1 5 14 (p512 [
  0x3210a5bf4a0ad60259c49adf4117f488c1abc14a0cb652404949fa4a602c924a2246b41b16224b5058ec0c4753a5c94b2e711a3a5e2c52d4851d679413ee5327,
  0xb0ff9499e19f137cc9444c836299f1d13659a4a5aa3b0112f4b95e33caf6484191649936cf2bd9a4ad8e1fb474045352f8095e8999ecd929493d4c91eab14768,
  0xcd6488b23623290fb4c4b6b2a8f131923ed414b941638b2b3e272f063c4d293ed8b2
     ]) (by decide +kernel))
     (br 149
      (chk 7 4 2 1 3 15 (p512 [
  0x112f2de0a889ef412235d147829f3135ddcc44447b15e22bafd2c4c716a7e852ad5213f64b4733c7ca4aabbde26ab10522dfa669ee15f7eca421e0aacc4606fb,
  0xe5193c511678909ef0544e5e2d72f23a7ac0e52bb1ee9b0b17895d22d4119acda3a63683914e423a8b2ec88ac6bb470c98ed943c4f52829794a6e06b1d7c4651,
  0x2b2abca4f70cf55e527ba4c3
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 18 (p512 [
  0x3d1687176cda8e255018e9412d5623f6ca51d29252a3c651d30a94c3486d950767af867a4a96ca426d052ce530da5878aec88882aec8b484fd92d1ca3b3e26b7,
  0x4c54c2da9d261f7053fd368f43c0c4760223b0d5268e43547060b26529b4045d91666c86b0b5db79fe89d7893222674388089333f465b2bc4d854a4cb6239013,
  0xac4449573f61b41948fd496cb6b7f88b24c2f47a9e2b1106cf949294c567a3845c447f80acc5992622c5b3da9c49966304cd1f6a78f188a26fd3d8f51fccd33e,
  0x255d935f929013f565a7c759e44caf91143467962b290db6d7eae525390cd82a9696c36ba2e4cd232b13268329058b261a96d1ca588cbf4f12be4b925434f55d,
  0x159ed6153112229b7daf6be3ecae5ac2cc8b2d24766c94c10c1335faaba3257deb0d0f7609763ed191255d966f1589fb1144c889fa3d5e2232b1634855544a63,
  0x4a5b1edfaab2ccbb67c4c88b26ab905b588f29c8b7d855e52cd3143f60a458ce244fd506d611d94adea3acf6b1135499b575985b64d36c92ea4451e49492a236,
  0x5715aa558855d5cb562c9455925324b558c74ae9f6fd0fd6ac777fa2321a388307116c9121df264aac64bec24af9325579305e992458c953aaebf577b92f3e42,
  0x25cc7b1a0c934847c8cd3e527271f26491146482a9d163dea72f25a4b445a62fd31d565d8ab5fd4155e420a55a99a7c8b6c14f92b4
      ]) (by decide +kernel))
     )
    )
   )
   (br 147
    (br 139
     (chk 6 4 2 2 3 13 (p512 [
  0x39eb2449af433d164995ba9b2617267a2cbba1b2c4455b628f99ecac43445abccb7d880becbba18cba9b3452845a4d3e55847d1df2f127a2ee965594b6695eb3,
  0x3f94324c893c95b628a520d4
     ]) (by decide +kernel))
     (br 85
      (chk 7 3 2 2 4 13 (p512 [
  0x649bdc33ca69704ba4c8382b1c3c4a53f4c782d2c3269a7ca8623251c9f8eb24f114d649f263c94a1ab516fb1054f98eb30c18f949b160a9e893485ee4158ebb,
  0x24a8fa0c1934db1dac528416c74d33d0
      ]) (by decide +kernel))
      (br 125
       (chk 7 7 4 4 5 14 (p512 [
  0xa33478be54d080c159a7ca9c64b2d2620ac13e4305e2b129d3f191437b9e61529320cf34f9f219a932529e98af33e54e534f13e466866c7686a73ccb63ce972f,
  0x29437ca9c86b2ca183f1be021bc3e6027e96cc78ebcc40d5b808a698286ab640cc156e72c918301829017987bd357356de2245f29f0539023ca029089d9eb05f,
  0x14d17a2434d1fc14f91e2571037e9932066f51c8b8
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 18 (p512 [
  0x6888c7c7c81cf4678f629cc70bd1de6112b15046498a4fa8f2113f1f09f8f99ea3c442d63e67c659616154d397c94788c14a0c64172639be0a88a5c7cb3d772b,
  0x351129288a9ac912182a029ea3a9f818cd4a53d3149e9054a53d3d4c58e8fd88da48ca0b4d29b1f799292328f93e62a7b05445017cd04639433f52e9b94733d1,
  0x4b84157af524258b26064a58f190b293e9298efd8cd2d4ef3063dcd43829922cc66a0d37169669fabd25e22e3ac9499010fe7ea4305444a6c7d3e2b43797b695,
  0x91963c956a59c5e98e1f965a3c145ed67326333d2c6b992e18e1fc14b58eb343d6323060b0307967a8f4bb58b147cbd91e9296125d161bd474f60663c1458516,
  0x6c7d5337232c792921404f528e8084bd85eb0320a62b1c565110b988a3acf222ace16022754ba38b19e8a6ae49d8fd7457a964644459eb4d8e6e15ec9484c54e,
  0x94de3a3f63e3d4c94b622a58c9253054f4cf0414a11dd270140d9b1d10182a5b1110182a5ac5458cd4b519047b350382a5a336976123e19303416422aaa5c046,
  0x889eb2dae88c9e258ca6d697286459761fa94a22bb08b8ca9d0610d88a532d3c52f9b6787f29c8b1bc974f88f17a466029ec955d4a66f032d24a50182af650d4,
  0x7c3fa5e4b9765e8a6599213c4f78ead4a18a7494f11929e8c97bd34888c94464a19b0553ebd064147e919574a7829bd114b96716359bc48f176c9cb42d5ea788,
  0x458b14b4c97a850dee278f14598e839285c95a5898e2c59a993dd25b5cbc7aa3a4859a1625ec14cf4747e95350d628ea22af9283f9747924af123a78906cf45a,
  0xb1b2490b34c70f74de0a6492f6b052966cd28ebd82992232bd3266f2522c80a528891d445fa3f4f70c178c454b929251eeb125c499fa78ca6d6cf21a64a7a
       ]) (by decide +kernel))
      )
     )
    )
    (br 129
     (br 155
      (chk 9 4 2 2 5 17 (p512 [
  0x48aeb056985ac7572628599303eb311cce2c6cdaba4c94a027a9258692990852a5622c54588b42c8891220f467d84f1ec8098c8345b043c5198290588d355eb7,
  0x364393c3049d3e96a5b24224e0a305053399227beede132a6a4d0b0a69eab4a029b2ce16c126363ab882dbd4709150511b7c04c198324aa5abb6f5a879b4c2c6,
  0xe5ec0d925aed9c59d7b92d2e16505052c75952d0bc190b2224158354e162d50b3d4fd3ee8e9b20a7e90b669e242d47599ec9e096991f44393a3dc2c19d1142d,
  0xb04ad66a7a46482cf48ca2329788649728b4b45ea75fa3344859266a6c8924b192325a86925b19225930b24b11163466ae57d0602b3121669527d888c0529275,
  0xc4849b5a890b344858262bd5162d480d34ff6f79a7c3243f687218891122c570f7216d3a6c8b3da7d823f4a9b251942c85d754ba6abc4c4b9858c15890b4a445,
  0x7c644b5ea1fcb180a8219b578c87f0fd93258584bb047ba3c3f0c19ea163c5ef571825a6af21888fb12656a23250b182c86864f48cc2c4661697216486aeb19f,
  0x1d36264649eb253c511252fd1eab19ee78da466962629ee51e234d49882992fb129588549629988a4cb49194c68e60bcd06c71e24954790a32484b151dfe1164,
  0xea78bfc13a6b60ad249a5a233592de49c85118087f242b14a4588fe7d9ee8e4c4c115283524c0929aea9696c048c92d98c1616c921696adea398251c3db2664a,
  0x69534a386f21c80a32f5859e2c144480a6256a9a1624cd5d4f1eb473f44e9525885b43dbd82f30b18c8f30f7b4bd61630a4b662cd3d60a88af4232a5a8ec14a5,
  0x1
      ]) (by decide +kernel))
      (br 125
       (chk 9 5 2 2 4 15 (p512 [
  0x885b2ca9c926254cd4199c94a224f679052ca88b3c93d7d9d6e8b10d2754e3dd9a809e253d1118298ca41fcc73dd1d92304c723c4a5931d2232d0a75bd2d7a9b,
  0x2d5a55f949293c6df430f614e678ea2229c974a8fd66dfc788f725ca74199a8f678b7906cf2de934144651db496ac1a9623a88b3c6327d1c27aa731493828af8,
  0x50e3a94ae413a57a9afd8e92988b242b52964c148e967b7913a6a62b790a4c429119898221caf222929829f3d8ce4a51d29e88adf012be539ec4f8b557e3a4e5,
  0x2a6cd2a42032967d7cce57adcbaa0a4a4f12cea7d355e3c52e4891d4153a4447b95e54b245792e678cf40552c59c931054d1dfa80b150520acd96833aa4f1149,
  0x4a42dc0427d1c6097a29cbd3d91e9729e57a862bcf71e24e8183057bb24bd57dbcf60b5475e282dbd1e9f04f27d923dd9a8710507c5f6099e416963f4f144505,
  0x11d
       ]) (by decide +kernel))
       (br 165
        (chk 9 10 6 6 6 19 (p512 [
  0x11663c99a7f8ff2d5e21e36590b3c4a52133d0610e26c50af55d820b592d9d5764c2cb09a32cc59b3e3242c3c662cd31652415295064224294d5cff41bd516b7,
  0x3c21b294f64a3f4a3c154e5b599674b4b3c9529033b34d4ad6ce07c5ba38c1183292754f050267896a41a7aff4d90b1069b3c55e33464a620c960a8efd53ca4f,
  0xb7fa2c588f620a6f53d4d8587a9e29cac50b7f86f1ee9f0f158bfc265624a57a63c2d1e9b2ce30447e5cb61eaab93b0b13a5c905608cf789ec2aea394e6f609,
  0x843798412528f198b33db3c4845a652a7c659e5720a79a1d4e0b3669923d8aef357843506405056698af31ed3e594b50f72118260e521ac83798cf47a9c9f11f,
  0xd298c833e175741442d2164890b259a10b37b26aea38fd334cf4e8cd3250b53e1a19a82b2446bf572f3192a38ae4645692ac941464a959a33de27b598f318285,
  0xec652da7898a4ab114f16a7ee5e32f332ad198e434f3a3ade272b1afca6d61e6c724294cc485d344a494dd5e6fd05abccb132583011faf1abacc53cb59090b62,
  0x7d2e2425b19790b34c54f969534a3a52cd125b4947a6c055e832de7e99a3d58e3f5720c17e95e80b24f5242cd948c71bebe2d494d742d94f97a390b1697a9fa9,
  0x12f67404cd1839711d6f2324346086b2798f19101608c154ca42f29d434c760c854e31c47a52cf21cff0b167d
        ]) (by decide +kernel))
        (br 160
         (chk 8 3 1 1 4 14 (p512 [
  0x42944a54a90ad6c129a60c460a10d60a23055e94d30592f729a2e5293dd63446d2788b53c4b3abcf71e729ae87e9e71d4944364aa6c2c2e5ef119690b3c67301,
  0x899b3d4fd0ff7e9e719324668fd609721fb753059369ab860c14c925af527a576639bb78f5172929217e8c97ada6be57466917752bd3d24ac10c9306af3178ca,
  0x5a5bcaba3a86adec946736325574e56fd7bd41112ee1aa9b05fa59c6f2428e921a6ac5e212147562f1616be5e88ebc478c84bd7acf47a8aebf4f51fa7ad4ed29,
  0xeea9a0c5aa6295a
         ]) (by decide +kernel))
         (br 175
          (chk 9 4 2 2 4 17 (p512 [
  0x152d6688896e47a53016284469ec2c845b8f65d6aeb7b34f764b3e3a324f12328884bc7511b4c0480a322423388879c853d8eb3cb79267999305105a1bdd3e8b,
  0x92a02c94b4a4bc4f62b89ee4d85868a589d74798ae325058c8b389ad43059e465e63de0b4fb290512149b2415ec94982f126b35bda453e429e94f4f6d23f5196,
  0x3631d5d0afa3b0466b3de6132b12bc96a433d1214f63a88b3d674f21a296ae7b9014a4f71fa94aaf0d4aeba4e5574b4829e3191263c59e8098ac91e6788c95b8,
  0x4b496f059eac49ec76af6b0fd4458e578f53f5014b8b925cf7152ff4459e4b4f150c9ea722eb3590bfcc11fe678cf58c45763dc933fc4b93e7f880b24f1b49ed,
  0x97aa025d5633dc9cb05e29691d88c9576cf07a95af13249ea272b15992ca5620b36696ac93c63a092e4e1a959478cac4a4c76720949eecf5e64a95ad22227fbc,
  0xf2c633ade5b3de4a25ccd24280943254640ca479ad2eabad5e616f634b4358deb511d11d7890765153399299d662dd434445ba22959822dd6a4e51196d746092,
  0x14f59093d5261a5a4fd898f53c63a21af3444b783ca4cc14e55d2bed2c2ca45b97a4659b3d9296547435a2264a7c872ed6ab313a2752e2dc4e9529911db2e8c6,
  0xbb808f12333d05d339772917af71117ba0244cff5db064a16f3de42304cd94c1501444889324d8b7579eef1252809ee5b501496424ad258eb26bb692525889f4,
  0xbb26c869bc5254390a26b506f21cff4dc947b9fe4062250d112ca7fc957648490a5a203214ad6b5d79e145da227898a50dee3ccbb9e878a6c
          ]) (by decide +kernel))
          (br 215
           (chk 9 6 3 3 5 15 (p512 [
  0xb5a92d19d67798ae925599367b23c4f50b928453feba4d966b71b90b22267324ff28e2ce0af311e85add1651cb4a253d1165dbd54e2bb3d28e2deaeb1c16d76f,
  0x652c6af291ef1db39fe23a94c14c489d8ed74415ea19ef141582446c75728e94b02bd95d9e9136741dac1fe672dd763f8bb2bc78961969927b09ed86ceb7928b,
  0x51d6e799053c4767fa6c7ea3a889114990e27b0579a5c20d1367a0a4150e19c969bd6e252b2df49edeeae1fd111bdfe16994c15e79baed9c4f5264f92b6793d1,
  0xce4889693fe9b2d5a83c64260ac6969feb3243132cac2a52b4a9a2d290bc52d9ea0e4a20a7b0af649e31d14782ac447bdc22d0d5b8b77fa2482aca58cf468d3d,
  0x3054184161b29475212629e8def711d679294f5218c90baa9292dcc91165d96f0520a78d550725cdd5c25dea5ec49d5c66c860a52511152a6a6280d5cb289b41,
  0x5b9e64854e830b741a336360c5a9214a490aa5ea809e24a4c93c464a0ac1ae92944c33cf78e92524b63192f788bc47a88b26ed22bb69534a74998
           ]) (by decide +kernel))
           (br 205
            (chk 9 6 3 3 5 16 (p512 [
  0x120a934789b22369116b2af31914d586027ecb48587ecf6c258c1403a1d6e2dc9f3dc4151919b675fcb79286c27e0aaea9cf63f4a6a7a7fc148293d2d21de76f,
  0x9729a1ff695356abdcf6ce1ec379662d4c12c69eacc8b29dfacf42c9e12944577694150b7ba0e4b570ff5a57bbf94e5f51922ca71fa53a4c63ab827ca745b3cb,
  0x9e2b32ee324344ac74f749b3c4a53d8ca1a85bfc379fe4f91940559484595e280ac59e23d5541616060b3de282dfd979e92926cd096abd885c8505b2c6458663,
  0x44501484f329c3c59e42d1319f1125a82c76862528ec15e75d4bd9c889822cb214ad29be92b2569eda54d82888cad314050d4a6aa4042dcc98cc2c7e8b3788cc,
  0x3553ceba2dccd1699ea167bc945b9e61fb3d42cf792c845360a7885b8f7053c5363f58521657add1241498ad2f19ed7442e5a8c93d224a1bdc79abebabcc0506,
  0x2032d1e2a19faaad74a71829092d23d7bae96e83101969e6644f74f4fd435013c479a17219294e3247bc050d17d8e8ff4796ef11fabea5
            ]) (by decide +kernel))
            (chk 8 5 2 2 5 16 (p512 [
  0x4a169baba3c3060a0fac72a5ea2568ebd56a09ed654360a9b05ae9190c97e9eb292333db588cca44860a4756af50fd3d53d4760b5d27a192fd3d6528edaecef3,
  0xce888c57fa6457a9d261830b3dc85a9d3612b59d9e57aae3b27ab58bbabbfd167b0de1e35d67ad62731d111aecb5194593641488abab529c3d8f567dac67a2c9,
  0x33d175d26c7ba0267a174f438b112d90a333d42c30516162a9a16991ea8b5d87d4dd5dfe6725285b4e6387d0c59ea174f7f8c7192af3dc324cfab86f33d5a7ba,
  0xd9d5767a2ca990b444305ea44dfa9914f8e8d24654e931e259d579088d4a857642fdc59193c485c84768b678c61fa8b1ea7889d3c5fa9320a7a8f556c2cde166,
  0x1013c42be9efd06f4986f67aec3d61649849bc6aeb30b94f90e4751103eb4
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 123
      (chk 9 4 2 1 6 18 (p512 [
  0xb67827e0a7ddbd4749464a8278c4c85cac649771f9c9054dd2b44eae2f44f5055e96a6299a7ac2c64df65d9972f085b260b2b1e285a0a42df32528278c4e5b43,
  0xec9382893788cb2ec65c2c4ea8293588a7a5297126a711149996af29ea0a5efd2c64a4f9859fa8fcd488a173d1fb1364841445cdcb964bed3e0ad9bbed132ed0,
  0x32516a089299218b25a0be696abb595f090a3b417ea9694890d047eb2e629219ec4495c95f2444968c9b0a56fd5e892be495a52c956aac494c9a0c2eaf13031a,
  0x9410ab92d8df34b193398fa0c5e59296af6858b3cb496af71d0c9a0be44e5564754b4b592f14784e55664bc4fb272a5d1d1f2ba52df65d925968fb33d7f2633c,
  0xc33c9724e429c98f859772fb18f916b1d1272126f634e54b19e4447cc86f63e6c63051d44494be51e293214e4b4d2e5f0bb983e6229ea9b6310e4c556262abb1,
  0xeaf61f6227a9f75315753d7653d2d476e64ad11b1ce43e56382c8616931f629f7b4e54b17688867956bb9ca970b216fba986499e33c84aba962ba55df30590c2,
  0x7a78a0aa9c4525bd810d41649eb7b90a720c9829ea92c86c619363193398f8b7cdd7316df6173659f72d1f25595a32d475cd6364c84b1c7e56222f926f6f3d45,
  0x15795aed1147cfb1371
      ]) (by decide +kernel))
      (br 165
       (chk 9 4 2 2 4 16 (p512 [
  0x78cf42d054c9013f4cb7d9692c4cf42d6a1730ba08b332d4194b343ecb3524226cd4cbe6160eea4c14f93d652216949fb053d54ec72e62ceae27acd89abe42f3,
  0x56af78860a3e670b3b5a1c8f2af0b1053f592ab63c4c9292f3ec7f9f653c66523fd2f2e6a09f71915dafacf131014c6324be52a74b88099e4dd2f7da82c12166,
  0x7c9828bd0482a8223e8cdd52d559667da5dfa5795d45c4c60aab262b720a57f271f14d4156e57525535573d1f2609259cca448a2e4a5f627d665a45a8f962c95,
  0x2ec94adee70b176909fa3f426562c72ec90abe0a4059e19e5cadefd2be2e25caf27c57a0aad2dc4bcf96499ac785accab9210ab305f29cc14334c192c649ecb4,
  0x97b1918a66c347897a55b1c5b99e2ad8e3e55e1772525dfa27acd16e678ab638c157bc47f99e2acff63bf6c71f27a82c5c5b90d9b9fa8b8cf2bd1731ea6fb16e,
  0x4c4294f95048b66
       ]) (by decide +kernel))
       (br 99
        (chk 9 4 2 1 5 17 (p512 [
  0x1bfc78c4c7d94f79a32a18f18988b9bdbe521262ae4a59b24669193054a559722b4cd24aaf64be6172d1622edfa445e63cd5795a6e0f955bc4b9c4d2b8fa177b,
  0x25909fb19242f312179cac3f4f12bc78aec7f13a39194d43792e464b14acc966de6c1c16175719a5ea562f4f31e220c9317abb7fa3a3ce5747628fd232465e6a,
  0xb9cdbc2ac55ab62644e5666de644caf21a44519798bed3d4197956fd0773d60a2acf37fa8643626a7c8460888a32f32ed437e8446baf344e432b94841b07051,
  0xc2cf5a1885d1d2910ba3a52cd19a43a8eafa6ef92822dbf494bd5e65a4bb287290f95f6867fa8e24d1f130ab44d7378a32a0c7c7e87dca5fef32822ae0a88a1b,
  0x19296a284b5528c55581bac4ab8f90585b2c85bce8f2108baf898a0d5f588b553d5629b053fca560c378f8973052522293859f61fefb465738991f44c7db24a0,
  0x11f23f2b23f2f23e5598a7d95b95bc50b23e4149b9fe20a8ca0d375898f5fd571f659f649425e5e3e59705446161330519a24df3677983e4c
        ]) (by decide +kernel))
        (br 87
         (chk 8 4 2 2 4 14 (p512 [
  0x9e4ea1a9f4bc2d37abc842f6262de162ec7eda54d0977ed6caea8e20abb32cf362cad371254e972869f30bab855cc588ab72b45d47107010b9436ae8bc2ec72d,
  0x5c4fa324357329e8e8bc2ec61e65dcf462a5c889e6192f37cd7c648fd9ea32ab182789257c8f327ccb2263b2bf8b4b94344caea86fd55cac6bd0d82a3224cf32,
  0xbb252315562b694aac97aba3ebdc4cfb1f2ad889ca6aebdcade33922e2ad7f898933e4b78592520ab729aa1aac20ab725d06fb11fa1cac529fa27a32f30ab41c,
  0x62d1d411f23045d956f99ea3b250b75da523cd8f27d2e51c62c4c89cf5572b405370aeab6bb4957b89ac695a523cd198f8c92dc
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 15 (p512 [
  0xd633398f8fd47c4f58a2af3d7ea3e8ca2e23f5b18a92c451990a4c92a0ac7abe97a2f439590d2027ccb44ea1b191625ba328ba4c5c9612e65b431f286d061763,
  0x41d7a0c338b3cf547418ff730f93150678d7e424852f23282d7e7212f82c84679fb111214bd3d92c665a2fe5cb34c10f965d3d41abe4d92ef146426ebe4b888a,
  0x4f64a3fcc118a9eb1f7d31a589835f7892128e3e6429cc96335719a94862bc5565e92567cb62623b2d16e2dd064bc1496a0af985dbc8c90d0a53e59a62897c15,
  0xdcd0609304ea65f19c5adcc6baf8ff2dc446868cce63e3052d2a79b8b943495170f6d595f2e4b5babfc3364a3e583190975cc5860a7caade2314f15cd197ece4,
  0x5564f4cf156ae9259ebf6a64c52d253211822adfb11a1cac4b849a325aa82b14b4cfc590166dff0b2322cc7f9085f13c7ea224475f5360cba8a52f4f11e2cf96,
  0xc5ff214b92d13a96b147fad41e292cb58aa39474ebf5564145b837dd5565768efd4a4cca32162ff12d78aae7a3365321afc4c7e92617afd3e6be5749296a7cbc,
  0xfd64e32b31fa3262fc6566830fd9099a2d7264f579506a682d7c16efd4867a3f4f92f4b10b52
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_9 : ClosedState 218 (0x2000000000000000020000000800000000000000000000000000000, 0x22022000007ff700000000000000000000000000) :=
  (br 135
   (br 139
    (chk 8 6 3 3 4 17 (p512 [
  0xd2ecc35c9110ab2ecc7430a92ee229329b25788431963e4f15d9092da4c449f25b996c394ac4324cd659375051127aaea9ebb49f0657424eeeb5aeea65dec75b,
  0x6162dc306138717660a9a49d7c84e4c60849986f930576565f61ce1652d0b52dde7b5330629a8ab06b19f6cd4985dc254b5742dd637c94a92c2ea607f85a2ac,
  0x2ed268f61882d2c950b6a71769355bc4a0ad655589506ba7c865d355d11b5fb9849bf46585bbe6134b3c55961ca4a4a96ac90512d668a0ce54356be47aa0aa53,
  0x1437ca135f9e8b71119ea5af98a9114d5397e8bb29e25af94e62ac3c5ae429b0b4559a57b064f5832b28ab054b61911b1cdca5a0a304bb0fe5f0bb29e0a29d0e,
  0x2ecb19dd152f23e62b5952c5d8f952e873d0c7d0d4953e0a848a5be509
    ]) (by decide +kernel))
    (br 169
     (chk 9 5 2 2 4 15 (p512 [
  0xd5886331460bd4b11093d6725ab3466bf67a2733d8987da6cafb187e99a7aab2bba587ac44948915d992143446833d3f4f2438bb61be49496a335767ed6ce6b7,
  0xc847d047bab26690ea11ea2f4c917666ac5417c8cdada4c31612acc442aebb4b4ab7cd0d5a2f4889194a51149a964a1bd830b1ea4241e526ac8c67dbe59a1f2c,
  0x4b0277eabe88aec3154b2233d7e95a5065b4d14a1fe22111aeaeed63dddc9384ec143fbf4f55d8f9a587fb1b063ec31ea177092942b7095e672b195baebd67aa,
  0xac4c558c3e55758de29320a4e888b14f12e5f24b49d2e529529053f5113c4274f182a22f560aec7c8f5272f95d94a548c2ce4a695757e72bb2af4b58d82a79e9,
  0x423e0aa5aaec52c488ae652bb1a77882bd8a56a3d577c8a731f3d1ee56aaef9a5c4c2ed392a5f2324fd52cf95289d1fa5660a53622bb2225ea9d8213952d8252,
  0x16a49c448298a7a8316124c972f97e884bf51157c1f92dc7d349adde3e1111fdac8fad8f90fd7ca22f12f4534c52d55b889faf59e884bf
     ]) (by decide +kernel))
     (br 91
      (chk 8 4 2 2 5 18 (p512 [
  0x21f2bb2e5564e4618bb3360b2989e2c5a92611e3d9163d4670320a22d834f60c5769a888c11cd86294c1138f621d27738582db34af1162b926c358ed642eb737,
  0xc37cab7136089b162bb29d0b206c98f9c1941306f921c81c2c58d7cf22070564a4c24d771366ca42354119359828415fa47df2c11fac5618672a4828e661a2d7,
  0x32df2cd5493d1870b56d82b91093068991329e85ad6478fdc1a269362be4b15d99220afd0b97e905b5a4c5adf31357853a165dc1422cbb19c298285da85f2c30,
  0xf52bc53df264d0c5da4ca18a1be52188d7c98dac3e6d71320a21d098590923499658f94f55b21249a070b20b6b0f97d91715578
      ]) (by decide +kernel))
      (br 175
       (chk 8 5 2 2 5 14 (p512 [
  0x910ec13d4a6b263e14d7e8fb60bc4535554d54f7e94f60ae49a982c19963c4bd2a478b04cbbecf5650b95dc7c789529e9755354f6096d20b3d9c91f65ca5f2c3,
  0x4be44990a4c58214939a9e1269d6296af1305fa1438a9623f5251eac15d8935389322cb54293165bc67ab2878b1c7885cb1ce6a713a26252b14c17ea42bb9490,
  0x49aed8b3f45893d47de29497d4a5f6c923eab89d11e5ea425c962bb057658bb29aa6864f515596269
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 22 (p512 [
  0xee3f05176ac853b047f31cc18f149a2ca4a7ebb82dac8198f0b2d624cbd2aeb5bf5766587f21c85a2c65d2ca5aed8232c8b294fd0b9659825ea173d54be652c3,
  0xfa49d1129cf50dec55d8415117eb14c95c85d5ea7edad8f7d182b58ab1fa81dad0b1f87c9eabb31cf78b8f8c1176c5242a52aefd0cb2f58255d3f4843ebf5762,
  0x5397cd2c26cfe78917634788b57462962828ab3c6fa4466f631373e4ff4b659053e47cae5093045e5262e692aee22828939a893acbc6af779e87ea0a819776b1,
  0xaac64a127c89688b60aaaf52e4f9ac8a0aaaf5c1cde1650c648b532557571263054d478c1424c93e4818ceaf3708b176273595962261c60bedf33f176c297a3f,
  0x6c4455d3f5d94e49c15e2415793d4aba2d03c5d647a8f1ac9fa31c3fa9e0a8717da6c4ed6292c3bd543149415824c59263ae47c882af4c50f56490e84ad6fa63,
  0xe5f293ab8c1176b1bc46595a6082e4c550e9265bc4c14e69ab29bc61577771ea9b8bb55a0a5a4a4a7375177050b95d93a60a6ef9a685dbc4c54c5039aac4155a,
  0x2d721828895664bd58f4329e14d88902272a6abb05a5aec3c562829f27f0acc467eb1a4d1e1e2b11e260be4c1c15961115a5e25e453d83595c8f1525319aaec2,
  0xaf2ae1cd32cb4466e19acb4943ea129295e2a5416395766df6c6534f51927aab48f44606931f2a796219258bd56a2d4ad304a78cd2f55a47a2260be45a97681e,
  0x7c8488af7caaca0a9ec965df5250b14c4f615e53d377722c9498e539166f6498a1bc588c94b91e29b5d0df575053645cddea88c0c19357948426535765a22638,
  0xc912a
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 159
    (br 151
     (chk 8 5 2 2 6 14 (p512 [
  0xa0cd3060b2949513212c5a0bcc57466d942e59b6d3fe0a1e25dc267a26c4b8fd94c85e6444399ee1fb115cc49c2516a71297c9e24459ebba186296a9ec9586fb,
  0xcf2dd7c9ea2a3e4f184a82975dc4c22cc14b88eca44bc55471298ea2b5d28f2563830612974d9862e4c719e586527ec855d2be4a58f256490922ac730c8aa6d6,
  0x52dd6b4318212182d25e230482c558e212a15d85bc14ff1628ab1c828eebb09d33d15829fe2c2a751d15639053fd7633a5b0cb089311ef114a55cb5b08f92f4,
  0x27aff078c159a15af12d9113dc2b43dd729978d7490a23411f278a33094ba4ca5a9212290a5d9a25c4bac47ba95e2037
     ]) (by decide +kernel))
     (br 91
      (chk 8 4 2 2 4 16 (p512 [
  0xf58aab57c4c468c32430911948a4252d1e5ab360a888cd3e484dcd4b25a82cf55b7f8f5091b4c242dc543d61266c847a8f933e2b199496b314a08915ec2556bb,
  0x308a9297ec15268f85727a96127052390518d4dd164747e06af1837c8c517d484e7837e87c85724dfac545aac3dabe12d2640c55b14af97255c5466bfd160f93,
  0xf52d8668cf51ed251d6b053fc948b58a986f3a582d9e64d8b553927050a9275fe28f058ad2ca5c7c948c15acf5fa465114542e4c98ca2a334c9455529ea4e6f0,
  0x4858233c8489394c8460c459258456511475472a612cf5a8fd33488ad62af30cd3d652798cd3cc335262ba2c6727a9487b2128b668cebe26c7b4749499e62982,
  0x454c518a8ad2c2bab649cdc7ea4a908fd
      ]) (by decide +kernel))
      (br 121
       (chk 9 6 3 3 4 18 (p512 [
  0xd4da2c52f091525f55e4f64e41461c452594bf59245529062cf5152b915bb915b0a5227a82b15157eabdf2ab0b54d92626ccf2d52e5048e1215ac145acb5571f,
  0xf44259e42563210e63e51e2c4a594c5422d9a5a9ff1d4ba6c8983696b052f68e9e9273fd3d44ca98895b454ada2aa9988a12649d52d3d948b124c2c55e4a4af2,
  0xa69eb2119b1d19a7dc5464ad6ae909455828191d54b3caf94a5c7a8cd6785b3362a3043059219260bd5625b33606414b110564ca42c52949bed5e1297aac5033,
  0x9093ed1e7b23a414f57f82357305b083d61281ad4c19e8f910566d862a8b2964596a5491d23b3d56d9b376789303c39a5a4596b5f07b52a1d8e24cfd19224dfa,
  0x2445830514a47986fb1622c493126fd536423f64ac9638c1297036783f5f67a99a93088a430940d925707323888a425b64d1d5f290938a821b3419a8ec16127a,
  0x73d9875b1f6414848b17d9251f3152c53a424b55cd855f3d0fe7a8122b97db3526cf0b945860aae8b61a0663ab737152116c19b9f624c870ad6698652849b356,
  0xec66b1d2d49d844586496c6698a41562fb20a43916ff639594445e92715126b12128a9625a88eaf1853e696c3b0d1ca388299309266be2c55e2e447992c722a4,
  0x3ec7da4d831f63d586b5926334f5529214c53925af507b82a3acdbeb1c19a84b
       ]) (by decide +kernel))
       (br 161
        (chk 8 5 2 2 4 15 (p512 [
  0xd9114bbe4cf8acc25871daf81933dcf905c18f9af9054a4bb49e4af167aac334c74f503af830d8329067a2de23c4cf819873d1178388893126a730cab31e3aff,
  0x28a4982f120a648f1324674b08aa42f97daecc7948b924253ad6f14145dad6c788862a2e3ac30fb5d91622d0e8289ea52295f2bb31eee2c4bd14e27ac53ed2d5,
  0xbebb1f240de292c74669ea7888657c789f224ebefb5ad1619af141452cfb0ec9478d3d77292427d8a524ca5aec25ab2d85498aa3f4d033a59f649d2147d83598,
  0x4f5150f988bec4793d45606a71037899a7a9f292a4c789264469e3da4a41460a4af1c185ca9a88c148a8b58fbc6d63054d3063c5619eacb1122282c86
        ]) (by decide +kernel))
        (br 137
         (chk 8 4 2 2 5 14 (p512 [
  0x8a07471e35b7f95d0bb7caad0367e4c4969a4942ecc724de2ac9094943da2d923f57aab3e503212c3a39031761829ec16c2c30fd889f21f2c5459155daaebf57,
  0xe28aaed2e24acf7b95b4545eaed4b24aa5977475790530c2be8eafad47bb24a39869c95f4764a88b1453bfd16ab0896355e7b97615e5dc151e11ebb52c63a427,
  0xc956c4e9922ecc119be696c30b55d8c34588b272bba5881a4c8b2dbfc5da5c4e9268e88c97266aedf27f992cf0b9b49053fd6a5a565455f214e29cb73d454cf1,
  0x17a8196c929f28e8f13e6c2294
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 19 (p512 [
  0xb0f9678ce2fab63fcdd8623abb22c934dd771763d478aec78a4d774b8c93354d3d482c542232578cf466993652ca88c76becf176538bb0775dd7d9e61d1e0757,
  0x2a1fa649f27fbec789ea81df5692fa7c9ff5f117379e8c78fb0ec76b0ab1337367a8e2249358c2949382aec7ca2c9ca224e5117c91f4a4b52f58e09e3db1516a,
  0x303fc55824545ad753d1f6c178899295eac310516daea9b037d861c0c61926bbaf85ab0d572567855abecf1e23c55944447a2c9357d9f031ea22c49bf4f53e6,
  0x2522dafd2f67ebe62a8e882a3b3d4a51592d7c24cb9304788f12d67b151e254b151737618f72323c4f588aec5a8609897896305888949656495b0507eb2bd673,
  0x33e4ab7e97b92d1d2640cf13f55903e5634d415768190f1522b4710e829153c57651e4f3d0f107178a13115d85dbc4c70715da3d161f2bb22c5d97a93cf64aab,
  0x45f2bb61aac4794db184bddd3753e067d8bd4e4ab3ec1fe9119c8f4bc0d9e40e8f9327a2d858bc492b3488d1c78cf5763242ac849e263dcd763c60611657c0c5,
  0x8649c4606454409ff391e31118216b117899b030a18897266a4cb19a31f678b0c7b16c93af92946505a5c9576cf0f917a6d5d867bc4fd24a8886da68e2564712,
  0x86186c70ff5e9f25b1e2668cd3fbed262e6ff3e4bd30cf6bb0f951c4460a3c882ad479849253e5118aa2d860fe1ac3f4b3ec9c95f4a64a8ea2c2a6be9320a9e9,
  0x7c8849e24266e295fb5f8eb0c60822d374e94ec325c61a6c0cd86b1819f61171156ec614ea933526ff02d632ff474425fe4e6b23fcbd2e65af90c21c5f282c45,
  0x29c7ec0d834944994e40e32ad831d26fd8a9191fb1522eee2f641559bbb1c22f0737888509928ca74454b10f258a75e327
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 147
     (br 139
      (chk 8 3 2 1 4 16 (p512 [
  0xcd7aa48b13062af922a7c939c08fb0ef4ba4a5afdb0cf45599e5d860976fd456c22eccda9b2c25a3c549cbbf58644caf2ec579762ef2efd55857aac5b52d975b,
  0xe828586f11e2f55a841696c30aaa630525586798fd5dd85823c450df25e9e3052e696a934b5c8f33ed9a1f6c33cc24df6af20a60972bb58c54848cd4257230c5,
  0x3c67884b3d1622de6a18e6c3156534c11f289b0cab7e953668fd61d833ee863f4fb33ed6bb14378a121f2fd25a8895ead828b0be4f14a8f9424a92bc415f3615,
  0x2dabca709f788b598aac57956b13
      ]) (by decide +kernel))
      (br 169
       (chk 7 4 2 2 4 13 (p512 [
  0x733de22ac3f8b531d564fc7dfa27d5733c176fda3a3ef9a5b0cab83f557473de9688862be4c133420a62be4cd30511a39794b6b6465ee8f24a98a2266d5d7713,
  0x793e63e236323ea3d2c4647e85cbe531c3c14de13184a23050893de0af507b23cde4158a5cbe5563352512e558f5335270967aec8f9251fc4b4de9bb05f210d4,
  0x2b61fb05245ee8faac47f1e5951f6
       ]) (by decide +kernel))
       (br 181
        (chk 9 4 2 1 4 17 (p512 [
  0x8583051fa9897a58a7a60a1211fcfc14fb0fe7eaf436b06c2f95d97b20a09c54bb1571f63b0c0f922c49d5e133d79ac61ed63037c15e2455828b31d865edef37,
  0x1364a86ab1992c561829e230683731e6fba3b1c5c9114f505788c164823dccab1ecb9a0a55860bc4f71506f78b3d16206f161c67aac2728efbbd8cfb1888a125,
  0x2e4442237d28f6145bcc24e0a445eacbb9849bc4f73e48b55b3c589561693e59a8885e957053358a93b08971b466a86f93d4ab67aeca79f620a3cdea2d583789,
  0xac93e5e2455258c87c94e5b7de0464a222ad41445fa56d1584d76c222b050c55594ef33ef17471e622d1131622e86f344c1ec5abc60a7ab2c65aae4154f9cc65,
  0x6d3c1519bed5c8884e9ad3c659133dd56458c3ae7033ec82a3b4310555a62a0c4d927c8f32ac79a2c5793e9aa3b0318a5ec4461ee655b2c3f592628f9c291d20,
  0x10322cab11f499564598a8ad8427e3e45e1c9c94d15
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 17 (p512 [
  0xf592635f6f919e4750365a863142e62a3a932fd2af251967ea4b1d4e8899fc7728467cb51160884aac909631d5a91d126b19abc488a3a24ab11631178b1e8ec3,
  0xd436b05254f45ce227f40de23f43599e15d1f399bcfb0b547dfaab18a8fa0614ac95a8fd3ec22cde7da7583611f337116c77988ad0cc5192a918b1147490854b,
  0xa58de81866d163e4cdc5d5c2659a2127ca85174b4bae5e6304b92974765884dcca19f28c8f9b9a97833d5761ef132ed56242474c0cd612f39bb3c60a329ba122,
  0x4fb78d0c84888ad462a2292abcbb82853a12c9798c91e264d5d8e18afd5ec4d574712e445732234745851e12cd3e4459472d88b29e96334f923b094ba744f8a7,
  0x63ec7f55d1e2c57263aec64862b1c933788e22a84b1df6f31529f1f2f1c59613ed5732ca0a122c34d31d09649157abcc2ca7da836131c316d2c97e8b17a857c1,
  0x96c9819f67cbc53e4545b22a5894efb16264d2c608b6658f9424a732d03b988e3e509196a90a7c3e169620a84b0ac77d8a532589504a711ea5b2d6b61798b99f,
  0x275752d633715e5d8c9c1a262c6e6658f7494fd7d854a0b032bccb7886f3258e2e58344ca09037332c7c94efb5e8c1a4d73116a5b2c1170564becf90cb0e6ab9,
  0x2cb0a9a53535a591d53686c702da4d5e6594e3d5053358e3d5562bc49bed191f266a9657a6a3ed4b29ec29f1057ea94ab5c8c70fe6396d4b58d3c306122d4c11,
  0x4f63a9a95d0b2b174382c5432484d860aaecf57247c3258b5d4f4a716a4d51d9ec2557571f255972539214b69a314c8a62b99a8b5414a715eab115c1a83619ed,
  0x1f341115acb1ac3e3c5a6c2aa8ab1f361ace7c4b8f9
        ]) (by decide +kernel))
       )
      )
     )
     (br 123
      (br 137
       (chk 5 5 3 3 1 7 0x92be47c8bb7e983531527c94b3e4fd929e233d8347 (by decide +kernel))
       (br 161
        (chk 8 5 3 3 4 15 (p512 [
  0xaee8e1e34754e5af9121496167d82755a7eb2516a9a7c55e5218ca59f64bd2e7c8c6bb196818a68b12d7c9e2938a88aae4bb27c318bb24d29a7903c5a5e42cf,
  0xaf50b9b2e52c958903242c931498a52f552c2c126cb05324cdf57828cb196f12eea78bbdced3210936597642505506e76329f4b979153348aa3c5ea9eaba42a,
  0xc5093c464c852512612f094854b5d94e7d84bb2d1f648b5252bb2e4fb5ecbd5322a60a8222ab982860c15ea32c8b12f3060a7aa632964893093c5aa7052d44a6,
  0x4
        ]) (by decide +kernel))
        (chk 9 6 3 3 4 16 (p512 [
  0xea7c2af190c93793a6392f1d65aac0db0555cf1324fd3e5976329e430f9859052174f51d964251d978a0a1266be5fabb12e0a97c9ccc7559575752d5dc7d2753,
  0xf548b2c7c83ec163e1f465b24f98ebf5564650b4f83e556272af33d2fb1b2c6787cb15193d556bb31854a8ecb3f44759663cbc33485d35967d93942d2ebd12e7,
  0x42464c868253cf11e26d15a8a9eb210cb5c9e2734b94f4f5412729ea82acbe66e9397d8c4b86f253691ea916488711e48a5e5e3e50b5d9f6464f90f1639f2368,
  0x9eb391ea559f34d8c8873249aa82f94244b8bb398b949903b589aaaeaf7da78bb55c78937b293e17a5dc55257ca4d9e17a6488726d2f0b2ec8288a99f578494e,
  0x2a2acb90e0d03a39153ec8a8bd3d4c98493d4cb2c5d9f655e3339196928f14147ac56ba28ec990e0c92aaf0367a4c6493e1f5211572539866be4c94990966464,
  0x1e3799309ab99fb5b2c82a2a266aebb14afb141aea9a173213ecbba7e0e5e3ed15425211f28a8f9455fa3c69b7b1f697a4265eac42533570fb574f98a82ecc78,
  0x699211d78a3d9e2328f26e9f212649eb0b1972960d1ca78ad6699223c66993572b2a0aba5769a1beaeb5b2ee642482a9c324e645a643988f31c86425154b8f11,
  0x5341d5ea66b2c8b18a22d9222c9b5ec3794264e1cf623c8b4fd5c3791621cab95f376698355deb4f094c659b42d1e4fa9618265a5e9ecf1593d5316
        ]) (by decide +kernel))
       )
      )
      (br 87
       (br 177
        (chk 7 3 2 1 4 11 (p512 [
  0xaab74f55ec21034962a7ce0d6b9badc9baae4b53724d577e85abf52d8fa175309dc3a963d4f117afd5587318c9319ccbade3e23d4bad8ab1cdf62c233be61717,
  0x11f2f51511f65be4658ae5592633866a4cab0c7558f949c86ae0cb4fa5cfb2ae9f0b1ea8c9fa908793243062af920afd5c96b16b8
        ]) (by decide +kernel))
        (br 99
         (chk 7 4 2 1 4 12 (p512 [
  0xb458c922a928893ea743fbecf6f30c967d5f0b562d1de622b0b47e861167789848515a3c16963f6f6ab20a57c6685de6224ab899e251d1342ef601685cde0693,
  0x28f0350c8b44c8294b465057a89129932528992aea598a8a9152f8864
         ]) (by decide +kernel))
         (br 144
          (chk 8 4 2 2 5 18 (p512 [
  0xe334c97da6e1e689a124a50923b24849094b59a223092ee16974dcf1aba4c4f5f27a847d92f37e9e22e54f494b15d8789fac91e27ca16c5899130b958bce96ab,
  0xd53af3176324bb5ca52788948c97cbce96446071315f0f685a5e3ea785d8a779d7e96a38324e69721242d475ca2c212cd85a3ea3b2c7aa16bbabd0c8a8b942d2,
  0xa8e8889faa6c151da3a16b707ed7509ab94b1e484b268e162448ac992895353d27cb14bd5cfb1055894f4b5c90940c7ea06b920b2922a3268e1f309aba06cd3,
  0x9ba974703dca4b94de
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 20 (p512 [
  0x3a975f42cf3064927692460a7ed1e522734d294a3c55ea22b050973d97725d361ec8f4594d60e9f0b0cb505294460a848a7a5b057ed1e6e24c9b996c952de303,
  0x914e9718251d9a8b79c54f10299e6adc25f22ed4778aae261ecf33d49722e3cd17829eb1522ef1a1d2c1e74b6692e1fac94253a1e67db34973257211d7e8cd2,
  0xe22c4c14b4b52c294a8eab252a3c95192ae5ea5a424b96087dbe4a12c4c15253920a5aae42de1329669ea16b5b51d57157996151d5725ca728e53a2c5baec2b7,
  0xd19325e7093f4f1097849e243498ae9fb472dd762dc8a96e13e9762c3b5cbcc5baed160bd325f3091095758a64bf451d1e7e9255dbc5571307f659764251727d,
  0xdb099632c2f47d22e174f29e5218258bccbd2de725dc14f58a813c8fa524ea5de65d91142452b25570511f455e6a99773d7e852a2a64aade34312e49492a220e,
  0xa364e128cc1672a787ea7d5f9ad8442455ce455e3e0a8cca73ef328e5b878932ab2dd764444d9965592e304f90d847539ce175310b948f31e6cd524f5608f30b,
  0xac18d2e5653d399731faab3d89c558fc82a5a608ab2d62aad9fab715d58494dccb52d9594b557472797324d1f2167ea2a454e6970f2499fa8faac4b62aafa3a1,
  0x2e2c5592944987f8f948f94d47d2d4849fa974e884be4f5558a7c149c98220b3d4d623096490922b3522b39212b18c8c90c93155b84aaccd969190b6b923e85a,
  0x424a3bf4b715f49a3e445391115f4e6c5c25
          ]) (by decide +kernel))
         )
        )
       )
       (br 177
        (br 99
         (chk 7 3 1 1 3 12 (p512 [
  0x24459220acd32455bd45895d7ead688992990bb7ea9e9a26d823f47fd7cafd0c4dd5c4669602ebf2f61c7c4bd9296858c150b2167362890a1285905abcbe3f5b,
  0x8cbd4306729a8cb186c12fa92c0dea4159b571923d45a682a1a5e132f12f42d113d57a424f540d6
         ]) (by decide +kernel))
         (br 171
          (chk 8 5 2 2 4 15 (p512 [
  0x142d6196c843e50b609ea668c33051f7894f29f2f5c559b0855bf6a71919a1928cb34fd2d8cb4b8d69871147de22169ca929ec151119e649e27ecd6c24466f03,
  0xafbf53111d86938abc49297d455654f57949511618b93f461bc6be446a72d0b74b5f27ac2caa9563f4cd496c253433d11bc90592d7cbca4aa7cbde2444aca9af,
  0x13117ac32d4c10b660c452518255a223f6c25a99b1516a24cc318f56e7a8f8f567ce6229287c8ab889eac3186928c361d25afd0c0b9
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 20 (p512 [
  0xd444b2d3d3712622c9367a6e39956cb0cd425772f1727894d57d4f4bd76a5d0e42242f93d467bc42acf16798c2b45eac2911fe125852da7a4c7cb074b40e2a97,
  0xf4f54154318a5a94324cf5316722ae5aadbc5035d88499666d3d2f8ca9625e914b5192d455d0c88884cbccb1b52657d2fa1bc45ecce33d97030e681d2e3e1f34,
  0x19a60ac51f78867a433d47c7ec55726718222dfe11ec347de2648f11371f4570e37af96b049c159a7ab3c629eb0b3c69e0ae4e5861bd7cff9bc0c4f59e85896a,
  0xbc423d8611f629f26f52cce30c9effb9cbc50d9a67a963f458b2a9ebfcf12867f94d3fd624f96c6796e4ddcc61dff4b8f91f19b15066a3f6518b3d8294241541,
  0xc4dac458cd5e222ac32aeb74f1533781b54d6e47c8fbfd533c5863c68633c3f6ca9e93d78a3ea999ebe09e7e9f30550466c64848a72d52152d9b6105b49986a5,
  0x324d6f1f1fec999618a5c9e2a085f3998667af8abbb8a6ddcf10f933cabcfd7e872115624d9ea58b71117cae4335872ad4b7cd862a4250b45642444f97e8f952,
  0xe2182f18a85b22a88ad64a6767d7cc39091cd4b57d9616d0b2ad5f54ed60c137abf05618bd19c0ba9627afd13d7e8862fe1c9eab1e2a70b6a59fe8642cfd50c6,
  0xc32aeb7170913f5f21f678be4c11f25e9623c4fd4cce4559fe7c9e32d8887a93d62e1c8888bbf58266ae42928bbf525618c3b59053e45dd874ba1bc62a54cf91,
  0x78c9462956a18c11873f57a60be4a19265a99e588c360bc44784796b0552d8a588478df875eaac82962559110fd4460aa5bc4c1336923c4cd96ae62a1825bb2e,
  0x2d5e258a0b094e49ebf4588cf669fa
          ]) (by decide +kernel))
         )
        )
        (br 99
         (br 150
          (chk 7 4 2 1 4 14 (p512 [
  0x95ec54798c3ab8f33d4c1186f11863cd9b571874b8a866c2d4b3164218685d3479c76275b0cb81909182fd5e8936487ed4d560c182a3b57618cd52d1d456871f,
  0xc4cd2f576264f32f58a17acb22285bccb6dcc7a8c978d64b99e6cd1e2c3bd905484bb1fa90b1479a12cd18662bc6ae414c5a5d1c60943305472ade2668a3a630,
  0x14950c64b06ef095343d54981aaf37286ff0f566a0a3d4cdb9861b
          ]) (by decide +kernel))
          (br 165
           (chk 8 4 2 2 5 16 (p512 [
  0xa4bc51d352948262b0432d6281b34a488b30542f182c542523c6b30554c7ebfeee0c1315e6fd40cf11faffa3c4c618cb819030fa1f4f54565eacb0c65aae0b1f,
  0x1cc1274305427ab0e525d98a30c0f6acbcc9b6499a789eb293160629cab2ee332127294a8e262bd2324a5f6464fb4ba947a8c35b6c25a8bdc5d1c98cd454aadf,
  0xae7ae0c61aec609ea61a9c494f5334d63d5621e75753c0c66bc4658e6618c35d8fd29ccd19ab181860ca53522de3471326
           ]) (by decide +kernel))
           (br 171
            (chk 9 4 2 2 5 17 (p512 [
  0x3789e63f4934c59228e4162a932d88194e454fd84a4d2e119325e65b206c321661aeee62e4fd51c6f464c3097829fac94587eb247ea22f11e2bb10b64a2d5713,
  0xac51214558255bd42654990a9a9a9ea8c8c12932185b2442ca52d64242e3a8ab35e642c4bd3985b2424d0537956fd0e69c91298a2b0961852b355fa1a2c272c,
  0x6ef3162216bba5d5909782a32287694c5921430562bd61210561c25e25951d2f4c913a62a127d7e88496af330c61bf4c53d462bc642ab1056487d264212931f6,
  0x4b894bd586524b494b5514766e0b11084a5c84a4c50b0e0b2164853bd4a6b245399649e4c4999629f3ea117e321bc1be127b1354b85b4e894bf50b37a4d5f30e,
  0x67b07ebb03a94f0b7a9fa454f65d9bc3c62a8f959525394849da6d7ee629ac90de64c2c476f75b9bb0c16cb9858c547d2db35261eb0b2742e4b18494e7b2be93,
  0x5206c937833424bb32ebf471822951542cc18294742e42484b145439c2f361fb315a4c15951522b390c1789ea64d3429b057e905909058aa131daf8930ea4652,
  0x9308e49dcc25d5932606a18cb49ddc609926f082c259a789fa888bd5d89caeea72f14ea1864bf50b20709495261264bd7b0
            ]) (by decide +kernel))
            (chk 9 6 3 3 4 15 (p512 [
  0x254d61ee70b0a58ad6e6e454a0dcd038f973097a131178b0d0319af322a444608b137bfcfb21737819033147ea1237e2de6425371114956297bc4fd61d768f7b,
  0x8290578d769225ecd3d6735f07f29c60c64ab3ede6464a7818fd3c52f61d3e2a139628f18aa3b2f2ac9cd7c294f18ad3eb630ca68f161a0655a4c829fc61882d,
  0xa196eba30478d34d3a8721af9f62c41e6cd499870525cfb8ad3c618cd8a9470c1586e70b08f85b0eba326722bb4728e479e70929a8a9fa9d49cdc20a22cc32ac,
  0x7994d3044db2cf3908fd1ea336d3490f5ae8cdb4d1e2a2d2a6bfc7ac551f9cd7c51d82669fa42ca7649f6788a5111484fda3a3ec949d0c2d996a18cb3cc499e6,
  0x324f30a698305506bb6b0cb909e77308f13a932edfa4156b7988f6583d99721b9847a42fd32f366f2b2fb2ea60860d1e22928ff3f4609971f1966093b47a6911,
  0x58b2c93
            ]) (by decide +kernel))
           )
          )
         )
         (br 171
          (br 93
           (chk 9 4 2 2 5 19 (p512 [
  0xe9ea3c4fda68f190b0c66ad4a3c960a242c354d1d8c85c9f2cd2f4c53d6160c54c4c161aa70542e265f4fd44d2141461a9e30d82f105b25d4f7ea2a85b16232d,
  0xf67eaa6b7115baaac5668e5ca72a4c2e263f44cbc43c93a3f4f192a9e3f4b940d16cd4987cb34fd1fa7cae4f52ac66bc643190954f58652ccda78f53c4558fa4,
  0x5ac7d82a2dfaab06097233be4f18a858a1651ec22c572285eacd14747d62f181aa6475057e87cc5478c0c61bf55224af93f45c94e22af93f5823f57ac30f94e4,
  0x1fa7ad752560c8461a2630d8a5e85ac5481926484e6a9dcc5a89390aa697669eb0b1392de0a44c51d5382d0c4796b25445e250cc324a3e98630d6af12a422347,
  0xad48e91d898cf3e7561fa53d7c970c34bdf2c5ba89929c8b13a1e2bbb0d257c8c388b146286f1fcc56199a30d4eb9828f11e226ebe22e96c35a8b706fa1a72c3,
  0xc459e20b154445899e61d4c5886f61c4e5e18a6f444471f22b62a8ea7479162678fd18c955ca6433cc5afc9526f11154748aa6c7f78a223344753af14559e5b,
  0x5866689323a49a9a3e866c37e8cf3f606b904e98692a4df288983531726295a3c9627a9592a41dca13e939acc162640e3a234c58891d4550522b2514a30d436,
  0x1435ad252868a9f27eb04305fb1108ea75fa819eac32f2819fb392927aa2ab1286314c16199a5cd5f4c60624d117ed843
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 18 (p512 [
  0x9ea6a6b19afb347e99e23a98b0ccf4e91114a67b2467ae5524f52ef1498b4a325a5254556a3053d54bd482929253158496953632cd1e622b054259a78a4e6f03,
  0xfa858af8f342eee3cd0bc996d9a4e4cd3f47e99b1954ca4bbbc536252c90f32b4a1ade0a3f43ccb782a336198a9a2dccf1725095a51d9f095352129a23b248a9,
  0xb55c84f61290a8e18ab1948b516a64952972129f8eb3c33ebe5cd9b52d4e4a4c13f511a395f2d7134845cc75119eb0de210b1ecf2cd26ac119a8f2b24c8511f5,
  0x69f23d9633c4f8fd53a344f89f989e51619e799fa8b6491f42c4a68e8599e64a2e32cd10b6692ea919e5393e61a622daf313e61b14c91e664d1dfa3cccf32d9a,
  0x65bbf432e524a4ee899135a92522c92adc608e6a71166594232e33096689485ed0e0a9ab0494b25fa9d212142c13f466b2cc3a3a168fb085123f4320a88c640b,
  0x5464a1cc5fa296cf1821cc8d475924151d8c93d85adc8fa16cb192f3668a5bf51142433d6ecd19a335fa88c655214559056c151652c608c639c154ecd4442a58,
  0x14f52b25696a7aa5acf4f61219a7cc145aaac9aaba538cd5aae453996aeca62a2c253c55370f57eca632f314ec5a5214efd56d5713147aca72554cb4c6862870,
  0x2ad432525a9fa4
           ]) (by decide +kernel))
          )
          (br 129
           (br 155
            (chk 8 4 2 2 4 14 (p512 [
  0xa1fefd444f31ea7899a67528f34ba4c60a1628ec14549099229b476093c5499dea42d1520a8aa534d2bf256689d13c4462a4e9217ad1dfa19b151156699d26b7,
  0x4ab57a813e8ec10f69778878a3c90ca478d343d582495e2a54553a2532542d4d196a5bc5155485b2bb0b1093fa7c7f9e68f66ac419d9a17a6199d121fb4730e2,
  0xaea969f0b28e4784db34f13f6526290ba6a2a23c7eca43361661c554d5e90b182334c946973191297ea4a8ac846198af152a741b582a68b4c953d5342490b456,
  0x8930c799053c4fe3d8ce18266b2c88bcd3e222a52f48ab0d1e4bb145651522ab527aa97a94129a9b66844b12f5425112c288b268e182b4952f52bacd21279d54
            ]) (by decide +kernel))
            (br 167
             (chk 7 4 2 1 3 12 (p512 [
  0x36095f5ac2d8fb61b04bd3357209e5de1c27976455215c93a4149d7d921afd868efd1193f4f348458c2f0e50d0b4b921a5bd43055f13e1bb2cfb50f0e4b4fef1,
  0xec2c33dfec11e6649477f93a1e71522b47af915a59f62c257d8b873ec8e962b589313ef332d731515d5895f3ed9e2b4c14849d8ad9432d5d486c2c5c2e0acd0f,
  0x22c62abe32cf3b0d1cb
             ]) (by decide +kernel))
             (br 165
              (chk 8 3 2 2 5 12 (p512 [
  0x3effc3b2cb7a685bab3052be09bc3adcff4a70a54bf4666428a915b995d5047f98a37c3b2ec2232a723c2a63282ca4ac8c319b153fabe3f494aa509c3d85e747,
  0x299cb3cfd1fababcf2f5f09ebf4f10c36087b648b7669e305097afca59607f618f6ff0cdafadd371f11f3148ca3c8fa53757f96e09ec109f134547eaba8fa2a2,
  0xaed35090f12792e3d5893c54d90a1289ca4659e61b833a2d9a485297a854982c30dc9f7887acd4525ff290f15064294cf4424fdb0a5315c185a59f948f127b
              ]) (by decide +kernel))
              (br 161
               (chk 7 4 2 2 3 15 (p512 [
  0x3c544cc7d3e03b79c7c24cb63ccfe27d1d4e5dbf43fd4e484b5ae6182bb27d1c5a9831f23b3d678cf09f474f432d9f210cfafa3f395885d927470ad49c7d4af1,
  0x50bb19e96ad25d9f6b94a6422e529649293ee620c9b0c8529094d8482d7ed28fc547dcc492bfe12cd19a9c99247c66a62b4a72c94a5fef50fe1fd2e22290d1ca,
  0x1292bea3da445a4447d2e28ecf42d16b
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 17 (p512 [
  0xd05478935b97c948f37e9927fa127880eeba96bf4609e261d357622d0930cf3628debe3f4c54a45a8b5788f1454c17e8f15d49d4a478d669b5d0cf47cb5f747,
  0x2acb5ac2d5e227acb1edfa6f0f6619364786196efd3793c4e8f6658b5575094a4ffb58fdbd97b1e294b244853d22dfaff42cdf87cd86f27c2c60a61a3c8abcc3,
  0x378fd3248b3ccb6372428888cb04cdae8f5a6ca4424b58291519a93426ba1197ea0ab713c49e0c8cdce436125a0b5305fe64a4296bf461962cb37bc70e1e290a,
  0x22b692ed613fc45bc48e1fac1136ff584de5556120a84c85411864459e52cb419ecb23e5a52ad2f13f89f22c304def31836b1e62ed162f90e4793c4f85d916fd,
  0xc9c8b5305e2bb14d5a9052d3293d6b24e64213e8ebc67acb16a4844fa3b3d78a2d9e5b4526ca589fac9424535418fa7af579a5c5856e678b0add167992d09d36,
  0x7458f33c53611ec526c799371f0f16186099a7b5b88f11e7bb5aef0e2ec9f1e23348aa689caec9b948c38aa3c669727fbcf3e372d69696b5e9115888f9ed361e,
  0xc90527a379193c4db69141829e288a4478a4a7a94d4a68233e7b2120a7ac546098b395899c305761ac3f466358b6bb1ccf3478cf1fac30fd61a3cf31823ed9ab,
  0x30c9d292c5232cd7e9eb290c5304c3aea3ef1528fb534fd2327ece430e53415e9854b539115509e3210fd3c692a0da4678cd3ccbd84a825b0cd4e62a94a82fb5,
  0x5265f5baec414fd3d58224cb730d5a7891f3d4679e6cd3c430d26479e2c554860ca46291f60bfc60c445948ec959acf0ff7e8f5908789ed8ac35d9415953d0b7,
  0x13d22c3cd9a7ac54608b979ad66b0cb4dc7c45ad63051d5ad864a53950433
               ]) (by decide +kernel))
              )
             )
            )
           )
           (chk 9 6 3 3 4 16 (p512 [
  0x9cf5c58cd574db151095760a7aa7a3d6320b53e59e8b16aab8a8454fd4f6cb8f5389f29cab58d7de61fb1fa9855b2679bf41f2ab7e855c54a7182cf79d7e2697,
  0xb55e997159799f30f5f45cafaae3e1f3151e222ac182a2d9f4312f5d92f3ece6094a2d9ecd15620b5b4f45a9932f3fd9e324f5538f52ad63091ea29e53192322,
  0xe27a894b356e1fa5a517154844a642b733eab7c8b12dc1f7294f6eec31fa4a4f54f49e1baae2e0febd24a908f14b62af9a7890adc4860a7b1098297ac3165618,
  0xbc49e0ff5cafac50a14b51ef1165bbce4629e325c38f1454f50bd3d62e3e8a393d173e65afd1f2a3c9586399252d422e8f93d8a7abf4f1a9aac98a124b53d4a5,
  0x8f10cf5f2cb47928f94e45ea7afda98a3b3ec333c2f68e7f13cf62f6c1142f91177e9f253d4cb99472792d1dcce7b5b92d16e8c9e27fd1f27132be4152d16aa3,
  0xf33949612c55b8a5424fb2d41f4a945d428f882a2f2933b048aa4245ccf18b29a4bc65ec3272608512e5163f57a3f65a565351fb5f1fb470f87f9f38719d3937,
  0xc8949eb3920a989eafd8a8913f6323047abc43c5f2ac8f194c55051e27a9fb190ce4b68f0992917464415432947c12aa17e9eb0911f7ea531522e8f9f63e4911,
  0xff829bc7b03fbf4f5378f70916a1ec3593dfab73c47a9051e2f93edfa3f5299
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
private theorem b_sub_10 : ClosedState 218 (0x2000000000000000000000000800000000000000000000000000000, 0x22222000007ff700000000000000000000000000) :=
  (br 137
   (br 151
    (br 159
     (chk 8 5 3 3 5 13 (p512 [
  0x2e9a30d257d8b6bb07cd345b41576b1a397b3ec24e0a88a3a56c835baec97105172934457693ac67a08ed7eb641a2c8ea0a2d86192262ab525498b950aee2af1,
  0x465dc252d262fd9e896a12a31724e98e7c8c5182939468357e82bb4962a2b6b73fcf31264954a79c547f96e79a5b3d32516cd16e6190d7d8fb1328e8a54e863e,
  0x9d5360a5cc5ba86a716e8b141226f7198aaec4257610982a8cbb12628cf63e576605314eb16b61f2434c5849fafb1f6499f206c7b33e4ebb126c7a388cd243e5,
  0x4b58b150cf519666299245851a5c5b9868bb9941079a5cf9518c345c2428df315afd6c2c546679925a8c133c6291651c4428c6562ae5537ebec6098a31c9c912,
  0x1922d50562c242954e12705
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 16 (p512 [
  0xc72dbc4415fecdb98a0bc4fd2d52e18afd5ecb57624c60b16335162827b223a984dac29afd8fa2a186a9cf48e85e8ce5bbe583152223c4b94760b2dbdaeebf57,
  0x9d2228ca0ac118262a3ebd7e8bdd055d0de5abfc126f13146fbdb0c7c99ab1182baa7abd8adcc60aea929b12c4c31254e8fabd3060a3055b88c9ccb8c11821dc,
  0x8a9929330c31645c15e6598932ce2a97858f116a535e285cf456a32504b51e28ca7af98a8b53056224cac927155ea5c829865b88fa7aa095b4f5177505bde5e2,
  0xb8a90d0f12ddf35384dcc49c4fc2494a73157c9157fa5ed6a33d8c75ec9489ea9de6970c730460c64a17ca3a8889318efd618a74f5e773459153342660a29c6f,
  0x2b05f2b12128890d3ed82c325a8c9865a8c12e6cd3f47e9f24a7371919b2d4190554d432929694d2ecf5dc9c59a4e5187989f30c8494e6191c97b99050cd9398,
  0x79e6975188c9fb494442659a7e8cd45c848ad2160af90f966c652617b66a124c5fb053d8c53e622bd0c2d9573041a4eca5e9329d3060a4d47d99a8aa32bd2e48,
  0x889eed6830829f2cd304424f1a4cf5623c652fb06194ef1336b631d169e8459436b41894a12931e68519a60be453a85f6c51825253d455f225a304c5436d67b6,
  0x28e8f6295b8a9e77320a7c9e6fb0f315293252a17da9d16286ad878ca479a3d4efb31ccf4b829cf345a5d66414c354c5568ea9dacc58b63e4f38a94e8b05959a,
  0x5360b732163f4f1ae9163e4b9a5a7faec8ba6c55491927e88b1e34d8a8c93c65a16cc31f27f986bb0f1619928bb9d6c25e176b0a71ad1fadd4c1e2
     ]) (by decide +kernel))
    )
    (br 69
     (br 133
      (chk 7 5 2 2 4 12 (p512 [
  0x263a1a7c88327c2de1317579615bc13ec94b96f5745cabbe42be965d85dd9e2b05a18f94850910924d5779b1caaa8647535b09158685b63abe8e12e7cb25eecd,
  0x79ee21282c950d28655bdc5b9ee24b093de8e8babd921052b696af186bb0b620b4757882a32a527d43151577f921465093ee8e494c9a1b1d82f916e13ef32ee1,
  0x3044b966af31ca0a8e51e1241484a4347638abade56c24c726b475
      ]) (by decide +kernel))
      (br 139
       (chk 8 5 2 2 3 14 (p512 [
  0x3d7c3e69693aad1e2b7214a4ad9e29499b2d5b8ab30c7c9fa82d2e86bb07cb16d6538fb326b60f984bcca3ab6ab29e96314b75d84f682fd425051e282d2e86af,
  0xa6cb72e50a8f4b2934325a60a8626aa4dce235b1210bca124e9256e5a56d2988ab58a1f2ad50466a6b29079d1df6a5cf54f271f251efe1fa4f529a4d2c9ea52a,
  0xf13347994a9e861994b52ad124d4b6224992ad4210d0ac529c28c9d668a362c56513112e6a10
       ]) (by decide +kernel))
       (br 127
        (chk 8 5 2 2 5 12 (p512 [
  0x1512c116e7e94250dab525825abc62a304cd0b7bb92e1e24ba9486b24f7031fa7893e558f194a854e304454cea12147e8c11faa55096e1facd429ec50aad774b,
  0x34f129cc9c389daf91525e87030f16099a5b8a6bc50d2aef9468adbc67a40cc12ac198dead9567b14e8ebb0c1818c916ecd78854a94f92dc669fa2855a4b4fe4,
  0x3c4a1898bf455ade7e31d6a50c5ba5a50cfc7cb1d9a1e33f0fe4493ea11e244a1583151472ae2a90ab6bd8b92dcab2d44796e55d24325f73d9f946a711e3
        ]) (by decide +kernel))
        (br 91
         (chk 8 5 2 2 5 17 (p512 [
  0xac54ab7993151c8e9f2a5abf41576b73f27e2aca30933c6f63c4c3adcfd8a9486be7347819571e28d0ce29a0c788f19fab6aba8694b0424a90cfca578ad57711,
  0xd86b29c0fdeebe2ed4b4c68e1e224e635f4e51951e2a425416ac8ad2c3b95e2ed0d6299255c94a5cc5f2316bb18624b5fbdcf462ebea3c563a4254715ebd86b5,
  0x57d7d47a59153f483ab8af51c8aa623063290957577c8f1314669f3438eaec414f98a896c14f9ad8c156d31b58af1159e9fabb30d6b085ab8c35dab705a5c3c5,
  0x49882d7cab8c55cc83c3abe325f7478ec0c6686b19b5ba5a0615747525b59052acc95652548697472966b1477cd6d8a24210e124722a7dc0d26af3164a68e0ee,
  0x851dca759d47062a147766d5c9315723e960ed4322b413ec5ad1a4f9153147613f4b3ed1f31a383ee875f
         ]) (by decide +kernel))
         (br 79
          (chk 7 3 2 1 3 13 (p512 [
  0x498747078bde8e30e4ec529e22086c9d571fa2f6294f4782aac26b2750df249d3915ea5bf58207f5060a5ad2d6b6689d3f4b916acd127579fa66b1460a9e7af3,
  0x4f78ca8c7e882b14f793a963ec7d9ed0552e06c92221e2f711d5749c494fdaf9f34b518c1415112970328d1ec30f73c54349d8a315425c95e0c97898af78e84,
  0x18262bc4a5a0a7da3a414933ec858a8c57b8cd3
          ]) (by decide +kernel))
          (br 73
           (chk 8 4 2 2 4 13 (p512 [
  0xd9f67b64b348a98a3155622afd2ee59a323362a7e9292cd87938ab57edf6b19a54bee8e4b4948fb66853becab62c9c62d5e8619a336be212fb8ab06a3b167ef3,
  0x8ac37893956c7895f579ecfb14d92494fd1035798ec982d1c7e852a627dd1ca651c7bbf53f8e892b14b91728d059ae53f78d048a9fb1d829f2ab1fa264819faa,
  0x50992c53e4f10f7b584fde264c156baf87bdae1f430de3d91587b0f27111435253f4b98bb888fd4e5438e9111d46f21d
           ]) (by decide +kernel))
           (chk 9 5 2 2 6 17 (p512 [
  0xacfc3fd0e0a27449531afa143d946a127e518f60a3326bf3f31d8a53c4428450a74a7a3c15562ad430a718a31ee74750a5b4b1fa4552d15651cf57362cfde687,
  0x85290c9a58c1938fd49c88becc628647bf4f6a50a1628c55aaad4ef31354c49942851b147e8fa928ca8ca7542078b15474750e221725190f8aa7496b14ad9938,
  0x3f586639ad8a314424c9669fb2d2be2acc94fc6490e8e31c62bf4cd2ba853a334c11463dbecb50ad6393a9930c62942571424c9866f3f8ad172908c686a233d2,
  0x592572be3f463a8493abc428ab578ab638de2fa38fd30c99324cd2ba248a8aba48fd33484c564a8ea5a18257be482b3652ad0c92d4cd848fb265824b5fb3d1f6,
  0x91eea764d7e22296bb1114c58a314bb24f4324a94a96a0a4e7d7894918b3f252539767b1e289252b38482b54257bc62b4782aac7c98205e3f64f470fd559323f,
  0x1d0d62b0c639e223c532fac529dfa3f52929e4ac98e9430f61ecc523e1a316121654327aa74a5921e2c5109629eec97ed1c55c92a8256cfd8a23d571e29fbdd2,
  0x788550c8f37862a3ca3bb9312ae112bb50b149eb244958a648a4d0df63f541adcfc7e890a4aad26a40a14af6295b3dd934baf87eb153f494569fa5a856bf56b5,
  0x2d2be1e2ad5d8f194a858a15aa14b4285fa3c52956b144c52d4a43f5764499c44a3ebec18ac147eaee19c3d8cec50adbc42ede27ba391ee62d4c519d07110f64,
  0x232bb60a14629e2314c9928b53e45d99262bf49fc968e5852d3247eb16871d0f90faf1af8f110f31d92325e23c4c9a1a4e9d9489e96a7ed2d3f2962b6fd496bf,
  0xc120cc918a5d9434c8c1585193264a3c4c10c24498c349462a314fd2e51918ac99aa847e8c72e5925d95718ca12658a
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 133
      (chk 9 5 2 2 4 17 (p512 [
  0xd6af4fc24424c7a088296a90bcd9a31c96a42cda1c552e2dcc10de2f261c16860ceacd2d439285ccf4ab90be57613f4b24c27a56c949ed1ccd8ca8664be5ef57,
  0x15868a1a8f094ea0c2849f3ccada5833509a59edf2b3139505192331519321a3a86414c721a4c033206134b7caad5e4642ccaba5879b34c737896bccab15659a,
  0x64ab68e32499498bd0ad11abd92d2cb93352154c98a42c924ab3aadf2f709cc15257c8cd52d661bc51de64796d7b49892a3e45696f9558b10bd7321253909329,
  0x4bb2ac55ade3e5bd6916179c868f0916a8287d415f315578f30b35097a55867305fe2cb25a395e47d433ccaf90be52d63d2c56929c99612b44fdbe862ecb4b04,
  0x42d49655bcc5da9a4852923cab798a6aed2d2ad5a5b26a1f33579a5b732de90bfc27cbb1595d956ad84c7d2e47d474d44f9765b9e62d8d63e506415562f453b2,
  0x76f0c12e522b487f51df6484bd5587d9255a521a08c19ad9cb997b478a87ca12bd484485832d0b7b3aee415099c94792e4c243292e56f848bd4b62b4366894ab,
  0x56ca3846505a3a8693286ab7c94766851c8f4996c97286b321af650ca38c53048bce60a2e67b47c60af4cf66c257
      ]) (by decide +kernel))
      (br 75
       (br 121
        (chk 8 4 2 1 5 13 (p512 [
  0x6a7afd2629387d8a8ff7d8a53fe5acd21a7c89ab3cb166af42f4b12b4c129e12a0b26962b653d2c52d5b8aa3ec5a7d5e7b09f93a7a8f8b529d1f4a4c764946ab,
  0x6f9e8c9949ad6608535ac47f19a1fa3fc34ff8aa7c6494287192a7192bb9274256210d3e1acfb7c8c11dd2d94b3d074b0ff51a861fe28d9a64cfeb666c8a93e8,
  0xff66cfc0c660ac54628d0693866a4d29a1bec4c8ee9688533c9f1dc5aa125b3ed9a27cb14a4c71bc2e49d5ea5a6ac90a5b
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 17 (p512 [
  0xb21aa324ca5c7ca9a07276787ba428fa6b4b50c64b3c47c62a8ea6c1c1451a72a1c7482867a158a2af5f2dc45560c1b59f6a30b57e9f21331f55a067dd2dfe9f,
  0x1a19ac12c4f93c54e2ecc518aa53ea8ca1a3e199f221a96bf496c458a64aac628da40ab6931193e521669e2fb3dbfc518a3ad9f61467b3ee223255b3ee3a1f34,
  0x3c67efb40e8657c5da07530cc7da1cabb3696a726f02f66296d3464d05357e85058afd90aae9619d2d1f4a0a1afd2423c67f1112150532b11facf08d3f672416,
  0x8fd3e696c967aac82939a08fd2ba6fa999e222a355957ad8cf2d5410934f54678b26fb1151fa5b478fd51aac176ab47aaf5b9f93f25a9fbf4aba7e67a8c518f9,
  0x2315f2a34395b8887ba3efd4343c5123dc988bbaba14af21e788b93de629ac7cbd7ebe42b73d3de7eab89fa86f95d90d242f151c46be0b682a967cbf43da3e93,
  0xd272cd8c89fa1288aec29d9aa382992931466289fa3ec57ca961dd922ec3c4a4be5474320a51d2c1e1fa50c7bbf5f2531f2314bd1931f23f057ed2cde47c50de,
  0xc65b4791119b0586a8c8c81951f051053e59b29a588ebf4f929a02cf65a9731994d763f4f94446099a7cd0c334f94a5834b7d9928322222af940e8623afd968f,
  0x7e54e4e531fa15a609499a8adacc147ec66127b24e3ec4e218f91324090560ae529258f7430f63edf3110c1828c146484902cd94833497092324a94b819ac408,
  0x3ed393f47e96a818232733f49c963f47e87cbf4b3091fab519a3c242f90bda9ce6
        ]) (by decide +kernel))
       )
       (br 85
        (br 165
         (chk 9 5 3 2 4 16 (p512 [
  0x6a4a8f7cbdc5292948418ac92bbcc3cd353dd8b2510945d3d4956962ce4949e6bd7c8f922ea393f3e61287c943164a9491f51d1784a5a47d478aa1eb73ce0aaf,
  0xb4948f13eddd8f27e3c453ce65224a7eaee7b532de0b0f08fa4afd2a69e93ead3265e9224c8c93b93f6b1396497a053378af6b2784c7266f33d767b26a9899e5,
  0xf19f84955af196b1c2c60a535057e82705df2c911f5ad129a95b49d531725299293cf5357e88f15c56dad539c806e7ac545462a8c5185eaee528cd4d6b5b843a,
  0x68962a8482a2e0fc773c93a851fe5b8b64289a50435c15175ccb43e44f20d8a3e4c53d94757eb71f78a8c455197c8272f95690d44b14b53c8bb946a1a3ef91fe,
  0xd4d5691f23eb57e95748482a828bae65af11fa848a0be490cf58a5896a47c96cf48fad5e32516e929058a82153252cb4f925a98c7c2560a4ca85fa2d417c872d,
  0x263091533fe6290cb4275fa8a884ab4fda08c31428ca82fd0c38aa12915e972f920a86917a1a9a4350520a8bd0
         ]) (by decide +kernel))
         (br 100
          (chk 7 3 1 1 5 13 (p512 [
  0xe949f23e49f8558ea4efd4a53af70f6286adb591d4a4f71e27caa6bf0f11224c448fa5abf4e20fd9fa1e789f2c54a4f7478bd13a8898b0918a4e8f9b5c94f6af,
  0x5d0799dd6253a3e3c50ead09378a141dd5a2249342bf42991e55c5323c1250b1d7e8ea28f5714d8
          ]) (by decide +kernel))
          (br 45
           (chk 8 4 2 2 5 16 (p512 [
  0x89865050fabbe58a28c21d8a78d7e7e93831622f1a399ef70cf829112232d31d5214782a8d172ec438a61fe8f5da4f3f07faee3e9d14788bdc45d12af7897ab5,
  0xc5357e8abc7c29e868fdac8f935435fa3f47b3c63b5f61c3c23d694d47ecf4656297a27b114148fa4e87a0af907b5a60af184849ed6c5928789f3278babc4449,
  0x968f37e9763c47c9e2a92551e30d1728efd4fc9d8aa30f39fa869489d1e27ca1c2b90e3e4f3378b4a6a96bce12892127f8369f30929dfa6562b1c8fa6a17a86c,
  0x1f29d5691e968ad23ede23e7e13a2ada4f6474189ec4558651e0aad3f572f10bb619f27e87d4a8fd25a8f10922292a3f6b135e3572824948ea4b2d505fb3f13a,
  0x9d15fa1a4f2d24f4122e27ead445273f6825651713fabd05191fb275ebe4
           ]) (by decide +kernel))
           (chk 9 5 3 2 5 17 (p512 [
  0xbd113fd6a3e4ff4958e21cb97bc7c8b86b1ed864e54347d313f60a17c7b27d5a51e7a3dcc50c544a2a52c14f920a7ca7c62c5d724251726252a2b055ac9de2a3,
  0x52f71218792912c31484794b55a43caf5ae7a2ecaf4242eeaf2d5c8abc24af5ad0ca3c5c4e51184ade8b8931ec9f5696b9e9394452115a9ec3cbb5c915315092,
  0x968f749e827cc8482a82ad0c622526475062b50e4fd273dc95224f6a17e909262a695e4c54d84a2b0530c92a72b5a2aff2ae4158a414b54e8c757dbc928778ea,
  0x4553d43cad495ee21f1f49c9fc74cf9089920b0920a87e5c8fcf47b943969053ee7e25a8993c442a6127c9093e454a127ca26e643d279ed046188ecfd432873d,
  0x536ce42bc7990a0a989059692d1e4af8e853c44fd7f9ede2b915e33e7e7d90550d1d1867da833f1f76f8a97757cb72bc56b1e1e27aaf31c4f99f1543e4e2a573,
  0xa45c2944c9ef214e4719fa1311212074455be0a58abe8b9ff1f7897ab5212131829fe8926288a433d1129ecb5fa13d56c84fd2228b93f7fa0b2d4c443cee254c,
  0x1b1d2df17908f11e2892ae1f682bf4f14495a031ee848fd3c509449c48493147dfa2f0f1419413dcf19e909568af424f7211129e8894f5e32d88b14444a944a2,
  0x1f653912b72b53a2be9b3d11f1778854d295b91f49a6b0f0a6c71fa5e49d15a47a26a68aa8e3dc14a0c5e1250c2de7eaba875f1f251d3a969259fbfca19f29fa,
  0x50d252a4fd508b731ca93f492bde825050f10f3dd4256d29a0d4ca0c5e72282fd1fb3d988a147c87ca43e64a8fce4619ff2d1fe3f48f2b68261a248fa523e6f2,
  0x43c87cc53924a88a73412724962a879254e69a495094ecfc7ec5c47d29a9c9ca0a1e9388ec3e7a49e522535f8ad0c
           ]) (by decide +kernel))
          )
         )
        )
        (br 135
         (chk 9 5 2 2 6 16 (p512 [
  0x87413f53f3eeb621d8b43498ab65dd34a6ca4948a356c7630d1f05a5d7c0af28e7a9fc363e3245ea52f927efd8ed4c2bcc2ae6a330e3e47c77296ada1dacf6b7,
  0x9a0df1f23e50cc60a14ccd1de3a315275f1fa5361a0c59e97af93f63b53157a9a0a4986f618bba7261abe54d5f54be4cda5ca57647c518a18f94a582f15d83c6,
  0x608fd135485295391ec1afbe452a064545941572f15d886bf53915f21d428687922a9ebc4fd2260ac1475467b1154f5f281a962628fd349ea3eabc1498a42266,
  0x8288f040d35298aa1b5f21c2858224d1f86ab44d6be4788cd3493b5bf493a864489ea3ec90fd7727afda593d454b378c14a19f71d4e9311397ea524a52747c79,
  0x263a1c5385d31d0ea308fbb8deafa864c5094f4c17e92978aee0b4b2529aaa6b595f5ec435384896c67588873f84391ead1928925240cbd58a3e4e62a325134b,
  0x8e4c499071f11d182f9479073fafaec5197a5656b8a9274a6ae9a86755d6b11f9ea4e9aaedfa47d311476ba18a34a53550447dac5ed4e720c1af98ea75dc62d8,
  0x1304fd0f18ea7aa31829ccfd274a4b989caae5191ef94967e4745047ecd5f31f3c46099b465f27883c687398ecf49ca3f29a98f93c4a322a969828f11e305727,
  0xf
         ]) (by decide +kernel))
         (br 165
          (br 127
           (chk 9 5 2 2 4 16 (p512 [
  0x8a5b7e9197ca85462dc14750662c1335faa381cfc1e2c3ab878b04fb1fab59acbb538cd0d641435bf4f947d82c351878912c33b82ec67619e6fd28d063ed0ec7,
  0x72f12728a898a6ac31fb418299b5be32464892b4faa122a7ea14608a5182c37899a3c4c1334cf4ccb4f6bb0cd7c92d788b74d482cb4bda689e8ee4299afd3e41,
  0x789f23f4f937a3c1399695240bc4cea316a3c4f97ea0eae2c29ea33314e4f90b0cc63e47e7af1a994954d472eb3d2624657a5acb498a5b411f251cd7361fa5ba,
  0x50b1922afb23e4e62a3f66aa17ca8c6088fc54469423c4672dbf4285e3395189c9faf931441bc4629828acb51e14c96a3e6b18a2849e8f0b578a0d6e414f13e4,
  0x414eb778962c51e2b54191f3141b52d82a8e4e652f11dc1e305609e698a1ab1139272b1789e686861c15fa9f098a72c14a60acf2d92927a4cc7d1522e3ca1433,
  0xcefd4f5290fe33ce4788de8f27cb71860c161bc4f266825586c11e2c54692d050d362aa39499ebc50d7d8fb2dd2d2a
           ]) (by decide +kernel))
           (br 139
            (chk 8 4 2 2 3 13 (p512 [
  0x7598cf0ed2d21278ca5531fb475184970e8f50c84ca4a9d1d762f42ecf13e51e33d46fd29343adc9c1ad6e0d6f93ccfb4f8f916cfb3cd060b69f598f148576af,
  0x366a2828fbf4f13e6423c43052541546a54d490a324e52166b3c7eaf461c674358247d297890523d9ab796aec315fa78a8e33c7ea8e9f1e221a9d063c4b5cf54,
  0x3fb0494a958a16c9d4a59f2d2724f41f669064252d3c4588f961dbc4f8ecb71f17b18ab584a72788f93050d0f98fa7a9d0f9182b78fbc64a1f29cbc6521fa67b,
  0x9aa525b03ba6afd4867a3e6534919a26a5bd6c
            ]) (by decide +kernel))
            (br 154
             (chk 7 4 2 1 3 12 (p512 [
  0x99e8cf18e50a9296b04c979bf431cc962aaa5ca322ec5198ec13f6e62b709455190c1849fa454fd5dd7c64c9c93a32f7a496b084b15153d8b94353ef354d5ef9,
  0x9f28ea1c0cc71923ecaf27c86ad4c9799625e8a1b052522a4fd2d51ce41728946915a0bcc20747519e61e651dbe2a9f82b348493e51cbb45582648c
             ]) (by decide +kernel))
             (br 121
              (chk 8 3 2 2 4 14 (p512 [
  0xd18266882b34c540a7c3f95cb60863f9054668f0925a315197c95c51e0a4a51549d2d66a3c2b75f1fdf2868f9a0a5282bec84858a2acd3046286e8e53a0cf6af,
  0x38a4acc8325a3b9ad8e19aa4e3d477d896acc9f10e1136141bec8294e4f89d519ed42224508b6c1214bd10d84b356a7f09f3fade27ca741821a49d29829f68ec,
  0x5a3e42f5057ca322c67296d34509f26299a58d062a16b3f14f7313f3362a6291553af40d8893f56f2f4d757a38c124e7cb350d48652c70ee428cd3d847a5b619,
  0x2d482aae4eb344259a7e98a3e4cd31572172cd3f4fb47893a124cb34fb94a845350d608852959b2d13a16c833ed3d669fa772
              ]) (by decide +kernel))
              (br 148
               (chk 8 3 2 2 6 12 (p512 [
  0x7c5478c241edf3215d9390ca1db141f10646b346099a32ef11e4a184a423162af9212465f2cf518849093da42bb5ac49515789428ca8c419f63eed7053255eb7,
  0xcbe47c9099ca86205863354e1f73950c8ca0ac319266acd5a2f4f75a4c5212cd19ac9928609254e59b054b546cf0fb11ef13360a55c492443dc14508a17c8916,
  0x1654e4c12944e49cd5e0693b245ea1a5250d47c849eebd28c9e9e2c59292747cf728c5f576609ef5f24a594f756a7b77a18c54550547cbd9
               ]) (by decide +kernel))
               (br 124
                (chk 9 5 2 2 5 18 (p512 [
  0x12af4747e4223ebd326623f5150854959287265052f672c70c23e93218a60a0c7924a0fadf6b5185dd5c51ce447a1a2ee2a789152eed228d33250573dc856eaf,
  0x9a9d2e57664acc524a1293274e5316187eb0c5950d59c9d394c59214159976fd1e251e7ea0c95318cbdca38ce519150eabd32682324fba18a328e8fd0543938a,
  0x27e3ec123ecd6783f59a851e2a18ca8c28d0a29487829537d85eaeea9aeca4a8ca4bed9e2d6c318b30e3e429f6a34f9fc33c9f8291f07b2e50a50adccf518a19,
  0xa3c78a3e82ade1a830b78f90aa691f05b42b0cea1062ed6f1f4c85bc7d0e2ae1ed6ea99871f16e5ca160a4c47749df656d6b51c812e67e9052e4ee54d12b7508,
  0x8929faabd1e4e49492d94b72247ecc6328f10551d8278aee15233bf6a63f4628e290a9af12f56e4154754d9e614c13342eaca98d7c679f659633533c51e2b258,
  0x47c8d284cf2f49cc14285865247ed5d6e4555951c849e23c67a8aadc3ed7acf92
                ]) (by decide +kernel))
                (chk 8 4 2 2 5 16 (p512 [
  0x2a3e2125cbf525989319cb34c96795729a1070347f0a504f1314c9accc4849e247d5743547250f192a32af5b88c993250b15188fa8de264a7c3c58b51add6747,
  0xc4419128c8bd96b314951966b3c3051966860cb525065508ee9d0ef4d78add7627aa31768a8c99eadd5f5f1a31ec4264a9cbc5460a747d0951976c12e48c9659,
  0x2d1e31f33853d84b926262a869ea4af114e24a98bc48307e3e3c41f9e93107cfbadadc9e91f61d4c425034658226296c251966b3d46424c1464628b23ba7a92b,
  0x59d9e28c51d5ea7771277ea9aa1a7228d279e992212fd1be3e0a38faaf9707c8f5b8b911f49d3a5ca86c11468aa869cb3459b259f6b11e21d57618c133c8a99f,
  0x2facd324788835e59e61898b0eaf1f11952881789933d29a7ea7a22a63a7b2d46525abace5352546531
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 159
           (chk 9 5 2 2 5 18 (p512 [
  0x79ec445f61e2c33ee8ebb60c55d76ffb9821e4c21ac33edfa282c31e6fb3e58250464d7579bed9aa30a7788a9a6ac3475112de86bb0b17996e3ce5a8eabebf5b,
  0xc588fe3052db9858a4d9b57a8693cf4cf18e23cc751d1de6fb07c8f967aeea6505690cd518f7970fd82c9e8e50cc9aedfe20b4754ca3953519e6212a395cfb5,
  0x3dc7b1f288a8e4a20a92e34fd93e2c3351e3c47ca3d7753a3828e329ed25654d428eca9ec84183154f51e63a86f1233057f81fd472149c3fcfe335277b0fe57d,
  0x5355dbe4f140ca49e23e54681cf4f7af95f186af883262cdb2a7b052ca4e898a3c90d0c9aa6290d7c92d4df2bb126f7678334bb82c9ccf4448886799a8a926bb,
  0xc4668e7b8ff30d6ab4a5a1f32550e438b11a5c8b530e7a7bdede35f26253451c85357c971534bf8f6f17b898a42f95cc4ea8c86bde7a286f940ca69faf7a982e,
  0x7a7b2d1f27fc848488fce52d228f14652d388a0bc50990a0d6f731151265b93b092133182819f6f4eaa7254542a62ab7a6a8e97266a6233643197c92d50d9354,
  0xa64458bc1bc44499a8c97af97fa0c78a42444a3848bd4142e282ab4c1ab85a98a82c4506f161861c14849097cce51167896bc47888ec17f8f11e29e99ea9c7c6,
  0xf14c8bd888c52d452a648ac151d0c5464bda38aef961852aae9ea3e908997c8c38ebc4265e2cd11f4b737055b8c114d1d2a63351582be59e11eab9258aade2de,
  0xa49270930cbdc644657a414
           ]) (by decide +kernel))
           (br 171
            (chk 9 4 2 2 5 16 (p512 [
  0xfb838c8ff24e0b471433e5871f1fe54eee8aa724551d0b59ca3f87a394793dcf56bb020b999c983475dd6f51af679947578ff18623941829395ad1d2d49d775b,
  0x529a7eadd199cd1d27b98a52f4a0d7c78949afab57307cd043e60a8ea233d0f6a99bc83af939b9add27bd894add051253f532948934e4fd379692538b64c5c5,
  0x1154ec14de475294b6c343c3947485530c12c46f78aa7431438aa2266a3a63d478294960569b0861db633291295b97a6182fa1cb6be129789f29cd047ca422d5,
  0x5788c96c324c394a835f7bd1c62c444c1a393e4720d4630e072728e6188ea1a82bc48c97a4e60b151823e672fd22a7e92d3e5860f937bc50520b1549c7ca38f9,
  0xc5b78a8cafbdc5babcb9906b7878b0c9f19a932d8fe3c484c647899a30e84bc51549dcc454be3b857d4ef16193e5b0f9669823fede835189316e82ade24cb6a3,
  0x1311fa59b04106b73f
            ]) (by decide +kernel))
            (br 173
             (chk 8 4 2 1 4 13 (p512 [
  0xfa934d54951d1df61f29e9e296c1462c5c51823af3055d84ca52fb02f6128949c145d96acfa382474e3f95e9327c6197518353519eed739b98b7a8c96aee2327,
  0x6267abe4fc46861471d142b8bc4486bf93a3bdc24d8e3e4a37babc1edf28b85186f82d949e8bb608f156890bf543286f9415471707b618fd304b4aff435d89c9,
  0x51ae628647d4c67a3e172199e2c333e5b5f25a9cdcd776f0f954ebeb9915242c916f96a
             ]) (by decide +kernel))
             (br 61
              (chk 9 5 2 2 5 19 (p512 [
  0xbc94f75bef62c4bd1152cd7a3f54b8b0dec32b2a6a6a17c6f24b9ba3b0662e86cf2223e494b3f1661866a223e587474a4669f294b3ea719094b359e88cb64ebb,
  0x6e238df530b637a3c7c9269699ef7a18cd0c578a32c333c4a4f1a3a5b930fd9c9212e67fce5e208392ce5098c90526a90a5a339eec317751d878733e876fc585,
  0x81b161f26193ec5d1cff7d9eea33f92715323c5f41c0ca30b3649423dd6f166c978878c44fba9a7c24cfb23e0ab757dac7e8a096f8cc847ea4b53a3b263c4a39,
  0x4cd7e857cf159be5114896ca9dec3c467d7543af9f616cfb4758aa37b893b0cb13dc7d966cd0c32c4f77884955a7ea4d9a6087db16b7b0d0327cffa196cc3dec,
  0x21833d4c424f0f3978d0c7e85897a5b82882bf460b259e28c3f60a49a0c3319a6fa9851a225b0cd3060acf27e872781848bc42929d56a2228ec360849a8693a7,
  0x1d1c9f222cfa187fbc49c9fa7d88f2d894a62c12ba3c9e2a3b78f10c36099a7894aa323c6199266acc28df630cdeb727d1c33d467d97a2124a4adb4abb056699,
  0xf9a1d1e4e2def1475eea30a75b93e5a4fd16eaf19e7f498305e2c31fa669fe8f531253c562336f13ed3e1827ea9c66c659e1dccf618f12128f93e83a987d8fb6,
  0xcf3dc82d1d26bbd0c4fc9c50c4fa3a4e09abf71666d1d277b8f7334c13ccff3f92969d5e5b16f16f43a386c5f24a478a1a7ece6de284669e29320a9fc58596de,
  0x9d78b0c7e99a7f15ea393d454
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 20 (p512 [
  0xc4199a5ac9e0a1253ee0ac196b3c223053ee8e94c5e861e2672bc3c672949391146e23c6f2797320b9b57d1c16260d860a1bc832428e890beebf1178d0d6ebb,
  0x7af92222bd624947eaf45ca964e2f43e4befb57edf05092bc541a38b9315117ca5a273472eea3bdcc9ababbe1c909053e48fc5d7ede3e50593b0c889f22ba9cc,
  0x2d43f4cd7ca127d9e293479531f229491789dc7eb3c7ca4d46f708fc5e4e8e424ff2bcf75bc30c8f96c5cb7afe64d0923d15c596fb9d1ebe0f16691522afb529,
  0x1b3e4e8fc584659e61bf45e99e5a986305e2534c13c633390c17e861bc4cf3f67224e42a318626bab9ca437f186ffb9dbc6784999f73d58cd24a2f5117ea1319,
  0x75187ea4acd3042d6e6a32e617a928dacd3051f1967c9c3f53dcd9e2bf84a6babfc24f140df6061c9d1efbc1861bec67c9d2120c94860aeb879c8f92125959a4,
  0xba8e4e3f43b99e41dcc931e2252c126a37e0eba304cd8aa3c126f9b987e84ebd24a4c48945431df3193ed7a931197c98a21b0d1e315531f21faf9446e6a9a4d1,
  0x2f82f8ee931fc16b126542a312651c0e8f272f633c835fee65bd7b535414d529106a3968fd23e24b3d7ea0e2e20a94b3d1719a3ddfa929bc35e9a85f48a0d9e8,
  0x8a898ce51578c7464ca5ef4745c4a47ec5526639ee1fa41a2aaf31cbec9894c5d468189318e5f09cf719a6285f4e9ee0f260be4c366c182fd799f373a487b89c,
  0x7b9e65b04fdbdee4156ea3051c554eff11e304619fa8a93b39518304b766c15354a48ea6a7ed74639e2262f1262fd3c85bb242fbc53a3c58339819313c45c946,
  0x53adc7ea7c829053c4829e3675b94e0ed5e59cfe9307eb0531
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
   (br 151
    (br 133
     (br 99
      (chk 9 4 2 2 4 17 (p512 [
  0x31f34392852a9a47bd4f99486294e9296af32cccd1f3050f579af4828f93698ab10dac38a894b242c42d6c692a62c93060a12ecd285257ca6492a0349316434b,
  0xcc82833a2c9321d5d7ab0ef616cbd8e6bd1eec92f641592b307ba2a6d1ee24d25eac32ba8cbce73371f2598f53e55a3d4f9608a530cf59b852acf464dccd3e56,
  0x7352482a6b83a68c553458accf530e2a19258acc21c7322d2d7ab0c265625c9111cd7a4247325b1164a4dee2651123cc92baf529aa4a82aedb4415924951558a,
  0x976b5a22cb3cc8fa22b5a1c649626f09979976334c543854c6458a5ac52825490ac949c86c63e49ca831941462cc6f69723e3d5f2b492d444f54669247c9aabb,
  0xa8894d17b1f445ea6160a11e5dadb198ace6f773212425322f5018882b4de49932c9455662db21454526125a8de2125345516d5dcc1e5154a613837984594c3c,
  0xa99a86a86f725a5f69a6492d415f2116f54451f20b2160ce6c617b0930c656326f22a2bb158ca0216e3f410bd31660bd456932cd8cd344265a88d248f9927c98,
  0xe6454b69ee84a4c8abccde3ccb6454a4a02c961a2eae51ccd325411eb1129aa3a231f11250d4dc091ca699a6f0a53e532294f9415922a582414b162c846494d7,
  0xf5618a4d06d68c8f52127acb6861874750cb5ddf562f5ab25a1cd9a649bc8496c29c6f64962b31398290926c8f455eac306f2d96653bcc26526454668f6671dd,
  0x12d325411265d88765c84586428a890d6d2d4556bb3b17571e64552d326137b0c9a18e6f70
      ]) (by decide +kernel))
      (br 93
       (chk 8 5 2 2 6 16 (p512 [
  0x7498b19bc7b29cb133c732cc4c94ebd24e32495099688ca2aabc1509065a0c934b49c92698c163292c3450859c656296ae4a0a9652d4355e0a2835796ca59af7,
  0x6d8c96a0286a0a1bc5899e5ba0ec6405052e64bd8d93498834052933d6658cb1829ccbb9a0c5bd8c938c891334b92f65af92d62b5721a508e65998a51ca55e89,
  0x36a426286593262c8515668c519ecd5ca0247d8467c360a2f50d2e43785320a6f41883a1b344859a404cd44499142930be8b7f91e6715d3e509678bd3e526979,
  0xb28b720af9314b55ec546090941a862d59716abd9669766833b36032d1255ea42589722dc659328307324dfe6710948526976688a92e8097286b356a186c5484,
  0x20b73105b9c7c48686399665a82c6e721245f230c48ca64a3fcc52f66b091066289756905
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x8c5b4e8733ed52bd166334ad1cc9d64836b2c7d8d6a91329d5ea5c9496924467264972ae5b668a9196cd5e9157aac414a4b9f2c94e8455f29113e5b66ae526f7,
  0xf21f36952e6e2d573152d7250f9b4ca4b08a9a4a96b28f9122cd2a6d2604b94456b2d17294982197054b5f321a18ad2524a499668ad4eb24398a528532142735,
  0x465252d48c96acd41a6c07d7b7ab0c162834d9861371930d52326b210624273c289b33c1426cc33cad630d4b194e8588e633d36f547d843c8de47986b9b195d1,
  0xec1334cbb99370ce79cf9af4dc4e99c9713e6794a43bd899458245f2829eac1a586725c8690c3d5834b58890a969bb24cd5aacd0621c6f2728f4152117a2b60a,
  0xb52d971e56b4fa5d6633ca0d1c37d5c33e6e9733482a2a908b17a8cf19650932b12d59a9b22c5396a459053242945b2c66e64a53573022954722e6eb57ab0c13,
  0xae36e2d9a23294b048b2a59215acd5acdc46992589722eabd0a11f522f9252c920af5608f53244d91633d0d36d5c2859a60a455a334f55ad2c5a99a52d622435,
  0x86902b5438e65ec609025b1cd3e2224cad517374a44356a508a110ecb0a639a657a62a75ea08645a1c5390e4369eb5e7c45d5c2123ea458254882917614c4848,
  0x60962830f91e2f41eee6834dc54798da244f514e58b34b519258ae48faf48ca429f8484fa0c3691aad17a4fbce2ab316a4653e6094e30496a96b5067205820b6,
  0x17303e4b4b54fbcc41a6c4a5063d5612c23cc84989eb2916aa719a9f7987b21d614a5632b537090f29496a5c9355e8c10cf
       ]) (by decide +kernel))
      )
     )
     (br 161
      (br 159
       (chk 7 5 2 2 4 14 (p512 [
  0x9cd8630c84a4a969c577112523dd0125284cb55b21294d260a5855988c847f894c252158888ca586a31094b8131aea2e2a92b3d090b563a435ba592d30df6f3,
  0x3f652c95356b495532ec644919385b5dbe4ff1160e638bf47ecc52e24c2f4b6971e2829ee8b182649e2fd538629926
       ]) (by decide +kernel))
       (br 121
        (chk 7 4 2 1 4 12 (p512 [
  0xd5b2027ea5227cb329e1213e599048496a2f16acf29e2a12ea72ca398735e8cf7ae0d9b094996cf8aa12538cf29ce74f0b58a8fd2a6538f9385722ca74b58f4b,
  0x4a51636a5a4058e4168e3d59e51cc5192cfa43612d412ea7948b6fd28ecd7dc9
        ]) (by decide +kernel))
        (br 125
         (chk 8 4 2 1 3 15 (p512 [
  0x529320d4e8b17390bdd922ec9730593161829928f15d622b5895541eec9406128bd8466a2e8eae57a3c45ea92488915d9464fc246698a3c4cdd8c7478c85f327,
  0x854e2e5290eeb0ada6597b1724261c25761463f65280c152e7bd2cb2a929691d2d4f7305e21467b9e2a52258a1524f982c332c830a949a3c7e926a71262e53e1,
  0x22222a4bf6532115d2d3112f58a66cb43c6225752519298a9f0520b29908b4c450956e5bab0f18895d4947e9e3499085ca4a909e2c53365b9309e0fd8296e7fa,
  0x7e9e3110c9b0a6e1e35d4de
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 16 (p512 [
  0xdd924b515126f123b3ee6414b51ee8289d3048ec84f6c90b5265e22a690d3e024451d455eacf1726499e9f4b83d8ef0545c9f1eec3080c559e84ab79f63e9727,
  0x9267ab6434b0a38aa421f290b04bb27c5c519763dc93648cd1cd7a62d1516a47926f16798e20c5b2ecf71018296abd1e2499eec31057b9e2c91057a911475e23,
  0x2d3c5ff631374a6d256c9aaba4b5f2948f930ccf1f335bbbde2a1ff414045a89f30d461ed770920af70cf5196ef18f905454212b1a260a8a987610a37c96e619,
  0x8b1aec1428c8724c9178be4b0905ae99b9acde2a2cca6b3c3d74e2cf3ec315a932da62b264226e7898c64b0c3264251a4c4e9e225d9e5baec10f373c5f2c78f9,
  0x64a061a8e135d8f867962f131c51cdc94a6ec126e53d09828c596ae430de260d155760ab520a49b2643ab0c6144b94998631b373c4c39289abc4bd12e30ccdc2,
  0xab24f1968b133cc38a8569e2a7d7e4a222c1315eb2117a324f9202629e34f969ea306f13d49aa7a4d55da7a63051eb291623c505a7ab2f98a8aecdd5f149afcb,
  0x9e26058b2d2c2ba8f9414cd5f6d24f4c55ad7f2fe679f258bc4f5aec543c5776365a2bf6b60ebaa4c944b57a6485bcda6f1f0cf2952e3c56a4e9314257620a5,
  0x3d4c94c53d1f28
         ]) (by decide +kernel))
        )
       )
      )
      (br 125
       (br 159
        (chk 8 5 2 2 6 15 (p512 [
  0x68285832951d6de793096bc68e9e97a3c478cf52e192bd7b861cc44b977093c622182b4b24f93c6523144458666a4c4159e977e8f9444b516a535fe98bc64b53,
  0x4d291267e9f229250b0652a3adbcc7f8c120a416cacd3dd6210e49bdc0f8c9304e62436552462c45464a52d93bf44a64a868b55ee7a56d297ba4ef1618aab3c6,
  0xe63c454a4c649e2a72d694d6452e0b6dc5888ad488b150d5d85a982732ee4e12188ca50d13a5ca1ac551b0c51c93147278499a28e421555dd7ba3a8c67a5e962,
  0x94bf4539763c52d7cc842f5525d9053f6931119a33478ac4bd5dbfc7ca4e7e9ee222c124251d01829f2cd3dd62a3067608c949862993110c982a74889e2a5b04,
  0x66c650d19a64dec66a12424f17c99e911098c8f9232a793ab442505
        ]) (by decide +kernel))
        (br 147
         (chk 8 5 2 2 4 17 (p512 [
  0x1976f90e6c3a384058a6494ec37bd2c4b8cd3146698a913f57611e7cac5463e4489fa3e546a5dcc629735ed970628f26648b53144fbdcbb1859498a64c15876b,
  0x8df35b0a315d2930f064142f0fd315863d866be4c317a8eb630c5f4f36092e98a0b0106494ac1315fa4157a78ca54e10160a12c35d8a325a5ccbd53996f30a15,
  0x3c54a44b158617311e24ecaa366c14c311d314a751bc5620f2a9334730a9498c14f8935390529deec364866aec2ec91484a7336e6ad2124f94a5c98227e5a50a,
  0x2ed2f4f146252f930de21832928c28e524e9ec7c8e697538a4da4b4a8f0619af930d776722e405176692145c4e95232d6a5262e53a7a94982f11e214f94a1afd,
  0x3e4b4bcc60692334f11025ab0428d9a78a9478cd6d3610c13c6d36521a3cd8278d540e6a3609f222c51a0ac13e4f6
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xc245923f4cd526a6838ca5a3f64b057b8a996279c24f70b9435e620b5343506519013fd9a7cc6412d6794efd0b2a930967b35e62852d184ada7c8751c852f4b,
  0x5dcb4cf010fdb98bb96d1c3c44b60a79a92fd08c942f3415317ea4aa499d8221c8ba4aa10a17ed247e9e23f4f38bcb58b2951878c952d26232c6147d2d59280b,
  0x679fe3c5f3472127ca2e20294bf4f122e3faf99c30e025ce5224a98b04ff3270938b1f9fa98f930653e0a86c85092b64f9193d9053f4304c5619fe829f2a12b6,
  0x5313c4c16188ed259e4459929d77939c8911865a9760e6bd2d4bb889e2c520acd96d4c465094c54f22e67142b9434405292532d8b9fef110567d4ac561820cf1,
  0x2434f1a48f1b2ce4404f162cb58630c3363b490c530462982bb61ce6d79322241511bd86797a62aec5e8eeca98a737e8913f450b0c48b3c3058667aec489fa53,
  0xc62216b1d4b5126294118a8296b2d52b0d47730b6bd8f132537618f15189728c30597ccb0cb48c132542668a347e7e736b14d4f453cf1a4a6e4169b212dabaad,
  0xe2c596b0c9c94a424cfa684159b2da390519f9ca42c9a7860bf56914e608994168256d4fa6c845694a27cf1629fb2d0c5324c150afa3c4c9304c2df73f396183,
  0x475e27ea1a23a82d24404f144e14ad1474f20a3c537505439f20a1df0a44505a7eae423f480992404f1cf9faa19c91d1392ee9e3b90d7e9
         ]) (by decide +kernel))
        )
       )
       (br 159
        (chk 8 6 3 3 6 14 (p512 [
  0xea96a8eb645aaa98c544b4cf2ccc3adaee1fb0da4ca4a4c9f2e0b7154a4c9115316b72d12ebd063a8cb3adaab0116a21321ad99f49b99291ac5856a51b0e4b4b,
  0x28ea2b2d09b0e6cf4bb24564b95ea434122a5c98ec3afd6c5f50d5190e59a8230d65414529872d8a90920a64b0c7aaca30d9383948a494d4d6022e563095041,
  0x2a49e7b7322a970c928ee64ba6d250fd213214558e4d91d2d48aa928e8c93350d4f44a46d86a937d1294561aa4d665b09051a66528ad052e4553168535173212,
  0x2
        ]) (by decide +kernel))
        (br 165
         (chk 9 5 3 2 4 15 (p512 [
  0x86128a860a5b0d456835b2029890542515aeb3e52192f564c32496679d460a3222a4e9fe42b04bd3a85ca527fb05427b0a61faf5182a5258c9182f567a2d4e97,
  0x80953095cc844651e262a4c255d5cc9c3361260aba465315cc559e0f584c85271052e612cf11e334c15ac55623243b9152c72ec131c7e9653d4b12ca829627ac,
  0x3f59e5293e8345a9ca0949849099b85c93e64c26b617b1913e3e4fd4ee5c658f62249d2d53e4054b5b8a8f5116fd1374d4b984c0440466992b5037adab66e3f4,
  0x11ea386b5cad54727252304855182715c4b638b518e4956a42632f5238c14a4c53241337890a323d4c93a864af4c592b1c315ea284c541a8cf63149f0c72b929,
  0xd66ca47e99e8a9315259ab922a3d4d6464a0a4b8ba3b1d66304b916c7b19a32ccd4e8cb1ad728b4f91911c7ab14b920a60880a630546652cf16192a622863347,
  0x5232609869288f5aac49296abaa5abd8ab1c678d6050b04c994bf43e1ec8ca2b8b08ec9e0d8e307155ccb9b2e67b2c3798ec3478a50a17ea2a7a882b3d4732d2,
  0x1c9ba8e8b668fd1627fc543fccf010cf33b348a916c57aad463e32494248ae49541a3c66026289915c5c8cd3d56a3264b0115b3d60aa0ca6423d4458c1314d6a,
  0xc7918262a2afd1ea4dd6225b092b32925b153d92d25b294dd9e41531a3a8460d0523494896529029ab3cabd1d83192ae509012844560ac57e88aac484a6ecf5,
  0x454c14349a94aa38f54351560a
         ]) (by decide +kernel))
         (chk 8 6 3 3 4 13 (p512 [
  0xf52521292c859626f0930c99adc0496996c56385399e30447a2b3db09193158f7306d8a98e9718e31d2667898a7acd1825cb3d2ecb939814542d61a9bb353763,
  0x151ad479b1324263a3d4c1132c92865227286c258b3716a618bd8e8f55b45995a4c94b0d476522f4c18a8a1132a362cb58f5726e03f73459371ac9c92e3264a2,
  0xa0a5e2acb1ea868c58a92d5cc82a6a86a433722a28e60c152d849329b6689726e7aa6d6a2ba84a2a80c1490a2b410c990a2a415977312eaaa8229c80a2a97399,
  0x2cca73792e5693925e3a86c14c92fa1664323c
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 139
     (br 147
      (br 169
       (chk 4 9 0 0 0 6 0x10528c828c93995eab0a32ed26adc24cd (by decide +kernel))
       (br 173
        (chk 7 4 2 2 4 12 (p512 [
  0xc58256d8e9a3c52d296524bd9ab022dec32be7a27aa5414bd96bf44d4608e65e9932927b217eb2ec2186fd1fa8094b40652b0b2c56abc7c9299e95ab0af686fb,
  0x13afd2bc87afe5597fc5ae4a5ca5611a361992524c9335052f66a13561ca65a18262a5a296cec34167a27a98c1422b4f4f5fa1e34b214b1609157cb0c968f14
        ]) (by decide +kernel))
        (chk 9 6 3 3 4 19 (p512 [
  0xf08f5eac657aed56505151564585cbb156a5a523154b8ab3c5d99a93162555152c4cda094f2d51532cab61e96f3c58fd4745f0a70eec37ea4b490a549abde343,
  0xbd60bf4a0845a94cf1f6af304f22cd6b32e121674b66b26525854d0e69333c678cb64ca72cccfb0ad44e8937d9eaa320a798a33cd4149abc65a8e53c248094f0,
  0x9262f4a6d24af4e8c14789c7e91e53927938abec7a8c31464ea0c454cfb993db5d1c3994693296b3d05fa8490552cfb2c576cbb085eb046197aa694129265b0c,
  0xafd5c88d30d15426523d47355a9e96f319a678cb3f51da782bcbdb9b02fb2ec0cb016299acb8a833602cb9e8424fdc19422dd2c51d82a69419e8bd13e51b0457,
  0xd3e4c12bd8a4256329146315293249e8c594bf68eab058acd92cd2aa33519192b59e94919a7ccf54da091530427f06a3dac9ed366ab92127e889a093532451a7,
  0xe498a762a13a6299aa329e8efb1668a859c04cda927da6b157eaaec620462992b528c7a9127cc2431464c2496992c19ea744e94904c986a14b4a345996fd6094,
  0x2517b4d61ad73da5e4c306827c845b04cd518fe1462dbf69e22cfb1462531959dcc4f632ab1622be32669f64654747b5880a72a3dcc8cdac305fa2029a9fa98a,
  0x607f7c98cab518324bd7ea73734997c37a723f44d53d415fb153e6c2176125435fac13250f479494b5e22923f70eb9a3ccb05b0e97af12d4e54f536c608f32d,
  0xbb60bf4f139a1e8f17649abc5d8eea38c196ae65cd8319c35a3cc60eec33e55618aa7dcd26a32d61dccb051d975d8aefd60992878571ade28f6195f4b057dad,
  0xf930c32ee6931965daac20ec6
        ]) (by decide +kernel))
       )
      )
      (br 161
       (chk 9 5 2 2 5 17 (p512 [
  0x5a5abc9aab63cab251d2156c9cd86924d54f2222db2556a9e446e7152635b8787f2730f2524d4fd448a714f0fb9959b0d269624d25135494c180a52c952d5ef1,
  0xdec6172f32dca32eccb166243291357dae5e61f664a3eb91f7374f90b22b092ed57012165d8cd32cfb4f864c2d5705176424cb9b9e6b0862aacc9948a0bce42f,
  0xb4d6e6e2cc7ac94fb56ea62ed0b2435b0fd32d0b62c54888c9b48c990a95563ec3061679cd51f0c97ea2a43d1553e4a9caac909f65da1620260c5673611fa3fc,
  0x880dcd6616d86166cd4045666b695c91517a5caed5b55c2f162f5053d40c180da5eb251f23f51d5dbeea70f10b4991d5b90b5e935c5824c8659ad70b15afb242,
  0x9272aea256a0cbb4bd56b4e4b4dcd830b1fafb29633526b18fe32cb550484b0616ad1152bb312b5967da3a32cfd664acd2f1f5b9b88f2ed3914b56e2b372ac47,
  0x57e949574f93f63a324b93ed110a70f53cc2d927317a61d252b4b985aec56cbb62a8c7c9ea5e8c5196f55a9faa95594b14d66a4cc1173265261cd9652d732cd3,
  0xaa77d8cd2cc7eb0cf9196909f65251f9cd858b0c32f5fb29121415f24852984aad774b22a139809f2cb9e8b4a22cba788acc53d27b0190842b24bb304cd9a91,
  0x7cd3cf53f462a3eb92d24e515829354c5f761156585294dc90a02485014a582fd678b533c1b27c43b0c828365aa2b6b16aab8f89f214a119a329
       ]) (by decide +kernel))
       (br 135
        (chk 9 4 2 1 4 16 (p512 [
  0x1ad85065af914f9eab22972914b9e9ea894b480a969ab720a41a0325101628f558d254d8c52bd76c110ea68ad176c11922199efe604f54b45e9eac15bacea70b,
  0x98ad16b2de9a59b35250ad1f2848b3a695ebaad6cdb99874f4984d55660c944d96e156f592855c9573bed3ec6326b313d58d2653d4b5996ab714bc99167aa9ec,
  0x235395dd155356a5cc7cca4b9142416d2b732d834f619214d4f50c922d727ca533906f2dce645cdc504f513953483b78f545b056f4b1059ba9e4dd924d5eb835,
  0x982535f32dadd4c578c12bd399b84169ac13d5364b5394548cd3459dea24583ac939a4b047c85ab0515928c93e67224b49232f55b887252bb1f2acbef274b086,
  0x9394042ed6e88cf45ad76a514a33847be4f11cc67ba896aed8a3f4f157a25260e69312625b294f5762955f933f88e97660ca4335f260cf54e2823f575aeca45b,
  0xe977b9a3ccb618304f927a85a4996c35ad4623c7c8877ea4b4932c9ab264792563e2b6310ea341d2c26cce16e245414aa972914ba698631cf41cc777c99a8f5d,
  0x1915b19862235b2c529a0ab230e9aad2c69b18388a9b3d14621c28ccd7ea4c7fb99154dd2d15627b186499a931fe7a27a438fdc1a4c5da8eb74f05396e670fe5,
  0xd5d8cc32034d56d412b65
        ]) (by decide +kernel))
        (chk 9 6 3 3 4 17 (p512 [
  0xa94b4d44d5f6b9909470fb60c54a3c7e5a4d48a91b4755bcc5d90179926156494ab9ca8e304b93365af9156f58ac2c7c9370b79b94f96be62a6492180bc6c6af,
  0xa31924c99ab51826299b0ff9f51b1a3d56b15129669eb2196bccc1ae6a9bc6964e4ab2d62dd250aec13366e09e9f151377c8ab39d6c3e68e52cfb0fb7ecd51f8,
  0x5a460a0d6e2d55b4d05aaf5671548427d738abec2cd9214666ad47aaae6a8c8c53d4cd14666cd45ac962a27a16b3d849f2cd4945abd4ab9085e92b0b314cd18a,
  0x45acb53521a585828298a5c99b4714192a6b4fb1c54c1a92424cd25a66ade964b4cd32e8f2185aec3c494a7b2d1070ba99662d42f6f95ba0c2b56ab313e3357b,
  0x925b41a3905ad96752e524e54b3367afda98d1c145cad4c512d7ca443d58266a9e5a44b51f60c14fe16ecd5ad347aa9ecb0b723df6559294b5ea8292d2d5664e,
  0x474a5e219e2aa3141245fa8a8f1418891dd8a5696ab70797892a5a97a82a2a1ddf28f61cb696252b1cb51119e20c88ad44da456e772926365a93272445051e33,
  0xad830f15899a4556ea3ad64c496abe98c5726484f933488cc43c54735add8e9e2529abf42533d4d586336c6455639293533cf1304f99cd24cb0f14850507f609,
  0xab7a9151f28c96a2847ebec4b3f8c54568ec10b58a94290a52cd96bcc28c8f0f196acf6f0957899a68ed65bd6ecf22298898c454d96d6ec62825053d2165ac35,
  0x414b58a84e5e2c52e5153e6532d1865ba2a455353e58a2c59a18a66dbc62a9c459fc7e93566a143ed8a669dc4dd157e99a84be6923f48b1fca0a4ab526b191fa,
  0x6552982fd3345b9254e5e25ad9a4d4fd4a5253f94f492326596e26a94c648cd254e3fa842b6a54d5e229af1
        ]) (by decide +kernel))
       )
      )
     )
     (br 147
      (br 169
       (chk 8 6 3 3 5 16 (p512 [
  0x30fe8ea0a4c47ea124260a3f63acf30d766fa385eb24cf28c6795e3f867a3f0523eaf146c9a227f41875212a086b28e3b1f445014b8af0dca330e6ecb4fc0d4b,
  0xa8fd53c60a1e3046782d4e9f91e06f60bf576bddcc50b2c3391f37618142f167a8caf12cbb1925e80da9ea325282a127eaec8484717c4fb9975426536b29d9e8,
  0x47d0c789ee50ce44fe329ca125caee3a29b1912ec92727ed743c6029f865bd69b090cd51a9e5221a97131659771f5bc969e2335318494f29101172f1325971d9,
  0xa63578283b9e2ab19e33cdd86a319e23acf4192ebb1e27b8fe24a8124d1f3dd463dc8cb24d785ea3f094bcc543658c10de8f4344c64aa1b3460bf57640428de2,
  0x7ba0a415734988347b0c1725abc4c13de0acf0c37e9ea24d1f2be0aab0f18e8ab494cf19e4f13e1e29347d574119eb4
       ]) (by decide +kernel))
       (br 121
        (br 165
         (br 163
          (chk 8 4 2 2 5 16 (p512 [
  0x1ca6ab732aa98a32454c31253da9c5396bb2ae6a108b8ab2ec2155b9cb447b2e52fb13522a4a632405097de24b1aaa4a6247ec66c2594b8aba58d8463c96838b,
  0x49052c30966e644c519b09255853166a5219f614a5922bc42996c923298a857261d3d5ac842bd2d8496545505506c258585183294f494cb6324644f6028cd846,
  0x8a9534107ad05595962b852d28acfcaca2a45632f923282a2ac982ad5f3d5847ac5519c19314670e64585b585adfb1965ca460d8e2146b2d6af8
          ]) (by decide +kernel))
          (br 83
           (chk 6 4 2 1 4 9 (p512 [
  0xaa1252a08b5d0460cd6022af35494acbf612c50fd27a80af42babe12253054652533c82abe42c90fd64884cf519a68b53045aad66099257a08c92ae6a50642f5,
  0x465654049a9155e93e4c9154654
           ]) (by decide +kernel))
           (chk 9 5 2 2 6 17 (p512 [
  0x6b04a0a5abd8aa7a29a94bd43d62a84e3c7ea7c8a9fa2c5927a8f5b595f064dca3027516c1325fb292d50913762d292f4f9285824dd3d4a592595297ad359f19,
  0xc33793e2530526ab535e3c5253d606aec393d4152935e6f2e1297aaaf0526ab520a3f5094f66e32e52c11fa20a5ad5d4966ae44595d15b094bb259f2107a9f29,
  0x8bc78579ec45966649866f22a9f1297aa922ccab30cde4f9ac7a8f5334c92be02494f55899f2ae2a57c18b2987154044a5165790130cf58a95c1ad729f0f6418,
  0x2cfa78c53367a1f65a9accfa4cd410ac12f4cbbecd65aa95721494094aacbe50119e98909a6c14ab15e2bd563353f4104fe0e0282a9ab558c5494a0a4dc39c25,
  0x560cc58e4b49e9f34d678cb10966cb44b4cb60b0c66850bf4f960a9435a12ab9494d07b6698ebd5241ed9e98a8462867b1542579415357a810fb5945e9966b26,
  0x14b19e9ac9ea0a416522c531a6b3d73971f24953116b09c19310fe25c4baaf07413067a9653d5f34db08ab1bc62cd50529ec1a4a5acfe2bbe482a6a618bd2953,
  0xa49ac06b3ab13f4f55967a0215a65a5c2a4ad67a8c19296b3d9a60932b30fb2babc5694654b0c359966095eb1949292bc57a54b116a5e9ad5611659abc73037b,
  0xa19485a97a82cf50118241543295cb3c30460c066e678c5202cf5c8571864c9fcaea62cf03f3f85698254a5c54acd9f570cb6099a4155567e7caf9489fa6eaac,
  0x19a8b1327f5085757ca41ed5e1fd63404c95671e4053eb116918560a038f5ac3ed367aac8b2d36c2162a34b4c132c2a566c914654962971655992e22cad2a582,
  0x2e53758460850b04f5c2a7e1acc527ab9a0c0466946
           ]) (by decide +kernel))
          )
         )
         (br 85
          (chk 8 4 2 2 5 14 (p512 [
  0x286518eb12a6029e95b1514d4f51f475157ea258a25cc73f47eb2496b1484a2a58d342bc97849fa425926291932509212b1a6dac4b62a52a3e31d664bd0deab5,
  0x9fd0706282fd51d1c82a331fb5901575253d4c920264d0480af4829014fd8a25d3f6496ba3c248a9f69699290b1e86af13f1099f95ca7808a74956225e3e4043,
  0xb3a2ac5324c1901928f98e8438aac480a4b21a1b1c459269f86498a18a53929357d888b16825ebf6c62fe05b84a4c8ba79150f9a7d067e5716f4560a4f4ae2c6,
  0xc2482c8498a323d61290d1ec6282c53247d992928138aac43597a8099253880b14c94a9bc4158a64892b073f2b8fc45509629923d5252f715588fd51d1ed6212,
  0x13a4992ec90a09dd1559d8a9508aa7d1f07e4f89e47cdd3f2827dac647c451ecbe47d1d8aa32f418a574594628c2c59262
          ]) (by decide +kernel))
          (br 155
           (chk 8 4 2 1 4 17 (p512 [
  0x25117a8f58ca7cfb5187f1267aa02404c53d63a8b63dac7e8de0a167993094059a0cf849fa2bca4336ae4998f65b396f0b4d5e528fadf430c1336536b659f78b,
  0x52cd22284d8d96101649fa7aad433d014f6aea09ea8e996cd2026199e66b044747acf60288a329f4585a8954f5fa66b3c2d50967b2c94bed2e0fe27c25192224,
  0x157c7ca58747c67dbc13f054463e4d67a4153dd3a83631634259e12667ca44d59e81cf74e4a503c7dcc96a0a5bd8380853e6a26b595067b09b1bec2
           ]) (by decide +kernel))
           (br 125
            (chk 8 5 3 2 4 15 (p512 [
  0x8cd715659193e5864043fb143b8933367e3da645371694ac46083fa842e692c53056258c932154b151053bc6546594852f56f1177327ac18c718ea3b99ed4f47,
  0x6f27c4ea8c5b3fdccf64a4b2cc53927b63c9d3c509921cd935ec58c541617ca4ab396ccd84dad5e61cfc3f8e6285194198312a82a94c9465163043f982639165,
  0x6f27c578c14f9ec97c18a497a6395e13ec131d167b53d0c0c959ed27e96d2615e9358ce63598e3356b2e693519673344fdbc4f98f83146b78991f2639165b2b8,
  0x3d1f2639215a6c216bb795c2bca95c9614ea4c1fc937c941534f990ab62a1165715e5554d4a962c50c182b26523e4c92de634b58ea7422c6098aaf84ca67a454,
  0x41498a33412124654d26a98d856f5c93b151965e94d20264a3ec3
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0x3e86b3e1c33e864fa5ed618e578c77ad0d5713c4f929b5ac2bd98e2d627dcd7ba7a8e15ccfa1a0c5354963c9f81890b3c9fa1a5d9622c4f19e27a5c7320cf78b,
  0x9acb40c3e56360c64b5ad422d0346467a028cc259622ed65ad6a9d4fa5c2cc638b34068e12c6f67c145a4f95990588b246095e2e5471913ea199f9b19a7e9153,
  0x176b0536798e3346b47c3257294a1222a8d426c62e49910625ad686cf6581d2844ca348888d3e4b98286596b3d8ca2c2da2a50d9e4546798f57359bed610147d,
  0x933567419490333ca0d9c4066ab8d1ec250c419474728282a2a6f22a5f6385b23d4731c472025ad067f7305b8299a19a5ac1519678935051d2c719379194fe1d,
  0x72d91f0e282b5464a707c992c130e52cf27c4659e4f98e24e826f1017cb0a505358a89329c82b3e7a2cd110b90f91e2ccc123cdea3c14574f93267b191922e4c,
  0x248f8f14115cc759986334c947929101a0b34f523d1ee6cb2064f95e6389f23c50c3f82a82a79fc9308f1b4b747b98a3d843f93e415476795527d3159f265b07,
  0x4c4710650d1e49b3c67ede47a5a8ca7ca19662d4c93f884b5627d0d06499632388ecf53511e8311ca1aa4c16782dc15194fe9c678cd0ba9ea188ad0d0650ccd3,
  0x8f732ca5058f60ec38728e19e8b1dc66a7c6787e59d3e9d1971f905678cd4fa3ec613f1f5bc3d96747a195718267b1e24d8e2dec7d870f4351d936bd0653d432,
  0x27aa0a32539412757f63ec216c6f63a
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 163
         (chk 9 5 3 3 4 18 (p512 [
  0x930d47494b158616262bc53f09192cd9c8b4ac49515a96a8c304c551ad315307011092ca96ab54692a4c51a2a9fa1be450a5a25a5eb0d839287edcd634360b4b,
  0x6a188b262b54f8a54fd3149b2432e722e561a1b068184ea1abb5e88b64b3422ccb285925eb060afb17a63e2a9692d4f949284c51055eeca63dae4a5352d1922,
  0x4245aab4fd2c31d105b5a87296791d61aecdf0309d2d57b659fa4058a3f45296af150a4a56c32e9a52b5292bc4a6ab6fd116cd6484fe12ab27c494cb7bc042c5,
  0x4aea9f1d6784f91e3adcd86cbbd85f20d11109608a130484ac484ca458c75ea2a441582837eb3cc35d82cc7f31d264f8fd305860fd41592679ec67a3d176b1fa,
  0x647469c8f3da4e8613c8b474cb445078711d435356489f1161f20c65a22425068f678f103ecf0f73f1923151d7891d8773b5827911c3a0c5183de8cb11575ac1,
  0x1b9ac64b441af491c38b0d0eba28e9e4745b28d9b09d4190128e837358d3e27c4f8b5325663145999e8ea52f123dcd8632ea1a8c9327c6189f65d7f658cb5bd6,
  0x1d9e2c233d418aa5b110cf7ec7587730b51123ba8c8aabc5a95f4182941264c3948af285858e87328c215e264b0c8ec944144388a3b41187297e98eab0bd5949,
  0xb5414149311e2d7855259e3d926f131c64864986f73f52d788c933ca38e88b0f67bb0cb787192198b30f7176bd82993412388b28d3e27c88a3ab55ac4451d5a9,
  0xb4c
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 16 (p512 [
  0x88cd1830526af12aa9ea6b4d1e2b4962648f1304c92c52f391fa889862c4c33c86493a5197666c16ba1eb19a6cfc3c63e4143c4c182a3e7b53d0e53033e59f6b,
  0x788a71a5922ed62971679e878adf5798a879ba689fb245d8f62ca80ce480cd4b773232495192629ac34b9d86ca831464d5965d8478f7054581ee1aa1bc5ee978,
  0x534acd9e0a2c5612b4b2d9cf594c5410551c4501c3961cfc7c58d0d465099e91f9f8cba18f11930d9c93d3dc479eeb79ec55e7a9fa72b12e67eb0e6a58d43109,
  0x2b11769517a498ad305766f1469fa692940464a4e736527e8798e284c19c947737c87e93f4d554788bebf4f54a531b0e14c0d9c7eaab5d1e3251e2a6aaaae93d,
  0x31fa7894693b290f5ec74a089f519ee156f15762a3c64a2cca322c51a7e3a1eec3a8d6382b2e862ec8ac950f14349562a5d3487a2a415824f9463c5159289298,
  0x12ae809fa4a50d3c4649e2948ecc70d68f829bcc9a3a2e6f13067a4153d61ec632c5ddcd3dabe9c80a225ceaeb1a7e06424c91825da2a3047bb99bcae905254a,
  0x1d924f541b9860bf424d922ed8b6526a9e8c19cdccde4e450ad47eb1453b24a08f72753565a734f16ac0a4a9ca0264cdc7eaf63a405253f53f065ae74f80a531,
  0x9f8a6cfd3d82a6a88aec4248499c7f628c13
         ]) (by decide +kernel))
        )
       )
      )
      (br 135
       (br 161
        (br 85
         (chk 9 5 2 2 4 18 (p512 [
  0xcd8df76b2023e51d9e901087326228ecf4e64f44b5392e4b19ea6af91f24056a57c14829674157a589592c5116384796e7d2655e2bc1e512732ed6af58594753,
  0xf47cae47a85292f312cd6ac95484aa0af5324971377a99263a4c2d5097aa0d5f0b0de2b84d54d56c7c8fd6ebe20aaf5b8f91f3671e280ac48e96a3e52562a8c7,
  0x25c564f282a25924e97a2ec9d48bd4b2ab2a7a429e87a9ceb70109e41ac40fca7c0592b95a8971f2734245b2428fa128ea0296c452523a629f22dcf9a58b59ea,
  0x9aa5a32492a2ab156492d2dea32e0247d012027a8f9264ae4c52d4471f6f0f2c7044cb5157ca024053a15d5b925a58ae58dbe12bd27ab95d9594dc8f25ca5222,
  0x6ad8f8589264ebc67b1d0c978a425897a9884fccb78b157d4c5f22628aab7392635d8e91522a92ab405dbe64292c44c36291d3e5923e57b3db7bec11143962c5,
  0x9ea6ac51fa9ac7c63cb42cd4d9eab226a9eb16429891f1673d9290196c449c85894
         ]) (by decide +kernel))
         (br 169
          (chk 8 5 2 2 4 15 (p512 [
  0x36695714d6089d52c951d1f266cb5766ac7aa4a96a3a73598f519f5660231622bb0419270b92dae0618b3d1f205e5a404f192aedf6b7202202c5968bb7ca3ac3,
  0x3e9358aec17a7b608cd2c4f94084a87ebd4785eaec8f1cd1d5398f57a0c24a8eac464896304a643302733789d3347e304b531c5ee4c669cd0eb31ab0f64494e7,
  0x649ee6295cb13350563c8195e66a9c222bd7a9f266932c725a56926888ad4444a8f996a3a575e8cd0de8ea
          ]) (by decide +kernel))
          (br 181
           (chk 8 4 2 2 4 15 (p512 [
  0xfa02f11093c63ab99c93932c65d2d6328c2b54b22e17253ec7899a45672b796f13ab69f9471d9b83370a7a95952c8b9bc2c1e38582c543259a7a9e31d3e662b7,
  0x284534391ec131478946cb7a865a0b1542e9f311384e98230546a5c54f71e22751192a3acb47cf64967ec321642e028e94132d1d7890b21260a9e7b23b5b0f98,
  0x85ab64a7d9154dd250fb7cce4afdbe3a45411f95608c75d8afdbd96f5988c53f48a9962c4cb2ed82f510185d3c31d5a29c87609971f2163ed4e5dade51c748a8,
  0x3372a648f72be9c870b964a2c8e9875cc09e4a8edf58e18e62c44ad15e8b9b866a737d4de3e3d51132cbbb7a4c7c88724dea828b9659152029ce5478b2c4e905,
  0x8aaec3d6967ca54c93dc808a6649066f262
           ]) (by decide +kernel))
           (br 133
            (chk 9 5 2 2 4 15 (p512 [
  0x7186ac861a1c43b064a96b1dea1761953d60a62275ea63cb5f217c24586c118e2ba94254a937863bdcaf4991658cb531d872d648b1325755653d414b94263a8f,
  0x5e3150349986a5bd4c9864b2d1181931a5a248e8b724cc730dea2dd128b25a445ea66a3a8295dac8c14b692ad52cdc16ec14b5152ba32c65b064a968c1315873,
  0xaca248499232a4a4e6231d222a49092bc5b95e5b1eb03a08f5445053e6b23d4f945ab4f25bcc34752d19a335f25ea2223a7aa4b0927562adaa9114044198ec99,
  0x31c7a98ac3439351eb1d4c45ac9484a22ad26af95888332496a2af919b011b92d12e17acb222af4991616c2dab28752c8b61bd43d63e19b853d4aec7d15a68f5,
  0x95a4bd555ea5c6e787638b90bb398ee41adcc70cd5d9861dc835b8af8f282b8a9eb28c1314f961a1edf8b24a8e8b9244ea40d323d4c52f4cd0e6c97b845a5ab7,
  0x6a4b551262ccfb7c97aa543b1cb6b0aa79572ab4f424ad0f945585b6a932d47e6a4045564280cd6b21668ab363a30d5b07b7c97a438ac9663da1caf7adfc7c95,
  0x117a9f25e8a722c7a9f2a5bf8754070ec1be8599ec930c97c9862f47b1f2cb2652657b787b1865eab45e99a990f5618f645926183253e62279242ac8f5314cd5,
  0x2dadb06b985ebd51d1897ac943e55ab9a02535eb2db3899167849ecc930c7a9f296925b1959b9899809bf0e32c928bd568bd45454da622f51865b5394c57af91,
  0x525012daa4cd498d365a282cd0b5b1ab34d56e3e16f315c4ad8e8a4cb5152634f0cd96ab43045bb350196d345d8c360893658cd3255b350aaadd9b1db7ae47c9,
  0xb74b4f947c7aa95551f249909262f929f015bd34494c3608ee2d23baec7ca4caf35084a2ab7669eb1d2063e586b2a6a52a1c414829f2cd16a66b2642
            ]) (by decide +kernel))
            (chk 8 5 2 2 4 15 (p512 [
  0xc51972418b945878a8c832e45bd3a7e94678a2cce378c918af118aa3498c11cca38f8f14788b2a4a3152f123df21e33d8e8cb4c42f5f22758a126f19ec75f6c3,
  0xf4adce4475e331126adcb5722cc496c684a3f3d2228fa4b3924b3109347d9ab919280a3eb2a76decb0b7abb3d56d3978888cf5317c8c90cd78972f91e3098ebe,
  0x92a4280a3ef12422ce3f4b17690a3e47eb656cb3888c547df2485572b67cc7e3a4951d9891f5
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 165
         (br 85
          (chk 5 3 1 1 3 9 0xb34c4c52a64e9760de2fb0d5319325abab43d4e65784abd6a659adc24a795d8af3e47ab15068f (by decide +kernel))
          (chk 9 5 3 3 6 17 (p512 [
  0xdcde47c0c495393781cece9bc94acce4f609d7711f60972334f56494a6fabace165bc3987359894a0c739285367b1f4e48fa4b377a919129a6a733d7cc2d6f53,
  0x62196c3142a3a6be5f6b723e3048fd5c8f4d9397d9253e456652535294e6324a48cce43dd5d367d8cd176439f6c10cd8081e43a944c98a3048f7aac64a832ee5,
  0x81b263046486720c8723d8221d52f529a21c8f4ebe586455193e47cb1494a32c94589d2120ec7341b3482a4ac959cdc5999213b7566ae616186518c520ca390a,
  0xa9ed64a5314deee19b4d2caa68cd59ce46288ab05864156640d9317a819751b4e6b32ed9a2629e9316695f054659329212829eaab9054a69a11f25252a4a6305,
  0xedea8ac9492cc49bc6672c314a5d98a4a42caf99ba52c33ed6360a0c30cb2b464184b4f69aabb049bce5eb0347c2c9ea524f5298f87b30ccb26294d0422d061d,
  0xf51f3f8870fec91f829d8367125b3a6cce252bb0415826f9ba6c7aaceaec32fa39d8f263245e8c74a632989312946f0967911a8726e638c164a6cfb928c15645,
  0x210de3d83fb9ab729186b9608771672992ddeae524af19a7a8fc1fd7a7addc55d9a7a9053d52527294a4aad1ea9964899529bcb38a53da1c3d5822f8c73150e2,
  0xc320263a53039c8b32b230c8350a0640c76c12128198664ab481880b3466be56613645b04c561cdc60966b92027cb2ead87ca2b375bd863d51581e3c4a586819,
  0xd7e72f92de1eac32e4fb9ba8240cc398898b0cbb0c961ca4808a722d9281b1c26dea6291737928829eb3708729d82629f265d3719c3f2f87f26c87192948feee,
  0x4f5295dc870c551a7a8a9fc4393dafc7c8fa9c4a4bd4dd824351529265
          ]) (by decide +kernel))
         )
         (br 169
          (chk 9 7 4 4 5 18 (p512 [
  0x4a2ad6a446bb3dbb87a9ecab126558ff4e08eadf4da0a6ecd2829b95e95176b15bd5c25e9a424cd19b3524a5ad829d0435ae6ac74d89ea13112032555d8e3f0b,
  0x46c1649bcb7aba229b8194141450982808f5a08cda6c94505919b86495a7aacca592935889091eb119ed7458859be49b2b284ac5822064064a88cd460929446,
  0x8ca022d5097ac44ac84da6458a034d3ed9a5aadc8296ac119a15e4cb25662d4cd5298325c9866abc2de02594529829cc94a6cb5ea18369575051eb39648931ea,
  0xd6663983190533d856b3505599f62cd832520a3d5055a98e5a52d7baaef6232f930453182273292ad6e18e934787cce6ae43d5866a32c912258ab2f90e6f5212,
  0x55a334b31eb113e4559117cab6ae32443993114951e1f2419665069a9284fabb3480ad56e16eb5aae82b34f54445b857add113dd26598a524eae2cd832d1651e,
  0xb2ace62de0612eab08eaacf64792e7358dee19273ad8b1c943de7aaabf408c60a3e7af925a4b555465251f33d1632991e8727b5f12e579ee22ab9fbec6694149,
  0x182fd5047ec7478862d376d92851a6cbb8f83dbc67b3f53c47e0b370f11ec9b9f88fa6d922ed294f6229badc6687
          ]) (by decide +kernel))
          (br 133
           (br 155
            (chk 9 5 2 2 7 17 (p512 [
  0xccc15baccab1f23f9561f28cbd62a3d4c1b4b0cb996630cb35ba2f0616ef553c7ac651f11a5360294a0a3063f7331664a0245866bd4b544505ac8f5a7e0e0757,
  0x6f7b618b324cc944459a2a608b6c314a4d865b35260e6cd2d5662d2c9116bdb047bb15866f1063352d47cc118266d355b8294a27adee62dc338cd1f866b24de1,
  0xa0aacad2aebd4c561dccb6444b720c608b9bb88f17c87acace7bb0c33e0d176b0bd3e6128e8aac2501ad8932dc8b29a1bcf92cc831fc1fc45257b90123c8b609,
  0x60c3e4b8b3f3937a239325a2191688add675b09d1927f0dd862f5052e4b718e20a3ca1c2ea0a8360bd4c510553d495a55d848c16344b9365796f094189320c50,
  0x68c82f58259cf51d23b4d4465222d5d52adc18266c151594a324a49a8f2cd29466a3af5a6959889eee615c66add05c1d3c26419b2d9a63a224e4474739ccf511,
  0x7a487ac252d2d55d1eb112526096a8e996334f5c0ad2ae8b12e36da6ce6b3730977a9920df4d206a55558624a60a62c35b94d1f25f5599c99288ca4a6a06a516,
  0x32d2ae935414b6be4aea5a8ebd482a95964255d314465eab6be51e5a55d13d416127b60cb4db56e5bd152f3652cebc91184da47c991406735d23a5a505a6a22b,
  0xc30cb7aa0b03a688eda464df24b5037ad36925f47c9eb11496ab672065b51d7a93d2074d446b230d3daa8c31675569af541440ccb1ea81db69ac294daada6df8,
  0x5b94a1eb937bd35052f2a08f5829ee2b4f592d749ca4b5507ce4c3e5961cd1e
            ]) (by decide +kernel))
            (chk 7 5 2 2 3 12 (p512 [
  0xeb2ec6334bb32d2661d7b1f3594745ee5a8ec2566b9061ac6f55a976ab05bbd5119888eadecd31ee6a0b06274ab28288aae1bf26430cd5e96e7323a82d25675b,
  0x24c7b25ab7084ab5019ca22225394d5823e466ce54918741b587caccc340c66a3b4129b35c1ca45384bb06060c39
            ]) (by decide +kernel))
           )
           (chk 8 4 2 2 3 15 (p512 [
  0xea892b6d7412533d2625994d30eeb1d23e4a583af91f5cc9889d94a2abb17794a2c4a60a428cd3d97a6488292659455171db5a22b1cfc566025cd7b82cdd6f03,
  0xe29262a84bdafbe5873f076659394f6e6b1843e2d1158c458fe0ed0e112ac9e329888230ee3b6b1eac1849c148ec56d6b1d7e7e0f701222b9b16bdc166e5341,
  0x28e52f95698311d7bda56323aacce69e4a461c756f6b08f28e2216a4255b254d51923298bf45ae2a9ea4abd96bb1929314649e2937eddc4e6522d65ae22bbbb9,
  0x16caca9a6090d4567224cf72ce7be153649428dee94c74
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 159
        (br 161
         (chk 9 5 2 2 5 13 (p512 [
  0x53772c59e1e7772c5567c92d61d849aa2a454cfaa9779695ead90852ce69cc244858655c54f71facf9287ea0a3f6632912e5dcb429c83494c524dfa66c5606fb,
  0x2b4b818ae8994949721d56fd335038fbcc4c5fa31509b0909569e218ab3bf4f13de5a24c118ff45898bf52656b3c7e9f2ab222638c77ca0ac38a88aa53492522,
  0x4756fb592533d15af884dcc8eade8ad7e530518b20c5b78c456ebb0f6558cf2ad4b40516252928cd49a3a334c93fc145a6de26b3140529292949fb6f202b79fe,
  0x7fa2c28d8d224b58f909af83e9394a517051471f67898a9d0916c4a5fa849ea8b7fd2c8288f414a32b63a4a505182f18f94f4a52d476224b42d5e31d24a49515,
  0x4a54f4951f16649622f122b5f1e24551f2bf6f23e0a8eadc3c6e6af8cf334f551bfc324f194841ca62a0b64554f0533d6e4a4b0a7a9757c6492ecf131335fb15
         ]) (by decide +kernel))
         (br 125
          (chk 9 5 2 2 5 16 (p512 [
  0xe262834a4336d27e8cf3fa4c871262b89e30cfe7b0756792d4a5e28288cbf59a8f08b1fa66a3d9e4447ea13291fab2cc6d619a8f30c889eea77f17361a8e8f03,
  0xb29056199c3f94e4b9eed62136517592ca6a77f22259cbb948fd53c8c8971fe53533dac6445292227f33e4c86873afa225ad194b52978884c952d2d73166a3d9,
  0x351e2334fe3b8c916cbb11acd498cd1fa304855a99aa711a93418fc7e90e15acd3c5114994f12e9124ad1bf5067b19a1fc3fa4c16d4e49a0cc6831a0c9722a93,
  0x6084dabe7bb04b5648a9c952d4a447982fd14e279763b89b3d9295cd47771e247844bc55251a1e2259d1531b6d42449a2261929b6ac72525282cc43f5e25d99b,
  0x19e7b8e62435b25c8b7995b18e4a5257ebccff51aac7985b1835b358fe4a44464a64dadee2beadb0546c308f5787e8af889ceb66782ace6b1c44cf7bd4c4555f,
  0x10924c9b1926687fd8c51dad0e2b8231ec4b1fc57b78a5334974992121ab5a22afa8eb6f3094d65353e64288ad6458f32a4f75ac335e6b5a5ec6cf
          ]) (by decide +kernel))
          (br 121
           (chk 8 4 2 2 5 14 (p512 [
  0x514db594d4554141b35364dcf626288dad5b0ad4f6d7374b5562d4c38732d725265562d506fd3355e2ad5b19e39a429910e90a2a13a56e6e874d956b54ba071f,
  0x50b365a20ac53347a97745dccbbd3d6b1527a203379a901101b0d9e9a3254d86a2a0c986c06824146495e54c25151668aa865325a59370319e908a13e5051071,
  0xf52dc66909445930124e8222a9ec944564ba35cebe262cf24d2e2c460adc9d30c5b90659aa4b3abc334af4c8f5a0987050fe9719a26b4f50484b36621824bbd4,
  0x9298a5259a1923d53a55ca4c57edac6692d25a61c86534b1114c8b157d419083db363b5b0a3dccb6334c14351119e319a51d418
           ]) (by decide +kernel))
           (br 165
            (chk 9 6 3 3 5 16 (p512 [
  0x468960c553d4d823e5ac117a649e260a6b2919b3d0fd425053345199ea12c296a6ea98ca7b1518226e7ab04c98cc369a1312362af53243f4f586ca49abc672ff,
  0x788692d4de337320c4659e5c88d619ac4658b1ad3a7a98a4a4a967898a9d6e5b5184665230d1e86879519ac60cc394e2c519294556e834588cadcb2a744a4a71,
  0x8cb3c465fb15af95f232c5a3e6b0fd1295dccf60a8d6b0fb0ea623c2bafd425829ca8c51acc466ee8faca4a6824b69a252acc35159cade8f050436526b2dd4e4,
  0xa384ce4b5986fd15d626ee4c6d645673590862528fa9ed741051ad36b92a2abba729b8cf96d356e13a589acacadab3dac7ea8ca4a7ab718651866983294d53d,
  0xf2d51c7c186669cc50bd6331516629d6f2327aa8eee47919129aca7a9a8f11ef2992915466736b0cd929594d5fa18329336eec1a8c193094ea7278d359e19b8d,
  0x29cc32cca31757e89ab34bd9298662d61536b23d66319122618f528
            ]) (by decide +kernel))
            (br 197
             (chk 8 4 2 2 5 13 (p512 [
  0x9055061211319425e200bd8633294762a47602b745dac61892a9acd12566bc59e1825ba0c978f8789258eb3e024a4a35ad4f30dee29d1d1528fb0cff25d3753,
  0xeaa6a2a4e466c55fe146cd3c59e835b87be6c414f72db0c1ad494560a66906ff043bd4b631482a0d9e19e5b20dfea319e61a3c2e4c95c4b233489182304c70db,
  0xb7146abb3c479055ba2c0ce32c3afaec23c948ecf1afae6334c119af14e48487899c8f928f19cc1494c459e283251824959a7a8f19cca5fe3148aade80d7c4a5,
  0xa34dd112de415875f182aba2a51bfcb78fe7ba3c668f11ea78d3511948b7d7441a2335678c12eef1618f11e2c39c8a32de84a02
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 18 (p512 [
  0xcf6c6523435d92acc3339194a8eb0a0ecfa31760cd86264cf4242b99e8b122162ff33d09288cf5caec3c59e7b9762ec66c394884ca5110ce3d976c39adcebf6b,
  0xff3f4f65dacc599467e8cc971fecd8b167926405768315719a3dbf6525d67214d94e45391fa78a1a7fd064a494caa6a1fb29ace1494df6c230cbb19e6196c970,
  0x4585753c3d9f58735b987ea8c7e9475323c609114a5e2bb11a1d8f6464f547a2c8a88ae14a998860aeee622acf2da15786ea632a6ac329d1bfd2e28c8f2ec428,
  0xe320f7052ec3f54e5357664bfc649ea5db0e823d488919445633d111ab9fb4978ca48e905a998629a9cb3cc35dc7c51a222d91e3c5051e339233115d97720d65,
  0x37f83c59f29444889158ca8212d0b67c380efa382adc4bd7a2d063253d0fd2bb0cabac23f67a106fda48cf1ea15d66a715db6905304c95ba2ca69eabb1ea7eb0,
  0x9a35bd117f85a49166bc43c64a9cbfd11c387891e94adc3c54192a724a47bd1bff5ebb24a4f51582931223090ae5121423e237f06925e8d9e2dca30cc5b99fa,
  0x1141546232a327b3c59d9a78bfc8fa3a888cfb38a37fe1c6681fb055babc5b4990e7f8ff51ebc24aa6bc492a3d6e2a68cc94c11694659a232cd60ca511678b7a,
  0x888b7b1a9eb3ae6ff4191d58cb1c458354c47aa6b9bfd2fab064b3c932147bb3afe3057629c82976cf24c871777f47cd63f415ef123e0ab712621cce888b1305,
  0x78ac6a9a624d54108ca0e7b53929194b49e8c594a5b7364ca3d4e22ff031aa7050712cde3113fee619b531825cde33916b11105b9ac688adc948b782a2293272,
  0xabd1c972ded1d7c2bf254b5e311028d6e94c269a30cb7889054747bc4557bb8f141478c4488ca48ccd6bf73092bc56e618c30414755f92929c3a0d9f531ea
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 161
         (br 123
          (chk 9 5 2 2 5 17 (p512 [
  0x7f06cf40e4337043cdc62b24568fe172fd484b51929aa750e498930ba49a1c7f51c14648834dcb582961a0c44518a5445fa414812e49d64888a83055acf5871f,
  0xc394bd65a0c15894a3057a304931ec8b50a5a16ca5b0c8b5ac2c88a0a6688aa5a4699ef93d493165c68cb24eaf05212fb212b5858cd2f4b581ab64a252889162,
  0xb247c9265b15a8b85b0caba6a3d4cd4255a4c4cf5ae2b4b948c5129b08a6c93e47c8f17db0c7c96118ec394a22222c981856a2ac5335f76d196584fd3e623310,
  0x31cc53364a16d5ca4abd88cb47d8cb196f585abe4450b3d59e1830b6191540cd498e3d6d2564f55b5159c8326c27ac26af0b0f12b33922df6cf22a2f5353d459,
  0x525172c528e98867a74c1949294c54ac982c842f59a7a8a0ae6619f6bd3d4246c250a825eb2652425313e6421f25ea9b09071648a12f491619f7292da7cc855a,
  0x7ab57a1775714abd2aea10cf2955a52e62cd6086794ac12da5699e60a62cd5c93d294cf16933cc1b09579ece4819868490530d834b1eb4164865da4917dca42e,
  0x2e4c133ca0bd51107cacaa6d2e0a2b5f6334ad52cf963c945cc92ac2ad265622cd9e2c53d524a0b0f251225
          ]) (by decide +kernel))
          (br 165
           (br 143
            (chk 8 7 4 4 4 13 (p512 [
  0xad3617031465b95eac8ab9ff09566522525f1fec72bd561feab15eb72be7fa2b3da09291dc504cf51894b3cffb58cf07f9ed6e1627b6794aa320ab3afe1606f1,
  0xb5994855d0457ec2b8a83052bf291fa66bfe7acb1667a9094a5152e43db3c94a7a29d9f6b828b52beb5c147b3f45056b94a12a37f90519a3f96a63e14258c77,
  0x292e56f2d45d95a57acd9a18aad304cd63c848499296a02564679875f5ac5d95e55c960a1094069aa37f8f918e324ffafcb52520b21a082bd6e619ff0908d30e,
  0xa4896c12acc996abb057649565b976af1820c5c7972f95d8adb255e213
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 15 (p512 [
  0x4a02f31fa8aa52cf908abad222e2a4c4f55aabb0b059dbe532181860c2c85946f91152d6164a60acd3f4b5bc4b78325165898f031568aabe16b5986f533e4b37,
  0x6b5759c0cb49562f4b12dcab5787cac23e4b3609095bc2c6599a51b3c518b32c4cb2ac51ade127aca43ecb742d61c29eb310fe5ad5b7d8305eb0b63b0e2a31c8,
  0xca47ac959bb48426525c96ab7192a7bb8b53d62b5725a4a5eaff45866aef052a5211229d19ab91294b5eac71e6639ea4ead47a96a485734f26a909299289d31d,
  0x9689727d4f5bc6495e3b16d3a47890a4acd2bc9092e639ea9295ec94b4f6484b504eb04b966929424f56496ab716a64a0292a9cb7856c85734f1254860a4f484,
  0x96e4a4cd4162a564414b516ac9799570931d159088aca4c722aab929696147ac5466905b7a2a41501abc84b29562cd8545652bec969eaf14e5492e19305b395e,
  0x54943e5f65ac54b7c869e5b4b54b4828b0db65a4a64a2db0590c56aebb18215659d9c96b355724ab17c87ccb525455491f2496b28ad5e42c71e65584aaccab9a,
  0x6867cb4ab7ac5450509ab845bccb3568cf5252d0fb66a94796090120a809836f5ac8416f6994a5a5a929494fb0f55bda4b58a93516e2e52966cb549908cd4d4f,
  0x9d92cd5a45e99aa72ac4b6ae2f531109ab96a5698b2d6
            ]) (by decide +kernel))
           )
           (br 143
            (br 177
             (chk 8 5 2 2 4 12 (p512 [
  0x1ad465a6f255b95f51c17d4aa6a2af32ed0b55abc6389bb3c66a7cc62af374249749892bf4afc246392d5695ef155849956f91fa84c144168f2d3fe7a40586a3,
  0x1b1c8496a618b730ede2c4cf30d72495562d6cf57d4712667c0cab788cb2caabc2c7cd1c658f55bd7d85a8e4f96aec2b93e414414b69320e1651d760c148d744,
  0x57ccf1373fbcc3184899d0eb71372a4fe9f10179a5c2de25d730526b0165921295270b222212ff1ff612b452c2d9615af93fc4852d64c2cb355849642c96
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 19 (p512 [
  0x823ab6eac1d7d96ad87ca5c7c8f64baccbb858b0a8ecb32458596888c990a070b499092d6c1bfcb52f428dff57176ac8f916ac955e430b558bb24b2156586c7,
  0xe2504a0a8f351f32533e4240e2a27acf7ec148e8996796e496167acb41e44eb2d9e4861688ad6ae29b5f2ee5b8b761c9713e5a5ac2ede33ef95594113d86bb0b,
  0x4a1531bb379f24a2ba90d7e0a675b8f11354f48ea760aa09735d4e5621fb2d2d4815e842ccf4c9bc972427896f9f06799ebe4ba8d2618325444f92ee51ccf24d,
  0x8cd20b21a694d3d4a94054b0b49830b3d82a829aa3a3fd1d9cadef14544f92110e4b93257e4af116b016787eca50152b2d470317254de21e31d4a53220af14a6,
  0x8aae2756a60a0dea4144e9fef54bace163c465b0f25504615e33d1e23d54119ef1ac8cf9ece4c2a7a8a90bc3dbed616f0519e32672f10cd909013d4a11ea97bb,
  0x115ab520a2bd8252b3448593014f449592969ea304b54df0a3d50515f2520aa7bb890c0505a6bcc20e42485572d612808ad25aaec14a096b01648669fcb50cf4,
  0xc6439fca94f88957c5686eb707f3f60a79a7d5e33d051e2416137f63c78867415664f867534375f13f879e890c14254877ea0af35049f20a8e9e2994252e15ac,
  0x589870956867bc4cd0b384d4d35213219ea8cacaba2e4954244e899415095c996c22ea7b1923d90ef333d5a57467ce6890e64149d33a1c849ed6e304c9274870,
  0x27f0e3cc3f5e685e1cb7218e6324b7d1b2ca0a1625af34fa6f5b0f38aab6ab0c15a986668c32ae1248467956b530c5598709449391564bc544568e67c84558ab,
  0x2ce1253a0b771e6a3947
             ]) (by decide +kernel))
            )
            (br 155
             (chk 9 6 3 3 6 17 (p512 [
  0x9496c560a3255dac89322b2558c2e0656c5e9629f414b719b15ababc4b68e8092d4062220afb4c44d563210ff3d4c649c55018193559503ab87dad6b751d5f63,
  0x578ac161656521242aca245ba42ad017361989fb153268e27ea7057dc0c60e164955316ecb1212429fa3aa64a5f7050bd3255d84880c9529cf87f14a6093956c,
  0x2664a4a5677a859ca6024d4f55044a5eb256488aaaeaac25015ab347aa72304aeb24b2ad64a88d6455c9184860a44bead4acd5c30672b7aaead9288496b6f283,
  0x8cd1f833543292acdf15abb1c7fa4a4855d4554122a3cd531be1c90b1e8e105afadd7713190d1c98a2315b79610c9369254c925284b558bd45e8652c4ad94881,
  0x31e648c930c8ed76cec18cb055bd4f9a3d9c5a98655acf838a885b06cd1612f8ff672ee3fc85f62ac6694c3d99c8f0fc25af32c59a2c58a2b64a5863a6f30655,
  0x11d18630cc64f9fc5c99a93
             ]) (by decide +kernel))
             (br 87
              (chk 8 5 2 2 4 15 (p512 [
  0x592a0a2255d6cbc94e5ac5643571ea6689d20a54c755a8ad20e437310190a5e061270520a4592149459a4ed30914e45a42849eb15ab852b34b4c05252aec74f,
  0x9766a0a932b6ab2de52888b39295d4b44256182a7acd8a82fa1305192b6ac72d212a3a6b612033d182598b32ad6a4f64a16709494c744516405053ccb553ddc4,
  0x1412843ccb641aa705084d062a8e93d88bd4b7845adc4b51e4ea0e062c58e48563558cc2aeb62cc5dc3f64932f30
              ]) (by decide +kernel))
              (br 99
               (chk 8 3 2 1 4 15 (p512 [
  0xe819611926299b6f203039687cb24b5404968cd64dcc304ad84ac2586c66f18ab0aae8e0f99ab35250c9495f34109966a9262852b355a212cd31511b0cb6af21,
  0x8f6fa0879c2501566ab03058cd652929f2296062730940c474ab84a07290b52adeb25a095b25d151e65e8ad2ce3a928a58ab365b5718a5f64a49492d0487336d,
  0xfb3d462ad59b15058982ad19b2d5564b63192325ea1e6932ccb0c04f5668b09bc324b5ba8c9a48c98ebd5112529295d4b662a6c045d70e3351d404df47087c38,
  0x2cc9315592a3a2f4cb24c92d1d9b7560cc392e7d9862ed875cc97aed9c2aece9688f7c8f9116
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 15 (p512 [
  0x448f6a72dc14a6aa65d969486832db3ca70e445150c93d4a994a2b692a68aad41832964c844d45ac15924a541455eb5727aff20a3d55a2e50190a228ad3d2f03,
  0x214b59a2628ea4305404b516ac92dae4679828e91d506ae32d571764b507254ea225cd4c2ecf30de52a4d9a22c930172959b555059248429c936697626260adc,
  0x506a38ef0527ddc7f95d494f524a90d059222a5b24294a2cbb2424254194a0e0b57cd81e6428ac152d07ac161254921648b9c15014c69e2034db3dbc458456ab,
  0x90909404948b724e5ac92d49e85a652cd406c27fa0c1feb525288da4c2b265a0e6cd40643731ea4c5923d5fe888b727d1c25b69949724168e12966cb5fe28458,
  0xb2d1555b60a80ca4416524a57a60bd6824b4c6939abddd8519fb3860a1305506ae306732925311648425412aa94a74b98296acd10966a0241479609291bd4ac9,
  0x92e65a5a8485297c9e48b2e4b51565c8a79497a505352d59b050c3949563357288cb62b570ad2af093d56b948ff2c260a027ac255d05ec26d2455115ad9e5a22,
  0x29f233d7253e5249492dd455c842cd6ab4a425585c7c99a7a9f74f16e08b2265ab7c9921474b518a833eee62d70e4bd9e136f16d58cb6ac7695dee65052e5bd2,
  0x98a5a559ea3e69f1517a7a93526b4f14765a9305909314865b611478
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
         (br 143
          (br 120
           (chk 9 6 3 3 5 17 (p512 [
  0x1d29518c94a53632e82ff98939324a3ab251d666583b9eb25969091094498a5ccc5a19ec14265092c52551992599093147746742192b31897ea4aa398ca59f4b,
  0xaf39588258f6c12cc2c6aeff54c82c756e1bc871823dbfc37add3e9b1362656f5993db5a8e28cb73f4a3acd3e23296bf496ce5fe25232e8266e8e4fadc4a56e5,
  0x3924ab1499254b547106b528e28f5782a927f8ff9c957a0b0455e8e55e82a50b7aa75751cff2c6cfe6d07315baec253056095329c89648a4837b06a725326cb2,
  0x87b6096a6f58905106485fa9d2aa98ac265ad6182831ec3d9be8e4a51d9ea645ac248e96b2e68e60a533927ab189eb36aaa0ea7256783395f5d2ae52c94ad315,
  0xa4c53da992d2be8f1d23a1e5623258298d053e68c8321c336ae9bac654acc2a6ae50553339298c9051be7b315bb2c4c68ea48b33d64a25c6f335823053949452,
  0x1acd6223a3d8ce94d5c198c64151d3a89d4c8afd4cce13d0ea313d829328e90916b3516a5ca3a94cf6a6976793d13558a7a28d9e2e6635351c3faa69aa62ff27,
  0x3b28e306ae9ca7aff16e55d3d7fa0ab32be4c94782a4c49482a1b574e44e6ae7ea4ac5518c92dc5192f292e526cf08e9474e53db5957b
           ]) (by decide +kernel))
           (br 123
            (chk 5 4 2 1 3 9 0x21255cabd2c9b1664d9ed8262898a9a871964866a52e62c1648828c93169b6b54e3ac3 (by decide +kernel))
            (br 165
             (br 133
              (chk 8 5 2 2 4 14 (p512 [
  0xbad56643466a441bad44159b574d8994046689116b535bd3a94c24ab5d8c930cb1c85574b58e20c0cd5a0ccceb32ec4fc0d212c613e5db04f94dadc5baad5f25,
  0xe576192a393eb32dd5e25a94858a6d2966d345b92a4d85adacb72569b398193d42505136cf1092dd9a82d353990ab4ab8f5404908ad4f6f2cd0fe5ad42abaa49,
  0x2760a9b13d4a4a927ab5abbd4c5a695721e7229b051ea6683fd6acd3d69b095d81f0f5a69f230612831127310990aeca9aad5eb70abaccb54d8f65585a99abdc,
  0x3ab0ca9a7a405056698a67d5c21d06a486757a065344fa74b919a829ea455252959957618f91fd7709162628b330df230eb630d9e3e4b920ac358f272110516a,
  0x2c4cd324
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 17 (p512 [
  0x14a16299afd25b01518c926294896d355f055bd1c434b7608cb435254a496a4a86a7d9a4c44b5ea66d3427e0acb0b1659921825aaaf4d7aadc64a2b397fa0341,
  0x9eb582a022cc1ecf561bfc7e8ff65ca43d5ff39b589b196cdbfc59a0a7fca47ea523060b3d0f57fce6ae27c57aaec1105ab95f091054c96a1064f31cea50852c,
  0x7b2a67e8538b6c12f69a9b7f909213530acb05fa7a84ddfec151e144c94e9c92d7aa122cccb67d3446453aa661b05fa33d9a30593312be52b705f285869494d1,
  0xab85b33c54d9ecd518970fd82cc43345b658c351d35fe9f2320c914658d36df6b2c267ae66286a6e30d0d2e65a2a633a0c618cb2e76ba69625b052d343b20d46,
  0x94b9054a55951cb59e4a419ac12c5493160aa3067bf54632484b0536ff29a64843996c1314c929cb1a6e0a65d6f94b0e6353182c69fa6199e4f484a629ed4d5f,
  0x1ca6736b0f6599fe07d863fc6798a414c57ab0d4630c8cc15299e965192b2ca4b19cd7c9ea6e4253d3f69a3f47a9719b94e9e896b26134d7f882a52fd252f512,
  0xbe3b98a224c13d4a34d94ec30a3424a7265823258a7ba6bfc41a9a146fd494cb948fd32dfe585291fe13d7af53147fb2586304cd3d44658284a534d9e9651ea6,
  0x6254d4f43f53628497ab8609eb8555c7acc5466167217a9bd943d4
              ]) (by decide +kernel))
             )
             (br 173
              (chk 6 5 2 2 3 11 (p512 [
  0xd5ad36196cd19a9f4b92d5592114d51d6b2db1abc32d5625cab5990558d8658d2618623b04ab32c3da5e421276325c3d956c709f4dcc759c255f0b0cbb7d4cbb,
  0x25ca0a6c4d8b94bc54ab11
              ]) (by decide +kernel))
              (br 169
               (chk 9 7 4 4 5 14 (p512 [
  0x59659870598cdeae4245d5825cd373fd05669934d1af5cd9a32d3184ddcb0a6255d31325960f59ba52cd5d69b5d262648c94064a19a94b05012f4c9a6cb68303,
  0xfd94dcc6094d1465ddac41b2e6a10560bf67a13d7e8ff84e6e6213564c15014bc648296d8c9091fb199ed7c1be16619fe3f4306127ec14848b760a02cda6827d,
  0x9ba7a9689e982cd848326127ec166225e02cb0fd5d89e99e60a6abb7f98f8593667096a0d377fadec64a47ea4c94a12972127e9093f7263d49fa68fd4be6d7d0,
  0x5d69a41559525014f48299a98a7b5d17a64bf44dd82a485e94b052b35d105325074998a03251ea6290b196a30cf84992b5668c918b648c960c260b4d9683fa0c,
  0x8a71cd26535734dd8e50576af2b280a32d08c142460c667a3f68e3f4c28ff7e92925252c2cff92b066e2b2659ff3725d3d9889ba6b192d4c90cd26ec13f63305,
  0x3fd35490de968fe244b54b8b755d8c4b9625ec88a5d73499052af3711ce64a45e9eb0556449b2556c73261cd9659859e4d3e55
               ]) (by decide +kernel))
               (br 177
                (chk 8 4 2 1 3 15 (p512 [
  0xe67a22a2d4ab90cd633615782cd76ff126b599632d570b28d8f4715751c55c9093b551557991a61d653d8282cde65bad4c3a38b530c8d4f498a4afd9ab2e0737,
  0x396588779bfc2e662b5a929e85bd361230f315cd3d4c8cb202b555c5b9967e9e65ccc49ace63361818cd5190b2ac15e1679956cb20a2794c55a8c85a06b988ab,
  0x195248ccf464ce6062333d31e130b19655986212a4a9a30e6b2185cb44360a464b7849ea5cd5f10eafb2c8c94a29602a6c2c90c145ad39305765253d26a9ec65,
  0x9ab341ccb713e4ea6c39aad6a53abc5860a7f84fc15019a9193367a4d492a7a24d864c56f0533d761e7052f70d31d370326a64a0a4d58ea4a7a2d7
                ]) (by decide +kernel))
                (chk 9 4 2 2 4 21 (p512 [
  0xd9ec0d4185daeae282f9292ab9394c4a4a62b9bfe821095064b05212cbaf85abf50ba3c0e6e19255acc19331a0a7285864ce52d20e8e2ae659270b9bc0d8f7b,
  0xea465477ecf4598bba735957a7a5553d41541819054652d2736f12659ae4ff84c2cab13d335821825b7ea622a464d05495bd252b5391097aa3a415e73d818b31,
  0x63c2c31e176b9bdccb9890bd501504565eb394f5e65653d4b5fa8e965037a6d5f79cb47ece5fe0b57a9faa4bfd6f192a08a0b26b33923a1eb414e5ff25109505,
  0x3471ea79d066a30482a9af5119b5bf67a42c32683592c53d9cc0eae61d2d147053fca68c1799057fd0460ce4334ae8b74f672b5272910f542484c151a9ed5e06,
  0x9506b221a7fadc52acc5ba4d76166c14458e2acc12cc31672931fe24c94a7273a6b1e130b14db5882b04669eb4da083d5018cb04b53f44db245da1620b0b2ed8,
  0xe53d2ee949099ec144d59a9ed544e53d7aa5c5e59a82a7b4181c2eae21cf39bdac2857f608bba429cc34b97996e4e4fd1faa32dd765d6d6334af2acae8aed353,
  0x465834920aaed566a9c880b2465b3424a28cb765c150166dd44c47fb360a5a9e664b04414cdaaa9309a08619e6669fefd15d609ea84c144d5eb419ec0c525474,
  0x66c65099e93d9c8ab19a05dfab50cd60a8c8296e7e91d1fac365853c157619ab8c64f50bd3356f8c87fbd6e2aed354998a4a23282866c64c9a6db4798cd3f53a,
  0x4253e5b88619a62d359321219a8d4f69b371ea4de9a7f8b54f59e9730f778192169d8f5720246501b08cb1777e9e70511375948
                ]) (by decide +kernel))
               )
              )
             )
            )
           )
          )
          (br 155
           (br 129
            (br 133
             (chk 9 5 3 2 5 20 (p512 [
  0x534d4c94b196687a8f5508f55750d64ca4a785b9672546612bd16e162a5a0c8d54dea12a62962f51e6cd50d345a925535194f6123159a466f627c37a9e4e0357,
  0x745694a59b248aa9a3060a7aa84828a16a4a6a0abd2dc59ad6125a4b329593250f24fa524987aca54d11a5cb279b3686f13e5a8decb32494a0ab7419694d5292,
  0x58a94b6aca9cd4c828ff3c91e5a54abd3248aa9a17a64aa4c761a83291052851e54e32a0a72114794c8814d4b71fe5bc547b5e992162cdc652952c95ea2db155,
  0x2baa5acc2f4c5a58c723ea6a7b047999a5965aa7a964a304c1aa62c57b194a45a4c7799938c96ecd1ea4bb169a888a3a7abd25a92b16730109b3793e9c94d4d4,
  0x3478f29914b3c92647a0a11f4b54e4a24cc6d2d1598af4c51ee3cb255529a62993297ace5112d2648f533652868c125c6097b19b0b262a4c719a336ba96a84b5,
  0xb69652eba3d59729b08832bd0507b848a9c14f5968c72d50daecc429729aead296b048cb22968c6a53535054b7aa964ac916a599822e4a9b0652426322dd190c,
  0xec29b53ae9052a7875e8b15299f26424589268324a912624646148c14414a58c83cac64ab55b85ad2c5759f31e96a0859d2cf54b4a550ca5e6cd212588f31094,
  0x8cb024165298d7453d424e96182a1a134a99032955536415194faf4536ba96a959651ca6b0294d744f89927f0ebd24aa521224a94d7492af60a16c5ec14f5509,
  0x23d828a965584b0da45a5ee82947a9d744156e479874b8c8a69e74b45462b1c53696a910992ad6625a452e4a65c5652bd0b617a96d4d8392919585250a3d34b3,
  0x282a7c94ae94ba6a5ab0da4d0a8f5324a2a74d2a6bdc951547c245889d4b4b2d4e4a5969b3116230bcc3ccc394b14
             ]) (by decide +kernel))
             (chk 9 5 2 2 4 19 (p512 [
  0x3d25125c1cc5579a884c650d11984a4a51e0e9b0112960935b49054669b3d121849861fa94b04cd43490a9ab0b26020dd0d27282b244c986f55894d62d1e96f3,
  0x94bf4cd9e882ac4c516262ce68f73658b924aa6a62cd3f4f518264a4ac50c9495eab0a323d4ae3d4a6c2484c96de3349d3fac45092e485ea4b565448f58c9795,
  0x574628b151e1d96574aed8539426974716e454a39ed61a5a2f5626d26ff1214a6de274d5c04fe324aebd4c53f49099a4958b3d1053d6125353a15d831fd8a484,
  0x44e99a2f51e51b14b1ac4b4ca4fecb2a6ae90d2e260c548ab169a1871528c28f0eb1b0861c54a31e2b19cd2e8e10e3593ecb28ca798ca5886d2e527f1ea7e8b1,
  0x5658d61b669ea535691825a69ab08c93d478d3561619fb4b949155a4abdcc7e878c669a29b093f6d34b9e88f28c459461cc8b314de2c48b0b645a7c21a3c6e33,
  0x2a2b5f0fdc28c919622ccb96b168e4997b262c58a89b136c916cc522e036328e4a547788cb6297b80dcc2bdf6197872be8f535bc44628c52f69e92884d2c5350,
  0xfb7b9261f6f726c54a4d9223cfb62d4d863ec7daae47996f1090b2e8eaba02c924a284f764a02b127a7b854b2c62a3e8e61af53e454628cb4550196a434724a6,
  0x8aad4af19a2d4fb6092931662fd18232d4b90a328ace45aaf7930589fa9ed2e334da383f62a92ded26b7058a6ef6147013c4bd99232d394b4a6a52c578d1c534,
  0x649fa3f4479967ec652d5ed1d251ea58451a7a789929cb047899296d35ee62a528a96f456ee0a365c66a6c30af6499a166c90c961c9464bf53645a4c4a57baf8,
  0x2328a915a68fa9c8c5119314f696ce54d
             ]) (by decide +kernel))
            )
            (br 87
             (chk 8 5 2 2 4 14 (p512 [
  0xd5f5150eaad32c4553e22c7324a8ad2c649429f192573d83333be42b24fd2c7322c4e8e64594d20d9fa598f0918d31df3153d8459ecc749c143347964c05670b,
  0x5c36aaeab27c7aa5a56a4d4b147659398892d7ca0dee16f572accb31c55bdc454f655d96066431574b4756e8308f13f5729ab731e7293b985bd5cf72af1dc18b,
  0xf62ac9c95992a0d6bb1adc0584e71d4a5faab7bd4c3c4aba9a4c4999a0b727ccb39b045baf65b5eb4d196b5be6ae0a6e1eae5aa6c7d94d559498c95794a0e961,
  0x22a7cd8c494
             ]) (by decide +kernel))
             (br 133
              (br 99
               (chk 8 5 3 3 5 13 (p512 [
  0xaaf46f398d594a55dcc863245a48d84a2ac30863e54dabd4e4a454455255ebdd590c38a91562992f540622119b996cb9a2ccb19ab3a2411329464df571cde693,
  0x8eb155647bdce7530f6c194960cb5b077713862a824cca5254650e4656b5768e2acc5116992c262c75190f523b394b966414569ea889f355c1e3eaef3026aaa8,
  0x3f0877bdced611160bd45cce645af70947805a3cab2024549b2adea3f1722928f22c6d608f53251d929beaec31ee3e6ae306962accd06f2ad925ed5c44443af4,
  0xf92f655d2d64c2452da3a39112c612296b18a9ec8299a872ae7baac138fb41460bd50e1eac1494de21c222c14399c454f743936
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 17 (p512 [
  0xb01fe2aabb2ef62dac4619572747f25d96569252d87c92e09ee6cb494e6bd1f24c4f927596c91ea3d553398f54b55764c44668c30b13f922cd3259688ae526f7,
  0x465f23ca0a7d3990919a7c8bd94a62c1a5acc7ab1a25296b273e2ac88a7eae3e51e4444f92d2cc8709bd8abb2c3f85999acb0fc8f84879a79cf564669683a98c,
  0x8cb3c86f94c2426d834b19e1fc470757296d19ec849f20b6431cc9765a3d062523cbe4cd0a17c9ea8f17a368629eacb54aacab860be4d3b0e48895b4aaf09129,
  0x86d19b2d1236f22a96da6c37316f334e78306d1fccd398b7390f53e51529529608f9166c1326f63348b2cc3f18a314c25aaac6094a9fb987a9f2c13143faf645,
  0xd4359b250b110567ab4f9668abb35933909fab836c259a232f92126d2664a988f94159226a40be4c93164cc1652c111960c45663247f16c94a5a19a62c552da6,
  0xd53e3fab8992742daf43f8b486d1ea721b50b6b2d8c137a1c52a2c21d825e8b4a6c7322d42f9222c93383eb34336ae4d4c9aec24336c2abcb41630921241562a,
  0x4a321bc9b5492513a6287f54983154b492ce5ea2d59224a88ad443ac4a10a6f91927f22ed61422a6f6488e62d9366f192264371eb6b4f85ab05365301ccf2b5b,
  0x56966f326c828fb4198ac11921e6f56099a264915255b192ae106c15991f152f6255059
               ]) (by decide +kernel))
              )
              (chk 9 5 2 2 5 16 (p512 [
  0x287ec35152dc8ab1461ae47898a3156e5b0f141586cb0c1d1c7f8a8f330e42a194a8c4b4b2a021630994a6b2179a2a534f37faa697067a0c64b0e0aa9bde96fb,
  0xc65ed630c57ba5292ce47ccb557536392526a94c8480a3c25aa7c55217c9e6c307fd3561618cd4d66226af33fe4230c5358af3202f922a3050561b2c4268ea19,
  0x9294990d8c5682628c5091d5abc4b63dc5ed832d21c8aaf6b6202f9202929e23fb1b0c4162a16b79b066b20b7b3dc92a4363629632b7212c63ded73964aacbda,
  0xa8e525043f92e3391f2d22218266ce52d8291d0cb8ebf4671e58a1ecb0a441ede280da70e2acc318329089ada632dcf9cd63a982757ca312e51dad8320226309,
  0x44453940586a314665a725b1e24988ebc460c15462d28ebc4b725b5921115a3ad690abe61b2ca3af4192cf90d242c256b0af1928b2d264227cab28ebf11b1878,
  0x496a327a957291651838990a333519a48490a14668c39a8f58cb3c668c1434f5316527f16a5092d4359a62d1e96a328e2724850182d7c7898265d1d8618665c5,
  0x3f
              ]) (by decide +kernel))
             )
            )
           )
           (br 165
            (chk 8 6 3 3 5 15 (p512 [
  0x5535395b961564ffab92d3e47993164d57648612e602608cd7ca6481b158e2dd57092d66ae4156ef95d859c952d24af9404459255853d5bd8c8cb46b0c255f21,
  0x396130c8f58cfb7b8f931cf754cb098e3dd151ee8aac663af6ca31c419676f54deb6b1096199aa9adf462d47cd4c7b8c759aa7a33cd5f2532e4e9725854e6190,
  0xbd285410f5479194f6ae5be9ac10a5869554658e55909294ab57bccb395b57976b7968bd18e84bcc4194255a72f598c545a957434b32ae2a2f4f559cc52cccd6,
  0x3113d1e51eabcb421af5336722aecd434f996adc3369a1f54d609f230460a9af53e65aad26a4d52d5bd6118e9aadebd13182b26067cbcc2bca115e48b35825e8,
  0x2d3033dc3d6067bce484b223fd9a809f27bd343d69b
            ]) (by decide +kernel))
            (br 87
             (chk 8 3 2 2 3 13 (p512 [
  0xee618e356087b3cd4ac98286596f632cca68b19a8c99e94f9c866adec64b6b633808933cca7a5a53e029edcc837cc844b5ea17af5a68f524cf3529254b62aab,
  0x5cf63055717a4896a25ac92d75f030b3a993b093588193b2d4943049d23e1223d0d11e9d3e9ec9e11e932a67b7ba0c3053db99062d42dd0341926b116af30cb2,
  0x32c4f1964649f2d4d43992d5b966498bb24cb11f8cc5ba9e53d267b99668de627cf70665ba4c4b6325a916f3b996c648a6a5b0358d535b94f5
             ]) (by decide +kernel))
             (br 123
              (chk 8 3 2 2 4 16 (p512 [
  0x709a31d66f52ed562d8bb40c325ea7c8bb55d4d06335f67b1f216d567d9721fc5b31d921263e4df7323afb3991d0b5305925cd5358bd4a9be5064d4c52f6068f,
  0x724a98956968ab6487aaa698a4b194b4c982864cb4bd7c863b4ef990a9466ab64162a24d6631aaba2b0d5bc7dd4c7ac766a61cc33ecb392dacb58ad2ec9fa98c,
  0x2c5e9924999a26cab24af565896a4af52985e99a930bd498de537c941414c5cd521317252a6b988ca4a9365be70224c18655ce6325a68296bd49297a61be5775,
  0x4d531a6a4a454c15e9391e5924942ecc3496724c62b19272455395d8f24e64b411932d7a9731bc54f0eb9a921be4b8112d829921bd8e48502791053261a837cb,
  0x61cf9192b31f2232f9888f960dcc968f99cd4c1f7318a91d4c672
              ]) (by decide +kernel))
              (br 93
               (chk 7 5 2 2 4 12 (p512 [
  0x89312f4b78ab34f99c84e53165ac4abadcf51f2c5a68b326259dbc62d8e4a30a37a628aab3194b4b38ff2560c1413260d8d1d588b78487f94319106b9c15f321,
  0x945bc55577ca5455d82659f22068498f193d8f9424b55b94acd262464445255e98315a09357ca72305410a22056e31cf6cd17a98be612b11634c6328ea5a4249,
  0x7ccb519214b91f255d5d032124558208f7dc
               ]) (by decide +kernel))
               (chk 9 5 2 2 4 16 (p512 [
  0xd5feb520a4c52d294484a296c1452c061a272968bd8aa424d0f653916a54e83a916f547b0429acd4e4abcf63226280b36825e4ff08f4e9ff0919b4196aa50703,
  0x9a6f14d65d6b65aaebf85baff4d5acdf870b164c47362328089d3fd42cb0acc86e6b5bcc485574e4b71eab1444798b34c59262c061a26c8725a90bcd3a3151e3,
  0x20a665e72d648426627a993050f554e629ecb58a5052d1936112d4ca3b9923ab8d4e026fc388a8cb23d2160cd52d04f90ecb9aa5a470c71fd96439214f5314b6,
  0xf55bd90d31cff196c5c98f323acb14d8edcc32cf77fb596c4b6b28a9575346094d98a42b12aea52124c642f3668c120a334f57992165cc430a49c14cd8ca3b35,
  0xc3056e2dc4493b6f59a2c82a5a605851e6323cc8ebd5058a8cd1eb050cd8ccb69a0f2cd3d464cb41e53a63c14bb8cb2de5ac5b187d3ccc324c66bfc4561a32df,
  0x246d82a0319909192b2a498ec11754054186afe6f2026091cca98e3d5ff4d4465a213214b4c53d5059e831e328ebd4232c131e0ac99c8609e67b0995990e539c,
  0x57199a8c3126459bc2663262ac3352aeae9c8c0dccabad89322c52912ab14a7c983870a137956cb12661b0e0669322cde55d5ec7212122d28adbd8582a3aba83,
  0x555ab6a6c74619160fb669ea82cb6e630cb141444a32cd9f6cd1e6f50a566a0a7adcef624cc30c396dcc668cd8c852b356a5260a6fab8b1255571519255a221,
  0x27223e5a15b2db7977bd89b0f637a4c4cacf0e2af632cc3eec735cdc945a66a968cd4952d5669a3cc66d5d66284fb336631924a49479cc59262a22ab1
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
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 145
(br 135
   (br 141
    (chk 9 5 2 2 5 18 (p512 [
  0x3496a24c1648af61c7352deb0b10b80962609e2b34d8a7c04c127e24a53b25ea788a7609014eaccf613257444a718a21c7939ad5562bb4f0bc3058a5aa9d46b7,
  0xbc21d77645ee53a5c4788526cea58aa442a769d558bba9f5b65bc45a85b52d87478de3250121633a1c88bc4c1598f116ac945ca7ccc3395e10289398102739eb,
  0xd757a42d2d12ec164a9536518c929d2511253a7632d7a19331628cb12e57b267296a42b555bd443a2e474cd16dee44517539259484c90a7314f31b065dc737ba,
  0xc5d1d0f6658758594ec9266c08a9658f64793f9294b56c85b2cb398a42b1089324f72c56a21d4f110f75a99a608b35087921ccd1d4a7648cb2cc6358a643049d,
  0xf4f62aac6486f18c3fad4cd4792e2d492c0452d0ea71323cc2c29ec13dcf668c60a23554390137af43786614f013dd0b66a423346f54ac421c7b64a956621c59,
  0x234a728533182214a94d996214cb58c2c4a4994d8cd31e9faeeb33d8a732d258b8991ec63a24a9a6d0ec90c6c528c92a5a56d2542d214b4a75a93b7b88598
    ]) (by decide +kernel))
    (br 81
     (chk 8 5 3 2 6 14 (p512 [
  0x37baaca7a3e16d1f44d4e14d1f0e65c9f2b314f032869c8f533476334e630df27ba58c329a7cd2ca5a223c586a719aa7a2e78d6d363e6661055ac7c8fae556b7,
  0x731f7c9410c119b5d53a82a7ac6b60f14167292b0c589f34b56c489f2cd4d9ec8b9013c56a639177c85e2ee3c64a4c96a40586c507978ae63e2d4a096b5b494c,
  0xf9588999fcf721a29cf7788f153ccb888ad254a132cf12a7117cb058654ccb1e27c8a7828cb668cb5aac430d821fe2292a962e9b2be3f8c18f9431fcf5618afa,
  0x2bea756cf92be3062e314f58fa66c321a5347a9f267494a791d1a486998a67f47d86cb0772cc
     ]) (by decide +kernel))
     (br 77
      a_sub_0
      a_sub_1
     )
    )
   )
   (br 141
    (br 85
     (chk 8 5 2 2 4 18 (p512 [
  0xea4af59baeef715b798a63cca14e89bbcd0b3fd4f438c6455211e4f6474b545485aa52e12d3d95c53bfc9742d3226c871ec1ecbe50c74439532529e93cb592c7,
  0x7a2233c5c88e1ac9e57d3d775ba8c115c3a22f15a92d07253aba96ad49d9436915257922505314b56b1127319648853d47aab68cc457a2b662c7515494216c9a,
  0x413ec1eb213ca534f14f775888a8928eb3c869fe8ad245f14f67a533b9fa5c9f9212d45ba028ba4e630b54fd212be0d92af22e1d4969431729f251198a9feb56,
  0x9485d1fe871e58a48ab464961889525096eb92b633c32d3b5659eb5504fb4464e908cf32e3159780a5393067b16426586b21d6a7511d5d50d5cd9f3ba7867ad5,
  0x21b112223d602538b50f29fc05524b53a94b244a9127f8895b8c914e851f53a4fc7954b14
     ]) (by decide +kernel))
     (br 77
      a_sub_2
      a_sub_3
     )
    )
    (br 153
     (br 133
      (chk 8 5 2 2 5 14 (p512 [
  0x29535b90d53e43012424de72f91963e52186cbd36cd11e6592f30ccb9083353661d647d92f9aa5b217cb1c9ba5e4a53713747d1c8ccbc6692fb1a62f94d9f6f7,
  0x4b67155b393d51d373718618290a74b965d3e030325e5ba2a0dc7aa02509627f28eb713c2d433a38f53e69eaf12f4e494c85f2976586084f1fcaf58b2ca795e5,
  0xe4c31614652e5a8fe9c8972bc57c65394d986f52fe3051e62c5888198d3c6099292d9cacacf476593d11d92d9d4b2feb3d1d36242a9a9b6117b3924260ab252e,
  0x564a91964d9635655f253032f25e9bc
      ]) (by decide +kernel))
      a_sub_4
     )
     (br 147
      a_sub_5
      a_sub_6
     )
    )
   )
  )
(br 141
   (br 139
    (br 81
     (chk 9 5 2 2 5 16 (p512 [
  0xf4d2c50889094494afd62bcc68c5cd3edeff219111047e84fc44a178852a2294bc521969112de93bc50147884a2280bf66ec56788f1dc1126b3fd6ec52e576ab,
  0x3d4316b332daa61e3354a49a90e7db2c7e852686f13f62a80a847ea7a8acb44a53550de25abd696ff29e09f1725f495fac5799152123c50123509b1aa6c55b84,
  0x628c55ca1490cb4152c529d1549dfa086c12a5eb115a901474f5129a5a9c62ccc314fe53a645a9f606366ad4b984ac542f31e25d8fe1fe8633c319e76f1e2fb1,
  0x9371547452d154de92cd23a65a2244937014b542cf0fe668a4c0414b3788a5a6514a5b93ec1335fa182b1474a525e52a9b4b29ea58b6af0b12bcf54493222b09,
  0x59ac365a524524b65854f22515424b1a425b9bb0ec588844bc5010fd62a6ecb21aa1b0e3c42a5016294d789943fc566f1114e52d1256b3460adb2d5a8a4b4659,
  0x51fa80a866e54d292c61f5b1370652366f8354d8a6b12d78a1a7ea5e12da9b06771ce1ebb011edeb52552f609721e245b051562a9c2c4b33f66a528a5a52c508,
  0x1014a4b154c62962230ec3d5624aa6c25ac12d8c52deb
     ]) (by decide +kernel))
     (br 153
      (chk 8 5 2 2 3 13 (p512 [
  0xc4bdaca42f519e21d6d4365880bf4cf424989164b61657996cd07ebcd6a57879a16732bd9abd1495056b858c60dc7f285e6c14dcdc33559c38533ba7697a1ef1,
  0x4bb7af6cb2de1c4485b8cd5094a5890d1e5790121214e6f212736692abd2c57606d9894a2c7315a9594f5830b0e664d6c218c7af4dc3c4f9422f44693efd27a4,
  0x1630f596aecc915333d3602f33ce7535ec8b65866cb5764ac50a7c588f54b48667a6c21c670e6
      ]) (by decide +kernel))
      b_sub_0
     )
    )
    (br 85
     (br 121
      (chk 8 4 2 2 4 14 (p512 [
  0x96f5add3cae4a4c50c594a2afd0d65cc8bcfac629689b251537c9c3f501a5bfc9498a2c4489ac9cdce034f539253152d444bd08da5a22acbd44669658d5e16c7,
  0xe2c652c90ff5047aca5928a8f54048717ca0a5b29629ac948a7d6521a0850b166e4854153e5a43ad8cfe0c35d8c3254194a2a4444391692b26033f09cd654b2,
  0xcfd2747e52c5519154fc8a929111899929eb167e570b5465929692d92c7d5efd0c552dea3d54b44e52314c95047a98b931ea49d4b4fe028a9d47d9ea5fc184b9,
  0x7aabc4891117a96a230147d925c9111928491689628449114393ec53245049d64a5c8b5489ba4e1acf64f95b4fd138e95d4954a0ee5493e6b4c9734b63e14288,
  0x4baf458aca18b55888793269a2029391697454c547bd45b8b4a427b25d9242d35465270bda59934f
      ]) (by decide +kernel))
      b_sub_1
     )
     (br 133
      b_sub_2
      b_sub_3
     )
    )
   )
   (br 153
    (br 139
     (br 135
      (chk 9 6 3 3 5 20 (p512 [
  0x39bd0ca1982315155656e529437a8a59688d334a16590e0f5a5bc53722c294b5628275fa7a8f99b99c204862fa3d82cb29a5d8a70afd36969c9424360a6d86a3,
  0x52cb0c15352b7ecb56ec30932ecc97c8cd2f60219b7fc58fd2cea594b2c47eb15eac3788af1fa7c9262d6a59bc66a4caf7a89356d5acb2965b56352dea32e3ac,
  0xafb2c3f4b7abe7ebd51e3e52b07ab04b5aa8f99bdbc275294372f5f65d2e9a0cb7cbf47eaeca5bc432d1e5ea2ac19c8b7d34fd182325fa78a145da56930a57e9,
  0x8cd2d4931bc649ce9acbada6c32d9bb7a565d4c9996c13e6962deaca96674385db163059695a3d2a1768f5644db2654d5f2a69588d1ec11262944f566f667d93,
  0x5b34c9a69e2b15ba4c3990e318fd0e6648cecb49864a325ab350126a8a85bbe4f51f28fa6b0466ace3354b57d6e49b2c86098ab2f93f59a78adc3f304398c949,
  0x98cebd3259606f66a1a7a8cb24486a5256b34f19caeca72bd6222a46b349522c16e6257a3a9ea2a80c2c629a357e1260d0a5bd5f19b7f4af26adaec579762166,
  0x4a5c916bb3795e14c336bea59cc8586692cc942ce68f0af21a2c4a8a5be501629625aa0d6ecb050b34ad5ea16648419833b92937896a12425424eb345093a953,
  0x41dfca5e2c94caf2612daaa2a7e8cd31be4f1306b6b710607941af69a31a9411e5ba7278b050656ac420d3d478a52c4cd2d42d56294916832167304b1ea835e9,
  0x1fcba9cb04298435297cb04f26f0869e4f147906d1b1623c231067ecf6fe2f54b4b6be5bcf120c66a2a
      ]) (by decide +kernel))
      b_sub_4
     )
     (br 133
      b_sub_5
      b_sub_6
     )
    )
    (br 157
     (br 135
      b_sub_7
      b_sub_8
     )
     (br 149
      b_sub_9
      b_sub_10
     )
    )
   )
  )
)

end OMA.W315_119_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 :=
  OMA.W315_119_H4_R1_H4.closed_to_goal
    OMA.W315_119_H4_R1_H4.init_r_bits
    OMA.W315_119_H4_R1_H4.init_b_bits
    OMA.W315_119_H4_R1_H4.main_closed
