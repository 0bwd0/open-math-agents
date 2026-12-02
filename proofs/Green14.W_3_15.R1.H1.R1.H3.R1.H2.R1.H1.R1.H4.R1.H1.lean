import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H4_R1_H1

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 157 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hb104_hyp hr105_hyp hr157_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr119 | hr105 | hr157 | hr217
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr105; subst hr105; exact hr105_hyp
    · dsimp only at hr157; subst hr157; exact hr157_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb104
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb104; subst hb104; exact hb104_hyp

private def rootR : Nat := 0x2000000000000002000000000800200000000000000000000000000
private def rootB : Nat := 0x7ff500000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 157 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000002000080000800200002000000000000000000000, 0xa000007ff500000000000000000000000000) :=
  (br 101
   (chk 8 4 2 2 5 13 (p512 [
  0x9f0580c848ea029125a21a36902c93e92159d6f62bf52e294324f9258a690a029709cbe4c5bf423937014b9f4a284f7e98aa1182529f30d0972969ea3cc50ef7,
  0x1e9f2028d7e81bd6652b24fd8ed1cab89b2e582224fd49d8a305271cc4f52b7c983093e8f91cc7c98ab94749b9889c9f47cb149892d7c8b9809b40c59eb25f22,
  0x62a02f92bcf41725f242d76490e10f84a42f9534a6a1efd6292114f3bc3d2780a4c15b2143d62126b52b417a7c87a4e49b1602139b7a1f233045250164a4660a,
  0x26c7320a9718a7c95c6b9fa609274b52e4d8e6109
   ]) (by decide +kernel))
   (chk 9 5 3 3 6 15 (p512 [
  0x733d8a2461a33c9aa42c123b25a78f14954b4d44f57327b381f32b62a26b92267d1220587c9f656b3a7c435927e98aa718a424c9608c192cc4b4a5a7eb3eaef7,
  0x9d21b187e98b3d51ca3d8c809f224b013e4de4f92f271fa62dbed631496aaa25ac931555bfbf413daabf4ee53a5747abb3c305e2679f244d4b4d460d1c92a572,
  0x9adbc2290a56a1aa77e8c151405886198ef7f52d1317658cad4f8a557bc43051d2958afda3d5cc69215167a3f68e3f47e89ec8d8a59d1489cb6de1faf11fa955,
  0x5675ebf602474f13f478891d9dfa628b39f4b33168a27c8796dbc7886d4759b182f13160a2edff27a3dfc88a4a58a3a2544513260dbc4888aa77c8ad3043164a,
  0xa49e4a4869ac17c95511142559526df4548462c3dfa324c520a5c97653890c1490bfd0962b0460a4a315214254e2ba3a9918a3c5762bab414e0fd16de4ba1e42,
  0x98a8725c86297014dd3d07eac47949e7af92bdbc58a3a2c51d1de02202ad2645292e98b147eb060a3051128a90a233d7ca9ca28bb29d454fa3a25a4cc4462a1,
  0x21e57d3d6710c4864a8495a889fb3d1ae3b9fa21ca5578c115cbb176c59390587d1c7e98a8799728b3d51c2725d761fa304fd8
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000002000000000800220002000000000000000000000, 0x2800007ff500000000000000000000000000) :=
  (br 167
   (chk 7 3 2 2 5 13 (p512 [
  0xd7a83060b7d1ae7cca458ab69fab8c712dc598dbe8f9afbdd6f0c92c56f82d1c82ca67251cd73e4a393e5bdf33980c3c638a392f2d31ede8ca3a909013261f23,
  0x91eea38f75e56551ca08c54c6d6f128ea0ca6428c8aec847c8f92864a20ac58ebdc3155f8e95b29848263053d52d90a4a84bde032b2de27cf77c87ba8f053e53,
  0x4fd1cadd5d0152c7ca5a809e3192524f5216293949a030
   ]) (by decide +kernel))
   (br 55
    (chk 8 5 3 3 4 17 (p512 [
  0x126226c4f2524cb5df35f7b8fd5fd8e3f42e5927a98e475012c56b05a3c3c535317ba7a3dc7bd145ac842d6baa0d34fd162cbc24314f17bc95478296365dff1f,
  0x85f24c4369828496b2129a5298296c9496a4292aa60a262528a58ec168ef70ae4986e24d7f2a41715c4f6b8f92fa94cac3d9417ca428ecf496a3a5ca523f6573,
  0xb75f04c8be524a58ab189b1dc4a4bd6b922c72524f405262f4c520a873fbfc18e25e1a7fb1abf231255893e1e27eac5018c83f98f059588e94ac791d1c4b5294,
  0x4b82563ac94865258a4c571091d9fc4f52162a3211e629630912721466539f2
    ]) (by decide +kernel))
    (chk 9 4 3 2 5 17 (p512 [
  0x490a7b410ea80c950e4045359b4498243c848fa3c147a91e3d54a4bc764ef704fabc7f93cf627d361ec8e3989f2b9ee24e6b932c527478a0a7320a4497d2f1f,
  0x7e3f501a38dc474f94c96a0f9c7a54578493913e6a35c369cc9893d0a538785abd4f11e23716a8093252682c91ae172399dd825280dc4e7723f1e4ac7aad5394,
  0xae131b29622963b05a383ea5a54ad629be66e0ae9b24c4ddf2324f53164235e52959dc4163a949854adf28f136278f94150a51e727f06bd5cee11e6b98ef92b8,
  0x90e7f15296a46878bc1fe0a93a1e5e81e9fd8f4ad0f49d930123252e46306623246098ab14056afd1272bcc123c4395e91a3a7f928aef11bd1c2364225a591d4,
  0x44f88e3990c779296a43cae10c92bf4219053c4feab9293158f211e25798e24254a8b05abcac648c715d6a18b4d6164a7fc9c31e0a0ef053256b0fb592916260,
  0x5c95a1df25721e809322fad8486121e5219bb15010979ea02a5c8c80b363d890cf5294b4a5bf66e0c6414e677abbfc4f84f1ce6e9cc3cfe3715e3146bbf457c8,
  0x3c439ae9b9379590187be4ae099276b73735c8790f55d377c95c5e530b17ca02404c152d0f918d704f2b15e4fc3c55c1778c9c4258a49de21633731c4d8e7635,
  0x3a3d642126af93290be4c99492980a0b0f13d4f98e4b83d58a949ed01ad8a0929404b182a1d26405292bc9c9392b13f27238be1ec974253748d0f1cc4f91ede4,
  0x8c8c72122fabd6c2236f948439f56f9ea027f2127888e9f227c250549831ebe57eae939492146505ada032b2
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000002000000000800200002000000000000000000000, 0x2800007ff520000000000000000000000000) :=
  (br 71
   (br 142
    (chk 8 3 2 2 5 16 (p512 [
  0xcb2429c9118592c0c2455d263fbc64a4a4f1594953147c9e27bc9469d4716f64c7ec3091e3417e85da7ac92f4750fd6495284b145a9fb1f404649fa56a9d3f05,
  0xc25a9417b92ec95d87ba4ac925694a7af91417b97a7cbd58a2727d3d47ea1e12ef54450d3e672c9538aebf47a9729f9f264bdd9f131e264a32628a9152c516a9,
  0x62c44fd6781f5aec53c4c933e722f4b506f93a4725192fd4fbe4878ad84a06424a2bc5ee49c44612f93d456bc64b3d0a12a4b94a4f15e8f93f5920fa5a973110,
  0x1015abd52d245093c53e4052914b091ea3694b4125dfa29c48a127a9ec979cb243d4f1aea123164a15a92bd672495facf21e62a465285aaf52655c49612fd378,
  0x1e21b9f45321278d1cb527c7894a5bdea405093c68e
    ]) (by decide +kernel))
    (br 123
     (chk 9 5 3 3 4 16 (p512 [
  0x7246868fd8983716e4e6f43be42d6123d462be47a96a48a7e224465222309818c54a656314299224de26464a52513f1113e91a4afd18a5a89b0ccb5a5be626cf,
  0x72809924a9f49b9529cc3c8296a9a902649251722bad6224951125693d358a2d4c1494fa256b6a12929452d12a409f5fa5318249d0f13c472d89298251404a6a,
  0x48c7960c3cde2f4951491e4fd88a1ad705b4c6de878bd2a4c12d43ea44f31318a4a8f21853d22523092221996a425829b4f852c943cc44fd25693d3484a4e492,
  0x8f2115013eb1492a5abd08a3cad4723f4c152892af5260b2bd3c42d50d93a46c114959e2691bf493a4c6297a7ea545e9e27e992609e44ad93abaf606e9fcad49,
  0xb43d94788f531582648b396b25568bd2d4812ce939ae305378988a7e0a23f65294b922260c14bd12b44c52a9ca164d05257ec8c988b993a1e24ac52d64608a84,
  0x94fd26cf66f07b424fa4c55b489369f8fc143d4373c49fa096a4c43d88fa26f54b683112ceb191178ce5924946091fc78f13050e8d12e3d95d4968e16a53b047,
  0x2c5929274441ba6e061832595894c45014c488bd49f9fa808a940652c113fbeaa62ed5d2a498ce65ac58798f4fc489ea531ec30531575faa0a4a3f55b25cd24,
  0xd413e89ad2537ac941dcf5294ada269694b8fa095358c94c3c9fc4d0ea381ed5ba6a0224583274c50f07d56d4f1f4fb24b585a92311152c186a7a848c13c484a,
  0xf147d3749c939ea7e8c194a3f0924e60a
     ]) (by decide +kernel))
     (br 143
      (chk 7 3 2 1 4 12 (p512 [
  0xb370fd3d8fd3261e494ff28a5aa7247939272b893ce5093f52e6f0f25961e84a4e44c9749d116782d70ac1129aeb24c511a4fbf4a3c3c6099252e8ed3c260aa7,
  0x3fcf54243f50962abc949eb0f20a7f88798305628ff4ac9ca0864a44c533e4e7ea5c2795e31492a564e123274b91c44e8e49d9e9195c7ea962f52
      ]) (by decide +kernel))
      (br 83
       (chk 7 3 2 2 5 11 (p512 [
  0x53149ea1ac108588a9b0f80c144f886a7ac18ca46889294f486ce45067a80d349ec461e5044990b3d2ec92b3c62ca5fa2543c8c949cf43067a306530544e12f9,
  0x3c8c4a89586947898c13f464a55139485b28f1314e22cf176314d22d526305112230f51466e2292983471092457264ca5ea495090a560d043267a9f235fa3d52,
  0x27c7ad2c84c4c44cd24f8594d61e445019
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x48ff7ebe44155751dfb0f37a4c88a8e94a4649e12425fa62911465034ac7a91b2349e7a2d4ad2e4f13f456a4a2d497b3a7b0d4a8fd0fe57511425fb473e626cf,
  0x8db2d1c7fad6978287c86e7725c3c4374bb16267f0792d4c9a0901087c0529a0a1c9fa6347829f249d0324a7ed0435c3e5d9a4929fa2ecd2ff15c35e4e78a1a8,
  0xb162641656d7222608894ad3d304957ac9d761ecf127cfd10e92b1492c04af471fa5d8ff48e1a3fe123d41f5fec5192a9c048797680be67a69cff05d404bb2d6,
  0xb5c3e626465254fc92c4daf672229e887a3299183414260a4ac9e52bb20a5a8f28491141464ad5093a8ad13e792ca66c6d594fa44dea4955f0525a3c9058c87e,
  0x97ea5c958b5a085a96cf588b5c81d9c18af53260b2715e18af9939ae40d274269b259e8609fa88ae5252bc3e4f1609fa44e1a22e229715a888fd9286f5e8fd5c,
  0xa0a72707cbfd2b1dcd7929fa9512e2b4649ea60c44304da57c364e7883735e1e2e45fcde1713f9f95c160243d0344c2e4f5889f4af2069592d40e2256889d051,
  0x4e129282d8eaf5316023c8d74ac48dae959e49f13e6ba1c6b94d9ea230f27a2bc3743c05f257095be5ae7f87cc9d13256fd12ba0abb2d24e4fc3d098292d4ad2,
  0xad0d48c0ddaf0f22256c9c6493e4b93d4964e6b887879254dd0343ed76f256575594161e93a122bc974dc3164b274244450557cc543c3c12582a1e4f6bb7c044,
  0xabc
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 61
    (br 132
     (chk 8 4 2 2 5 18 (p512 [
  0xe1eaad4460613c42966c912ec57e8f51fa7c98a1fa62d7d4bb5bde26cf139988649e24fab4b331456981609be4e638613fc7fa3a772bc49cf7829277f9bf4f1f,
  0x4dfa147a28f54c503ab9317ec4c7ca23279c888a6e4fa72f92b5038eb140ad7fa4ec9304bd92a727ec0449469629250f27b9a5534e47c8f294bd49c9117aab64,
  0x513ef9929272d2ada5293bc493bd449d7a9e8bda3d24c78888d3d4829f27d4c92d54c693fc89a4ac298244deb055693766d715549f0ff472ec34a0a51c7659c,
  0x3060a7a9922b9fe25450be494a7af593aec4743749cee3c4a689a1a3f4c94aa622f51d49c7cc4c3262647508a54147e8fa5087d88a0682af536f71fe7c82298f,
  0x3f5250fa98c15530f96497a81cdc608af271364a8609f4a11127f15de2305fb4712a434a14c5fa5e8c17c88911ca178ca4
     ]) (by decide +kernel))
     (br 160
      (chk 8 4 3 2 5 14 (p512 [
  0x112a91bf4c12996b1faf53c44e60a7cb053653c81a1f97121649f294e7c25a9e9ea54b247f88a524c4c9305212a4a7a7a7d7cd5c6b9821f4c1264c57ce9e26f7,
  0x3e2bc9d375688ead6879aec97ec04404c993a1e789212f4c56b9213147f87727e4aad13ec1d3892b5cb9c9c879733fe4eb3e9cdf1f1fa35eae60a468f86baaf1,
  0x81dadfb3d17a608fd5890e304fd3fc9f1ae939fab19e89ec4490bf488bd45e95e296bb6b90f1327b2762c146292d59ca4aaaacc9c474bd5764e81dae2240c4b9,
  0x232de9698a485e24b5ea2f4c1226c57c96f2a63a3fcf9434f5296fdb5ca45e98249d8a2aec555462c94c1207277891130460a4ec54a5ea44c7fac4bb2de55e26,
  0x7c9fa11c7f15eaf13223
      ]) (by decide +kernel))
      (br 167
       (chk 7 3 2 1 3 14 (p512 [
  0x131d4792c8c948f95d85dc0e8e679290bb1feaec14b881d1d0f13094b3cf11214a49b60be6269bbdc4a4f54060a55cc72027b9f4990ee4c98e7bc1480c8d830f,
  0xa98a4a50151e0a7c87ac8494c14a3a1ac5969e2c10c17a98a56d478290120282a52f53165a173191fd0178ab47a8fe9b90e3c5014dc0c4060658a7e4dc9b9fcf,
  0x3fc147
       ]) (by decide +kernel))
       (br 181
        (chk 8 4 2 2 5 17 (p512 [
  0x350156a22c59c813e535d99f0d21a82c444451929a643c44394ac529c947cacd83270889fa774c4d715a8894d92414415fa60a0288b24828f72ed925cbd5330f,
  0x8ac1062be64a94b3c2946f7caf43d63ac4b2626f7080b2499ae9e23e454c0480ab490a642ec1bb3ca63d566c9166bd928bb3dcf13e43dcfaf511140532b92f44,
  0xbb9f9973c49fc46df2504f1fe8e51d9e1597eac4c50ee5e95c7fab89715ca393d0fe996299efdb7c4c2ff2515d8e4950165d0e0ef473145728ecf89c0c4f49c9,
  0xfd1ea3d6228095782c8429582648c11fa78e260a2427727c3ca0a977a882c858a9903f5927a98b213c68e5d8cf2ec78aa6ae18b211fcf110cb3b3c
        ]) (by decide +kernel))
        (br 146
         (chk 9 4 2 2 4 17 (p512 [
  0xe28e94ab48299e1fd928eacd8e47cb14042698ec56b826a0a67b15ee0ef053e4ff294a38ff6b8fec94d832673051f2599233e5eac10f98999281a3e80bf57a6f,
  0xf929b04bd0d71e4a57cd5c45e9e2627ccf21a568fa372941f53744df23e48713c5729af536f7089cfcf522681d5cee54c489eb571924a98a7715a5998a5da7e4,
  0xc54a501105a3a272d4dd1f29af4349224d842ab52a13a4a9365dbfc9190a263d4fd09b7fa4eb128f136086905e5f1fd1362b3c6098a3d493a7c87d3aae27af90,
  0xa1c7731c5dc9c69e427ec7c4394a57829dfcee4b5015693489c0ca3a07571fa939531d82b146b98e9baae55e06bf92351cbb44e5a15cbb938c520b472ecfa2c4,
  0x6bb7c89b0fe14d368716727116c782b041fcbb0865d94dfe86913475297c88b07735ec257a3a532b602404a3c4c7cc8489c74435137fa3b57203a77e89f2bc89,
  0x9a74bb10f01459fc96929ab92d3f64689a4e5dcf4b7a4e5bd27bf9fb1f21a809eaa98b147e4651cbb4a51f1fa0eefd49cf156936b17f87a8fe4da47011fb2922,
  0x4b4fd49c90a0294a46968fd3fd271fa5295a3721d1ca3a4e4aaec438b
         ]) (by decide +kernel))
         (chk 8 5 2 2 5 15 (p512 [
  0x97262c351d1823ea06878c58987d8ebf43267a1e49540d9e7b98a3e4c98ebd43d5723147f6093d7ec16ae51d0110186a06c115b48e8e48e02fd1fa29bdf4e8b,
  0xe4528fa4abc5017e8c9aaf0540d826f0f57fa462c4b0cfc7f88e7e9fd0e2b94b10164bfdae33d23638afc4e0640d137b83c6231d0d788c16de24681a3afd9b86,
  0x9344d9ef520216d8223b1348d1f7eb14a4a623ff2e9b91144d056091d40c7ec4d8a13188a6e87a26fd19278c743067b05ab8dc315ea8089eb24f5245312c491b,
  0x14afd2224a52347dfa3f5058eb244b8ae67a4648d1f6489d29582f11822b49d4b8ae304b93b9
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 41
     (br 67
      (chk 8 3 2 1 6 13 (p512 [
  0xb44c7e89e2bc92b16de9fd1c5e3f52b3d50143c8093d5250d62a2643cfd6b880a7a5c94ac193be4ae3144060a49d0f4e882c9d2386b044944a80a1e95bf54f7f,
  0xf61f0524eb78789727ab04fda38854f8b78fa5798afd16f4068f0917bfc5893a4f58a14578a5b6f4ac92a83272030f6084164b6f2034765c80b5dfa18b252035,
  0xc44e8972cd0a3f4e2b10e2304b33a8ba304539834d4fd04789fa35e569b8f787af43c4b15c96a648a73dc7a99278c9c78c4d8214a60d1d673ddfa082c11aea3b,
  0x4e9ee851
      ]) (by decide +kernel))
      (br 123
       (chk 8 5 3 3 5 15 (p512 [
  0x71f23d64289a3a305114de629f1f27a95c4d9ea9e8f953d296092d4755a6f8787ea4a84a1e8921e90b051d2126b9fa3f4c13ebe4485827ccc65618b252b59f57,
  0xf2d7378f94752b4fc3c4949b4749698298b2622264c10ee379143786e2b8ee7927aa79f5f230531949214a489b5c629cc3f0c9be67a89d7c89d1c9092944ebea,
  0x4d10d90a8b39608c53c4cb9226bbe64a5143e9736967c9c8486790d58d726bc4525939fb370f91f32144d292ca8ed1c4dd2b7c95cee4d91d3e5290a47e98aa71,
  0x53df31d19314b88dbd6753df32528aae8f9b4a97351f260ca47ca521f6d2cf1fa6b909474cfa3b2e0fb214fcd7a7cac0fd478284156a53c36221dc9721a7ca23,
  0x1f4a91faf907ad7d4f6496f
       ]) (by decide +kernel))
       (br 143
        (chk 6 6 3 3 5 10 (p512 [
  0xc614f12a4ff278f15167f471e39727e4c54d4fe4219339879394fdfad7212a093f928a725cc5a683b92f1128a60911475eb4d648a51122792a629dca0a5dff27,
  0x12120a7ea9
        ]) (by decide +kernel))
        (br 83
         (chk 8 3 2 1 4 13 (p512 [
  0xee8a9ce5c4a52bcbc252122767045828369bccf3c963276085b4844153a36b046292748d0fb7c45324344f93a4b8b14a53222c793896f42b141c67a67b25faf9,
  0x6735dfac5079395154124a648c560c849cc3c162c14fd111de4e5348d5061f6b80c149391112f2349e424a9472232726d09808957ea26cf1136292b4a4949132,
  0xf53267a27c8d629272d687a4626b7f93d1ca2a1e49d13abad73db78a29fa87cf44692ec52b2565eb571d87a9935707764a7c3bb0a6f18237ad7291323046d7a9,
  0x9f3f4959ea3b14460a5687c049c83b7e89749e031d1417e9019391d87c8cab8
         ]) (by decide +kernel))
         (chk 9 5 2 2 6 17 (p512 [
  0x87d4b8bf570b558a5a90cae6e2de9fd1e4627cad1ea484e60734cc24de571ea2c5212b6129713e2c45cbe488ca4ae0d2ad3e49495cde314952126f4bdae4ecf,
  0x4b8eec53c532797c95c485ea1dc694e52184899254b291a7aab5390fa2c622484b18c8ad4e612977face22225bd5010f1275194256246bfc989eb13a384f25a9,
  0x304b97aab64e770fd3d612928789fa852269eab6569ba1e0be22b14316ae9aab6948bb95a6e22260b14b5938fd2ecde35d2791ac4628c51dd826b87e93ac5428,
  0x4467a94845cf529cf9254a51d13d3fa39ae35d3f1fa6095a4151da388b49653578990520a5788d5c8b94a8bd56d5c4450a56b5e1e414b11417a8fa404f95cb04,
  0x8bc4244f95f276289f5d860a7cb394f27cabc258a97bf85ad2762a02972f9ae2d8ff59c9cc9c2e4ada0a12bb2528e9f2406fe5fd2b48d27a3b5c9c93e473790c,
  0xf1fe8489c2c901324f9609bd2f270af56e6e14b474ad3f6ba1e15a7e9bc4b6ba90a3a37a523f52d95a5c1bd292532b4bd6c1123cb15fa7ad1eae44c9598b57bf,
  0x88852b4a0bf67a14486d3e5208eaf93e8b2829ca526f898aecf54f4a6564b46295afd2227e8fdb5ca5016b929b3a5c928be4455e414c12553e304952b4c51829,
  0x172ff15a0992b5fc9e4161e6f2bc8
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 171
      (chk 9 4 2 2 6 16 (p512 [
  0x9b16520ee3244336966b124c6baec3283b2cd1356b168e1624692aa584dadeb1234eefd679052545c98a8d0c594d044e8ef137a864a627749c2c4de3bb5e7aff,
  0x53b04672b25288a432716952e06f77a92526286ca4378ad3258eb37eb3c86a829b93793a26a788d1052a50d648517eac49324ebb07653c6fad96648505c186f8,
  0x4a4c5639ee53b067e24aa54f42e57656d8e2948d244b993b04262629be5235e7afd2fc144458a4a8c759894b14f79583b938b5242ad3042e52d4c6424a895484,
  0x95ef1262c9528aca5a2e58aaab044f6ba9892b9091d234ca3c52a4f536324f13ea9430495989473154b137e95d53c35e2657b14b508ebf58a4952964a945ca26,
  0x6523f541484b13c4f70f196a56849eab7c4e7b11099888f51cc4f43b7a9e3311ea43d132e6636f116275365caa42e462d6cee4dcb5821ef4114f114943158e6b,
  0x9c94aad2aa8c96149519528a731566fd0b389a629ebd4628c5a08b13dd82314f744e7e5992544ca3cac9b24a8698a37788b7c4d4b7a8932a
      ]) (by decide +kernel))
      (chk 8 6 3 3 5 15 (p512 [
  0x69fa63df4628c57e9e293d9562226692569a314f13d449e1289a1b3916631dfe9b9eefd948b51fec52625a90a62936fd21a7e8be4dbc62212ca74dd273dd3ecf,
  0x7e4f0512280878c14c53d5827e884a26908808ccda7f3b8c112556acc648c93c563292b694b158e18a58dfa7f2be6e315ae5d8bb93bfc7ea264a8f1182569745,
  0x44566529f6264f443e2c64a7251cf760caca3c4e9e4fc5c8c543b0431d829b16fad97c52a7e7aa9e2fb5e1e3c4c50c944656ada943d5762c54153b04528bb609,
  0x56d312cc93d2c94bdcc14f60210b1343ca0c9d4b7a8a09eea5304b326d3d44de3112de5fd3f5990129531088d1e6211aa52bd1d628a3a945f6bcfe5610eb3294,
  0x404b140d211ee6ba26a5226b327a40d6693a7f2514781ce5310a15893f485ee292a0a94b362a524857335d373de7a
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000002000280000800200000000000000000000000000, 0x2000000007ff500002000000000000000000000) :=
  (br 158
   (chk 8 4 2 2 5 17 (p512 [
  0xabfd9a1fd4d15ea76b849a12a0887a495e32c3516265d4caf29d666bb24a09826b89390b354a55452c976790e6094b91c4464d045055335d2f649237fd358afd,
  0x4c5aa1257c3457a024bc9f4b48567d544bd255894990aec6787926ccbaaa4c2c57221d5e43526a76492353413ebb2bd668524c36a9226ac14be1290b3ca0941a,
  0xb3928abc75534968a2d4a0ae2c95250915e7f99e408da952e345098d75095eb2c324bd36a92c1182918ff32566ad66c0491911426aa96867a128095e3519e80d,
  0x5d93ec124d2f0b12ed0a4c982c919e5bccf5994198af497d4c649829094e62a54a098a5899eff13a6095aa9a1232eaa4a8429aeb509784a42958e8994743ea3a,
  0x554
   ]) (by decide +kernel))
   (chk 9 5 2 2 5 20 (p512 [
  0x6d36ae0cd306aab4be4c2959b4afa87b24b4afacf1617ca1eb6d5cb6d4efe1f267d2d53092e7cc6daeaa87dfd8fcb9715a4c913e498f9304b3648f967dae6f45,
  0x62ad19e589e25ea664a0ad11936788c54cb3c66b24bd0fe1fd925eac63a48462a5c897e8f919e272b52b71acbe2c3e48ebb139679127c8fa9b4aa4c678b0be45,
  0xb50b59caf4f116234aa71d18a60bf53248cb55346785dc94b5245362dacd5a95034b35f25e8c92c498dc59633d5a2c4c926c5397f71192b899acb2f47f19e5e9,
  0xd0a4b92265902cd5e81fd7b6b5f4cf5fc74a694d9c83698af9334c93c64a324630cf409417f992bb0fe5396c335f264a3a9b4288724a8e9fcbb2428eb3dfa0da,
  0xc1196654d367f132a7109536b266941282b4c948a1fe92bd43bf45258ab49e218acf2cc2759267a14cb19ead66866dac42a4227d9656b2425cd23fb3d6220426,
  0x92a766a4eb1162bd56c944453e1af4b48458b3f6f65cfe31457c95115d866d044bac42da229f1bd4e5054d524669235a68288ac57a18b2121555444acc959e2c,
  0x82b116a62b250a0a9285f2c53342bcc55db259619a5fafa9b2cc870cd3248a850cd21c8abeb057a272bd1e4c19226ba7290b14aca42c93c53219e3fa42c90c91,
  0x7f272b56083c4ff5515566aed0abd17e6698a1fd5716266ad50acf19267866b256aad0b133592679f22c58a3147c9feb13b8c5325423fc9b2856a33c244af7ca,
  0x7f30460adab51835519a3358231557305969f0d74e85dac4876599ac910e4e6aa5a8
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000002080080000800200000000000000000000000000, 0x2000007ff500002000000000000000000000) :=
  (br 153
   (chk 9 5 3 3 5 18 (p512 [
  0xe5557f2d28ca5aacd9e26cf02e496bb486fe176cd5e8b3be592324909ee62be50947d266b97e425271935314b4b5f2a6c3466a753e2cef900bbfb3ebdd4d0ecb,
  0xae9b10d4d9069f09f35c5719cf74da1d82bd0f1245064d9194353d10d58dfa84886a7a96d55f383b38aa8f130502f923f4d17d648ec48976284930fe3f4dd4ef,
  0x4da1c1a6a65553da6ad30521a8998af958b048c98a232b1316aa2a6c2a6d19a496d22549a68f735cbb2fc465e25c89c29a5d3220a5269af13f55a04e0b99a2f9,
  0xd854978d3424305649f2415e2226f154c16285284934bb255b690d250ad63f52d4f41953db3a2603528ab87e3392e9b10c539ee4e92e9f14e7ba1d9226c4ba7c,
  0xa949d2849f1424289366ac4a49419eb14a98ceb51554354978aa660559a29eeb908cae5057895362a64415927c882aab1f44d492a73d7e851553315630556889,
  0x24e1a6b
   ]) (by decide +kernel))
   (chk 9 4 2 2 6 18 (p512 [
  0x98b0a8309a6bdd7a4448e98292cc5e23f51954d4528b3722228abfce5214753164de23c4fd4c66f630c289e4de5cbdac79f272b1d35fa2ec9f13f9378d2d9f1f,
  0x9ba04ce52c832eccb1fb0d2752e05dee9f2a6586c6242bdc1662936489321a4c92e5ecb54f926cd314465496081ccce4b83999d83852134d4f926fd0fd4b93ec,
  0xdc84a8a869092e488d15fa41482a82c10b9c685caa773575fa66e134b12e6690935c33a9dfa172a295b053f643631533f54e32d2ef7166426f6a58fd15384a42,
  0xef2c19f6571424b53960ee6abe9d362d2c158449d45b0ad296be45cd05649f7112ae1ccb964a57419e9834ac53ef6c9d5cbb1053c4c1a7c84b4ce4bea736398b,
  0x69f4ac4f8be65dacb5ae78309f29cbcd342b53ecfb99cda714d4af1b53cb8cd0de14b7360d2ebd356a5aaeb1b3c1858219a55cc3795e99e9f30acf98f14584ca,
  0x68b0c754bc1dcc5cd798eab36b1611f2cfbcd5f5e0a5318835d9969707eae50d6499a930c9538c92f4cb29ee64358d307061e30d3ed9e7316196a7353a793910,
  0x2e53e3f1a19eb4c754152f0624af114554cf17c8cb5e8f167b145091d4e5095c99a5cd6ba48a0c1484c758a3e64b799582137ba6a96ac8a4a569729ca4a579fc,
  0x62a0c9d2d793535454acb3d4dfb572ba182cd2aef98694d2ae48be4629f2cd5ca8b2716392a9223b254e48ed274e21a9729d25c7878a1290d252524b63062d25,
  0x27df213ea0be59a222f9678cd62cb4c6a561930d2cecf192c5969594ae8afd162a298a66d41475697c99e4355366867953415764371a89b24b3d565a324cd314,
  0x4dd756698ac94ac326a70520ab3aa745086a8ac11ae93
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000002000080000800200000000000000000000000000, 0x802000007ff500002000000000000000000000) :=
  (br 171
   (br 101
    (chk 9 4 2 2 5 15 (p512 [
  0x90c55e9f23e53d46526b918a808c5426625d5052fe9b0d19a49a7412e7c9fa7715c6f49979585054b51925b315361a1dc574e90c19d925e8cd26cee5f82eff33,
  0x42588be41916f95fbdc86ad23f5011615ae1a80be45cda6aa4054db6848632f94044349d4bb34bf988aacf4809559e912f927a4d93d5853e5fcc6ce17660cf51,
  0x63dfa80d86561313e526b1090be59a8e936554a17ea7c5156149f26bf17680b261e49ea3305404c9bf53e5fe0eff47116224f943486af4b1499314d94d10d529,
  0x496bf706c5bf9612a6b151443df2939fabb406573d11d64898ac2bb315f2465fa1dd271f27eaec93c04bca63931927cacd3e404fd232f9579615f8f94048cbf4,
  0xb0124c609094064ea29fa96d56ce28b0d4744fa3a10d63050bd80b344d59282bf45f93e5990d2e45fbfd535d9218093143d01b7be4426a64b642306ce23af941,
  0x1878f91f2b4a62bb908c9da5fb83062993214e5f2242c93e52e484cd415554e50f98a4c5d8fd404bf1768ca4dfe504315265dcc501b7890be4fd0c93e50560a8,
  0x4ad3119abe95afd0c7273fc989f219ab19097a93de493893a7ece1febd3e59a496963044fc3e0b6f262b484e9733
    ]) (by decide +kernel))
    (br 103
     (chk 9 4 2 2 4 17 (p512 [
  0xe8f94fa732d1257cd550a25afd3dd015355a4d4f724b4d2664c69f2d1fa99c644ceea5fd547f0d202568f74643245958d5466a42b313ac57e8f93c52d486731d,
  0xb43fd197e925809257cda45c87cbf5febea8b55bf8b9242b7bf43e5017fc969e2fb0949511406573d2aac9a9a26c4ce9b5527b2d17d669fa99c644f91aa56087,
  0x88cb662f72aa554597ea723c66a3fe6333064aedfe202bba98732e55359896bf47fbe419b554297b010fd5f5554ea128097d7fe6ca6404f93f42ccc57e8f966c,
  0x1099a9fa80da41fe5329d7e4256125b6919afdc1931426eb55bf8c7a03351f3251f24a97f2d95d1c7e98b669365e492da456cb65652d2d3f47894b25a7878c94,
  0xd25a5ad2ad045a6ab17f9731114da79599289390bf440531aa8772129f8c955315fa2b42b6033549449bfcb0a32a6bf4ce33449906f126b093f47c89f529fb2d,
  0x1213c48ca42325591fec51feb59297a2fd211e2b19ab043259a9a8bb0f
     ]) (by decide +kernel))
     (br 152
      (chk 7 3 2 1 5 13 (p512 [
  0x12c52a4053d598ff1e3012c4cebd21e968bb29cb143e7a25a8ccf5f22e6022125326c649f38b44def111367b8f7192f11e27bb067258478bdd01192b0b064325,
  0x326cd1054a8d296858c15011f84dac44dc053aa99632a4a516199a6c80acde2c9080a67053c5924058aff05f4f9fe2024d976b1a7d4
      ]) (by decide +kernel))
      (br 158
       (chk 8 3 2 2 5 14 (p512 [
  0xf1ee5d962628c57f859dfd2ba992117d72671a14856d29a56cd18a937c94b555053fc43575a0ab333464a3c852ba68854d52d2de216fe80d9c404f9b0d56d2fd,
  0x57d2c290a6440592ad2023f4e90118af90cdb4ab5ff252021ef2d242a290f60b147bc35f242521a6c449a966828c12744ea144298a6092b2fac442a94629669,
  0x2b4c99f30d2aa84aa67cb3433562c505294c8994a797c89d54d928520a7ccb4848f252873338f94049d2cccd19d3ebd1f24
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 17 (p512 [
  0xf8c113f131832b648fd4af7119404aad352e41482c645fc0496886bc6aa296c2f920a17ef1869f280d358221a33d55591e27f972628c558c5f29d84aad35fb33,
  0xc2fa6c69d2b265115385f8be8b5898ca6a4a2da92d35693e6261827cb156195a7ca63344e8fa86b247e3e5452f427ca77c89f3c57b2b1e25c8b964c4c5d8862,
  0x5fd69536562d361908fd8eab62747182494c50f117d3e49af460a4ab6a8ab08ad5cac656b389b0bd95ae69e3c5252e42e6c2b6b2626434c52c47f0c512d4e58a,
  0x45d93643588ccbf9587ea429f12c6f1213f64a5c8908fd306567d2848659ac4426aaa5912c51056251d7897907ea113e53936432cd6214ac13f58a790a6ac5e2,
  0xf447b0c14860bd8087ebf2b56755bf8c9404fd3147ea222e4a727ca6f91f2889fa3e5593358a27d2726d62a506f2ecfa2c58ac117607c3f335920b9c8ad37928,
  0xd183250c55dcaca6bd082a3325bc878c14ff322bad5480a325f9fb6da69f21ff612df9b14dcd9fa7ccb4acb02b8905b68c113610d3e5399d4319101829750c13,
  0x2e60a4305a6ac42e4ff60a223fd11182669694ad162d8c190ac42ba7ca6f91f26087ea3a8294256bc4c53e44dae5623fc6f1f2934a8aabf525668b797f4d19b1,
  0x52b0961b38fd476fe3f5214769e496564951daada482a4e122ff10592a56cd4f9612b8c9090bfd5ab324eb3a2256c151d24a5abf6d231afd5e4a5c444ea1ac11,
  0x54c7fa4293a129f24aa0a3a4d5254f9fe1fb4f4971a3050f426f34d3
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 181
    (br 103
     (chk 8 5 3 3 5 13 (p512 [
  0x8f45b794e6e2276709d2b8b93383f2f4c127284a929ebfd8bbf935a3d5429c5ca74a65bc9719d3e56455559649a42caf56319155524a61731958742a6bc666fd,
  0x45669e2434bd274f11e2cd4fe24b1ade274f11f8ce5868a2dea2d2d635cac66a53c7da7cb3111cbb076315551d364f0b6c1a9659a8e3267b6f242b1a0257480a,
  0x9978883106bf2cc9d43420d6960a1a4cbc64f250b93c5f6c594b629662c49cac6a5b24868ff9ca4226cff2953a5319ca39f2f1928c119a5319cc5adeb490d609,
  0xcd5e31112b80a425688cccd112b499c9c3de4e3c6663f868a6cccb51ee515335a582f128a869e3019ace429aff80a964e9ee868c527229ab1a29f2b4b0490a96,
  0x1018c89d4de7acd078b34c558cd493a664cde2516021e262ae6b11fc342e50d3e64e90a121094f9497b
     ]) (by decide +kernel))
     (br 123
      (chk 8 3 2 1 5 14 (p512 [
  0x32decb31678c854ba7a5c53562334fd8e93d4ac959339ea1a8ebf5f227a7dbf505908f94364a0cb92a7a93be48727c3f24b05889111365dc9417cbf588fde2a5,
  0x394c5f97614e5b2ec569424f6229ce25923f17226cc5435f26084357af95f860b26b143b2c65ae652ca5b24cb20a7ca9b39b386495a5a66b132278bb78f13265,
  0x5a3e57117b6f2df4f4d88ef108687d4e2b8433f8b7a9c5d94eb13187de4c868fa4315a448c52e7677c95c3e535476264752743f2f6f4f87e91320b2549d836f4,
  0xc12f95a88a7ca72f46285d93649bf5f260ae4609
      ]) (by decide +kernel))
      (br 153
       (chk 9 4 2 2 5 15 (p512 [
  0x52bd5ca1acd988426c34b4f487a32b0a638b06f35caf5cd1c5c68ac6a72bcb164f521b087ea1e934349f5169b7f13daaa728284fd1464d2d057e94b90d9df2cb,
  0xf13e4cebd9cb0451486bf57a02c976493d4047e843a5a1e113492df3d82ac421b5580a12be9094e696bda68cd04f55582b269ab0dfed22d28e955476024bb241,
  0xb11495561a909052e67a4853d33be69a4250510f8684dc14ff21290a0253668ce6294d78ac487a921a5054d8f1556c233be4a2a0a4a95a8784d6c29b464ad788,
  0x8fab164a0a11b892c57a16240973194844fcf4908539769f3b886c65492757a5be7a537c86721a6b8cebd0fc2192e10c974c4d2428ce4c53d82843536f13f57a,
  0x6bd17a9910a17a4295cde579fea50be4ba7ca6172c93147cd250118a82cf427b975fdae4f49edfe1a2def9474b16294c086c9589fe3fa6bf413e4325c4d6128c,
  0xb1149828f12122f5e2531636fa6a5ca491362a325e9492f51978845a9caf292b3a6d7259cd73167a26c9d2bc3792c2bcc6378b618c5b2ed0ab104bac4b93789
       ]) (by decide +kernel))
       (br 183
        (chk 8 4 2 2 5 14 (p512 [
  0x969f058790943d4f5a492b366eba83f64b6153539425355e6974709ad3569649fe18b377c88ca0325a2901192a3cd4f95155d84a628e83e5666bda57d65e4f3d,
  0xd20a161a2c9c8ccd531588c529acd414875e9f2cb28a56464bc64a17afd5366a7cd2c26b45b0a92a7ac63f42cd053eec345d789cbf5091e2a4cd53149ed253c6,
  0x3753d4924e87c156224f2533ea6bf59a0eec112753ab492e26b2c9262444b0d664ef90f13fd3e306aca6cb31fe9f4384deba9ca7c5990d2bcb64d5254da1ca6b,
  0x3c6d28ca4f051
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x6969aecac9a880cd62292d541dcaf21e9a556ba2963a0ee5790eb1668cd2fc829925eace02cba39011f21f2c915ec261569415ff250cd2c612242c17cd367b27,
  0xae53ac5823144e5762d345538cd33b04997c9553c4b91fe49b2d7a1f2b147573296b98ae95a66a0b915cdfe3e4c13ec90a8ac5405e3252225f85fd8369172b5a,
  0x37a3d8c3e526c1865c145f50da6b244d976bd21931304f92fb694869e3f4b4a8b4d9b95d1f27ea023f6c6aea43370cd7eaea90a0b45a3c3c29e0a29d925a4668,
  0xe42535939ad1de34b0fe49a228e9f22b4f1166fd4472e2b3393e4889165397e1f3fefe20aff3ec46642f112117613bc64b4b0a65f95e15e3264325425664244f,
  0xb7cbf4404bb64dfa59a720bd9b976b1a687eb14bb7cc268e3045790a5da0a7fac43066abd1fa1827eb14339f65995e5db2437c164a314b32fc4954dcb966bb12,
  0x980892a9ac915e9289d5a93966be4b09ff051115ea72284fb314278ff16486c9b045a6425a4cd8ca95621015166a8cb24bdc48219fc286429299c3fcbb3153ec,
  0xa7f2427fa6abb1674de42c522282a9dfa43537848c11457fa6e4dd66a6ac466b12a79ae19b979b9254d57afd0c11827f6487ea9b355ec247f9454953db3a6ef,
  0x11404275356729a88c2521a2967062be4fd9bc852b1f2b3a22a69ff09ae8cd3f4f92d3459c94510c2193c2b90e25abc27cfe5f95e3f78d1c4dee26499a14f3b9,
  0x14d64a6e78a13312ba27c4faeca715d62213395eb045d926274b9609054ca6ef91695568a3f521b3a9e3f47e95542567b0d1492ae35d9bcf41fa9fa68fd9b9
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 103
     (chk 9 5 2 2 5 15 (p512 [
  0x56722fa9ad5549232a4d1c31479526c36f0b184a42a4d8dfa534a3886d855551f42a4a9afd788a2ae4555fe9519aa71fec50b986a72a68b93e98ac17cccca77f,
  0x84a6b4580dbc909fa8497e6693926a4cbc4b9a4692bf47fc856228a90bf63a7c8b3bfc4bb35091f62ecb37fa42b1078b34e61cd2e9f12e264b339c763f6309ad,
  0x9ca8b010e6304fd7889b7fd1c434f1aca8e5c56d09f686b367a295990c7c3ed9262575565e27c884c6523a29592b65a465254247c99b2d9e93552561213591fa,
  0x4ff7e96c2b4c19ca9a92b341fb4578a5478c84a29fa8499fb98a7909112b56701b18b3962464971dbf4305771317a6294e204c529d8256a0e663f5215146290d,
  0x2cd3f65a3349521359092b34b97ea1345809091fa66cb5019e85d9170924258a2289bf4b0be451f12669f2808792b4935c92120ce74517696d4c45926ffbd842,
  0x19ea4a969764f93d18b1149532142bb25a5b3ed0af912a5c8cd314954f9114b92d24acd475324444f9265b42bc478853d9d59315fa7c8b3ac2acc6523a29591f,
  0x3fcb947d391f63ed92668b31b866ce5113c895916b919a81cb91149456b35770111
     ]) (by decide +kernel))
     (br 191
      (br 153
       (chk 9 4 2 2 5 16 (p512 [
  0x34b12933d7ca46fd1fa6497d5bd0d5160a435f339b38439525dae48ca5b6f17a82c9e8e275011f27ea4cbf1396698a5344eb0592294a10a17eb15017ca5ea6cb,
  0x34fd29ab09ae1fc677eaf4a909d7ea9c4d6ceb0a0a33505a68524525f257b38a76ba1c609e27fa7dfa9b2194c9e8babf42834d7e97a7ccf6c22d2c921af92aa4,
  0x56a921e26f21d4902c4c5aab24a52ab497cd16cefd4b961247470f1919675352e1f36703e9a9f2bed556160ce45d955535479185843ea6df3675352efdd79555,
  0x15cff4d97e324f9334b917ef12a545292b0ad36f0ff48d4d6698a0def12ab096494d4257a056d8dfeb111f1a61a26dfe4e905585e2c9082de5e254af58339136,
  0x22cefd20a4ab05e23f5057f9bc5e9422848580a1d36970ee43a3e18c5b415623f54a485013c4829f278ce4516aa78a9a7f88b52bf53e3c478a7c7e88fbc53f6f,
  0xd3054e294c53c4414fd3c4b94d8c64194ec1219615bca3aaab3a6e47af2ce5e8ff459393f57648490a2c76295393047d1fe8b0ed062d34d0c5aad9e260f97e98,
  0x3f4529fe9f192608575bd67789fe9b0ff9193d7c8bd2d4f93153e26c815381fab14387eff2e51f0ee20258bc53631a7c5ca9d82431ae0c180a1cd74d8f
       ]) (by decide +kernel))
       (br 101
        (chk 8 5 3 3 5 13 (p512 [
  0x5336de5cd2617686c242ec938098b619e8a6a7ab12ed1d2aa9cb348e99a2f4cd43c04bfa3c9c464cd4053928262a73094f9ae4856f4e509119a9e4c9ccc6f71f,
  0x3e3b8fd62cb68f6f2c28492e8796154cbf5171a426de0c97eac22f58b2d48496982b4ac2b7d167a5bc6f2de6bd9ca6ade7ea8a4b498dbeb393a3dec5845661ac,
  0x4053927b0d62d450fd334ff3e5059ca8a3f47eac220ac93358b2d0f98299a629611fac591d15359e94f5151905719d
        ]) (by decide +kernel))
        (br 41
         (chk 9 5 3 3 5 16 (p512 [
  0x87ea6cfb2ed7a304972b5922debb3ecc6b119a35e7206725e8b234c5e22c6423c5932565f5769784a7c48cce419661223064278aed2eff04eacdfa78c76c71f,
  0xf4631fb4dac94d3c6ce2c549145525fb670648c7237ea6284d66724853926d73098a5d8291d9c338bb4b8f1aa9930e72356a7c59e8aa3bfef629c972f52328a9,
  0xc99453f646c5b78a298afd4846bbc4538f105d3e29d0e26cbb3c90cb7a62a28fd3c44fdbeb39310e3c94dc998affbdd1c319febc95220ababf4f18ca822e28cb,
  0xbe45997ef1529235a5091367dbf484936495fb451666b9f7270f1476d24d9fa5ec044e90e319093f582a70c12659278892a229f5e95a10cd7525fabb25aa292d,
  0x49d21eb19bc9f1412c6c690a1c95a6a8ed149ca1e4a8b7a6c9743878dbd3ebd7ec041769d2e5927f9017885393ec956961155a2a42b31e2a2c8d8a2ed9b47488,
  0x90ae6293d93a1a4361ef92de4d6121fd0978af58243d0918a7cce53d1f2649216297b2521f114c9273c44b93e3bbfd1118a1dd113fb249c8ff5dad2bd568b948,
  0x7be4b943496858642c5435f31125a5152d7c99a90c941052295ac9969fe9088898a426c2a4dbe8afd0bf6297a14d90a4ea2c151121a35cee4250a4362249e4ac,
  0xb
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 15 (p512 [
  0x4d3531326f978843acc931fa56bc47dae57a4b42d97631a263b8932ec869f7f89e923450b13e53d908ff48b04608c178ab45163e969212ab0147cffbdbf52ec5,
  0x62f111d9c9057e8c9318788f148acc974fc242c4f164c8425df65dbfec71f202505557c9011927cbf52da99013e47ca143e59258843b24f959bf4c15c8599016,
  0x2cf4d7e9e291a829f60839a7c935e853561b3909acb2429ab0d9d594f926bd9c9011fe58555a2c8c7ea7298c244c6b321bd84f94e444c14056745027d6323a2a,
  0xa932b65b4726a4d5fb01b7856b3473106ff16695982b99383e926419dc7f2cc264fd4fc05e21f28297a4d95ab3162486728897a97b1aec2465c9267fb25fa788,
  0x8fd2e695c04446027e92cfb4ba4c18266cb6a658525b38cfa8a9b59d2b808b6a4a49511acaab450f932536ff28a7fe4e8e0812e5925e99b2d28a3e5357e8ff1f,
  0x75ec049698225b6f7e92d1824ad4e66a02fd20325a28fd4952da990149dff3d2729399a21f0151d362c5014f89f29cf11429e9ae80bf4862645cb343ed5a9fc9,
  0x69213051124659a239717260925445927fac55a0deb93c46163a9ad1427cfea3a1dfa43d631bcff1e23c64e7ea7c3c4fe214f1224814393eb31fab1a4ec1aaa9,
  0xfd0b322d3ef12e462cb34f89b7ea13452aa555fe2b4a75cdec27cb37c9fe2cca72dc9cb68a6b244abc60a8e8b93c45899345163256
         ]) (by decide +kernel))
        )
       )
      )
      (br 101
       (br 153
        (chk 8 3 2 2 6 14 (p512 [
  0xf56248e02fd2c27ea76ce09d2253dc0ababa8c942486a4280be6c23e4c19cd9c3e4aec1e3c2e4af7e955b3d1c5269a4652d7c860bf449b14be22c9b91dbf2e87,
  0x9862b25795349c92dae864976fd5e539b3c353ef904b7eaf65344f25d6d0b9b0c8c8ccb5274c6de28f7b1197edbf1e434305927cc043e6c24dce4a4a7a0d86f4,
  0xcd0b17ea0a66af61a2b4c50cd93af4243396497b051925ea3a3abf53a9f28e26c7ea7297b384da5ea63158f51c17edea9e2c1624317edea3b5c326de586ce974,
  0xbd8436738f2727eb26ce9710112f393f57a4c52112f39153a6c0454d2e6bbf5924152140466a029eac33162a4c66aa648d694054d203536485690f4b60a7eb24,
  0xc90ee3a912336462fa6cbf169
        ]) (by decide +kernel))
        (br 143
         (chk 7 4 3 2 4 15 (p512 [
  0xb60d971fa64a0466abc5c50132539a6b2619260bf53d4168a305236f1931fb3759ccf7b4f90121a49dbc1bcb95d98a49b252e41663093064e4c9b38a0b2526f7,
  0xfe9b99d3e54c64a7d2e139445026758d2cac89fa2911407277b17960892c14fd1fe888b129511579fa4bd36ce20ca2b269ba7c9728f31bdc84534733196226f8,
  0x404324cd91a33391533786154d315
         ]) (by decide +kernel))
         (br 123
          (chk 7 4 3 2 6 13 (p512 [
  0x1afd7ca94de972724a8a51167d284254a582cc47ca630d648f92c47ea45016696f53c8d0f99e93195a9443522909faa14b8cd256a51f24e61a3eaf4bdc153687,
  0x8a4c86a6217cde9b2124150d09549af4cd7cafc25656913054d495d15710ee5495b0d6498d4753d4acfb5e83caa462ab49591a8e95248b2417290bf5924c5212,
  0x1bc8b1f62a4b17c94f51cb19
          ]) (by decide +kernel))
          (chk 9 4 3 2 4 16 (p512 [
  0x158b2d1768ca02628ff2b98b3b95953c7ca47679c8c53265aaf10148cc513962a9280abc931cdfa87b79591618299b6928a92a7a1423395e4facd2380dbe4f47,
  0xe10e4fbe42c5fa82a955f45bd898be46313d4de8a4ea7c2b8ee62a025d9490a15895c7735c4dc04864dc629dcd7c98571de46fd0cd32526114ee6b95a11ad6c,
  0x4587844a4c5547d4c57680a6e2d280d3c62cdd59c9a7c4984e8707ebe5111fac59bc3c7c8771cdfe5c8532c50eaf1262853d4048ea0b214b496a0a80e4d3e09d,
  0xc05369689eb34c53243f6e611486c9bfc62843306c57ecdd3e1769f3b8c8aba66cf5194942c59a62c0492c1482cb55e0fd446d2aecdc6299280880a7c931bdfb,
  0x24c6c30917662a024b6c292d14b099348e02629014359b271268c82ba7c876099a5c567a28c91af25335355d8b121e02444f90af234258afdb7cf4529928287f,
  0x624296be47cb3490c045da0a64bf47ca0290d147c909585013f6424064a4866b4bb390124acd109406d29324b73938889f305334ac935a6aeb0f2963e53188a0,
  0x6545536427e864c852e5050d5161e2f64e9322255597062b5d017c97b8fa58969537ea9b4f43d2b5d8a6aea88dcc62ae2a29254849bbf69e19c972134fc7ded2,
  0x908ad25cbf93921bdde490a6383b3aec6b898b353e13eb124abb1454153ec520a91ab227d7acd9394518b39586120eeb12f4cd7e90909a62af4f943dbc448795,
  0x495093f484af484a437b43ca4a6a10c4ea7cff1fa92d2e9e87a4e1732149c
          ]) (by decide +kernel))
         )
        )
       )
       (chk 8 3 2 2 4 13 (p512 [
  0xf22c4d13e7923e7bb371312f1d09f25cc56484fc444d0b645a148fa5c4ba4e0a25e3ab10fe304c57f8c5648fb8f8bb3249f7ba942d976498c196a9a8eaf55af1,
  0x6e3e35c66ac4c90b14a942b31014a94f31495588a13ddf22849552a7c515424aaf48fa5d82163251628d23247cf792b34599422e622bd29a929257ca3aa54c91,
  0x391ae50cb582182b922deef9172a2945588b954d319e9ee3363e162b93142dab42deacb167af9888c116acd3e545122f747e723345ece603092564592622dee1,
  0x9ef111fe589832526a3fe4b27649372225c8c5939ef812ed7b0129687a5a24f2513792b14cd4c862a7b25226b1d34668b99e92ba3c9c4097288c3ca294793a1f,
  0x5cc45391262dab458856d1d3d7fa7d1d11d7d9768fd4c49d3e57c945891f3dc8c98b3960862d1e4acd0ff2e60a102a697305669373fc62
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000002080000000800280000000000000000000000000, 0x800007ff500002000000000000000000000) :=
  (br 155
   (chk 8 4 2 2 4 17 (p512 [
  0xad5c94c86571124225f5e30bafc1ae616626c4186d6763c248ead6f63d4fd426971f14f42567ab94b8f92195c648e83faaf9764c84c451d7e8c55951f789f31b,
  0x910928b8548484a4aad30a548a54257a628969f0fd3ed8a928fb4957a7ac7427d8aa29ea514fb3d63a5cd6bb1b24b0a92a2949a5952b57baaa564acac256df27,
  0x49a3cada7a4f6c6f332e3f5214b726fb8e879a3acd192ad24a4954917a609168f3ed9aa517e7991d7cad479a5258d217c9e2c5125484b57cd1456e4294bd6570,
  0x15b1d24b2916ab1af2a7a4ab3ae6f323afb1e626dee55c5a98af7908f53ec64eaef394826d4258ab4f93c4fd18a5a94a494b5
   ]) (by decide +kernel))
   (br 123
    (chk 8 4 2 2 5 17 (p512 [
  0xc93339cb87aa535f3ee622d4fb1f7591175718a425ea3d56b49136b09eb31ad87b5152d1f6c10f15da5a4b5928eae4a2a3aabac658d2d4bb1429592b1ab67b11,
  0xc9474f5a490d324f54b454a5abec759bb0945b1ab39f0c2ac87a9fa649778d4e692b68bb476c35fb988696af93f45aa127db243d4f192945a4c747d98d92e6cb,
  0x93568989facd3c6ca4f50d3f52a4268a4352b4c42ee1a8ebf4f1529033f421aa4d85925ca42ad142a590978af5ea212bb4348eaf4acb064b290fdaf8b4e0d9b0,
  0xa3f0262a845cac419b314f49ec25254cbc45aa5686bd4a2a92fd16a6292531582515fa4966217664dcd2b2b75725aa5e5d1e23a60c945dbf61af92625e93d609,
  0x294495494797224a30
    ]) (by decide +kernel))
    (br 147
     (chk 7 3 2 2 5 13 (p512 [
  0xcdcd8252e42f525a9487b56866c3486be51d0f99eda51984d6c4b61a21519585ea2665284a4b1108dc3519849094c8c140cb1aab675267a23cf9305114ce4af1,
  0x32eb39736146c9e96290c75332ae86ca4869734a52d435199ea66f924a32eb99f294c245396a84c36c24f47
     ]) (by decide +kernel))
     (chk 9 3 2 2 6 17 (p512 [
  0x3b55ae94b92bf63e15f84afe8309b94c4d1f12d5a612436364262644e32f99981431d30521465113d6572959533129476122c64a21b092e7251b89999c7de2c7,
  0xaa8ccac929f28dc4e5214eb1894cb55f868a78cbcd13ad8a5435194e490a26f55562212e576b31114bb1c851d03d573bdce497af8a4966b9d7d671924c97258a,
  0xa3b3d24284a7af54b9213e50353c4657571613048784a425754b525392425890e837e919484aaa32f54363a4252d59c8ca969fdcc314a7a7ad684c6c90907032,
  0xa4dc651d46de6a7a79092e4324949fe1219729b24933d976970aea7ad9254f498a42f528a2e49ea64ad8e847a4cbf1f25a4f994a9e4a5963309125475e27a878,
  0xe361eb314f44f57986a3393798f11fa7890daaaf69cca41ea9ec2632aabcd33b397b13e3fbcc819268311d8d9ea7cacc4a6f68486781a5c5adfa84969818b29f,
  0x25247aa273955478af73d0fd3c47e9e2b17dad75b47c788f116e3f6388d9c4c888bf54b53a122bf1d48511111427273d4c50625331155949f36b2aa5552db2e0,
  0x5f9fc8466c0de63d48cbcc8991697119799455a672a71257a9e67e8fb3d5094b9393d4f35554f0311979ccc272fb2ecf386a333f9492127e6095542652fb47de,
  0xfd1e6f594d2c15dbea52fb7ed6c9c8fd64ab260c997d93f3ed53ada7a4e460a625d9194ba7f0d266534ada9eaccce33090f51eb495347c9593d52f5f5a6f6b19,
  0x1532529ca23552524a513435310c96162355465fa3f51d7cc6c928fb4ad251fb7394b073f2c28d8b5a72
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000002000000000800280000000000000000000000000, 0x800800007ff500002000000000000000000000) :=
  (br 141
   (br 155
    (chk 8 4 2 1 5 14 (p512 [
  0xa2d557405654859a0fd78a036f91862ac4555624f95578c2480ad6224249a926f1444c51554954f80a9290a2255442d3d2578b263b3d18d7eaf257ca293de71f,
  0xf64752d2cd8a3155a998094b1217995d919838ea652523a8ca424c8faa51214c92192b35fa49cb912d7c9728e8d4cd19a90962fd5ad94968b92d5652c5925e98,
  0x8ea5a92b354b566ab4f16facaba58a42a58a9304952af450b34f8b6499f496891b353f1910eb11aad4262bf335594864a564cd0f9939838e92366c949691daba,
  0x55d0d315f28e89b06d5f55d1d498cd5347f91c94476aa92884a5abddccb36291d2a5214b4c9568315625c95a697ea641373121266a1c47928a916c96a3b73628,
  0x18aaaac4bd28aaa99a49c744d9695e992
    ]) (by decide +kernel))
    (br 147
     (chk 8 3 2 1 5 19 (p512 [
  0x2a1b01928929fe4cd9529b5bc4474aae856f8098a23a80da5e22d61a19a78a144255db78c2ae286b34f1b5acc52c91809e373cbcf429c7fc960288a1a495e31f,
  0xcd4b5548ca4a3159a444f95fdce5a12348b14a2b2296a46cd322646aa91ac63b012922324a88559a3acd4b60284ca486a3247602949554e486be466c74649626,
  0x6ab7ac2495fe8696f8c85fc654bcb925293694650dc5be49c8c9183566baa9b158bb499a2ed6b3e4b3a59095a466bfeaa48e1a1ff19192668f3acc950da296f2,
  0x14b3fd574351d2
     ]) (by decide +kernel))
     (br 120
      (chk 7 4 2 2 5 12 (p512 [
  0xea6d2e0665fa5d762650927c4856f4b93e0ef17337c89894292b345dbf4c59489f2423cafa2667a971de3b4f29e4c8cd4853d8e929495f223c7b216124f622b3,
  0x897b591923b0d3fe6623b614648e9a61219abb27d1d1761d99e4b8b11e4f5255ad322fe122c475111588dcbb25d3610c5b0ec9b24a848ce6f0cf6bc5e5c14c7,
  0x10d27ac95f4a512eff23a9ea6b091f27fc9484a4a2d3094963a88a6c26e62b
      ]) (by decide +kernel))
      (br 171
       (chk 9 5 3 3 6 16 (p512 [
  0x2d9af91f31d868b114d3e6f63e6bb5514e4dd2c5886d4cd1d6494b5559a5a4537c929645553354b629a44b8c55e86e125b434c25031f27fa524db1c1da9d674f,
  0x9b3d7f9251264bb165227c932626698a7709b969fa97066c9652a78087ea029727ca74944652998a4a80e2df233521192cfafa9ec0480c0e3a4c52d31c96aaa6,
  0x225662b4cd4da22a78093110d66972b48b18cbe4539315d93f2b44a9e719c5866d552d4dbf6665e4c52cd551337ea03311097eda67b7f13398a5a48490ccd4b2,
  0xcc56919b558484965ab4aaaf9bc92109392be63223c88a3a9f12566a6c889fe19a8f27ca624af94456667242989fe9713186a4aaaa7e4fc46192ac96ca6484f9,
  0xa9b2638b202799674b101ae94d4a4f934d54405fa66c661243490c64aeb432d2aa4759a4b886d554e9b342888f68e96f0ed4eb39ee5c17eff7ca1a6692517a66,
  0x55a893176531fa9b176404a67c99c4db1e4a5957510198a4b5f52c5c94a2fcf91d91d44437bf4b6530cd4451d809f2b32a64759a52d297ea6d4e4c48d16c8f19,
  0x96a79485d992fd127017f8ff7cc94bca1298a6a948aa866554f34b8cefd42666404b2ca4f992c64252fd4b4c9336625b555b5955585191dc9323aaaa067ea336,
  0x7b5f9371d0bb4cdfa64a025d47eda55f8e909404999f284d859b3116f4752153931b28b0be511406ab0d18a4c4ad5d59a314cd342ad2128e9dc568b1596
       ]) (by decide +kernel))
       (chk 8 4 2 2 5 14 (p512 [
  0x33165229321243298e889ab3695754b4b4a7925b4935496973f0b3a59375f1827e93962c8492913566aa8ca5a5550d44e7e486bf3317a79a7e4b5228eca5f2c7,
  0x8a59bf48ec851394d3c8994226ed6888b55158319a9cd9529aa94f8cbe4af923304f33164252cc18c847acc9b29c0da2253ab63e232928b14863e21d1ea7b24f,
  0x428ea2688ca4948cd3048e9fac1a9690b2602325834454b226a591daabf6bb3f12148d197e94b05cd954d5bdfb2324262e7eb7c76023f4f32d74d3251d9e8cd1,
  0x23a91bf432421669e6918b2d264213765a594b88c045ac628b1a2c9602404c97ea
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 171
    (br 147
     (chk 9 4 2 2 5 18 (p512 [
  0xf652c10934dcff62972f30f5458f75b24a3ccff66ab6123e42d4ad8099a78c94f38c903334f12a478a327ca0299202ad0f984a02f38e92d66d0120264ca61b3d,
  0xc89bbccad494ba9e279c747cc659a3e4c54764231cf14de2218ea717c4f88131d4e404be8b20c7caed621e311494316223f5fcacb39e223d03053cb91e11e832,
  0x1f5830118292897405654a6d6f556866acc668b6888334453e27d7e37212435164262225a5ca61ecc719b672d64998f8b1ea1ec2e5310933466d9e029f79cdc7,
  0x31c9287e4797f1112a336b65fb04362425fbd50d11225c573db044f99a63c96d6305111114f8fc4796c4b08ec04ff599254262246489609ec6e56c8e8c98892e,
  0x9353fc7a8b59696278c35210f6588a72d5337c90d94c65828e9611164f8911b92f010f18695d8eac52188d6c6298e1ec9497f0d46582314f525d2931e2223cc5,
  0xc2c5fe425112221bafde24744457ef532499a52cd8c8b3a5460a4a8ca3acd11192a6a8eac42c5829aa3a47622bf80880a53915357559e1b550977aa02b490d94,
  0x3286c05fe19319949e617f254b47943458ca623672668482cd09b2a5299bd6ce66cf944429aff8ca3a950a5789f2b12068c8b0da5758eb364a4449ca231986e2,
  0x5a23e3227de2532224e5115a9753d612424f986b2aae87fe0c50a964794b933e4669fe577427c94e4b6119b8ca1218f0923d0d928cd304ad08fb488f334c12b6,
  0x31c5fa1290be51d4445f94af11
     ]) (by decide +kernel))
     (br 149
      (chk 8 3 2 2 4 16 (p512 [
  0xfeca3c563039485f99b2d7cc647a8f53c68e67d8a9492918aacc2419935adbe501588f53e50315578a02b11829bc852d9e84baf48ebc43f4043c61252b157f11,
  0x1e11a7715d363054e17a9aa84c9252a9a6eaae4c23d43a18e9e2cd1e27ca52458a15398eb10f12847d2d9162d7291fafe1290c94ba84c59facbd4b12fde63042,
  0x4a5eb693c431e5a3d6622d3294dd2d2527ca853160c246287725cf94c5352959a485eb1d1457ba7a334f511ef11eac9819f21424daf4a91f2b51eaad1
      ]) (by decide +kernel))
      (br 155
       (chk 7 4 2 2 4 12 (p512 [
  0x64c91e88901594cdaa8bfb18b12fd655683da0c3c47b58a7a9b23c45a4cef2519a0d5530b35f99a3356220cef25446023d47ed94b17989928a7a932972cd9319,
  0xb519ab3992609f27e8fd3cd162127eac623291923ccfd588f9314fdc49013cc64c24b58687cc2458ad6232113
       ]) (by decide +kernel))
       (br 153
        (chk 6 3 1 1 3 12 (p512 [
  0x1617ca9e66ca92fc931a14daf6523c4a963c952112596abf0d0f948529968f53e6be3355b16263c954b18a5c8c7a795a4dc844359abf24abfab73d84bfd19
        ]) (by decide +kernel))
        (br 127
         (chk 9 5 3 3 5 16 (p512 [
  0x390859be47899290ac4b3a627ca5aadd7490a1a98acf6b2d622222f112a58b24b5252cd8c9650cd2feca2a5f2a9c24789f264c645e98b111e2b398a59ac64b3d,
  0xeebf948bf2b45f9367731c4d9652d6aab117e59b16484f158c445f99a909834858b3398f19a3c9464d2d84a064b5fa2132d3d50321286a4cbfa9a32662adacef,
  0xbb10693339092f43da4c8f106bf2125f8762999c4d89d3149b7e8fd56b1c26d624792a2fd7a788b12548f64c66ca4648c83686867b3ac48496686b3441856a0c,
  0x56517ab14b936c13ce6a2ca94bf436906639e63e96b2d25a94d561a4d47ec84f1818b29631909b96896b25fb210cd8c90190cd6134f1262c536478a620ca9a22,
  0x319cb880c842db3446663830b5908975561abfc589097e888f6f53f4aaa1ac7b3dac2faa6a64c97a921ba92d2aafd7c8f33f47ea0cf1b29314a5623d4968f92f,
  0xb98ec9534799fb312635b9094519266cb5394c53519af18c92d88c2490ade3d459662a2a531926355cf878bd57e0ce29c870657cafaaa3d57f292723f55598a5,
  0x3e5111f288c8490c0c163314862255494acf2d25ab586d74c5ab64d85fa6d8b1635b4b98e12d4
         ]) (by decide +kernel))
         (chk 8 5 2 2 5 14 (p512 [
  0x124a9cc74889fa49519b3b1c88d1d6619b254452127239d9c399671902b6128ca1b25669eb551fa2b99a499923cd0d469114850d1fb19588486d38b8ea2d4f29,
  0x945d9e647a2ece1fa88cc488a1aaaa2c86965476ab092222657622d2e444f319a86d9d076b132589061bd261dc97164e492a43650ad92a7a49597c990946662b,
  0xbf46498969bae2de651c5c9e2f79cc74789fa23301119809e2b35c91951c92bc54a14b2584c444b9ee2339fb591612cd0dac8b5f9213dc435555689758c245da,
  0x31434b2a1b8b0c951dea808bb3f4a2c0717191194f491669e228a8c99286c055a40458bc4c94c864ad5ea16634e0d9f20c7898a4059a90d95477e9014844c962,
  0x18f
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 142
     (chk 9 5 3 2 5 19 (p512 [
  0x3d60d92464ad50923014e4f166c947a92e16a8b508b5425723d5092ed5b11479254f49e93d9f1293e73e279554067a58aea88dcc13d9a628cd35e4fb9d8de727,
  0x3cfd3ce5a3f42a972f35ee433703264a5ca64ad4a4b6172a2c452945878c44aaa8ec1b025567f253d848bdc80852b14f57b992788b3314998da5aa845e9635bd,
  0x7d2b4b1a66c75147ea229594cf390a9c4948f4adee5bcf74447bbf413e7af3b182c5f33d2fc7d93d4454d47bc447d1966bf4669e2928fd496c695af691bde8a2,
  0xc713f90bcc3f68e4e53318d81a9eb7e5d725d58e51d094aca640d3931de65d41649f2dc4c669eb034f42b4fd66c247da464250392a7240e7b971317eb1d1e3f5,
  0xd063991148d7f4592649486a22f53e4fd19216c6f4cdea86955464fb7c87bbe4f54dc4d1e28e81a3c7e8fd8f80f2452e45ac4f62b458dfa88dfc7e9ea999ee42,
  0xe425193c480c8d2b40c9295b40eeac19dcad8b93353681a6695bdc8f8f758c789f311a2cf44e5eaadae67d8b927f1127e7b8ce9118b317e8f581c4d1f470b63e,
  0x2594c4c92a1233c7cf61f71127c93111a29faa7dec91a27330ad3f57278a276f17e47cf140cf63c47d2e4a644d7b2267bc59234fd033984f94d0320713b79def,
  0x11324968a6f5434f98988b28b25202b591889bf481a4711246889f2629e3251fb339fa3c8f83d52d3e6ba84c457292842a4b1178892ab652444832de1dd72a29,
  0x44c89d7d4f272888f13eaec495e294a2ccba9e418f5265292b4fd899ec7887aa7d97459
     ]) (by decide +kernel))
     (br 61
      (br 143
       (chk 7 4 2 1 4 12 (p512 [
  0xf889fe425114cdea1fa78a5d279e9273d480a1ab3bfd2a4454789a3c2c5e213ef5bd87accdff7f02c49719999f61eb333ee423ed7ba3a6e4844faab254ce4ef3,
  0x4f31c4f4ce6392f5f1fa589727ae0c9b98e19cff4dcc784decae925639f73f222a6a7a4464b2709
       ]) (by decide +kernel))
       (br 147
        (chk 8 4 2 2 4 14 (p512 [
  0x93346e4f49f3347612f013d4b108e9f1266f4cd0609f88a134b3347f95520c5c9165491f654a61288d9c66a66a6aeb6fc587aae4470dc2b59a9723288a7ca6f3,
  0xf34d2068ccf5fe10946592a6c943d53e58a1a3d4c580c46aa435893d65228b2556c92da464a9a88c6494a223fd1131ecf559cdac62a1266892a1223a45450d8f,
  0x392b6ff2ab0d464b3ca6668f21218e7891f094364a425692e28ca1b5b05ed855d92d1c304a99293301889451ea868536094551d8a2cacb95ac966c9449537435,
  0xdd5554e6e5956f20d11c5c94324405927cbfc7cc35034d64a2ccbd2b4c10ff92a4529166c78485ebc4a5bd45650e7b8c53d612f91e2465228695a7aa7e22495,
  0x272c15bd294441eb715562337119a3adf8b053b7a96a996f
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0xdb364a444f72232918a7c9825c99b93109b7bce5a2e279c2488bde420fd59b24ad28f93212a69fcb5a5c0fb6b279117a8fd44521222833cd2e0ec4f5fd2dff37,
  0xfa84925425eab30c57e8b38487ba4260ab49d7aa0e062c4f1484f51ee969ea909e30d0b97cc6666c713d4d6962527c8fd2b6967b9e2136b16096f21cf762c244,
  0x929fb290c517a62c94fb4a52d89c451ef72d6968b318a56ca44a95a88c6424b6b7ed9d62494fb1eb0d56d4f466424c4f51e67dc64c5a58479e2b92220ce56ca5,
  0x1772521311818ad4442653a86886be64a3e4f52229721e523e529253475fc4ca29e2868c5c94fd4365333b58304c589a0286c947aa02435821273319a7cc4d0d,
  0x84f19c8719a21cbfbabfc2ee4aa4c84242c17c833be4bfb5a524fc7f3fd1f130b97e9e28499a11e2cbf52989c6667470f992a5a7a8f53e61a21af9316f59495f,
  0x19764f9dc4fa1e0621ccd272315693346299b4b7cc253f40c3e6528cad23f85acb3b0a7a62e4e42306064967ef509e1b9318888f5d93e64c8f0fe9f438cefd89,
  0xd488a4266a0d7b2b624acd41aec7d90656909bda4cce2f690c456f33490af6198b6bf25a9b4384293c849e658a1c628ce932edfa2c5092dec9ca45dbfcf32224,
  0xc13cb7c4e1290a7e7d899999290f54067e3f860bf5364857eff4ced64351913645bfde6334c1444265ea66bfcf3818b340d1e870bf6694b7a8f524ccd9f86e3,
  0x1824359af31fa88a5244484a23292bb16446fe46484ca494c451f132267d93d4062279c
        ]) (by decide +kernel))
       )
      )
      (br 191
       (chk 9 4 2 2 5 20 (p512 [
  0xd3fd8f1f1fe111a29e2444e74731cce24688d1d1e4b547799454acbab1c7fc7ec620292c8cb09e3473ec7da228f10e63bce7e3fcacbcc96d6c24b239fa9edf97,
  0x1f1324222dfa2cde2b14b622c71ea7da7ebd91e3f49999afb79a4621b25232bdac6f3444604a9798cf214254e13e670ceff19a79a23791e291911539f73fa38f,
  0xb37fa06ac8ff3e559869531f24cde6b1163598c88cccd0309316e06ada667cbcc58dfe4d5ea789337cdae424865626c671fa2d27ea7f254651e90be6261693f5,
  0x6025a5e3791653d5925e8aabf4f30c9aaab68b86cce463fc1f28f20e3291dbd3307f3d491dbcb7bfd362deb3338670b64ce7e9b47a1c555657ea2291a5e27670,
  0xe884bf56992a6cb3299e619c96dbc26cb384d96f619c4f13d2fca679a2ec619df6877f890c948c99a7c93f90bce664342991ab2cfc9fa073927296a064852d60,
  0x91ddff031f64668ac58a2c6569b79219f8fd233394fd212d70388847a6d4f486464ccbb1f27ec8593177037fc4c7ea4a20c41a9d47798bb20c930777b40c4585,
  0xfd3cd4584a232111190dd6f6ff1e62fc9b7f8a9336423ce333317b616de9f84e4cd5891e2c2674fbf44abc63323166212b123e22b5883256a7798fb3cd23b789,
  0x23d8b21345096a3d257c9e73f13d8ca22614fd42535a2a722332d29ab28
       ]) (by decide +kernel))
       (br 181
        (br 147
         (chk 9 4 2 2 6 15 (p512 [
  0x16b62d2f5b2d344064b3d8c9012cc9284b22c92acc83cfdcc426ce3e50659e5e963051186925534f34d5291197991943672f544448ad2335298ca1a88c06aabb,
  0x505cda51e63a6e3d6323d6424949ac04f5888cd24a7ac44584b9b4a6f097ccac9c911958f39e9452433f5be4a2222b4cdb0d14445f284acb4719b5932295b2e5,
  0xf52230d3353f191925ca6e4dd1616cbf7f8964ce5227a8cbcd39445ea494b88cd84a1ab11ea84a4abca7de22d25fc95354a53924a9cc64629eb1128a88c36035,
  0x9e63c69b972d99762c94c44499063f0f1889e65325cdc948cd3c64a3c416e9a5ebd44b4a6ca634bd0bda2982106c1a6a42f5335f2272ad3061a17af93c47ca22,
  0x258c4466c85e3252d22d3253cc79a534b84cf492a230d20279a523dd59888972cc5313c3fe4a94c372e445730478bb3973111ac8f356d294f726c5dbc494f588,
  0x44448509b0901426e6424c712e96534f91f
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 18 (p512 [
  0x9d2c78bde4204bbf562788c57cc24a5c46524347cc44649664bbf47e9113f6972928e3f97f257f8c54941fec61f2b1e4d11929e709959094847991f4b5be3337,
  0x4c7fa4a90913486caf5166f11e3110f578894a6284c4cf3446d2446976f21a99a567acfc7ec71364998a4fa227c945314cd788c57b85893f097e9494056509f7,
  0x133fedf9707f2d8961e27aca6063f490be47cc454e3f511498959ff25257114588b40c2d8a5c850db2bd4f97987cbdc1ef257cc4cb28f77c9e30d1ef11479094,
  0xe44d4f29444ce23286d951f6714b554cd3d4f3538777f91147d1e060fb7fd1ec613e5b24c4da56530fc4a606a787f8b23dee2bea5c94a72628185764b5f52def,
  0x35fa1dfe2aad0a63293fc3350141bcc89ccd3fc584da1c67d36bdc4cf31763fcf319abb0468bb2c0c44df252d7394bdd1f670833389492cae1061e6595664992,
  0x613e5b222b333e2329b4a66626284d56f653899294e45ed663ed061fc554ad4ba6cf73eca7133cc29cb65d8cd79b07032b97b40c4da721d6f64fde63388b16d0,
  0x7d4b89a0244e1a1f35f40c529473d6269fc962229f2b3ed330c14797f132670d14f84a4286895aec9b5896fb2913435f3391e3113f652f70f9298a719cb3819f,
  0x4fc4d5b98898c4d297d93149499a4affaa9330672dc4d3f3ef16fd29614a835f91eb194f81a669584c888b157eb124c8f23495a7d0ef12be95a9e27c66a6c7ed,
  0x2c72519b1928ab4a628c97364e971328b2b1ea6692989a230317b95a26988f52333f58d7b7fa96c5c844c4c5ca48cb172189ccc899fe57c53a72
         ]) (by decide +kernel))
        )
        (br 41
         (chk 9 6 3 3 5 15 (p512 [
  0x8be4cf8c7ce6ce56e3f334784652a66d9c96a051119a4aa2c2b6122949d7aa5c528c594888a46c512a8f459215bc76a71113360218a8f84884b14cd7ca7de727,
  0x7cdc2324b6235b4948ce5d161ea92a64b793ead2d8439ef394944667284a4a6915a94a562d8bb92a3486a7c3d5ef112721b6128c90d3d5093de4a172f71e4f58,
  0x8b11133a8e4463e95916cbc251ea70a51364b90e5f9ff2e19a4f88e4a52efbb78f13060fbec1f30d6692a7f11158d3658e5691bdc969633de1223f653e5f6974,
  0x3234fc443e62688cfdee8f2f69491f4ae124ad6fcb862ce488d1d970f51ea9786a22adb2f210977ea22a386751c971f4ad09799231118999d3f2268fd1d9713e,
  0x88d1dc3ec8b13e778ca544ad3d4d9334f5f6870bb338f948c9b21c4f90e4dc26de9fc4e8e44c89d9d6f13989ae6bda1a3d4f9b7ca430537230f93d45a91326f1,
  0x3abe2be8baec8c3f5453490d405ea47cfb88c8490c252e21c8d2c4f92ec8b2223d57365dfe9ba3bcc899e67c96544cf90f9b7a3eb1c2536458218f39f9fe9b43,
  0x1232471f2229c9018fdec8ca2659dbc88a264f976f709d2d8962c5110511f5faff2de574d93e11999a7f1f11a1
         ]) (by decide +kernel))
         (br 31
          (chk 9 4 2 2 5 17 (p512 [
  0x7aa729233239287fca5231ee8b1e264bec9f7e92724e788a131712f78897328e6bc9e63831cda62bed5b2ff2e47ee76313e27d2d2b98e91dbc909264fc9de737,
  0x4c9cc8cb292a7b9832907aab48b2edef11478b2bd4cd14a4251a5885cb299a4f10922d7653b16498cd27dbc2596f14e63a7f970b89e12c476379c9c939fe49cb,
  0x52d1af579b1c4593e22cfb949119187ac4c5bc9366c94fd13f231f65d916629031eb13a3c451ef7246b4929446b665d0621492afcb62e656192f54350119b352,
  0x7fb34b53164a81a3e8ca22125304cd2549e9b0838fa06a77eac5e7472222ccc1445ea11346bf50320622d2a49627294451e1e4b12b4a724653b044ab144fe42,
  0x6adbfd161664fa2c7629c3b109b7c4c89afcb63fc4d91347c89e6e5291a349f08d2d85b4a5119fa9d1e484f53344a99a7517e3f54ea5047a52cd1432184a3e8d,
  0x486522fde66714a11cfc78888a0c937f8832c65220711494447172310
          ]) (by decide +kernel))
          (br 136
           (chk 8 4 2 2 5 17 (p512 [
  0xedee0dca143a3c7aa3ef393a7c5c92149c93d14c77c92347d0349d3e20641a3efd21a486ce8fa7cf924222d3e58c9de624ef518244c872d916fd21293be51ea7,
  0xde48d013c503226fb06def47084ce55d26ca989d9d1e25de63ec9894a95a467f14297096bedee8f9b83b3dc1fe6e4bbcc2d4bb7ba3d16495450f5244488dc8b2,
  0x7d96a84b24f93142d4fb7e9f30d15a529093ed923ee1a5a97a62cf493863c25217cc95e6b101b788e67b9f63ecf540d231fa7a85b43903898586128ca071348e,
  0x7ba3c96a42f325a79ac29bac633cac1e6b6cb88b1e52179845912f71e51e3250117a86a24f524af3aec9c2d58a3fd014a4f12b64a2fcb39e8a5212ad2d44851f,
  0x12189d1cf724a7e8a3a62bdc4cff8489ebfe5a24a9b20d69
           ]) (by decide +kernel))
           (br 156
            (chk 8 5 3 3 5 16 (p512 [
  0x3c94649633391c64a7ab616527d5a60bd4f9b792d192fd2ca42565193257aca48697a315ee18b091763bca52b60898a6d555a5fa4952b9fbe40b687b3bfd1f13,
  0x3c3d6f619b4b47a4f298487aa9d9723cf127e1b1f15a5d9824b89363880c9c3d4f14ad951e48429695485ea691fab12427ea7de612a4fa42f532e27cb1334f1b,
  0x7bb04939eecd94899a076731c7f9fa81ca52d79c35231829298a4acc13247e8c9afc35e7211064797b2ccb127c79cfe8e485934fc47d9d4e3c64e3345f54d66a,
  0x81d649585698b675bd1ef71294ad1ec9b3456966ff1fe959033fd2b26de6b119a7b98e24a8f7892baa92956c9c7b9fe4b460be4f1938fd17645a54f92067dbdc,
  0x79c0c95901
            ]) (by decide +kernel))
            (br 121
             (chk 9 3 2 1 5 19 (p512 [
  0x3542152a119a83459778b58e4327266406ba09f8cccd3f4b93f4668e51f2e9b8669eaafa1a3f44dded6353d9c8cd1c27cde422e60b86e2c3453d6aa8cc064f1f,
  0xa4bb348b1e5064d455666c6a6e3e565b4b371609ba7b6766a0c874f93731c81cf5622e5374f4b131e56101a298284aeaf52c53d4b49f25a9ebe632142cd19a3,
  0x5c25df64b4575624252d86c9523b78accb5231797dab640589495794f727210b7a6c8f27cadb2f217dae709b1cdc1e9824a53d7c85b22c2d52934982cdb285b1,
  0xdfa92d1e42a72526394731dfe31caac0d2924b234b61a2ce2853141a5b03317234fe4208bb3a8e3f4f541ae74b2072d8c8b3a8e968c7b7c25197d890d7d3f95e,
  0xc4adf24fcb69f1918a81a5616f4d90733425030956484b589f347173a5d3e32085137237eccc41c0c91a06c7869234ac649f20c17ac34a14064620e076726240,
  0x5977033e68e0f563bfd239fc84589292f45c90e48495405926909721cbd40dfab11217aa7ece7c8b912a90b2495be44d9763e64ab1a39234245958e7c9764fd2,
  0xede40c4c667234b87da5b294244abd4f963c3495ab62fd0322c9f19a549268193c20e0621a7ec25f69712e40dea7cb1ece0b0d959aa12c5312632b4cc236564,
  0x7fa066713c59dfe0a14059a9ebfeca7cd1cc709b3f4cd22cbb7fa0663ac52b13681a462c5039f93f4
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 16 (p512 [
  0x2a32fd05aa936f1fc4d547a4d9cb7b1e4a10a9b13a9729cb0a8a1164a2353f9896f4fd1953d1c9aa62c77e8fd494b8a8e2f4cd1f4869b0c592a53697bc4df28f,
  0x3e7ba6c3f5034cd9a26e1a7ba2d3e1f653c645dc247da96539663d53620d8a267474acbb26dee4acff3ec09380aee4e959f6958c8f74ccfb3fc9586c94317339,
  0x4a9658ca1a1e4950c99faa70dae880c7d473250d21b377d88cd9d479986495afb3fc305f67fc34ad83ee968d3cc7e13297e85396329e4a999454b5337e96c86b,
  0x2fb28e9b4385986ebb4f48b2ca8fa1b2948d2a2a4ad435ef019285b10e8990944d1b4754c972123fcdc4066aa6853c9533227193485b2029892b0d40d1346c8c,
  0x4c52cc28531b4a67291292caff44e32989471ef3351612f528ea28c57fa3e86894b34f73d51f4650db2bc45095a498bd9188fa3481af65240cff48d0d62c9fa5,
  0xc3998b0bb2fd061da27477f9013c646126ff2b523638a7dbd4b212a5d1c5be1249a07971767dbde532510d234f1ae96a9992721a99a12bb10e9b44dfe08b5da8,
  0xa39eeb7c4c809e3232265d98eff0ff84a0695c9c91c7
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
private theorem sub_8 : ClosedState 218 (0x2000000000000002000000002800200000000000000000000000000, 0x800007ff580002000000000000000000000) :=
  (br 143
   (chk 9 5 3 3 6 16 (p512 [
  0x494256c58a5f635ed316489928252ae5317ac86ce2552120a484a5a2ac36509cbf5215c8fd40652b1a38295ea4bb24c50967da02948a527ce63d54d5db064ea7,
  0x457a8a0c1511a6b26c119a264fb19a64c14df3f93a5c4f49d2e66692860a5246505b293efd40486bd64213f6f4be36304f5247014c42c6b6a6d1418d9262ce43,
  0x5ca645659199a7e13f4e8869bf1733505922e41f2b75f14afb2624ea7e94a64bda7f41668ada7f331294cd05eb21b384050daec6c7dd8e6e32499bd48287fd55,
  0x931b1a8afb494cbb3f2165cdc5ca364853f46cf6659553fd1b46446c96f51968dc06663d51ba087a9925ec645ccc466c0491a629f1720bac4334b960bec9c93a,
  0xf212ca9fa3ecf471269096a29b6f1dd4759df64c64a494a2a429335c2764aa094dea0dc2f4ae7f9fc8f808fb1333d2c5213343d4cd93ac76711b90a332f4f898,
  0xb3f8508aefd49d1e5889fc9d0f1fa7f2aa775d858c1488d15194e42c56a7dc3c1fec9928d75ac845895d7e93f4a59aaf0c93f64a8796abb2793f2c69fd74a68a,
  0x6c6c829fa9fade0deb52a5125895e4f1fa44a0a2b6ff4a4ce6593f2f07b2c59258c9f7a89f608cd69c6f9fc9c645926289f445ea19aaf9f82bbd4cd535836707,
  0x2decb2bc66ce53f15e1fefe9fc843dafe57a7e6
   ]) (by decide +kernel))
   (br 83
    (br 128
     (chk 8 3 2 2 5 15 (p512 [
  0xd193212ae93c6df22cec52fcb9414fd3d66220a45b252e9311b48cda7c91b475239387db5d310b13e511abc6c84d1448d216ba130d1ea0bb9348d3a8dc9d829f,
  0xeac4958c615e90c8c314b991a574706110e36138e641a574f18a3e52346d924cc9c9648c5130493be464e125cac51614c4b0dc1dd03649f34f4da1c7e9ea4753,
  0x3e92a7eb04c9476421f2c517eb918ac1416629918a46cad94a7a2b4c1081a3c9e0a425058e891a375f23681a46c52b2f98691b48c6491260c0d39214608ae977,
  0x9a5ea2425a98dae424fb35cfa234692ca7ce7d369524a9588925d3d37b4e25ca926cb52375f0fa3f4ad0430503426ba324f918ac13c8c53e4c14a92324747828,
  0x3794d4c5239e9e41be0a16b0590a36f90ad2d64365056
     ]) (by decide +kernel))
     (br 98
      (chk 9 4 2 2 5 17 (p512 [
  0x5e4c304762ce3b7ea07234584fac4bf47484d75399585352d5f10e18e523995f5ed7f2992e3643d0346d8b2373318243eb6c5a663d4c994d5c92d9c81d1d7731,
  0x4f2924b471d86317e3d47a14a872fc64a54e64b19787ace5051d5264e8b29ab61170395c8c6393d27239c8c7e9932987824aa5c251dbdca65e2672949492a22c,
  0xa41fb478784f61ef98e89397905294a397f2921a82cbd76426575b2564161e4450f4ae4e21d2f8d92b9e92f4148721a8db5cb16088ebf54552d349c96749cb3a,
  0x50a065d92f50487212b1609671722ed4a2e5623ec8b43c3cabcacd08bb528a7a7b09435fb2f24b1b14784a8aa4c9df24243e6128893aa57a95d162fd2754564c,
  0xc86cbc9ea0a1f69ed84fd9289c21c854190c439592c4a71b7c861016bb21e21c9d83332d21b4c164d7263899a57612c64a135b484f2b24f258899387d1c40a22,
  0x3f4f5159415eac1060c26c218258c268a86be4ac961435f34121e60a37111ea21
      ]) (by decide +kernel))
      (br 163
       (chk 8 3 2 2 4 12 (p512 [
  0xeca5f2c1103c9a461f4ad48d36212ad9595b7d8fb4ac2795a930fc7d943297e895a467db1e4a2e5253f50e574ad514c71166321c3bbe4529f619e52a2bf582b1,
  0x9c11c0d769490f5945cacaf524e5d8bb49c91c168a4251128b71b7be67ac920a7ea1249d762b92149c849191660a48dfb3321249d19424fdb78793ee8b3d1ae7,
  0x16a4ebe48d1f2469faa1484b291a9c9fa908bb50a6420a7e94e46263053f5f64947ec8c91c3d3648405c
       ]) (by decide +kernel))
       (chk 9 5 3 3 7 16 (p512 [
  0xad049091b485fa3d40197757adcbc5da0aaecc59235c874bc8290ea0992172869a49921cc906752a865e10f3143562fd21a4c8ee589194350a2950d50be58329,
  0x84a3d4546deb2724aa2a3225e1a55e364950d46deb2f64cf44bdfa909221b43c90efd2752103fc795b9790ea15284aa423d6b66f21c3f50eb12b69195b0fc877,
  0x1fb234be1a233b11dcb1434fd3d68a3f5194852b43622f960921242b0a4b6704dabcf52227ae5dfb230decfa430f24357121abcac55d4f21d1a58c6c304b1828,
  0x6752f56cfd4853211b516b2b791b27545888ce9f14a8489b8da8ab1222446364cd0486cbca0898a6c878cf214ad272ae93c6d3e49d1b97bd484927466de7e8fd,
  0xaf524286bf69a424b12956749cfda285661287a4e90bd48da42fd9a890c343ee32869dc86a3285242f58294d3254114a58bf49098e5c9fb0598b0488a5e7ca42,
  0x7176a5bd52118e5d9730510558ace5dc9482a7662c92468d84be3690c344397f0f10d43d925c933417a857e1b414848ca834b29e86aec224823ad25fa10d6494,
  0x647a9fa978fd48d848487ea5ef95361a8dac4435f27ea46a1928b946cbec15350f963a37252b63a9530d2467db0a928692c60aad1fa0eb052865e54a4f499096,
  0x2c250c64893e521109b0891c3642a521265cb18788b65c8ca0a46539cbbf6463f44e69f598d84bbf4f91574dc6e5e554f55264e5
       ]) (by decide +kernel))
      )
     )
    )
    (br 163
     (br 93
      (chk 7 4 2 2 4 14 (p512 [
  0x65217caca9927a4a5317eac4af0f0f992a660fa50ac5161ec4c942f94fd1e378f911ef54b48496acba433d13f2772ec5a8b25a5c9c90b2ea79291b4ee304af03,
  0x28cd4151a11cbf3dd94668931ecfe5fac48497a588c16695c5ca525143d87d624f57a274a94a44d9163d87b0fac49eaf49e5f884b3494a428c9fa18a969fb294,
  0x3047ec442397e7b1ea326429
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 16 (p512 [
  0x9b0998bf4c5942286569b9fe9889d3fd9b2558931262b113158c2418f05c5ac3230c73fe4a3d6932799866932b1424f91826694a648a558a84589f2d74ce5321,
  0x3f43a6c819ae62ca1438929ee96af648d71492e6ba4c61256b244055e2e5365866240d61a2909534f92130f9eb348c9032c280d7457a02639f6ce32509465421,
  0x96247053f47b0372d8f6a7cf42dc655e48d454dc5b3ec304c52a4849525c9824e9f6a57cca47aa1294a33330c548e0ab15fc3c508f50fe9b609fa49c3b9ae40d,
  0x3265226266cf5452630507d829fa2533398c8c81a7319589054cd29106872523152982a3c5ce0a4a8fb43a2d8e252b10fa772521cd8a8f27a2553a1852758a2d,
  0xa84a9420b29b0a224f1097ca7e465096153fcbb174b57892cac95c649ec8c9197a9e92701334516328888cc958ef90f98289ebe5255355f0958c9ca7a628c8c1,
  0x4ca43e94f56850d75fa5e99ab14d92b16243c05292cec53355f0320a91888a92f962905626522029ebd4cd27a247018cd959642448eca46a1214ca14adf2c920,
  0xd892a7af94e55e2c50158c994e458af4415594d93957ccc42d3e321162b98eb18888098298a744e5314ea8b651fa7cc465b231194a592479ea2336527a873348,
  0xaeaae2576952cfb4de52fd4e5631124a7d8969ecf5256fdb292b7c8609f2fd9492b494a2aaea5a727dbf5621fac12b2f999c644e94f26247a958e21c988fab14,
  0x129162c72fc63d34a6962b1a62a5cdc2f5927e8c9a6bfc96cac9592b969fa27b2d4ac609094b58aa51093edf27aafc609e712574a926c95be4
      ]) (by decide +kernel))
     )
     (br 93
      (chk 9 4 2 2 5 15 (p512 [
  0x251913a5cbe49093ef529a9452452ae4778489f8789d1f3058cb06663d51911e57a32a4be4c12aa7c982b127ab99ea60b2459eaa8ca92324c557a94a5cfe5327,
  0xe6f99e91d414465725e93ef513d84b245895e4f8992549f478714750f628171dc5c93e6312f16f90f98493543efe908b0c2450c864a58e934d12182a1e29a5cc,
  0x445217f8df7359e7e2f484b3490b24485ea66a942d50f84a329085c99309212f565d346152e59cad2c98ac128a5bd456289d27d1e2e5452c2a2a1e8f21287b16,
  0x2063791699a5e08c5061a8ccbd334bd9c46cfe578ee87d3e53570996089f265417c86f6488496b69aa895324c592866a3b69142f92d321a48c5554b116266a42,
  0x49ea9b18a3049b335eabf15f4da9ebfe7e37339894b1ea4cd19aa98b692aa87be43d4fd43d322fccb37a66182972fca97fcc4868af2824ca5dfa4cd9397a1f5b,
  0x356cb925c4f636ad9722365332d5b4752e3d487a233d45d748d9724584cc6d1933d3c8ca1a8d97246c96a3a69416024652f4fd2dadd04339ea0fe4f94c0b19a6,
  0x59799c304bd0c5b49f29f2986f08d36779994d504528954147764c64f925a8d97f0f1f25aa8b1d0ff96a368ec4440ece25e1a236575414bc3481d9cdf219e99,
  0x3a869192b6a6c8490a829712e23321475370312e1bca0a5caa98a672993f15cc125d371b808572827cc6c416b6ff21a2fcf58da3b012d23e6371914f464f98d9,
  0x3e5fa464226b69fc356190ccc32632064b2e1b0590a13290ae3d43f4f5258af294da03032
      ]) (by decide +kernel))
      (br 173
       (br 135
        (chk 7 4 3 2 4 11 (p512 [
  0xb4b4499094fcf48ea6296a22bf6289ec75eb370cd588f925a9cb143b26d3e5ac8c99c86a7d5e31529049ca4aecd3d57f5711d57c24cf70520b597c9311edeb33,
  0x5cbf2bc7acb45fa0b2317e5894a5d5fa2c458c158f6498329242889928c9fa2ca60bf42e5f24355584b3652126c
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x91f235d5e5f88d2259260bec5066696c8ede136ff2667dd25414ac7d95e3ed6b506429692d1fa7cbed4a3ec669832158c343152f4053299c7458a5a7dc467f29,
  0x324bd31294890a9334ee9b19a154f6959129712ec784ac44d92e8887fa56cd2c4c19090596afc4053d848fd4259262862b43095551995abeae465394cc8698f0,
  0x4e89b44a622ca8d1824150990a332f12d97d055a444435454bc84639832d54b240914860b2f64871224232c12e65f334e91d4458aa51fa98a324450146466c85,
  0xa5f2dabcf4ba9757ea7265c86ab4bf465f6434278fd19d836731cb3bd448509466ce63b24a4a3ac597897b1cfd4269e24ccd12ea126c2e52ead2223064296aa4,
  0xac511d7ddbe6e1012c458a5e1a82c8d2f18297c24404fb868a6b34bad76c72124299d16ce60458c6511222aa972a2a032b25e4de56fd0fd6490d668d795c8462,
  0x118255cff6698e334f9535524cd573f54580c84c54443166e434974de5f1d172a29375158a63cae12b10afc351196a423fcfb1fa6497a8e9614bd9ab125e7ea5,
  0xc45792f1909791c04c5b391d2bd8e25d570ee6392ec92624c6cefd3e42b5573f5927cc641f70523a9bad495d159a27efb2d5523fd373f52e3f533019087eb250,
  0x4298882aab094053117f11629454449735cc74867f2b18e20a63b24f54747e99aa590886a0af518ef9172c98c8524aba92a584a631d62cbc475114cd19406ae4,
  0xec9a69339ac0642ff20a809fa3e58f35ebe275653e5411324d94a565414bbf6ce4353931c999f2a0c8462cdec65048cce53731d2db7c8c7c98219a4b5095fcdd,
  0x19b1d10e90a1b6719a20b3f90ace2ab678ca7463b143163a90cdc31c66d3f57e0a7dc3416b574f972614b51653dc144bd15922a
        ]) (by decide +kernel))
       )
       (br 183
        (br 158
         (chk 8 4 2 2 5 16 (p512 [
  0xa10199b24c53d480a7c4a60a8cb2e4610e9d2c45719a335092b8cd43abc5e9ae9f0953355e4e962b8b15f21f4569625723284ccc62a026b9f62329d99a7d8327,
  0xba9b818ff4cd03a2d9c94827d4b6bc6d1959ed2207374d4b2a6b1919a84c769a5343169a9f5a47aafe1e445417cd5c476c2414f594a3232484b34fb4b9053d69,
  0xbe18a99a32fd1eb75a6813eb5534978094f94c6d19b494f7cb5c535fe4ba664cc305716169e4368232e961128cab282ccd2e9bc8ca5a9e6bbfdfa29acd30424e,
  0x3e4bd23691b2491b347cc761ab11f2608c181a47291f265a465c447a7ad6c502723c9f849fa182579487c99b094b893202cd96becb2abaa091b4b72627d19a7a,
  0x8d8d4830b559636819070d19a8ea22
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 17 (p512 [
  0xd85b48c869fb38669431b40cc52b28191b919fd7e334c93d51d20693a1c4759aac9f69712759d9a7da96f91677c85725dfa1430f49d9a2fd8ac1125aec8e5337,
  0x992325234b88719a40d0e571f2918b15e91948d824d64e24725434f966a7c8da464c92349ca649d167da5eb21ae7db04f9236cd1ea7da5e961ea66c9cfb1167,
  0x649faa5bfc419963d5ff3363901314a6a325fbfca58fc4063694a065c4f9a5b5c8cb1eae13e4d84dc340e8289f2198f233fc499f70940ecf4f13618a5aa7cbd4,
  0x1fe81d9cc719b271f7450af6687eb14b95282bb3562f914b59cfb49e022c5017cb0693292324954b2be362d28cc6cff2334b9995952caf9493552caf8188348c,
  0xb59b69332073f086c11f681a1221df2b1212998ff7da942b2af91a12818c94253340cf5638f9445af25133648fb49d5750582304c9a2c66ce2e4c517299b34a9,
  0xd5394152f2318f09149b4a821927aaf4ad8ca4727b3ccc21b3fb090fb99975cd4123263881c367f4b565ae5664e4248dbe569ab892d754513fb0aaf751578ca4,
  0xf36d8cd5c8d962aca968ea3221ef5464f92326294987887be54d84e5c5261e7fdfd8e2d319ab89ab35250c7515f7591598ce7cacc164e46482a32ac8b9275364,
  0x60a7e4e4fc9f9f3251127a96b416b91b0c927e4a84c9c2c6129707cc9d8a1fe67579ae09f62c9cd73da1ca627f25b590c439367d8b552dfe7f1f2b3882a6b671,
  0x1b47426e4a8ca3ab109927e4a8e9e45669227f2547563272fcb597e4d9ae49c93a2d6b35d3e48cf90fd8cb04b94ca1c564b3d264e86a5c20c84a5c4792ecb12e,
  0x297
         ]) (by decide +kernel))
        )
        (br 63
         (chk 9 5 2 2 5 19 (p512 [
  0x1d4a62865bf464d364bb36629188512680b35f2b12128083b1ec818f691a658a58afc405093e61a88845c3511a5885878bcac3095b541157879ff6bd5b065337,
  0x81e5cd5e3f3e5ac7de5d4fa594bb9a7c62d1d84a822468eac47d9feadb19415a4c1b9a5cb989b5ac8348c932bb563e47ab14cd43afe021114bb24c548c668cd3,
  0x83525921ec8f274ad21221dea668b12f54b43df29f07b848a57aafd8a2c43f3fccd17324caed59ff9f16a34a1c484aca4393ab8c5b5881a568ed5d9a5ad0e22c,
  0xa944cd7a60afeae192cd08d4f6667da765e5550d31caba3a529366bbe482a1a18e49cbe12c9095c24ffabb356297246295fa6b90f5e887be42192f0966893296,
  0x4cb90ac13367e53c7adcc4fdfb6b11bc5a7ebf8f597ccd8e87a1c3d9f60f6c115ad794a0246c959fe8da0b011964352b0d29d649264157a2132b66ab43d93684,
  0xfcfc9ed708b2bd624c6124bd1b7c9097a87fac4d5cbc24e7e91bf4f56488b60820d9260c351d15a7c983211fe7cc6c27aae97c2666c72064fa9646c43999262c,
  0x26ffcf8f927ccb22e9632699425335f9dca7b1607e37a9f29959f653d3f7f93f1f6abb35392f648cff66a734f9984ecad7fd590346caf12346d3f4f23d3fa587,
  0x5e4997e192bd4dc6c49a6632451505669922fac42f8dabd4d8a69f29f1fe934cd962246698a2995d5e5ac8b26d1b40c8d9625151b40e029f3578f4ccb1a7ec99,
  0xc562c0cab14d8cb3e52618af957ca533296aaa9eff0a614d
         ]) (by decide +kernel))
         (br 153
          (br 147
           (chk 8 4 2 1 3 14 (p512 [
  0x4b34b93d49aa4a9ea52f984a9a4047ca9b2520b3d8e884df56b87b147d8f56296223290c143ee0ab11ea20a9d648ff5e90558c052e10184bfc7ca4687d153ec1,
  0x2992326468e9f23d54966ca42feb1c8d0f4847fc960a20292c150f21ef96690f30266993050ff82a3b015e89ea32b931cb507fc151d80af490a95ea9d27a2c29,
  0x9abd325091554860aff15e415124f5f224cf92aac9b4ae464d1444a3256856c14ff9295548ca11019ea92b93e5612027cd159a12f0948c6b8fb5cbe49f5eac45,
  0x1
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 20 (p512 [
  0xb8171129735d371bbf919484a09fb3f27a4a509485f38fb39212c411a5c7caead6af290a6acd09b7a94d4059abf129a7a1a2c464a027ac8486ca662ff59f1757,
  0x36ff20d639894b55416a86d553d8ddad63a691b4748edc57d08eae63697db5639f8b91371b3fc2fe3677196c7a78829827acc49882e6099b4d15e2c47b2fd2e6,
  0x91a5e4e8fa9725291abd0515a639ea80a4a9884398e7e9ea80d261b21b3cfc1194f71e9735c4347d284cb4b9af799784b171aa9093d6be9b1164f8c93d49735d,
  0x4f5183299cc258e32c32e5ec70afc59f6979193edaefdb3d3c92a5e9490113aa557e42589013d5af2bc9765d6b8d94d65d4f8e84b2fd2f16153df2fb638cd101,
  0xc92a323d4f990d9e5ec71f6216ff0f09ec04f91fa4f4d9164f86713d4b578415f27aa74c5091a329ce2d7f4393913cf5afc3c2fc771b0bf629925c65208762be,
  0x362fac52efd9192913aa2a5262bf48cc84336124ba336921a4297a4a4ce4853a62b065f6703dbedf27a9065f92132c90beefe48cf91f309314f5b387cd852558,
  0x8a2962977e9294349f0cd8284bb35722970594ac46588cc150d4b9ae466b29d1052753619d3e14d5e32d8a264bd27c20a9b5e9965795a26d056090164a742b9,
  0xaad8c7dafa554bfc04b1246af86d7d1b21a338ae4ba3227af91727cb343352ec19
           ]) (by decide +kernel))
          )
          (chk 9 5 3 2 5 16 (p512 [
  0xa58e21d5e434872566f4bb249088d4bc81b15fa29e99495ea1fac57c931494a122d2166a947c8710a55e5f89720a7ebec8dc95921fe7c9fa990ee8b66ac6533f,
  0x36cd98ca4399322657e458af6bace484d7438ff08f95ae76b65cfb9384b2568b15593a068da574119ab3bed2e49c7e9425fb148da1e2852b90b34439ae1ec7aa,
  0xa517e1530d4f4fd2150eb58d72b90d4bd4535d9ab17c884d5d0f14a5890f46df2c70e642afcf50c5414f584b242fe062fc64d05051fb1dab8acaaf37878bf25e,
  0x992a12449ec859a26497a029e911285fa235eac9093a8612424fd4063acd10a829eb413ed2e2426299ab918ea918a484fd5ca74479aeaf18a9099a4885fb1542,
  0xd66bed2e15c88a329f24e26f1d6697f2d13766a9eab97f1b23693a1c4fa7227cba65933215ac0450a22588b143d212aea2a9e97bf5924b48dd3d597a8fd08f84,
  0x74c94dc6eae26481a1cd75783ed6257232872646299a2a4a1244b1cfa7e4e3e4c91ea4c592324c24cc2465abe7f9f43fc8492495bf5721356956a2c658f66f0b,
  0x3c7cc851b648fb31487be54d19a81903242cd2d53e578ad4bd5dfab11ea0d9062c5ae242d76591b59d3e32486c75114acff2328e98a22656315ff4d29ef917e2,
  0x16116964d340af38d861286a1e2e50288be42949f2feaeb3cc44f92e4694d4c60655d25444812af0d232abc3c66a1327485f228a9b99a86c248cc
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
private theorem sub_9 : ClosedState 218 (0x2000000000000002000000000800200000000000000000000000000, 0x800027ff580002000000000000000000000) :=
  (br 127
   (br 143
    (br 73
     (chk 7 3 2 2 4 13 (p512 [
  0xa3f43f59b191337ec842a4a193a6f0952d346b9335751b6296a3c478ce4fb18f3346d7a3f5633132663e5e93b2e0ecb11fa978de26562c53d9377d8f549e3697,
  0xd782a029cb2c82cbc62c44a398efd212809ea5bdfa40666bd1273d99632cd749cde7d8c73f6664bc84a5f053c442596fd25e7ec659aa51fa809ea9b98
     ]) (by decide +kernel))
     (br 75
      (chk 7 3 2 2 5 13 (p512 [
  0x93ed3224341bd8c5b1cdc2c49993278c84fd3d8f58d8435627b26e127db1c9c8f52124ec45014e49cac4f6514c78d81934d29b04b0a13110de5ea3ca2c6d7727,
  0x5cd5f25f33504a6bb25e8d88db06829b2024cc99266bd5d98c99a829f24625f216493e588a5c851ba09ec334fd8490
      ]) (by decide +kernel))
      (chk 9 5 3 3 6 18 (p512 [
  0xb45658b551636bd18a5845ac46b66082ee12cb46d9a56de24f519334f14e87b46deaa54f8f10adb2c5b2cca68d888a735b614f69f19a831963c4f63babd6327,
  0x125ed355e2747b0df5b19a82af462a026688eaf5d8cb4442664a88aba28250aecc57aa134d0f6266675db046095d304a9a6a744269a62acc60a9a21239a3d762,
  0xa9e147e87f27c8fc994cfb2ba7acc43350184d3466abe973709aa9a82a24c6244a53d85b3149d1927b0a56695c78a0a4e906c7598bd0f66594a88d6c2227b64a,
  0xc7760a47453d9652e3931ea7ecc5230c9c04cd929217a9fc91abd3e2127f23c66a0c6497a2f5e2632427e9115c6129f202446b63c4cd60bec27e5e5796ec626c,
  0xecbb192516a7e89cc949caab6524a7edc726c112584a42233097ecc40ce80d5490a969ce15835dbdd1c5791e9788f1fb854c5966152f1fa19e8ea08ee57c8423,
  0xdaea629c9e27d898d7c4c5763d931afae68f848113052987a94cfe41aecaf176535922e6bb3ed82598f152a3c318af808fb305e2495fa0c192c14fb4e5193f53,
  0x334ea6c7e8fd1fa9d6487ed6d62af3d87b4bc608f69b3148d8a54eccdeac70e64d8af15e52bf49b65854abb094e5213d54b3d8c92f43797d9c0cb90ad4b3a234,
  0x495fa992994b2447a9e3212031ba09211e2a0c6d2f436669b1065793632cb320c9b7887891b649327f1dc832f4c6163454e43f672a29454e46f7b48442c6c7e9,
  0x9fd3e7b0b6bf8f6772621fd664f859b25254cdfa176c578a0c576e654d5fbda9615faed2c90b4e5254b97dec36404fd1fa5727cafc947a905495e249642414bb,
  0xcb162909555063646c8daf4599bd762cc8996c808c692a824e54bb7b2d974f9fc7e8de929625ec9297c929fc324ff6f59892853266decb
      ]) (by decide +kernel))
     )
    )
    (br 163
     (br 147
      (chk 8 5 3 3 5 14 (p512 [
  0xd2f44382a1233632574bd19a5d97ac12ba29aae65acc5cc5745d8ff176bb0cfe4a17b110f98ca1325576920f992c65099e8b316aaec45092228cb049fc96aab1,
  0x95f2193052e74b8888496b112227ca13251f2659f6c16292519a90bd460a42a5c45030bd3264a9ec14ad8b33d94b478f929c25761823e54d3d8870999a7c2235,
  0xb3315112ca416224154b84aec4264afb478b53371165af45a8f5a48bf2ed829e8f92aabb4449d4845fc65059289498ab2bd596a52e2a48fb8488ca4a89648b0c,
  0x7cc9511222c54a4889324145967e7cc9499ce4f6af2426291a48712cb1f2c7182444828dd4b3d9051ed5ebb11a579762225da65f2608
      ]) (by decide +kernel))
      (br 153
       (chk 7 3 2 2 4 12 (p512 [
  0x321262a487b296aaa6c42abc2ab257ca9a52662bb89a524c4669494c642bb848058f6671761dcf69f226aaa5a82abd8a0b0d55394162684c94aaa96afcc562fd,
  0xd2c4f91625d8bf27c8f668ad62858abecd9f32527f31609254c4c79cc4c2c4a529a66c251320a5267ead9291320a52e0266976c91f23361282a948499a89ac58,
  0x1395557152466a0b4
       ]) (by decide +kernel))
       (br 128
        (chk 7 4 2 2 4 15 (p512 [
  0x2588b32d47509f66a964daf4b7a621a6aeb160c242253f3060a8489fc944c95b05788a693578c657a7a9f33909f3253d5a98a0d764b5a9f828297557caf57f11,
  0x755ab12ca6499a2f4c93353d5a8c9a2864d14bd1f369a68cd19a9ec96ae0f2c119a2a64aa7b26422cac17889acfd450cb6694b3c55b2158c64ab875648c923e6,
  0x1810a965983652b6929663059a6
        ]) (by decide +kernel))
        (br 88
         (chk 9 5 3 3 7 20 (p512 [
  0x5444c5dbc3f6ab7b9283e4fd4389363c955dd38b0c94c6cc43c64a989fb1140c948fd59d6392925a2c66d6152889715d64325242b5cc44c9213c51192c66af3f,
  0x3cb5424658f725508235675757544df325aa85295e65cf4226af24df282c94849332962bf44ea7a44462c85f20614453e5db04b9242a5b15397ecc43e5814157,
  0x253e494af492d15e23043e4fb6099b2544613390f62929aa33698891948466cd583031714e64a8c87b29f6f66c26d6f52ccb7c925608ad31cf67d56ece23294d,
  0x909374f55784d2c13cbb928c166827b111bd8a8c95b2578888aab254d5290c192a32f184889bc52182d145696a6093a16719166b924aad669f216382c84c14a5,
  0xd5cae83e6f2a7d7cf11f3375264a948b541492c642d4cd7c966992ba84a4aad1f24959ac1b182567a5a99af927b694149298319abc845a6224d63218288be505,
  0x9131eba4f4444a6b198ebd2d5f32556d694644145f916aabe64a2aac18c
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 19 (p512 [
  0x24f150b3466ad64225af91293c4fd7cc64579365d8f927a7e99b254651f095e9091253f63290b34889fab51fa65916570b525afb88a063e47dc44fd84b153e93,
  0x5f94c3ca3e12575da7c948fb3e58a5a8f13d4335fa7abe5652d6321f6c51054f4f67d99a5ac9466c66121f49942484996f9206594f9aea12b91fa659653e5ae4,
  0x909215fd243f6428997f31232a5a8a3d6425a9258489b23e0679232486ba31466bf56a232f92d5163162625af93d4aac4c969e26697b19232fd9280dafc16a69,
  0x8f93dbf61255c4b622608bd7e92165cbf9291481d2662222b29115e97f2544d354847887d7e8a97aa944254a7b196466b609cb5b9d8c4e50592882d8d0319ac9,
  0x890af65fadeaba5a60c95e22d5ea55d2152e264943264aa79eb2144e0a524a69827cc85374b5117e8a494b21819254b4c12debfbec33aae2bd571792d3f9ec60,
  0x15932114a3260a5ecb455c52afeaf31e26fd9282f4a152be4b1aae8f2b4ad83264298cf5f282c4447976c108f15cfe121495375297af956d5e63bf612c5296cb,
  0xf64dabc4d9328f64aec66e223f4445f2990878897657b26423f4f90fd81d3d11242b59888d4456520a88b24bd968c744452d141e311286be9b99666a0a585134,
  0x7cc65030f13e50665bf50524a60c259a0f98c9bc4651e24b0940d193c9258995c57a7a3d5058884aa8a9ec25053d47ca6266bf64a675e87cc4505424659ec528,
  0x44d1132cfb4945c8cb44532a79f69284cb04bd495faa51fac91054d9111e49529f13414fe3e57e2227f15d53d093fbf5055c9215a9253e4608c1
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 153
      (br 147
       (chk 7 3 2 2 4 12 (p512 [
  0xf18c8b5f89d23c7a94a5f9428b1f20d2b8942a5628ad2953a2729294c1b589ed3e2f4372027ad554b1419caa6828462fcc53488f5097b091ea8692550c8576c1,
  0x393ed4d86c855b2f13db48669e3051927cc269a4249a88f5361286ab4a687cb16129952c94648ad58a5e2b44353ac90c529ac4588690da2c5e90d2bbed2e2c42,
  0x4341ed9a434fb27912b4ac52327cbd30aa4a424a54d29286a9b091
       ]) (by decide +kernel))
       (br 99
        (chk 7 3 2 2 4 13 (p512 [
  0x9588c1628c991892b04609eb218692512556a1ab1849ec89864c164210b05494429ed625558b2f0bd0ea48be5361ecf962a1258c6c58858c6d2124af14c9ea93,
  0x43c15093143260a24b135fd575898a3f0a92bf12528c
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 17 (p512 [
  0xd95e4b95b3a92162c04568a9c95358085797e7e96d8abd086d569e9e93d1363b9353e4f725b496515b55ad97927a80b14a143642242fd4f460b24bd98ac61357,
  0x7a9c982a5a0a44e1a46c82acac190b241ec7ea7cbf628f9182388cefd5e85b60b213e592b1988cd0d28d856aaa56cce7b5289f12557a6256c254f9ed92c50da3,
  0x53e9b3d8d82edfa92b14909e2126f97e8f543494bf490a1aaac15825a87c8d77eaed72a517e1ae5b26cc12f26baee2644d0d94a721af132fe4abd1f22835344e,
  0x6d248501a6db44b64a4d6aa1f2b0c95415547ccd6d37f1ea809013d642b8901203215c69a7e9759f850a7c90bd450cb496a53557cd3c7a97a9a94a28290a6d13,
  0x3d2e6bc367ec9948a53e43e56277113b4b5c7ea5a588d711f693e45d8f158a846b9f233b164b610f196889da54d3f4f99289b2fc9fe2e023366b55316aa9914d,
  0xdb264215b13434828f986b045d9ae7abf486c949289cc15359087cdc539495fab117653e7ead8f53e62692af43f61a48460c360aaa882c86d20f6579412bf615,
  0xd79fac42647d57caf9293d7ebe4ad92e5d845b5cbb25b0d3162625c459734f0978698a45ab60a0bb89bf501508972b499578954044fcf66b86f4bc34a5a5b134,
  0xf29c896bf4b486ba94b2dc56192a5a20a9735e7ef108f2c2fd92be43f4fa5496992ce6263153d1fa9ea1b4d4d4cb8bb26eff050fda09018282964b05b4925504,
  0x1f28f08323ebe6f5dc4ca9a024055353d3e47831ad6a7830a946f4b91e535d8baa7b6f4bcb63c46483d4fd43b24f1b7cf43f501a7c847ea52a7a7b2f4dc6c2c5,
  0x91a5c96dbc4fdfa8f02d927217e9ea1fb5b52e532f2aa5be536b0fe458bf9629794c8f4f84199c7f
        ]) (by decide +kernel))
       )
      )
      (br 73
       (chk 9 3 2 2 6 17 (p512 [
  0xe51e1622dc852f495fa49e36cd9e85ec24f91f3210b31917a8c9f37b49c2257aad24e49c6692a93c957a56a3c628bd2d48b93a73110c517d963e64e4dc6e029f,
  0xec0426b092d64e14a7cb2c849f71190884a4ef93c432df256ac4889623ec20e1286b2c4aa3df21bd4f7a9578d8cb4dcd77eb1462ad456cbb556128c8a5568f13,
  0x49d2e65b34c524f2556a221e266c953d25c65c9e36255112fc6b92a5fb143e596cd0975d9f615e7dc951147997273c456d124bc247ca7ea98434f53f26eaf1b5,
  0x2adb16ae7d917117c8426ae818f9424de43509a7b1455caf7cb342458a7c97698919aa8cb5566eb17e8589bd4f33478a9b278dcf46287da3284b35313e596121,
  0xca4b49522ae92d8d5558a9a2c57a232b29094151144d6c4bdf698996bd7891117288a95ea25e5dcb449e5ea6b3423c975daab0912daba330d0a96597635ede21,
  0xe5f228292b5d762255eb12324251b6295b465422ae9ca42d75d95b5fd3c8ca12233692e55a435197e8fd3d67231636971215d95a579214651b21d624957b3f66,
  0x81aa64a788f94c50d849bcaa9aefb1622129cc952d435f27a9092fe374f5e9054bcfd24a8ca436921aaa916f910390a3292b5c92a124252537af48c8d7528d74,
  0x2f1f67cc4456a62fd58c845d921a085c612ad46c8f10da0a36f50995d9aef90b937a12fd0ad90856bc6aab8a1a7eac58a44446cc288c949ca8b0904fe3686be4,
  0x10921288a5e444cb56977274c4fd0f12a4f6468fb8695a24ebb5c491849093e4fb436224250d0ad3c60b
       ]) (by decide +kernel))
       (br 158
        (br 147
         (chk 8 4 2 2 4 16 (p512 [
  0x519a7ad3576cb1e24344360d8a32aadad492a32f92c3055d8ad342cd2b6f119a62be5632f021e0258accc50914b88098b254253e43b79010c980da47ad35771b,
  0x4b0946457912598bc2c5e28290eae4869a10921d6691b34424873c566a6a46bd29480bd4829ea434b321b242bc9f84a46c5b79053d490a32b32428cac284d6d8,
  0x5e8b35898a31484ab6de5707caf4c98c8f9848b3314a0a3cada6aec5e9626285e9
         ]) (by decide +kernel))
         (br 141
          (chk 7 7 4 4 4 12 (p512 [
  0x9628f5315355e9624b4f553cbfd4d21648f52a50906bdbd836296a80ac49a903a7af4aeade89afec9b48bd12164bf4a9a6af517a445ea1f5fac517aa7c069b57,
  0x16924b4d52c59a92a5a9a29b25576d21b2cab0abaa5dac16b01649624b585536e6bfd0464976325ea78923588cd19ab11eac980d3c788f15d9eb2f14f5050
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 15 (p512 [
  0x2c0ca0a42578ee25c464f1b2a23214d4baca736466de1fc975bc33aec92a1363233557c889b24ada061de4a8cdfc8c9676323355b4bf488a3290a067ecc56357,
  0x85922428293e5ec344859235d3e59c64849694869a7cc947cc46025155b5a418a9abc622495297c95f3e4b3b49258cc24576128c91a294f9928f988c843c4999,
  0x4bbe5295a496a4a4451310a96a5d762eb9b5a652fd12d8ca26788c52ee234b1165aa5b4510516e223e4b392c24bf9114b50d3f91359d3115e9732d762d39b94c,
  0x2421eed66587cbf521a087ebd4cba78fd9296355612c50ad5561289a06435134bd2d5d93acd528cb196574b5c65766294b4b62699222b52227cc9478c257a444,
  0x4445e251486d2d037e844465c952f5992f6355612b1223013f888a32b0b2d2f088ac2cb90a46c5406b7371fa658153092eec66bc84a2a132f2266bc958a3f4cb,
  0xf90b5c5acb5a5866ac45aa7d165ac94d54d71664687e5a486a12b348d8b636598f32c445254b5f2b4d8df62072d0b57e96340cfa5a65a097be5664bd8d5584b1,
  0x3e64bf52340e962970119a3e52f4457abb10da787cc4525465962227ed4eff6f222246889fd925eb165a3d54b4a5010ce536077f2fea5996a6d3cc996265ab75,
  0x78c04ae1fab8a5a8099745bfdbc849e2648f12461fa533fd74458b217dfc2fcb332e1278cbd6256d6f10941490a4a39bf5967f0bd8b63107032527ea2218a5c9,
  0x2125850d5351180ae2212
          ]) (by decide +kernel))
         )
        )
        (br 128
         (br 141
          (chk 7 3 2 2 4 13 (p512 [
  0xf4fd5c5e98313ebb5aaae12e3e65abba592d5fc9c26f06137313384daed6f6b85db3583938f13fac44fa4e314589f3251734fad424325506fea6a7f575d8ff45,
  0xe69e9f9ea7f29eb794f574aecb696bd29e3c8a7ac27f25e4208cb36682292e19c975dafacd166bf5e8bf3357b484f90bf5dade66dfc086cb2a49b31e975dadf4,
  0xa0d2c2
          ]) (by decide +kernel))
          (chk 9 5 3 2 6 18 (p512 [
  0x483b92f0d98ac43f8c123d3e5797e162c1224b3658c94daf6ae254adc8492a42752ec6585791e5db34bf92a6a86af69a52c496caa6b34ad9292532566ac67309,
  0xdc752ec21ac94d53e4d976b108f2ed9a58af4948bbaa8b4adf274dea6b3137a7aa731928909824349490925b489b989fc44826f065721a5559a8cd6d82314b3b,
  0x5fac4ae96a16a4964305b490d23286afd4b484cd223397c892942a0b34952d5629f2ae58a321bc466d27ca7caf92865a228f5aaf577272422ec5daf55b93a8a4,
  0x341bfd9c5e50d48eba7d81f31966a7c972b818ac13e64a9f25c879fb784fd7427c9744562573ef0641459d854b21a609bc6708eaf28a90a829719a2828b2652e,
  0x864a1ac119311111ab890bd6d69915e7cbec7da8a1f705649ea5e8c94cb2c5e218b31f69f15355e4a430ae86a4632d976043d996af2feae494599f65ad15490f,
  0xbbc57a24656983054a42b572496462cf358cbc4f958ce4b78fb1fe6e4945792e2a7252d425f2e9f3f976c98286598abd2ed7f110fb6685cd9656ac466af61a88,
  0x9498d5c6b8b3abc34abc643264a949654a55fab83f976d71dc971165ad5e0a16b454d5498cb041fcbb82a6453c99ab8f14fcbb9292ead58c840cd92c3519099a,
  0xbd24a65860b34975db26332d16a668c132c60eac60957658c1d5e2465aaf5b2ecad9aeab8ad176c1182659a6ca6ac4baec5ad6d3f0520a658af25d77196489b4,
  0xb56d73f8224f94795b250f9929f6cb1256099620a4d982b3c9482b2cfe5db241af67604989f3572ee4a9f868bb3ec659f659c92d5c4d99643b786b92ecd52d76,
  0x4fc9fb5c9aa469f865cd54558c641eca6
          ]) (by decide +kernel))
         )
         (br 148
          (chk 9 4 2 2 6 15 (p512 [
  0x4fd3d488a36bd19a8dac460ce4ce3e4f554c9412afd658d2508a140d19207ab1664ea4292da48d6684abf5727aa2dae5543e59b41283491927cc3490c264ebb,
  0x46dea6fa7853232674b57a97ab91946c629a5032e4f51e2b11313d636828f13e626304b98ca2214f97c65132bb115e882b34f958a643f881a728d9fcf9588cd3,
  0x2c8f13e5423f662b12368c93959e4aa7af4669927e8b1324fda09053d48da273108e64913194c847a62cd99c428d32d378fd31641c35130ce324bf484c69910a,
  0x9e29abe49290d6497278bf47ca0a49cd72de54a5caf869051af4f2b59792b3672b108320a988c13f4cd92941495ea7f24aaf2ceada9e4d95b5791ec90a53e555,
  0x47c9e23c5f7352468885b0ad78a6e072509fd5d4953e4b1b6b99b135514f94355b2bafd852128297f27aa8a919660a748508241ab435d5a66d822baaaf10c186,
  0xbb36122bc14d5e4bab6431362394f224af22d8e4152e7f07f56c65a060a46d9a19c31cfe9bc9456e1b097ea1c86b36658ad236850cecb3f9bd922b63c5327dc1,
  0x86976b8f521a7d87f9287ae6d1b6524a7a92d5bdfb4109732cff2f6487ae143d9f617afc7c9e2bd109c2b24789eb2daab14334c53ee4a304cd18e772e5fa3c44,
  0xf1418b5a2d2512f96a42f94148cbc4f517a59b35aea512d3f8862df254b55b7885c8f19699a7f10e5e4681fd174f25f257eb247d9258897a55c7f0f6379f65e8,
  0x5b32c834b454932969f6d70f523725b7a5b3919a8898217e
          ]) (by decide +kernel))
          (chk 7 5 2 2 4 14 (p512 [
  0x10a2445134cbf67f2f2223e61a4d54d58e6e1eb11aa90943576829574150d21c9c484fd5a92782a27232263370544e422e321848f5434a0c4d119f93f48edf31,
  0x110586b2488a1b3733614ece5e4fb4350930a869fe6e2227e9eacba4d8c6b8d75d9f65c4b32bd62434a4bf5933f10d6ba22aaa9a8982a59688c36c63d4869eb2,
  0x11306f899964261aa52f282ad2b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 145
    (br 79
     (br 141
      (chk 5 3 1 1 4 10 0x4e9fc3345fb7b061363fdbd925ecdcaca972726e4dd4f03fdbe6e9394e9d64cf45d61b33 (by decide +kernel))
      (br 101
       (chk 8 5 3 3 6 15 (p512 [
  0x8a6452e02ad90d58d04b4c9622266fd8fd9c92941888aea83637e8c957643372b621a823c44161a8ca1e9d23b019994720282ccd7a193010cd2940799c156327,
  0x2d254ccbd6296f3027e9ae909fd33588434cca525a7eaf43fa667eac53a1ae434786b92f334b5011334b4fd3f83eccc8b4b9aec94140ff3322c8764c861a4145,
  0xc6a78a2c16667f1e247d6392a9e20a9d99abc99c3c4da1e4950f465165c6fe3c51943e9f6f28e90925afa9e3c55f47ec6585253e4bfa3f0d99b5c2f696998f22,
  0x192f10434cde2b11faa2c7c8f905206
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 16 (p512 [
  0x288099d378f89b2b89d265253e4929826b95a7b0b57c95a82a6dee5318a7b85ab1461225928b24e9ca3e879fa404f543cfd45a56214c118262a2c3b7ca9e228f,
  0x5b25098ad4bd7b8b7bdd47628f79bbf4b0a569285998279265faa77c95b505252747ea1f1f0b64d95c629fa9296a26c5b136b57c8b51ec7364bdc828d749d256,
  0x44cf6414b3a8a9bbf516f71827e95f2b4c11fb41a2a1b0f105539ee43e73276490528a82ccd4102faa58a5984cec29b96fa2af4474f645aa42d916b57b8bd326,
  0x1af1f3ddfc4b6028c8b51ef2513366a24c59c8993c4c57e82b60799a6f6f47c47d33a3a6e671130f8ce4151695a9c41582809137e9453f5398f847d6799a8253,
  0x12bcb62b8a54db5c64882a72c9609f20c94ea9d4188c9ca64cc99b25412264b5e2869ae81a8b252025bde2818a29e30599901a0ce42034765cd796a0649e8311,
  0xc9de21fb3357c909fa78845a74f10ce3b15e662cc45a74f11fa78ab6df4725c6690e459551164bcb49ea6721868c93e5630a5b7ac74124a9cccde3672f6434f,
  0x6ea3e5c3c6be1da1a9bb5e4a1e36f40c90cdca5b5e9e3c53701bb25e2868fda2a73258f9ec7ca227e93d4cd4e8f8e6116c929e99ac51f23eb788b26e67672828,
  0x8fa568e4ba4ef1125889034848b3dd928fcdcb0a6e1e27baf4f94dca63c4de0bf315f3131fb374585ec4ca299a648ad4e96f0ec9bc5d1d0d21a81cdc3c56f4ea,
  0x29c7c9cc48a4298891b7a3e47c5ea84
       ]) (by decide +kernel))
      )
     )
     (br 55
      (chk 8 3 2 2 5 14 (p512 [
  0x3a65fa15d58c1441562f110d7898b2543c2cf295168e6384ad1d2b4758afd21e2a58a5a840a6cc7252ae98f0f2931d58ce5964a466ac48797232d7ac749e36f9,
  0xbf11ec5305ee78a664a0a74764c5894ac99ec3dd7a8f2724cd4159dee970f6478a51ed8ac714a4a6ceb315919c42a96fe47a9c64c8f3c8b151de217a8f2c5936,
  0x3e98e5987dc9bf4f647d4743c7f2668788fb5de23ba6cbf116c728e1f52a31d4afd65ac458602958898734b53659af4f11622f61a2152d25b0d529ea8cb0426c,
  0x3dcc59cc744097247c9722cc7788cd18a3ebf44d8873e952f11832719a5c85b26de267bf8a5a729394a54b04b90fa2f536458ad4bb346b8b3928c79cb143170a,
  0x1828c98f332d4609016698a8cc94628c578a1ecb0c578a3260bf47899680a4a3f632
      ]) (by decide +kernel))
      (br 61
       (br 88
        (chk 9 4 2 2 4 15 (p512 [
  0x18c77bc4462d0e2bdaecd0af31c86c91fa3c68a9c9ef1f929312b51f137253f49090eb39253f59f8294764b2c3c68f7f46e6640d5b2ce26caf1fb0521cce9f5f,
  0x6cd7928659429c90a22d532525d8a3148998a7e92d325728e51cf788a7232c414fd7b9058f8549c8e5328d8f13f49d4350146c7e8f710d8251cf762c1410e8e8,
  0x598f745b1e4a1f48714caf31c172674d97e639fc29bde662670524224287c169acb32e3390e4c95e63916fd1e325a7d1c6392e1676592ecd136c146e662fcb32,
  0xc945fa1f3d24a45c04fe49d7fadc444a9423e50520ba74d98ef71964d905475113c4fd2b4a624287b4e7f2fc9bb1d162f4cd69cbf3f45ed4b4fd453f87957bc4,
  0xcbd6087f4cbe478933315012072517a669e24ece5830526686a6e13999c164e21a7f78b2c9ca1e22c9d0fe5f31d920feada1f294f60a0bfa799bf440e4a3c481,
  0xb320625cb380b04598c70867716
        ]) (by decide +kernel))
        (br 123
         (chk 7 3 2 1 4 13 (p512 [
  0x15f911494c720264e9cbf0c14da3d5a31c9d2733322341047be5053353663c9552bd0977e97e87a222fe263d4fd4149288e9ae8297e509fa89c957a66be536a5,
  0x56d3311e12ca6a944c54b1c7e87ca3b255062221d334b91
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 17 (p512 [
  0x52ca928faa2a1f478293731c3ca0a8e91d3d5010ee63bf64b474cc6250192a3a9993d52c35e96374cde21af3d87e3c31cfd92a662650f4aa26275138ed7d931f,
  0x43b24ad7e9f54a17a59c6cbf121335272aa989f33953596608c992c142bc0c1fe0a7cc4c7c9ea2bab63e64a82c442b8854dd2e2f55b63bf532c5282928fd4cd2,
  0x438fe9764865b247ec151b189828977e8fe88834a3a50bf5117ca2c474bf3a8b26b8a915ed74dd923f54735c7c9fa615ec9488a4a7aa365e94715d3378947818,
  0xbc2b4fd1fb4f59a2c9b8a4d1c7d0fed74dc77578a3adeaf475972513721c43a2cfeadd0493a8e5e9428e94951c7720a56c9d5f3310556d6faf8a912799d2479,
  0xc2ba6e638c954c94495f223a2247d4d972c98292246e1e15f477eccd4a9d054c15968d95a2b55e5f91351c7735c3e55e59a2261928ad152f9152f52227cbc4fa,
  0xce5a1ddfa18e6b8fd404ba88a6cb330c947e9e27a88780a661fc3f573333d6ca3f50f4053356c7f2726b9fa15445f21055ccce3a995e888d851b2367e8cb45d3,
  0x11497130128e9393786a22f10ee9bbf412782d1c4799c75962642849ba48f28710d99adf5f4b8fd26c49492a3e0b336388698e8da1c8da3a97414af26e2bcd72,
  0x4d8ee43d1c509a1204774d91e59cdcaf90e264873fa5dfac90ee568776b899bf511ad925898a90ad23c5be027da39dc1fe4ad74d890a4f3949492ca449c45c35,
  0xaea3608f789fe4a494569fc829525694d5b5784795e2087f438f29910ea121ea965947504ad8b0d768e9ba64cba8f252c292ccd3624f332372110e999fd2e264,
  0x93c6ccb5849290a44aa4509662ccfec12373903ed752d495f27e92d4957f1124a2e5ea60949668d715e59a1cff05111
         ]) (by decide +kernel))
        )
       )
       (chk 9 5 2 2 5 16 (p512 [
  0xd512267654e84ca66b962af44cf166382e6de4e9327f4cc9b788b3e2c958ea9526257a75fa2669d2664eb113305e63a56fd49d623f48d1337ea4eb162a960acb,
  0x9b27b631364e9162756b611fa78c966627a949fe6e3d42f93b244b899bc56226d3ad705712e579f25322ece266c993c061a404c50bc7f24a25d8a57be4d38c12,
  0x63ac63249c7c9213e68e93c66023f52746c4dd0156e82c54a4aea74ae8809fe82bd15b62a9451cb531d412f5fab113a7c9e27ac96223c4bd3149d1259489d9e8,
  0x95ea71974ddf25e9cc3f899304b13e54e5b2996632443df27eccd112965bcbd9bc047e8d72d4cd3f5924c9f2b11012c4fd505824c8c97ca9d371b12228e98966,
  0x687a4ea7479051fa4ccceb110599c0464a2296dbc648f1828751e26758d9c4790115d3378b5c66a0a32487ae6626ba9d377f07f53a4e63893a9cb62bd331ea1b,
  0xd1664c9fa4ba94a3a663f873539fac945880a4e87dbc7307f3eaaaaf2d8af2fcb30fd5997e8b12a5b29e2d62260860c15e301338b0d1ca3a4e4328e21a4ec92c,
  0x3f626f92c7055ebdc33485275f249511828994cd250f2fd27e33b5d3764c05368f1113f4575792e28f111112fc973f94749d5f6f31818b054451abd39911494f,
  0x6e2d5330fa5a90d5e0ca1bbdc9498a56e66494c721abc5a859586229296114d2b4d42c9e5faa7648c92f4349252cefd7c8c13c60b331427899a3f49c9ae4f61e,
  0x40e4a5a8f13e532b1172788cd3e511589372e4f126593011117c87c9e305182cd588b13dc88a5cbf80a2c7c9922b95e0f13f8ae9b20a7ca64855896c7b98a164,
  0x8792d88af4
       ]) (by decide +kernel))
      )
     )
    )
    (br 67
     (br 141
      (chk 7 5 3 3 4 13 (p512 [
  0x2c8d2fd3d7aad43ed06024bc932630929a535624c4b16bcf45a84ca83374fcfe4f527011fa0f52598b4b3f6021fb2f9ea9d925042c443c192727162aca9df311,
  0x6c7b162cb19689b1666c7091173436b25711e64902a724e032717a3f89616a368ff6f648852c47f265022148f49cdc35dfa789318490f2c4d79e8fd24e7ed745,
  0x398a67eb2452992930c124d9252a6c4989b60e1e2f67244c44d0f193394ea
      ]) (by decide +kernel))
      (br 101
       (chk 9 5 2 2 5 15 (p512 [
  0x49211478ca538b66ac54a3d4571622f612aeca44153a508f552878a0a86b2450ce57a58bdc2e4f1589297a8937bd1cb5891628b51eb53505922ccc158c062327,
  0x7eb11929d44812b252e07b58919a3d355e1624068e628bd662c46280e20d7a534b157ccc90d1d3e3dcc518290cbc90a7c4098224e323061abd3164f632849619,
  0x23d92f72a6242c97b9aefb18f19828242d77ca0a7a87aaa6479167d1ea931092d71b2d648ade3d979cbdc9e9594f6f72b88cbc5f9922c4bf2e5825e8c93145a9,
  0xa784452990a8a8c8574dd191ef2d1fb45c9dee8f2b14a4952123227b5e66cf8488bd2e4c194c3521325ee4f52195894b1c6298235d7a9c83db1d5358839c8553,
  0x2c751e0a4953d56c9cd3d4724a63aa614a63c869e19258e2e8f057bccc9e8fd4f4cd2c6429484b9e258d8d2988a3235c9ea031156ebebf9051f218f0590bdd19,
  0x15b4a496bc49096978b2492b0a94a8e485114a54758947306446b6a3a1ac5b1be45853db38c7908c73c52d86a028c8c7a390d27490ce4fd27
       ]) (by decide +kernel))
       (br 136
        (br 83
         (chk 7 3 2 2 4 12 (p512 [
  0x9916f57b90d584fb0fd64ca53d0b132406a9bdd8b2f0a25491a2e92f1ea48a5e89bdc9a8b27bc3c94a82fd0c57c983096492f2968ca5694a02fd1fb0943df68f,
  0x1fac525227b0d4a5824cb242c5923f43f50f49d824cb26de2b851cb13258a1929d43603271315ccaefe5308d2753d649f23f43e4fd01b0454aa63
         ]) (by decide +kernel))
         (br 128
          (chk 8 3 2 2 3 13 (p512 [
  0x11479290db5a7c2d562c925a5ed064f7f125629f6414929327b3ed923e4958f750bd4d73ed3e15c2bcae7b59887b24fd3dc324f987a06d7192b914795bd5368f,
  0xca4eb246291b0560dac0fe7bd2c7c9af0f7d864af606314bf2ce4e3d4fb40c879ee81b250517e2bcb9648b12f58b27b59ecb08b96bb2e4bace19c5790d62972b,
  0x265796c324f516329328c93d4b55ca6c608c53dd052c5927a87acdc812c53e8b127598da829294ac988a126d724ea1499648a0a645ca82c97a833a7cb109b284,
  0xf94e44f4f79ba145e93e649
          ]) (by decide +kernel))
          (br 123
           (chk 8 3 2 1 4 14 (p512 [
  0x112f4957af94da4c018f5214a642493b5896a5ebd7d85293a29b25392a4b1458c10cebd0fb5eb5d363146b9945e90654cf411eb6899066bbd4529627da6cf697,
  0xecb08c144bf45e952324b63ebd47aa2d429f10d5e9252732f11e35ca597a1ebd7c892c342961abd78947304f15c9292732f4dd0f7aa6cb5906cbb162732f3c4b,
  0xbe496d613b131ccf664c589eca5938f94c47ca63390bf63978894c4c1122549827b478c93d4f13e47d96a42ac4298f55a8fa2590cb59fc5aa2dae0733d91ef93,
  0x3149d13a4cb244a592fb14a7b1f22f87b3b9ea8b0
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 18 (p512 [
  0xcc3c5c8aa324a5448c94f96a192c13c464accc515eb93e909acbf5623245797eb12d67db147a9f26487da5d8a9925e43cfb6484ddae8e6bbf49898a7ca3d273d,
  0xf67f56ca5dac908114f6459f74ba3c4c4b68e5ac8f57ec72b25ab1ab72f26e5051ebf9af0f6294718aa294a40be43f92244c91a5a8af11253edf321183030bd7,
  0x850fb2c509649097abf65210a4cac43c5fa7d8b16b90aad8fb2f99c6b91664a4a3c4fdb4a623d4f93f6b72f6284d92f4c9f6264fb64ca54747a4c7888f4bd920,
  0x14a3d92b1cd2157ade35d6f4bbf58a12797b24f52125652f7e92f64b147da122330f5bdfab194d6c0ce36912c92f6d624e789f72f1525cb24b10f12c5925f9ea,
  0x63c5055e9294aedac50c198a422e531958a52bcb93ee3243cfb4ad8afd58d1c1729d828af7e9371f2505eb214b4648b13256b271373d92f28e4bc1592589f309,
  0xad37297279299323d6a1edf6f92927d913429fa478849fb1348712c96289d13a5c90c4e8fa7f0a2c244acce93ad64af921230421ae60af124a8290549de24adf,
  0xb93ed252dec912b43e12929f64b56f64b1449509b79051f692982c5788b3d75593ec87c25fab124a4b52b49d251fa4c61292e244adfa1e225a25094
           ]) (by decide +kernel))
          )
         )
        )
        (br 130
         (br 71
          (chk 8 3 2 2 5 13 (p512 [
  0x350fb9be5ee21f4735e029b0af3064e4d90f3158e212c540487a128998ac118afda390314a5793e5eccc608af89b144fa1f01218a53d44364e87a7cada6dee7b,
  0xa7c808b09e2f96486d12278b25faaf0b35e99a4cc932024a612c916640592cd9281a6c2c97ebec1c4813c57a649473ec7e90f609e3334e887a1a89274f12564,
  0x62aa4b516a54b24809121a5824c8917ea9c6b94e35e0244889628a77e831487250c521bf4ba314a94
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 20 (p512 [
  0xf4fb99c642c59278a153a0c55c8d27cb24628c7419f6b11ae3dc5899329b5c3c628bd324b14d8ef0904ddae8e6bc652643c609292e45358dacf90fa39cbd4efd,
  0xc4639664f916c58795328e9eae4c72567dca63227c5c9ecc124abf8f6f91365cac4579361729727c9b9987b304fb62a7b130c914ed61f4f70f1926095b5be521,
  0x548a52c57f2f53b0490889ae53199a7a27caf15eb93169ba3860b1c4b8a564c85ee1dc5eaa69f29489acc972266384b1ee8eaf6288b1f53112b18ea0ca6629ea,
  0x592890d231c5b26d3a7b95344cc71ee9b2e4bf86ccc4093e266a57ab165e43d2b26c4084d88529c344aa0562a0dac648d22ce0612c5b19273cd816ce64096203,
  0xf6b8c54ce730f0a63397a51d3380877629472cd3d24b0127452b14f695c9efe40c89859c9eb72918e25c3f1ee1a242c926e62f70f55e84dbdc66ac502b58f74b,
  0x8bf31c7b85e89e9cee122849ae952fd0a35c8b25cb326e06b11324a9ae59a12588d727459c3481b1e4abd3d84fd8b473169693127a95bc5621a4b162c4c9996,
  0x62bc4669af01a684d966c90b345936f11024cd13b794c8199c4b936cd9cac44ad365990f464ce2c49d434c792af6d6174a912c7aa944e89b1655243d66c91923,
  0x58d4ca9cf5298c8b1316272f1727898e2c501192f51628540d1627c9b62c62b1c58b5cb64c5ee3dd011015f86940d661dd134d85321298dbca919c4eb34c5112,
  0x588892943f22c7b8c87b4b6269d089589525994a7ca26f118a948a72d4b3315276483ea66c93e4c5638f149c548c54f9664ac59b254e73121989669998ac7848,
  0x64c243d9cc62a2693992c707b6499a
          ]) (by decide +kernel))
         )
         (chk 9 4 2 2 6 18 (p512 [
  0xc4c7098d1dfb0f99a745a9823345cb061e43cd721ea527e1a1d4609029f17a78942a589bdc4e90d92c053613b2d25aa2a525161a89a124253d4059278c95f68f,
  0xc52756a53bf43058a80a053e49487b1c9f09f92a5e649258689eabc9f35e26c51092647d5e86d1dd13285522958ef70f52bd0d3153993a1f013d887af4c717a3,
  0x13628a12d5ee245015792b49519126508dafd18b2709384a1a8092b43dfaaf142c764878c4c5a98b0926a64a030d14e2fa5e274a76498ac126a992124c8648be,
  0x2b187e4cf62bc792336f09ba398e5ed6f6299c29cc5b78ce63c3efe4945293eb1a730d3249989c9ae53ccd3d2b98f139790929c671819293d89a332f95bf4499,
  0xa5acbc7a9e3138c9272f54d8087b13f352044f993a39033987a64424578c92753659c3c60a627887d2653a5c93162c4c44e9e3ba2ca2972909627b85ebdc63a5,
  0x1efe672572f16a6094e62a964a4ad2f24492a5eb125e9f90860a5e4b18aa53d9335fc948a563b14f114a588b93c45899efe12ca53db043c54b2f898b50cd96a4,
  0x2cb312a524f6b10ce9f8793327cbfc36033908698a4f94a294ae8b93a564ad0d4651312786a26c92c44364e8985e5ea70a7316fe4f65e24e314b19a85aa6d263,
  0x92ff0d93c943d902648c927e4e4947b91662c9c90cad298490d4f464c26272f1351a4a1629925e9ea31492a4eb116329848c5102f125ef725b27868f74a4c92,
  0x849ee43e024b48b1ef09574f79321a24295d3c86c256221b2744e664ae037f10d324a52d46710d4fbdc788bd3d4f69d14a5a962c58990944d7f958bf2cc629ef,
  0x9d2c513484c53dc87c9c2f562
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 151
      (br 79
       (br 123
        (chk 9 5 2 2 5 16 (p512 [
  0x690d608b5324c52590d3c4cd304b7639b878c85451498e961514f192c2656314bd2b7274349298a98a1b1d0994257a608d7424c1315524248b648c953c467af9,
  0x5c6348f5294d8edce4a222a0dac5b71b5f1e2bc8929f55986a0b7307d86a0b5ba48c9adb571335f1335b98893294f1334c523a55d2d88b5c2d62284b248e9e26,
  0x47527a4a823c58554e7a4f53796b244151d78ac6b71113ab0a1a1638fa427d92160c150d1ae849097aa6f1164cc428b730fe8ea4f5b889fa3c4c53231d66c47b,
  0x3f456cf186a3e84933266935358c14788fd41692928bb3ec7d8ce5d8a94170ab4b242b489789fab110935cf55ea6d8217cc126ca0a94425579c96a93bd44e6ae,
  0x9454863e51490b14f595858e3e8f51456a3ef149d0d9e8d73c69211e60a5b5b23b494ae720f5b0a8b091415158228b0956bc44ceb74924e95ce57a4352b48499,
  0x13756ca986a7af127281bd425cc5849ea993f42b53390
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 16 (p512 [
  0xf3317b515927e8fd2cccb267531cd2ecb9216b9312136356ca585899ccbb18892744493a791fab164cdc7ea9c8d9054c9fad7889451e25ee12c9266d729e3b1f,
  0x2c509486b6a2a9c54eb6a69eac582b24b09e23c532335192327d8973da970d27a8c942f160905a2be4465092ed824c87ce0545504f1828f92ab611f2f18eaf64,
  0x334aef94754e3f422de22dbe5ae1326597af91533f8b0be6b6a718a5eb5df62d28985863a8cc4ccb7cd5e3614e56b34b4aaa8c9f6304ad3c45299a2953a43244,
  0x212a28d7868f911ea2bd59258c9d03111aba4f1b53cf418a64ac4bb0a9306aa9c976f9475e2050bc5f35d30ab48fd0f81dc2429876fd265f36715d2e1faa2916,
  0xa2f5054baee222b2fd424d70a92c492bf5e2a281268362c266e6bcacfb23a86a8a41519505765850d51563274b5f20f919262c156995d5d672222575759e8afd,
  0x1644bb316127d9ea0bb19de244cbb19d9223af15146494a9735d635759c0f1ada3e12a08cb265625dc9e0a56cf12ae989f68da26c91057e9e220b57adac4649f,
  0x2ecf91e284c344e54f82ac24266f2b15782a3a424f19bd8cfb07daf278a23052561aa49053d57a1f7053356221ac1265f3270f
        ]) (by decide +kernel))
       )
       (br 73
        (br 136
         (chk 8 5 3 3 4 17 (p512 [
  0xf67a230652257acb14e52a0c2e7252c65d9ae9cdad7a9b7c84dc74bb18e65a7a56b2464bd43f53d64a9d6af70f53f4b1576c63d6728d9055395535ca7ad9f71f,
  0xc59bc24fb7c8f94b5ae1fa7cd5d0346d4f3d1f612f733ee9220b49b4a7a424f598826d327d9e34928b25105a4a4b695e9694c48929286a4af13f5621953d29c2,
  0x5c9e44ca1a7d95d3edfa78a132115a548da3c9459098aa7648c51218690956890c358a25d3a224c578a63050c962a1278bf56329192b38789fb573eeb606597e,
  0xa9a9c53a9284c9c324f95397efb18e84895c25257a8f53ed3f2d29fa329978892d7498c2481a4e8491e2e4a963dac124fd4b8fe63a068b3ec4d8cb26d524e845,
  0x9bd04b542490a728e96b572c2
         ]) (by decide +kernel))
         (br 124
          (chk 9 5 3 2 6 21 (p512 [
  0xac833d4fb49d4a9984a3c8e9625252164886a4abb24a8e9624950d50a6d7a253573c5452532115ba4a63092af194f656fd262475317ea3231d7f18ea7b2e671b,
  0xbda4cccc54a42e4f12857a649f6cb868cd4b4f10cb31cb99494ea525ac98c895af4c90f6c51eebb28a15c7317a47592431edee7db2c3c63a9ca56929392eed64,
  0x27125849aef75e8cd2d5210b0ae49d31e428c9293153d9392b495e30527a50a629296a4753920c7d62c2562991725a952988cb3dd9235cc729ccb4c54a2d42d4,
  0xe5263a67210ab8fe99a7b615047d334e2988c750c258a4644c60a99a32b9788cd5a86bccc18a92d5e129ccac84a667d93d1770911d9497719529292e4f131ed7,
  0xc972fe6f0912e2ed391e2509231d1225da566ba0b255e9254cc435095eb1c415095e99a7f58898a131d2d49ec3592f74641aebd4bbec8e8894259a7d9520b0ca,
  0x9cb5c9084595
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 19 (p512 [
  0x84637e932cd0da849525a8669ae89294a90e65ca5e42335394651f06709172639318e98b214c8b54247bcc51e47c913147da3e1cd8b2923c90b1d457eb254f05,
  0x12c94788fa5c4ba075717648bdc96b1c5c912b50989e3294ccf78e9318f8c98caf418a9ecac98bdd2e1c4834658e19cf14dac5fa2732912186a8a24f5b4fe524,
  0xd71167da124c8d76597e63b15623353109edad338e9318fbc466c6455e6252c2452a624a64a56852a62cb19c9b0b636b5c999eec78e9338fa321e2a52ae7bcc6,
  0xbdc23f2926684b255a5ea5cbf31c7ba4e5f92547d09a98763dd9663955425214951f4cbc40b663c75ee3c45f9f9251327dca53d938c9264649e3291e264c7e42,
  0x566d854124e4351958c93d5ec247d2da0d6c64a3a8ccfc31c62d5e129fa733126693a1a9f90da08a54fd094c9274359640e6256d332b63ef15e8990f61b5365e,
  0xb2ae86a324a4f7436434f07d5c8f1569522b47d2e495da53162c252e1967dc845b2442faae5ad2e19d36ad6b92d275333dc4aaa436ad4536671f63919272848a,
  0xea37311ee3c4b556a367ea3231c94cac9b31606f5097569037a9191f70346dfa0daa14c51ea709d2d5ee5d890a7a8fa6486a3e49c3b46489908b948ccc275736,
  0x852ec8f26c819ee99ab68690910b5b4b937494b084da7290e46669ec3503a6bc4929ee4cd1fa6ab64dcc753632fd2364955578a333f2069
          ]) (by decide +kernel))
         )
        )
        (br 123
         (chk 8 4 2 2 5 18 (p512 [
  0x5ac516c719a13d7ca948689d789fa7ac44811052361a4090d88a3f391823e496c454a5853750b5d7a3f46686587e726bc1498942424a14b91d485056bbe5629b,
  0x5b20d5b05142304c54b54a2ed520da3fd6c8356c459226e4ca8448aa46b99a2a67a49d12c90bd35d6122488ac244b2596a57ca3c6ba3e1523c4c556c76b64186,
  0xd7589530cb314ad64854b24b17c92c828a53e9f6d741a5c9c9ae2a4489eaadb58d75284ba44a513965bd4849f6fd8893312e65c24fb3f43d552262cb52a3e23f,
  0xad238ad8690247c954ec149e8475693b1115a7e83ebc49149d1f8287d5ae22bdad81f4e6ad2ec4455a6b93abd298fd414cd7d8ad49c888c94155a471327da22,
  0x15382a228315cbd039c149d6499a15250c75217c99747e221835ae0ac92841f54af912710c3645c442e2d6c92d6bd1e31f238c52ecfd
         ]) (by decide +kernel))
         (chk 9 5 3 2 4 16 (p512 [
  0xd48dd55928ec466e3251d4149ca3741494b9925504a0a5ebf4b6b909264c51aeb1262829634b46c4158a4ea3a2249764909588dc5355b1e28f1729b82ccd8f1f,
  0x4a3c4f964905658f9142299964bb25760bd9cc14929f30920b1d62a3c58ad617976bf938bf9ea4e8f5294b97c89d225932763ccca08c9556665148d985495453,
  0x8e8f13f5f2c91762c45dd9d2e5f99c5a53f4b8259835556b89a5df31bab83aaf4172ad82b24414f9648ad32d7abb1053e5921e3053e57ac5099829f231582b11,
  0x44458cdcbd8cf1335cfb11d4b966435091f2849629719d772764cf4bf9457ea5a2644ebf5f23f4aaaf4aabe5f64fc8e976a55acb11762ed7a58be486a7e9690d,
  0x8f1127ada647f49421b277c86778aec939f6515097aa5a1f3552ec9d78b157a2ec4c97e6bc9c419362752e3e66e6b85793bc4204a542a8a65b34416aafd58909,
  0xb9ae639253eea7112aa44cfead87f3160a52525888a120ad75d9493152522cbb64bc4495373391d4355b4c54f4651b4b87f56d8efd58ca4224b9444cb5d9ea62,
  0xcebb2ae9389749e72aa889a5d5b177278ea6e6b898c25253ec5dc4e22c56483fbed4f49444d2733952cd13290a36f912e28b1d183397c8add5d3749cc764c244,
  0x3fa6447607251fa84aaa6b8672ccbfb59272267f8286bbed394252588b14899138291335e22283054264ebb5e89b3f44b98e7f10c41626ad8994264e25c8cc9e,
  0x5ad094362207c8f64d5c8ea224b505869f72710a6591b49d82548fd5c93749cd731c5faaa6ba8484bd4cb628bb10c7f17685242f54e89fd6c599ae23d05446b6,
  0x3d57a64a5cc70bb35d7a35df2
         ]) (by decide +kernel))
        )
       )
      )
      (br 79
       (br 141
        (chk 8 3 2 2 4 17 (p512 [
  0xdc97628a799cc15a97c3485e98a66d3d1965a4c0ef134a91e49a7449a820d24896e2629a9df3331ea788fd3c562898fd0f1b7cf5210fd9ea42aaabf3749d931f,
  0x6ef535d012261fc93808d72134d4c562535765fd6b43d4ec988cf414d2e1970144c89921a7a7aa0aab4d09b809ea89cc452a9eae12a4b91f13404cb1628094f1,
  0x2216a912fcf52829c9923d4cd609e45155d5aa834919a58a925fa9c5fa4df32712119cb349c5150a97808b4a43012ed13435e2226f1525ea21b5744d0f989372,
  0x94e3391e3db34af49be45e97e3254e566ff111264b93166a42434fe14c3493a7d19249ad464b046692a8f102997c8a5ad541132bf88cdcb7a423fa22d70b1326,
  0x19f484c1a9e97166a70a096abba781823b53e2c66b2cf207d4b
        ]) (by decide +kernel))
        (br 71
         (br 124
          (chk 9 4 3 2 5 17 (p512 [
  0x2a330d608c143cc54e43149ec3e3a92982f749e222570f4253301110d7645c9d9a16c22e26958b61dd842cc0f1f626879338c95795d141d8fb0d16a66a4dfaa7,
  0x8a5a9232717a4249b8ec3e2224abd2d4c11822d64a9b2124d96a45c454af727a8c93d5150d84842656935258a07d92a6d92c249d43c256132721f191f6294539,
  0x49c9425582388cd48932fd5e862b35251f48b3044c9829b5a845b24c5132bd18230522b55086f24c9d1ae39b14b51764da56c1548a927462cc51d122b518a4ea,
  0xc0487a1a80925265094a81aa5542bb15d848952fa92c56090188c9c4ad8209966d245f6293a64884a4ac119a60bf52a2132744c1ccde2e8915d9133d94717536,
  0xb374e56180cac6b8c14150f80bec86a0a5a8852a45996ac98086f3d5090915a8a659942c95d997435014743986d4cd4a6bc158a25466a1e9aa72434cd325354e,
  0x52ecc52d5fa9d1823051927a8cabafd4e68a3f47aa329ed1462a030dab89eb14fd9ba230f092bc4fdaba1e28a78c251144ca3aaf7b43c66ab3376291d43c8799,
  0x335093c6df471226689299e127917cb98f198a3ac50a96b8ee3c8a
          ]) (by decide +kernel))
          (chk 9 5 2 2 6 17 (p512 [
  0x44fb1fa7ac4d12152499ec8b2747898a8952bdc8f8a5296b356e4e474a544d414adfa474f71537a94b058791f1e5132a46d0c54f460aeea6a2c14fd84a9e22c9,
  0x4747cee28b1f51d01939276b880c9d4787c1466e964f547226ae2851f3b96f6b93b1312d899ae7d93744e626089bab6a29227b939310fba6ab4a18f8a094cd72,
  0x262a535e0acb14a5987b266a566bf45d8f1505692cdfb130ad52bdc4e98a8f91947d497e99655ca749d6643ccd44cf798ce63a3c43baed013f47ea034b2740dd,
  0x51f60c3c92a8a5bc698ca7249bf54e2244c63e939e219b1f8492b9caaec118a9cbf5ee1e3053348ca8278a94b4a8a489473348fc061278acd311ea26687bd509,
  0xa65a3e51d3da6c664e49d0f32d1915749c676088959b34ab87b3ba6e0207f1324d196b8adc643161b3919a529254891f3689396cbb3eea6a2c244ad13294959a,
  0x718ad789c447e9f64cde2314a5c7cfb43c93b290fab8336de9d24cc519a3e9228909d89a3e87e6c5a90f62a67573b9335a46297629596585830916799a8f3915,
  0xadbc46f2718ad78291f3c52722449cd74c8893e9f618a7ad34ba499ec8ea5afd21a1edea4487ac25faa57b8628bb1e477abd1c7e896bc4fd086a5a687b246b6f,
  0x3113248887595d8c12cd3a49493accba3d464deac14c66a49925119a9bd5130121243d1f7aa967e8f1224788f53ceb4404c595a0757296404c5ab9dca39e2628,
  0x37ce4a51821dd273de8232c98ce4fd99bc451d663c4910eefd629ee2952613535608b3166fd11f3dd8281969a2bd5130924e2669393a6f24d769e8fd8fc64549,
  0xeea393a6f35c1ef0f
          ]) (by decide +kernel))
         )
         (br 143
          (chk 9 5 2 2 4 17 (p512 [
  0xe9216ba5c5789d35c92a1a2ff67c5a228ca134d2126bd6d92305e3278289b9aec91e2424f1939af0528a78cf63a0af90b5cb0a4b273f44ca124ce4a7eaf59acb,
  0xce3c5136b897b3ded330acc960a1671156c88b0466534649eb11b3c9efe7b1e24c52735d629e8adbc43c64b0d24e4ba75923c44c5e2262f148696d7212999095,
  0x4157a17b057b860a3ac92f64f251ee9ca7a18af126e78af6223dd6f25e0a43cb148478c164f0916f27b1d6481e311338fec913a90c15ee24a60b264efbc99090,
  0x6ad8ec34a77f1624e9ee2674d7e8b34c53221a5293a6bb2456893b24f54ea12399e32510f4ea8a78bf60a3f51d4e4305e31118219c57a428ea22d71fa90cdd92,
  0x2a2a7492bc44ea4a788a735dfb6f28a730e651cd77894729d3a13ac993c44828e6414b120b274e9114c4bd78c7464858c864a429e22d5211e280c9541888598b,
  0xb11494608f749c9392f4522321788fb09b789eb112066ec922228a7dc45e20f17b963119baf47e98a1fb4d1fb1d6492714749e235b28f31788a2c14e65343f64,
  0x18
          ]) (by decide +kernel))
          (br 136
           (br 123
            (chk 8 4 2 2 5 14 (p512 [
  0xc50f7de4c7ea0257d3726f6b4b8fd52887a65eb1d1eb25212a2abb275e892b14bd296326629aa3b0d182812742f4c19b9024ec3c84a1a96aba274a641c9df27b,
  0xea9d8785a98a6b8f115b37275936b4164e53103789fa1af1d2c441513475f6a0c3460941484fb62905294c156bc4aba82314a67312252a759243d690f1849013,
  0x1e938d71772744c5ac4b49cca49d137a9214b67aa520a7aa1b31648fc609926b83ea12c518ab50a73ee3a988713c49d0fb244b8f592a5abd8988125a60993371,
  0x26c9321293be42fb249384ddac9316c8b428bd3d4c94c87d192a515d5af104dbec8b9b931137033e6ae7324e294f1305f2812
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 20 (p512 [
  0x7193034e4fd9585ea0a64a7af52b23ca0aaf878ae96abd47462a1a4349d64c14829f27916a324b52f61a3e4b5408c94eac435d925f886be4c9588f9a5b064f01,
  0x8a7b7ca74958f5214b187a1254d0d5ad09938629f639be4c91823e94a58cbf7ca768e2428494587a56c923a3993a86be67aa725a2bd59474794f4bf818c95853,
  0xf4788b4bec44e8e62bd462bf57a3ecf11033ba4e44c62a3256c9e0a305fb470fb44d1d305e28791325dfb3d6484ca26c52c47da1e938f53147d4cafc938fb44d,
  0x87cbc6568c90d98bf5622050d1e27edbc609fb0309978cac409ccab97e484fd426262ce062cc8140e8b475d87ca426487e658fd58cdc909f6659625dabb4587c,
  0xbbe64a5fa5a5ebc42d6af0d898789924197f212f4bdc4e56434495e2c982a0628a8ec4d2b182a69f68e8a2a0df218af164c247d8c9475f3211362f69b032267c,
  0xd8c9484fd588571213f85cbfbdcac41873598c93169a2ecc560c0c3e57e92905474ad2f4bf58c9de243d0321ebf21e90892bed2b788cb40ac66f472c629615e6,
  0x2531b39213c509abc4c9aa5a4866ea9abf2b0bf2f4c99bc3c7c8bb5f90d3c5620870982c9c424fb7c87ac9519398a6b245fa92f918b2146464a431d212648995,
  0x4843
            ]) (by decide +kernel))
           )
           (br 101
            (chk 8 3 2 1 6 13 (p512 [
  0xccc8ea1e9991d309f64ccfb4661a4e51d505e284af4485256498a43444a4c8166895a7af18493d51c893c55eb1064c94fb8c98a7a899b25194f61a40a960b27,
  0x8b050f192c644760a8c8f94168b7ba383c612f9024d06f984cf5479bcac2b562486027a857a74436432515efb424929e28ca133d0c578862bc5214b9213c5126,
  0x474f93e91d84c36ae3d4669fa55d193f67a334930a918e433d534fd62be66f0f21e848484c162a63053e6023c449613052427ac767a4753d6b8f90536432578a,
  0x14a435f2b3b5c2fe3a82d1c3f9212428ea1b3d51df337099be50520a9da28809018493b45057adb16
            ]) (by decide +kernel))
            (br 61
             (chk 9 5 2 2 5 14 (p512 [
  0x5cf75e8952cd629d8292d193191767319a5997a2ec32b2af792864bde5a8cc345098a1dd559e8773168e6bbc4434c18987d4a966495ae9d0f74f56296cddf2fd,
  0x64a12c582ab63b391ee4ba022ec19a2dd3e07013dc58a42c5a68fb598a126e661ef3343d2d28e4cc3bd1cd789bc456a667baaec9d1478a322b5163154a254b33,
  0x9292589ab49092734a06c1628bd1e286891274f59994d336421452460ab9c34a2c850f938fb96b05f2334829929d10d495e23ddea1ee84a66c924e525ee972cc,
  0x1f6912bc9b99927425ee113a39eec928ebd182495ef27788993dc930d72b64e89a4abd7a8a3a12b12eca28ef0f13192bdc7b8f76b967276692110d2c4f190a12,
  0xe122529eb194364e295ee9d24e1ae6f315134e9e2997c89321a80886bc476b13142a50d78a741e284b24bf3169a59c1449e122ede23259a998ec944e8c15d909,
  0xd4a560966ad86864a8f13058bc626819dc296428c88cb057a35cb319a59ab49958c9c6697af74e9371e29bc9c84bdd131337ba029b89135ca593c343c4a589a6,
  0x8a869e45f3de1e0cf0f3ec6299ab0c853323287a1a848e64650943deb270fb809772da6be4a4a4e4da06212c11f41b47e2c92a60ab56212799b2452992a90c94,
  0x130f13a7890d09586ccd09adb272724e90b1486a9e3d49b99a123dd017d889a1b3106bb261aa2c8466c9cf158d34274cd908a2c64f14dc99c3509939137b9412,
  0x14728a22e1a6bc4d21266f71164ca
             ]) (by decide +kernel))
             (br 142
              (chk 8 3 2 1 4 12 (p512 [
  0x94f13e9473dd2a204a2ac29d6294df2fd0f1a38f12269394c99bf52e92a6214533d1c5f55c3eeb67e9ee97828f11134cede2ce8a4c5e22667bc4d0f33bf5f339,
  0x8884cddee9993a3dd331ee8199d2e145abc0d662c4989f6629aea516d4c6aef711998cce0a424cd1cc50a66f11ee18af7409e2abcdc829622c417e27338c9ee4,
  0x24ea3a7a5398ac92f49e8f1435626286782acc5e8c59b99a788f164a649b9e25
              ]) (by decide +kernel))
              (br 124
               (chk 9 5 2 2 5 18 (p512 [
  0xcd6d534629ee8187858c063337608b7d5c5992a50ac424b6f2fa92c50c192a9eb1cac18a5dc952b89887c652b334c54092b39d148c8cd1ee9ec251995cddfa67,
  0x6241cf4aaa7b4527537197999ee95dae1efd28e32a3278862d5c82c9c1b6326299a315ea81256314f74ce4e26c296af2b898b18cbc449cfb484d2588c5254a12,
  0x8cc949585b4ae027bd5e6ec113586a4222c7bd244594e4d95c7b8becbdbc5d91653c7bb5c7ba54bf5708b629377f8993d1765268ef13dc9ea8f45959199b8a0a,
  0xcf73496b16a5f525ea2146922d2552c343250186966134a55a9cc5167a19abb22e1a95945435093d69a4cd473de728118a7b8f73ec8b86a32f19392b49cfb21a,
  0x690bdc4bbee6628b493ec18a53cf45f406ae3b2aa73958a0a12aad149ac34629f6b7a1b6b8797f51442c64b59667dc3c669222440f9bc35cb331a9335428cd2f,
  0x485190fb84cdcf11ea8c82f9f7215bd3a868d726de20f1a48bf254844d8b
               ]) (by decide +kernel))
               (chk 9 4 2 2 5 16 (p512 [
  0x35016091362bc44ba566b8f133af4898730f1b7aaf1324b27a38f12cf273ee66c99c9314243053aa294eb114ec516f89a12a289ac4d933d12e33a8a7dccdfb7f,
  0xfb80a7a3ee6651cfb4ce4ec9a68a54c50d0f11cd0d60b24326428993344e1a2cc9b7894c3358230493568c144d036499e4a49c4e84b204bb0fc6793a26cd24a4,
  0x3eaaa6292b25d33485e2988ad4eac4a29e299af5fb572625d98a2b66651d134ad338c8b540e1a3150390886ccd4112d2b64c3b9384eaa6cd256f123290a567d8,
  0x760cc4a6bd12a409e2629610fc586fb2153d134661a43466a126bb04339ae97302b7a4f5b568649e36992843552a98cec926662b19c95527a7baa7691e290d34,
  0x466a1256932b1182528a524d62232c92f52d4ccf744cf129a7449d131927b8fd830d92890bdc7ba124bab498c945a6ce899ef331e24ad1325b5b5a5194944054,
  0x354d4525b0d878f143d092f2879e2a0a12b12f64e2021fb3443e1aa294a3984e94e45c35451fb2467908baa4299aa6c92f4b3a4284d149ec363244d012b452b1,
  0x49d3143d2124293a62b11e22f5ee8092149d6251d533c47d9ef2760ce49384cc851358c944cc84a6299ac52d13a589aebd8991
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 141
        (chk 7 4 2 1 5 12 (p512 [
  0xf48462eae9394e2325e98f3137ac652127314764d94ecd1364aa3c322bf5ea645f85758992cb80be480a4e26eb131d360d8cb5d55f15f8fc853d6485faf5f311,
  0x12624c465a5ca7ab98e9bc845392e938a99ff1ea2cf410d11a752e255210beb1315962d28ca1eb1639363163b43d5716cab95d4e32c4ba94a749c538992f612b,
  0x1010971dabe4dcfc53a07311e27e98e3f4f19486f14298b3602b
        ]) (by decide +kernel))
        (br 136
         (chk 9 4 2 2 4 16 (p512 [
  0x7eb58ca436b07f31d928b0335897ec517b2bcce47a7f2b0b13dd7a485ea42525628af3dcce47c9c3ca422664e9591ea716213758a7a47c752d87a7e95bee8ef9,
  0x4295b2c8b29d625f9214b55723d7f29c2c4a723d8a5ec3c4858afb9e88795d5153933996b14b60217332d8b8ea4abd7b832612aebdcaec04b6931525625f9ea1,
  0x78c258a3dc5ca7e449dcaf21a44a9c4654a448f6c70ce97103a39477d87d2851f3ed32a0bc4538897d83f1ed5e4863a29c9728305528b931d214e612c57eac42,
  0x9ec578ce56d3fafa5c20ab956a24458891127b26c4bab592a578881a4f0d2d4b910f40e722e68b011965e88532c819ecfa4ad0d40cfb45bc45c8971126494b5b,
  0xca1347314f63dd3da0bf50590b244d8fb26d3a3eca526c8935e8e1369d294d7658a535d0a515394248556822ca9aea7465ad60220a5ea067d8ae40cfb15d5f9f,
  0x5916c58897dcc48fa5c9894157c7e47a9dee1af0f21e84cc495a3a55d1d1ee9a989317ba0b479e886932a523a92ab4c51693399655ccb3ef363dcc58e9034744,
  0xee9778bec49dee8287b5f8bf3f45d62881a3e7b4fc5fbede21b14556d0147d6735c9cacefb11f84a9ea64fc7ad0431e7e65d7c9f8fb9ba024fd27c4b37471426,
  0x13125c93a4a7b1252d5ee9ec74938b9586029ed04a097ec52565863a3dd3227b2b49e82f128e5f94714a5169af74f45f8b4c75
         ]) (by decide +kernel))
         (br 124
          (br 71
           (chk 8 5 2 2 4 13 (p512 [
  0x22856a2bcb9286124c4a1092a83059498b2b142f74c91d4646b93d53cac4e91d37a1af76499717a62866a6e57a093150c3c19b1d4668e324733c4de53cad4afd,
  0x8f39879452529bc3d2520282c649b9eb09958a3c3c465099587b9bd6f4de1ea912aa1648bd3245751c4c4a18ea332b2124a4c5a09430f529012730f4ddf6cb17,
  0xb19089378af0d12a98c244b49e9431d0df0d9393128612c9176f121a84877225925283c6c250c250195b142ba8e50501285190958c8ac9ee6f9ed5c639eeaba,
  0x54c05312843ca
           ]) (by decide +kernel))
           (chk 9 5 3 3 6 16 (p512 [
  0xc6520de92ac67a2d57ba38cd05d4a2852ecb9590f4341fcd787a3aa5095a92cb5ca7a86b244366e13294a850da490f07f266125aa86564356124b4999af5eefd,
  0xb629e8b195883bd6c58aaf2920c66a3a474c752942cb6293714a589422f5735721278cf4989422bef74708304b5c95ea7588a73c4bb20d4ac516228428531aba,
  0x8ccdc7894a94a5aa28649524cc85254652d80d1e56cb04eae66251c5794b2929d9a0cb37a8e33af52a1aec932cb94c67a31d372624359b293244a4b966992254,
  0xa84b517a9299f62890a3b09494ae5aac45c9526b84e4bb245aa4a84824653094ba94909391ea2158a6f94aa74f06f5adfc878b51725fa94bd26aa6c3c58a2cae,
  0x25a89e525ee3dc7121b2925290a62cd1ae848fac558813c3593390b9434de15d7ea58790d17a848c5286ba5c68a8ca6a98a5a232629165295eaf0f9b86f35c2b,
  0x2d1c508b931cde4168f4f7b92d3dc5bd627bb1c8cc34a39018c9ef45232265ae4750d5096a4653da29294649e8b58c921a7b34c5589195bc3fd15935718eac8f,
  0x424638e65d93b273dc12af73eca984a028ca4e6714e6389bc25013ecf6c53c427321496ce3bb1e2c5014168e4845ac9484a433917a98a1a2967b571858
           ]) (by decide +kernel))
          )
          (br 130
           (br 126
            (chk 8 4 2 1 4 13 (p512 [
  0x90ce1f4f644b345794ec52067ba3e974091f5549c92e8fb158e0da7731c974eac495ad69e88f98b3f9292b45a66575414cd7a4ac51d4149656c555463c7d62f1,
  0x531966848d844ca1331628c546491a0af48f8fa47e6a2ca321f4ad9096d25c7b4649a88b310f64baaf216693155c95a8f1d47c4ba9c5392eabc858a1ee53cfc8,
  0x2948c8c5244972054d8e93f536065743dcfc84d163f610a512ecb8e8c54a606292f79995b4fc9d31cc49ee3f210a523e849ecb5b083d95eb9494989c44c6
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 17 (p512 [
  0xa4947ba1331087a8e22cb4f19881e4c64a56a731d10998862a964a56a72494cb24a65d9512690714045494acb2b64e31c7f32e3e17acb7b899a02cb879ed928f,
  0x271aeafa74a964a5c7ba563dd2b1ee95b34c55897a55cf71eeab9bd4731e1f3165ce495909b095b4ae721c4f552899314f54485491298c0454c264a152f53c55,
  0x1473b9032712ec92f4c520693bc5627b29a7bab65346719abb588fd5a3c47da92334f73ee428cac52728e7da4e18a849f6b1a692b43cbd465ae8923249eb64ad,
  0x499a134d8fb252ecb0af1ef031ee81cc4f6232d7192a72bc8cab64746f5888356d9297093c25012a5ea4351d7885b0fe999eef115eafab64a52f216494d1030f,
  0x22c5451313159b57878f73d4f149e12772ae1b43cb2642969295be1ed7448cd2be9d3d437abf57057d310de171af2ed01378ceae63def1d21319958a6cce4e4c,
  0xa86766b5ca0b1d4a32480993212430924264a8e4a50d26a86a8f832feae63c3c87a565287b0e2691627f35d92f70c97bbec7b97a485ae63c7e623c4172b13d64,
  0xfd7a3346acc5325039092af11924a4c93da9b0d17636a7562ad0f72430f1253ecef2766878c9d1f628f72661de8f271af1f312b7a1a5d8f30f6494133449e427,
  0x424f50ce4ad927315e5fa7427454c7cf6c7136136af2ed92f113f3f95e2bd4a5387b448579ee424
            ]) (by decide +kernel))
           )
           (chk 8 4 2 1 4 14 (p512 [
  0x240478cc50f424fd29642cb1ea1ee90bf4f11ee9090378cfc81cc45495af53dce4818f5424f647cf72068f99dfa49c7aa6e93abe9c89935c6fa690d98bdd9697,
  0x3a668f9093c4939e33d2c69a6388fa5253c249fc0d0d14e29cc77eac48ccf54a40e632521e3f9ae3d509515ee4a8fd4a509254b1528f11e24050da6ac2f72c66,
  0x284af2c28c91f6ba944d8ef3f11952a9c31d4a9f8a553bdc628f152a7e2858e27e1b2d54e5b5617bac43ecc55256d5292b9fc846ba4ea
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
  (br 85
   (br 139
    (br 143
     (chk 7 5 2 2 5 9 (p512 [
  0xd90a5c1b52178853b04c9475fa1fa78d16de182678a74d9aeb1476c64f0ae6b837b5c52a5e96bd81cede972be120af80d3451e637b909053251d50531315eecb,
  0x399dc899ae848e61f20231539272acdedfa48d094c5e209a52b14f
     ]) (by decide +kernel))
     (br 141
      (chk 8 4 2 1 4 14 (p512 [
  0xe95c92ab29e8f94953d428bd7e9fc7ca9c7e9319ea4d0e26257c9462d14f92d64219efd15e868bd7ea143c61aad1333d4a8c53c48495ea99524ea8a90cf63b01,
  0x7553495923f491a6e92b2492bc4929fac5a58ad176bcc959f176539272be4b4b24b3d2961734b25e6e92bf47e9374959214ccb62d15624f492bf45645d2c64a9,
  0xb14848495e4e94a2c49f54d66212a0dfd37aab24d719e324992553e4452158864c8cc1a0b14435452
      ]) (by decide +kernel))
      sub_0
     )
    )
    (br 141
     (chk 9 5 2 2 4 18 (p512 [
  0xd6be98c7456c46523d4d727d278f9214f51f2431d1928eca449696a7a7a25d4b4f49593c059e4846296ab118a9511d24d8a60ca5012e648c86d660294c9df2a7,
  0x6aa697a7727c64962a0a5c4f7fa7e30aff16acf93864bf4f59b87a94d6ba96afbfcdf1f2963f4b31fa35276463f63a9091d2626b90f1113688a4e7a57c7e9ea3,
  0x4e87c9114fdad664f56fb99fc4b8b91f29d4da4e025648ea42fd08ea4a1bab4fd64a227c8b36285c922b118a951ac042135548d017ecf59f372822834d4c5921,
  0x5e33d306789f22eaa592eb14f4f1b986f1ed679767c9c2c5233d493475925042654188a46f909d9eab2a5887b58b516b5d4752d7c850622bd314af6f1f2a787d,
  0x818af92c4c912e399ae23b9aee965ad264748e9ea994243e563979489d31480aec4f24cb5982a68f55da4649b267a0b54955980a1a950a62f8f93793e4bac45a,
  0x7bd652c714f3d5fe8e9623c4f512f6f1eb4f2f5762b85ccf13f576ff32652d716a52d4f2425887d17c6fb9aedfe8e86d43d930121235cc5434572990d44523ac,
  0x2c7eacaaca437f67921132f5465091eb1d2828492d7ca3b292121990d4db3e9e9718a4889e232ff485137e89352c9b0a164dcc24d7a87a5a7e8c58ebe44c4c93,
  0x1134c456bfc2ec6f4d4937c93f7fca427d821a43997278c24ff29b3c64997a68c5282bfa12fd3d5fe324f58e854927314fc4c9f27a8c584c4e52152b1264955
     ]) (by decide +kernel))
     (br 101
      sub_1
      sub_2
     )
    )
   )
   (br 139
    (br 141
     (br 153
      (chk 8 4 2 2 5 15 (p512 [
  0xc3498a42f9abdfc6073eb0ada07e9821bc3536f90d6d571b7f62ed6c79233f498ad6cd0c55794e24c87a5a91b24ff4d88765cf44b59566996b0aeab5e7edf97,
  0xf4f16792f7c97b63498a6d8b5f4646aa9ada6c25a6de2c2c93fc9e9fe84cc47f9facf2aabaa5e80be6a64f43e44db052f536593105ecc63b0121280bc4fd0bda,
  0xfa5e99a43e121fab115acd64dd4406624353148559b0955568aac34ff40484a02bd5f90d21b0129afdb6d5c56b0ab4e3cb4a624f4fd2b456a5ec16487edc5fe3,
  0xcad84cd19abd3e6bb4128298a03591
      ]) (by decide +kernel))
      sub_3
     )
     (br 151
      sub_4
      sub_5
     )
    )
    (br 103
     (br 151
      sub_6
      sub_7
     )
     (br 121
      sub_8
      sub_9
     )
    )
   )
  )

end OMA.W315_119_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.W315_119_H4_R1_H1.closed_to_goal
    OMA.W315_119_H4_R1_H1.init_r_bits
    OMA.W315_119_H4_R1_H1.init_b_bits
    OMA.W315_119_H4_R1_H1.main_closed
