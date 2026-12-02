import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H2_R1_H3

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 135 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153 ∨ x.val = 157)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp hb153_hyp hb157_hyp hr135_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr106 | hr119 | hr135 | hr217
    · dsimp only at hr106; subst hr106; exact hr106_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr135; subst hr135; exact hr135_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb120 | hb153 | hb157
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb120; subst hb120; exact hb120_hyp
    · dsimp only at hb153; subst hb153; exact hb153_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp

private def rootR : Nat := 0x2000000000000000000008000800400000000000000000000000000
private def rootB : Nat := 0x22000000017ff000000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 135 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153 ∨ x.val = 157 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x200000000000000000000a000800400000000200000000000000000, 0x22000000017ff000000000080000000000000000) :=
  (br 129
   (chk 8 4 3 2 4 18 (p512 [
  0x330d6e30cce2dceea31662ccfe34461b046196e51963197a8f51ccc3488c34a4f5528b72cc5b9664bc75723cc4187ab456249adc972cd5e5351912a94c45aea9,
  0xc52213ad730d4a17d7e4a42b9d4b2ad264ab28c9622c532f530d5e1eb392d4d70ae3e8da89315722ee37986d751cab166972fe9ec115e6184fca2d2eee91a0cb,
  0xb14151eb50f56183689d92acc5bad5ae2f8f54b8b12547a8d23147b2d1862fa7422461828d73c9b51e09d4a96255adc5f1866ba3c973e855adc30cf53c92a8f2,
  0xcf97e9307e49519474f55bac4499863f9ae8a87524cba14ab71fc5bb5d2a5751d3d5625fa448a8b7c196615ab72cd5629f3f48e0224b21829217993f0eaacc44,
  0x952944164242b24479e6a12e4255a2409924b8a6a4721215154c9d42b8ee6b9fc2de86599052e499
   ]) (by decide +kernel))
   (br 87
    (chk 9 3 2 2 5 18 (p512 [
  0xe1a23f23cf31a27c90a5cbdd2a730932d56e4197e6096620de6971f21ae599d42e9fcf230cb75360a1d4b33cd2a2e51935ca1468223432f96ec31ae937b962a9,
  0xc3f31de60991f94ec735cf622ef327a5cc151107e7b8a8b549acc4acf91263a9ae8e9e6424952b829058a8c33ccab1e6a717253a4d6a12144686c324288a4de,
  0x4f518a29aeab186a3928a329e3315296618c14168641bcc2b8573d891265f24ac7b7b83d1fd6a16453a14b5528c54449116ab926482ac62a9316a1fe2e638a73,
  0xe86f71d5863b84317d460d151adcc12ad0617e5c94e50a8cf68511e628d13160a4ae2231cb714262b0c2fa0d564445c95b3d4dc9ea231d27b590b71d52988acb,
  0xc68b0d834b143414f99083d9f2b71f2c39c8aba5861d14d74744dd435198691638b71fc830c7a2aac1452a50b0c0fe952858650c3ab0caba29726bce58261015,
  0x1eaa69f2f70f97ba4431dea619aec10c3518b982ad49c8ab7b888a950522e8cbe4a2a9f235a829e9af535
    ]) (by decide +kernel))
    (br 84
     (chk 7 3 2 2 5 11 (p512 [
  0x61fca52e4997c83fb0c61ae60a2ee2b9d5aeb503b618890ce7f13d2693a2fbd45ba9506134a7bd58a08f4a8752043d3ca0cc56b9050a39690530d3af521532c1,
  0x932471d11da78e683156d70ce15c33a0c6bc74fe06f98a54ad5bb0c598c32cd5
     ]) (by decide +kernel))
     (br 72
      (chk 8 3 1 1 4 13 (p512 [
  0xb94f052c4bf638b917261a2453a956a18e5a8eb113e45fae62a9322e48eee2874f5b97716e5323a889ea79ac65f6393911a968b72792c5f173156084731d86a3,
  0x755614c5c9aeab3ac44a190691a3a9b9434e5312c5e67bbd45598614e9d4a8c73c8f330d8a0ced741844a0ca55a87aa2ac72d5118ea846196e5f92b59ca3bdc5,
  0x338d2c311256b1cb91ae5c8d2c11a23bad430d82569e6274c1112b5348ef050ad2958616c23d87370d26baeab518e588b65cc
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 19 (p512 [
  0x4a6423d860f53235d1a30c8d3ea0d42444f51ea952c44e8a32acb1478c6ca6234b18d16e4794e63aae23150ab889ea79a5c88972809623ca14799ae61a854ac1,
  0x1c242b32d50636a74790da2141e5ea6d44566950da17257415560b71b566f5444b94aa3c03d178287f2d4f22252a9925a88a8d8614e9518e6bb14599ea6b9864,
  0x3d1112fa74fa29eb30ae2fc7936bd4314fa3691a2534f10a6d5997f1112e5196e7d8b32f851adec72d5c897254444854a93a12a3cadd0609e828f26f4cacdae3,
  0xb5d1d18ef5528abc14933dcbf5ca5cb7a7214da7acc44932a310a1e9b49622e4e69eb32ac6397e971323d9565fa8cbe1e645eee4b53ca7ce420c9644563c0a73,
  0x54a4fc576b641c8c529ea46e874f7b829cbf264f725ae4b75a84728e8b8de5bbdc2f932c718e8f61a8c4b49d29c736387b0b36398a499ee6f6b858b1cf70de41,
  0x53c9214046d4aa94909a2808599aeab8889aaac7bbe490a3a56c165a5f9371dca715d264ac3ea5b1540542b918e809727aac49c92d0a6adddcbe4444b2651d3d,
  0x89573450116e484893dd571107980a22a16bad488917284f32e864c4529144f3638a19065ab0c55a4c6196e48cc3285571113af57b861a3b211128e9ae88ad4f,
  0x30a743dd05968f79ca148cc8490a0a55888ab505284992ae732b618f75350552c7c9437b8d1828f74cb0e2ac710a2842857f7f7c8898085bbe439c052623cb38,
  0x142f93d51156956c33ec50d8655a4ca713fa19eab71a2538be4e5191a285968b32ad3a2ac1f23baae862acde7307537acc2ce869594e936b83a926730f512b6d
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x200000000000000000000a000800400000002000000000000000000, 0x22000000017ff000000000200000000000000000) :=
  (br 87
   (chk 8 3 2 1 4 16 (p512 [
  0x5589438a88cb5c4b94a9fc0c56ad60216b010f6b12e51e9929e1fc5f79aae40d1e2a46b92e5f28ecf99c5ca4a40d3253a1c962865ee9f0329cf611c7b29e36b3,
  0x5d1d296422e4c70a982a9a948ae5cc84a3ac59a1e6572021cc76c75a9ee30ebf43a9c9f9525c87abe41dc151d0f57cdc52212e7d35c6bd3c92c151d9092925cf,
  0x4abe4b1494faf71624092a1ee065f9567bae4202bf32861a04590b2bf2e47655ad48a94a454a55499232586324b95aa3c8286628d054697e4ad254662a464c33,
  0x35c409627b07b6bc0c11d7e6b8a98a92a4547929463b24913ec944050212a5fbe4a5456420ce5bcae0663b0c444c3326865a4
   ]) (by decide +kernel))
   (br 123
    (chk 9 5 3 3 5 16 (p512 [
  0x510a51be4f54c97125b113428e933315aae49e856be52527e3267a5fcc58627a95284ad4954a4f57314d3ca6252d0dae455572eea5152f929a6594a8acc57321,
  0xb598be4f54c8c923c4f4f529e22951316b8a788a2552850a714b254a6229c95d4748da86c94a662b11638e888ac71d50c8eaa586474a97d8cd2531d4c54e2f49,
  0x9cad6c918e2862a192c33d53a30d630ab8ea8d5230c874956b110e88e906892633919655ac6a92622963ac94a494be6dfa30a54f5123c90214ac33ec82ad5920,
  0xa3b2523abbcc4bba0d522943aa52245ea82cc592284c34a47d32ea7a65f36f26e4468e9f851afc4c6c651b2cfb2f8a54a4ab28e9e3d54f54dae12ba1cc4988d7,
  0xcc47c8892b65a27331508a13e56b111439895355ae24e532c914223a41a845ea524baa4b1aac61ad62214af514a26543316480c9892e4758e518fb5a8c6aee44,
  0x252a792b5a
    ]) (by decide +kernel))
    (br 90
     (chk 8 4 2 2 5 17 (p512 [
  0x1972874c85397f31284ad1667c986b9050b36ca96c843996555c962cd7255c067e24280acd152de5c90e89242f93c8809325c942c318687262508de539cd1f05,
  0x2d0e194ad334a6ae5322e55620cb910620c9659a1c3f0b35c906ab1b49eaba998084e69f750e6c3888ab2863b2104b338839686d20ca16197251d4f18ec31bc6,
  0x2a534f329cab9f8a69e64b1ccc30bfa2986871e6558ab808bf2ae2257ba83bb350145532b9050af496558e628cbf5c94a285871d1155c9752e46d3a8b930c509,
  0x43b0c0855ed1535535122f4831d4fa4fc4d4c8893e4c923f47566021f4892dc21acc7d94666a844c946bf618639568714280a654d528a128cbf2c62b31079a2a,
  0x11909caf67a928831b50f01454568a320632514a2acca58087f27a51d162217ea1a68a31f2808c72cc6daa90a3b
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 19 (p512 [
  0xe9f54a0a913cc75b91e0cea931c9652cac5e8769bacd860cd28ee258c645097258854d0d4790c149cac7014c8b316721404c30ce4dd435992e25d56a928e9f03,
  0x312865a4463af5132ba97359c6498cac2994647a9492a33152862a6de428a7284871da2586c71122260294a428293718e5bd0f43598c78a86d474ab0ab809bc4,
  0x42a7e6b8a51ec6f33862a71528ca4a65d194adae4954a8ea64e628480a22548de6d3142a4ba3990155a947c973465ae1cd4a99438a3d55250f9324da92966ba9,
  0xc162a991663d63628e5a40532294528753ccbaa70f94659a8ea66c614b530dab30b1335ea95d0c958a6ab6a9956c6a728695a0abda65ae50c6d4b4c50d7559bc,
  0xaa794f1f495418de4fc675a52d4bc845e54fb19862e4bf90c64489e5f28e858cc53f29e3988e3394f4717e5c90a58946538966ba1c1e5966f82890cf5190b198,
  0x7e0ac90ceb1a4482ac4da324b11464bafc43ace36a7192324b3929314954e5cc7429e626b8a12c63232d723d4ad28eaea9a35c96afd1baacc4274a998ad28126,
  0x290117f258d8b107d589f254d54f26d0ce5e8892333d2e294d16028a9ea30c9719c9116e0a0974d6c61cc97baaf4872b8970b6b199d061bc1673f808aa54a244,
  0x488f2f940480a8432e4a7dac4bf3f8a12442dbed2e832568c992464b39fa2a2dc5b9533f26a428de670fb9f8ce876184d15a4a992809633f3e8a92c49aa56679,
  0x7d88aa3eb761a5226258d35298c8d71666bbecc3378f932421d2980ab443a94af751ae3b8d7298de10c6f3d9f66185697eb716e3e489618a1b0df687152d72d8,
  0x7eb751c2da1c7997a4fe02fb14db98ad275eb251af1520282a2a588c924447e9a9ec0515
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x200000000000000000000a000800400000000000000000000000000, 0x22000000017ff000000002200000000000000000) :=
  (br 67
   (br 82
    (chk 8 3 2 1 4 15 (p512 [
  0x557acc3cd3a3eaa6314b9519014c67a8189740d06233314aeea50caf265171828b9ef31464609a325968f31e79918ea320c96a4481cacb308398a4a4c9ed52f5,
  0xa651cc4cd639cc3f9465ca9e669af032323b9425a92d334af63bcc7d87b8092510636ad622096c71cc7f20ccd5084f5727f31ccd4285ab5c3dc06061eca929cc,
  0x7722331214970ce7b942538d7558ee5797e83085314779899a3057208988b44ad112cd63a8c5394629ca35a99a28c5b8
    ]) (by decide +kernel))
    (br 89
     (chk 9 4 3 2 6 17 (p512 [
  0x4865284975a87991f478b92cea195152a40f5150cc73519521b3f84b202b520c1824b519e68bdf490a5292a33155393517438a027a9d42e9f4668e6a7264f6af,
  0x7d2d4cd41851a3497369e451cfe9f0309719a8e314893386728cb9454de314a74092530d8e202f52e48aa26062027ccc54f35d6a9908bd14453d47d608219cc5,
  0xd74b87d9d4a129c1e86728d1253ad4e6831862d5062d4da20d421ed522b236ad47d5c8c30f6a9284fe182474e5621835951492bd43dc04aca8a92c4512182548,
  0xcfc79609012dcbd4d6522b64229cbd0ea53bd6323d451c050a8ab34608b15091e5a93f08f25dbc29cb13067e33a5a3cc4d4494f49652cd519171825cd1258b34,
  0x4b13698ac729e4454f8ca0a80ada4b68a50e624645ca0230cd742c7c485359ea5a6b987111aebdba8ad1d4619ae8929c6bc14224b9b694f0136ad4224b98088d,
  0xc317a618f53e90c8bc6ca317aa70956189525e2e538b951dd47a8f58b94e92b14469ea4a83e8def55189535cc3339b419515224a94058630427a2a80a2
     ]) (by decide +kernel))
     (br 61
      (chk 7 3 2 2 3 12 (p512 [
  0x2579421f4f51e47ab44a7608a904ecb5a2f5132af63bcc1a2ab7a99a286f55b932419af031a2448f533489418cd3b8aa90aadbd5152e54e2e5f617ccd2bd8ea3,
  0x1eeb7023639525c95e17e7babcd74182a4ae5305b68a4a4194ec1a1aad7324
      ]) (by decide +kernel))
      (br 81
       (chk 8 5 2 2 5 17 (p512 [
  0x2bd4c31874356d1e465151dc3bb14aabd4cd41abc7d8609ef6b2d8993dcf32bce64781b4c166af462d825a889304f9d3c7c305865ac448f93147c8a92bd56ea7,
  0xf42758247973752242d5f62b47a6d14f8a9127c8ab98b15863446196e2843a5cb04f70db257a8c141c447a9723e8306869bbdcc506d862d4ab0c7336b6f93b89,
  0x45262f726a4d65ac7262c36291730c61ab48096eb91525665a8ba4ad1368794c9750f4669ee4541bd4688d13ec537b8ee819595554f23c5c856a747f2e48e478,
  0x2d503808f94047c9a2484be47ab4da243654b58a28532c327e62d8250d059692d5ea06314f74b5031b56eb916ead8f93b892b04f3478609f2d12b498bdeea344,
  0x1f6ad1425d6b22b4bd
       ]) (by decide +kernel))
       (br 129
        (chk 7 4 2 1 3 12 (p512 [
  0xbce49d2c5eaab1ea5596e6ba0c5b9e64ca5cb5b169f88f1525b96ab91824b93a54bd556258ab41a246183cd42c32ae2a15641adc63bcd122ad2e2cea3b0d1e73,
  0x22af32dc9fa3f8b22a9fa8e3b1e630ca19724f60b15a28f3a785
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 19 (p512 [
  0xb16e8096cab5f8472964553f19b372d876b72fe6299c8a8ce7c9cc609eab18e68f1ee3baad5e12af90af2db04aaa0ab515e0ceaf25d2d16c896087d5aafde683,
  0xf9224711d9cd6a4d54b0da4e99a730993355a62d4e5b7b8ad35c5096e6bc04a7296224f93988f99d6e53ad40e6a929cb72d586f77d880b5c6bac661bdd561654,
  0x3b8f52ebcc799ccb757aacbf94e4a8b72b43f2557f398ce22515508a91527516e8fb162ba9c1fa241bd52479751c45f4499d821f2bd1b450a2488a022b5f2368,
  0x282cdde66d608958ada1b0cf325cb91fd6a08c4b922531a27d9dc5c8b962c4495c6d6b8b953840512d73bad4e6236d73d44c54f9fb0c8f7b8c52fc2ea3c7f0b6,
  0x72b911404dac3a183a9132d214bf952174ee46bd5e630c1b4c321a37374892d1224b91ef50ae31c1762c2995e8647b0c628b92628cbd4ba30cdef311e3d44e5f,
  0x698e4899a5b28633bedee7312230515508c11b51a22aa11b4d1314763e57e3054e31ca7142478da6294e3b0c51d94e3696ce6af1527c89724af527e7c88a9741,
  0x84b92a515405321b450b04274a951ccd5be2c575396c0d8b64c8acbe42ba24996383d4fc7113b7513a508530d95c995a8fb2d4a726446aa444a74da11a5329ca,
  0xd12253a2858248423304b92b98a102a166856a74da22268ab4c10b7238be62a84b97b860bcc6d1044e99b0514256c044ec45221fc0ed42570cd1d8be6d315522,
  0x2dc952fcd122aad1eea70fe7b8892fc204fe63a44a723c364447623c7aa04ce17a7aab51129eea571f6c523e8082686c85a5a64444
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 81
    (br 61
     (chk 8 3 2 2 4 16 (p512 [
  0x1a741d4b7a7a148198e910f75fa64eeaf05bc045b9e65fbd446284a931cb71a25092ef53987f16c7713fac8a12c4c1a2a3b475794f10aaf16f1b0afa7b0572a7,
  0xf547446b77bd3c569a2286fb2b5121f6a93e4995984623836a9eb32e4d15b8fe4b9cc3368e4189928f4f598ad1f42664a752c58e1f44951d8a8d142afdee5b84,
  0x7d8fa2fd32cd25279932419663ed5766a3aa50eeb9c597c1dd475f87d9fc7712a5fadc4614b470752c446b71065153f54d6e369662fcbf3725d82818a1cc4f50,
  0x4725cf731d0316e26447598ff87043245623f9bc2649697b5b638b597f5b3b87731c63c45f62fcfb20dee1a2c718e51d3f
     ]) (by decide +kernel))
     (br 68
      (chk 8 4 2 2 4 16 (p512 [
  0x518ab73dd5630c6195654e2c54b151d94862adcb31fc4b17d0651d014c9314644656b013d62ea529e12252cb5035f8cd156c719a833ecbe3e4e64b51f2d586f3,
  0xf1ea5ca061dd6a344a71e45f19c2adee5a91e3394f756196617261d4f9fa52cd15266967031862c84742bdd6e3d48888f19ca7bab0c61a4ab7639cc11d39b1cb,
  0x214392595af719a259f62999ca3a9c429eb173f8b5214c740d1ec318641901444ab658ee30e065ad3919a60a4630672f519a7aaae81c045598711ba8f52aeb74,
  0x532fca5aea5f92e5a891334bf29ec6830d12458e107778197c638a288896a225b7d93565821935
      ]) (by decide +kernel))
      (br 72
       (chk 9 3 2 2 4 17 (p512 [
  0xe65a060fa5ea74c518e732ac3c98a8f61830d3a6296f291e455ac45898aa9928b7101a2a627ac94ea2fc8f18e4baacb716e20d834f7d8948ee418e6aaadd4f11,
  0x62d10c337ab6d630d0115e61a0265afc829e6ad40882b34f7a784ca952325c6092f05819318ec843454f98a72304d19ea4227a56ae4d17cc543d4ab274b12056,
  0x5f9b586304c35c85cd1cbb99a5cd64811bd3219d251dc5b956830c19cd0d5f0513d2e67205f5ccc496b445ca5e0b1d0832658b2b59a284cb6195e15e4b2dccb2,
  0x26491c0e7b0118e398418da58ca59a3055e19a58ca4ab2654a274a718e8f24679202a57ac94549f24b48fa5a6d638c15f8a71d42fd6e83668a7a06398a73391e,
  0x85b9963458ef93dcb125ac1988f32ac9953c5ba9e72f513252ca7264cd9c853d867ace66a31d033048ba52a7adc5697ec318e60aae8a4dc972f47d9065f986cd,
  0x13927b45564618c32bd2a4c54215ec3334fa4f55a9d0c3ab8cd31cb78f8c357a9c6192e264af9e8ee7517e5b8ea53
       ]) (by decide +kernel))
       (br 83
        (chk 7 5 2 2 4 13 (p512 [
  0x60e6a12356e5f87f14c73618b730c4a88c4c92e408fe41d5cab9394fc977a8b188bdcb525d3c1388d1cc5ba1abc829ea618c730cde2d4fe51cc339860abd06f3,
  0x95ea5cadc6399a20c7a906f72d56e730e64c8ce28425bdca930502102d1264409451a3ec3d5ee669bd0a22e9922e37836f730488becfe08c6f14236b051ec30e,
  0x3d47c91f4
        ]) (by decide +kernel))
        (br 76
         (chk 7 2 1 1 4 12 (p512 [
  0xc1496232d560feb92845c96ab331cde1bc9aaccbf8ba5c3d44c5eaa51727a9f323558f9335031f2c7379dc98982638b525cc7558af2d4731f65099c8cb1d8701,
  0x33466b0c59c5c3f055bdd9659919639cc33a0c8c9bc5c95e3ccaf32c5c9be5a558bf32cb92adea16a3cb0cab1bcf77c9f
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0x65586f2ddee19a46b2cb72943f966f31963a96e735a85307f669ee599cc2e4a6ab2ddf62ccab163a590a2d8cd32cb53dcde798fe4b1432ddee8096a3f9ce2e97,
  0x19115290a14a7c98e509cc8babdee1cd3f48ca7d1e06274af5a8cd106494cd2d95642abc31d8a735b85290a195965f3783f20a4295e39b1de6770ea0eab760a0,
  0x284a533ad4de2952506f2da74579d47aac437a8e2dc0c515f2b5798f51f2296869bb2dee51d56414f926ea1907314744c4f561ac657956c1286f78ba3c1d6629,
  0x99c2cdf261a2b17799fc9ea06608c12853a6284e94c7312d8e0af0d8968ea02bd3143e502609d4ce13b250a2a530c619d47a98628972c1316305864a54b03186,
  0x667095259212e498be4f565bdcde20c508a14290c3308d284861993a3785d561ee2723a4c4f97a90a17cc0aae1ba19567db0c6f0f5a7ace2e096c32b6599f641,
  0x88c2668cd3a92c3a98a509ccde83059609722f502304a90813062a39a74b91f208e792fc967da5451d967da15ee1b4409829d338469824eb0cb3025b34c36596,
  0xb9cc509313d58216a4b16c5aa85623d46715e8e9eac523a42ac5ee0fa6692c4516c5494c465eb173ecea1eeaf13c5f5596b166672ac47798f52847aa3a508a55,
  0x5b515295a22763285639bc7b88e12aa108e811eeab659e659882b44f508d7aa3a529314ab142a51a3e902429d58e2cc4e966a1096598ea850a14e88d284b6815,
  0xd6c5b3ed1af31663dccd1a280a06529f2790b6814a8509d460b14314f7259b51a2aca78b53348e3a92d6330d0a16c405a28c9ea950fb7c9868ca2a908c582a34,
  0x468f25311a7d846bd4974f14a2d6b6af09f945423a8fa8b87924660abc6d46b0c3d43e58a4092d2a619470c725
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 75
     (chk 9 3 2 2 5 21 (p512 [
  0xe2f44495e7badd6a081295f28095d322a4b9ad62e0f7430f966a3ab735ca77d8669f74f45d660b57ca335745c8ccdc336621824b2bcfabf0993eeee8bacde683,
  0xb9372981bc4340cbe4b5991d2e43ed8e2197d560be53acc570b6ab579212543e56a7d88ba24969fc64a7686cb29caf3987c95c6f18ea7296fb3dbcc0d59a285e,
  0x8f0fe63b2ca93dc2e686571014a9eeab39bec2759a7b8398a6571ee6f4c8cd3ddf63dcc12461cd8e3d60640cd7a7a641929d6ba9c7bbed567b0fbb3aae23e4bb,
  0xaac238bd8094d59b349e86e2ccb74785595f01ae8b3a7c156a2d45a9bcab12d46d1d1b59a57acca6956a9a96263754746d59ade2e7312a23ca599b4f17d662d8,
  0x365d3d562755d2dc0c5e942579772dd960de52d0ca9aadee15e06404f503b1b55a6f0793dd966baac63acc3346f5dd9659d3d3218e559bcf715d4e1529f94a8a,
  0x334f6098ef5378cd3d4675b817c4b1928dba8da8e9bc4c4867a8f54c6ea25af5628b94cb04a7ad62e57acc9e8b5808997a96e3d448aba1dd5eb50b52bc5790c3,
  0x8eb52aa4794ea795d29d1f53cde15cb735d4f1b8be5355c8c53cb514eee2e49e95a809f231caaad51d20a588f254a66bad717c33596508cb82d3c1144b53846e,
  0x2dc13b5c5f45d4f09959cc713259cd73f98a6f2dca61
     ]) (by decide +kernel))
     (br 71
      (chk 9 4 2 1 4 16 (p512 [
  0x318619d2a5c956436085cc042e68b4b22e5c8b94495b052956a16a638c14a93982b0c2658e549ce0619d170e69510caca030512a82d2c13ac7829ec82bcd5eb3,
  0x5e4e94f0520a956185696253bd458a9458a0aaf3d83d94b190de68c16065147c973054756af308add49618a3a9329540480c14e6274952c486079254963f956c,
  0xa90f248b052a1126f29457a2aa598e2e60a31d2ac33982be4a688a3a568fabed635cdecb3d868b3e465111ead1265521b56a2c54acb41c0c2d95e3e6869b9451,
  0xac56a4f4b10676196ec12525596ef77da0c5096520ad15493226e5babc88d2c2dd424cc1586215354043bbd4a1d2c2de53052c5562942f8eeab186c727416d96,
  0x56f2543c92a1fd1729d5e1e4cf4b618445295babcf90f998a7294a22a915e2bdae65aadee4ac61be4992a4659ae2bc733a8994e9e4889f2304f955bdc8898252,
  0xc95e50c156a528a9294829ee52d0c829ef1723280880a0b45a3a3e0d73d5eea90d782ad4a5a19bc13b312860ac3659cc294d72bdee1ae5790e462bd56609ec21,
  0x6b050965384b2144f638869529b0c3b8a5a0ac33f9620867f15eb70af5b94f052c58244495c94445ae54982537baac509322bc99256ea4154e38912444f915a4,
  0x2bcd12647d1322247f14257ad4c7a594b164bd16e53b1c50932b58294b29c234c2429fc578de53b1d2a4051116e3a88544b1cc114e3383aab4a7638bd215
      ]) (by decide +kernel))
      (br 83
       (chk 9 5 3 2 6 19 (p512 [
  0xf06d37b0411b1caf8dacc61898bd696b185fa647aa0d5e484952bd3126282a72f53f88cbd4485863b9353d83d99caf39d1d1b24343638bf23a5790639c156af3,
  0x6b9866d20cff4b608378f547e7e732325084ea3d2c3d8e7436388bd0cab91a4e8a5509bd6a096671fc20290a0b4ba39ed5e19c324a13796e224509ecce8eb347,
  0x6b9eac7305567b07f138ae1d96b64d2315d1733abc1f6bd47cf5448a114733a0d1d4e8892625c962f51f7019f94f35c30cde139fccba4a94a2e4a4b7a798653c,
  0x99c299fc8c8a180a23210b745cb65f5155369705609051829cbd44fccea1445ee16a732dd561ee5bb0cd77da0c3d4dea78d72d49539c6ca58919cc8304a95c6f,
  0xb4729717339fc14a7a9cd6e3b82ff3f3dca6731bd8e20a2a9ccf723e6f5a91f3d55753d8230cfeab07a97b3f33837be433bd55217a9d19c9180923508b71ea80,
  0x1464c598a2869af9404ea1f4fb19a63c06520c54754234a44f523e8d1ee608e2339428908dc5a3a47cda85829bc62c99474b652c6b8e67a9bd472987cbd43ed9,
  0x13f2a5110aa4e9ee202cd414f7339635ba849f8cefb0c547599508c1a9b3
       ]) (by decide +kernel))
       (br 89
        (chk 9 3 2 2 5 16 (p512 [
  0xf41a6452d0629651ce63fa74ce50d8e0a11f8ec4b31de628ea129431d1a3d5011f53a3fc94f60f26705f3c80cc7ed707e673a9ed320ce3a9cc7f07f7cbce2eaf,
  0x9c33c051118255952508f3528738b9fc33afd6a8303e90a44b5c62912736397e2628091992b5d1d0a78de3c99dae63972c12a4f61bc3d8de670f2819cc33982b,
  0x123d44ea5b2530d422027f1cdf60f7250bf4e84493b253d8a17d99c2f9f69f86f509564a9fd822941fe962f8e66735c4e8f67d8339af4b3fb047a8f537c0d521,
  0xd1b2562e7fc587f49427f053fad44493acd1ea444cd44b1e3a19a7f4149d20266a242258e5493a8ba54da730733ed8e60b143386b9f562187571ec39a96f92c5,
  0x60369d294a6474f66f6b8f30ec4a6eb4b07e6189dba89d254dac117a508d727476b5186a79ea53d6a54aae2e7f18e186c71fd2a4e8fb0c33d58e5baac9490150,
  0x13390346c274754a875469b64a19b4f7d9ec669471b8be52c6590d863ec7c9257a929528f91e7471b8bf4f086c33388d2548e9ec4a8a50d94f0da9d0dabaa347,
  0x142414f54a8a5b0d12c709d1624e942c
        ]) (by decide +kernel))
        (br 65
         (chk 9 5 3 3 4 16 (p512 [
  0xd9dc1f97d561422a4f94543f4eb0cb12061f96eab1f252982958c83ea747516e5348d67e6f0329ad5bdc5b9820fdeeab3d83e98abf297571dc7c8ce5ac5de6af,
  0xfc8b852b45113e861508509828d1f888d0ca13d56ef722e82a3a7aa22c506e344c11f9967c8a92053a428c1468f90471656ec12d54275618f71ee9d073659fc1,
  0xb112d53de6c13f855b0606132a547452adc4c93a5687f4960288b0ca5a0af35aafc629ea888c57c9054a4c59198b3a891284d18a9013e4509f2b50a93051a529,
  0xc1d4d2299cd52143054456acb0f56096aab0b6fb7badc889a2588b13e556122990fa5b92d52b0c274a599d8701668f5608a51f42f8b6c1798cd19a7d1eea52ac,
  0x8668f2b51423c99ac340c5092aa98f6fb0f5294ad6593f284d182854a94753c9cd1219d8a12245d055aa066719afb588593348899c9516c628e62da8498a521e,
  0x378f2d71211dd967f04e52d3710dae0a91e6229bb2cfef70f53bc0c79b04668f5334ae08e46b04fba58b5234cd39
         ]) (by decide +kernel))
         (br 61
          (chk 8 4 2 2 5 14 (p512 [
  0x2c8cfb7b857c8d8250c57c4430672f523a284cb57c940cc737a98e9926ea1859285534f81aac17d823d58b12a3d4ea7363852b1cee3d452a0b253e4a3d3d5ef3,
  0x7288d0ca394a454a5a1d3ce6af11d1ae959191a2b4e62fc5fc751212a21c8c5492a489d4b10a639a264a14326a6e19b5d1d4c850cbf111d5f61af4f23a0a7119,
  0x916bc0d2353c54a8e31c4e8f32553e867314a66bdc948d18288d1f69a52880a0a589434d4553251d4f2849140ca398ed10bf58942528cd4e9f453e0699919732,
  0x1be6ea38
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 19 (p512 [
  0x468d2fd2a5b19650c651c5ee50e2e4a9cd863cc2d4f52bcf2cb1e6bf196304c35fcdc40d233cc5b659dc1f2bf485157996b170888439bb0d968daa691bdd567f,
  0x543b9ea7c98a638c30c77ca84eaf339abc51de61f257398cb2451f2147988b924cb3dd370fcf23cccb46a54649f21f3214c91a344f9535237b98224299196812,
  0x9ea68bdd3a10565956a13aa1440942558cb1c48d1a285192829567b9f53a102429565f1b4344cd2bae48a9f27d3aa64639f20ab2fd0d862c6f76587ca02c552a,
  0xa943b3cc5b3e5235583b17c1d99ccb1216595614255c84929871562840a84774e865c948ab0c6d3a850a74b887750bde2e1d56a8d0d1508509a27941465b349e,
  0x465b0d231ae6598e32d8646e46f90c398bd4de296d708552d52a295d5158e49646733b877264889221f56e639cea6f702ba848961851215ea53d6ec10439182b,
  0xa0a3693a80b5c3ca0b1d5b8d731c991b49d1865bbe46b90563a0701378f94046ba744c88d4ec841cdae7cc14ee35d62b50b292a2e918a3b2cb730d23638d72e,
  0x2a0aa53a59113ccb75fc8d909d4e640c36c14a53d440cf222a90b452b32cea9104894dae8ea641d5867da147aa2461a0649505255eb4b206b137b1c6ba428289,
  0x860fa99224336ba063d44b4a952ec66b89521642535292152d7f32d3523aa53d4619aead93f61c2b9e4469a35952cf54052a891e62787aa0aa91b49f8f22ba45,
  0x1ccb911d3d4e6b730c9ca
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
private theorem sub_3 : ClosedState 218 (0x2000000000000000000088000800400000000000000000000000000, 0x22200020017ff000000000000000000000000000) :=
  (br 173
   (br 121
    (chk 7 3 1 1 4 15 (p512 [
  0x351c762d89625c8ca3a94972fd3347cc557ea319290864d0453a2b219ea328e8c09f33d305154748c95686d3e5219a8eca460c565aaf1968da3ab8a3296a42b5,
  0x39412e5218a9312c51b27652b30857a9723356919b2d4dcb9173191628ac84aba8a96ca4275477acc566c119a3d53a12e3f94e58d8c3fd3c25c968759aa421d2,
  0x4b4b127464b2aa
    ]) (by decide +kernel))
    (br 161
     (chk 8 3 2 2 5 14 (p512 [
  0xf231fa6ba8a9395f4dd8f0bf35f1eab8d8d71eaa28bed14d790cf51d0eaa296755d6262c9ca2a9a51d4d9ea3aa0c5462947376585398ac92643fa7c9ba1d66af,
  0x72bec795658eae8886bad44c96a9d314f765c84989452e2f52f5af8d91b65cdc1cc5aaaccb988a30cd2daccb4acea3b2e4e2031b2d4cb0b58d95f5ba8c51aada,
  0xa322c63d464f5571b1567d962bf0ae93af7334bf39b2c28cb59e9a21eaa360b5c5a86baaf3d8d97eb316a5a54519b3116b11659832
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 17 (p512 [
  0xe4a90b598a42ab172a3b1adc19b01436365a92d55b5c252b32d9164f96e35cb713b852d55653e42af13d5069ea2a4e29f013d4a79ea82cc59a485155ab2e9b23,
  0xcd6b9ee5f9294f462a5280b0566484f7558a7c04b165851b5d2d22cbf10d9eb2c9eacd6b1b98898a02f521a7aa02bd2632d2363d52d46d8f55afc458f5559462,
  0x11e8690c2baa48db3432652889294455653d6e7cabe7a177889f33daa888b165a25a57bd545a0bf4a79012db41415219ea1ab5658599626b8a32c56aab202cb0,
  0x8b98da2c9e862a52a78d8371cd16b75988db048f2949393d53e361dcf751afc57ac6a2a9eb727aa29ea4f5ef852365bad488a5ad7558912e5410f2b12529d28a,
  0xf3d5045187dafdee59844566559fc5fbdc94b058b2da9c6c53caf5b8b75050d6b8af28c9f0fe4a54e1fca7378a74f87f29c1fe0294a5a6f19a9f514b71b0fe7a,
  0x75187f2c494a9eabb3480a7a62b04304cdaba744e8c5274feaf2629bad44c4459e98a4a53d35cb67da9c9e98a4c52d16eb96089bc056aab599011455d6222ad5,
  0xf22e4bf3e582c527a334cb2acd75c9014c512b1262a2a829694d60d3158eaef716a609314049d2c50e3dd7e7f20255f0652cbf3fca4a7ac62e74f6b95e58d7ea,
  0x53a8daf110cd51d663dc2590e5caccc7a4f635e8c1b988cbf51596d3465b029b888d3d3749f0649ee76b129968b69b956bdd4c2fdee7da5a3e45f9966d222809,
  0x2cd732f44e9822e7471fd472919659cdc28cb751e52a0cb4b19666768e9b89492a5896ab318a326628ccaba7abe98a8d72282
     ]) (by decide +kernel))
    )
   )
   (br 141
    (br 83
     (chk 7 3 2 2 4 15 (p512 [
  0xe4ba2c92931c2b2e55dea5790116abd2fe62c45572bc55916871926095e406222beae2ad3222d537d3ee7a4d4afa9f1119a7eaf44969eaf19a37a3a55d5e52b3,
  0xa88d2d486183111ea436b95e870e6be9731cd4243894be523579312bc8788b4c2874f609faab93d3ed6e6b9a6ab11a559f628651d3c7321cfb5f95e16aa36bda,
  0x2c4fd304fb2d4494919833d4a6e604e73a19f6b7076f329e919bc5
     ]) (by decide +kernel))
     (br 148
      (chk 7 3 2 2 4 13 (p512 [
  0xc3f99a20236a8ccd15c7e9f6459667fa7b5ca7851b34d7608a34496f598cb35ca2966af52c9462c74888a31a67ca7469ae4a9a293d444bd608a7aaf013dd9b31,
  0x578af011ee5c95f3d1ee28e8aaba8206f2acfeb93344cbde7a28c699667f7dd3
      ]) (by decide +kernel))
      (br 88
       (chk 7 3 1 1 3 12 (p512 [
  0xea1aac699ae35c9f6595615ecb7b83b3ec57c0460b5cf73fa8c0bd5e4f85a9ee435b8ab5f9e68b1ea17c6735e7a439161a654982c54749e8877a94a6bc04feb3,
  0x504cd4053f230b65787f14aaf5bc8710e5796e7ad33dc698637d8f
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0x99a2033d3dd82990cb7baa5ea8e9377e9451666996b3115f3926255bddf212f0148d3d202b328625d23658793e47f518c159bd46594f399164c6029ea96229d,
  0x98c10fe8727298a6e62cd70f5a597e6d3fc0566892ae224988575eaaf6f3dd9a5cc995a5ae5a54a63c7bb2d572bc336e6ab95f89488d11ee3060266a2432cab9,
  0x3de63014b8cb2ac2148b3ed461cd9655bdd6e30428ce61fcc1558a34fbdc66a4a9b92398c057e1835357498a6e3f9322bc05ae1e4fd294569465f8a32ad73016,
  0x2961af234c686cb1fa3e4ea16f43505637ba8e023f888ade9ba8cf332cbbd5d5d0993ecaf019e8b79312ef3dababec569e0c7b8f7559160af014f851bdc919ea,
  0x69eb986596ea32ccab15ca297e9e9ea3d4aba79fe021f6c9d3dee1fb555742f5412ad665f8ab2ccd7b7c0491bde97970972bce67d8a0a635715e43aaf43518d7,
  0x7932c13446b996629a6c9146558fe0f2a31fcd34c58a80ae54a2e4c915f011313d4fd62a3a4cdbd6621a8e96e55b2c571fc1fa57accfe699eec554cf42236d57,
  0xde8a6b95553c65dbcf72f8d32ac6b9a76f33455bdc5f9ee50d5679bd42bee345608ae9a23ceab4f196a1d5e623ed2354c2dd728ea8c10d4618b2365dbc7f4b85,
  0xb3609a629f31505371965766dbc29e60aad7e25c7a9165798b7965818e9e57d0c2d8fe4c58d2159f4f92ebf5bc7da025cd8a1cd7e3aadd46f70867a99a7b851b,
  0x12126256acc51b5cbf1ea57aacab90a2fd215c9457a9212cdaf8d26e264b91667f5a9212dc
       ]) (by decide +kernel))
      )
     )
    )
    (br 161
     (chk 9 5 2 2 4 17 (p512 [
  0xaa5c5b8de4b8cd0af33672b4cd4b9a2c54a2a72f90cd5147aa9f3580945909f34d17e2d8de5a8b72d46f2a5163b8730e6775185f478399bd2f31658afbd646f7,
  0x1f9325df625cbd10eb50c161bede63055e316ab096b995ef35acfb45a9c5a4bda299a17a88b0e4a58d4f28cb1a9eb757cbf989213f42235d92d3ccd26b450869,
  0x2715d93a63af7d8a9166c124e9c8c198a43151212d8b5458fd32c835f8c159ac5e7472226085a55f88b0556514618fe51cc4a2a3afd1863993acd088bf501519,
  0x454ad29cc5462a955e0dc1ba7c951bc774593549d11247394ebf5960872d91e3fb0c23c8761a0c8b10ea30e651873658c15faac7e9313f91d478cd3057e33596,
  0x53049aa633d88bed6b3fe0c5aadaaf8af0f2b12245888f28c7727e029d22a30e62938b149ee220ab1274d20b78a9cca355ad4b59ea16ca3ba8a0af35d157694e,
  0x1233eca59f6fd123a59f6b12963f4b5285f701091c055e4453a2bd4b1cdfa2422bd6250535475377eb2c7eb5d1632c6ba2df6186f30b
     ]) (by decide +kernel))
     (br 169
      (chk 7 3 2 1 4 13 (p512 [
  0x751aacd3052cb566889ae6992e5ad3e55844545a79119eca45045bcf4d3a7a1b2d7b8d32dcb325a9e9863f9565b9ee8fa3819cb923e234529658ae7254754efb,
  0x13d1eaafb16b714ea31ea5796f3f93e0bd6e51acc6b8579fc1fc5ba5accd7478f72e47babd6335d4f5b94
      ]) (by decide +kernel))
      (br 165
       (chk 9 3 2 2 6 16 (p512 [
  0x8aa3a79295cc44fe465294e49ea824f50119b3549632186c194af430546598ce47b26305725ac454efb14f10eb732d8616ea7c450658cf522d9313d5baae46f7,
  0xaca6c844f68b3927a48480a4b41a7a4f115ac8c4793e058cb4592e23ccb4652935ede5f9753049ec9c32c734797e18ac32fd462722265ace8e25cb30c55191e1,
  0x338891fd66798c328caf67cb755af5820e6218fe53080bd53d538feb30fef32de4b86bc04b133850ac55e535014a5394eb2d9a1aecb404bd19628e02538d758a,
  0xb0eea3450127b2727af54e93d435521065199c7f061bd4af538feb315ef316e4051528d860f99ebd5e68b29e1213e67af528e61a8c2d8ee5095e8f2696eab0a3,
  0x86cf52925d821ea7e92c7ea1d16a716f52921434fd2d57e28f2749521172669972959ac49caae55ac60b9ace4ef94e67a92c5453e02a3aaa29480bd4628fe53,
  0x284af23260bf4a7a4e4a44355e7aacd82c5
       ]) (by decide +kernel))
       (br 181
        (chk 7 4 2 2 2 12 (p512 [
  0x5946bf156cb0bf51956b197c92a62c5ebe8e3e4573dc4f9961ef471fd47730bf5c9af11a78a3a8c51d9680b349ca9aaed9e6e59c4454b4711d15d963fd3d06fb,
  0x2bd4714cbd45405a4e49eaea3a2c94a6e34c7a9f28aabc8f15ecda393753c93d1edecb29aa794f4c4f516c7ad74cda3afc10ea310e5
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0x2e02444af538d315e48b2cab58ad6461e70d31459ca75193158c442e51d598a3b4cae6b927538872fc6094288accff737d851d3c5791e26247d1ef72355dee8b,
  0x5fbdb041dcd365a8cbd8c5275fa69849cf57eb2cab30cae5ecfe34d4ea9101a793d59c88a034fa38fe127a3dec5760d8253abc44596bda4a86837d1d5f53cafb,
  0x9f33958e9f5f1194d6c67990e4642ce8e17b017b8bd60ca43e5832d2c6d3cd69e6bd36e6fb0a6598cb15679ae43f95653a94c32bea796e534635865f9a679d1d,
  0x7694456d3e6ab47306166d358c1f13c73166a3a38a3115a3cb43ce8ea13f84467abfca4635866596e4bce5ee4e5291113fa8eba9759cc55779ad3c8aac64d47b,
  0xc8c8bd9894592c44263114962b2d17e0d8beab2623e7023e4c596bcc888b6969868f1723e59ab7a3826b113fa8cf325acd28e5a55559e22b19b8335759a9751e,
  0x62f7c28c3263552bd2728b5d197675ad1cb79154056a20279b2cf54445aadf174f08fa394dbfd8d57232aaa68f72c57116a8a9666bcd444682a6cb69e0ce2fb0,
  0x51d1d5e6bac6be5ecf55d52162cbdb1643262a2bdc5b88f6196a6ba9cb3898d9ef65eda328b290bf11af8fd2fcad12d485ea93deeaa555453d449d96bdb4c7aa,
  0x41a7447adab38a358a02b5a39390af2b8afa3b4c2b95e097b7a8e4fb346bad48653da70115e7e9a651457b4d8a15e69c053b291a60c651a8e4315cbe34c7aa9e,
  0xdbc860b2af244cd61c27da6c51f28094f2cda6890ba95ecd34d672da9e59ac45893d7e89f69aa4378b1404af202c31bc86a313e4785b2a40da8dfa225a62bcc3,
  0x115a3a42532cc13a7aa5b6d0a641e4c1a73d4053e4196a20d6e2dcb54b
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000000008000800400000008000000000000000000, 0x22000820017ff000000000000000000000000000) :=
  (br 121
   (chk 8 3 2 2 5 18 (p512 [
  0xe40c4367e8fa4f412449d2c55f291ea5a88b578f5938fb0c13d96a7d95d7e12648b1d6318233916b3116af8a90555c732fc474aeaf948939f66f57d1b2be3ea7,
  0x18cd4745c99a236cd47682939f6932756624f4b41d0d0b3608cb5ccc62a2e4cd1415091d81b1cd1588fd4547ed148a88720a9d45532cd12658ae44ea7e8dc757,
  0x1a4351917e548554fc59a4cb166ae43d95663ad63f5f6c1989274743c98e57093a7e43aa57221d8e57a4d17151264e84993aad668fd47498b341974154a4d8e5,
  0x20a9d1636697b7e931485418283cbf50539a4caca3b0d1faaf65c7c7c9260b19f67f5c54b3f68260be456c867a2bcfd2c6a5c9e32505712832114ba0ad67dd8e,
  0x831ecfb18266acca092713f5aa4cb15c86d3d50e10f5b26ef97d87cbec17cb621d26b93d4af8d8599533128a33479baae46696a91
   ]) (by decide +kernel))
   (br 125
    (chk 7 4 2 1 4 13 (p512 [
  0x2872064991f10e4ac644a9634f5997e4a45aa44a54642e56e5390663966172b755c448cc363a2d4f714e7ba224ad43c78ee730c65324dae236a6c7c9d4759b53,
  0x103146a1a3a1471d3e6e74f23ea0d8c1eea340d7
    ]) (by decide +kernel))
    (br 79
     (chk 8 3 2 2 4 15 (p512 [
  0x1b2cfe58e562b662b2c549825a9fe362bc5b20c3c99b5f19a2d95e7513a3c97e992b8bf7b89528c5495f410af80a2a8fc0c47cb55caccf75585bc0cab3dd1723,
  0x585f9665a926b91a2315671d8da575314647e06808992d51d5991da9aac2249d668de68a062dc22503a08af68b2c2bd967b8f85060253d1d8a86f4b49d7e94f8,
  0x6f07d599971b2427aa23030af47d972b11f658f78dc7447c6f669467b8a1c0d1b8edaca
     ]) (by decide +kernel))
     (br 73
      (chk 7 2 1 1 5 13 (p512 [
  0xf196f78f92b32d0a2b43cb1ca1a8e0615f1b1667aa0a46e3ac713a598cb2ce3651a169e46c286f94051d46d96cd40caf5a843acc95c0ccb129476068ddad16b7,
  0x2027bb2d932cd0314e2e47b9f596579ae818cb40d67110b332e863dcc72cd298d95e6bc7416ab959a07531968e9ea21c3e63695b34a
      ]) (by decide +kernel))
      (br 91
       (chk 8 4 2 2 5 15 (p512 [
  0xfad88754d2311221d8e818c5609f63eb30f94463e4c5ee2be94bde9e3dc225ee80962b93d5a2378cd5a8a9bdc88cf5298e87ad2c43aae061bc3d9571f2d646a3,
  0x396293a2d5ef1f0a95c95a4ea9e5a9a23d512735584498b4f47caf40d072316f47cf7a28fd4363a1eeaf478765ae068dd4c8d8a0a875f141a999606e58d3e462,
  0x2c63a41c7e068ddac578f53350323a20afd57b145a9522d5429d0a689658e6172c5275010a64c4913d4474f23640515d38c52752108707adabc56d5f4596af71,
  0x23f4b4ad6313a448d11e86f3da07430a19e4f7399290958ec7e063dd438daac0f47b47563658af81a2c629120d8af3d8331ee5681a0c47c8fb151d4a506105
       ]) (by decide +kernel))
       (chk 9 5 3 3 6 19 (p512 [
  0xbe588bd6656cc7659ef1b0a7129adb1ed71ccbf8d9ec4058f57d1231d622becb1012f4b1639821d4b15ad6c863442d4a6892c4809be3e53c6f3f8537baad4723,
  0x6a8f7b8af0ae8fa7506274c712a3c92d599ea57aac17d9632cb529465b1eb66f3dcb3c0d1658d7749c39aee58e4ef52b4c707fa7a86b188fa06c52fb2c406b60,
  0x486b63fb2c579826396320298b1d1d2bcb5909014451d0c7bbbf52a474a9304af202b558aac14ed74758e7b8d87b46c1352903cfa548df4117a64a9c44636b51,
  0x4b922491172098fe48c0d960f5662cdea50cb56baa43c94328b1f4e9416290d415aeaf558538ff010bd538fe6bca453af63fac458894a86d7538b14c96c112cd,
  0x458c546594f2117a4751f9fac696a44628c54a89d29e42a514e29d152e81741d6282ad4344888f2a59393141d2753c27a8fd054f26a06f559b04314891ecae31,
  0x4602344998a8d18fa74819fc62a963d85b0f2404d12662a8910163b16b612dbb9ae89315638f8cd22a62cb40a1a5a5ab1d059a81932793f9bd961969d11f82cb,
  0x5d467bc7447ca93054f096a65fa3143f4f758d6a8788a1ad728686a231d1777ba3e07abe3650e075313293a821728f9eaa7478336b68fabca120a4c9fa264bd3,
  0xaf948638c7a196a7311fa1a8d0388b2c444b51325aa8e86d70867e96a47d114a54f2a453a9ef58da06b31961cd2129b0329cb1456869f8b34a63646c4b63ecb3,
  0x4ac051f29e53bd52940c28e3e8094f7b88da8c
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000000000008000800400000000000000000000000000, 0x22000820017ff000000008000000000000000000) :=
  (br 145
   (br 173
    (br 167
     (chk 8 3 2 1 5 17 (p512 [
  0x2334fd5952d2023fd19015d4a7199529a2ab101436ca96d36423d465bf5110a533a3a96b1c8da2268b5d77202b5ae8ab31ca69fa69ca434d96bf97f54b165731,
  0x5e5496777153475b8baa3655cf4519668dd4d2b609154053d2cd6b1116653575668a32cd6a625595591114d90a5763a08a0a433d4a696d709560a5a66a528096,
  0x2d4a48aa025396aab5bc343f5454b5824f486d364222a03a9c62b1d7751e8215ea0996c8942fd44c51982f346e5221a7ac848d99650ca562b30a1a394e8d8a31,
  0xdbc7ca428eaa58a54cf5485623f62a3d6034124225b7925aa092d609faf562a2a808d1406538b169564af53a2a4a562809075de824b489a3ab7d054b638c751d,
  0x60cf52d27b010f54b68a95854b4d1b535159ec84322fd4858a569052f2c1455a20cb3ce8b734b68e4ae96162d324505344c19eca4508f53f452d217a
     ]) (by decide +kernel))
     (br 90
      (chk 8 4 3 2 5 15 (p512 [
  0xdb4cab14eb34f8a5bdd011f280d753a1ae63aac7b99b2b8f8bf0cb445faa2d0465b448086baae2286d74449a26ba8d6231cf723e7ba025d1aecb15645a8d6f31,
  0x4f013ce7a444d14ac82c0449e0282a233dae8a0c04899aed14f449dfa82a035d58ce4286027b8d35195d4ad961fa485133debb3d1ee6ba0265cacd155828d168,
  0x5a5755540465cacd150c84649f213f3d5557222c5699659aac55946b78e8406baab938771cd8f57c51a0ab76bc4427489bf5a2222a0d54aab463e20ad749e022,
  0x1171510d5caaacd22b457c8ab47d0d29c47e1b1d6490d345155885ebf5438089ec052d50d15535af410aecf6024f5015ce1a4f50120295a0ab120a9d49d964f6,
  0x8ad15011592a626
      ]) (by decide +kernel))
      (br 69
       (chk 9 4 2 2 5 16 (p512 [
  0x5079575724abdd015b97334541202c71624a91a2358eb727d96539771567711c59d275147be052d55b1ccb27c5fe263dc775589546adcafa9d462bea70dd66af,
  0xd354a563d5ee8a93b5d14665b454a990b62dc6497258b4c89a4ec130ac7558c72dd4628ef55cc3dabe5bc4566a714368a56839470fc51e968ad04bbd757e3245,
  0x898bea3a091368bdc5047b93ebf2ce5a49d961dc428ee93a8c938e61ce82d332ca3acdea19c689a45b172568615f9a2f50c7178fecb4886f1fcf74047ba02350,
  0x14ad1574c91a6a38ab2ccdea189b1c969132953a549132e43994d5fa7b7f69898ae5012c444dea96b1498c754625ac723cbf0f90eebf9cd5620ef5a6b4c484f9,
  0xc699a2c12b8fea908fa39fa5b8629a6a1d1e82b308ec4c5f1a28ec9cce44cd30d332c6faec9cee5055d5ba8c969a66590d8ea82344ab534959a2aecc486c754a,
  0x26c4c63c7726afc49c96a228f558c9314b11fd3e254a127d7e59d47036b140515113a3ce682d319669855adc3c9622ac9fa0b4
       ]) (by decide +kernel))
       (br 76
        (chk 9 3 2 2 5 19 (p512 [
  0x3afc7b98e55b5c5f8f24e8bf2c5564fabda2a30d758ca323d8e698d30be4e49c58a3ecd199315a5398e8c54351d3d45ca527aac47ac049ea3b15a0927475a2cb,
  0x754113a62cb47b93a589f28aa1aaf09aab2ee3d682af88a9ed4e37a86423dc1fcf655c9c34dea5ca7b3135c1a6f77a9ae8ad06022943b8f71f2842862a428be9,
  0xaf2a7a3abe4f8b331cde7b1ef1b2adf24f43de868dd04628bf5e9428fcc4a0abb395c93d60498ac4629fb410829fa4531cf68da9cb6c5435e7abcae70d94866d,
  0x98d7ef31a60dec734c5e11ec735e3e3cc528f657b1c63b5e8227c5e4d76098e579ec34d1d4293a63aad4e31cafa9e36b30bf3d8de0d4f547cd74e6823d4139a0,
  0x25892ab920ad11a66baa49c8b17aa1aaf8eaac2bd9a8e868a94912bd5613a58abc9f09a579218eaac9ec6da623ac715e7f27c5799a63a3629ca62c5a67b1a68a,
  0xf1b2fe479133d4bf35e821153165ac716da235c6b9cc9f23d5e35d7f1bc8f8f88f9eb130dc8988ac4c57bd5a7411132951563952d110ad726869a424eb244848,
  0x16280abc9f2724f98e5f9fb5d13e8fabebfa0f2b0c75793
        ]) (by decide +kernel))
        (br 81
         (chk 8 4 3 2 5 13 (p512 [
  0xf15eb15b88d0eeab2ddaed12264e9821127aacc4095e50a22549a28d14d27af3a39eebf13a6098e6f3d8948e75f8d8b32376312160b5c224bf6093a7bc4d6ea7,
  0x88a12427c89639aad1b31dee6f2023386714d7e25b130cb4b5572720b1d63863c6dee1dcf749c2ae2693b1d8211e7717e7b27d5e2241ccee37aac5b46c559eea,
  0x5c3f91e3dbdc809123985f9dcf7559e665d1c7b8ce1ee7b8995e6badc3b8f74787717269bdd3e0e689aad6e8e94c1dcda31ccb47c77628fe31c6158e5f44cb75,
  0x4053159c60b
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 19 (p512 [
  0x7b1c8da3a63ac6d70c5b19aec1379731a67e8c59cbd49e9ea5b97d15efd112c73d956475a75d16ea197f0dac131d563d85f4c99e9ed5f410e6b793eafc6d4eb3,
  0x376998e8986394247abcf65be36a7a091f25a7ea0a8eb1c44c5b5593ec168bcc6684f9b51d44844982c76285f1828f2ac9f588f33f8af475ae4e436a3ab73f41,
  0x8e14e26b18af31d393da363d51d44c484a15793a7b46eba2265dd5e47b1c0ed434e56230aab449134c5153d58b4727c62c1c32c7741cc74489eb4cc744d8a6f0,
  0xfe58abc588f63f9b59a1ec3db35ae4e47741c1dd0769aacb735c6151d55b1c5c9a619b01b187958a3cde2dc8f0b12755646ebeaf13a4163a2966293b1da2cb1,
  0x35d17a62a2a58d13538de41d1b5890d63d047eb4490882b1da27baa49e98a8a88fa15154e5621624891efd68abe3aab111839fa41d0d31e3a23afd988af7a91b,
  0x71a65f98e20ed316e82688f53453b1311bbf8c15b8d347d8d2714363b5c41e263d6c62464e5054346d1f6387ac853a47da3855394d18f39515432223d66231e7,
  0x364b4f5839bc90a2a68a2610a4d34582bf15e898e637889548af1011d4fd579f46f1eea9268f52a70ab714a57886a2b134070ac72867c91531ca97bb5e8234cc,
  0x7f95d043d8e6479520fd4160f4551c4b5f280d0c96c6c2bdfa7c913969135b92d8dce58e31caf0a56395e4d6086451e3dbdc3995e89c1cc2a0f473122e672bfa,
  0x44c9f5744fc6c2c55e5f93e1ee8f378a727e363dd1f41d
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 149
     (chk 9 5 3 3 5 16 (p512 [
  0x3b34a6c8433a864f92c39a969494b8f9ec83941398c3a7cb61bc96d32c5521214060e61d2144ebe2bb0d5e0c92c4b941da65f9116385cc44a5bd49a5aaad16a7,
  0x5f4158f1f618c1204628f94e9826f0a9bdd3dc3a0f35182669396188f5ca1463aa69f880cc559b1c7c8391e41d563dd874fa8430d073991e23d3f116987323e6,
  0xf7304b98a9875752520258a868392289b1f0a2f58f0e71f5a88312c37b1c90942515596397f0f75f2ff3f2187ca02cd31ec773202454e641cbf9ed838f1f219b,
  0x5f2636347a7c2ad1e8b7bb4c2a7a704aa74893d8775f6387320ccd18e578c72bd53a59eccb5bb0c444f5608bf31dfa31e42286c73067231cc12e54153d0a44c,
  0x2af4c482a62c7264d71ae35cb982ad46bac5571f2965fc8f4c94b2fc8b264d7202c717ecfb047e98e6ba4258aa6824a501928b935d6af707aaf6839134798eab,
  0xc808ab83a2a6bad46b8b735d622e455b5e2a20efd94aa4504b54956e4060ecd106344993d8de2bd0135d56404b12bd16c718f130b9145bbabd6e31dae2bd3e27,
  0xf5162fd53c8ab5
     ]) (by decide +kernel))
     (br 141
      (chk 8 3 2 1 4 13 (p512 [
  0xe0a72d9cd635b925282a5afd56f70c1539434493265b061fd461465a9fc4696a2d546a79e98a2dd8515c7f949ee06f5ac05290a79bd8ea71ea8094ea5bdd56d7,
  0x5946116cb28c51a9e9e53c7329f41b18b31965bd568b28c5e966558862b9cc0dd96558bd2ad67639e8a34c4b915aa70a3669ce5208bafb2d5eb708b4f9314758,
  0x52ab2524c455c06be9fa86c7252698578732be52b33cebe284509ea284e6b3101334b3a7b4cde2bf970c734e625aa3a31cd33bd3d5661c69d3c2cf0f3d4fa9c5,
  0xaf3fa7cd332e2a49d2bcf64faccc29fa54c86d3caf5892129ec114ab52be0214f3fae4fd2be
      ]) (by decide +kernel))
      (br 69
       (br 123
        (chk 7 4 2 2 5 13 (p512 [
  0xd6f5f9f8f5226928a97ab0c4a521a3abe9b7b13a444af6391324a89abd6e49513478af15e5a9528361d2ca3a7e44c4b41a8c5fa0a2fd3f7a9013d55e5be2343,
  0x1111dc832623ba4a5b90634d1f4718689cfc88ae627a98869af894add06c30bf61841cf55eaba389ed643
        ]) (by decide +kernel))
        (br 83
         (chk 7 3 2 2 4 12 (p512 [
  0x6f523a6092731c8ebd5118391e44d2724f7320e55acc7ab4de617ec128cf611ed34fa842dd664fd27bde6c94890a267b255665f90d2ccf5182469427b2fe96af,
  0x294b70b62fd72202c74554a2e452972b5a5aac304ada38bf1a660873436c656d1c5bcfef61665bb04f328e9
         ]) (by decide +kernel))
         (br 189
          (chk 8 3 2 2 4 15 (p512 [
  0xf0869528ebf50a744f91d2e55659869966a52e5422acb37a85f9e74757ac44968e3786722257c9d8609f25987476991d21b2720a578ee50c04b15a8699ed7e7f,
  0x26c1a5886b1434d8aa11a68ec46bf6f1863060a9093d3f6527c9058a89097e55d1d051212550561b068ea44a5888aeb4cc110cb185769c05ea4a421c152111e4,
  0x92b0450ad51230c5ba4e79b04d30f2c716ebf1a634d2152cf231cc34a95d8a62d274762b47222b3a4a214b531ccc98289808d331d2162861c45133d47a91561a,
  0x22a3db1c7aadc20d5e23cb73d507558f5598c3698fd036d3186
          ]) (by decide +kernel))
          (br 63
           (chk 7 3 2 2 4 14 (p512 [
  0x15a8cb11d7f2714f2ae0607f4b34cbf60892d2cab17e4f501a5957ab578a5aac9f132b15a94718b4b222948f97e96acb54c1c2c55e1f9a61eb47146bf2bd5677,
  0x310628d865f8a33d4c32449d22aa91727a8beb10de61ad5966705330d96598c32cd4632d5e59ca7a82a913c9d13ea32ae0622219d674b6080de430d29665c04b,
  0x1ec8f15f4b66c2a457bf4b53c8b52bd622bd2acb11e65b4c2c54b579a6f
           ]) (by decide +kernel))
           (chk 9 5 3 2 4 17 (p512 [
  0x189948893d1c9395cbf448cb40d3b0114793ade89ac56a14cc721b2724e7a8c72ab2740cc344c81a8af5628c1227671a35528a7ac956220a93ac5135ad1d5f4b,
  0xb123e2747638639415553d939863144389d1d4610d5bc54c513ac3089618b730c9d2c42c54d5be0dfa3d4c32c60657548a0a22b3d1c4795c4968e2ba74659036,
  0x6215d7f1660b8175ad0c29585a3a8c15cd3a3a3c2ba8f070f54c68e2bade02ab0830b741a27476196641c5596f475f861c44f332c939e783088a966223d86314,
  0xc442dd6f2ba8e2b6232908ec44f36390d9395f575035bc558a186fd41456bd45f96f2922650da292c553a173111134950d63abc60bd46997e8995f2924a86c55,
  0xc88c758e2534716a63d3c51706af0b5a7d8d6e2d4c710c41602345219e9214a61aa2d1e4f1524a345254368e4b4ae50505474549fa3f70b651fa90982f518e56,
  0xa30e4ab38acbf4d39895d344a311eb9152c3125a2abebe1414055e51d1c4064e98b1c5ca4e79b4e9f2928a8e98640c9d34d3e17257ac51e23a619673d494ce51,
  0x8a446df399eac469ade2e4c3a6927a18c715f534c39ea634749dfa4c5271072dd8693c0c535a8c715c5b8a6494c334a07479cc045e6b2ae9a64058324ec734ea,
  0x93a829ca23477ecf4264b93d6821a76f2d4a9988a294692d055e29a989322bd3d4120a9f3ce4e4c5259c82bd1c17cd32baa421a8c0af03a3abc3cd4a9395eb52,
  0x4b525574cb905264c33c8bb2115e6392131cae950de61a8c5ca2223cf327da6218
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 189
        (br 165
         (chk 8 4 2 2 4 18 (p512 [
  0xe182a759898af4c79eac1a8eb3938869f32917eb124eab16d5ef313f63d4e4f55e5b8f514cb62593130c8fa7b752eefd454d71156ba623f5eb851866bad556f7,
  0xae89c7d6eb330a3054e15c63a9c7fb3860966794fca935d1e11f6b9727a9cd6e2b263b0d2760d1f1aeb757aac4c64a4c5252bd27559a3072266696a5553144d8,
  0x5fe2e025ba2a345813d4a12ce938a13d5827e98e231139498b44e72af63c3f8cd57a3cb75383f40cb7b79ec8f8a7378fe2ce3998ea714f2724e63abcf64f416d,
  0x1fc9f14c37a2a9e95e286027aa9c4f94e31506b70f515e60a1aaaa62
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0x3d4c6184b21ac7472ce47d01a9d04b28c17aa5b4d4192924331c5bdc61e7aaa90d49490a233d27290a22ad16e92a7ad18e882a422755eb723c92a3ef731daf3f,
  0x825ac869a2ccd715e8e9fa79ce5291a663ac66b91f3118f0758d7c2b4bf29d5361879505ae15fa9dfd073b896a8f0735d1f12cde2dc8fd4d1e35c2d62294a028,
  0x345065991f445014a94f599e862cf44f59cb3a4215d861865331d5f471865b98f6f0c3699ae5a982a79c894c7ca7a99014a49e8a79c9396495210d7295186539,
  0x13a62a3a30d1d2d506af24298d8d27a38c12d56f41ea74d1318fa0e53a020612e5865729ece404f344529908fd494af263632ee30cb5346626ba3b5518280a22,
  0xe8f14e6bcf5074a563530af5bdea93a3a1a78b11e5bc763e18257bd425602c39287a9a38b59c30d8f65988aac94609a6b7dfd9fa9ce498a428a88395295484bf,
  0x52dc8331c29853347076198f670c17aafd5e4a4b2cc50d93d1c838c11fa69acd079e96f0df1f29d2a23e3f9ecb722a7ee049e16e7ec7f3e49ca3abcc75f97f1a,
  0xb834e0e5396ef52d2b1c760a3cd070a783b0c83accac8be79cc483ade42244c323e83b4d2124a69b26a9192a718b41d86549ea9d4a8c75f854bd4b1ae562314f,
  0x4553d14f7f1ea23d07619665
         ]) (by decide +kernel))
        )
        (br 205
         (chk 9 5 3 3 5 19 (p512 [
  0x1ecd3d8d5d1d9632c53b0cb7b1cc6de35dab41c3d4da1eaf330f1657b563ba9c8aa029ea236f13e202cd2d47e96a9d2bcfecba78af27cb72ee5b8afa19edef4b,
  0xf65356ea1b1eb3066cc6c6cb8f840ccb203972dd049ca6a47ef25cd64539e66197520e6197ebd47cf7130735b9e64059625bd4619215b8b32a46197e5ba3ec13,
  0x1415393d28d867b32f2b7517a6598192894da581bc8bf2ccd71e65b24e6bb2cff771416596630d4f63cb8182a731ece07f13ecec131d1e5b9ed4313ecb98e31c,
  0x289ca46f11a3793da1accc795e5097ea318263bcece7b538a723cf3113519e67b2273f32c519e617a79e2cc722a80df4f64a5962233114e3cc34cbbc84fa8cf3,
  0x66596a564b6c34b6c159a404c332deb25182baada2745197ec1b385741ec731a38b6c9492e3c33a862b87aa84de2cd3f6708f27d67632da9e85350c98a4f3d26,
  0x324a3786f51ca68e098bf53e57d34b7bccaf4f07b44cd7bba7ea187addc7a8f70768c186cb9e8619676589857b2d01196b17ad9c8a87ad9d779ea1b6d18f5962,
  0x866f1732cf6f9ea4a9f51d1c3f892d1ee651dfa638c7b3837986b3d1d47431665188aa032741d3e35cde24abd5342598f6f0c7132af5bcf61dd3ed30be4f986a,
  0x9ec163e4052147c5ac369a11f81b0cd115f27948cd19aceb2a94d04d11665b9a6b598861c6d80b34668b6638b327ecf630ded39289f30c7f2dd7e19c338be3f9,
  0x4fa42ae8ef3d4c441cb7d355d9e9fc7e90d4048ea4eb3967b7a1abd1a25ac167a0c7b3af4
         ]) (by decide +kernel))
         (br 123
          (chk 8 5 2 2 4 14 (p512 [
  0xf3d86095f251fa4e93163c1c54a2a8f169bca7e92adc63a4a4462a57b0c4e5ae50a6229cf92e56e29c9d4960e3e5254551e30d2554e148995a619726bad5574b,
  0xb84331c98a731f129428f53f5a26f16798a278f131afd0c9889d7a94250d3932a9ce4dab30a98dbd3f65e3eb71425eafc8094344c3048513bd460a872615d6ea,
  0x458face9cd4c4c48361831cc341e15134764a4c56b471825c8bfc464a80cfcd1b160bd446de534f967578a11bc671f260942831f2508cd2760aa6a7c50f16af5,
  0x15d2d4ae96b311852be2325252253
          ]) (by decide +kernel))
          (br 88
           (br 105
            (chk 7 3 2 2 3 14 (p512 [
  0xd95e3b97a3f5553a9e7470aba383620e7e9e7473fd3c4e63a52a2a66c94fa11d3faad6a1462ba0ecd29eb921aa537921262949fd1f12153d155c92748c0532cb,
  0x47cbd1e631d5a08d2a911e6404a74468240d32a7ae4b390789abc8693a4a83
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xd27c3b9aeab3cc5b8cb2acc118e5b9f64a31d33471253e9326b9fca72d87749c0d153c432fd1d8e0ee938ff4747cd765aac8face9398ea3d2c79a9c89add46af,
  0x99429ec9f1ae8f0ee52d07d58a9c1c575f9fc63a0e2f26291f3d818eeb181ee0657b39a35f95f59593c59131ea89e8e97470c735d9618c8f12e971f5585d1fb3,
  0xcd6e1dd3e24ab7178bf159c197f151a303107a2d2cf7470c6356419f53e3d9fc52d925165214b819ec9f68c7c8f8cd2853e284bf3da659631d433cca59fa818,
  0xdae7b53860a9c8f9431358d4f5ba8c2dede8f8fe2dc9cdd4669e49d4187751865844b2e4e8991e9121a50ca38f94ed755ad4869ea11e4a8ce4fadc2153a479ec,
  0xc55b5d3219a6f19a7b3cd4ea90ee0671dec63cd1cde9380bd674706d4f32e966b88f8278dead22522c735d5649c19dfa668decb35cfe1eab3182a7a4e6387ad7,
  0xad74ae9ea3d603254c8d7295a29d1ae7a8e2a586bd2ccb94963304ab98a721ec60aaccb378a3a065bbd4d768915444559964a5fa6f1aed1a08ab08f66922cb2c,
  0x2223e06ab17a29ca514e953e84c57ef5335274cbce96c10fd65a2a80a06142cb668ab6087b41c63bcc8e9ae4059acb1ae8aa26609eaab92921455291570120a7,
  0x394a64a1e5321396bd05033cc992034f1013ccf5a09327914e5b9064850165d8e962de7ecd08fc0dea4886f50cb719250dae93941494de1fe9e7b21a5e85b7a9,
  0x2dd2c15665a3f014289fa162ad711d3ccce55837aac7b24247a64f23ce7e9127e2cc8f65a942de0290a5220c7929a5ca529ca866fa08b1da5
            ]) (by decide +kernel))
           )
           (br 165
            (br 87
             (chk 8 4 2 2 5 14 (p512 [
  0x4494a22a1236bea321a415827abccf6a71134945962692c547ac068e1eb678f8c12032516ec30d755986d16296740451bd43462abe850c9541668d1639ed4f39,
  0x4a2ca58a27f254f4f920666ca53a252cd45468b1ca0a534d446cf1f0662b95f15e861cd4619aa6ca51120293d0c949a2417168f101af98b47a0eb316760e8e3,
  0x94a027727c20cee3996b471326196a7f5585b55a40521669eb47344b6444f924b1524f010e2819427f2027aa228195cf69d1f21eb472535f58c7f808c7182b2d,
  0x24e7aaac27cc3bbac6304b555eacff011964f9e631ccba08ab92896494d730cc13f8b631ca2c95031eac324a83b468ec527a51d83808a12a4993462a24515948,
  0x2ac89a4a4f56744cae93d1cd71564f8cd49cf541e8e3d49f49d63
             ]) (by decide +kernel))
             (br 90
              (chk 7 3 2 2 3 12 (p512 [
  0x124a839bca09fa90aae02127a39ae7f28cb711215cfe4451e678a96335c3f9468288f28cde49d4f35d5701ba9592dc1fd1f80b5c23ed76196f312b264c9d3acb,
  0x3bf481a0e35d468297b0122a9aa8af9122619ae3f501514d78fa062ccd75cce461c848087cadc8f3063f31186639270fe8f41cf2456425196f112624958920b1,
  0x5
              ]) (by decide +kernel))
              (br 84
               (chk 8 4 2 2 4 15 (p512 [
  0x61bcf3598c35b889d1c418af1f16e59a74599fcf615c6897a8fb031358c3fd3c8fb5d5616e518ce3fb0c7aa26639bc619722f51f444f5146b97e98e669ed4f3f,
  0x1460a64d14962a14265a067f15c98bf42b58668c4652534fd3d488accc29fa7a8f5599ecf3539294e4f95744c60a7eb24aec44afa5265b064cb463e9d061d1d4,
  0x973454f949ae890d1304c3988a535d031ea81a3e7918e6bb058a24aa6cf4939af6724b4f47e2a3f4c116e8332ec7acd4f631a2929862ccab32c90c0e7a444a1b,
  0x4f430cf53f4f33386d264fe638a2cf4f513d6198f1335cb6a72ac5598e6bb147aa06869314e4f514f115c91f4559a282928f386a07
               ]) (by decide +kernel))
               (br 78
                (chk 8 4 2 2 5 16 (p512 [
  0xeb0460bf65214e7b28d430c718f475de636732d7a1635f4ab61b04cb7a894a8f3150c5198eae94e9128ef5938cb22a186519350349d827eaac98a4e7eca54b11,
  0xfad12629ebe44fda264ce42fd8729ca9052d31349c599869394ac732f462ccb731d0318ecba7bf44495a23eb73d99602bb1e86659350328d565e5674c54f1a29,
  0x8250c6191e92acc809f2a3668619af0165c7c454c72c6acd35078094d564c94a4f39096d415453d673032623047168ab25f93d0d18fcc539898772dc98b05ea2,
  0x3058e1ae4959a93c05963041de62939830117af9508a312580a8e7b1013db35eb8f27ea28c335e720de3fb0c7aacc27e7cb0f2e7a9ec5e9f2cfaacbca8a8ab45,
  0x9286bc959a68c044a67a689211a2f950997650c3419421f29ca424d559013d8ae98992c059af5061cc5019e9a27c8809f2892fd9a
                ]) (by decide +kernel))
                (chk 9 4 3 2 5 17 (p512 [
  0x536757cf61fc8555b0450d8b2d863982c31a2909ee26a3286a0a4a65d833da9e5590153d8e4055f2ddfab3538494feb31015094720e07151826393d59a9d9b3f,
  0xaeb34aa5e583318fd8c44e8e60cd7186889fc59acea3c046bb06a3b158217ac0c4d83639410b76be0cacd8c4e4f5a3d9e3e1af431fa8aa4288b0ca196e5b5692,
  0x92a0ea7b060231c888b7418c33f511599562ccab0dea3b396d4e182818a6d052566a233d14e32d9a928a76bd9c6695692d3e2a3054519a33596638344a77ea8c,
  0xb5c8987ede56fa983b818c7b3b463ec116e1ae5b6099630511485032833149463d9d07a38a328e3f946cb0fe63892d1d2729a82d9d4f66a42c30a37eaac98969,
  0xf2ba8f0313da38993f8d112989a4f8f2ad4ebd14e4493d50d7293c462a27a404a7afd1cc704f4794663d9c63c86d7e8e638a3272f5b3c4cc78a7afaa6494a72d,
  0x8946a1b0cac9434f6d24f4cd2ccab40e73251470fd538c35940d866bb452718628c7f5594f4f808b344cd72625c8f52e69e3459f9394789aad8a435253445654,
  0x7901101284c9a396ecd286aab1cc561901202cd314c7a783d60264bf4cd4c9e4868a7b1f973457a3f622113314849296c484feab27216d0655af4b3a9f119e89,
  0xb72025c96e7b3cc8aa3ecba097d0f5406cf4d3ceba40515202cba7b347c99230ccb14f4f47e021fa9cc06aac70c94059a638c7629153f4c711e6598a63c04b93,
  0x12729ebf14eb730c5c9424896e3a9125b07f61b2c9e88f35c
                ]) (by decide +kernel))
               )
              )
             )
            )
            (br 101
             (br 78
              (chk 8 3 2 2 6 15 (p512 [
  0xc9868980852986a7c45521a7254c54f6492127293a9f01455322bf0318701455a329202a2a2259c9cac664e168ea188296f119e866c055a15e63946fd405a31f,
  0x2235cc72dc5792b36730124a2fc1e6b29ca444953daca728924e63a660224b11548c75e4a9484994e5a3151863e847b0c3d9f47e97a57539929471fcfa9129e9,
  0x476196e2d35926250a22a6a7abf13e61a8dfa1a2c71ead328663a4642287251f482a8e7915d9ea4241cc798d659a28ea190b3d0896997b052626189127e86a31,
  0x1113f49922290aa4146c388a42485313e9054c881b0d259cd1c6b9
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0x14c3a3a871f18692b142d59a3c85c98705888c516df27f07f12e8e35e86444b31fd8a69a555210134e8e7735c4787f28f8d33b0c808d162e3e9a9273ba7d4689,
  0x2a3350550e028f1016196ebf5a83faaca534c7c90156a525c9424051f294b72e53ecd0fe55a0615763809a6bf1a66298e954891134543494889f2828f94445cc,
  0xa12fc4f9574f19a3d4f325131b181b8fb47a78ad929bc8a8cd49d0a99698850a0a4b6949e02cd22295638c71ae7f11a1fc9982aac3354a50adc5586e61905336,
  0x2227cb5c2d4cd939aeb38b5334f30112a3b88651b16867f0f258c7930c852fd422851e528d73d5010a580a14568ae4c9ae839fdf20fa7f23c9522a995c866d1c,
  0x2af09112321558bf2ad4216b214c94734d674fc04314b39e901939ae928d788c548a9422e4ee6ba8c5755e3f58a8aca4888c37e9114962a94aa69e16c86c9ca3,
  0xf4c327a92a4461a4aa93392193c54669fa8f8af298676198b5584b37a8c495324c4a3558c315cde17caf30c5595247a7a5095d278aad68e41cb320f3d142a0a2,
  0xc97e99b4180880cf62a27c92c1490a0a790173ba4e4960e9511e4f9a60a12b4ce83b345359a82ce461c86ce30c9920cab5fc049ea4a6191d4c890cf4ad549254,
  0x69cc54120a54b244e4a9a0a62f91fa638c1ddcc757c445796e6bc7d2a474f53e43e58e698c7a09f4c318e6993e18e699dc8e8ee6f30c9fa3a6642c5262a08c30,
  0x19c19a3c5fa7e8f272de34cc78283d1a59b3918e1dc3b9bc9f30e8e8f9aea31fa30c4ca3ea91523e933151e60a1dcc71272bcee31c1b3788e4f9874747cd7518,
  0x2bab50f530dfa8a88aabcc72d69ebf1725795acd0cd4546fac8f533466d3e823f65233eb796e86791564fa86334ae18e429327b
              ]) (by decide +kernel))
             )
             (chk 9 4 3 2 5 19 (p512 [
  0xe15c7f5490120a94a02d3c28c78e93128d215a83b28e06243433ccd323a529866988c79c0d258a927504834443f97e41941a3c0469907290fe1f567a3c555f4f,
  0x424f2224455a31da31f1a72953889bf50518e4790d569a251d9c88d568e44d434a57e50ca324251ad6033f1a65198e808c118f674d4b3b4ede28c53b4cc708e4,
  0x1b2bec70b5689ead759e3e2745152723d8a5a8c74eb443c8572df0af5302a2c1cc0a2a9398e3f4c3c2afe8eaf24aa1a262b37754d1335c5bb1c2bd9e3e3f889a,
  0xa7347b387ed1d07262a3a525b898c72dd1518e5ba742d56f1310767518d328c9ca87010ef292871590d7ca195f8f94e2752d4e45729d6ad7129406be54cfe44c,
  0x45691d6897460afd4e2871d44d6f1535631d21a1a6257498aaa7d2bb291faa1a1a988c72f56b01a392115ab321abf8a911b3c9c639a63f6022a49d94853d4cae,
  0x77a8b51463c9833927321a38f5146c1a18d309a83a6a5f946a1b0c90a953b01186a191e5f8489bca18de419453db0c4e98b1d2428997e8ea958e2b505344a1c8,
  0x2679a9c3d51e5722353698398ef4718730d46acd0c20a9d6194e7b2264aa958e28651aa6735bc7c8f90761a261a705434a2bf43f58689e168e98ca46394e2dca,
  0x54c6998e54e3b2d30b5d0d37e98f3928683c8451a26c112a538aeddc732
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
   (br 149
    (br 169
     (chk 9 4 2 2 4 18 (p512 [
  0x8d3297656096518f01529f31f61ca4b58fd5fe8a0e69ba1cb71869b96eb9499ae2fd7f18f591827cb5c5b9aeb953842a4d1f12624d1f33add9a23e5bae5eefb,
  0xdd013f47bb5c5b5ee31e0b1323e53b4c8da2688d3d5617f0719c8753c579522de9e6bbf44560a43a26c70fd50a8234e02cd09a2bd8e55c8757da62dd5fa5a9c8,
  0x5a8872f45e3dc44668a9889a24447c9823da1d57579a71f22a339572fc8392cab699014d5415559aa79eb0cad8c318662b2672314a72722da2a50696ab7cc4c3,
  0x8f84ece55d15e4460e479571522b1f14d21939505a64392a4555ec117324e028fa22c711eb5a3e2ff595ae2a34d6b202a5555f2cd53869c04a08cd80be5351a6,
  0x20e23cfd39839a859f31c9631cf61a7451ed4d334c718a12c7b80be53512d4de0a43c462a2e3012d741444aea8655e8a9ad64a09f28ca6a56b34c7a8aaba234b,
  0xd1252d50e63c54444f9284fa2e51e20e47c158a415118a9419ed6c7ca9e41c8f7aa6a52bdc304f747a371f1f249d158389e9ee49bd48fab2abc9d6347a9da6ab,
  0x13d22a29cf7608c164ce460d043ea4a528a556cb8a9d1f93c444b5727a97e18ea753cd729f5b8888944441e0af9202889f33
     ]) (by decide +kernel))
     (br 175
      (chk 9 3 2 1 4 19 (p512 [
  0x8b06a5c56624154129d312aa809968ca2a24c9fd94bd16ecb47e62c3668989aec334c24d864c6baa5d9463c469e1828187645b0c539153055629cab5bbe62729,
  0x93f1a663a9d4b47e0a8ca2a1828ab0ccb183818c1619573d09fb1c8b619964fcc188957596b8414b17eaa42965b60a43bf55247d82c3065cf4a9aeb4c21d865,
  0x8769cc4d78aaae22931a280959224d78f98a284730ed6334cfb5384a8798ad651315f4b5593135cf508ab4c9d3066265a067acf43d58f4b88cd42ef395a5829,
  0x8f9072bccd29c3da0ec78089ea3ead9ccd71078098a31e2a8fb0c8a99303193135b90346d1f32cc72bcb52728f95234caf2d67a1eafd2d46baa5075890790a06,
  0xa7a8a769a86ab35e2232c44ad4c11562d4e74320634ea1add6b61c1465c444c622d3a0c7c29d0720f112968ac4d575b0a9324b598834d73318a890b244394eb9,
  0x826395e2647a7b82b0c378d335e22ab8aa9c478af1ed4e0e6b1b0d1b5b9ae334a1404c56588f2bcd125a668731ee8630469cc55d9e85798e819ee96c3828cb14,
  0x2866a4257d3463aba19cc73d95f056183995e649f62f4afa08713f60ac322cab0835bc445f5ea429f64e4f955b4e7a22d63182669a6579571a66395f595acb71,
  0x62cf446e02455fa5ad347ea0220df6456062dcd70e64558e83d0d0355c448889ca9658c45568
      ]) (by decide +kernel))
      (chk 9 6 3 3 5 18 (p512 [
  0xa929b98a9305074fc430cd8aa6a88d8c37a2230602d3ab8f94a51534cbd8f68757a9c1af299fa6a3e5114d50316d9fa869ab1c31c98d360a7ca6b7db1c7ed6c3,
  0x82a26c729eab96efd2fc2947d8093254a3241d92324bf88abc32c8621555819a6cd1424546769a062850334d9b2194a4c295222225ecfe5253d7b58c565a7118,
  0x2b443a72b5574af3360a14305295356386390e5bc15114d48292188a6ac51014e54582a2690ae4acc948999a9ac64666b29acc62a0ce47b4d132228a8a9284d7,
  0x54d19a579568fb1a1c274e632d01314a69cec6abadc39b5e0a282cd116578cd9ac54c51fa242c6d662b112f63348b2bcd7262c79fa6f2924266a4e9a8fd4e622,
  0x30e657d5ccb66ca52655d3f3ec66cd4a6d04a69419fa4eababc4f5215a87aa1d2755d5e69c44334e681ab213eae69ca63e27b4d5154127caf19b2ac7b39a0656,
  0x511e4d56a66c049ba0e31d2a494f227ea788faec545798e7dc050f1126e83aaea787ed3d3f6393f53cf93f55744d522ab4f4fc43a0e9bb15575784d3f49bdcd0,
  0xc99a27a68be47e96a638a154c441cc792fe2266a262a22d03444949114fcbf7eabd8a444b1b354b2c6479963e5111f2595babc88a96c78094d4d4b8a425ba6b1,
  0x45a3e49a0c6696b4365be43dcc789a3e65ae64043368a24e0b3f45606262932074129d4f7e88b20657a269329c98c7d07291155cd1fa694f94bec52d3f7ea427,
  0x20f63259ae9356cc1a871f09fd063f0322aa0a07130a9b18b53dc4c69b573d462c6e26a188b2d45947c
      ]) (by decide +kernel))
     )
    )
    (br 141
     (br 121
      (chk 8 3 1 1 4 12 (p512 [
  0x4d27450a14c5274da7863c4c63966609bc875388f99ab32629e8bf4653da09175731c2bb579e84ccf59a2af3d4c6b34f23a4f4733790ea70bf336aeb2d2dfb29,
  0x2890a14b52629bbf4f52427ac749097eae9664c5fb41588a6a3b4f16a609a61ccd34f8de0dd132bd675753cf49f89915649afcb3ab98e28ac755ccd4c6962ee4,
  0xbb95efd4369a2b6825043f946578ec7b4dc3d8a3a08f53f67eb18fd314999ba1c2be6aa0ab6a759c7c5aa6ea09574d5414dd663f4a08b93f4c1abcc498a3b396,
  0xfd434b9172a7c74a094f57cc753d345090da6b049f9414757ea5cdcaba3aa6cb459913499924b6828ece49fa6e2bd250b5
      ]) (by decide +kernel))
      (br 79
       (chk 7 3 1 1 4 12 (p512 [
  0xbd36beb715e7b96a2cc7b9ce623de5a17ea7a8cafb4c4989ea9eb5305665fae46893d7e9eeafa995b1a65ca9caf4dcf755c44a98446a6bf7b85b9ef393367b1d,
  0xb532cd31a69ca5ac9197353dc58d130cd2e6eeb195f4d5189cc051f4b4f71fa5a8a39ca5a7
       ]) (by decide +kernel))
       (br 91
        (chk 9 4 2 2 4 18 (p512 [
  0x7a8c8fbecf715753e26b1d04669ef5307653ca92bca7bdd723de2629cbf4959b2920e485ee3153194c76d62af1f3dc91273532bd111fa868db1d14e65c1d6a93,
  0x8c5196643b36524a4c51969498a738e8bdbdd298987b5790750c559011b4ab44e5259d3d1f15f1b6528e8f97b956a70b647d1d6689d7bbec94c96a644c44d4e5,
  0x29d9a55947291f25397e29d5694bdea67317e273216395e54d452a6518f54869b3949451a27317b87aa254d3ecb34967a16731316531d1522e5ee6391129e7ba,
  0xcc1598c7304f723e50a25474d89ca42bd162ad4e32c7baa4afa092d15f432ce220cecd9483dbdccd29d4621ca323eaf3356a1571f28ca73145a886539671111f,
  0x347dfa186a688b5c304d73c98e3f4c78f8bf4c5eea513a44a025fb354619a24266b04a5809f27ba8ccb5785f9ee53aac7b94e29d3aa31425eacc31c8b2bd5657,
  0x1bde5a29cd70c77a8c15c8f757a8cfb14eb30b97b9f659cb4314af519671fa9c441ec43ae47eb5ca71726694e458a7a7d7d661827ba1cad9eecb9f74f2d73117,
  0xdcfb086c7e26b195e7ba8ed7410f7519663dc28deb014b673531432ce9e2ba21d47453f4b3528a915611a8d7215ea32cc539a228d5ef59c8b356e7e0a32e4afa,
  0xeb5d15b8fbec65942b51674f1172d4fc66a9e57ce48f94e7b9f623f132bcb529cf751ac76b09fc4d566591f3f4a94e52d5991923e62a7f1358c7babd46314a73,
  0x143c29
        ]) (by decide +kernel))
        (chk 8 3 2 2 4 14 (p512 [
  0x3abe2ccc77ad3e2217ef71eb1f26a9ea9e23e95688d12e56b111ae2e5ee265113e6b609d5f89ca4628851cd255f8be935795f29e96a22f714e7ba8b3d4a63b53,
  0x25013dcfd53c4043698ac2db5faa7b5c439225ad7a8f939609ef139493d57d573dc6391947d3d53bd47b94e2953f518c53dd520db595ab5c2cc7bb465898ed74,
  0x7bcb69f110f796a723de6a3d47ba3e7ab1cb934e2214669d1513948cbababca1a7e86a229c931152c9d3d137b95794c7431cf58f8d13de5a9f8baa97013de722,
  0x7b9a63e519518c114e43932d353c809facb5c8a7b4e272918e34c875393f65d573dccb5c869a9c772ae9fa8621e9607a9d2454731286f552829deac72cd214a4,
  0x6f34d3547c80a3e7bb1c34e028f98e1eb0147cc7a6a6a7ba1c62a023d5576998e7ba9c59a96
        ]) (by decide +kernel))
       )
      )
     )
     (br 69
      (br 83
       (chk 8 3 2 2 4 18 (p512 [
  0xc8c97e3dc231dd4a6b847a26f3b989f8e8872ac7323b5b0ef3f27d4b0d34396228cbf2325fcc5722b7638ed1e222d4ab10e296ca28e23470b344e8ea1bcd26fb,
  0x8e31d6694d6e8e0298ee43b5d1c86a32589471528e57e26cdacde649c3b69a4c10a58d6d5f3cda69f0c135c11ae4f5429261ea82b05661fa9352cf51eb8b51ad,
  0xb18b5d8caba3c1da6156a12bc57cf44791343446bd42bc6d6091a7ba5860bd45cd5cb555d1d6658ccf9025a9fb4b1eaab1ead343bcc0bf21a8c671ed0715628d,
  0x1397a8c75087ab4cc78e886b065234cd7107699aea1afc4c23e269389123d27b982c5212192a5712d0728aa19ed5e0863dac5ea49c
       ]) (by decide +kernel))
       (br 123
        (chk 8 5 2 2 4 13 (p512 [
  0x94756bbd8f527e3d68e771ea8f55921262f94fb4c96a2243836a3aa320d6e21d562ae2613228e3a8996f730db4349889aaccb1254a6628ea26b71065ba7ebefb,
  0x573d156618ee838be2f6a5b0c9f50927317c92d4e4b928c5f96eb1162a6a62a90ad50883a858e24ca15490d4f55e0a1bbd2d5651be6531317e7c96f55e9e2eef,
  0xc3295f2b707731d31b796b2bf05444bf619113e46d5ba4c639465b8c32845bbd515548b4dacc09fa4e5eaab648a94b4b529ea3ad6c315b4b4f555ad6a35c8ad9,
  0xde57d7d152b2b596b1fcbf2f8f6f920b112d64795230cb92bd2a20c5c95f5f30e2216a
        ]) (by decide +kernel))
        (br 91
         (chk 9 3 2 2 5 16 (p512 [
  0x543929898add8c40d725aa3a6392d132b88744c8ead43f69e89aa52630460a067b44ccb1668eaee6b8b165d6c12ad7a1ac641a265710e89a06a19135aa4ebefb,
  0x793d87eabcf5ada8d6313102639053e4c78a8a32d57b5887c99296d3e522871d1294862651d01a1dacb38187323ab5415969308e88e9e2e440d4ab12fc962e4c,
  0x5594a96ca4948c5cfd07a38fdadabcb58af1662fa3a8ca1b06594f52ccf928e8ec76287abe4c947463ca47e90581a5b154e92920b4b60c31c431eb5ba3acc818,
  0xaa1dad571da38a3abcd730cb58b10ea55aa4afa3c742d77320eb2274b1548a59e5154dca591d65d1d5f292bc0c4a68e0faadc150d429f22e4c13e4d241503085,
  0x8c57ca2ab590d8eb1c61ad694a6e224b14056a0f28aca430d525aa0a315294655e2e494a9a82abc82ad5963f505b5d149c962f50d12d6e6b1943556d62df632a,
  0x2c50d3e498a427cc0480
         ]) (by decide +kernel))
         (br 79
          (chk 8 3 2 2 4 16 (p512 [
  0x71114168ea9274a38188aa84529e6ad0f352a268969ac47d9a6296a1dbc931273eda665d1c69d7e2234e0b010d32851510c9389a962d5f6226b534c83a4d86bf,
  0x4cab125a5905659a6a1b0c8ed7e2240cd120c4460651b2c8893741e067c982c556d5e3cc658f2519a6fd1a70314340d86b52bd27151262bde67d94649c238af4,
  0xf330ccea30bea39053ccfb69a1c4650dc1ade48596698d31a6cb18a65a14908cb30cf2a11a61fd4255a1df2196d18e832d033fb0d47113a3b4c43a060a41452b,
  0x10324d97470c63f4d38e9e641c508c181926d3909962a503304d315257a4e0a5d0994168e7989340cc193844da75b17c
          ]) (by decide +kernel))
          (br 73
           (chk 8 4 2 1 4 15 (p512 [
  0xcc9d1da38bf2229129487ad82369cf312744ca519c87a39e6a310e23a7757d96445aea97e8a1d1e061b5114742fda3215f30113288ac4598f93fbcc80aad6afb,
  0xf34703b509af151794fde6b5dec5897e8c8a350d5659d6d8e15c5c9fc82a1cd72fe063e48e98ebdab68118663a4457d1dbd97eada845fac56b1327e21cbf4647,
  0x2af317e1d9670312a51e627c83fb2cb35885aacccb8a8c5638b534c7c87665b1ed77b07715ec69bd6c5f947ad8f3bd8619e69abe5318a8bf588c314d295622fd,
  0x4719651a5a92898b2cf950e7a2860b0ecaf24ecb1965195ea196b3d5888724ecb23a52b1c2a5966390efd20eaf948659527ca44cd99631ccb98a3aa52e455abe,
  0xd715d5f1ea7e8ea888997c8b5829272fc771cc8f
           ]) (by decide +kernel))
           (br 173
            (chk 6 3 1 1 4 8 0x11d10e3fafcb30f58ea5249d214a57e21cb531d67132623d63a8aa52d328627f110af136b98e53d476995f5f (by decide +kernel))
            (br 67
             (chk 8 4 2 2 4 15 (p512 [
  0xe5719b34c82c4d662bd7e5ad4b44c15303b599c648fc578c551d29898b969a8c7cd0d864a4c515e7a9fa15ec13f5032862a2850358accd379828566f32fdf67f,
  0xf4c52c420562f50f54b450a2ab1032ad7992961c4c2862650d1325a19e0d56fb6385f2d629bcd033ec3e626b1a06ab698912545092ab130c2c481799871340d5,
  0x2adf6c72263cd03b59f60db4c7a986699f6bf4e8f540d11226d3172fb10c649028a8f528566699f62bd0721bcd63472264447ea06888fa56c5479b1494c05863,
  0x2c56af30ab446067d8d31466195e22ac730e96f32ca969a6898f344dea88aac44d8e69bec7a95e98a52619a61b628b53f4f51f27ac4c0ed4bb9a27030863d626,
  0x25293c4d3a62b0c58986142c53d58e
             ]) (by decide +kernel))
             (br 63
              (chk 8 3 2 2 3 15 (p512 [
  0x6294f55990640c670a92d606471ea1fa0d86182b334c4896c49d9268c0c609a6f5798c12e5425ddae0fd20a278593cc5552c365840e6e472067a986f32ad466f,
  0x58a4c4d32ac6094a7eacd6212d485277ca0660b0c3e5525898255a447ca0650a962a4f529253033043064e839523e507304b33c9471512781a5264ac55ef322,
  0xb2cd3809e4a1963114c52751e32d064f2863d95e60a02952b9054a4d30cb81c9c7ec30fd3e4c961a3a898fd528c32acf9196598d181a26a91f2a31ea2056650b,
  0x11340c2531369a867d95e7722a818435995e5fc1c3d626572aa445275ac8e174ce6990319cf589865c9e8650c831527c9d50119669a86899fa3f4d362856
              ]) (by decide +kernel))
              (chk 9 4 2 1 4 17 (p512 [
  0x6062ac305e6819e479abf132e8f332cc318679cf5014ab14252c779ac4658a59823052af308f3cd87031e6949f23cd8713628869ea3047b4558ef358d1d5e57,
  0x96455a69d31461a422ad21629e45047b15a9132dea52ac4446860c20ebd5e66598695156948fd5892a2b44eb0ee64565a18af334cc37ac4d8e32c31de6619294,
  0x1c1e4a64a62644c9f91332d4b8185ab2e861ec67b7b0dae28ebdc4c52b0444ad481903699ae14749d6b62b4cd78992a58aac5a8b934cb53c8996192acb4788a9,
  0xc0c2395652c3f2ac3b98e9524e3ba8de607ec708f07898639827908e3ba8c9ba4e3b957031861b83f63c4c36c50770fc4728252a2a46477218f6c77997eb157d,
  0x9bd6268087aa42f330d01a1b1c3626e7991cab113619032ad83070c30b558a5a7a9b52920de65ccf589b1c1bc7b0f473639dc86226b534c44cf5638eeab5f855,
  0x99a6ab03b51b0c314a579987431e62acc5474915898713638518629e4c328cb3799821928cd8da652cf534cb389a3c4852931496a8c939e5e62ac5b224993147,
  0x11514f89956a5a063b91507ddc31de62acf31de975f081a53133cd560ee62ac465a94314a57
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
        (chk 8 3 2 2 4 17 (p512 [
  0xc88389bee52b713111f5ea625ad4343bed0561a7c5b8a123cb955cbf6085d304c92e55e2e54f254a1548d72dd394fc2b6cea78a54d67b2902dd5ebf317c9eaab,
  0x9626af23e5791565925186af9538f8c357e4afb889254c60a4f54f4c50d14517e68a3f311114e95286cf4609528328a98a9c47e624c51faca1c65a234f618875,
  0x5acacc953150c5dcc96bd953d853d3aad2e4a9b5ca43da8a9896b88a86a72fc23f5f19250a1cbfb5847cbd3da1df31332caf8344a12fcf6f94
        ]) (by decide +kernel))
        (br 148
         (br 121
          (chk 8 4 2 1 4 14 (p512 [
  0x698cfc465054e98a172c5554aaa7b054650d3e89d4f5194c90592832d92529f4991970558abc9393d165a7a630d3f5824358e16661d5c93a26c755973435f6a7,
  0x86a118a65a44d14edd45994f5f9311317ea0a9d17e55906c52329893a62a254246606c11fa1225c932fdbaa1a2fd036094f1f70d52ac42af06ad8cdac97260e0,
  0xc93e45093131ca14960a2af31245fa1fac381eac7e99a334f23f9135955732d03628c91053e5
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 19 (p512 [
  0x3afc86a3eadb1d5f55860a1aab30d6e2dd0516e618b34560a7b28e2cc599fc68a329d24b15619192c4d15bd6415d9627aa555925464b34f6228a91582d1606af,
  0x36ea223193153d23359223250a94c54f619191ae6199659cc461966bdd3dfafb18255c4c6095d2634d4e5f655be53a9fadc4e68e869924150d20a3a9f2c13d8a,
  0x44cfb8fa22a3588c335c30e8b032ee314a721a278ce8c9f28a9ec51aae263f4a3c0d13ac88fb0cd721b1398b0488a1a7e889cc62a2ad3162962c717a8199658b,
  0x98e4f54f2661a7c8f94eaa626ab1f644d8e5587dae5460fb30d135099cab226c7206a38a888a3efb20b034c58a10636c34ab1fa8697e89bed4e16c899f6b3444,
  0x1d1515baa0693c4512c11f64e8bdad71147e62a7cfc0c147996232ccc7618c52a614e0a8187e9d0c342972cba7a3b87b28d035f8871dcd14f60a4d5f2a7b0459,
  0xb0fef90ff0d3d8b328c4a847c7d4659a74147655ee3289a7aa72ca7f13a539463cc45f64e4d12329d44e065642e735324f70d09580a2a51bec828b9acc0c12a5,
  0x288735e0610a8fbe50d1922e236c0505a28c9acc0d9a4c4aeb45552aa8fab42ba3e88c64259932ccb615ca73d99c534f944e3e2b9e58f7514e8a8a7868c9bd84,
  0x3ef9414a7a2a9ca071107b7c90181b344c5f240d0529e22a90ae8fa4a15e2a1ee423e501669963ed0322266a0687548a13251927b032fdfbab1775950d3d8da5,
  0x47d214e42ba
          ]) (by decide +kernel))
         )
         (br 136
          (chk 8 3 1 1 4 14 (p512 [
  0x791529ec665d1927254bf44395d5fad53a5eca1dad3d5de7e2e254af57b60cc586147314d503186afad451c552de629cdd4226633f0eac15c80fec38acc69efb,
  0x788a8599828ac0587250c38ac86b30316628cb327419c9d43d7d6eb592550d3d47d372d2b5e54183259ea869ba6abd28f712e29b859af47f29cb9b064a8cd64b,
  0x2d48facf5f2dcb49414de029e8afaba83cf6425053d27a54cfeaf9286591532eeec3a
          ]) (by decide +kernel))
          (br 125
           (chk 8 3 2 2 4 15 (p512 [
  0xacc6c63e67e4c58229b19142f94e9154958a28cbf24e8cd348aa329cd04608f28cc356249d313343062a629315fa84fe434a3b029ecc493ade4c4c186a854ef3,
  0xe4a6d8c44c571b69a9d8f98ab72b29b880b0cb39396b3fa7c12d6629aa191fbaa7e8917a4e54d4d4169d14d8f9fd8629b1f5bad42273d8fd4c7c8cd3c87ec642,
  0x2fc4195cc547c4d5378a85ea74569965ea259a27a9d60d3460d0c1834d8f9fc21d3713a3cb1cacb063f391314f4871
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 16 (p512 [
  0x22d556304b92af314e46093131cf6a71fc18357214cb98bf62a3d4b9324d14e58a5bd5f243732c631c5095e9d8c95793bcc65d0c93956242ab60b1463c05f335,
  0xc564cf68216663a4ec15d4ad086af34d2434160cf4ba886abd8e434416af311432760c542f4f5988f52864213258d634716560c558e398bd5aaad4ef303d4358,
  0x2e4c93445c9eb1958cc42bd3f4556262c94988b359525c1996334fd58cc5a3c9c4c4f98aade8ca4a4c4b3588b33364e40c5a9a2b131455d038a9befa334b53f4,
  0x5154368eb18c84297a63d1d4d1a261a9b27494a78c721b251754ca4a51dae8ea6ac4ababe55ccb2af6b4968f15988564adcfe1a7aac5431425e8bad5e2a13313,
  0xf21c93d4cfeab89be45998a6887928ec13e49d414b18af4fe1a58cc14e47acfed6272a6c362a5367ab1908a3cf429b3d8a9eb219384868b274949ea4a49cf549,
  0x763e4fc6b8cea362b0c305865b8b74495e49d21224598fe9f2dc264c38c95a68a762a7b22a31ca918eaf182b34fc51a7e89131a6966a9a7e9d8f898d36b64f51,
  0xe67b031965a95e518cbaba0e1a2a3898abcc4a6b2d676191f1aecb16f65add031868fd7ed74327a18b21456c6132b31735b68eb7882a7e892bc7e9827a9a298a,
  0xd06a35b9151471f619ecb598e5dd475eaae51cc75baad8211f495574757e7e30c9292a5093dab9ec92ad6ab986ab13d2aeaec94ecc426e8ace64224341929254,
  0x8aa9e2da7b274942b2c1a3ce43d8cd2d572648346b264a7ac3029
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 173
        (br 161
         (chk 8 3 2 2 4 14 (p512 [
  0x727b214743065a829f28e9f6c5242988c17ec557e4848a97ac75396355d371eccb16c2965a7a849c85963db1d6647ca08f596a7f2114e47dea96a3a9ece55ef3,
  0x1c5bad6afaf9632bc9ea653ecb13f8894551c6bbe65a4b44e6bea3bf50d0a39bd8e3a2fd1d93bec3d68e51d9a5aace51e6e4848ea5a65926c527290a63156394,
  0x7cad546ab15e18b1d4b45a95e5721a7ab1c2d54158caf39adc6386395ece5fa4c62ebab596b6652727a392d2cf1125abaa7b1d1753dc23e0a8e9bce6b725a5bd,
  0x24e9f05f9ef47474af4f890aaef730498a5b054756ea31ae57a8e8296755d824e52d51d8e23f535046b8bf60c146b92163c74415ae
         ]) (by decide +kernel))
         (br 169
          (chk 7 4 2 1 4 11 (p512 [
  0x63051e4e52d2df1d22b191f3290f93b9eebf27eb5a4ed71198e90d948d75aadd46ab1665f85c92d4fcd7bf9cd562d415f88a95a71d44cbf4f8b924c66a1d6efb,
  0x27c4e5194fa52439ae1a31d1263cca56ea35ec93afe23e939412f6fe536396
          ]) (by decide +kernel))
          (br 175
           (chk 7 3 2 1 3 12 (p512 [
  0x14a45a49496bc58767b252ab51adc4a53dbaace8e16ea33ccd312d1f32969aaca2bee9f13166898598a3306527ce4c59c4cd355915282af3ecb344de65056f3f,
  0x3e8a16669cc54f3e51db4d1c2bd31538d316665abc66ada63e8a59515a7cc4a09a22ad8a3362b2d13a454e63d5594b53d57c868ef329abd9214a68a5166227b3,
  0x5156ea317c731a623b7334d7228c9366894d9c94a62875
           ]) (by decide +kernel))
           (br 91
            (chk 7 4 2 2 4 13 (p512 [
  0xc2828ea5210e37d04b5559297dce53120a434fb516534f0da57a3290a9a828fd434f78e8af162c194863ca53d4c45eacb0d3f5f647d1d183294652155d1d4713,
  0x19a94a3b4d4e48e99a2cc53f067ba627cae4cd43a8c438b621d4f6696a931f214a87474d751da
            ]) (by decide +kernel))
            (br 121
             (br 83
              (chk 7 2 1 1 4 11 (p512 [
  0x1a8b3144e8e8ebeca78af1fd8251c6f23efd518a7aea988909031560d1d7e2bcf5639eccd9a657859254c744c63bec7b08643acc63abe8e5cd1323aab55e9f39,
  0x51442a2a22ad331ed7314a45c9671f44ca282f51fb
              ]) (by decide +kernel))
              (chk 9 4 3 2 4 18 (p512 [
  0x70960cf47498a62aabf47cff4127a484f5a38f58faac3e4f5a3b2d320b15168ecb5a8b32849d2c44fd47949f42fe523d50d4caacb52825749994a728cb2e9eaf,
  0x154a4f4bf7a8991fc90a7c314cecb21e3e1dc5aa1c4754a7d8f64862ac71f6558aba392d344b543afe7e731ea4867e8f9474a51f107a3a3e933d9596589cc754,
  0x47a78fb19a52c54d110d699461743fa962a4ea8498bd451c7d0e7b15717a62aaf31485a65196a17f314845c97e1f49b29668fd31ccd4344e8c732d3283c5498b,
  0xe827dace2624c31d665b10c218cd31d132d8fe8f28c9619cb323228d2d34e533713741cc7948432b851b4cc715f373f1561fc2ad8e5f90ef619ac718eb3519a7,
  0x74f1827aa7e43463aaccb9caaf4115d908fb44cab8fad567470fb9b84f9dcb615d8e16cd13f8c75191f0fb8fb4ca3a3e37a8f169f8c1131575218a9634714728,
  0xa7a9688198c557e4c4b91bc9334c63a1c0d9a65fbe4528df0d262a7889cc4bd638899dd7eab51860a625c91f6691325acd0fec186bec1fec61eac7558c76594,
  0x1c4858e62a3ef50c5455213d58e3fa94439eb135591f16a69b2c17c9362d6365b341a663becd1988fb66a95134789fca52d13265931575f685334669a63f90e9,
  0x31516521419b95cc71728723a829f25cd3d1310da08bf55cb3988484de370b7138e913475052c6f9a7e6c8f8bf5969f6b55cfc0f94859a7f34c58c96c759d962,
  0x23ab5242a28b58ecf556344599a6b1a94870876996a60ae456b348ecf5f737152464c5b89f6c29393eccb4b65258c69ddeba22a49b1d5710d7b89d3c96a3e18f,
  0x58ccd23c4fb2cab34c772ba3151f20e29ddc47eb2528dec6c58c5252c718a7e98e94d04968b331d8a8f9a6990b38fa52c1
              ]) (by decide +kernel))
             )
             (chk 8 4 2 2 4 16 (p512 [
  0x1546c707e2536b29863c1546bf558434147ccc521475290fd41546c7498fb2628ca3c7aa0aab33693282a794e23df61a68f5584349ce453a3a498f555d5d6713,
  0x7236c447e97e86c7447acd6a9320a3e5051f282d04bcd3c9ea62fb6993917a9ecc49ea3298a431d00d4895c922bd29cde4ca3f2923a948c121cb647d2918268c,
  0x66ab1725293911f277ca3a2e622284a54f8a349d4e11e731a6668cd34cee2bd3c9499a69c9d965592729c7c8571dce643b4c42b357e47566244a5214a747c5d5,
  0x29428d7252b045092252ad434cbf4397b1117286c749394acb222868fd445272fc378c72d4ee7b92d2450f83518cb31d
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 161
         (br 125
          (chk 8 4 2 2 3 15 (p512 [
  0xa13d98d7d539f8b12fc14715619aeb4c94b96085f98292a7a98c549e843cf4bf62d4e5b11087a395951c4fd7ac1a8b2d30731619536b885262a9cb58d2c572f7,
  0xccb579a3b3d02825aaf4a161d1e4f010b7539151fa5aa8c51ac68e406d60a99e97e489462d64b153e4f24c44f4b58aa4a63b0cf90fe3e5468185fd1ca739a953,
  0xcb757c669277c96216d82f316a54cfe5cc74345e63067214f869a23455993c55f23045c98286ac49aa1b1d3e663470c15e8c196a6a98abea98cd1624f96ccb1,
  0xfe498f6a9b
          ]) (by decide +kernel))
          (br 121
           (chk 8 4 2 2 4 13 (p512 [
  0x3aac90a2a7cb2cb38f86098f6353e6c6395e39a3e31d2715e479cd038a8f52e51f0b58f98e7340c21af92e4e64760649d0360c5460a3e495398aabd5647ed78b,
  0x3ea9242b55892d47d03629213f50d3158e53d312432725ac78a8b34e4535621de0a7ac855ecb141ab8af40c5b314869277ca62484c7658f7154989397d495374,
  0x1211fc15d0e3f95e5b22653486cc5623f5213e62ac726290afc2b94d3e5125353a2c721306494b6536
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 17 (p512 [
  0xb633149d3d67b1d14553d6e1464f5565bb5c2e5127bd663e60d4d0c55bbde42f9202a396916e7d599214b5f21ef451fb1d18f2d9888ea5b31172f95ac46becb,
  0x88a0a4759a4156b4723ab74ecc6d618566adc48464966b730e4a4865b4d0f79c8619ae86acef79687badd475ae422dd3f3105f4e95e5353131d396294d8f858a,
  0x3d9bc2da5b569a7a4f1126455c162a12582c869a58cbf28c9f47df34716a92a7231c7b887397c915485398eadc404c524ec727d465f8c75b8809fca331460d67,
  0xaea9ca435914d6193d90a228098b3118e62bd418e932cc9f4ca9a0c74996e739683d13282c862b4f7c9273dc9b849bdd5988a3a93d8c7c9fa2ba7c28dee3dcbe,
  0x535a6892c145889382986f70c388a0a445675c69e2c4a33dda2fd1fa5c9214363a29622b522a629392445fa9622c72228a969264c94e9ef359892147d0114db1,
  0xeaa4475a27ece69e24286a3f3920288c9c61c96b20cc5a99a3728c4859ab72c657cdc55926c7598b731d2722a80da4b322b1d2654a314554b593a5b052429ec0,
  0xdc48539869fa2d4abadcaf828b6c55078891d938a6c748eaded74781aaca08b6a829cb4482cf63a5bd0520b752236519a63da64e5045cb4e4b6236920a5b4f27,
  0x51e624b5274e5312c5824e53151d6b0526a27cb7b58a0a731f4847f8aabe9ebe54622a935bc80adec747c535156391d2cd6f88d7c22668c7c49c563a4853982a,
  0x7ba8c82a8eb793e51c4851d92adc9949c0c474f9618d7599154fd5e51caba3ea71dc55e3e9ebe58254c90a634745413543c7ea6f9638b731c23ec735da2fd3d4,
  0x60be51d1a256c5468bdc579817e98206f6196ef94763e23ab758921
           ]) (by decide +kernel))
          )
         )
         (br 125
          (br 83
           (chk 9 5 3 3 5 17 (p512 [
  0x391e2c73d4d48751c7c9ecc48ca7aa98fd5ad254568a868b2a3f6bac8acc64bf98ca45f9535644a9125faf68e3dc8f2d6b99eea343c45862c67f18e6b9ed573f,
  0x86a987ea62c34e9ccf7472aac18f91e694b05750fd79d9480d56e619a9d24c3f53a6098e49a8ed64c541262a0accc708fcf53179ad6f92831db1c9c2cd1e8986,
  0xd267989cb3698fd44ccd4ea1d4624c4a4445524443d1650a953358219af93f51d4453ac321c4e5821b68a66a3a1fa9d0cac1b588f942c119a9d898fd43a8c555,
  0x2ac930619fec6699064989c19c3b2e6c6b323292a3e0f98fa7ac32e44e737980aa7330423279262db0c5c8609425b1fcb19cd861bd26272cc89966b71e606f69,
  0xc8ac76233d126126d331d1e24d6e558d331ce62036344c872237316cab24c0eec63347ca3b632dadd662548744d6b0e69f2ac5988744d877304702d0e4aa4c4e,
  0xad4644f2e48744e53454551d3e47b8f73d8d333cd4b18b723
           ]) (by decide +kernel))
           (br 63
            (chk 9 4 2 2 4 18 (p512 [
  0x8d1e62167394c61a0f753172754d42a59659aac2246d2cd864c51f2cd7287888a323ec134c69ace1a6b530546598b33d997477c8c116af91a27c8fdb5cdde69f,
  0x11b1a2627ea7a629bc46d6a310143592968d3274a9888cd7c8a33dc9d429ed860f9569fa5ab0c7cac6b314a6696abf7983da8cf31e6b33dcbf55a1ca09416886,
  0xa332ca3b4c608ab2ccc57ca8292a3a3161b639b839aba66afccb0cd65cdc66c9ceef3146314991262b4a988dac40d26a38b91f2a92d99c16cce3f0be06ce60e7,
  0xc93b5a26f7a38bfa98a53baac6191e649265f8c323ecd2a48fa5ac11a2b57c8bf15a5597ec317f132b8ab1874116c7324d4f28c60b1eb31318f8d16096af9938,
  0xa60cdd274fcc59ec6887bd34c134481a3f6b44e5244c65a5a677c9555e4a28a36b88d1d46c317b7ba4e4dc83379635ad130c144d865f95cc08a388a7e4797b28,
  0x4d134c8a594be42a54f4c46586e8e1fc45260ea5a9a6f91ee48c44a3acd060759bb35130f25a8ad66895334f94c895202cd4e84ea54cd6090389d1c3f4788099,
  0xf64e596261f288a8c735aafc4a64e1f2cd2d4ceb31f2258e632c733db4c19c474ea94b2e8e2949687e2b4ced3244869728aaa44c57234e1b1d18a369ae4551f5,
  0x368f77319ab58f6404b9518853
            ]) (by decide +kernel))
            (br 169
             (chk 9 5 2 2 4 17 (p512 [
  0x9152732acb76ba4c1156057b4747e5222ac32ae6a4dd2d26e96dc4ab17e9692ab935e2219b3735d452d51310eb18e6499571fa68cd093a7cf49ea2649ca672f9,
  0x532b29ec5622871ec14359889114a501338679ba3d8627e668ee7b27e535f9563356626f0319a7b8a92cd4d335864396c5a9662e5138f91320cb34299d6e096a,
  0x3f5130da89223018fb0cf7166ab47937106a50b32c623631664196c2ce528e89e963118a8c321eef1f0b616e5a3dbdd6f470c648919444404ce2a4a61eeac99c,
  0x9355cc453e21c94a231d44d7b0c35ee5221e224f02b33f88972871befe7355c7c8aa1a21cbf9492919b3f2fc92a9e2663a9f0f7b18c73daaed6474d3066c54e6,
  0x53f3713a2789ebf47ba7a18e39a26b3114384a50e89abec7223374790158c222473d96c2c4ad294a9948c129622831864191e27b11b1acd6e0b32dd4a34c7361,
  0x14f5490d2f6ab2fc1ed873d94cfc34e5258d5647864c7
             ]) (by decide +kernel))
             (br 159
              (chk 8 4 3 2 5 17 (p512 [
  0x722a4968f650b71fb591f27a7ca9f2910e63a9f39b9bcc808c351e069888ca1ac3b9931bd8b3049a8dae819663dcb35caae2213b29315f22c6c0a4ab9d1de75f,
  0x88cd4d52d515292c73110d4c486a1cbf519065cd3d47a24c512a5f8815ad31699315cd135aa4df34713110dc8ace1927ccc5455a559506ea47e9a92d1ec64994,
  0x44cc63e1678688aa1e3222a5ec366f290f7a2c94446331f1114397e6bcc5276b202aeab2988479476319255d9447d548caaab91751873db1cc46166296af7598,
  0x1ef5943c7d4111eaedc623635ec8f9f2499113d8629ee92a1c6f31c63a94bf51929444c735d1f7328a5b54f494ab1594452255a8e5234519334574cd
              ]) (by decide +kernel))
              (br 155
               (chk 8 4 2 1 4 16 (p512 [
  0x18752f44198b71bbc44335fab8c756f6319aa38b71ee19af713ec12d98ec329e4c53e2b54f61b4ed61eeaa9ae4b69f1122a5a52d29e68bf50da393d5bc76c77b,
  0xe6889694b6b331a3915304cd3cc4d4f392d1e821698a86759d1c8a8992cd15a3d048a855d1d624453b318e8a0a9f111258a864da430c75c2cc63b477b91f1726,
  0x4469ea2a3b1510194d3586f71a62225b22ad113f4f6192947de6c11a21f29d304acca546b723e0b6575ae2213b31315e62b220d895a55961a9f1125af308fb35,
  0xcba24434a5454cd61ab4a39595bd35b2d3c5a98e4e6aa65c4f90ead4987e9471f798b4a3a34f06b2b368f870b4d5706b395547d4718e8779eac6394f698a9334,
  0x202cd56449ece3cd9a4a6b2186a3d9511
               ]) (by decide +kernel))
               (br 167
                (chk 8 5 3 3 4 16 (p512 [
  0xce528ca3b391395d52d5a98f35b98b4c553927260de445586871759ac0c61a077bb58262a343b0cb58c351aac7c96b22a4fa8e629689c63946b322a96adec711,
  0x392725a99af9b9d1d0380a4c2caa12f52d2ae524e417e43a8c8696280a4cb7b98a189ca531a3bdc2f628d0ec32947ba2ab908731546bd9772ccc15cca431cc12,
  0x6540e02182a340c3cd1d519032bbf50158d1c94848ca494c56e232529a08b710ed340d6249e622632d34e1a129b5b4c731192d4a950894a2ad3b5d1d137c9291,
  0x4e4a6ad69aa72f9475314e92d1fa68983394d459ad6f9628bf21a3e50e5999627457264c532de621aa35bdcc59d8268cb6522d7270bd2fd6f2dccb61ca4b1a9b,
  0x27c8713e30d7bc1bcc31e07132dc3f632989962e34d26b6b4e5f26163a
                ]) (by decide +kernel))
                (br 163
                 (br 123
                  (chk 6 2 1 1 4 12 (p512 [
  0x5af91d5169a4450db58bd89ca432461a7a6880b60c92dc75f11b1cc4182afa9b739491d88a63391598897266a3b2d21a9e8c9514cd44d4a2c69a0c988d8e6335,
  0xa0d651d16f929459e91
                  ]) (by decide +kernel))
                  (chk 9 4 2 2 4 18 (p512 [
  0x4dc5410f62d62a5295c93869394c6024f4b32944389358da73188893a3aa50b1cc63a8094a913349cc4c4c51f8ca7248a52f34e91f4347e9278197b2944582b1,
  0x448ab351220c55c9c2256eb9172899f2889e67d0f35193e9162b04519562fcb73c919699194c5264e4d350428c9ee9ec7317994110ed39494d5d527575631279,
  0x7d2be94a069125a79b34948b37993e4a5572711f7ca2688ce53a43428c9ec0d27808ab28d29889e6c308f5b97e4b622379e6b91fa9ca4a8a8b9889e658d0186a,
  0x4fd9e945bca248f854a2b3d888bf4453d8ea742e4d14f5fa7c8d12a4f94ebcec7312f69c88f24e9f7ca628899a254f944cf34a48992d5fa946193179a267ca52,
  0x5f3392beaaa1a7ca5247f06498afa4465a22b2a243f63e47ecb13089456ea6992780b341fa5aa7546d129a7e866d554d80afed6969112de47df247e3a2028ac4,
  0xf62280dceb2898f3b289ec74cd595134e91d49caf8b2b0d1d88894b0d27336037344d6643430e8b0122a86dc69a13f5923e6696a2d9a7132270d0b3202cdb9cf,
  0xf3675d45c6c73d4488fdcc9ea5a5ce5289ac8accf455acc25ac524c9d55a944f62ab4a463a28b1f23a4aa33354b425b454752662d55731127a59ccd69aea4f44,
  0x46996652a4e58d1f18a8fa537512926ad32d62666a4f6b0cd80ae23365a93d35f2344b8a4f2944dfa8ea74638f951929465255f91fba9652e3633e67a166b49,
  0xa331547c466528fac693dac69a5a40d35125954d16ba0c7c5c54129b298c98a9eb4d265c56726b1f24ea2a6a935abe429b459aa7a29452861d356ba2a4efd94c,
  0x4f4b9344949298aa8219a5aa853d2454a932d6bca7a25319a09a2890c7152969faa1948c54b6830d1a66255293a3e312b3
                  ]) (by decide +kernel))
                 )
                 (chk 5 2 1 1 4 9 0x1415dc27e7af307c8cf1540587831f21724eafb31324334c16198ef9a6a3b1f (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 121
           (br 83
            (chk 6 4 2 1 3 11 0x11e4314c3bb1c619a67f1ea1ea4331f163fc9d1f16631c3b12547c8f90ca631d677ba38d331c7c96a63ace4f6344c7b (by decide +kernel))
            (br 61
             (chk 6 5 2 2 4 10 (p512 [
  0x12755ca3e1ca3d3c10d07a3a3e9d23e4f9ea2ba24a7aae41e1a7a9fc948f522b4f59e8e8f87f47d6651d06ab20a49c9953d47345624f54f8adcc3bb3713
             ]) (by decide +kernel))
             (br 85
              (chk 9 3 2 2 5 16 (p512 [
  0x4e624e5155164a565478fdae7e24ecb14c4992765b1c4e9a6fd18e69cfc93ab28fb066e14234eae6594721d5757849aaf154e61a30cbf28a8ad94cb7cdae9f29,
  0x21465269927ab5263250b998a334f8aac4098c16d6cb2cd139382a5736b44c4f57248b0460a2a92abc5acc331e2681c349382e4c3abcc527b5bf68e18628da31,
  0x135a8c596b13152f5928b30cb7ea9b311417ad3e4e4c4d3434f5316772cc3fa1d138f91f49cb307e96a89659676344e7a4348c973312273d21a9ea3a4c503a39,
  0x996aea273d5ad252265185ca0f412660b3193881b0caf2e498c1458e633f3e44f5f32718f13a7c542758ec58f51ea9ca0a994c463b46424c54f1faaaa64d18c9,
  0xa81decef1f10d90a5a9297b9e889a4251dac5fd8e6210798a4b6b0fe63e6e7e3f5138f9134c4c123298bf498a43052d6549723050659a0689cfd0e55ccb97ba0,
  0x5c169f271823f66e96a4a8e8d181a273d0c332ec630cf95347ca4d0d9087cabd2a898ad1065693c9e95a910b63f8695aa06890b9989f2c53362077b3facd0e24,
  0x4b4428c12da4a32e5b31089cc6d660a6e9aa0696ce41eb6b58e62262c
              ]) (by decide +kernel))
              (chk 8 5 2 2 4 17 (p512 [
  0x3a3d3c379054e8acbe53120b45b18d114a5cc64435272102ba3cb3b1c7c98a4a96b168e30d2709969dae521a7695343d6428c912479665de3e7c8f962d8e7b37,
  0x4a4c96362ce6599868fa3c9c1fa5702fa7b1858c662a2be5211521d156724ab3abc94919b4afc589f28a8c71dd7e496ce3e51957d8c8cc0c8c8f94653159ec6b,
  0xc50ff1514268992b124abf23ebb863d8d8b34d1e618b15fdae63472824c67a4c5411193468298cf5fa4c4d1485ea2d5050c33fabc61926b320ab79269fab8466,
  0x8b13467b03ac8c341c3d541b1b16335861936359a3c2e1f2571f2832c48fad67aac68f23eb1acc4848fb1a4ece5043f8cd49c544652594dad7e2cc9320a92a7a,
  0x2bc1fec6b5344c5af658c90cd52920a7ac96f22c7453d6da1623e4b166a8a8cd8e7a2c458a7a92d16e63e5411f283de49095d34652a0
              ]) (by decide +kernel))
             )
            )
           )
           (br 137
            (br 85
             (chk 9 5 3 3 5 15 (p512 [
  0xa55d8562c939a6a794753f261fcf6b90bf3166a63b0469b166baa6b11315b62a21b1f1fcb160c16520eeb735c5be6a9ed4c30cd75bc7fa9c9c47cf7c5cfdf2a3,
  0x7c47d7d1eb8b53accd74796c5f93f27f315047f68a324f51f535ea2629fa7b218698927ca3a247f2c49ea2b3923eb28bf346ae4fc55d65448d15893b47c5cc60,
  0xd1d533bbdc4c5f227e64be4439870560a9cf64fc4566a2aac7939825f8f522b054a56518209c9363c7e8e3dc774a6bf6b298fd464f50871fca782dac7a9f2b5d,
  0x24298dad2922acdbe454a06cdd3ebed30f73f8d3378439af1f17e6b95c4f90e489056085f2cd5289099a3986599ae35cae9d05d439fc9f91d4fd7e5ad3f25256,
  0xc7fa798b4151f49c3fd3eee2aac5c851911f98a828cbf515122494b526582a08c5c7d6527f5798c143f8ee5390343a3e2076b62d2257ca68e262909474546f8b,
  0x12530c226529cc145b93982ad417747d55b5d1d6e83a9ec716e3051e4f9072fd62464f5415294e82bdac5f49abc5ac3f23d865f9fc1eaaba9
             ]) (by decide +kernel))
             (chk 8 3 2 2 6 15 (p512 [
  0x335d9a1865bb351f0a32a5865be1cf216c35cbf2de1a7aa8dee1ee3f91e54b0c7c8f9948fd98adc9f4e86715c2190251a9c8197251adcd707b963473eafd5e93,
  0x19436528f973464c947d82a70d386a0a92a24a29fa82a4a9d938fd12782b04a3b4c47df283a0a55d1f93a7662c30839ca627b97e9a8a54c51522af969a7c5b8c,
  0x391a628b29b29ea81cd69e22b3524a7aaaa29b1d305034a6735713a0a9be54e5b40d822bb532355f4726a182f920a7caceaad06ae2bc8d1e487a3a8e3e494579,
  0x4f1f23e6520eb47496629d2daa9a8ea7bdc699829ca1a1298cbe50d4962a24aa321d6723a94a4aaf7b9052ae2cf05a2a1a34e8f2922a539053e555ab9ea41607,
  0x19c60a4b152c4609fa792bc3e58257c7c5968f
             ]) (by decide +kernel))
            )
            (br 61
             (chk 8 5 2 2 6 20 (p512 [
  0xd1d8e23e31c4f8e90f47bd8f547ca3daea62ad7b32c1be3e2bd9f65ac46598e34546895b857c7c58c8451d970515f114f883cfc2dd62509f46f23e9f2652683,
  0xf415f1f4f68e5ce6eb10a95de8e8f98e891114568e80a3e4de4a9d6584ec756b55adca3905253352ce4a59b4710e6695e478d7059fd864f89f69d4ca38579ea6,
  0xa7d1ca6a0f5f2b9158f8a6a0e93d1cfe18e438878fd1c619fd6649cc32427aa0a93abc16263c4505a3d3ed6ab1294153a555578091d2533f57d0523a82d1d464,
  0x23c467f11d54819b294ea2a216cf4715994cdc93c7d5e203274dc284aeaf47d1ecb07aa1a8a87c8f11f456430515f1165a7c9318e1982e478c7b787aa0e9b91d,
  0x28e870571468f8ae5f5788e378a3c4505438a36b9114151e9d093ca5054391e31c8f05a24939ae21caf
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 16 (p512 [
  0x31214a505b593d1628a96f072225091568a945898e5ba463a264d113c609a3057aa0e8e146618872de3e41cb71fc8296f1fb5e2c8384955f6b5ba0c5bace7eab,
  0x8eb14222792dce651a754a0af9092b1d3d488d3c88cdc86a8a2234f5b66b6b83b2c3d58e938f523cb755f363d488a3d5723ab716b072ab2724e4453783d3ef6b,
  0x9bc1c8f22a3b98f1f23e83a980dea3a9ac69ec75054dd6e2c6b7305354549eb175321ebe1017a92128b2927b1d23ac711e8e8deb78a89528c9ea8a30e2248511,
  0x62a30d674715e61cdd1eb721a1eb4f5888cc363e21a93c867a8a84e68e8ac860a20ca315f4f152c314761a4f6f14659a0e7f88a7c4de528fa6a11f4f8ff27b58,
  0x26692ab3449fc242a910aa33f9bc80a3e3f459a9b272e75921a5ac768e1668ad1e224a66e8f062911417067357862d1d9f2fd374196b0512534d5284b6c73d46,
  0x4dc8a84e98b7b94a2273a3a3eaf35ca3a6e21a628f347578952744e92b47598d70f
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
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 133
    (br 69
     (br 67
      (chk 9 5 3 3 5 18 (p512 [
  0xfd0cd761bdc399565f8ee1f4a1588b32fcfe30cbf294b3498951645f9fc932c4b30755c962b50bf4e962c1368f335cae4646098668a530527f01286bf4553303,
  0x141194ef507a184a9609fc639eca18f67359abc2996e1eac72dcaf0a62558e6b94f434987d46ca70fa53e0c44521454f9a19f629b1d4617c2e42f2a4569523f2,
  0x2d6095222a932756a11aa18092d166d730e0a275ea990956198a5094e5f8b127239c94519e624cb11d97ef530d8e29cad2848a9f25f942c32e56a3048c97e53d,
  0x619ae3b94e0e6d70fac3ba87330c9d0ea4ecb461a4cdab512d7a868bd4c7295826187a9dcad2cc7a86529c7ac1166b508ec336a8c2d5865387aacd8aa91ae529,
  0x9116b9eaa5075399ea295e617ef535d26910ea1d4da49966c31725292d3d5662ccb9798285865caaca529cd72b8d73d4a707a42b0c29e9a4e8a596bccdac103b,
  0x22250d0c932cc4ea5a928f3688d140bd4b118a0d8e649
      ]) (by decide +kernel))
      sub_0
     )
     (br 73
      sub_1
      sub_2
     )
    )
    (br 139
     (br 149
      (chk 8 5 3 2 4 14 (p512 [
  0x7081a19574788f4195723c3351e431db0d5e46cb735cfb34d16a71ee5a9775fc5b9ee63a98a5d3cf72bcd72fe464a5311454b541578ab54bf44c6028aad5975b,
  0x70e67da465a888b057e6b84ca75573eca915248c91b35427d99d86214a10e63b16c16eaf9348c5fae64f6231b20a53698609a6c32ae7a986a5186bf419274455,
  0xf62e6cb34d7253c7c97ed31f27da0c2e59669a2d4a1315051b5bb3f437a829602a08974553955d6f43578b91f6282f591adccb31eabb4c32da67a90691cc556f,
  0x445727cc5465916b1125619ae3990e4b9f6cd11527cb17e99a27ccd21d86a911e338ee3f53e16931bf6863e45548f529f29d17ec561a36af13112a4b4f9965b9,
  0x57519514
      ]) (by decide +kernel))
      sub_3
     )
     (br 75
      sub_4
      sub_5
     )
    )
   )

end OMA.W315_119_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.W315_119_H2_R1_H3.closed_to_goal
    OMA.W315_119_H2_R1_H3.init_r_bits
    OMA.W315_119_H2_R1_H3.init_b_bits
    OMA.W315_119_H2_R1_H3.main_closed
