import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H3_R1_H3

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 133 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 ∨ x.val = 141 ∨ x.val = 157)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hr104_hyp hb145_hyp hb141_hyp hb157_hyp hr133_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr104 | hr119 | hr133 | hr217
    · dsimp only at hr104; subst hr104; exact hr104_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr133; subst hr133; exact hr133_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb145 | hb141 | hb157
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb145; subst hb145; exact hb145_hyp
    · dsimp only at hb141; subst hb141; exact hb141_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp

private def rootR : Nat := 0x2000000000000000000002000800100000000000000000000000000
private def rootB : Nat := 0x20022000007ff400000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 133 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 ∨ x.val = 141 ∨ x.val = 157 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x200000000000000000000a000800100000000080000000000000000, 0x20022000007ff400000000000000000000000000) :=
  (br 121
   (chk 9 3 2 2 5 15 (p512 [
  0x94a184943113257aa95564445f4e498ca48f4942ac992da74b10cd7d9ea89518f5414829ea850ee73458ad1eaa53347a99a9d2649cac47c8b14b5ea88a24f6c7,
  0x1936495191951618a92c441468996a4af55589b1fd7e5cad4b190339892d0c8294c5895a5f2d9217d84e98b2d3d4c34943092a51d3546c147aa4a82a447c9831,
  0xac11529687528c9b1ccb92259a0eca5a9ec14fc9fa66a7a6d86234cd3043f8ce9b18254a0d7e2dd3f2e49ca5a5fb045260a58a72a97aa3288c0c7d8608ecfb4,
  0x13d9ca8f1f26f2d7a8833343f956f526e628a94e8f555cb57e47c444f5be8cd3d66f3d1ea3d5132d5b91f25b370827aae496a524a57e810a3cb54b3097d54aae,
  0x89378f22b4a325a833291f4952d1061da24e6b724a294a140afc4167e2945f2b51f5089bc265b290ad20d297c912284f53e57e9d20a7a97eb91064b612264f9,
  0x3d52d15296cc4a1a5b3f
   ]) (by decide +kernel))
   (br 61
    (chk 8 3 2 2 4 13 (p512 [
  0x53d45b8f29b15a66a0a7d9227763a8c20d567d8e6106431cc33506a33ed123c48f7b9292e48f22d622ac21a067723d8eaf013f3129d5743298f1122af16d06bf,
  0xdcb1162638853356f251af114dc0c29d6e6b8c7398538a520af53c55258ade063c5f68b1721e23e99b05454f5448a52f4f57b8bd3d45c9e38b19a73538cd4452,
  0x19a5b0531dd6e2dcf741a6c9f29c608f96385692a11b1ce641aac5be860ed2b639061ea78a
    ]) (by decide +kernel))
    (br 81
     (chk 9 3 2 2 4 16 (p512 [
  0x50a6c10f94a5864c9628ace4609628a94b251252c4857a98a4c62b114e83165ab712d2e5ea62ce47ac4419d2d4ccb97ac545898252a027ac945298292a4512c7,
  0xf544aac20ca107485408e655c564ab71ea4c4f522af923d8a455620f5455f24cb148aac672454f51ea8d4b6223dcb11ee4894230d1f310b762b049b4564a3351,
  0x96a52c517262a527aa9c7a92d47df294a245e9f3151728aac6722ac6bd3784ab32d454202b53063e5cbd622294528a512c9b4498b3717a62a9329131849092bc,
  0xc4682334a1abd0338a249bac64dd3d99860bc45eae4ab14b2c662a7cccf98a84c556c52a689968be9e305566421eaa0a8eb1cb4a3c845e612a3cf63e3d48fa42,
  0x9427b94e284205366291f3711eab21260ca662284ab23cb799c9f8ac94298c13c9363ddf66689d2ad1a3d503788992344b5157ace48aa032519a3d67292a0462,
  0xa4265b391099aaaa1f30962c445789b9649f9c9a9506864e65a2762ef50b5943372ac9f2733345d2d7a8672b5e31514e454de9a8a71ee53cd46f60c144d93a47,
  0x96a3ef91f2809e256b0452d8a99ab247cbd3166
     ]) (by decide +kernel))
     (br 69
      (chk 7 3 2 2 4 12 (p512 [
  0x8afe86c30c7958cea18c7494af18e31cee5487e57d0cbf9090fcf12e686ad30d564fdf67322a7aa0a454609026d294a75b853add562dca92d539588d72b62303,
  0x5495a5a3c4b63bbe44b56e569af05558b750d259994c888f540460a2b2524a9aa2b391427a9bc8895a608f5315059f99ed6494469e2f5183053156e31cab4dc8,
  0x92adc4f96e15278a9488c
      ]) (by decide +kernel))
      (br 85
       (chk 7 4 2 2 5 16 (p512 [
  0x14e7310a50b6f54060684b0439a5a36b1c4187344aa4464e660abc53c564ab71f230cd76393a35cc78a98281905455e2ad1ea244b65495e418488eaaf619ae8f,
  0xfc3e53a52b1ca641d0c235821f58e418f53151552c579093888915ea5284a724d0c2361252a2a7a98e578af31ca1484928cc44e63c452d12f508d7ace5118184,
  0x13f20c16c6f0bd78a9d865f8b3ab2c3dd5412
       ]) (by decide +kernel))
       (br 77
        (chk 8 3 2 2 4 13 (p512 [
  0x235d2544456afe2f9ae5297e9d2c4ce19c78adca735dee8313a639152028918e60912815b844d9c5be92a0bd422583014792d187a0bd45bbc4b19c8d74b62303,
  0x74c78ac947aa2a8289d13aad2c4ce8f084a9f355ea2a2f4c77a8bd284792fc5ea524091ec317e5311ac716a6698e8aade4b3315a5b8b5b0ca72fcb7609353d5e,
  0x16c2dcb54b1e2a10f128582bd0a65b99a63c548fa5a3e56e95bd418f1f4adea9688d5e88d0a933a14ad4ec44508f23796e408c12dc5acb7a5bd50598860a
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 18 (p512 [
  0x91824547aab33950c613ed5e8f22a25b29595599ca863c436a2b397d91aad17f4ea5216c8f15d7516e2a46152ccf3715a8aca582304f724a62a2b2957c4506c3,
  0xb4538f9444491d85ba34a13c5323c4c747a24e624aaf4b4254a966cdc57942f125235d319ca8619c5b96cc22a433af50546b049b93a788bda189fa245f469f69,
  0x829e23c4a75b88d3c53219d1e892985bd05254e51111e4e5111d90c6698e0b9374e4c75b84333850add5e3c4c750c9d47be488ab29f8f12347135d6e31caf479,
  0xcc73c97e3051b1122a5c96e2b4a71825498f493144e98e993c89aaf4f5788429eaf915a53a04de17a56b051b391521e44f9527529c9d2926f608bf8ac943c9ea,
  0x944573204767d85ea35113ef265f3392b4f4809ea7908f2b57a8d1ea8fc14a3cb47891f4ad2d60899638c12f4f54ebe46b8f1415656096e305eb1518e29c4ebd,
  0x4275608311644e9f4da0fb7526e99b147cac44e2351114256dcc863ec9bd0c62c467e1e337275091bcc7282a927e99448ec928a95b9254450abf08d447160e56,
  0xec44a2afb1323dcc73c62a9fd0c7e284578a123476b135c4c92a1a49557b14488434fe82750f154afc3c552608c1334f11da9d6e1944e8eaa110cc50acd0c3e9,
  0x2662dac62d4f18a909968afbbadc2166e6382a72653b05ae22a7aaea5d1bd413a94b4dc5a457444bf9ba3e4167e4551fb98
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x200000000000000000000a000800100000000000000000000000000, 0x20022000007ff400000000080000000000000000) :=
  (br 81
   (br 79
    (chk 9 3 2 2 5 22 (p512 [
  0x20bf371dc61adca19f6ad956af8f841b3441a3479a746195e8118679a3c3baae4a3d4f126ea9aaf051067d9e2992ae2a11ec317c9c96ef12a65c9e2cd4263a89,
  0x3a40972f526ea9c15325593523acb485e31517210af92dd3230de6a995615f372ad530ab609629696f57186f326a98a5b398b8a5234f115e419e64cb3478b164,
  0x96578f12c4bb444669e2a598c745d87896ebb2fe9e3dd5e399ecb789d11e58cdcb94cc9baa6aba4b177a97d18657cdd4f54c5da3cbea6ea9d5e0a1623f879445,
  0x3ecbf2d5721eb372e44b51f9b972bd8885cadc1ba99e2a50835ea2e829ee578204fe62cdc61a745ea3d823dc2fd6a7b8c32f8b760cde62305572516e88a12789,
  0x91730cb7398772dc7341bcc13ab547e1215ea7af4c5608b90b596a6af9988af17cc14c55b7ac442fdf28c86095b43105a1acaaccb479a8665a0b1f1ee58c666e,
  0xeb0c672ecb716e57ac74327a9a9eb398f87f274ab90b049b8c32de5a5f4a48972d485820f52fd942cb4396a7af92c6733107f19c5f53d5b11862be45fd6cb645,
  0xecaba193a21343566732d26e2ecb5a1909604ab566731f1631927a32d3929e84af4ab9a89b96ec32bc4dc8f619765b95f570f556e86acaa73996884af4cd8c84,
  0x4dd3926e1867f2
    ]) (by decide +kernel))
    (br 68
     (chk 9 5 3 3 5 22 (p512 [
  0xf4a54e4782de672d4f4c52d4618c32ace709475f614a96cdd6f2ac218a7398eeb71ea3e4f529ce6c7ad86507e239cc40ce64da227cca4ab2ce8884b62afd06f3,
  0x5cb555ac4262cd454509ee25a861dd5f052ac488a7a3e53d0e0a559cd6e4c882adc5b8e6ab7c87da0650b34f512566a7a852525c98ea5589ec2c67319d6e3f91,
  0x4a0c51f4eeb72bc5f30c3290a419569922b2988a941327f23e6e5398e1ee63dde523168e1fca723e2e1642599c4f1360ea0445b1cb91025c9dd6e18a772345dc,
  0x788fa429025c8ee22c7720d325584188e7126485398af3d4858b88f09eab0b540d5757658cb26c63a348b88a4caa6424c547d019498eb722e808a97aa12ab456,
  0x966c056e182328e67f29c5d94e8f0e649549949e2b7186ab828788e63c56f05404ab4c878adc8f2ad1731c23e4d9cd6f5b7a89c9cc9b4442faadf28d02599c8b,
  0xe15eb731d562ac55b045b9564eaa6f5928832acc12e6221829fbd60220b313d43365a8a9e29ca224c60ab71eaab7ca6494a3a315e288956809292ac55a52f112,
  0x72b72ea5597305398cb1ea5bc5d051395a92a4eaad117c86692b1725a04789f63c6721cc7f658418953dcc5a1c153912d214b92eaca2e60af523e638f19cc756,
  0xc334aacce841916314f522e723b9756e454c51a5560692995eb788be42556e8a8c3558a1936b7828b732d5b0a6284ce2d91ec311e5ba6e2e16cab11d20d175a9,
  0x2fc47334966189e29917431dc278a641994b912a92982889934456e690659dc7d2de0a1cd0517c
     ]) (by decide +kernel))
     (br 61
      (chk 7 3 1 1 5 13 (p512 [
  0xc589471565f11a862acaca027a97c9b63a745ddee1ee4097278af4f32ae8e5d9fc398731e2bf2e68e1ea23105378ce9b17a7a936735b866ca4c7588bb31de6a7,
  0x713f2ad6ea3855a0cbe771061ea5dade9e2628e9eac753cbe414671569cb1d5e2bd054dac45283f1dd7a6395a20aa5989ea286b720d7626325454bd24af558bd,
  0x50c3c4c70e682d0c5ea0c8eb
      ]) (by decide +kernel))
      (br 85
       (chk 8 3 1 1 4 15 (p512 [
  0xf4fcaf15ef93bac4a39965d8bb2787332c7e7f0f32f837d3d6e2944c576529cc5f3b86097d5e14f5fa745d9867aa34398be773f88a9e2579439cb0ccb1dd1f17,
  0x511f8c2833995eb723c3998e5788f4b5ea424af8e8992dc549e25f2065ad3e624243d5099885f7ca548f5d9093d53f204950da63bcc4c8def94e9dc3ed166585,
  0x951227aaec612342f98a4f13a629557a87add44cce43cc94be659bcaf0f3495392f8f330d3a8b1065d84cb149f8
       ]) (by decide +kernel))
       (br 121
        (chk 8 3 2 2 3 15 (p512 [
  0xdb0cfea529e294f93984b26d625384b097291fca72057e4793a8317e398bfc151d639754b4c13e5099491e11a63b3539424b5588f52fd3a3f92928ec72fd4f5b,
  0xe54e14e9b4583293a7db0cbf3fb042e56e33877478b90fd4799ac6314bd2c49b98e94be5f73f0e6479474cd4f2588b7d826c467db0d3a1eaa7a34b5588339f64,
  0x6c66bec2fd365d98e7d97c306bb968771cc6f66837b0c47d9a5e9cc8b7d84b2dd6b12acd4d89ba5263dac66d2e7213639adc9d2e56af929e4c9764d8bf4e89b1,
  0x19c6f2eea7976431cc669765ca
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 20 (p512 [
  0xd4c520a7a98a7cd0ca5398f54064ab71fcde50d3f404f50b982a5263c5431d9a9cbe5620cc3f0e2539f6469cc14c730d87e7f15e2f87e5f8ff1722c589bd3a99,
  0x153e47890241d0ce6bb041b04f92af15788c354d1d2e5024550547652a710a1ea735d8b94a54e8ec4439976809ea53c956e18a81a86b19393dc8294e812e5363,
  0x15928bd17a5ba5b093c4b6ab296be44f5f278cc5159cc5c7ca0a3c4409e48d404468e6338fcfe62829bc4b9539574e4ac94b2924b6f1f6a1cdcc58b8c7305391,
  0x91e57b04ad788771ccb3a9656982c31be6ea98b12ec2e515172f19a94b94b0c94adca3cb6ae1e4030ca41adc6f14f9ba0b310c1b4a5a2fea63d53a94a94a4ae3,
  0xb3154e4a31f370c59ea3a8ace484c4432862a0b69aba82426628ac965242450a0a7dc54539773108f3c8ca5cbe57ab10792fd865b8cfaf4316c6214e73148461,
  0x95313053584b151588823cc72bcc59b9ee4248298aa5304de8ab0c6291f3158252d37988a5404c131c6290e668ca2ab792ca49ea6e1bc8aa3b3754e8631c66a3,
  0x760c25326cbb5bb1d5392c14668f718ab7848f1414284bd41ab783a780c1829fd8737658bd404404f13159a5e8bd9ab04ad95754d5b9ea6af9475159c842cb42,
  0x720de2351522c673dcfe8098ac30e260ade6e30d1ea99354846196e4d6424f63a30cb796ae55304691623cce7b9fcc5618c14b56f37ab86087354a1262b0cb71,
  0x8f02168e81235e2a714e5da0247d3323339273572731d78840a9d115c86523ef19badc37a428e9312dcaf4762a2dcf7528a708553916b714e5ba3a409bc7ba95,
  0xf79b9e26710250ce6af0f217c6d468f1029d1d7e9d12c9b339154b499ae4f17b9fc4f4f24693a6293111d78c24ce
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 69
    (br 121
     (chk 7 3 2 2 4 14 (p512 [
  0xbb0c61aac9d7a94ec123aa3a4a2d4f2295632de59cfbbb9ccc34a81f4851ce62478c3a1a55ea7c8c11eacf8f54b473628f53a94ca78289fd0c7b17d773ed62c7,
  0x3853c14f55c91d212315059fa66b729e524a547b7aec9b8da5d8bb465f2b52ee41482aad6a61a943d54729d769d02160a4aa6f09206b95b846cdcb9484ab618a,
  0x2dc1cd6e5
     ]) (by decide +kernel))
     (br 82
      (chk 8 3 2 2 5 13 (p512 [
  0x33ed5e992126b9093c478a064f5b98629c5252d1dca92bc57c256f430af2a4c15b98e61c9440c775b986639be0a15eb7073a1986c716e638f656c2456bc52aab,
  0x4460a8492a22851114fcf15babd86304acc04f18190915d0199ca4285864d8adadcf930e8630c63adc5493af5455019290331c4e98ef74862223ca13c4649e30,
  0x1932550c41bec95a23031521e2855d4b92b60625b31186c7928419d453a6c6294f0360c145b90518a8ac
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 19 (p512 [
  0x5468bf17278a54ab06731c7e56c94d5c94c956e55c14ad9ea55b1461a75324cc832ac14cc3a18b72ae4a2dc5f41c142ae0a5b93b210b5428c346875569e53ec1,
  0x981e62af90ea90ca43a8d20ad3a8d28f2e6ae4dcb9a1c158629e57ad43cb147c9e290a5257186c717240e9ea755862adc84b0c548ad2a543619f240d562ad430,
  0x80c44be2dc5b9153ecf939d0eb629e57d0d0312b4cdf31515ea78bb8aab67cc14f692ab4207292d4f550c4de569297394c167a18a5dc165a424b93e5294e47b9,
  0x2bd65504aba631d4ad5b16a4ac5431c5aaae5b2582a3c3c4b18e98a8287b9624ca52c51595dc15f2176c1adc9f20650aaca4cfc7da7b3925b118a8f9454a798a,
  0x3434cc9f0b19493a78b0c809e292a23036287d454f91155ba4b835a8b526eb73c52522a8cd2c53ac436a2a7c9153e56a1e2bb2d461be43c57653963157aa5556,
  0x37b85bddd154dcf756cb9b791d7888abc55b08996c960a4548a8a98898e5f18e89629150f77a9153d5f3114ea647c93d20cf110678e0c588af2a52a997a85793,
  0x2aaca1a061cd8e5c94f1ccc72bd3f6bd5b2126394b31cf290d8d035586d948a9172468dab727c30e132942855952579ee733d94f20d032fcc730d3b1115215ec,
  0x6bc0caf2ee8692d5c959ea27f051052ba9cbd66229281c14c59fc743d66263cacf91f22ecaf31eea9ccb47a8752060a7cc56864b5030ea4a9065f94e44bd5159,
  0x4258318e3d47b8ea433f56c474a798a6627f035c92d9bab7050f58e8f64765296ce4819099489b63c942bd372e60a9ca5292c542be525c8
      ]) (by decide +kernel))
     )
    )
    (br 121
     (br 83
      (chk 7 3 2 2 4 10 (p512 [
  0x154982262bb40c90a74c1c5ae41ea1db266f19d8623a82cc4f92735b39b1c3e6128194b638ad106c560ca46395bb3863bd4f92973e8185cd43bea52bba79367b,
  0x56c3e686a7aec3d62ec11216096a486b6c9d2c425315d93
      ]) (by decide +kernel))
      (br 99
       (chk 7 3 2 2 4 13 (p512 [
  0x22a50907399a8ecb142c3131495772d828398be82a1265cc458996a54aa3c14deac58bb94c7aa240b8be9f9d4e611aa9212ad27456a3a37a945493a58bd51e7b,
  0x96428928e829f27aa6e30c5f3d52a6f0f9224e6307373e5437a85f18a73529dcb1963509214147c97ce61cc50f06a53bcfc56e0a295eb4b1ea2832521252c756,
  0xc596d1d430be3aa94f92122
       ]) (by decide +kernel))
       (br 78
        (chk 8 3 2 1 4 13 (p512 [
  0xf0be4dd3e47b2cbb1de725c45dc7d1d5cbd44dc676688326d292acfe478731564f52d8b9dd471171dd2a58a3d760a5669772d46496ca57e26c47aecb92ad6af9,
  0x8641a7cab4687f19c7727d02083338e6c31bcb552a2427d9a1dd767b0a59a86094b3596a4a09f2fd9a47d2d60cde62424c12ee2217ecd2acbb3b86699d9f52d6,
  0xde335065b4f89ba2e9f2acbf3fb0413ecd618de19ac32acbf8b8cb3ba94bb0bf1dcab86e9f1cd7a2ec47b0c6f1
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 18 (p512 [
  0x4cb556574cd17666cb42ad6ec1082b066eaa8cb98898b364b099493f2ac4496e26d56b50aca8f0596a73034789fc75051ea6094a15cf67509cc24f58ea2572a9,
  0x9e61afd06296c1182ad8f74f4f83a8f24fadc56a6ce64fcb514a27309416fa9bc744163a9291d7a87f1dd4a8d18a5d8f5315822dd379f87f1dd4a234a52b3114,
  0x7b5f841cdcab1ec55b1455a0a4097289156bb10253c814498a674f8a5a9e9f1964cd365fa047aa6ea58bb5fa4282aac30e121373782957293fb0416c75084c96,
  0xd115ba6c424f24fd7f184de4a90632cfeab2e45589b284f258a3d12b529e2ed3633866a0ac326ccfa5a30c9b33ca4ab4186713252852936b794956832ec4d956,
  0x95b9cc47cf245cf95d898aece6b94fb341371f4b66e5f9725d8c516e8489b96b2c96902bf25a4e52d7aaac84ae5f2212b740c4d99c4dac47f528732fc7f09ed6,
  0xdeb999c6fcfa96b71fc488cabf1099b8b2c266219650c252d5284f4e698adc96afe7f2941969234a52134f17c2f8f6449220f64352cce26cc3294fe8114a568f,
  0xdc3b9cc828b12ecee618575fca42b8f62ecee37ae5364245cb0b3f162f92944ccfab1a3e5da243a882a1275399766f2fc7c9125ca12795b849499315411d4e62,
  0x62ca4aba532d0a62fa9e619e414b84a4296aaefa5ccc45c956424475314260a7cca56eb3a8f3f0f9ab82b9fd031
        ]) (by decide +kernel))
       )
      )
     )
     (br 85
      (br 71
       (chk 7 4 2 2 4 15 (p512 [
  0xf618d7414be222d758878c5c3f2dd5e2bc3057a7aa0a5895ec332cfe830ae3d4c578a223d6022de9616cbb2bca7828af1e28f95c61a9c6f4a9620aeaf26cef03,
  0xc7aa2a1be0ac11ea8487aafeb7d0d4798a2b251154252aa5963115d9370764dd4319a971757b0d531ea96a22b7aa64fd573c4f504e6b87f4b22a7ca549ac146,
  0x1150f5be93d96a12795db5c9504352cf2538f94547ca2a1dd
       ]) (by decide +kernel))
       (br 146
        (chk 8 3 2 1 4 12 (p512 [
  0x74f837c1447ca15ebd4f2314a15f8a1943a3a9f050c72de0a5fd2e622d30516ebe98f09063a2e8d82cc642c111132d7a2dcbd5f84e97b114f52a18ecb2656315,
  0x1d960fe44cb51d176f5445323d40bd4fb7a06bb12132ce64db1d6e162f526f090cee051a4a996123093d49b4483ac154ab75acc44d8fe2870953c6e1ec7fb791,
  0x968cb84abc9d25a40d2aa59865fb1cb39aeb50ad84987210cb8493a908bf414c56386393af5315523d49d4cda4a79ae96a0641458b
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 22 (p512 [
  0x456ab71965b8b782aa4e61051e49139adc6289e5f93a5d9dc398f6a7818c31dc5f8a92d66e51cf93bb2cfe136b717c7b0f965876389055b9dc0fc775bb5d5e83,
  0x3d015692d88c0c6b8791f28ab5d3f4b437a19090dcc317d8250d0930d5a2dc3717cc322a90a5ad78881dd76ad286cb17a4491a78ade52ea607d828913cd0d534,
  0x6a788b7608a391d3d56f3117a90b048ea97159c841662cb18e548232447f1dcc727596539ccc112d8a87732e3a60abc475153068e53d3e864e465c54a517661d,
  0xa433d0f54f4e663d21aba9e485154c6df4b0de65ac6873920a1eb1516e891153d57678be49cd2c5398e4f8f94c8f9454c735d5a9519f5dc14e660d4c3d62a5dd,
  0x16587e7f14e9b921416866f61b042b6fe659370fcfe14ccb379170cb305159ea43570bd29cfe56315153d43fa58f54d4f92ae9aa032118a4aa0223a7330d2b78,
  0xe4375bbc53226b092132d27ab292b4b5f214cf73f18aa51967c97663c549f9419591d8fbc55a32c4a8b722e5b98ecb8a82649590a7a5752a7e7357d0c31c2792,
  0x448918a9e43b8fa88923215a85d444d71dca123552b71123f911909171de7a4a844adc7778b2c23a8aade423d52ac739986444f91ecb922a80b1c1fcc7399051,
  0x47d471dc8b9e2c322a57a960ee63b2d2a31e420f55fcc7299cc7f32d871101ed2d5bd6ebb31dae14cd725a46a424c52178890cc6de244389f45d511
        ]) (by decide +kernel))
       )
      )
      (br 79
       (chk 9 5 3 3 4 19 (p512 [
  0xcbc48f22e19a7acd5115e9629d6589b89c5309d02c9b9b9e214f99cdf06cb29cfe22a619f6b722a7c943cfb2c5b8f731502c116e658c19cbc4608f17dd4d5e83,
  0x99ec5f8c32724e5867d97ef123c2dd865f89b4b44d8fc7b669e445c4729c8b9ee3f61a74274f161962a92d87b90c7b8b72627c94af79b91e17de2c3398fb2049,
  0xf2ad8f74e49b9763e672b70f72d5eb112225e96f258a8cd19a4795a88b0caf529cc1824e9e23255e2f447c94bf4d90e661e4af16e2de2a7c8b954ca188aecfb3,
  0xf7b9e96b7bb0c5b85f669ee539c85dd1c12c259fc8f61a2a29cdd530ee2f853a98cb2ecc347a6e4b3311e5d8f150c6299a78a748896eaf16a4e96ebb16e88a6d,
  0xa3c5821825dae68692c14de13679274789ea2e52a50d25828f18aaed1ec30272366e5c88f19b372585bae5372bc8629860b3e475155ba6c26d9a4569652d7229,
  0x49f619b933dc272da74608c132e72f11820f256b364a888339eebd45e720f59cbc48d4290c4d9724e9f628f5578c54fe1949d1fcf722a60bc4b91373c4a78319,
  0x4ca2a7a8ad7ca1488932711222e9d4b69d0fa5694229cf23c4a77b8bf16cea1e26096c608a65f4ca04ce52c66a967b96c33696810f5608f52b55241596b91ea6,
  0x1763edee2bc66866a14b68914c3051a7d9d416d8254bdc7c8b646ad21428acd53d4ad824ac7db0460cc672f10a72b4891f59a245ee09c
       ]) (by decide +kernel))
       (br 71
        (br 65
         (chk 8 4 2 2 5 15 (p512 [
  0xbaec6730cde2dcd713a54ca56f15e2fb2cf6b122a5a88ad952d4fc7ba181d4cb5ea3b09406221f31528654cf19eaf45792b4deee3d8b6b73c9157b91547562fb,
  0x7ca05110a73f5dca5374ab0c7a929252bb08ac1542755b89130d7a0b59eaf53a284c32dd324444255f292754acb1f29f8d75bd7654d291768a96aa9be4a55b86,
  0x5e789051e2f5424e6212949ce624f5052eeb7e7e3ab70e62b4b7265e24c4ad15eb70a75a44b5e90a56b0511a59250992b6cac126a94a6eaf828578c13e48aadc,
  0x4aa22d71352051129dae29d5e7b12a94a0a8a8bd45c2b6128aca5
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0x528e4e8a9264de7d95e3dcc72dca3abd9f999cd96265051ee9e9624c4af454c192ccd3615c6f2dd2b24a9e962af0794755e5eb2c2356e5e8574e66637a6e067b,
  0x2ac31ea2ed3f4494ab1326cf89641475118e69b819bc5b8b712d52d7a4a9ef114945c9ae2dcc98e95e35d1d4173e2dcdf433993928e57d0d2b0fc53999624e51,
  0x4abd4c11e4c51ea8092a58e0c638bb58ca4234852b4b1285763054b6399705618b954c2d56e793dc829ea6b86e2b89d33b0d360e65dc154b25425b2532e0a305,
  0x89d8ad2cb29960fec118263cc64b0522e2fac5862dcaf2d4533e4ae9b07aa126b88e9e525a9adc8292a18ef72d54a14a4c8ea8ed6c95cf8b518e92adec6cb398,
  0xce647c454891dc5b2ed6f050c36088531e2a52a545b8b652ac606cb0f7888a5928b5a991526260a2b254fe66494c12244960a569e45aac6062b4bb16ef10997a,
  0xec6731e12142f58a92d624c4ad2e5372ee96896b1e63251422deca564b744b060ac317a5b8a125278a3aaf61976284b1d6c4697a7abdc849e412b3720af157b0,
  0xe29bb067a324a128e1f97c8d1924c58e5c93a5327e98a4a2648d9c911849cc3cc546094a18ea5848c91e6021e4a17c8a131c658a92c96a2a9ca3afb4a83a8fc2,
  0x60dbc4e31e7f33177298858182f50a469330314d2a7b95c9284b15e7899ca75eae2496ee5b8f98b9354958a3e47aa65354462a2b47ca2b3714356bc4568f52b5,
  0xa6348f98489ebe5153ca0a730ef031e26ba073127e3993f448b14162b1d23a8a8c7a18af35d530e6
         ]) (by decide +kernel))
        )
        (br 61
         (chk 9 4 2 2 5 16 (p512 [
  0x3176a1c957e0b76688ca5b5c819317893a6ba6d4e414829369baf432e0ab110519c375b8faf11946597a9d1024e87d28652a523a274b15e8651969d3abed5e83,
  0xce9b294756087da6e7899d52284335e257162548dd760b7244467a8cd244bebb12c5896e9b3b87cd4c2dea692a874b29615cce7ba6ca9bedae3d5532ec549774,
  0x8910b9f15a66a3aaf15e7881739d3c8e8912845691c50a9ce629aecfb23a8a8bd1d45fd4f52e6250c15154064a9b5bccc7892a328b61e289415222549b3c83dc,
  0x24a4e9ea4555e54a6d63030f15e8994147ac553930494be43baed5e2849eb24a3ac4c70aea39923255e324ee2057e4c58f254d8ad4954332463a729b538989d4,
  0x2af1ea9f85735c1f8cd7a995d8b92bc9fab46399a20ac149539448c153adc4e8a1608a12bcc9928c19caf46bc45361422862aaf4c49fa622e4c77aa2280aeca7,
  0x530511a529d49ba856e192a556d5ecb3ee867326e1e575294284e657a2a895b97a4e8fe204a931cf10dcad153252bd6b86e64a9c7a9112b57a7f105508795e99,
  0x9d2dc66888a4ac9638891bc795b89fa2ab709d5e8bd4a9ef11495760f15095263adc7f18e5c93b1120a204a735d7aad1ae9fabc294235
         ]) (by decide +kernel))
         (br 55
          (chk 8 4 2 2 4 15 (p512 [
  0x154ab714a77569534a5052568caa63153994b046188ead1295d89d4e32c4d9ae4090a136a5224e61449ca6e7eb717d322a44caeca74dc1b576810ad5da756283,
  0x3495089659f6a51ae3dce610539aecc121894b0e7ea15b93a204f120a809cc5ba0a65b0c5bbe49c89cca5055bcfc5f4d8cb2ec82843414c57c90518a50ce67e3,
  0xcb1e250a3a8aca4668f12858305ab864943294164a2dcf10f52856e2de4b53398c116e549cc304994093af5159948734cc04539964c51d9cbc6069b1421829fa,
  0x49d29902c11d8f51428fd0c963c48f91a8a9053c582531ae61a0a305039488e93282bc49cca67eb70f9225e294a4ac95da9c771e25d9724e878942cd4552d948,
  0xfd22ad3249945c81ac460878d0d2531e0a4fd1522b251e282a4a9cb06524149fca4b90f94891aad1224489121
          ]) (by decide +kernel))
          (br 65
           (br 76
            (chk 7 3 2 2 4 12 (p512 [
  0x23397e48878adcd71f2789e4915d87ca0a7919c33a945ea9d82810f588a4a4fd4e4fd7629dae0febf29c42996f13ed0114e5f8c178a02bd222568ce7dbe4ae9d,
  0xdcca35c7f4b53f80939182336726bd3d317cca40f9f2174b7608a10c35b95b3fa185f3e43e56e56b349119a7ab067213fa1b0cfb2b4bf52bc41ae893156e2dcf,
  0x752256ecd3dc7b8bf6099419e4a5dc60a
            ]) (by decide +kernel))
            (br 88
             (chk 6 3 2 2 3 11 (p512 [
  0x176bd15e336628a85292aaf329392fd02cb13a53ab44aa7e469053e6520f957c5ccd5c456c149e94ab8d4c368a566ca43aa5282c5502b7
             ]) (by decide +kernel))
             (chk 9 4 2 1 5 18 (p512 [
  0xd13662a6e3ab050211ac3019d6e5789c5bcfd865fa0743789195bd2914c29cce65b043d5967da22850c351d033dc7d658cb35c99b0cf94d82f582675395d3aa5,
  0xce1fc6560c05152969e97a5553d6593709182142892347765a0616ecd30ca94dd5c5b8ae7b95230e03119487d99a8186c9b22e828cd948cd3ab2c7d8cd3a94ea,
  0x963e46699c788a1315f240ca99874312b119fadc629dc8e88ea756a04488962bdf6658fb2bca19f6cb44828623b35122e98ab70b7445127b92aaf39866982b70,
  0x9eebb538929eb4b252f74154233505224f707d98a239861b96c67176911ee9b5babc61a740795e98abb298cea7608b72d4c32843d586c11ea136cd3d5055bbe5,
  0x478a728897a7a8c360b2d1226ccd2fc1ee32ce6523349b78905334e62d5eab77ca34369f21867c96c891177cbed2a454911f244a54793dc8ac944ac453620a94,
  0xc53f8e9f25d61a742fd964a5093c56e26e94a2230ccab79f86698a45d19788cab70f1619fcbf60888afcbe1525acdcf12722ea233f17a5b8bd2d6028290378b0,
  0x83052ee9f8f13ec7e41596c33e45baf54217f772f4829e2448dab727e0aef1a18c32ddf6ad15e4a5055b8ad15a655eb052a750772fd9629d8217cf9197471964,
  0x5ea0acb494ad16f3f2523c8ca3c60ac1ab84ab1515888a115a3e942cb14256d0d117c9a49f93f619092b4a90b52f672f119f2f4ad5b9cd364dc8ebc4f528639a,
  0x1f2771b52a414f547542f10fb4a8955694e651e250e0a1eea10a69b7c89b0fc91369cc988ca4f60a8e90520ac1456520cd5092abd197050af2857a82cde862f4,
  0x305152e699aaef90ad5d8da448f955d363ecc5
             ]) (by decide +kernel))
            )
           )
           (br 83
            (chk 8 3 1 1 4 14 (p512 [
  0xe23713c3cccd6e895d8c914a225926755c99a2a7aa062d62292add36730ad3058ba1829d0c09d4712e869cb05e214e527f0f1204417163c4814d9ccb95b8a677,
  0xd2a0f254add122045b1523cadd2516ea14285c9e5290b794a862241482a047890247cbd1533cce4b55689aa2b432de22f924a568b5428f7409b4445323c4949,
  0x1470ae61c0c5fccc16caea3a6616e2bce51181cfd5b0ce8f9420f93cab4b7408795
            ]) (by decide +kernel))
            (chk 9 5 2 2 7 17 (p512 [
  0xf8cb25a0a648f7399432029945df62fccd1923f1f6f714b572af1794abc5552b51d5e1174dcba529f5822b4608c165abcbfa188eab5310994d95ec19cbc5867f,
  0xf12ed9680a23035e9034446b94d5752854bdc408472509d3a8d24c98245cb932d027913ac911a7a91747515568f5888609098ba34c994aec1f89965a2e2f9175,
  0x6627b87acc64b3314a39c0d962f47e573ba6c658989f2bb0cb7c9129b7a89b5687b9824c95a579094064a05ac94f799b2d572bce69b095568cb0be9550ce6bb0,
  0x863b0cb750acf1517e1cca5a766e63844a527330e0a2525725231f26a5b0c18f335b9ce13319293917250662588b52c54b033e47ca961b66673266818ea5284f,
  0x79f96354cf18a888ad54ab71632c478bdc7898281d2d6e2dd5e671925fab88947c6908961e4c4497a5f11242b2611a9d608f50ce5947cbe2aa8fadce6a510a3c,
  0x92c45f1921aef92251522a795b9cea6262f10ce5ba963cbd606475292fccb09d5e9325892914a9d2a512670a5324ea5e93a0a69552ea67340e223242ec88a24f,
  0xf241464c9511187579b92519357948c92d53acb529cc609ea2dcc751c5f19a16d8e6bdad2b19a5e9eb4b338732f4f511d5bcc47ac545786732d865bb066610c7,
  0x1141461a549d1961e2cb3a93a997c81e6a6b751d3313a2147e28e672f92ac39f83ca0ab732485274508cb495113e5ee2dd2582a641e5869544819d124b17c509,
  0xdaa3c0c788951e34720511618f55b865bc5051ea8296e751ea5ea753252d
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
private theorem sub_7 : ClosedState 218 (0x2000000000000000000002200800100000000000000000000000000, 0x20022080007ff400000000000000000000000000) :=
  (br 155
   (br 85
    (chk 9 4 2 2 5 19 (p512 [
  0x2ac42d6b2235531e7492be0b4d286658f332e0ac1a8c3f95550d0e4dafe12564f520a2554a44bccbda8d8649494a0a84bcca6a8679d1c92932c92b33944662c7,
  0x2d8221caa9dd5e3ccff0fe48932af3068620c41a02a09dcaf51afc969925892b29b2d94848c5692574a3c568253541326722942364a88a5451d828a8c1abc148,
  0xe1367f244a30eecb968988dc51cfc829468f608c5bd505324bd8bd294fe8f28c5ea0a9157b0c489968a96e6356932d11454fe2251616e6f20c3cd3a6296c7fa,
  0x612426b35d24b3920aaaa3f3d578549829c95e95c243ce9aa9a2a948def51159287754915579fe5a23f3d0eb5924a9ca5a95a52f54eb2c404a691b093b939455,
  0x34326e8e14a7acb54d548c794a7ad2d594148ca4a88b256b3120a5b8ee4148a94b4d56479a56898485a922870a317a4f43a2582414163574e69b093055241432,
  0x951f4aeb2406a6b50e660d5c3ca0aab9828b0875aaaea91294f57a829153057252a4428972a344c24304a9949295cca99e8af27a45a54c17abfc969ea2e67222,
  0x6a54469062bd1249a8c82d5c455255789343a2c829ea2455e5a85a95f4d567062d6021233f2bc735484a94a80a0c8f22a52a2c3051a459cd8a4f482c55265ec4,
  0x2532d304294a9488512e45a9224f4491549a1c52a2a23e899
    ]) (by decide +kernel))
    (br 95
     (chk 8 3 2 2 5 18 (p512 [
  0xee49cc4b641a1c7992644b255592887325558890941484a0a918a8af51d0c95a0218ab7202a392867264b520241a8e5e4549fb24b1a192b22501888873fd828b,
  0xd4b3ca51931c4969f2b798456567f31e5e9312f446027985b31c33a24f71fd014d85f2249b18a3f93af31e66f4189d65a8c549094b50e3cc93649093c505aa82,
  0x5b9e678a5682d34fa5a53320282c945ac458a830c54c44f505b9ca515556ba30c4569aa4993735ee5a5a4c718aaaa032520311456972f09e3164a4ad015a96f2,
  0x9d4f16ebba9e9b16ec39589d0467f0c1b08f5a6931928b58ca225b10c2d4134d92de630e028719652de62759288895a034d12d54bcc4c69b192571517b112c8,
  0xc92b8c32c4c90a1959922717a6494d61e4cce0fc2259a5a9822f95de61fecb304f314a649824fcc14c95cf737a6c7713f256894059a5aadc65896
     ]) (by decide +kernel))
     (br 81
      (chk 8 6 3 3 6 16 (p512 [
  0x9b35012947aa0a65588a5284a3c14889942c8f382942813c512831152955a5ed119ca8e274512c488982449c45897a3fd04aaa950e1fd392449c95a52ac4decb,
  0xdc61a3c874486f3c4fe06396d42214a578b0d3a16a0fadd5e9b15a2bc44a44b116b010268f8915096a829dd6e47d0c5aa025dd6f55547828b5329390e5317887,
  0x263054bc5b96230dee978bd464f148ce427447a95e29f96b010b3a9f3325bcca3b063dcb923d621054696a4043e50a
      ]) (by decide +kernel))
      (br 69
       (chk 9 3 2 2 4 19 (p512 [
  0xabd48285750b0cff16ad74789282b69a82c94a4a232d20a1f5a992949e2b7a182c4770bd4a11d822d299c24f561e2a2d4f5324f1416ee2d5339f90548add06af,
  0x8c953474ad39849eb155bac4d18f14543b4acb1234ab92299a566ba2aa926244882ab4b18aad56e93125126b99225cc934cc3eb50cc8cbc488b256e5ccb9ad4a,
  0xf114a4e932a1619193c4f514a78a256eff09791aa56196e112b75a892b0d3ac90ff509921fd3a8291e08f3fd6aa51ec7faa44d986549fe64a244496a9ccc416a,
  0x668ee548fe182c3488b73049b46826e664895244add06182c35083a93ac310648acab78c8c10923695ab7465e21475967a3b882c5512b75a85bad4a188a941ea,
  0x98210705122f12d55216a5dd318a92b54c15123358ab729a2e4a935c80b06b22dd05988f32dca1928aec15018c861c162a9902b62a793a92a629862d6031118a,
  0x11a82b0547046b06faa3ab494a0ab913f16b154d8f64a
       ]) (by decide +kernel))
       (br 87
        (chk 8 4 2 2 4 14 (p512 [
  0x547cb523264a0a6d9f88329b054f5614e62a3c5051054670eb7cfc82c54f632467c712d4c984adcd7569052f4892d45ac54c9928589065ac954a18eb53262293,
  0xf24ce0a890f61ee2ab120a47af43e64a6c2c494a5a8c9634d494589127163c5ac459f5b882a7b15142892569c9394152b8aac4c11124ad627fa94c965a0c9490,
  0xb1415927b14a449963fa2a1e2434fca5a0a78bd452d651e1123b20a64cac28486414c9368c93fb2ca5a7a3d55982a3ce6c320a5881dcea58adc2bbfd6a20b150,
  0x7544adcc91933353c4c80fc2542788
        ]) (by decide +kernel))
        (br 73
         (chk 8 4 3 2 5 15 (p512 [
  0x1562399364cd34f64049597759e4a8cbcc5360a80a654a2baf54b42a5ea5a9e34d404799364ca95122d4488812c50550542b72662a294c32dc79ad4c940622c7,
  0x1280c9632cd0ad669924541da643fc448f61a747f99a7aa3e15e6229a1f55d1147d122f4875c4b117af527a98c162ab5122a09415b8c95a9055892568c5ba6c4,
  0x4d0c48fbc4536b32d5bc1497a56c52222de0a416331513f0ad3169a98bc56e2572f618c35044cd6e61cc461a864a2dcc38f884a62b730c61a862a4156908ab5e,
  0xb79684aadde225542f515a4c5
         ]) (by decide +kernel))
         (br 71
          (chk 8 3 2 2 4 16 (p512 [
  0xd40484cc53a9fbcc9f9522f4b7162274f68706f5a93aff659ae8314b4bd8e13a609e4b10f89d3782dca560c149d1124ea1c2e53a52b2ce653497c55314b496c3,
  0x70e63ab1c2f4b1416122d5e218e5aa1c4ae12b70e61d58251d3abd99852a0a96adcc13dc3aa72b137b2c8085bbd69a9887b26c4cd4a2d50544d3454a9731848b,
  0x3d531444989623ac252d09ec116e588bd565115a91a304a9058c54911e64ab54b5ea2d6022b44cb060ad
          ]) (by decide +kernel))
          (chk 9 5 2 2 6 18 (p512 [
  0xb1122d8ceabbcc4d8659d4c5369e6335014fc790f25090e89314e6b5095224b184a5a334668f289202829945779aa455d3d828a188a321ccf14452b4db056e83,
  0x1a1c17a892b8da7b8891feb51327917a528b12956a9d43953554ee13d139773d6e6f306699eae489ee7b18279c15ae41495a24b14648a83cd3533398f1449629,
  0xc74d9090b15bc14266652c56e40a22a10f33d54207665ade0a732d2368fe449194154f99a969b0ea3f96256a0218f053d6921ccb126cda6f0c1225395ba32f16,
  0x4c1524ad6ba74de9b0f11425287b334a55887344c2439cb5962c4bd16279a562322a3c56a60adc5b93315cf5508c12251a82b5c2256e7987f3c465bfc9d119bc,
  0x77a8ca98553828b10f258bfd05204a6962a9c44b6a18a8773cc8a9e664ab4b10912256e5485bd5d4f569196b962cd16e7bb043a91a6494a465e2295fe58ad42d,
  0xb6b860c14f50509b49997b272514a3c8431925a82d122dadc1e60a448a52b4f5225927b6385c982b730c2256e1d4a53f962b50b1a68d73fca530cc72de52264b,
  0x9252a74ee2845a962893c45ea0a58a721925aa0b253ce6615244b2707311ea828c978b0cfe3dca92d44eb04228671fe3e88a2428505324cea50671fe0a4e9927,
  0xf118e399fe668f128513090e72d0da339223c8b63c512205624e50111a0b608a52222ba256a32ccd12a668be5b1525aac402ca3b3586f71
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 67
    (br 85
     (chk 8 4 3 2 4 20 (p512 [
  0x69d047996c12d48aadc3fa2a4e962c78481fd6a78b2e9ead11f4fd4f5ea8e30460bd4a52f45e32c92d3d5a798ad225432f50524d2259d470b5296127aadd06a3,
  0xf1823cd192522a48d79a447f829391fe2a4148fa5a4b53144a57093fd6b3f0cb7996205d79a94b1305ea05f2266252982cb5e896a8e8cb2e2a162af3047ab1cf,
  0x3c9887d2d4a3a574d0dac18287b2127acc5624b43ccfe9e8c34269a225830524a798b5a6bd51a2bcb54047f262915e94717b010c77a9ff431ea80c9465bcd4b1,
  0x78d3519829058ab1e62425865854d4e52b7ad1caaace3d68e95bfc828f317a454bd39b2c4ad964f6087f59c8c9198addd6a0589732bbbb2d5e4ad4714aaf3dd,
  0x2a4bf32cb93c4a5a5296a2af50a1aa68965cf1969159590522b2d4e58e535612c2243434ace645c2496bc41fe0acb
     ]) (by decide +kernel))
     (br 95
      (chk 8 3 1 1 4 15 (p512 [
  0xfadcb3c06de256b77f93350cff19e329027f866b733a2c50ece0d63f264ff1b85913af39f8374fc9fcac9486ef33e8669527f9e2a52c46796254adcce32d5e83,
  0x9cd6c30861667e0dd3f44505799558089d4ad0133835c0505196f159cfe63a6c428b3a86c75287f31d0107ef12bd32202b5456224fd6e9320233495cfd6e1f89,
  0xb726446910679987f97a9e18e84a951109860d9c4e94b2f809433cd7731c464cf52a827f97a13489ac978cf80a7e252cd1e29d48866bcc54ace7f196af152669,
  0x12931c9d1332f53c264ba8896e1305ec14753ce5e1fe9f2b2ab010bd338fe2f4
      ]) (by decide +kernel))
      (br 65
       (chk 8 4 2 1 5 14 (p512 [
  0x50faa57883c4b52c4f784b3c613d4a7478328f62325a78bd4a51ea5295a424f1295195e962cb4ea8c9f902225e20b24792d267f83c49d66d1ca3bfc4ed3d96af,
  0xeabd3fcb7488b579a3c25836cfcf73c47bb343fe7ea92d85933833b34f76ba4c2dccb8c94282a02495ea3d4a52f482a334b1428c9eacf25ecb94905194bd33cf,
  0xde0a35f059f84f53ca44c8f2489318c897bdc373fd6acb1e22f45735c4494e81609524656a1ec52a3278b2d3a13cf12a5fe9b14a16cf15a8bd2c53a275fe1
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0xf458c711561ab4f32d44c94a588f35ae6d264bccb51c33de2a09625ad0ca3dec6099e2f94331c964588fb3cb131d978719e6396231d1f4b0b7a999b47a6d466f,
  0x62479ad86304c31e2478dd2111ef705b6099a2b4f332c51f0f939099c7893a3c49d1d96a32dfe4f1e6659867f4d8c12a4678cf5bbc42c49161a745b93a679ccf,
  0x52986f116a3f82bcbcb6cf22a3f92233d4e2c5369d45dcc4565e67a3e4bd1e4accf47c67a3ce63589d3c4409e23b076c71779fa9ea38b76593f2d9cc7894ea59,
  0xacea7a962d9cd8608197b0c1b9ec15a2796d82472d5e62d288b0d052d4a72c680b1cff2dc799625bc7c5b9628acad365c42c586a14643048d2960a5aae44a582,
  0x28f6195508e98b3c7891ec7518b5444509e2670cd5b98ead18f011fed71676b98e8f4dd2c1cd9e669125285b59d6f51d1e5783c4760767d224a133cbc3c519a3,
  0xcd4cff99a842dd53182b9126c72460a88a029914e0373d9e6cf060ca4909e4b515a33a42f1a1adc39866af45863a8e40b051119a8298ef320a8fcbc78a0a4e54,
  0xdcc733c67cfea6505feb516f4fc669824cd724ad8e39c14b55b94115933572a985caa4f754c823698f0519eb52e896c0622465fe8d1226b9ea4b5192329d2aa9,
  0x15910497882c72d648d4c50d4116e679b58e22d725e89b2
       ]) (by decide +kernel))
      )
     )
    )
    (br 165
     (br 85
      (chk 7 3 2 2 4 15 (p512 [
  0x62b528e13155b882c544550560ca54e29d678fcfc16f3d55c63ac34d8f8bd15384c4463c7c46531b79e34d968f5223318a85ba229cb15051469c9e7314564347,
  0x3064aa4c730652ff18eaf0a0c852553d3c4d967478af51851b1d874c672ab83fd8f85a1863acf012dc80ab460c169b1f06095f053c5395352d20b1919796c442,
  0x2d4f10a92d4f13256e639631adea426ae7
      ]) (by decide +kernel))
      (br 95
       (chk 6 3 2 1 3 11 (p512 [
  0x192cf2dc67986f3534a785b8b7b7b255519ab3a6260a22ff45947431e68c85c9e2b73de5a19af37a898d562b3f0de798677f8ff1ea5aa23553256e26d8f2f
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 21 (p512 [
  0xea8348add46078ac33925d1c1f9475dc1f51878d1d1e6b618f13dc6489ebc561a3943078dde87299fadc3c4c907d6e7b4591f06c47dea47a6c90a6661a2dfeaf,
  0x3280a3e798c729cdec320d461e28cce4829e28918eb718e7b1625b0671dd867b9156b9bd3616f1516e9b30d197fa3c3d4793244a67ea3a0d6e28654d293d5061,
  0x3c44e451ccf33dad6f6094763e5c63c7c3e59cde6b618338673588ec114a549e28cadcb51528c96a465e2a74589d0fc368fa3c8b15496ab716e5abcd0650ca72,
  0x8febd15a808895b8b75ec7c9ca0a5aac5361e305464465e2b78d6cfa78f50f127e9c9ceeeb7adc7a942c7a1a8c1cd8e1497a9ae1fcb111b1c465e24e54282905,
  0xc78c04638f1cbce4ce17260a2a80a12c35dcf32f43b94e5b2ee6f4893f59c4fd4727f675bddd0631c9cade4172e1f1bc334b52c85aa8e8344adc19cad4047b53,
  0x70de2d939608ec4e66280892d36c60eec3b9929535058f8f12d505324b6c705bca4b5455eaff090cc5e23e9fe8397a6c8ca0a31cb62d6ce096c3234b58090559,
  0xf92951eceb98f51e2b528ec79c96f928f541496993251eb391feb53c63e2d6222d539092a539759d8220b6d53e2aa6ccc3fe7a94a731fab8f72ae7751ca3982b,
  0xf1232b55b8c90ad8291a64a237d076679929989f94305324e7290b567a329d1434f4f558d6e8cbc54e33cf5266a19314662a4e4b5325eab722a66b0dfe8b28e9,
  0x1ef3f0fe5c9e34728e789832f358449ae4c962568f35c5827b87991a9695b7730d530519ec9060ca479a1a3264ae42460a568914c92f2b6522434320d5260a32,
  0x4bcb708c672d8674bcf13344a5e282b0464c44d6a70d7828d71cd521127335d9a3d50512f232379427b1ae8382b043d53a1ccc156919a6aa4b553bcc4be8e
       ]) (by decide +kernel))
      )
     )
     (br 81
      (br 85
       (chk 7 4 2 2 5 13 (p512 [
  0xb5b94332d7b63939346a9a2b312f88332d114f53908923921418592458f095797717d6732d87471314f505a3d3c61a8e4250521282abc4f61298d4c5de0d6f3f,
  0x42506b71dc2782a8f31d5bd9caf1125dcee0fc77c38de1e27ad5cbe505862dd5357c7c1e22a65a9cd0d7
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 19 (p512 [
  0x4c145a97e82aaa224af3de523cd2d4ebd435a32335092d6a6534a54ec045b8ad4bd7a112b78e8ad2d632474794653233cb752bc50209c9cdee53b3cbb2bd1e83,
  0x4b09505055891915e39adcf724244898adcf74759e18aa1add475ebc478a8e7ba743cd3a39889789dd4a2862f4cf286a64ecb4a6a8f1914e33d7e3cc9f9eebf9,
  0x1ac890f867a34bdb791d26f5e7b2627a94e10acd254f74487316f1d6783c9828c9434bcb6b71ed7a997882f873424911eeb288b3c4655767bcc7b9326f4e8cd2,
  0x19b8b2f95e2dca75e88cb3c4ce3387398733dc5f29c475293995e2128eb0e7316a828be9b998bbc168e4f4f54152197adc4e44266329305195baf4a1a8e11a39,
  0x47b8b1a78cb39d0c1ce0acd97e304ada9cfd4a0770e6a782905425432914ef18f9bc4d89d31d6214af1618c7798619624dd37374705568697afd6e414cd5bd53,
  0x74c8f11397b98ef517ea98a129ce6b7a18bf23218639903052628ca870e3dd7f29232ab97e2056f539f81b50263c149cc648ce6d6255d4f18ebf2d43d60256bc,
  0xce3fe2c25a8ad5716b7101619e6529dcc79784d98281274476025dc445bbcc4463a5d95f4317679901888bb8acbe7ebf26290a5a5fa2a4e50126d6e26c5dbccc,
  0x59fa5e55d3dbdc7c5e91d2eccb82d0c102639b48916e4997c7b2ba96cfe0a88a03410b71dea65cad47999e33e8649492b16b733ccb29ea097743b398e7b864c,
  0x2e56f2024a60a8d14f82a5a7aa84aaa9aa7a5b2f21254ca9a360a1cc770f4275866b16e9b50cfc9e9
       ]) (by decide +kernel))
      )
      (br 71
       (br 65
        (chk 8 3 2 2 4 14 (p512 [
  0xe9eeb7459cc584f11eaf7a38b54cccde7e7e494b53c4a514b9b499053c478af4b109f733d91d51d56af15612ab729ca19472b4b79ec75e251cb3bc5534ae32ff,
  0xb8b73cc5f2c6cb528f11e282adcf34c9052749910a5f4bc568dcb18cecb3cd7a0f1405093d48b5b94f6355a443a8b54acde998752f68e254b5798368f25496a2,
  0x9e4e92954e321ef2d1ee8cc254228e496ae3faecb582b5c1eebb5093a4155220abb233332a5aec583d582cb2dd4a5f05d8beb729ec6ab14e3d96335c5a903055,
  0x7d2dadcf72a632d4a371
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x8a3e848b553bfc53b0c65848a944fd054896b155babd2a5890928ec328e7f936a924a37a8e5d96e24d36b519e4fd862dca97fa2c448da1762ccb51fa3abceeab,
  0x7ea382d8f6bb1d43da252228695d8d6ba305bb19366f14a278b6425614955e8b0c1aca9e0a294b92ce2456a54c7448a9c2951541686359974707aaed6e5f1617,
  0x8ca34b19fe2dc7d198ff244a518e73659163fcb14dad4df732a6232bb3054e5b84dafab523aad80860bd4c578853b04cf32cd64c44755e7b0912e6c64d96c26e,
  0x94e5493231d5352a443c92a304a925ea3b1c8aa460a56452a3ea3c16322b467cb484c65eea112a84a3a31c4bd296390b092a429ac32ee126bb060a2b4a3a3f05,
  0x63dc7c536ae958f1978f11e32f4ad964dbfcb6264b155c8a98667b1cb19367aaa41ce1233e5a26d5245a945b94a28757136b731c53b0d47368c356b042aecf56,
  0x39e65f1ed162dc459053db5c7323a7a996458678f6a1a9b055b93d50d7a26d632b54c5e915829e2455af3ccb14d84d99c67a44f37acbc2aed1b3cc1b185f4d8e,
  0xa919588cf504b17ba84678c32dcea28ec3338ee51d432b860a2b4750c3065ea392f51cf148b0c96157828cb4ab0ce619ebb798abbc4b11ccf615cb70ae5ba24a,
  0x78adcf323a8c96a2665e790ea619262d516950f18c9432ec8b67bdc49632b10be789fe3c8cb24c8b4
        ]) (by decide +kernel))
       )
       (br 85
        (chk 9 4 2 2 5 18 (p512 [
  0x56e8894d82c667a0c1414bb848af0afa1c14ad112a5489092df052a73d5aadc445535356e79a5747969192c4bf292a6943536122d66255c5bad4bb53c162b3f,
  0x24bb2d44c45a9cc94abd6e2d55b4316f4d0bd98a32a689b53cc34c54ec1828c523a9512a62ab4c111f2654d4756e47d29568b74c4a1aae53ca5830509b5bafc4,
  0x50c476869898f05cc850c4f4ae0b1d30d197897b4d9680ad3ad856e4753163c1432cc198bd45360a2de7b2d8ad1c424f13156e4c9e61bcad406ce2dd7e425626,
  0x5e31d3144266242569576c227a98c75e2426df05a696f2c6a9aaab2d0c2236f54e127ada4b18a099763121bba663a4f67279a233116e8298e30d3190b048298a,
  0x2658773797c4966220ac716e56ad69a415829b2bea71f23a7f9e29e8a0a7b0527af127b196091927ab4a33390a58e959584cb82c866227a808b72b4b515a65c8,
  0xd6835715e4b58e7fd0e9a1763ccc739d5c6798e3c5ff43232b1a8678a7450e0a29b5750e7ac11391ea82d36ae9b538c194e4869b3db387b0f6a1982c732cb718,
  0x7d0c78b063b85bbd494bfe862135750d01a48ad2948292b50d9f0e6c19bd9e0a92be93052554ab7bb8a5484cf1ea60b1f0a2de6216f7f61c4167a92a527aa723,
  0x18253add7367398829e2cf2ec6783f33d222ec271eccf1b8e6a7a79294552515225692d7515639411e39148afc2ae9cc74ad4ade24a6ab3d16ab17f8772c4b75,
  0xc151198878cad391e309496ae42494a4a2d4ee53c143c6ee8a915848cf455ea9516e24369456c73d0609526f13d4a7a8f515a910f15063b216384e90598a954e,
  0x9cc94f51e26843cb3d6945529534b194e8b828c7589599c882d655524cb0936b715e7b57132498bb18b013d8bf7996b4f14d9694e63a4a18ab714a5c
        ]) (by decide +kernel))
        (br 69
         (chk 9 4 2 2 5 19 (p512 [
  0x628f2d464de33d064fe0251dea1e2cf14e78986a5608a1324b15697e3dc5f94a67a3af13246497f0113f5699b194553250c7751c6199e5fd5492a3a96c06229d,
  0x6450c5a9651252bc42c4952ed6e88b3c46541264f15ba2257418f1554cbccc33cbc5acacc38ce7a98288a9c5dd334bd6e775f8f11e2c14243b9aead2fcdeff13,
  0x83789bc204952e5364954d69c8d2c684a02cd3d55226299c756a0f1369ea8a8cf54adc66a2b254c9291362b3053d5015c92978add8242440ae622bf0cf5a9414,
  0x112568ecb1a6da31435b85dd8c3e770ee60b3c4857126d6e7b99e2f81bd0cef9b19e4fcf70ae4750539ddc6692a335474bf0e2975f6320a4a8af6b5b811add36,
  0x5619054056e33d326516e4d99e735484bd6e619434fc5e58c1519669154fc5dc25011769ca127ba04a18d7549cd5a15a448992a4c326ce625eb733d030540582,
  0xbc14acc058220b3f5787323228e9f8f2a7368609229495e54964c54499e1dc94b151952adc475ea8299a9921223ab5e2831ae4d840c1509509621e6b9b251909,
  0x8653a84c916a265192d5822d62ab916e679823068695bc6e65b048ae7055b815d36b75d83a96244adc5baed52324f315d190e73f5392d4159e16e5d936295156,
  0xe2b71e279a24b10c3579422e4f14c8f14a54ec110561c54182b733e0a14f0550992284c133d021828d324a91ae5f2626b99e7b96a770938296a64a9d72183051,
  0x1
         ]) (by decide +kernel))
         (br 65
          (br 87
           (chk 7 3 2 1 3 12 (p512 [
  0x6bc56e27ea99e2b756a4c2de7e424f51426594a4d9b482a4426648ade7f2940848adcc9295e24fcb12f53a7b29a5dc48cfd2b4cc9b5b94e1339fb3eb729d26ff,
  0x4a4bb17a304cb789374708ce1e52789373f13a33f3f28e7b84670f3f94a04a
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 19 (p512 [
  0xaab41945bbd49578a65115d921256a3c642d682f512a59e3af14d867262958cd0b250c75e28aa2223af17aadcd7498cd2a4588dc6699cb586e33a9c499dd7eff,
  0x2773c435e12cf0c95d94a7999ea714e92a569fafc678a7a9c5452c46329d129335e2aaa562c65e1eb47266334b19f9424242bcff3eb38f197adc48836cfde28,
  0x6499ea706b6596a78a952281056a42f107bbd59e5f132d72c57635d264c41fe5a78996bd0c96ba94b14d8f31e678a6c7aa5a64bdc798be775f9012669b19679a,
  0xb043c8e6969822fe7ea3d4c1ec5e982592856e64bc5362dc4d84dc1652c12d460bc54a2a678aec829e2cd4048299e809e28aa64455095b99e60ab467ad426582,
  0xe122f49920ab1668b519acb7a8bb176ad32d117b882aed821154fd0166a12bb0992b60ac13d6522ec733d4508b524cbb5b8731f55b1d0e71978830a2abb0d782,
  0x9a8ea456e5f97d26182a6a5eb73245e88c9674fd2f989b4489ec4fd2f98a256e262b72a47b4c982591927d105474f55ba853619a60adc7d24d4af104cdaebb1c,
  0xe66b89b2dce70598b048e850c74cd2fa9e0f6b75681badc94bd49799e3da45323d444b3421259988994a592a916ead0732ee1266a85960da5b2fc568992d2f51,
  0x1920a8c97f15105b3a5f315b9921ea4997c3ccb75f95c739f8224b23eadc39bcc9326cd73154a4154158aa4828b726ca1994399366ba032d84832c1482cb6b21,
  0xf528697adc3da9c569336ba12651735b996538a1af6aaae6b735ca739848adca70fe539957e4b5424ad3f8cb342fd
           ]) (by decide +kernel))
          )
          (br 55
           (chk 8 5 3 3 4 16 (p512 [
  0xda94b14ea6c3993a9489d9f8bf2ce97a8ec7529292747acbd3f2621cd8e9f93a80bcc78bfc31e0a80ac5324548aa0ad707b5d9dc6ba943b94e8a94a6be6d5a93,
  0x1ea62347d2a6253579fa8ecd0c1c3bccc9399314bd1f112c95a8992a53f304608e63fa949f97660a2aad18264962b57f8ad3c45f9e26091b2915ac908d339e63,
  0x538267b5d9fc59e7eab88cadcc3668c913c7f528ad30e55ee6cd06d82b05022fcc12ae489633d65e8fadc1ec897ab243d982ad1526096ea57898b32440c7cb15,
  0xf1277173f619fe4c86093cf716cbf3583388c99de6648b6d73fcf631ccf1053c495bcc6710595cfc76c339a9c1ede6264c335c51d8e4093f2c4c930f365f92c,
  0x256256a1c14cf65ddcd70b133eee1dc4717c56b5d777309d15a4e9e32f
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 17 (p512 [
  0xd2ce5389d13ac72ce7f2bd322bc889e6c7429eea513d9498e30c9b2bc29de65bae55382a024b42449eb778a243c90954d6a2f92f2dc5bc14c74c8b788c557e93,
  0xcea92d48cbfe7e15b05284398856396a465fe6d18e88a2439873639527f9ed4e136b71dc5aa56978cd31de61e2794b49d4c8b70ee5395e5d3dc3356f1d4667e6,
  0x4a29b2794323c54399427f9ae7b5b8b3adc95a666bbdc9d2f87b54c6ba323344dc166244a345b9866b898b1d53828b73fe32a118e5b936c9338c31862fa042f8,
  0xe9f2f4d8c53d444b343399a6b2ec5dcae259769fabcee0f74cbd465af47ba569f84ca9e5ec318ef333cfebf2ae264f397a3ea1943504f30fcd71335a8a10f21e,
  0xc54cbd114c9e63ccf73fc5ba4a16c670cea731ece7b8f7a7ccc60a223051133827b34b579cfc55463e0caca13333cece274c7b18c999cb5192c735844b34be19,
  0xfcd729cf629c5396f2f679dc414f3ab878aecc729e5e10553adcc38f830e5a82cbe2a15d630ff454fe53cbc41586589931f448c1a987f9e27f1de9e9b2ddcc4a,
  0x86bb14ea7886f33d82b8d73fd2b23a5e2312a4897c9783e9428d2569acb20a64ac63fc5f25ec368d8e2232d415ae7f22a2dc5ec6499414c93d99e39a9c1cd4e3,
  0x4e799ecb38f1a3a3e22ac319247c8a8ce5bd1d86a79cc5b97677578c119d4e3342b98e1fcc755c37bb9474adfe1fcffa792b51c484c733a9c6497a679fc663fc,
  0x7a96a61bfc888c9978893b8e63251925e416d73f338324b539a6c5c9dd6e23456c159ea70d7829924098e35c6bc147fbd6561fe951ea911fea16590532482d0d,
  0x31c1d5725098e80899bdd674fce6b73cc59cc3639e66714f4ce627733e2c66680d4c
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
private theorem sub_8 : ClosedState 218 (0x2000000000000000000002000800100000000000000000000000000, 0x20022082007ff400000000000000000000000000) :=
  (br 159
   (br 85
    (br 138
     (chk 9 3 2 2 4 20 (p512 [
  0x114a6097a9107d8985e9cd1384aed6e22661aec9130484ce450a22ad638a92b4c32dc56b04b516e89aed4f8391358d4f2d420612274c7a1a0e911f254a0d0ea3,
  0x3d2c66196e13110bb5ba4c84911a191e3da8516ad186498899bea644d2b2b58251d76a791911ec324c8ca53ab0932f4afa3ae494a635378a23070a18485f9f31,
  0x88a7ab710ec316e93578ff16e538a1444f9a1a0cc345a3c788ff4a496cf489d4c84c456e255115391d33d13212829a478a4243a0a52d214156ea121311638b71,
  0x7cc443a942459f65b94d4767a5ec62a92bb16aafa59624dc5bca53527b2d7cce47f8af2854a4e90512a82b1c5298a8b13d52abd6e53e2299222126ff5b8ff538,
  0x660a0d13212789064ada31954fa1a4d5e2d4c1cf49325a94d4d76424f916c4a98a535479e972af20a62a4d16b718e2bc9aa2e7a5bd6226260ad47fa59652e32d,
  0x30cb295e9497a8111631cf6a558c5e98abb1133fcc3abd1c2192654d1324d222949b2c64154b27af154e8
     ]) (by decide +kernel))
     (br 144
      (chk 8 3 2 2 4 15 (p512 [
  0xe91d9eabc808b2d36132d5b90529a17527097991d29604ade22414f11166d4249ca22a1b3d5a1e68eadc44aecb9518af0af446127fb1c51d6e4158f4b4e582b5,
  0x2650a2de20cf469165290e3cd4321ede7320a79a264159ebb8488094a1ce122ee2289b1d464241ce125dc1582ad226475134f4405098ea0a9318f1f0f1405098,
  0xbba6a5343829554b63ab757c242872d55cfb849313142fc54b1cb74651a4b557528c557c260ac120e0f32d8e9873fe028ca224a51d41c83c14a1905838f6c71,
  0x2ecaf1765789e9a9c8a52b2a7d0c9316e55d05a68c34c65ac583bc4312a58e955146c5888a6c14a91115bce654c756e254c32929685ba262261b1576146c5192,
  0x1466f24c17d863d8a12a54af311d79a9a4393657adc1fec52449d12d2bf0ea58ec051123e2b31d4a70e4f4bba78a5
      ]) (by decide +kernel))
      (chk 9 4 3 2 5 18 (p512 [
  0x143d9fc5bb165a4169241489add42c714330c6393a779687caed2623c7b50a2d5a0fa5ecc54d0326cb0563aaf2d19208b37c14bf6195e7fca4ab8da5ac660ef1,
  0x135bcb429c46aec89d1eae4ae9b0513d8fad415e43d0e0abd2725e9762ee325aa3f356085a8f71d4b444d8a3f922790ff2e5098ea5455cb51b68660c1489a0a4,
  0x8e18f1d968c72bd3d8f8af524c714b673fe521764065ac52d49e96b1d9c85563a5e98b2d17a62ca69a2d263d0c414b5a1a731d16b1914998a5b134587cabc4a5,
  0x2c1798b71dd4f30d7680b145daf480a0aaf18e5c976ad948c72ec31e229c8c72ec677d0cf2258ea118e8b1053cce62a5395a976b72724f49120d6eaf8ea8c8e9,
  0xcc7568c1add5e2dcb52bcbb31c45aa4a498a2dd824158e2ed6b31898c721c2ed7b39137a6a72b78c8a3cb4969c4888c72edf250ab5012869ca463e20cbb0a915,
  0xc92263c745963a44ed218d4d6e1ec4a60a96aa6c1a26b730eae252a991d41526b717a4f63a60a0ac347abc5e96a314a52f4612a4cf2fd0616362adcc75d8cf2e,
  0xb44c6fa5cac2b78982c50563ab4b51052c59f4e58e5dbcc5da3c2ee0a638c72ecff4a97eb712233ca55aaa63a8b089d1d3731cf627a31e528fd0c45a5aa5c4c9,
  0x41a043dc74479e6b5a3aec9b8831b40fab743a6ac52fcc3968c12a4bb18e62463dbd4249c165224c60c16320629c52b2058e2ed6af312d8296ac10bb968c595a,
  0xb788718b05444e63151d9ccd47c8cf568ff3d87b8288e95396cf49ea5a95169a1a9b0519e63923135b83db2456a92a6c1482c7488afc60c654e1ec7f18b82a6a,
  0x1e6870b72a50ec5153132fc94b121429887362ca5e7050f65ba321ecf3589898297f1d23a1d52d829055891d5f90589d3449aca88965
      ]) (by decide +kernel))
     )
    )
    (br 87
     (br 144
      (chk 8 3 2 1 4 16 (p512 [
  0x561893212c37f8789feaa98a835ba9433576638cd808b931c41c045c8b9a1c256e2fcfb52e22b103cb0c5bc25154450163972474b92750158882adcc32fe52a3,
  0x14c95bca46187b4556e9c894adcc30f11956e954197f1d25a3258a5a84ab151d5bc448385b5b99231cf141ca5adcc982a2216f1d80a644457e7d90710a60c250,
  0x839e22974d41cf120d6e53d920fec316eb9a1c1483a121272b8290756d92106a5c
      ]) (by decide +kernel))
      (br 142
       (chk 7 3 2 1 4 14 (p512 [
  0xc835c60b1510556572336a6f105be1333aaa3e9b5b8cd0a6992b782a32888b744543093d466b2a9ea72f161863c1461869464a15bc2547370bd84a0e669e2bf,
  0x52f4c32b4498ee7b22438a8c20ab75a91350c542ed53828bd1d5294142456e88aec64a0a8cb0e1230c3d94a1ecb644d225aadde2831264151911e4a9b482a245,
  0xb
       ]) (by decide +kernel))
       (br 81
        (chk 7 4 3 2 4 13 (p512 [
  0xa30d5a305220629dd5aa38c148b0c8890e89a949ba0282942b796850b0cb720d012fe5206963aeefb2dc96a8480ad63e186b1304bd2fc2c4e245adc60a963309,
  0x296f52d5193ec4dccd465295ba0c13aa13ed86ad18a539f2284bf63a4450ea
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 19 (p512 [
  0xb784c558649a943e62a2949b136a5906b784af59a2b44cd0d1117f07107571e226cc344696b710e52d6e2dc5babaf4106c395a9420f0e3c4b931d6e2bb26272d,
  0x39326523d51978a2b3d094a337b8498eb19154251f7ad2c83afd8620a95a4ca91528352cbb0fb63937ab8c7565098c8b78f93902c56a728352cbf94b0c4a5190,
  0x4b267475d8bf202c12b4b7528a9a3e8a90e1928ae1d2615778a2b294ad06b722aa57a83d52ab7304ad1eaf12b2a18ab91343848bb4ae2a21cb78fc149b97aa39,
  0xe7ac2686838b7294619fde28ca0c12c7a9e28318f4b61962a16683252661c24acc1cc15fca420d015b97e08296a5ba1a02c993d5666645adcbf499f64a419a0d,
  0x47aa9a9ad2c2b4c1415860f6b7306873d1765b89ea9ab77ad4de218256d5c498c12b4fb61d3c8495741d769cac49c9764887ae34c7a18f5a9d2e2a24c9b9fc2a,
  0x266ea59f6c384c7c3266e3ed82639762af053255a0ada1c156e4dc3d562c92d305a58a6bd5052baa6adc47e0aad508a7aaf0724c5e95aa4d0c3e860b0d0e4ad6,
  0x25019c844d37a6a0e53e6715a49133fca698250c249a9fea9a0c536124151513f1737aba231917a5b8a1add2652e26226b713d4156ec3a4cfb28e5baec2ab053,
  0x375051350adc4397a127377a90920c4158efb29e60a0ebf07ad36663d51131d0961cdcab9eaf11e25fd1e2a524b92c2a4a7a9cbc462d06272b186505558a8bd3,
  0x4dd351867da6ec126e20d37839827dd248985cafca17ad045aa0a7dbe4255719b98e22c6b16c479829b5a9
        ]) (by decide +kernel))
       )
      )
     )
     (br 142
      (br 81
       (chk 7 4 2 2 5 14 (p512 [
  0x6cdc30ccf9b9068b26e8fca5422a4b917a499292e5e6cd2ecc75fc2405b82e1c89afd8e1bc4053252afcb55c8c7424cd1872fd8e66cb6522925fb1cb53368321,
  0x1cb5106bb83949504c756c1447cf3a695a0b79baaa6f20d9a3cd7654c126449ce6eb729cbb2e56a58d5319d9ece63220b5356cf32b6a19360e6f356c9b5a8c36,
  0x5ae6cbf2725fb1c5d85dd269a4c437b1d495
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 17 (p512 [
  0x1101c397609b63e1c832ee1220cb56685bd35e2ad9685bd3432a644c99b29079d269b09286f14e4378cd9494353482d26121fde2ad508c58c52957f553262321,
  0xb741d76830f32643d9e6a096d8e4583ce0a78b1c8bb2e1c31e2a41541799e25bafd26324b50de5f9e70517222c5d96ab7a6c242fc94adcc3a6932cd2ee44e9af,
  0xc385ba4cc3285061e2ca8f1aab0d019bd0c618f61434d4a613395685ecc60e55463d5c80985404712b54a414f72d176bd26eaaa56a179b343cd7e2fd8e3c5410,
  0xbccb784893255e2bf035d5eaa554bb9698a5e9378f84c8b19ba4c49b1c5eaaeaa8de96aee8620c4db1c96a2c50de28cc25159c8931dc593151f1e25a9054b51f,
  0xa8290920f058a9e2c31e28a92b82a6c3998367d6a30c9cac49550bcd8e24c62831467052c58e3fc78b0e86b719e6397af399cdc41d765a96e31c59d76548bb50,
  0x1cf652ab5e224c4985abd4b7870b7968b73790941489a0b5341d11418b720d3d417361070558aecc3cce2baf22a3694a6783cb0ccf78864ddd052c452a6a2952,
  0x4169b2d4e47159576b715996c444ccbb82bce13871fe3691229c9315a79aecde0f6bb418932ec5da0f361bc389123d929a69895be72bb05de6cde4cd0620c7f3,
  0xad78a0c2d5055ba0e888b54145a94d829bd8e535390bb61cb452a8489936378f545a0c2532d47e862dcc39c849a547d28506ad7887130c9ece4a514330c7a378,
  0xc3454a518e5dc250116a1371331c61a2de217278d34cf84add073cc9488cbfd29849052849544c9ca5a8b0fa5087d8a94a
       ]) (by decide +kernel))
      )
      (br 144
       (chk 9 3 2 2 4 19 (p512 [
  0x914f5725e9b3ec14a258c307226ad619872fd6e9316e3fe524a532a178c545c965aaa7a3dc94ac34b61cb08bb948cf63cb49ead33525a4b4bf63a7a5dd558b11,
  0xe3870538fe97bc48b4643fc25863c4935b9390ef357fa0eae274619e67daecb731c63a12808c7a1a734b8fb34a4a62262f716ecd49949638b0d5d49948a6a952,
  0x93a6f52d8ec316a82a96465e25c8f1a0adcb0a029e8f3acca4565994a58630c933c4b7314892e52982a665a202c73c480aec5a9e2b720a22c73639052d56e24d,
  0xd923054ac580cb4182abca45ba26f13fd8b3d14a948bb262f11e72931e0a4266a20e79b0cff4a498a5231c83bc49361c1542256a390709414438a578a0a3cc83,
  0x549848b2bc4c7212f350e6208d8396ef118e41463a5383a1957252b760c24a699e649331308778a873162a3231c52992176cf152a53258e5cc256a3173516e1c,
  0xa20d2b3eccda974910649b0e50d5d1f06da685a98f8720eae31e922dd292ed27092123ecb53057226de34f56c143c4bb31e0e799820b760c65a1ca4c5a3e95ae,
  0xdde2262c5b1d4f4252914f428f73cedf65181c3d5c5abc4fa63416eb5a4c247b852d24398496a4ae9eb914953d86f1a68a491278a128518e16b4947e1278d36f,
  0x3ecabc251f2aef12b2848b1225095ca5221263a142ec85638e6a110a93b28c0e1eae2c680a
       ]) (by decide +kernel))
       (br 143
        (chk 7 4 2 1 4 13 (p512 [
  0xa5599ca2337678c53d5055888ca0a7126e8ca0b4b5b8fb18e67ab4a1a44b552a8c5b85bc4d359c9434998717a67ab29a926296b7326273914b5b98760d0d76f1,
  0x32ee6794d415f64e5432dcde113a5adcc930d8a50c7da972d1c44896b3da4aec7d8949c450a0a415821c4daad0c18298a91619052d462a325a9c51156c80aae4,
  0x33cb71f71315a7d99a15a489926d5266ec3167335055bb0e9
        ]) (by decide +kernel))
        (br 81
         (chk 9 4 2 2 5 20 (p512 [
  0x518a4b4936697663afc5490a5d8fb18b37619265892d5ba85e631ca798a7d936bf8095b212889f2b6d0c33612ac96b5bc30dea84e2def370c52c6125cbee7329,
  0xaaba6097a524f52fcfb444f953e2a3ed4f1c4a12fe1228667c552d3e44bd9e639761eec32945dc45f650c255a304bb0da42a66418adcde5a4dcb7498f54f6af0,
  0x96a93157c8a6c544be0b4925a4b55a5e9054e522b91559aa9b530d7d367337849152e4828b55ce1d5320c9ccdeae176bd25ab8ab2b71535eb3e022f623190b77,
  0x4f9415022ed7331a989ccb463a7a33c62c445caf4a59692da58b5a9c244397a7c94b2ed7e7a8f91f6bd33cb15085eaeccf5ac553b1325e7b8bf4bd37a492d2f4,
  0x8f30c596a630510e82bef0e41531a58f35f8fb2b450e0a7dcbcf71764cd49849ef3117184a725d97f2d2d57252cbf4144e509a199a2f5428116eb917e8298b1b,
  0x516e61c1cb098f2f1ee5b19a8498e9306f4e8cd9b9552da0c96aed7e182ad97e3357a30cbf52c24588c15ea0b310c756ccdf71503358709135849f3314cd117d,
  0x2d2d65f4b06094f4b678f91e96e8316e4c496a865ba0e724255a3e47c97a5bd4d3548cdc33cc72a65a5896a212a7b0c93568f9489068b14f6199a7a9f3415095,
  0x6f4dc6096e83149a5b36bb9889320d9a107315269e20c445312f6733751c98a6e45896a5f397a94acf29699aecb95a8c72c263a0ea48bb30d0531d5b0f66220f,
  0x310c1a0d9e5356e5caa64f4f726aa9b057a1425b97e61cdd6162939638bd2dcc55d93d18e67b14b556c247d8b921ccf31e132f1769b92f2dcbb419432dcbb3c8,
  0x1
         ]) (by decide +kernel))
         (br 138
          (br 73
           (chk 8 5 3 3 4 17 (p512 [
  0xc9796261a32829322c47f9629cc1c8f378cd42466a33391055ba466ec718e7885731d3a4ac911228b5b8f71fc9996a9d31e0e18f2b20e222234750c6f4bd76bf,
  0xe219df7475da0e7f13941def371394bcbb61932839bc1865bd1d5741d762edee30e6e1fe0ff0988aedf68f26e379221115a9e3375b8fe5d9f68b18b6bd0645a9,
  0x9116254d6a8288cd3543226baebc969e282cf496c442ef5e94aa6f741adcc38831f6f756a224bd111
           ]) (by decide +kernel))
           (br 95
            (chk 6 3 2 2 4 11 (p512 [
  0x26ec141c6191116e4d88e8e2da56445f6f731c2d56e16f3344e5e0a942c1cb716e50b34bdbdd867d8c388a2c8899e60a0ebb
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 17 (p512 [
  0xb0b5556874b978a1adc83838f9041c4d9b82d5d091135693941e325ad24a0bd4fb5894f0f212a7320c9ea97535a9530e6c70a27f5094d33cb1aac24a0bd622bb,
  0x5a4acfba7ca4aba0a968b912d7ca12c32f55b35a18aabc4b53fc29d824b5572d9062ff2d4f5575b884cb557679293fc67a0d7b87226a19092dc89b3d0655cdf9,
  0x96919a58a13c652b7a689496e810febd1477dbe4a3bd454cc75bad6724cd2d0ad2dd16bac14a59f6bd2d62f4f54b6c220cfba4d345b90598d4c84867c14f15b9,
  0x8f988b1d16fb1f278a0a44ece4a58a27aa4bc4ae9feb1c6505cd850bd42dc4f5e3eca72ae53a3c89a967da3296af4c4b3ccdbdc61d06526568c8b1a266f20d53,
  0x54a51354c991ce72a1638f755cb12632d58cb554e229b21214cb2a22c756850b1cb519f3319e2b5ef39063b0dee7cc45360c739b3ca5b0c834793318233e5aa4,
  0xb978b1e6c850c18294278a4498ad4529ea4bd373fd6a66a2d6e4dc4194da5a6ef7232508c12dde27ba2d9e30d4b13344d6eb51ee8994b4dd2b51e9a16d139793,
  0x161adfc9c93256b3d375088f2a47b98e9d1e2a5058a2e0e4e839b1d4a9ca869233cf12129a9334d4a4f9968a75ec648c8f74c4a10fe8f608f722c22c5b99e1d4,
  0x5a4bc672dc3fbdef615af14158e1ee63d0d3948d2c629fe509332938ba789d1fc4161298b1ccdaa8608fe63c1484ac450b365631cf7336733718ec59374787b9,
  0x16e839ef7b41a2c1172d3788b3dc9aa532d2f47b9572a50a5eebd0705132829493c478a9cde478cf25a8292216f5e837b87cab4a92267bbc4c390667c1516a12,
  0x51ca395a58cad41e6c4391e2db1ca3aaa5685b4391e7f13d1eb873792f33d3d
            ]) (by decide +kernel))
           )
          )
          (br 140
           (chk 7 4 2 1 4 11 (p512 [
  0x91764cd295b97a4d533aaa6f5766cf4849093dc89cd5555d89d2e297ab233eae2b69b095a98330d3941c3e4b76396b4d0c325f3d78a645bca4848b75daf59b2d,
  0xc797ac58d556af0907b8ff83bc5394ea021bc83106bd21253563cd88b0ee7baed06cd0f16198337aba23351ee3deae888bb4dd53167aba9254d375a69af78293,
  0x30441a6ecd2f54916a4deaf4f4c418f2f5897a0
           ]) (by decide +kernel))
           (br 137
            (chk 8 6 3 3 4 14 (p512 [
  0xc578adcc9b8b1a79cb6963d52d25b3925b4317161c1c41541b8a634b25a83c3877182c73c4f74b5f6324c72127aa5b1130495963070c9788f12d4c51dadd7e8b,
  0x43a4efa3dd6e5faf42a5762757a16ebb274c74cb2418f2b6188326d925ba95e22ba98b1d6116e64d4c3256ab988cb42ec5b8fe3f16de27f9493c461992a69430,
  0x448ad4d90e294cd49b1cb719e5e8bb608c75bd4c2497159d5a668a931d6eb98495901f3f98f051ea6695a62d049998eb8883839419c883aecf756adc30c839ee,
  0x1e29eaec50cf3828265e27daed7a9a9ee20b0950d959b31172a4a7a52453cf5573d54d2927ace5e20f5315865ec16832b272648b918e5cd055d5b8bb192ad3cc,
  0xad56c4997b472863fcf4a3905638a198b3d4d44e5e2bd44577090b731cc1828a9af549a584f49e97b655d98e51e9305789094f5ee
            ]) (by decide +kernel))
            (br 136
             (chk 7 4 2 2 4 11 (p512 [
  0x72b47b4aca3af65abb0a6ce44e4c961aa74b7a95a0b57ad2cfb978988ad43936b55842a5865e976c519ef99682f6c25ccb49aca496be4bdbd455cc161cde7af7,
  0x62cb42dcc5969ea952aa9aac52f0933d936bf19e6397e1433716b2f4a5ea26afb192b729cbf18e5fa4cc362a2c9a97a29d2fa58c5aa8b760cc
             ]) (by decide +kernel))
             (chk 9 7 4 4 6 18 (p512 [
  0xccf5761925dbd4ad3e455e6631deb092f5722a499bcc788c54f612ad14a79afc4cd86549397badc84893235e23cd7e15256b0d42c707f18681a18bf9eaed9b2d,
  0xd45689363b15520c35297e5b98e2869e9fd5a1f68b6297b09608f7186254a0bdd6e79bd44bca954d4b5b93a608bbaf4f93055b09085488fe50cf37a9093dd53a,
  0xf50a6add873d789834907bafdea8495a3cd2f16728683a84a55b97e4e5e6f50569ce12c5638f715a79c241cc838c72dd26f71870964841d92f79c848a853379b,
  0xbdc9b8459ea58bcc6698ead2dca984c14ada6aa684796ec326d2f7abc5423c4639767bbd683570a1ab44697b3153cb6a9a2a49d2f4bf29d265d96d2034d2f56e,
  0xc5b493414de30c9b9bb1c4187b3fd2653f1283aede20f584aa45d98a1eabb4d50617b072b73627482b1c63adc83aef5ef109d6196e2fb4363cdd9218ef52127a,
  0x14fa918496129ac89129ccdc5f96e5860aa5b3482a66bb79bd43d54f574c141a6e30c99a86c3adc2959a6093654bcc584cf4f50a54ab6122b4cf02dab5865bbd,
  0x763e93a5eaa7072972f0bd9596f4d0b7a1a9a5f8b795a5ecd0a6adcbdb494b6394b41cc72a59230e6f397b89ba9ac718ea6aec2858f3910563aa4a198e24ece2,
  0xd4296bb406d23358e174b71c43366e5fd6c5dd3c63d4e0e14380d944ccf65e41c5394a2dd764d9330110e97cae9a30c61b3450d9a2858eb718f2f9c96931c619,
  0x336125c5e256a844d9863dd9a42576bd1862fd7679856bc58a1372fd6ef16685fb348499a82aed7b3d21221260a755d5085d93960bc5015e95a1869cbc54b66c,
  0x3dd092fcbaab4426b6aecbd071525cbcc3047d5bc855f55d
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
   (br 123
    (br 155
     (br 81
      (chk 8 4 2 2 4 13 (p512 [
  0x797b090c396a2b31928c341492ccd09a7d1c5ad4f106d190a56a8519848cf3c5ea222f54f54f4647ac557a222a09f3153ecf16289933d410feb1212bd4664b39,
  0xcd3c2865a97f095064a17f0917f25889098c9432d4bf4651116261a831598933424f557a7c4b458c55119889f0878ab0c61ac48c9429997ebd8485ee5a20d6b5,
  0x8298b330c5456ae999331ed624b46291ea9678b13e4cfae97b0918a7daba33e125
      ]) (by decide +kernel))
      (br 73
       (chk 8 3 2 2 5 18 (p512 [
  0x1b0e0eaf28650a56256a5284296669d31d961064fc54c988861a2ca9cce0ebf092ccd966385897a4459295b2e9e24b3325648b1d0e25664a3d0720ebf5795ab5,
  0x7a83a7484b35869f20a88a0e4e94209992a22d70cb23d42875889130d4d2224ca66d71af2b528398f70744592c719261915a18d750e4a454c9192f93d622159a,
  0x558aa44ca0e07f575bc4ec1e868b14a14a83af53a54959294bd15a8a99aa915a5ca6252a0e9d618f9225151424eaf536910c9335052a55a326222b507125569,
  0x8aa6252992325e27a8fb1e2649fc1b4ae7d8b68761856b0c968a1929eb331ae734da7459c3f8219b4977b0abd0cee2f9cc495ea8295a83ccd86233153d46191f,
  0x2842e5364cd0eb12663ba9441867398ad51cbd295253f8ad1d48343b0c58b5c
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0xf54f0c34e98ecf13ec119a60a95425fc966613a78997931827aa524c9e36915b60e5ec714711aa5a844fafc82d3e4a8ccce6232cb118231c5727cbd92ccd6a9b,
  0xc72056997b5c246d6658cb4bd19b48a119cfb63d1c968f59494b7d8ad788a13c63216cd74664b39618c14b4f5534d74e43060a9cc646b9093351a0cba3d9e0a2,
  0x2bd86bd948af1925a4c74393e3fb0c1ec7f8a96a5299267a0c64a2e22fb14a2b4bf67821b2c99588aca8496bec7d8ce9f0876382db053a494275826396c43298,
  0x9ea5ec948acbc7aa22ac8f5566e2aeca4888bd7c9eb2d0bd7abc45e9e31925262b2672c306794a5ec255a958a4997434e66218663b3d3118665857b0cb156c54,
  0xa4c497c24f948c547c8bd97c6450c6f4595ec74cc849313f93150484a447fbd8f542484a3666116a163c968e15e3f98e45a632915e989098ca5f053159209d7c,
  0x686c9d2a414d828884714e8662e5e2848acbc368712c8292926519414ce2650597a2c2991619d05a18f54165e836b85ea84a19419892d5f88b2a4a12bc98afcd,
  0x628741a3cb398a4a5e28c8a5a84c54cc62a86af28650e0e8bac9352bb8b22ac5a791128231613254cd191116291149542a1d642a532839825ccc53e285051094,
  0x1332227d0fa0ee4553943a0d624c8445ea7b64abc2d94322b3128e51d0e67ccc679926f398cf2bc33d4a4e5
       ]) (by decide +kernel))
      )
     )
     (br 71
      (chk 9 5 2 2 5 19 (p512 [
  0xc9430cc6f1ed62bb29c16d76936b9152942e8eabb20ab128cc92724aca554c48aec8b3ed335b95751cf70928ed71173ee2a838f541562648bb35df252a4d5e83,
  0x62cb16e21d6a5393a5da4c5a9625d82390ecfcda8dea2136319b82933455ea324a9c151984b2d4b29c8b073659465bbec249535aa4d4a4bd111115089d2d65e4,
  0xb7b3c5a9524eac449d1c9f438258e6b71ec65a046594687488ab8cfc5922cfadc142b733cda489bc1e282dceae324b1a397c086258e6a95b9825a8b54e909455,
  0x60a6ba95f645496a72f50ad8299215d4b090b17a9255ae6c82992fb37a4c468cb5b95728cde3ed3e324b719649946678cb2dec64b19e3793e733e8cb3ecc1296,
  0xd1219c730965dad4659fdea16a5d98f2d10f05222d71ea445ae63c548a9625395e2c6126ba24b6112998da5aa0b090b596cc45aaa625295c2562147475ec5442,
  0x68b176131a5a568ac14f15b99e25268d9e5793951cb55bc245aa8e9cbd4b3cc44e68efb99a6c465624f9396784f8ad27d63097da8c5d8e610e57ac62a32d4a2e,
  0x5cde2dcc935d099588bb3cc97d8874ac456a71719246bd4324cf45e86a3bec528c97a8c97d8f1cd9bd96734cc33dae998ad398fb35c789927d99f35cde4f9cd7,
  0xa72d5af4b20a2f4cf6b9151829125bec638ce31c911ae1f55c5b93e5ba194b51d2d28f092bc6bb3c9fb992520a64dcd9b1824b5af570335b9934733648aaec5c,
  0x25d8cd72ca4b467259bc5b8205630fa44962c4
      ]) (by decide +kernel))
      (br 165
       (chk 9 4 3 2 7 20 (p512 [
  0x18c397c14969598293384a84aca12a6a5e88beca1a9a25a9ed0ee297bc55a4c49ec452f1765299b97a63052f592213433e4bc9eaa794353e7af117ac93ee7329,
  0x18f5888cd3c467cf52d131789f34d17a9ea2a829f2c11ea82c9511c6a5e414f566c82c94a911a0cd289bd5949463a9482cd5422f55ec16b8bd20c1ae99c254fa,
  0x7a9072dcf963a225b488cd541ab91320afb5acb4b4aae5a8f92d4bf63c96876f13996a2229b571064651196a264e663471579cc5d7699d4c414cf4c4b2aaec1a,
  0xc6507133829638cc94989eb11639cc9c8a4b0d8312561892ab511898c3a3d5c33e27079689b192b5b0cb5a8ec7292f160d639a8cf2c6b7988c72ecf15054d226,
  0x75d937171179ca8f332333114daba8646662525194f666b729aa194946666ad1318ac1de2444526ae28357a1cb43593733272aba0f195c8b3d0c45563a6a669c,
  0x3358bb3d9610d78ca4a52511989194951150cbc889713d68e1e34d496af134d96711378a4a7aa0ac31ec678b70cd86978a69b99b1c5a622609f27a8c9a861eb5,
  0xb89ac54a698a8a8bb7a9f288cb47a96761c96862dcfb0fb4395e1bcb745b0e8e35c8a931a3ac61af05929159ca22c3978532229283a922a13ee2a1d59a2de0ac,
  0x6617a9d3053e5f8a75b92f25a429ea57a4576b919ea3a5e7d9394c42c73555e332f788a4cbc5ba63135c89ac652d4bd2599a6c20e9aa637135ece5341fde32da,
  0xe2a9928697a66ad2264bc56c5d1348aec579314cd6e97bed062f45b92d2deae488c114cad1de5ec329a5d9f625a991d59a8314e41cce324c45da63134ccf6f12,
  0x24abf25ac919232522bb25a97a66fb0aba5e9ca7caf6082997e9f5b91525ea196f2d22f3356860932c344c539073ba4576455314bc6695257adc27
       ]) (by decide +kernel))
       (br 169
        (chk 9 4 3 2 5 17 (p512 [
  0x77738494a6bbe4988fb2dabd84d1e232d0f933eae2dc4fa8d398ba52535265c52d0c17a98b1716e51ca5064a4b199a9a9eb072c67aafe94d357e4f561535f733,
  0xcf3e449b2612255e339568a1add39272524b89af67a1c252b2562ecb52fd6e9cbd42eccb4e62e2de5731a68b532464a0c2ceb72d976fb16e649777314d21c4e9,
  0x8ccc5963245ea4c872bcc5a624659a5e98b50ee67d8fb62adca1a627ca8e7227a66a8f174ac7ca9282ac242571526266b8a527ab0ae309176d794d0c252bd22e,
  0x3c535464fba0ce44c97a7c98755e2617a7d99abb948a0b472922a64c252b19a498fe3d4be15d5e50d2b4670f5717a679175259250e576119eb08c9414a35062e,
  0x684a927aac4a3c466244c58a7aaecc4b8aaeaeca6831505b9634f51e2a628bd0b18a97b355cd3d8c92b4c51917a94cd5e24ad314d5f219ea696f4f54db9ca5ea,
  0x91f28297e8c9f74795865a86c28cb7da23092127d9575363229f0594b366a51c3d4cb33c49c16ae5f9f6316c72b9e9435744d4a578a329d2bb3d19aaeadc66a8,
  0xa3c651727a89a332b23295bec4f596aedcc3d4c99ea6a32ca3829351972b4c6bb2930e55d873ed055d9172dd0720b573ed5d0b5b2cb73eed224eaf4
        ]) (by decide +kernel))
        (br 65
         (br 183
          (chk 8 3 2 1 4 16 (p512 [
  0x6a0a5bcb68e51d254a599486723c5130a584a221930933e0a78a83435ef5e24a9cdcf37571157aaae415f63248ace6e64e460a72b73244f9765794665a768f17,
  0x73295885bbc52907a96abb1ce5a4e92d9cc1c21916a56483051528e0a88ca490992f10f17ace59f431f618721465e21875050998a72f1a1d8c2faa0acf29a18a,
  0x4e3d9ea5ec8aae68ccb53524289ce5e347121569ae41496a0aaf398789dc4160eaf5d87aa0b07459214b4bb5c4ad4e4a6a4233672424cd56ca56e4853e0d78aa,
  0x1e3390
          ]) (by decide +kernel))
          (br 64
           (chk 8 3 2 2 5 16 (p512 [
  0xe27ab75698265ad414b05275192d5e29484ac152909d2d5e294b3c2dde25fa7c78a52a584833e8651f17152d626182f14b4b513e9ca52b77a8425769cca562a3,
  0xc47d99e4391a9d1764eb248393a65a94e66d0cf1e27dab62a25a43a6af1668ad62883aecc13348499af1828f1414cf325ea2bc66b2c96996fb52a4425e933ed6,
  0x7cb144c8f1284b1abc5457962f52da744255a529157a82954157c14f52859a176a7126ad19aa12948b7888395b151f2c525af54e8ad3d4cd0c15b9166690e67b,
  0x95a6096c65cccce3d4cd302609ea66d5cf216d1645c285864f99232cc113e9509f32ab4b652d5d5ef12324b4789627cb347cb146796224bd6664b455d8658b34,
  0x456125d9845894a4cd7e41542cd15a20a9529ca557a22c10b632c424b6bb1335b94a95b34e619b9b294a718950
           ]) (by decide +kernel))
           (br 57
            (chk 8 3 2 2 4 16 (p512 [
  0xf78a7c98a2e7a857952f520b3133e522653ac924299a624860e29c773392d8c9367d99e0afa3add4619f4345c2dd19659f72b15ec994848bc478d1d2b3253aa5,
  0x255050550d0c92ccd6e55d194ce572907f7882ebc4ea1f261438a9468a722cde4a6224a53528f097d8f51867dd0d333147dab59e9d03f19a62adc1fd87474acc,
  0xa62a349996ecd152539ea334f55b99e8a92a9922a4b499a7b056193266ab4a1a9e22ebb4cc9ea9c13ab66a22cbb29cde3ee2241482a12ad6789c95a454ad829,
  0x1215b8c17a92b050c3183174ae
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 17 (p512 [
  0xd5f2cf232b10ae6ba942bc3e942ad28650ce58658b348ac965222a9ebecbf32496ca4f98885dca4a54549893394a2a9cb3c23652528b529494d0d9f2d2c5ea9d,
  0xa582ac59b2925a649f229ccf2624ce328b99ef93243066ab50cf30d4384a27150ad15256a4c396199e64a64838ee6791533ca34295ea5788f115af92d299089c,
  0x4bc1f6ae999430978c155a67d4f4bc59485285e232ab415b435e4a178ce419e8697905506561f55a5d4f59cadc508cb282573c656305aea5098a4c5ba346b95a,
  0xcb09934396aa43ea5a414c978abca78b79c962a37a94317e5ba878b15c50e5a829164655ec922a57952d75283e9f6f11e245a844d62719494969862af093e93d,
  0x583983472b4a395ab7a684f862cb505a3add4630ca1cb52b5794d50c4dcacc967a946babaa78c94c5e24bd2b1766b9951a455312847d22b414152d14d4f5e24c,
  0x46293e61a5a4b54232cfa22ab722a90a9ec33360a20f2d4f5923ec7d1425d97c649ed32ad08d1de0e3f8a726cce15d1610e8ba0b4710c9b2b56e41cc15f83351,
  0x9ae26789ccb62ec9089d5e5a30c5bc5e0a608f54652b668b74d4a115796bd42ddea6099b05428cf8a896996b762cc92324fb344dc152a13e50b0ccf13ec93ea6,
  0x9a45c4396af922e2bd21a391548c156e930b5998f92a48b3365e2be7225e50adc44d9a7ab0cfb608af0fe57a4e0e1ea46add4628cb512c5f96b3567a7c416628,
  0x67cf44acb45b9822dd6a286b9c24c3c5861cc4af9082ec9b5b9874d1f62f0525a48517a096a4860a22e9b6791318290c1450b14a961896add134d5ea8d0cb469,
  0x2925b98715089a690e
            ]) (by decide +kernel))
           )
          )
         )
         (br 73
          (br 55
           (chk 7 3 2 2 4 13 (p512 [
  0x14f87d414a120afb12a2743eb11e29f8a88c9f72927cf62d59251c78ac6a335d4aad09931ec6518c713ea3359133d895b1c9f2fd16192c730c639164edcce707,
  0x54feb914ac70a9619927322a668a92630564866c149d3d5629912a7a85f4685aa0a7daed62252cb1dd4a2d478c15171ccbf4fa8c7891349686a790558932274f,
  0xa9192bb03faa586f116a48891334b53b90e4
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 18 (p512 [
  0xf22b13139638fe4893af53e896aec9f45490d8c7c9ea5796a2daa6cc55944c9aa5b19789191eb2d4853b4728689cac4a5ea8296a638c344c92a52f542ccd7f07,
  0x949f196fb5184397b2d13e2fcc97dc24f5888a132caf15e3b9366b9965cbed5aa5147a0894c552b1e3392cea6a2b2da18829ea1ce5ab71dc899ea8b32d4222b4,
  0xbd4542753e64c2498bd622bf0e25f84e98e64afc879592b1f733424639b4ea13a63afcfb488a118e4eafcfb0964585cc15f72f04e98e98a457f254c94710a8ac,
  0x5366628f3350d6321282d3e561f32d465094cc48916849f33112d4893ef10eb291214c5335c85b1ed2294a8c454f998a42b55b919425331f23e65a7aa74c7928,
  0x15b99257bc432e2b053d9310cb5ba5e4569a53666b9262a68a31e48d2d5730911766bc512fb13126b4d8aa5a30c58d225dc546199321a1890977154b62e244c9,
  0x65b1864b5334a60a4ea22335053684fb5c445ae9cdbcb78dab09314d5e25ce0b4745c5ba2f2b1626596e948bd534da50d4d82d3e2a0cb150736595e9d0cd44d3,
  0x2daba723c4a1488bb5aab410e299af4396c4489a64286ad7896a4b622525432ed1117663a6543151923c4c94ca242860a648893e45d96b2f22b135c8f94ed3ee,
  0x334c60a648af1f25da34519e5155c89f3253a2d64c6c72f44d436389916ebb262a33163353251b1c35e66648da9d508c7286b75a84ae524a62f0919b3925e24b,
  0x92c3ca64a18fa5e95e4c99285488530e658adcc725a948a231d0b771225f45be44896a6391617695a5b431f69a484c74c878d0c7d26496932f94551142a2455d,
  0x56bc45aaf45aac42c56a3c90c5f16f848ad2657641516a11e26495e4e8cd50c9d63825cbd410bb84cb52b5a838adc6199acb077165763398e57
           ]) (by decide +kernel))
          )
          (br 57
           (chk 9 4 2 2 4 17 (p512 [
  0x71fd961965bcad474d82e53e9497645d0c43b2df618a1772932c90ae60b43105a1d1ca3896d04915ba8414f4331465d1de250d714a51750e6ca3a12b3bed466f,
  0x18c532496af463a7a98d1e22fb14e4f8569e264a9c4ea7cb64385691d1627c6b8be8ba38a145d2b3241ae47a1a2c29d6e649ec4ade25ca7d760d29894251d868,
  0x82b0cbb658cb14a29af14164214fb0ab3053c4bd948f18bd0c64cac61a6a9587f3258f4719633e9ea3ccd5a294ad42426a492868705242c515e22b4384a66bd5,
  0xe4155e96aec4387f0bb2eee4b5934310a2dc7765882ca539bba4a0f1bb8c942b0e2f4f14d45e569bb996c2122be0b4351ccd619364a4914cd7a192284af4250e,
  0x72b099a1b1c30e863e6329d50894bd4c52328bbe499b3d922dc9f45c5bace8ba5a22a7cd5d670b72358665c145382e1f95965a8482a7c4e35d5945c828ff6716,
  0x61fc87618f14550532e422ee4b470871dc7f61c5c578a75dcac3c4c906e4a895bb9aec3a1a2cac90263856a5699ca4c72528b87b21c9f95c651a4cd2d45d1928,
  0x1fc7920452a2a909153c87f46bc45b902538fe43a842bca794a42c919
           ]) (by decide +kernel))
           (br 153
            (chk 7 3 2 1 3 14 (p512 [
  0xa9212fa26f131c829ea1869f4ad137898f4d4949aa8361a387aca521286326530549519a7afc6b9092e245ac66ba7b43416ce16f3d26a0fa8e9e3053944e8efb,
  0x925aa684332d9a9c8c133deab9252286cd5365a9d12524b19b38a38b85ba6e5620ecb2dc7b22d923349d16d2520eb390a59f16a31ec8b1729b4f92d41c96a627,
  0x30d3
            ]) (by decide +kernel))
            (br 156
             (chk 8 3 2 2 4 15 (p512 [
  0x31912d33d3578867ca49a867d0e532d2522af1396abb417a8b9c4d7ac92229a8c367a86635352c50e5189a99b474be9a1474f94896d353519e96a9a9ab15e2fb,
  0x2d18b3d5b9174f8b73151767e1cde2f4a7a428bb0c3058743043b14f529c3e9fd865d8839f2c34591ee6f118e4c536459496194619eb2b1d424d4596e6bd28de,
  0x50d5b4ac978de87264518b7a8e97a1d176185b3e57a9d09ae1d7321361a1ca40f594d0d4748496a428badc619467aa7c62b3c989434be5290913227
             ]) (by decide +kernel))
             (br 81
              (chk 9 4 2 1 4 16 (p512 [
  0xf1dc8b1f2c5a76864bd21454bd1474d62a4bd352e57a43c245e95f057d8fb4bc2232d486de2ee5eabae4f12d8f944c50e0ac3172b712526505a38c397e2cde9f,
  0x37c55195cd8cc58cf3e509c3ab4b651c4a4ad8a98a2f67a9a92917a1f8494982d0c43a8f2f7da44528c3524bd839824b5152f57217a3b86c619ac7ca2d3a2043,
  0xf9495090ce45adca198e7ba387b5d8cf45c9691545cc71ea65aec8aab5e2504f9508bb62cbf82d0c5b921c3cbc284855b987473798b2af872fd2f06f45d2f788,
  0x90996d0c3f98f2f2129698747052a52c37896a53d4733cb150e6cde4244b53d2df0542686a39299a94797b0c5298e871edf6ad0c322a8296e671de862f51722a,
  0x519ae83d58e94adccf9687aa34810a132e2b1916a7890290d04a1a5f2dcd9bc979862df4353e52315056392f1bceefb096a267da1a2ebf10597a864be5a18b82,
  0x16307796d0d4f31e3c
              ]) (by decide +kernel))
              (chk 9 4 2 1 4 20 (p512 [
  0x495c8999250d3e67afc2b96e61c992de266f5d8671af2f1bc2d9472996e284df134d843adcad1524393e6b99311252a7a8e649294d562214af51cc978c4df68b,
  0xc94ea7d071922e60a4b52178ab6863c492dbc78898bc44e9729acb6debf29a6f16ec7a391122a11efea39472b70ec7978b74ac5354353cd761dbc4c94330d6e6,
  0xb64449d0bb13a5efba38f108bdcd872d97ea3c569e274b9d8cfb14d3d57347378619e26ad6e3dd3cb7a82908de7dd1c2c4532dd5e269b22a1127c8c588b25250,
  0xcbc2dd926b8c128e5f90d3e3c4fb32cfe35c5bb1d0e6f619ac1f9ae4552d1575b9bc7c94f9490266afe26659ec9090529292ac6a12b26b9ea7d06db1e1c90bec,
  0xf4730f2f438fb5bcb76594c2e4445127cb24659351e2c5456428ba4b6313e3f87f27c86197157dd1c19683a4b63489ae2a432d9248a0ef190d3c1336320afb2d,
  0x6d3a672ae245724e8752b9bd862fc618a19e25fb0d0a6f0de4146358721a19dd4e1ae64ab6b1d0c326861d5f62b842ab4de9f3f96f58d0561c6f3ec455f6468d,
  0x7f0f94363843ae6a19929696efe27cbba3e1c4387f21efe3c47f25bee5ec30771b9210fa488b63786f5cd0cf155c62cae261e25b3ec16e5e83aae2fc7d8fb979,
  0xaede321a786f2423f90720e9f3ec6f2f67f788676392c87a397f58c21daeb19e2a72dc5c9e29f3246b8c7b196e16cf14f92cb18772b29f2d86621aeca688f470,
  0xacea721cde0467da74b74f878c855d454548de9f1e252a0eaf0ce4f95eb19fc964151312cf50f13ed5a6b9fc489ae7d9738ba2687262263054d461e876310c53,
  0xb71432d8967d9073b8de9f20eaf1213c62eb78bf3c4c915a64abcfe5b8d758cb19af870af173ed0e19282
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
    (br 144
     (br 87
      (br 81
       (chk 7 3 2 2 4 11 (p512 [
  0xc7da0a5c83da2afb284b54e90114241c1652b130a639e23c4c5424c128e48a02a5828a51e282b1c4b6af098e94b20af13056a16e898a5275222c93ef13062aab,
  0xb20a8398a5694af122e4c8b63ca2250a741a4bf788991a54245d4b291f6a5905295e21e23cc15720f1a7bee3a2f2a5415061f66514a83869a6bc44760aa194ad,
  0xa5c14f
       ]) (by decide +kernel))
       (chk 9 4 2 2 4 20 (p512 [
  0x2bc418f6fa1927095a87b252b732c4ea6431cb758e5641cb73069e6bc15118a8424c95ba22c50a5212835b8c560c1489a2a82c1c0e7093c56e424c760ad696ab,
  0x344b5055d96f63c1d09444415424fb058a4248398288d5d7b58c24d8f0118e19660d5e126bc1482909444a3c158e78c754a23a49d8d4335d134445b905838b75,
  0xc727af14e62a3ed091e2252f15ba731532461a955a2d4bf274ff20a56a9515928829053fec630eaef12864cd1350d7ec7838bf3ec872b72988a4c839e21e23dd,
  0xc144487f5690af122a7899ab71e2c919a80a741d4fb22511619963ecca46592a53988ac1c66adcc914b45a9626990f1315051e282ad47d906548d7629ee9a2e4,
  0xf31d96a556e122950919ab931cc3828a3b1d5724b4b888c730cb98aac4aca3a2da027f8cb1072dd9a8a9a48ba5696c65e20d2f118f0112b1d94865a32f14e894,
  0x20a721542c30733eccb5b8c764ca60a4b4418bf4285d4756e284c956b0c7b788ff0ee88c1c44a84c929e418e6fb45a943fd294196a19ac3638b7224b51fe274f,
  0x267dd6c5cc1e3a20ec94ea7c5a87fad5823058664c4483854a334d7fa524ccc363851d33a6b0ccb23a3a90ec718e888ea9d45c61861afd9a2b6cb3ecb78eca61,
  0x9d32e0e52c26e97333ec8c8ca4adfe8325278a2a66a3b135b9ec1e2b742586254fb1e260a12b198ec3829fe871121ccc91076196ef1829fe1e23dadc2dde3152,
  0x2b71d41d05455e222a82bc4fb3257229ac541450e0ac129e63a67070bb52d332ae839d60a34c5652b7125649072dd334269a0f18395a60a2a849d462b2652ff0,
  0x1198384ac1c9ab065214295214cd63839c1d3a41c18f7782a2b29324f134b0c182399d60a3ee3a
       ]) (by decide +kernel))
      )
      (br 81
       (br 136
        (chk 4 4 2 1 3 8 0x11f5856ea3aad2916ab90abd0d2f9697ec7 (by decide +kernel))
        (br 142
         (chk 7 3 2 2 4 15 (p512 [
  0xabb27224ca14cd6e67833e5b6341cc3d5d3380a0a5350530f6320a2c72d80a72ab2fe8ec718e3ccb71618293a892d69a41533679571e665926a4b1c5cad54b09,
  0xcbc44e99e55c529265096aabd356e568ad9c8f12e480ac2a1cb49d13932de24ecc51566ccc1e5e265856bc54919a6199ec632cad0b778a0e5cb365a2d5152553,
  0x61e530528e0a524acf2d4f479a18c31dd9632d5a534cf9
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 19 (p512 [
  0xe44c5094a89c1c89ce489b1c25b59b0b169489fabc258a29482b1c45c67b1ce61fd77091e2b919e58a4a8cc4d5a4148b8cb2de3e5cc256a294aba5298c162aab,
  0x89112cd46932c32731319eaa82d942c12251b090cd0dec32b4ee4cd26a510563ac58a14ac34162b2918e2a8bb23ecf84841c24f14a861a12c7186f152845bc69,
  0x132fd099e90731c9520ecd19f0919a84d3c80901a1a82a7b042675941d4f3c58642562ad19a3069e3ce1231cc13c55aa50992c59a84ae60a24c50e0b5925a41c,
  0xbed623356ab9053d658680a120c520e12cd33d192d5150c344972f152822b352290a52b0d014c8419357da3e50b34b5455629d11f41eaa79a023c4bf3ccb19a9,
  0xb318ab1c4a907254328de838c74aadcc2a829f11518e953c5866913e808bf1f5e661a660a29e3c4b74f8ca0fb4d7989356c154a22cc7424849e4848f24163ea4,
  0x532c9a8bf2460a6290552bc662266263334750d4d4d45fccc52943534a5c3d5c7da0ab1848a511f61d644650537c24a38f30123e79986fb2af1314af15688299,
  0x526549a5a2d862155953d1f67a94294c18f8c5264f114d80c6478a6a8929a61a66a1c1c499964160e448f14151624cc52251996d659a23f4b4ccfb0de5f9f76,
  0xcd50442b0ccf4d896d348789a34113054f49566a2652c268854e51283b358667a2a9923e505195665a226628986f1dc4d94d4149150d012b69622ebf999332d1,
  0x179159569124299a24ca122aad214cd2e88934b0c07d6e3490e67a6c34a0a224a929ccdaec53cd483d04ad618
         ]) (by decide +kernel))
        )
       )
       (br 165
        (chk 9 4 2 1 5 16 (p512 [
  0x64ac317661a622244d986bb2b5e289a32b70d74a60a26e0289b265a4c44bd0750bc49d8a83cce661c1478cd43ccc382a0289cb482c5556c70cf5256a2ad8b11,
  0x7d071338399f65266839ae47e62b512f4cd8698b060a47da13146b8c3a08cd99d94335e64da6698ad43163f01928cd04c9769899e8b79c14f115a809334be0a4,
  0x27576f1508ad2dd191135ba5e56aec9890762aa4788f32154a405322b4f141d0164a747895550e9a3351360ca498a126096a66ae65b33165b1a0e808b3a8ef34,
  0x9492920a94bc542ab93b150d780919324b5534d733c6096a799fe128a9e211541516f120b090f14a60a929de922ca649855554d94a92b0c25153fc45a7261a8e,
  0x12d78a022b612799ec55a262932f47d13569e6415e2cf11f2e60a5945593b2d1567fb154984b0478878c1509212c18f85cc14f196cc4969fe89896c14f166c1c,
  0x10519a97bc509
        ]) (by decide +kernel))
        (br 153
         (chk 9 3 2 1 4 19 (p512 [
  0x694b010cf528cf5d9165b9ff094558224d011424252624a82b2c84a4de6a51094390949865c1489404c545692b11094a4852a50e21c93405332d1368eb258ebf,
  0xed9a20ef12e50952878b34bb424ff62865a0e849012ecfb799fecd1164cb153a0c365a64a52c62e59a2c577058a9012926794af1196529e6b920eff5a88b1fc9,
  0xca576b71fc3cd9e5b8f12c4fe8725a8a882add155c93ac1b3bec8a867d0d555051519ea4a2b6120282b06cec70bb62de246878b0c53526848a6add0796a2c94a,
  0xc046795a5b9ff091e23c478dac1a47f78b0cb12e87b2650964884a85ffaf5da0c2b4c18494f0c1a69ff494bd2d0f117e9e50e5ebb5b8f34045a99a8a8cf22a84,
  0x5824149cbc482b0427cff6693a60c1ca4982798f121adca71825b8bed714e415825ab3d1647426c7941ca6a0f2d22d6e7f8fe265921c49967bc482a9a41de2a4,
  0xcf12982b055532480a0a61b3460c54464b5284d766a2c7f8b5414c366a2a13a5394a4555ac319eb57889f414c350
         ]) (by decide +kernel))
         (br 99
          (chk 9 4 2 2 5 21 (p512 [
  0x4a630516e80a0b1d2124756930531a183b9cc8b416ae506c72d4544ae5a64c45565345b99787192bf1965bd5d6f23a898b565aac66eae828b71ed1555ab5e347,
  0xccb524cc91d6128a839bcc5f82898c1541182a0bfc92a9298d86c61ec89304426e7054042c54a64901424bb2c33179982a1d8d7e3248cad4c55045a8f63cc938,
  0x56ee693b18cf20a9931458e0a848c11eeb773ab8c940410932d4a6792749b198660a6aa0c144c69a88a7242686898b749b1420b2da692da1a832555c7c5696a3,
  0xcb45365a9a996f123a43d06ce11d44cc346cb461bc4619af73506ae2b51d8a92d2aabbd5e236f29a898c324eb6b39f633cb716e415329ca92c3087969e343027,
  0x154329325114d55d84cb414a8aadccf8e867c753545586f11554563aaca9341a192d4e496b0f432868cc251189d5c33cf196ae65f82de9a9a9923ecb5252c980,
  0x6a2b876184994f730bac399ac379892d8d5914a20ebea9aab8e907494b7534b532eb2476028aa22789592ee6b936475875d2a613491e33995884a231d11d6483,
  0x32864e54320a95a86c350a9226266a9a47557434ae5a25f050ab5ba0e8920aa512f529129949bc442505589925b9154d94122525b1892e44c12246bc55391196,
  0x445014e4524bf5060b071fe30d312c258a64c5828a5848cda0a732f16796aaa1564bd07336fb2d17d96bee034
          ]) (by decide +kernel))
          (chk 8 4 2 2 5 16 (p512 [
  0x52b74d6868b919414aba3dbe12c116e658cb0dc67285321e49d13acb1a44c93aa1ab895c744999660ae45ce86ab23a2ea60dcd7258de216f63305575782a2315,
  0x9b2fe0a4ea65e212af110958b3483ad572424993cd565240ab5bd8cbf4e4cb78a134744d1f1e212a62bc5099694765d0edf311592e49f30e0a334c541462d842,
  0x9b2e4ff30c9978b3c6199230e6a5a8b72b60a16344de27f93b4753d0110a3c65b430a7215865b8f14049d96a0c4fafd9b0705a98a66e6cfb25b1d20ea3b2c619,
  0xa3a3ea792d4f496a0a8325b1db1c2423ab54152d3156e55bc4809192fd052ad1325a2dcaba3a9ead84896a6b477885baae3e4145bbc6ae7b05bcac5ccbec632c,
  0x3cd293fc9d079e64ff
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 153
      (br 95
       (br 99
        (chk 5 3 1 1 4 9 0x3c478a6cfb42483a5e2bd0721dea2bc8784ac444e0ec91290f617a52cd464a929a54ac50ef3 (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0x8a132b3165222c78c1c51a9c3f947179a8b50ca5ca524085f26cd28991520af14a443cdd172d2856e244b72bcbb7f9291ec5094f94a2e1ba8c679fc67a1de6c1,
  0x9f2ec7f49c560e8b04cc16528c94745d055d93722b4728621c50a86c33266ecb84abc92a563c55d54c58ecf4f14695cde0a4c85d92b3fc5c51a5737a69051057,
  0x94d34a6c244a96b150f15ad24628891ec26d123ddbc4dcdd9a5acb56e46495a8e2a6528cb0c44e5aa4adc30cb9789fe252c32ed412c5ea132c328d4216e914ac,
  0x1dc8486f176587f51894992f5414899fe7a94d2756315839092ce8bd8c3fa6c4c93645e12c99685ca7c931eccf7991766aec16292c568e9b93733c3bcbd46226,
  0x25356b32e3af19488924c7f26c8493a7ac543b909042dbd53c59372d32e9a2b25f8385bc7547a1bc45bad45e96e2ca7ad35e233ccb16e9b5ad3e6ea322a92915,
  0x2ede1ba7c5e92a65c748ba0e3d87f9789320f0124496c756ecd23af3126b55c841cc461a945bacf8b25a84a3b1505f174714ea1216f092750625b0725e5bd360,
  0x9c2f535839478987a8fe89cbe2e1de3af108327d7a30c334c85f0cd4a8e90966867bc56b154e8f50ee23a66ade9a1ea6697e0ef1a98994c5071eca6a0f012323,
  0x1a7174d29a8094d226671fc3f2f32e1222a89cbc7725e2f5874725e61a2717968cb4647a9864f8bd336328bcb51383850d353513e24c6b48af448a26c5474f22,
  0x9b2272f4ca0ea99691341c54b2cf2f12025ac81256618ee9321cc99bc2421d4a0cac35489321c864a4f632c8124c9b2756af312f619967a89b32e3a8c8bd524,
  0x5052930c969870522a808264c38a993474a48aa5264cdd960f54999e8744e0e18667a64c920ea528465a6283986cd
        ]) (by decide +kernel))
       )
       (br 155
        (br 99
         (chk 9 4 2 2 5 15 (p512 [
  0xb94b251928ed8494a87153c6ce9329a989ea7c8b129a465935a5535a9f61cd42b71675656a195297d8ad4e4fb3cd42878491920aa11e48e9328290e56cb5e2cb,
  0xd63aa31f228f4d3e6b21cc988732a51f253ce0a50c535191916e94a32c329a9b788a117283c162a212b5272f11e23b0b55ba6c274cd50939788cd0e2dc98aaaa,
  0x8b3dbcc33eb2988f5272a14c612214af3d5390874895aa18a860a845315b159285894b093c484a76323c484a2b571862b28298b4d5b9e72d0b730ca584abc8ab,
  0x96e952fa8ea0aa4d9e1245478a04b74143d5e28a82d0e14309594f54559a1128aa5467a4b050fe44a1c44a0eb4a2acd14264a765ac32ce3f90e4acd721d1659c,
  0x35c6499e7322a2bca18e91523aa5ade721eacf2534d1eb39608950cf54c14ab9eb6712b153364a9b1164d8ce399f21164a5825bc15e21eb5914d929830528eab,
  0x12d
         ]) (by decide +kernel))
         (br 96
          (chk 8 4 2 2 5 14 (p512 [
  0x14950145cf37a95920492a2a9f13159e2b470b5929eaa3a2b3965a8c142752d4c5a7b0232cc37a94d8289498aa323c50a6c418954db5cb8a72cb0ea41b0e12af,
  0x4b09508111422e6827c96b157aa2c8aa2e56a0233cc3798a3a02829f627d6b0928e79cc4d23c48ab0ccd19e1cd6f095089b2869d10721d0252b3c849e6b75e8a,
  0xf11e4b52052551d362051ecb14ab2a2a9e915136a582b0c1e62a41494c26ae564ad30d294646790e61a626b9f315262acac283bc65a4643fd9f1535c6199e7f9,
  0x3cc4f8a53eca18a8f5106508f315424929e70567a6c21e2a256
          ]) (by decide +kernel))
          (br 90
           (chk 8 4 3 2 5 16 (p512 [
  0x24255529e9f4e662039a5a44c269a9cc5478cc63a21258c74ad03894b093c5074195a876583face4722a8ca1c3fd3cc5d5d1710927d068ba322dd398ebc59ea3,
  0x162bd9667d5a32c5bdbcb944c769a16e43b2c79a328b1fd4b091498aa3a23b0932596f10438855bbcd1678996cf22a2c44997a50d6315292a5346214e678a261,
  0x2504e7f5e99325a8ab268b45c8a95eaca2ecb7c864a72cb2926ba2e622c4f316216543499993ed8b50d17c9882905b6e4c79c9516b717a968c995ab757b2ca99,
  0x11916ef93d4d70b1659fc829ae8b13d22d6e5260a26d
           ]) (by decide +kernel))
           (chk 9 7 4 4 6 15 (p512 [
  0x32795e84ec55194fbc4334e24991d20b8f1c58624c78be478a253e2057a4151952c25962f496a9aa98f54247aa1291948c38bd54284bd50d6f1d13d5ece59ea3,
  0x1951d5f0909cbd52d11252c743fc55e223b392b455ee28ead70524a5692aa184d0c8a9392b47f78a6d8630c9327cf93d49d13a1e49d5687f5493122a8390e9d2,
  0x28652798a1a6d5c529e6bd848aba930922af119a78c669e22d091055796521357a6a73150998a88ab34bd06566ab2893169a79cb63a1392190af12bc78952479,
  0x4b164b2c414832d2a1618cfa7a82d3419562449a4871f6589129546596a584abc20f2d3168ca9a4a515aaa7331788c541427b34b8a334912a3c94239972af0af,
  0x560a50c95f2564835244a90705136a1a6adc5ba3282892b2483086a17c847a848344b0c618f611c10d2a8f41929454737da32414cd03da0d6261d3482be5421d,
  0xec54a1c24c9bcc46478d952616c7b29af12331596adc4d8938c942d766a2c53df62dcad2af4f5b519828997a88ca4c324a17cab48928682aae8ca4a26d424542,
  0x5b0c41d9e27acb61aa4849f61f650ac4bd4943b8f33ec77a78e6454f543c24499e27da745e9e72d6584f55af145586cd0a52b452d356e30e0e1fccf4e9074e49,
  0x755c94256b2c4767aa
           ]) (by decide +kernel))
          )
         )
        )
        (br 125
         (chk 9 5 2 2 5 17 (p512 [
  0xdaacca50ec7a184398f050bb31e0b293351d4f5e76719a2872d20a96a4cbd5c94b4154f5365222ca53063229289d9d4b5645ed1c1f31950d6f3d0bda3cd5e32f,
  0xe9d1ae59456cd45ea6b4916e6bd062a2c4bd33e3a3c4cd44d0eb91092448b3c4935d952519154169e096c256e67aecb16b85743ca41439333e26b1851c54cb2,
  0xadca5508a1aed7b15465825bd354b5e65651913a3049da7a3a989e31565d1c19b4f47509524b116f3d8a909948c194789c545ec74cf15a15ad784a02788f144d,
  0x62ab2c24a488319ac18489d016bd3c45478d357622643a5a8b3d8c74e44b4c75b9ed5a162bb294bd1398aa5a10e9cbc4c723a8cde482aa4f6b75182654d9683d,
  0x51356c74949e64f5614c50515e45a0b154a4f30c13c65298a7a2ea89c553d4169a79e9ecacb8cd0be94aecf324d961e265a7262d614e6d2b7a3315416921cc53,
  0x94a92a189345c24f131c35e263999a5bb04284f1b297aad286589652c
         ]) (by decide +kernel))
         (br 165
          (br 99
           (chk 6 4 2 1 4 10 (p512 [
  0x33cbdb1aa3a63053e47f96e828b73e536b526260a6a969353d4a1cc62a51d391e450d396196e8b0bb3256f2d2ce878992d253134c632f1
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 20 (p512 [
  0x92265ca8e2af1345c94d554778a32cd5b8bb26c678cf5d8cf60d4c5d99eb92dc5559e5d8f95c8bb5bc556a2e4f53e461a9a30cd7928c1d5d475b8c3a1c255f2d,
  0x8694a0af36694722a94a26c533c4c68632698e5d36455196b86bd9e26bb087b7842576a3bc4b94686ba26bb5e8f352947226bb3cd8ac11134a4b982889aed5aa,
  0xb68bb35e62bd23294bcc3ccd75b4409766bc4eae97a8e3e44d6274349547b3b0d822aea1a5e22ef12853a44d5994b0cd704da7d7610f6744d863050735e62bd2,
  0xb245c9764e51755ea71984abcb89364bd8655c5368e51e2b253c46ba872f3cc3d99f075d884b5cf1172509e37117151ca5848bb78be46b919c097135e262eb09,
  0xd7f8ffa98f55c86727cf54eaec4f81c612bb22d6e4f5ae3fdea9b8aad42ed825a9fe29f43176b95b553829ea1e4a151c4f96ebb08926cff5bad4c30c1a0b257c,
  0xaca5e2c90f32b5764d8cf4644faeea6176f520b495c93d23d6e7f8b71f25bc5ccf0cf9ac65e253ca7bd4b3cc478d0d1309f78adcb933e8984e69ecf4f5094bca,
  0x355e99abb0bb46ae467947293255dd4e1252494cbc5dc1c60a5eac8bd3369f352029ccf5e3191ea4e62e89882add176793d49494bd6621079aa0b1722c5d9ea9,
  0x7129a7b032f0abd3e5339679174a4a3aab152ab3d4e44a5175ea924c54f2baa6a84ad8a884c567abb2268aa7a8b5bbc430482af45d99a49626a14c6525caa61,
  0xa7c16e2aff5e91721c8aa7ab3e4c1774326d4d9a828ee35745d478a9479888baed0194b04a6a6a456aaa3cbca69f27aa269ece58645ca1a7b7116d5da62b8a2f,
  0x6196ecd2b4bd0bd94a2e2ecf2b914d67d7753155a1a5e4c6a6304bd5cc541cd4255d4741d2f22e89
           ]) (by decide +kernel))
          )
          (br 65
           (br 215
            (chk 8 3 2 2 4 17 (p512 [
  0xeb298ca429c871fd8651c4de233c3d986bb2de8b226a6a8e7f27a928fe538cf5dd4c478cf5390f29828f917a42653055790920a4b4cb8ad4c65a2e89bc56ac1,
  0x530567a2ca9aae3d94a2ed5a9c94619282c5d9619a5a97b2d2ec21e5240c162aaf17a7c94a89a524389aa8f093d49d8a867cc4a1cbc43cf425e5730d77172563,
  0x920e3fa52a9c542b612a782aec475e216b093c50e5d94e1367344c3d51778c1c84a1c4e51d78a9d9ea3089c1c27ccd83c55866b8c9848a72d4a312d8aa12bb2,
  0x2753d425256483c6ce97d1c3b8be8991e6ba4c97a0e1dd5721542c309978b265a4b4899927fbc4f613d44cc996c2483a5e5aa7af11e2ff678cb41cad58c2b62f,
  0x1070e64dbc50913683b3ca714e51c5729c05ab5e2c309b5ab5c588b1a125117c3b84e478be9312f336c24da12c378963
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 19 (p512 [
  0xb2d4ff10550a324b505324b75d96a7fc2428e3a96a0e214c3286b892a83adc4b5578b94394b060a3d48aa3b579e92927a9b14f62ca55191645d770997bc59f9b,
  0x2fc756ea317620aaca32c328e0e8b7882265eb7bc41fca730c3f25eb7add7657b045d8af5b87f51cbb4bd828f192f318b105429c4a55ba8e121372958440ac2b,
  0x9dcf223c83a26b72272f152712b65a13705454a7cd43366a8aa849a8c33352f44d6e47cb41c8baf560aec44ccd16189a2e5926289a6c66a263ca144494a29539,
  0x1e2bd1d44dabc8b33c5062b0708667ab56aff29e30e0a7a896be53a7f8249f26688f2fb04b091d2f883a2a8ec152f3388aa6a3bc1cad4e82f56e5694f3d16e38,
  0x29e4e21fca3c7cf59e41c7f27c22ac328e0e2449b53b3c4da0e67add1627a53af47728411b3cf532d0ef115a2b4849315e9422f54e424fe7aaec4f96e8b33de2,
  0x6cbec33f883b2c1cd7a4498a475967aa8d3e4d54304ca6abb7a96a62d647a9433f915425772f14a4da6a16b1d3152daca5e950fe8ea329685bc751513a428fa6,
  0x9b530b2549373d15a659dd352f8569dc48adc5b8fac93d8a68a1ca51928662c4ef2548969434d8e88eaf54d9eadccb5183bb2cad41cc92944493a4699613a932,
  0x57a76a7190d25290233c9d7a9537c85e9635312fa7aa6f98c9093d4659827a9f29d5ac54474c52cb1514d5e99a54cb56e25eb7658cd22ab724c6195a5b9de0e1,
  0x2ed29275571769513b3d19ab787b5d860af51d3e45dad4529e6c94e913326522ecb783d5da752967cb49c95e2f4a52bd3119e5d95ac109c976cf2f546
            ]) (by decide +kernel))
           )
           (chk 8 5 2 2 5 16 (p512 [
  0x98c8b927592af15eff0af1ccab95e8b2ed72414cd0b7a185db044396ead828c13e63329081848af22e327aa74ff508cf304cb182658cb306329d2dc60bfd6b15,
  0x49532878f3cc334bb4be530546542a319e5da3a8b98233cc325aa13265229a60c14c932d7219e4f98664cb53a7f1962e51d2a529abade8b8a698254d5d6f968b,
  0x3dadc671dc4d93e27cee2b54e9d25a50ecea7ca46b94eb92ce5ba3282cbc4f90e0eea790eb55b90517b196782f4e6b54e8b55cac2204739
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 81
       (br 138
        (br 142
         (chk 8 5 3 2 6 14 (p512 [
  0x226494a229aa12abab899334a6c1444b0c4895aab27432e0a425422bd56b10f1274969ceae2acf1bdb3e6e2aca1a5aa0a62b7162cb2af11a394d5d4babd672c7,
  0x182ed5743898aea832d4e68f57135788cdadc9c9095ba0eabababc4793e5a9526796e2d6cb2dc5f2aaa113e5b99f674f5e25044f962285865ba7b0966cdc5f9e,
  0x838ab5bd0c32e8683d1d112a651d53c696b2d2a678cd47da9e7ace496a0a788b91295b92d82a22bb10541b34338b71979b30e529ea6af1a
         ]) (by decide +kernel))
         (br 99
          (chk 7 3 1 1 5 11 (p512 [
  0x97d87aa049920ea3aed573914a2d99e29596888c321ccf5097560d561e337196ab222a1a8e82a86ae3c4af19e3ed5e5d4e41625d4e6967da844d4b650aae26ad,
  0x32af2f16e414f12fd3244d0943893275574714b3797e445f641482cc4f54be5a12f7cc4d314e85597e7dd1e12bb0f9a59313345ed872f9ba3252d195d92228f0,
  0x1253d4cb0af94a134
          ]) (by decide +kernel))
          (br 87
           (chk 7 3 2 1 5 15 (p512 [
  0x3273196af3704e899eaab928f12c4425567dce65230cf5424529f292a52891e2b1a4d22b70aba38295571726a52cdd47abb2c849824d4c1b187899b5558d06bf,
  0x39177d9378286b3c4c155a7c78a124266e20a17a330953cf1a58f1b1a444fa9613733ce41ad11195063ca7c88a8e4dd634fa72c513eb1a4e5a52ca11628c8a12,
  0xa395b9bd2c8bbed1922e1e34f44e963ee6e1f65391e2335739a734b84ab48
           ]) (by decide +kernel))
           (br 85
            (chk 8 3 2 2 5 14 (p512 [
  0xf84c5c27c9d225822256e8717d3c4a584972424952748394c4a907294fe5ba0cad20e9f399172dc8b96e7d2964de4af5296a52e69e438bb15741adc875be26b5,
  0x24f5186c5a9f39abcdc4a4b978813d6e49aec4a52d5d892d8d4f60a4440a7dea17af5414b94e662272a793c24460a0c9f4b1295b92960d5c609297c83988d427,
  0xd4bb99f4b286a39392fe96c11674d686a38abc14b93d696bb26229b2d4a49c97731424e652d5749539a78278f5abaee2644484aec91a3adc424f5bba9e6185bc,
  0x2272d4
            ]) (by decide +kernel))
            (br 78
             (chk 8 3 1 1 4 14 (p512 [
  0xbd3784b3c9b2e5135ad5ca58de0e30947af63d49b33513ab97e1eb4b1425a9bc2c6968f3ec37afc789f2618f12d4e69f8b814281265e2c3538bd30cf54460ebb,
  0xc632a713e5e87f16c8b27252d0d1367ad432ece4a5ea25ecf30cb8d2d37a78c34bdf2898c32b41bd9ec133458b2d424dc30ca160c25133344e66ecb8c84f9e24,
  0x2728ca0d136791761c242f53e5952d979434bd5a33e0ef11862f4837cb342fc41bc59e61bd44c97a554bd30d7e17aa4b
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 19 (p512 [
  0x115358d06508abcdd6a2934b5db3e124dc60d2ccf2d4aba52658b53ed77091764a48b28586f1a78968bb9498650d0778d2c14f292ed07a5d5c52cfb61ae626ad,
  0x829cd3eaf370bb5c81feae8b94f0544488a1c3291ec79a49494243a04498788fe92942c3a599614b78b0eaebd0fb41478a4cc561a7c24cce8b996a529645d76b,
  0x8f2c417b9699d1184b0e8e4454f25a27a62848246b6979958a3fd54c1048b0e13475f850b049f3c5550c5619ab5258150c9f246aa26cc39cc245556e4897a679,
  0xd17a59f72d9cca445a125887f212f16792d4c54f11161a9e66a0e67dc53e08ec52c47da32c319e30509a1a0c33e129f9c8c11836f212b8a7260b149ca25226ad,
  0xf43c24294c3969254c68630e5ef5a594752d0921df68f0cf30cde53ca7cbca7a12cd4c69653c899715554f4bd6e53d095c62e182bd1b47ab354f4b5d8a18cd4b,
  0xda969f2fc58c1ca75d899089a5adcc32f522b90de45c5f19709abade2f4c3524a1a5ef1444ab9823c576a999e5244d57a61b05434be2e30c788d267af4b1538c,
  0x7a26acf3ec1c97976cb488a6b04cb0bdb8c4cf5147a59973117a83a6265cd455cb745ec652d864c54a7aa26d3cbd3ef105b444529fcbd2c696658b13d49924c7,
  0x1eb07a5cc46794b55d36899872f25e838bd33ec6abcd57658d6f105b2947a09f32d45c8297a4c8a39134b338bb4b62e66f16d3cbca0a6a8c87919e8326262afd,
  0xb541420c9f16d6a5085aa32c16791751d7f4b14745c66be6965f94382aec426966c4a997a622dd5344d5732e8e29b4745c41e97133d427a829a473a185ec268e,
  0x14745d6e
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 132
         (br 142
          (chk 8 5 3 3 4 12 (p512 [
  0x6d4cb94dd6a4a4b733de254ccb3cd1112532eba888cf156c326cf1abcdc534cfabca4a3cd4a6a4a30eaf436394747c3c56e658833c69a4deb6162b75ad5d5ea5,
  0x3a5a4151f3353720a78b0cbab2eae2dcf32c58e1354159a62b0d1109f2aeaeb1ac463bceb62dc47c9abc5055ad5d3731d9e890bdd35296196e4de3247c2ad526,
  0x1052f49526e2bc6b51c9babb1cbf2ec4f463aaeaead9392a678a6b578b823d5a62af69cb1e6ecf0f1c
          ]) (by decide +kernel))
          (br 87
           (chk 8 4 2 2 5 15 (p512 [
  0xb6384057b4b24d7e7b0b1419865f93524b531869fa38a3a2ec380841adcc310661d1c4b5066199701ab957638c52743069747404f117e85488a5aaec320d5aa5,
  0x7d9757272554ad4e66e2ac6b56cbfa39431554056f3709eababb1c3c529418c555a323e4c10e28350e6e19a6297b395547cac46697b47a595b1aca70f255d5cf,
  0x1448446b6a19dc3f23e6e445174049c922ba882d35a99b9571f46430d0554cbd409554e5572514d9ba5a246aa80ca56e4dc8b922ab0ad3363e9aa32464ab92a,
  0x9eb394951227d39405833733e12e2e53c7cb09113066f471179693713c912f6722c6aa33455b14b1a3adc61a225eafc2865a88a4a828ad284ab60878a7c91415,
  0x30460cb52922292862
           ]) (by decide +kernel))
           (br 99
            (chk 8 3 2 2 5 12 (p512 [
  0x478894a4b4d808cf2755a51c92a5ea6ab501ae897ca5112c5259c9052b555404cf20a14c89399521059a2aa9cca5e24a686c326a888ad8294a9b312aab16af37,
  0x16cd92d5597f25079b165b11a3dec1cd9ba393689a3e20a19d1d134a5562443c58689ca6875728e4bcf3c3862d1d4344d562548d3e535788c54d5f64d5258cce,
  0x4bc4b5675868ea1c94262872ddf64952d2455697c7c58a921b59a3334792c645fa02b595b3ee3e19b2d3d4bf20a92d8d5ba69493351f3
            ]) (by decide +kernel))
            (br 155
             (chk 8 4 3 2 5 13 (p512 [
  0x13e4bd535553cd4230c33962529bd2f1e29f659191e2c326c9c9e6c1116799724f8b580a256e5553930d5652c7895565e0d5ba79831cc828f5415e29b14d9f57,
  0x9e4723cfe53cb75aaac4189b5a8c362827adc79b0c80a6dea12c9b4669226cc188861bcc914049f5e9555c45b99aadbce9ebf29a6086f16c1366de2495058c8c,
  0x66cd632f12324d4f560d24244ce27916528837989cca51f0674189e736286726cc32e562b71e6096473f89e1255aa32f3439015a4aaa72f14d91713eb6cf19e1,
  0x7f19c82942cd08ec52724e57a7a92f4e4f5948
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 18 (p512 [
  0x36a993d50d873920d552869ca5eb7a58a1ce52fcd943304a556bc441582628c12b5557891f53d9e08cf35ba8462a0a16f3930cad78aacc7a2e20d1755b2eaf29,
  0x1f9ca86f12e52f14378a0a7314b535b9174bc8bd5497c04bb5f89e97a7ac5c2ecc52f62e8fadd563cc79adc7994e4196ec116e609862453644d4333d06305431,
  0x17b3978cd4a697e50d1f67c7f53d7dbacc62e1fc8ba32a1bc441922b743aac9c982398789f767618ee314bd1395565a7abc62e4f5350cf17c14b153882da4cd1,
  0x50c5aa2347222b1a32a7cc4ab94b55e8ea1c951f5b9051e69cd64bba334d18aabd4ca9d1c618e632efa50896ce4ee5bc7c79a7219942ab8abd2d5ba78c550ca1,
  0x744e4a9cb3c98a3e528bd1ed6940972b70b75ac469629aa53e480a0511296b9232cb187466fecf29a65a0a67c944da269ec7c65cd6af530f10ce965a89f32eae,
  0x18895b9cc538c3278fe8fa5845e962da3227c915b996f12d6ae14d78e1f161e2f516ecd16e731e28f17a5296b5736ae441517c38c163cf92ce8bac489a3e9a8a,
  0x479772f4f44dab73967d2cfb10ecb0bd1ed5724450d57339ce96b78fbc482837c5cf34f9623c427d867c8bb30693171025e962a714e79962b70ee3c51f464fb6,
  0xa634d564a6cd54b19272b396798c4e9612f51d39a4aaaa7cd4ada5ea3cb49cd0c2f4cd32c7b9a89d45c9333d3552c649c9862dd392b4a596c4eae33c23d3ea18,
  0xcb4e74b1835722e19f63829f628e4b5318b8bb8fc14fb60a3c2dcc34e52fa186f2fe8e2f69e2f63203fc051e2f549609499ccd497cb46693525ea3d6cbf5e867,
  0x22f2d2fc92a5e47df69692d8b88b
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 142
          (chk 7 4 2 2 5 11 (p512 [
  0x12aecf616c743112b38ab23ecfab98ecb14a6395265ab42f4f528e36d8c4ab1cb598824a545799a8b91ab51377ab0d122dcb54f43385b5e96abb2debab1d9f39,
  0x15533eaf3750513159664ca3daae5ed1c265292eaaf638ada24cfab94759d772c37
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 18 (p512 [
  0x92b547282cd16341dea66d5c5597e5babd310b7b19355049f245ea98c7c5fd864dc8fa5e9b97ec752c20ca95b94b61d55eb2909795ebf24d0166c6463c4e5aa5,
  0xaf305199c85b95ac196d5e7b130449325c97c67c166a29aba98f552dcaa94f564cd4068660c15359493155d43262a0bd63e8993117ecd8c95516e5255548bd4b,
  0x30d0220cf5274a9c15324a54907f40936953157abb0c1a5882a724cd2d6e2055624d7a9f1865e94b286509dc83838f6ad9692928eab23f4354d4d1475d820d6e,
  0x2f6abc1c7d2d2a5d36726351f0a7dc68729828c50c5a5adc5e95644a629129a55d9a62a0c379575b85d558cd2552647ca69575741ca695683b1c7f4682460ab7,
  0xc7a9f24b6628cce56e2ec9b92fa59634d5599cb349cbd53e4e416f2d4e58298bd55652c305564c53d4a494d0e964d4bd18e4397a7d9c84dd2d5727e6ef567c7c,
  0x3063e1d41ab862cc5a6adc67af66e5dc4f5877b97bd46294b4bcbb54d437a8678a5b0efa7dd0e6b4f9c897d56632907b5d9594c4fb25a94a7a7aa622254348d2,
  0x9ed353566a6673191552ed8661d2f4dc508b74cd545b602c7157a1aedea20a67b0c4dd4360d3c2ee9a44bd4665ea9685954f7ab3ccd3e6ab2fa589a89362932c,
  0x2f9bcb45e8aab34b92f65b390c32735396cc4ab8b94c42f4f92bd3a9eb366a2ec9518197a8e196b2126852566230cbd9ab365a12da6b3565061af69f3526a9e8,
  0xb73224490a41c60dd69eac8ab14328582c32bc61b3e0b3520e82841922a09574b0ab8398297d25ea7d82dcc3acc1d9a2dcc33d5
          ]) (by decide +kernel))
         )
        )
       )
       (br 87
        (br 150
         (br 137
          (chk 7 4 2 2 5 13 (p512 [
  0x4aa7091828383d9261fe3c573ebc6875705dadcc32ad822dd4a106c14e4a541c9c9561ad7a7f0b983a45e3170abd2d7b5bab6528c12955a50c63ab252b05e31f,
  0x8a12888f15e94d5c51d584acc24ca972f1a48ab2e5153c5539e8c71e25e992bb1718297a529072dde22de12ab16e8889d4454262b0e962ecc32a6a4c1460abaa,
  0x2ed4b5fc7
          ]) (by decide +kernel))
          (br 165
           (chk 8 4 3 2 4 16 (p512 [
  0xe18b5906bab923095b8a3de4a147c4547d23f4dab98eb722a9ea3f257ab0c5a894cdc2224961d5c53556b58496d16aab9930947dae45492a3f4d4d484ca5eb43,
  0xa850956b72fcbb182314ab5b97753849071eca3a6e41d22b70febf78a0c9c8730871425699278a334718317bda3e126693927a218da4f5016088f4f64a88c26a,
  0x51c7f23ef141c5e96e4f9170f67f3ec6d5d860a23570d6b755d4c11f636b852be5297
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 17 (p512 [
  0xd5179e97f1507fa3c25763c4b51e22de5654e0a2de5250c7f2d57b570fe5ac1c2f4f67c8b71dd8354cf941d19789531949d13c32ed2a99cd3d8a90745cdd9a83,
  0x474dd430ee78a954d2a6121f2a38b5ca9162534332ed2618a8c10fecb45ea7053064049ba535d15694aa51528753849434551978cf6ae25264bd43dc746baae3,
  0xae2b43c56e5687e464f94c8a147e52cd12624e6e35ac68fc1455d1c16e6e55882cdef6b1a1d8ec317e6b88ac7455a2ef57888cb0cf91f2f12fe8e90750ccb3b9,
  0x5299ea3e22a9ed0cb7731492134347e0a1dd193c51551e7aab109a494d41cee26a8f96cb090a29612771eb69668cd0f1c1a0e775a6b288983326b4d65659ecde,
  0x288dec83d8c64a0a55a0fa31474ad6e838cda1907b1a2d8e9328e78b0650cab5bd4720a4e63aa1bc51fb189d47c9aac24760a3362a126369963f9cc94a2e121e,
  0x24fa156bb3c4b5a6adc3e489ab94b251155dc1e0a11583a2ebb5f813d40c25635a9f645de2b71055bc959a19ab741c4aa0b5350c2b3375b85b8a9e36f26e9593,
  0x24bb1565eb04559965dc960b531e25e8bb23e5b4dc8487f789aeab828ab294cb28f639e89e98e78aad167dd0c7c87f78ac6438f10f92948b45e13579e91505e4,
  0x1394f56141c55d1c5592b2d91d334893158ef107b559095b99218a5dadc5a9767daf59a47c6ba6e3170e23e2f579e8c915664a
           ]) (by decide +kernel))
          )
         )
         (br 165
          (chk 9 4 3 2 5 14 (p512 [
  0xd559551f3470bb8fc4c224f95a6a6734d8426d288b0c44daeaa96584c64618fe48982534b1a09098c94735d8eab186554bba1a0ebf1135b88cadcc755ad62b25,
  0x5bcf6722ee871378c7c449822ef3747cf9aa919326722ab375868e23c6097e8ca454d5a57651c359125d8f9295068f0bf43b049ca32a38b648adcaaa8e6bad49,
  0x4266b4d56830e6e2eed22aa55adcadab9930931e23291ae445367d9761933d4e4b53ec608b519aae264143d505478b8c14c95bd5d8626cab18f39176add0c9e8,
  0x505a1aec565867f93584c049b9f62ca62bc67a9ace582305430bd608fa7cc145294f3c6869cc54126722869c942c3326ae4d49ea72f13ecc95ec248495345e2a,
  0x955a0c55cb1bc93ac39bc643d5f2424f15e99a3c4414fa52af53d27a66d6e86157a9a2f153345f57716eae63bc69a50d131f6329430922e829354f5e28489ebc,
  0x8aaec675434dd864d821d868f41d56c129229612ad2a6535f22f435d7a7f986c1848c1455e217278b0507668b72745b8f1456a616f0
          ]) (by decide +kernel))
          (br 138
           (chk 9 4 3 2 4 18 (p512 [
  0xa2ae8e92a0e5a4828f1416a743063c1e923067a30cc706190e930778caca99f25ace4a19ae509532513916a55b5d799592ba794d0fa54d25295053950c66af13,
  0x9b66a0c8293754d19849e293abad49c8f516f1d4958616c9326e2d5eacd3c4aaafe862fd054de8e285193d4f9306559265aac46196e186b79b893a3c16aec715,
  0x2ee0e9382a44a48bd5f96266a7a35c4168ecb2b5119a8f59c8ab164f9928b73c4cb16e4d916cd1e213eaba1aa7050a9cde12788849aeab27e0a11c6596c8b588,
  0xccb16e6596d3f059bd5c43a0e609762fcf93c52b1254768250cb7789093c46bcde33579e858d6e2dd174341c8396e58d8250d6f848ad295078eb0c1e35758d6e,
  0xe6a615255317ab9a1ca60a42465905a4a72425473353936cae3226a2dea660cf40dac350d5366a847c9424e67b191552d92af10c3609328394360cb95b8c141,
  0x5a4acd256f1b4d8c7c87c8bb2546b3fcade2669622ecad1767f0b132ee62f484a9e7f7888327c93a98f15c8b732c4256e6d1fd0755cac47692a796e109306ca3,
  0x7da0a3e66a2ae4a5048b97e65a8ef9293050cb4e5199
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 20 (p512 [
  0x9a3e26b37a9a260c32ae0a5e9d461a9d82256830c7398d6c327a4aaacbdc4c930b76192689a2d4a3053d24d13adc66ae3045a68f354a445c91789f68cce57709,
  0x60d494ad11ac89ec94c14466af9155475e2b99062f4b15593d82d34404a166a56253434452bac9559eda58623a23b559e91dc1a3ec311d47d9b43adcdc24b374,
  0xadc3f3d811f2547d6e7fbe4a520aa694ab49ed2633559414ab156658f941b0455926a50b53c67a4951f82d36a623a43c182c5576924e864f51147c4f43bd5652,
  0x93551d39b9b06106cb444b9956414f1336579553e7a30c94a2eb123a32c939498e23cb72049ea871d55c145bbc54a24b4760cc347e9b55136198510dc615583b,
  0x56cb29cb7959af3d15747608c324c4ad176591649a0c31e56a385ba0d438eaad4a32cc717aab093a99862b493a1ca430d8256c5e6a24b533c4a3cd69b050b655,
  0x98f92c55961a277b9c8f90bd30ca18f5476ee47b98f529b1d41b3447d6f130cb50d132dca1d3e5229a898e8c132e3f3d09527d179e8aecf547928812dc618619,
  0x269b1d061d354332e6e29aa1cde6a4d6a68993750cbf44ca9c668e51c474bf3364aa6cdca9a9b2944ef650c9b926a1b345ce6f592871354c8ca6f4724a4dd59a,
  0xb744c87a6ca4c109d8c81dd2babb0cc794929324f9accd48c8a68f9224c7a0d9a286492b58a3358329466af3d0fb4a93d44d6a3349565866d5cc713745d6a65a,
  0x16e2aebb31c3f98ecd0ff59838
           ]) (by decide +kernel))
          )
         )
        )
        (br 99
         (br 165
          (chk 8 4 2 1 5 14 (p512 [
  0xdea44549b6d545083d542c32d4bb7cce6862b49cb3d3118256a2c9d16e4e982f5107898e698cb44b6623d49cc1d2d10e378d6b789d4c1774330deb1155c54f3,
  0xc5864d52d1eb394945a542789252dd762ed254e53757116789ea53c1e264e5370bfcac943d5872d24a88cc68e20b5551c7aa62f14e65e227572d24b5f65ab5c3,
  0x7696897c145494252bd5863051fa9ca4529474a60a136c6a62b70a6de4c35bce46196e52ab483a0ac996c4c62cd494a0241e6a8996b19262162829ead72229cc,
  0x50443b34e72d4c5051
          ]) (by decide +kernel))
          (br 138
           (chk 9 5 3 3 6 16 (p512 [
  0x622630aac559e29baaf071aeab8bf2aee650987112264392a6299a28e83c4c83c760a99458bdbfc6b987374b44464a4c88f2665af91965295623df283c653a93,
  0x9b30c4db36aeb70a53699a5aa3325058ad4a5a6c4430c61d5e5e3e4a1668b954e0b2d9b85bd97095f91d2567524489adc6baaebd9570f9133e505a98bf88cb55,
  0xa1add6a08f61962a10e696ad423c863dacea9dec39dbc508a15896ee623c4aa0a7311ec310932cbb33ac4399624392d4c8b130cd747decde10eb118633505b78,
  0xa5a88aae8e2dc9b0de6baaaa0a8e9c88cce54725755c3b0d9b978849826bc142126d5093278cbcb4b34618e62859b43026e130516ecd39d4e6f5712f4156e888,
  0xd45add6b89884c156220aa6b0e6a30d132c4f59c83fe3a6ba127316acd30c4b4c17aa12788969e235aaca722f0f1324ab1a19131d4993c489c1422e264251382,
  0x2558ab35c21d5616d86b125a618fb61d2d45c4c509f27a96acd11d55afc66b2e864c489afc89ac4b70c17aaea39a0a89aac559973722655b0e8f6f1ae848ab07,
  0xf0b74b60ab988ed35413d59b3710716d4278a822b643a82a13c66eb5cbc4265e272cd7d9e255d1c35d5b4e56b97c4ca38b766a275311e22c733349b21d4241de,
  0x17
           ]) (by decide +kernel))
           (br 120
            (chk 8 3 2 1 4 16 (p512 [
  0x22acc52b4a1a26a99f650d9e6195350d1333cc32b51b29042a25315ba6494be424a2683b265a2868fbd4b5232cd9a88984da62895359a224cd5a99eb72b63b39,
  0x7423eb730e0a4aaec47d6ec556860d5d1f0c98398218aababd0e2655c8fd8c7aab2aa8bb8cb0c2ecc9bfc4c89b154397cb464a2617653a2c66a9a50adc84b2e5,
  0x74aa882a3ea58eab4a69f224c438a566d0c23ecda1a321871da6d1c4a9312259647493264c556505a6cdd6e2fd051428ccad8230c61d0d19838cd18666ca452c,
  0xab3d4197433054d4beaf294641eacb94cd4a68336aebb99f375bc
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 17 (p512 [
  0x14b120a8eab4c161aac2d93947455a258639905334a6a4ea69b1ae4d8619ae7ad34c1548a6c7519ae8f59c816f4d8ede4e7492d29aacec1858be4c16bb16af37,
  0x26126b766d4ef63cc55526a9c141bd26cd05cc1526d71e68299e53495253050a6c14e654c945b926cd3685b9174d33d392263ac314d54e0a448a6962449bdae4,
  0x45a959a24d01194cf0daa4a25862e74d495430cd5b982892aaa4a86b9b2eba50d5b23aa3aab599c94721cd756c474ca23d5d4e6aa5b57121caba391d3d692c31,
  0x98220aa5304b144d57471624b68f1f1e6898a52b85cdce9222cc31ecff3068f2f19e8999b398cd5c45983495e6a198350cc1926a19cc5b1e6c1548c516e24d8a,
  0x5969472e59b97d2529147aeade5699a94cd46b8a3a937996a6b4d8287cd0d3959c56d355a4cf95a530516a7cacf2daa8931e61e623dccab529834910520af352,
  0x9cc5925256351e5e1932f2c51d262cd8cce48f947a69e653464b0cf3978a53e43cd4aa16694d5595b10c8b1833952497d362619355c951d1e62ad735285499ec,
  0x7f4d17330cb2c67323cd7f4796898ac3053d5354b45b9e6162b2c14415532d36d3488d0ec72f29a67a6a564556b2ad32c66d0d2b16e79925acd1e5a44c8fb3c8,
  0x33505b7af74d1e65344997664e1d9b92a3ab19bc24de664afc889e6a6ab63cd534450e1272524ac58289b5faae5b470b9a33494a60aa38bb56ca91ae808cdad9,
  0xe5a95905534b149458cc5574925a95d0ec6414a9a4c88bed13bdc7c3d51fc3ad254c41693193ee6a88a3aa1882a328ecd456505bb9ff2b26a89ae9192a687414,
  0x4b456c6191d66adcf92fcc996dbc9285fc96c6ff0ab224c133ec72b1eaa18bb1423062743105a9a26a1d265a2ec32
            ]) (by decide +kernel))
           )
          )
         )
         (br 138
          (br 151
           (chk 7 4 2 1 4 12 (p512 [
  0xd92a1f62629cb761cf4cf1862dae5e35717a5b86bdcd9e32e98a9e92da48caae8bb3d8633c30d425fda4b5a19255b56350e5a2872d5c8b90bf2d6128330e234b,
  0xc3989727f9b6d224c4961c5eb0e24eeb7b106379435095d49e7d22535350baff4c4b95abc44b506498933fafc4f52933cb98c85ca4c835a8c5932b94a60a44c3,
  0x2d298c1403ebd2c425526f98cbfc4c8b633d6ab91fe5c84aa0d730
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0xa2db575dca72821fcf598a5b47888a0d0d1319e5ca8e668cf7aa232d11355c9450de33583d2c7f833f1b436089f659431437aac60e1eb1729c4c52d7ac1e96bf,
  0xd62e3c455e26848fb3c69e61567b4ca43d53d26ab9abcb4b4afa78a5260909252f5a7cc6863e4506a635ca1a26b751d572d28e94c64629093d439a3cada9ad64,
  0xd05050835bcb75f13056b5c44b0d1382ac6860ab7ac952d88d5ca7860d9e9a172b4d042dea65ccb6ae4e48caae78a9aaacb531a38bebe5575347da932929256c,
  0x4b96bc144f44abd4e62c68ec153d11d55d05ae35cf55c892cf45ca52f1a7d9c54cb9828b95ab34aeace1e25aadea625296d4c2792a9cae49ccf525558559e28e,
  0x93d20a9ec74cd20a66a8f6360c9e96220b494f5398e8829cd9b5320e78d3e2e2c28eaa7413c4b51353d6823d51d789395aa54a9a7a24ccb5c92b4b4c1156c1ab,
  0xf2267fac3691f2416c2305e247483536ab3d066ba8b53c62644ccd29e0a25af54151d55d4c6ba3a9c8c32c4de24d5627cc396aaab9a38cd27a9ca821f57313a7,
  0xbc4a91e3faad26293053d41bd4d63170f1416a63c455c14b13dafe32cc1113474cef11f32d9e866be6721e313415634e6321429cb5cf14766a3c4ff1fe78a0a6,
  0x350cf789f7314969f431725b9567894f2b25a95a7225b613c6864969e3fcf12ce58a9ecf44507072829aa4a968b0a6b492934d41e0a6689520d056aea6274831,
  0x95753584f14acf42327dbfc9d584ce5bb347d9535a96e36ac44b69b051054d6d21e45bc15e205d556b7b49e32d67c5042acf1a0da4a3ad56e4158331496ce1e3,
  0x12558454ef6b48b3a447f09e5bad48e182bd2dccb3c6622d45a
           ]) (by decide +kernel))
          )
          (br 120
           (chk 9 4 2 2 4 15 (p512 [
  0xa30e324d45ec7cc545e7216ecd30d014648b841af6327ccd6ae213290c3405655e94341c998bcd51fa597320e678db6344c30ccd90648d8d9a5362667d5e5b2f,
  0x8330c33cad829b1677a9f28fa3266ae42eb05a1a731d2965596ebb9430fe4f9f51983c4c7aa3a4ac959fd9a566962970715a83b0cbd2de274dabcb4262938fa6,
  0x46495a86cf83a4489a8e8ba3e22f4d226bd2266092af5a59ff1a4acc50fe45df230e0ecd18650e3e30d078bbd4a18c1668cd4e461c1e2e122cd8cd8c6585bd4c,
  0x3520e41e8ea98b930c8b94da393cda30d5344d1fb79172dc61a2623cff4d0b3a456f1fe2707a58c32e4a397744e964f2265c94744d1f27dbc32e8e8b9f21f317,
  0x4525169ca12f5a5ca450ec6658cf474c51f227c8f9fd825bd174660ecd9c84552425367a18bbd3c7a93a2899a5cd0eae0a7a1a92c33fc5c8bd1c55a9e8cc1e97,
  0x99e95906d5ed8c9eb3c8ba274d14351d4db1b2cad8ece419667cf4f541cc129a44d1f7adbe7244c98c7cbf1363057a56b354927a1177d2fac126489a12ada1c1,
  0x8f89118331476864669b630f550eae4158f5251947e634b0126cabd5063e16a51e6259531a5c7d5729b1
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 17 (p512 [
  0x5125a5ca4a38ee53bcc5a8f647cf36792d22e3cecf4b7ca3c948eac588f628a12aca745d06c11e62a7492df297c93d58cc560ab45c841314831e729a5cbe0a91,
  0x17968ab2dd7b16e3fa06971312d584ff4d6972f26a3e4cf4bc8999f6f968ff1064333c2e8837ca24ad1ee96790ada587360898dbcf7195e91f45d6f8e8f923f2,
  0x2ad177c9132d5a84d3cc94b0489628a9be535143b397e59e8f6f2869ed547c95667867c4d6e1e47b2accf478bf60d2dea2d4831ec8916a408f72d3048fbec59d,
  0x5e6b514330c7355972f50cf608de559968328e3cd6a45d9f1d4490517e55d1c79a262ad11b492f47d2d2fe934b3d9fc55a322b49d25e5fb3c8926a79a5e2dcf3,
  0x488da4b39aebdd243795628a0e964ad671139694b97c5d9e2aca5aa6958b92ae8e33daf2d3eca98ab5a696b78d71868f2ad07056093511e65c148511e5c9561c,
  0x50e625479559fe3fc9d6590a832568bade4b52525aa99ff63a6c7512b51ea5e8a4c152d2f4ab2d55a6594f7998b25251c9f96beca3afc79aaede5dc8895a79ad,
  0x4ca3a2e7da7452e6a7aae45c96f2e4ad4e877bccb46296f568ad2f52d3497247aadf2296ba8e26b8b14093b53116b90e6348d74784f38aac1a44691f311c556c,
  0xbd17b05a5cbc8c992156bd4444a65e89cc42fd0541d3696a7272a58b7b194f1e6559074b8985591e7fd2e3e45e563ce5e2732513530e7da06c6479314d4ffa5d,
  0x1ae4a696aeac689d0ca98f317b292de965be5b173fc4a51345d19a5ac64a51798d3c88925a7a328bcaca6a0a5c9fe26a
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
  (br 135
     (br 67
      sub_5
      sub_6
     )
     (br 129
      sub_7
      sub_8
     )
    )

end OMA.W315_119_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.W315_119_H3_R1_H3.closed_to_goal
    OMA.W315_119_H3_R1_H3.init_r_bits
    OMA.W315_119_H3_R1_H3.init_b_bits
    OMA.W315_119_H3_R1_H3.main_closed
