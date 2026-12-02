import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H4`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H2_R1_H4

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153 ∨ x.val = 157 ∨ x.val = 135)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp hb153_hyp hb157_hyp hb135_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr106 | hr119 | hr217
    · dsimp only at hr106; subst hr106; exact hr106_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb120 | hb153 | hb157 | hb135
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb120; subst hb120; exact hb120_hyp
    · dsimp only at hb153; subst hb153; exact hb153_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp
    · dsimp only at hb135; subst hb135; exact hb135_hyp

private def rootR : Nat := 0x2000000000000000000000000800400000000000000000000000000
private def rootB : Nat := 0x22000080017ff000000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153 ∨ x.val = 157 ∨ x.val = 135 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000000200000800400008002000000000000000000, 0x22000080017ff000000000000000000000000000) :=
  (br 89
   (chk 8 3 2 2 4 14 (p512 [
  0x74b9374e464972cd40c31c7e8190e8b19263a9e161f2bf1195c97ecd7fc048c8fd4b97e25ca9324bf16ac729e171116a25c888ff8095306e3eb55ca4a47d929f,
  0xe5ff4127e10d669ea5b8f8975393d4b45aa32b97f88eb25194b6161e65697e7fd5d4f4ddf3210b96690eaf89398e5b67c876484ccfd7e254872fe3222c792fc8,
  0x10b29c63a2a7f94f7ec6447cc58684b97f152b71f7c8bf3f652252fd47d0d8c89cb
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 18 (p512 [
  0x18a342d16ff09b80a2a26d8e27dfaf914f85c34859ea40cab0dc7c4febe31e9e57d0b31d17110fd5c9622a515688d19284bae5164055f4a90344c8d56ca632b7,
  0xb97b92ef9042be497318e685c1c2e5ee5a8c5254f73692e25c4063a94dadfa6b101b5a86444f9504b57e97c7c89e2f84f16af7a7a6d560a4ab53c92bd51522a5,
  0x47d33410b92fcfab51071d90735c95a6ff15a238a091daf8b57fcacaea3a589ff434ba6e3444ba0e40d0794b244b96b2d858f91b5464dd132bf4f4d9213dc628,
  0xd7e4aa0f2d63c2c53e4e4b85693711a9a7c5490b26c81d7d6a4549ec64c518b211219ebd45292f11146f92df0b125aba4f015f901484889fa7c8f94893d40555,
  0x2427b9111013257b81ad6c9a86579b89fab6c9a87374550e4de0e2fc43cdc4fd7e193354e49fafe32a714e5f8bb8fe6e1a24adcd633ce321015f92b3743a2c21,
  0x34c54569ebf439014650d0954848e29e8aadebf34c80a3f212b8d343be43190e21aaab4c58c649645a943e6ae10a57639ed4e29cab1f47b16b0475fabafd2ef3,
  0xf48b11cbe484994bd7c4c94a244315f23dc043169f159387d162d34b44045352a558e2525707d2bbe4a518a80a4a7b0fa4360258c557e25449ccd7cb4cb587d4,
  0xee3247d2e4912d50ef90d32d50e68c44504f77ea7286c74948bf26cf78ea262fd294554544c879f9253f492bd445c44519ee316431d14694a22bf12ad3528699,
  0x155294b10f54cbf5150bea79a63f4953de
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x2000000000000000000200000800400000002000000000000000000, 0x22000080017ff000008000000000000000000000) :=
  (br 123
   (br 133
    (chk 6 3 2 2 3 11 0x514f52931d0cb5095739116265a25ab252f07f475364b868a234f26d7e6391131e06c9a8626288ce50f37 (by decide +kernel))
    (br 151
     (chk 8 4 2 2 5 19 (p512 [
  0xf81a6ca709d2d59617d4f131475fa25d3151ae480a1a12b013f4a742b35f627251ae4cd3d65a2d49d4c46896b2d4d8b1d3d491f2969927db347d96a51cc682b7,
  0x347c9fb4910d9ccf65a12e50d8c5ca1c4b54a5ea8cb5bee6ecf0d6259a23e50d1dc894b490a85963d546c7085638fe3785ccdd2d508bd1cc79306cd275f63d54,
  0xbd8699214a5ec041d4915cad52d3250e4342fc04f93fa14aea82889f280c845dd524c5494f422280a94fd2f94d25c74d127b2b5a85cc74cd5e82ca56b9568d14,
  0x6693188a1afb23a80ac695a84c924e0be6f4f4ad8692d4762a88840a1e3eb51527d8d128d6a5e85aa6e9721ec66b04529efb57e022e4
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 17 (p512 [
  0x2ab933552334432c52e11283aacbf50840d224dc05215ad049ca0e3f5112730d286821edf62ad1313955a524ad4e62c907dd3d724d84497e4dcc6227acb63ab7,
  0xa7417c93154d2d282a90a964a724e59e7cc4c44d77a7a6c63bd6221fb2964d31012d2e33d3d1398a8a153119cd4ca4cac455315c96253d3111580afd9a6387da,
  0x938d13ee6f1126ef922289a6d9e53a7c0fa53b26be3f480a8d7257e26193414b4cf668fb13666c04f598a2a22c9b3342a53955d565f8a95c99a28c54ae4cb336,
  0xb3e2253c5c9274c7073744c5156a435155c880a273163863a0e6f5f8c724e5ca645c95ab596d4df2ab127809924c52712ebd8884ddf70116a96c8457c36cb686,
  0xd572827d97e0a75058f63a789baba27313365f973151424b851a1c7f13abf14e96b1c97988872fc6397ebe943414b62b5309b31e9e2fcb914d16173374b4ad5a,
  0x24f58089b44d53589016484b404755ccc44e9ea659faab84331d07296a628d9ea119213751d7e42a98c733cb92835d4856a32cc931c5e6bf2154c363a3d49744,
  0xbea1bee2337096bd69e404fd31c28ca94492e839d4549458394aa1a98fd67a2a5244debe67c04f526e3250120233bea4a6b1724dc8b12e9d28e02fb18112948d,
  0xb9a074f252989294b6a69ca56b98e9a22b51d262b515a9ca742b539af8db43889119abec27536c590e475467d83f55321406beb588757c9b53c22d4a48a8cb7a,
  0x242fd4550d1f28ea8d031a28e96a44cb94755b112ae5fa569b20216a
     ]) (by decide +kernel))
    )
   )
   (br 133
    (chk 9 5 3 2 5 15 (p512 [
  0x1df2996687513666a32c740c4e9428c96a5ca06f32b51120666866dcd03338b53360256af44bd590aecd2e5f288a0633479296029143853d723e59b394762b37,
  0xd854d3c92bd4c7818b51f3352e36516a5eb032f04b4b86f8195c809622b2bf31de646459c057a31cbf649b42e65ca84bd809931d2326597eae88cafdea0aebf3,
  0x4b8b9284bd5fa9c9ea7254dea8ac944b8756598e7ca663255d1d0977c8a92fe1a991552964298921204a14c61ab52427faaf2596b349696a48a5eb9867293734,
  0xbe44bae47cc365e2635d53d219f86397e92bccada622a5357aca44357e99648b31d4bf252c90da81a2c31c6d439015ea9ab52ea5cc9497ac72d8de3fc87598b3,
  0x490a9515688ff4c88fb449fa9e53de62cd5b1906f2ac972c5ea88b255253cc94b4222bf4b8eeb91191b4ea25d0eff5ac0c7c87cca5251f245cc69e284a29024c,
  0x2ff0ffb993f0b50fa2259cbc4f4557e2acbf1a24ccb4ac97f194a8ab1575597f632037390a6c5a8ff4c8b59f8671ff1111f7f9ea913ce5a4c5258ca1cab9fe22,
  0x2dcb5aae9f91da9a5c5b0f34b8a6a332f54d077a9578ed8c5365e2f632116489d4bd969390bfa6a3b014553
    ]) (by decide +kernel))
    (br 102
     (br 148
      (chk 8 6 3 3 4 20 (p512 [
  0x78a75c94a3cc06aa5065af90cb3088980859a2ca750c53a6c7a8a71e46124602855f88522caf97efd24a3d5170312313648b32fcc922a8092165a2d2e3e65ab7,
  0x455e4acf809ea2cd414f449d7f013d65e12f80b252d464f563c0c93858ace5f130a16999e79c549096b7985cbcda68aaa61846733c97973012b63218e45afc6,
  0xa11e4b967c643692a29c752453264a3a2fd1d519412fc09b6b6ae63d353f29f9354ef6c9475660a32ce330167864acca325449d9269a84a979bf44f5e61665fd,
  0x612be5e95acf12f4c46d3295a29c8b5c859abaa9d0512505251a6afa8263a9d42bf2aa2fc8fa1cc71666997e92d55e6c92f2a0b022ccbf25cd32be
      ]) (by decide +kernel))
      (br 142
       (chk 8 3 2 2 4 16 (p512 [
  0xfa622d731084791673faeae49395d2d4b99ba8289262c9808c0c04c99e8aeafcc91428099258ad54119e9990893c053d16e4bcbf324b7aaabf573029caf54f0d,
  0x41ab96e4bd964fe068b09b5a942b35c8894bcc71031ad6ec198d92143735252706931c7fd057e7da8c5c93ed330290acd4f010b3254a12bb4924a27f59ae9a49,
  0x7da6e509963eccb4dc33c3a5a97aa14f6928919e2dd129b242ad48893afccb28293ad4fb0355a9f73705fbcd6a5e88119ebd7d9969713658946b70fb67867cdd,
  0x1023696625c9f2cc5b8de7d9669ba4ac4f227c8b332aead493b12fb15dab97b370b77d93765702162b5294a127c5a9b4f3494489f8e6bf2c45553d0e3595f9e4,
  0xbca42644b58a962b932430a423ee9252463588679f6bf2ba67ad41f63f2ab5d5f879c9d374bd6b49
       ]) (by decide +kernel))
       (br 144
        (chk 8 4 2 2 5 18 (p512 [
  0xfd34bf7f8f93fe823e5571fa69a271f9aa9c31c97439ea7e93298a9a4e8b33f54d3d5e63d5fe17d8c96a649e6a6cbcd33fe02b1113a08c99a8b9464f5405ff3d,
  0x3513ad850b3d410fd434a167ad4c916ac71fecb8fa6465a4a1167f9f34d0fb2f8099e9d1134059e16556eb298c34f53e4173558090186a8c43ace5e5f4526028,
  0x599a65ba6ccb193458fcbc52b2a2cde6899f34115d285317ea327acd45555d8096a7e8f98fa4a14254c655d34d2d9791922d259a957a0bfc7ea1a50834bf4abc,
  0x4955514245bf52d23e678a1b3d1f36be465b264da061045bb253930665be5195a8b31f35d1722ccca3b880bcd5a4c52250ad59e5342fad75b14cb3157
        ]) (by decide +kernel))
        (br 127
         (chk 8 3 2 2 4 13 (p512 [
  0x349602910f5488794fd5549432d124895a535725251f2e54efb24e5a90ed3808952b6b1abe898c815d2e5264e2cd4e2d4bd5258f015089ed6d152925ecfd6339,
  0x92a1d042953fa0cbe2a515415e64a1f651d2469ae67b0109f7e8d32f52f2d5192321e5818a809c64d32e67e8780ac495ae25c541aa955569ea3ec7dcf55f554d,
  0xa14acf5171102ad2fe32e564fc7e82f92567a8a4a574d5099115f4aa868ac08b1a
         ]) (by decide +kernel))
         (br 154
          (chk 7 3 2 2 4 12 (p512 [
  0x9bee3e1e52d10d5c9365689997aa7418abe4454cf0cf4ba7e1a13f1f454ad7cc64799ea7e9f21e70d3f5a6504a72658ec9262a48ad132c919e9f192f3869eb3d,
  0x4ad552924caaa4561af31375566286844e8296ad45
          ]) (by decide +kernel))
          (br 151
           (chk 9 5 3 3 5 18 (p512 [
  0x22d45bd7c994c66e5065a2dc7996ebf0cb2fcb34b8a3234735bc64a0cb45f8b32fccb8ca5b2719e19d3619e59c04f936cdc59a9d3e2ea369fb1940c9cbe5a715,
  0xdcf59b901203314e47e897535665bcf5924e4324830127a80cc572534f523f0d26447f3286a7a5493d4fbf49ea9b398cac47c996083014c57e202959047ca663,
  0x31504a09a68cc363e4fc670e64bafcb717e535125ca8c13e893264eb3808466e6599724f9f70156cb190e39a264061b1f50a9c9fa922cdf6196fb4293e1f6b32,
  0xfba4aaa4de72912e6028f9522a5410fb1ce924a97301262998c8914c45254f798fba6c049964cf4525573f565988a493f192924cc3498bd67a226464d37e9eb,
  0x90d3d5933915707dcadfb1f98885325552e4112a33ece653eee3eca32e5fa2e6734d0faf58085aa827dc7cf513f27e8228cfba69eb0150864c04cf4ec645049f,
  0x964c341f30da0cb449d1a568e61367d2b465a24b95a92b504fb508369465696efb31e9a7a94112e9f8979b8737d9411cd6b3ed430119780af3318683ee3ef989,
  0x958d551f31f09da287d3d522c08a69fb4117e9f449b127d922dc975cc045a99e5f993131e650839d553726ebecc444d0602282b534e3e2e53127c57513a0c7c9,
  0xb
           ]) (by decide +kernel))
           (chk 8 5 3 3 5 12 (p512 [
  0x6d04989f63ee5a4acfb4b56f538f8f354d372eab927252438cb53f47d3979939a9d045f97227cb78689cbcc9ba7f4d54c7980a047997e3eca0a5ab7a9a462af9,
  0xcc2e5e74523286aaa524f54353f5bd4c67aa6ba8c733d5554c30aaac09f66398d344fdf62caf354e824fcd3a6ce6023f5131fa89b3cf31f68cc0444e9a25de69,
  0x5998f3980881e856d206929fab147c6864eab95758a3eb326ebf9e8ab90e5f88915ad32fd2e6397731e73018ad043f5135966224e95cc53f6049ca1a96d96a63,
  0xa2947374fca7a4b3d2921253d2b250992892e60289cc426efb1668b31e03390877dc544b95d47c7ea8a5c8bf2e51f64cc4d0af2aca3f2513e9390e284b14b89b,
  0x179
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 127
      (chk 9 4 2 2 5 20 (p512 [
  0xfb44b28da2fe2a58858cf489b3c9ea2b872d936b517e4767a2833d5262a58a2e222931125a69cf51929aae9a22cdeb1f1ea2ce3eb127a2658b698fd96b164303,
  0xb54967b219f84e96a56c048c95b1547c4463e7ccbc49e028889743cf49ea82504fb57e22b12222235b8f96280c8672d31155a8b524e9ebcd414acf58c93d53c5,
  0x3151fa08733d4f90a153663014ca5e4217cc721c771414762a62a4e9a83b49706b11f6a78872f919be8ea4064b3d2327ca02950c54767a8a9e72f1414b8c5548,
  0x153115a9c9d25809e687588b51f6bd21c8fa5a2862b1912e438bd21e227aae4f9979413143b95a8894d5053d19667308b11625f9858e4bd0f5d23e7ca22a910e,
  0x8c54c5406eb4f5f9192822a6af112ae264b998a4b019e94f24e988b59e8b92d54701222629e62d602914395d1fb19504f94052a1418ccc42156a4ba2b011f711,
  0x1c38772aea7a5cfe33d012b68a2d4b953c9731e3226292d7c8ea5b7506fada0256cc59aa5a2bb0192d5cb2949556ea28b01ab9010f35dadc9c4b5fa928f23e49,
  0x50d34a0c9d4549603190a98ecb428e0279a448c8b5285414b65e89ce62a2d4abc84a325a8c83c9471980a565b11c1eb1980a5648a5e3ec73eca79ea568abc7d0,
  0x2831d495e6b52924752e9284bd3632aec84978bd274f5284b51425add4a6c849b8cce6023cd3940479a02a3678f31428b4965a6454544d2f23ab53cc97a4e12e,
  0xc662a3cc412e507232a92667a23268d044c9e73d58879d965a3cc9f1e73d2ae5b8cb4f70f2d8fad4798aed25793e4aed044ba4f190de49d4f2157e978874bd66,
  0xf32849596e5999f191723e4b94654e264ee4651f5084fadcbd468c523a4f9e6bf284b74ba8c599e6b2a32196d12824f
      ]) (by decide +kernel))
      (br 105
       (br 83
        (chk 9 4 2 2 4 18 (p512 [
  0xa3e4cf13e0e5bc9eb24679273d67a8ace47c9e69186833df2b93d47c9e69ea1b27808325fb29129989eb3d454187a498b3f13e6293b3c5d4c59fabe3baae2287,
  0xf4258da5aa34258f9174e6915285f98e8eb3ca51b40a9aac7519679ea839d52509e54a22f94dc845a8b98a89ea7ea288528c9123298929a2e5e92b97e8a1325e,
  0x3a9571d252b14dc4424602888cf2be979ce9e23f2f20f359891f14f4ba7e7ccbcafaadea4f4cf1114049167a0e31cbf4452e7519e25e024050733e52a18e91f4,
  0x152b68fa4e0e77749e5216c6b2febe0e32f16ad2b26389f2730e32711d398bf3f4e291142a56795f14a7aafcb14f8b15585c8b92d4d72f1575c96abf03597ecf,
  0x5413e68b2f19e5267a8f8b525233d467c92b751eb3d808a0d3c7acbe3339202465414c53549c508eb2f14697be5722e4978f9799c54d528b9172f994852a863b,
  0xd41d6a142f333c757e92b2adea4053d868c93d5531d1f2a091f3d45c97e7a9cc58839ae53d3d662a0d3c5c9629b2531d7e93116298cf56547d6a0a158973291d,
  0xed04325fa8ccd40e693ae49b043013157e49ccf51be47a962558f92871a3e4f5838cf13d47de6af92a7315779a6c5756f505e74f7e8f954ca4a7a0e314e25e46,
  0x17d12e39a86621d67afd2a45a93186a327
        ]) (by decide +kernel))
        (br 144
         (chk 7 4 2 2 5 12 (p512 [
  0x714292a95e609b80c7529284a94659e0a4b14f5948da2c63e67bf65e2e5353ccf529f2f7ca64a7a3a0a1adb3d1f86861e3acf47e22575f20e6cf13d67c0e02b5,
  0x2b7014bc889f27993d4a63b411f29a9eb25097809362034f1d4a19491d26b3101b7ea029
         ]) (by decide +kernel))
         (br 67
          (chk 8 3 2 2 5 12 (p512 [
  0xc9ea56c5ad4ccfbaa8df30117a968b926c9d4dc9baeecf98893a2a8092731e9236b3c2e602ab0cf98cf56a49cf52e42e662939eb0124e7a9d43693d97b24fb11,
  0x7331314f5799925f4c51d4989eaf39e8b9315230d13d5ca924d892bd4b14fc20ae69a3d4a0a4a910995c9eafd10a4ece65249cf51225aae44db06284b579afc5,
  0x3cc79ac4911e63ccc926507948a4932f332632b9081a852594a0ef514f4feee9383e97ab94e62a0f3a0ca4cf14f4c8c53eae5fa24aaab3e0ef918a8a87c9
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 24 (p512 [
  0x22229b99c1cd9e8a9931d1425c8c74561a33df67ccc42e62a48aca15e7b275a929039a5d295c992a085c89b799937b4b632fd024653317ea4e49e2a7abe5332f,
  0x1cc93e662588b13e44c5195c98a5e49d889314761a7cddc3153986c9c259f2989313e69f370ce9b7d9453f4bf26e63a6d150a14452e33929455f2b922a88c9e8,
  0xb555c447aa4a13731a086755c9749d418c93733d2728c49c975f936793d4afb24a94e63a2f44d94ab53ec1dcfb5f946cf8885f96b014544db3df29f22a454fd3,
  0xa849d26d9e4fc3d60327141bb8de55d3f63c6fba9375fbcccf519310a94ad729ca4ecf1fa83ca45590b014abe49390a9b9f60f37726e7a518971dc57d3693946,
  0xe63a6d2928a929469ea442e6622d5398ec3479848ac4a38ebf557411398e855d372acb533d7331505fa27ac9465257acd43d58e4b8973166e49c244f312f155c,
  0x1d22750ae4b5152955667a853233cc7575394555792ca4514ad2d602075a2a44b54543ba3a98c35720be368fa77172474fe5fcdd3628a912d5159387f25ca10e,
  0x569129ef527e9ea629b903151374c9f6494853ee8a3cd6a19f0719cc78aa6e029c8c52553d64c744fccf0cf5ca4f014b9013f47eac498962951397a97225c6d4,
  0xfd4951f0ce3b92eb949c2758e3d48e1633749df64064b3122a8699e9e89bbec990994f59e55946b52ae4ba8a5a89fa84972653d3f4a36787eb2d371c4ad285
          ]) (by decide +kernel))
         )
        )
       )
       (br 99
        (br 77
         (chk 7 3 2 2 4 11 (p512 [
  0xf256cf2d95d40d7f1320e2fd2f25f378090d9c90d4ac914b4bf89c544dd418099e4a501689019289799efd2030d4c92f283035a8fd33d015395325b2f44e2b1d,
  0xca1a91242265115056665c0447df280ce44dcfd405561eca5818466529aaad21928912154ef511fa999e33d2247c872dccf2786792cfe10f1f25a649873e6532,
  0x55bf4889932933c484bf7
         ]) (by decide +kernel))
         (br 67
          (chk 8 5 3 3 5 16 (p512 [
  0xa97f0133c80b16565accf2782169f198a87c96250c5529a0bcc3e57e67a3e6291f3d6223ce2a3d6061255e93b2724af580855c7c93c0493a2642c5445ade1a91,
  0xae267508b5999632d135a99c9392f7a84ba072f4463e5051313d251eb5f262899eb2f1257aade52c90fd4b4bf89a027a8f912f4e5ea93c045fa5ac53295512a5,
  0x129156f51eb110fd3e6329ba22284bf9785f966992244ec9cf5050d05fa90ca450c448693af952c047ca4a9691654cb54b454c
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 15 (p512 [
  0x6bd62619eafaac4059689ad417ea39799e33d5f55a2c45543038892744ca0a0665af43e56a968a590992990a580a5a64a42f32028ad7c809128a98a65ade1a91,
  0x2d7a9412fe0267aae0e0e2bc94a475279bc052d8a897d555f4951f25e4be829ca6e20e52d053725c05158182dd561c5217988fc86734132464a3e4a52141d1f9,
  0xf93451d29410af91f2a579a73194b62a5ac1a56e40e5ec98fc4cc09461f3535584755697c9c5ece6824e45a92d2717a5fa8c5e86b224a12f4f58eaae6e12c325,
  0x65b2930654e8296c563aa525a2fd214b4d19487ed05211928c941464757cca47eb3cfa2a47c99f192c4c5252bf1ea3d65267cac68a5254c747ab254a0b52fde6,
  0xb96cbca9a4f1f7a853e6efd0bfaa8859bad44b87921503324972116b4119e57ccf29e93a854180893a9eab83828496a0c84c949e1b5b14f49eaa7a9fa54e8228,
  0x625f414dcaac3497a744a881ca65e8fb2467cac8091940d01556524952d8abce4e29d2b40494d7c9490129f2925a6a53d0193bcc4ba52ae8852532125a4e5488,
  0x930149e6e4bc89494f92cca729e93ca6324bd5349e3e7d0ab33e022ae5633d2940494c55e6404aaca53525655519455e62fd472f12e95a02cf192808a397d4c9,
  0x1550ab255fb01325292527ca0f2d0c616658cbe4e202f328c968b050c64c92adfa9c87ec665262a9c68a4f1f2024a52732501aa84b0f33e52f259
          ]) (by decide +kernel))
         )
        )
        (br 129
         (chk 9 3 2 2 7 18 (p512 [
  0x58c89f94b27085939e639a9e9719e264be932a54b8993bad57e4fd3713e3d6032f1eb29252678b9434f51eb299c91f4faa44fad4bba26454cf549625ac756ea3,
  0x8e90eee55d272866a0d65fa5c105728742b3c938abae443a949b8093a4762ab38881e6827dc04b11f715101c3a6c8a90e88c4d6eb529e1a3119396a4850e21ca,
  0xaa9279bc049ac64a2901535078ea27215f941097a3b419e927529074d8b943c044d5731927a5151d44eaea0c8566454224a58091d8acbc4beae25f015946d172,
  0x3ee52429568c845c4cd14756e4f494a7a8ebed41598fb3445ba8296c762b11080cbd2e5953d4365a4d6322831524e25e9741d27a089397a25ed225df64dcbd25,
  0x4652923a55a33212330d23ea0a2a3d49fbcccf948649eb291eb219787e92e67ca5158eacc5ca3a067a2ae5137d8b33ed16252952c48ec95ea3ed1d86adc3ed2e,
  0xfb
         ]) (by decide +kernel))
         (br 78
          (chk 7 3 1 1 3 11 (p512 [
  0xe991561a2ab33d96030cbd23275f85f9f489bed6ea31966787d32cb35283f9163bafcb31665ba862622679c55364b8f32acb732ca12daa522b131378aa6e3ab5,
  0x3d48744cf30c552a3afb344679669b0c521d9
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 16 (p512 [
  0x57012b680d8e6e5749799f79c3a8c2fcb9bec79202ab44cb148889a5e39c5536b58e87d9ea53cac4c572a49ea53c744bdf6a9a62a087da8253eef738ea8e52b7,
  0xbf89be4ad9317ad8ca9915302f597a83010bf689164bcf922cfb5ca269f518f91cd2f1f65551664947135a85921497c54f52c4989427da2a809569f89733c509,
  0xcb1728994e28d2165aac5c992809019097e4562626e83c5536b38ead488a5e4bd4d4f93d4bdea3ec7a942c9438a722cb1156f94bd2205f5b54ccf2629f99f2f0,
  0x2fc5c97e8727a29d9e33d074f89b2ad23554ac4f4cec98988924f2f54c79a5f1526e519e69095526efb28e024de2a14d97a6afb28d1553b3c405214552e54946,
  0xe404a115d3f11529372fccb19e49de65593565867a2b3153c659564188ae45f99619e54c45213e662a5488b329ccb1f21378a93eb397cc53633c7d94645a9cab,
  0x6a2b4f798cf2ac33e4e418890129ef3202519e6bf20267a9a2869e90a62b30acc9e028fa2a999784d64ef32564f9e624f014859e2628b59cbc22d66325562e59,
  0x3e5f3cccf29e17b0148522751275f9963cd4af926a79a852e1429782665e7cd54f33ed222c6b5cbccf809273ed418eafd4e2be67b2d0ea319e29b3d28c3467a8,
  0x89a42f35c93616635a26b926df6a0992a715b4a682538fb1f6672e47aa2c977982e5e688bed9e8713e534f51bd359790149e6e1a353658ce678f5224af8995f9,
  0x2e4913ecbd1f6558d1315222228b3154a97068bccfb5cc6467835a5e22a08838cf53588cf4a8971568c98acf90b2c3389b192679e68b26efb3f879ae52eb30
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
private theorem sub_8 : ClosedState 218 (0x2000000000000000000200000800600000000000000000000000000, 0x22000080017ff000000002000000000000000000) :=
  (br 83
   (br 143
    (chk 7 4 2 2 3 14 (p512 [
  0xeca4535ea93bccea21acf54c809fb290f5bba4ef3509013ce4aab12f3ceee61d934da4a1fa88cbccf898c522639a85257a9533ce4e2628cabea5bf4abc359a9f,
  0x124b530964851149d5a80c3440662869ea16b87c99152e46095e86972448c1aebd4ea404a6bd5425064e92bccafaa6405e640495d7d9b54c244c157d1180a267,
  0x12b139899d489a8488bf456abe2e491136a357e230
    ]) (by decide +kernel))
    (br 136
     (chk 9 5 3 3 5 14 (p512 [
  0x97e9b0fe87428cf1eb2109691afc7a8fe87398911f6b121d5226d2f14b1d8a92f2fca5284f98b852922cf404809f2b798a404b655a1c8e89186ac452c564e9f,
  0xac52e0294c9e2e0b380d2cb14fd3d2fa1eb012c5132265882329cbd7c98a56a594b93c5c17250cc527809f31555a1c296cf406ee57d874050e55e7a19e55c4c6,
  0xa2aaaa14e65227f2b8a9290c12ce267a9d67a027dae5f134ad3113f4ad73012029593b270e61b4fd9fa4e49d3a91678a326c892724f2a6af21a4bd3da99f3314,
  0x8753e4ee2d92c9ca8b230eb1d4db3c3f50d24eafd6d9e948fe2444492262a531309e8aa1a9b5881d4ee9b9e9173995b33d2345e42ab2567d8c10c9a29fa751fa,
  0xabc39cc42c60294c9c7ea2ac995e939f29ea944e90a12c93a5c3e92e93a25722031d1fa9f8671ad0a54c4c7cc9d222e4489d4e625686a854a214970ea90a267c,
  0x6a541101bbaae56
     ]) (by decide +kernel))
     (br 87
      (chk 7 4 2 2 3 15 (p512 [
  0xf90a73073528ec9b9487ac344de4c258a2754967a1faa13e4494f9518e63b26d0d8abcc14a5f8af490d87ea987ca8b4f49c963e4b622a7c8f53e6ef4f49de687,
  0xe8fd3f8c54052a3f4f94895b2912e59880d3dfb3d11a3e5469e89758c544e6024067b0d1fa49d1d535214947ec8ca7ce43e69eaba569b1463b809013e43fa8c3,
  0x484b148d3924258a04cb9467
      ]) (by decide +kernel))
      (br 67
       (chk 8 4 2 1 5 16 (p512 [
  0xd7a8fd22af9244948022788acbdf28699ea127af5529270fd1e6f52eca602851026494d4e5f21d4f92627ca848690b3d0c9938ff0119a32602938a17cca69317,
  0x58fd1f279a032725ea99fd3ef526233475978c512795a7279923357c92926a66be5fa3e4fd282948fd4566a44ee65d1f233d728150895a045d12279ca44c5833,
  0xb92b2cd80813d3f95aab2f3cc296528999a809154042cd4b29cba0f497ea84262fd2a47e9127cca69e49c285fa7cca498a533d9787f13c4e9232921af32a7275,
  0x93bcc66a4ea98f3379030104f6096a39aac25b06555493265e5585d234c95c965488f3949153154a5545cbccc9244679357c8a979d261a4a4cf3cc838ba40992,
  0x48891a9896c193ef909e
       ]) (by decide +kernel))
       (br 66
        (chk 8 6 3 3 5 14 (p512 [
  0x1bccab336020eb013057d3367af51e633672548cd1029b3cc66c9ca4c8e024bc44e93392929d7c90d21b3d3f491a3a7cc05ea3f489937153d453e467cc06329f,
  0x686f25295d7df2ab1315052bab93a598b93e4cd19b493783f6aeb2ae49140825956b93348e91d3e5360dacf66d2647010e6558a141cab44e523e4304d64d9399,
  0xa11431d988c14f57d4d5199cc3440a6a16eae5089ac4cfd43539b293525e60bcc3059e529e72b4e6520cf79ae58a44c3e94aa18abe43994a8e93689850c64c18,
  0x11907125ae44552998a33491728ca849e8b90e2
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 16 (p512 [
  0xcd1397e4c8ea7280aba2e4c1405e65344dc8c4ad4d1d559d44064679c9446a72cd9e9132463cd874e4e64dc052f1825492f6690192cf49e9534760289c9d3ef5,
  0x294860d3c949ccea31480a53314d5421d52f4dbf4468e70d79848a9a8ec04c915a4c5454e6029a850ae4f994c8427c4d5620345524a9247210f3be8f34a4de3,
  0x3b8b13f880a44a539c348ebf444d6a609522c4ff154fa845c9122cd322fd02405392b480a7256a64a59495260846d14c15345f4f998a5693d24629833908d4ae,
  0xaf3398f993ca44069e938a5928bf2c491b347ca3aa5a4c562e0b17ea267f2746492990a26254f967a441fe271555893a44c523a1cd2312b1d66c046296a56d01,
  0x61a252fd3e52145413239d5c96a48c12347ea469eb90814b9222e50d52c747d8b980c9de61f48d13246ae491a4483ae6294cd1235c8fd5292e9e4d4fb4bc5ca3,
  0xb19494a9a9a33539ad8a9a2ecd808aab34971e73548e524a54662be44694f22b1349e56245279c85c9741f68d2eca45ca4f230ea919331d2060212e66c049ace,
  0x90cf869fa4f9d467b34518427ead6405219e8fd1370140a6b1711d4d8b9c99012e4ea93bcc8e8cf989272623aa6e032306f6693d938cd2e5fa8eca47ea4e8999,
  0x24e4fc04a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 139
    (br 136
     (chk 8 4 2 1 3 17 (p512 [
  0x9e4e7a35250cc4fd94a94a987f52e7aaba0227cad4a4aa94b2fe6eabc04d1b1eaba6f3da2abc9c8bf2af494c553a2854d5da5d25312576b8a8a4d74ad4c65327,
  0x24fd27b0118254cc5732910d5f4b99895730631b3dfe173311534e5fe9b93d5cd149e9370d3f6022ac57d571d4a1a2ae65291131b8a563fc8a9523f32c3fd31a,
  0x3d1f6ada28632ac5fa5ea13e662b915a4e6029e935149a9aae6794955d5356cf41ac7fa9c05fe30695a4651d7d5333d2f2aaa9cf450d5e629b02e99efb509565,
  0x9ca7b155549ec044f5494c6de524bfcbd4c33d319ed5c4e55355cc9a4aaa4f60226f0118b
     ]) (by decide +kernel))
     (br 148
      (chk 8 4 2 2 5 17 (p512 [
  0xb7ca94c5abea5880d2d574741dc9f060691738dcda569728d972027ea4e5acc941f2eab1927ca4e80a1cd627523132274a6404e6fd1425ca02f917258c54feaf,
  0xfc8c509722e4cd17266a850e334c128aa132d2e24450ae450a1ccd0cd9e98aa499648542977eb2450cd4658b18e8cb215725b462913494ad42274c55bc7f2452,
  0x8e9fa7f1fb835e9bc33e027c851a4301454fd4b96f1fabd2b4f34e57227b013e41af2e67a8c496027eaad223e467d3c7c9013ce9eb9101a9cc5364e480e0d6fa,
  0x93a7acf1fc7e9454f525485625594b17b3d30d5c404b33f59ec187eb3d830fd5c91285a48b12569c866a6cb349e028a9facf2029ca2a
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0x56b75476725ac64e043251d66a728add49b949506bec9e0c1c57ace85faba9ec9cf45acafaaf7529383808bee052d53c80d5cc99ec34605972eb4d66be6636f,
  0x3fdcd8ba7dd48aa0222b2d48e9f4b21a454215933722a64ad32748e0260ac682454ad202a09fe96ae34f29257973a7a4e20264d3e1b3d17d5cd8f809920fe55c,
  0x3dabe0c3ce929b9252aea7b2769524a6aaa2e9494f4cd648cd5ccb9a7cde029a89292a49f07011fa5489baccfb29e9be5d553f60260cf42033d25b49a9abe4b4,
  0x9492f4d73752ca5a5e7d8b9a2480a7498a3a372953652d2f294e609b1b90ebf20298a5c8eabcd715af85a64b412e257d695fd07a4a83312625542fcc602515fb,
  0xe5d3d5e93dabc345157e90be6627f09e997014548aa02b91154960279a7aaf05deaa62cf6427cbfc8a90d9ea4a13da2c0444c36d327a59154dd4b978578974d,
  0xe69f392b44dd3d8095ab92951d13d5e942609f22e7012b572528f94b45d294ff5785d8ee5e2a4f5370bea8ca6c84bfa7aa7492d69ed5c456ea9791533e5a1758,
  0x2e5f90b1d29aa0b025eae66e52c58a42a5d245eae47fa9eaf9c842a46ff2bc4c97357aaf5523afb12d64a8afd2730d1922cd575160232501869018eae67a09b3,
  0xf9988a33350d4c4b917a28b4d2e693b0353ba9812d6a9d24b95ce97012aa2b85eace9217aa32d52d2e61b3d9c89f09b2d4c52b4cb92ea1a4c04f990b3c928851,
  0x4ea2b3d09726ccd9589592ba5aea86a474949493972428ff49d2b1dcfba4927b8cf448e9e8ecde02323815d557169abcf4a68bac06924f6af0d4b45e59a5aa6e,
  0x1e65f9414e58a3cd714ebe4b10c56487fc85fa
      ]) (by decide +kernel))
     )
    )
    (br 146
     (chk 9 3 2 2 4 19 (p512 [
  0x2d37919453363ab380cf4514c180a2623acf45523af87ad2e7e15f5f33e3e5a5452261fe8aab19a2868a9e8c17cb3d15838f9574c1136af8cd516d67cb3eaf29,
  0x68bf1f345335220bb374ac7ca8b3f1f24cab266cc53a908ff48e72f5141abb06908a699337799314b43266ef354dea86c7c909274750332cff1535a54183a4e5,
  0x2357c04ac9e63fcaf80931868bf33d59af94b44e7e305413fc67d4c54dfe3fd5f0113f0d9389fb3583838a2c8d6b9bc549b93e4de467f851c8cff1277fa46896,
  0xe6ecd9185fa444dd9a599564d9452547995691a84f35919ac91374ad31ac959335929d142998e8a6e0cc19ac7f2ba3e7063fcfe3fcd6c91457ca9a4b0cd9b98f,
  0x6ff4889f5c4a9ce4f398be52305ec9c28a9fa72cf1ff22ffa98598733057e41d4b4dcc4519feabb369a3ccff24e7f99a4fde74519a7fce68241cc1bfd3709b53,
  0x90cd626485fe285532a
     ]) (by decide +kernel))
     (br 143
      (chk 9 4 2 1 4 16 (p512 [
  0xa3f48933d6aa0896ddc9b65d532227fd047f89624266bfdea7da82994b87da5ccf1f6c3a7c4c92c4ba1a7a8972659e3ecb5435113d53e9b9b8ff136b55058f2f,
  0xcc40515579271dd466303398d46cf15a4c5136395393aac5189b5893a67867962a12b4ab93a7e2223280a4f57798af0b949cbecf19e5ca4ef39bad44d966485e,
  0x7f8ff5194d4acc527808fd0cf3cdfb2944c8099aff1fe26aff4a5fa3fdeb211ff15ae8939977fc54914a6829929a3267a96a6a639312e252e2b4180857b36598,
  0x26e6e89a4e9f1121423a9f6ff434ab888de2a651aad393ec225396698aba89ca2b5b0e29ba8b3f556b24c592f34a454e2a9c92766939a5bfe03410a1948a3252,
  0x49d370e64dc73232988a594bceee93aa652d5327aa5c45fe9729aaf90125d273fde6a32260f6a9a5b4b7f93127f110ceff3cd2e4c480bce6e9b2225355356dfe,
  0x113
      ]) (by decide +kernel))
      (br 148
       (chk 9 5 2 2 4 19 (p512 [
  0xca629ca3a56c553259549325f7412624c51d33c3fa3a67e1d2e4c4753343ce628e992a14c8a14c4f3a083f9f6f3245555adf21f24ea1dea4c421e637744e232f,
  0x278ea85e6fb14553d313fab618e64c047cc56be05e9969766c0539918ab2e4ad26315798fd193012c47ea0258d7c9c9013f58a3f5632311d4e6023f562f30de8,
  0x62956c9202ad1faf318f15a7c8c524a14e6022629b2e6d65289b16626e3ac72febe4d44ba849a90150cc67e4fd2724e4bade31d279fa1493cb453e6253c57939,
  0xbb9014d8f952e7e27301464f99387ec74cd3e45a5fb31ae8acce44f6ae6298e3d66250bf69e18b2733498a7efd40e2af3101938fd9883f662908c59fc0480897,
  0xd5bbb913678f5272af44ebe4e515939273f49ca02f9ae82de6b314ea7cc05134549eabe3fbd69e4d498bf4ad47498a275d20289a2a529f34f19e2bc9d42ab14b,
  0x80a728abe4fd14266d64959227ecd4a510715735aab6f65
       ]) (by decide +kernel))
       (br 158
        (chk 9 5 2 2 5 20 (p512 [
  0xdd364ba1c7ed34f3222c5648fd10e7fc447ea5a88b268216a3270662c44cd2f460cbdd5867c44bdbba5c8ca1a899fe5e99688d5c64c9e626043f53331445eb2f,
  0x77679554c5fe1fecf4c4ce9bad6af1124e5ca5a1999a0a97f99e97273372ea19f1d9b8cf4deaeb5889492f44b9693f562fb22249d621e687c999ab58c8854c84,
  0x39314908b554d564cc04f5648994ad370f25c96a4cacc5ecc62b1d2ee51a8aada824389cdbc2aa7dab7778eb3cf59b859ddd233fd5d0ff4ba6efb9f8ab3fc559,
  0x3cd6a7d8cb067bfeaa79c84c97e9217acd43e8b548d624e99e2e50d26e67923aaa0e26d66b5059da5075ad0467891a4bec59a660255d211575cc0480bd6622ad,
  0xa4ca6ecda79872a6bec1e624c5559395714966a4696d3c0d6ae5ccc456b432779899296ca9e691a62b12a62af274c5963ee922cd5f017fd045895798a2649d31,
  0x22ab0752602405ea54d4d524c94c490bd4b5a429192198a2aae967014c98729f07246bbd4d572aa48d6248592fd5abfc262ff4ba6e93a1a7ebecae83aa6f0d29,
  0x624c475334f54dcaddde4299a78af28c9f06ac3cdcb4d5461e4eb324e3061a599272b4c9c3af31924eaace466aeea2c84809921970193cc56b2312248d6248d9,
  0x3166e55e624e56b4f49c405ea4c59a3f4c1292b49725656932cb9aac04809ea79cc4ad8add954d55c84c798a078cd4fb24566024b585576
        ]) (by decide +kernel))
        (br 138
         (chk 9 3 2 2 5 20 (p512 [
  0x444665a5c80a6a21e22ab958959fe33d62518ab3fd2f5ac450d9c9870f3979fd6f0c5a297e559665192f65a5c2fccd80a1b2715f889399792f2fcb665cdd3f31,
  0x67c05370730697cdca7830a857265a5ca98e98126f1d46460b265d702b2c053218ea0a6c5ca2651c754f0872e682f30de7ea2699558f34bc88a5e79a6c7d9014,
  0x771f2c78692f32297ad466bec9795e5cd3d1d9bce44d8b552cbf2fb4135a9fd4dfe2852d1354bd4163a4ea31f63f4bf11a5c2f52dbba6de628c2d4f3a4a844e8,
  0x95a3b2f0f31e74180aa69aa5e8889fbec1fdf34f4ad190ff29a43af262d06024be57774b835d7c28cfa28c526db3f5ae9697bfc1d543134758e0c18995e6692f,
  0xe232b26a8e97e4d480d351d23a4cd7f0650453d9aae8cf5a88ed05330191893933412d5565c5011275cc46973716aa0866d3c505fe93c65e688830632a131511,
  0x688ec064f495a9f711052d2c2964ef37ca232d09731e025aa6a44d4f5153f15e54c4fdad9e9aab72715628b4f2659e977c95d334ac8cf7dd1467cfe3a293273e,
  0x518e15ccf93ab654c51b0741066936cf1fe92a68bf335032bd2f2380a6a057a08c724e63d248caa74191c05355685716da4c8d5b8ecfc54cff93ab654d232025,
  0x3f56980a3b4f10347471a7ddc15e8ebf4a5a7b1c62ae25ad5b5648ea9f5380835997a9ad76f29383183a485adbe9e65ea6f9a0a1b2714549df33
         ]) (by decide +kernel))
         (br 183
          (chk 9 3 2 2 5 16 (p512 [
  0xbce47ea0e608fd4c8fd4b5394c696c5a0d6c9894f3fc9f9ff318087f89167cc4c5bb9013ce4e24e2052f011fca79a95254f80aca4c511a589722365c1b3e6efb,
  0xa4a9a9e5ad34b4d2479a2262cd44664f3f13ea796b370b56064ea793f5c66f39b584b59eb531496d5c40672a6a6b770f993aaf13ae83cd237ed6448dfb4b31e9,
  0x44de22ab91d44e5a4b6924de7247539989314655352539808566eeb4cdca6a3a649ff3921a62cb4a6aa6918ff4b4abddd23678ff54d234749c9fa7d62cc69e5,
  0xd3cff0b98892319eb924491a6e1a2e4c98e8c97fad43f5eac095d7f824942fd8e9f2999894d5d54b1e652e9b4129691ab2162a5a5d375669a9909fa99e6b59cc,
  0xd4c96a66c76ba1f27fc649bc741cd072bb378e9238cad44ddfa5d632999f8cd264b4c1c7e99a27ef348eb219aa78d73f370b92ccbf2b56b27a089f2acb2a3a7c,
  0x1371374c52daa935799353fe72f93270d26e49cff4c55d9aa5b11149475fa306a490a525fb1d4656a48cacc753217
          ]) (by decide +kernel))
          (br 63
           (chk 9 5 3 2 5 16 (p512 [
  0x9a969707fb1c97a695954df23fcb9a0d3c79a4648e9653e4217a09bfd31678f5adcfe0244488a4701098b3e2240646b909126e1b1d202af20229b014cbd66f39,
  0x565e8f35f91265c042d602ad4e83164279a8260d6c4dd3148435a5e3a285215c95d7fc0562990fa889f644d314843fcbd63a5af944463a7ebb93f7cd959e1aca,
  0x41079a5eb3370ab2494331156489725ec55497326bb1d5ae6e18e37a5cf95ae7f212622fc8528e3ab50a7d76467f8ab1e69fa5d3790b06023e47aa427cb14c91,
  0x4fe021494759e79cc4889e67f9119acfd8e1662254acf10104d9eb91e697c766efb079922fd3e6623f592182f53e642262f3594b90752269f3feaa79be51d679,
  0xaac9232e4ffa58889e6897e871564a29e74b48cc448d5baccde830113f4be421925cc04adaf2fd2427ebe66225d6d54cc11fa910e64bc842bdfb01a0b14609fa,
  0x2262c74dcc94e890c8c91a9b31247376087fc8c42888aac875c8bd57cdc39afa7ca469b848a4230be696297535b50a2e4873fc9f50cc56a2a69fc0d5d2e4ff2e,
  0xa4aaa4fcc51d21a44cff7c833d5d37216224749f988ff2e4526267fc45313f6cab526ea28c92c487368b92bdfa4291d3f50d4852
           ]) (by decide +kernel))
           (br 193
            (chk 8 3 2 2 4 13 (p512 [
  0x6ab9bd7e034113627d2e0cf98b1ebe29622297addde5e1ff01938f9141b2b1e57d4552e93014bc4b91d12f112228ed26022b50131c8893180a5c9fb2b3e6efb,
  0x429faa13e6ba4756b3180a647ea268387cc4d32868fd3043f66299b686a19a4dd5d452aec3903a2ad3371698ea632729693a6e4756d49e7f2319aa28fd558352,
  0x83a4e9baab230cf489425c9931d3fc5599f4598c047f8617e8ff3e5133587b0ee7c9aed619b3148489d9444cf340a5e7fbe59e24f6b1fb5d29a3f56b371fe8e8,
  0x89a7c730f34757e6b05f1dd72ab17e285192e5713cdf2888a356d94ac8cf91ab619f4510b1d9b93f1ff4527eadaba27f5da4c764e2ad2726c
            ]) (by decide +kernel))
            (br 203
             (chk 9 7 4 4 5 17 (p512 [
  0x69627c9311fe66a85f74d19a7e93119b0d5ac8c3f4b55894d4c54526293a56a2dd459e7d72a4c7451a3b21262484ff48e9a93898dd481c863a3fd239ca659f01,
  0x74474ffaeb3e57e974107d8df6b3fe9b3979879c74a315fa0d2d1154d5652d692d42f4dcb4d05399187dd2d393230d0a1c8bfc25cb99897e7f8b32aca35ac446,
  0x2d6f3222ad86ce45a8972ac9b888b91f7111370d98c76b6cf1453ed4993927224b198a82335219c8515755fcc4bace521bf828df731524a4897535494fd7ecfc,
  0x662628ff4869aa9be6724c497be44c6fa29296a334fa69fe4de46f329e90ab47d8fb19d5b112629f92d569e691a5f7f13683a232b1fe90a5a3fcfb889111bd7f,
  0xcf321c88afdf66b1f25a5fa89a725fd534e4673ce824314f7e94f16b48e630d3e5e64855a17f555f6bcad686ab55d888ab25c7dc44f34be5626efb3fd2d5545d,
  0x4c46081d6d4e47f9e60f998a26fd476821eed62c51355a643fe5e79bec91a269c9fe54d391572b19cf3a08f31cc871e6ff44ca0c1d323f
             ]) (by decide +kernel))
             (br 173
              (chk 9 3 2 2 5 17 (p512 [
  0x625cc59684bb3d019c852cb37fa1ca3af89abfd139f84fa1c46511979fe970ff4b98ec5406ee4e5019384050ecd4752723a20331b29963f65b4f17a93ab66efb,
  0xe532868a2ae4f925c192378d56d799fe91b349193766d64ab9574de8b9f2be919fe4acfd63a0eab9319fd2cc7945ac98e3fd734453fa5ce6034120259901b299,
  0x4856b1d8085764293c74c14e467931465fe19b374c6464c66afd58a645747325dfa60888bf4c1476da3f511a995f5364244e722a6c91d52125679a723cd3935b,
  0x92d1dca17e89f4e5f32162891bf453e6e9fc8443a6e296ff48e9a93ce4beacaa7ab2a983fd8f391f291c869a303237ecc425c85a78e626295d753f5ae421235d,
  0x8c44f386a473980ad47fa3290850dad571435d9a9559693126e7c8772f49d98a4296bcc98c75fa524ae8ab1e68e99c917e8fd89cc4c91f28ece4508ff2851335,
  0x22e47ea463a5ac33d0757e3a88cac5aed254eb2157455567ea4c9ca2911214812e4c98ecdcaaabb2316b8885cc45fa868c92aeb98ecc44464e63ab29b9e649c9,
  0x87669730d3f6322752d172fd17289c36424acb32b55624e27cab48d547fab493cae225245092f568ad4fc345cbccff9c895a9e5c9113fed6a98b355be50d3f66,
  0x1919a7ebe47993f0d4759e1929f973012d2fd2427ebe58b3109d1bcffa68ab524af7c94525f0d26286be59e8e94d1f3133258b391e64e96651893a853e27cf30,
  0xfd2a6799fe91c04bcab31d15695a7e404f90f264a758b212324f95a8e8afc854980c345592e7e8b95195348cff448b5a7eab4e8a4c8cff4756209b49e92abc05,
  0x534
              ]) (by decide +kernel))
              (chk 8 4 2 2 5 15 (p512 [
  0xc62257e3afb9b8fb594babe5032eb1113788d6488af30d172bc8b93fccd7dd36724c42e4ff908b97ed345666e9593f5f52724337c6c74919215e5fe5cce53301,
  0x313369f4d4851112e4f94929359444f31d9591d24671256871665591a48d46b5222fb4847ea9aa29453366290d967e1827ed654b474918ab4897243ad4868792,
  0x2b6393f4bd314b9459b91326b2b17255a44aea5b391fe5c922ad145aea5b315ac445255588aa6a7a3a0cdb59faabd3d11172b5ad4244fb5ad55a796b65989311,
  0x4caba3ec995765a4acffab8c124e9ca74aab3693351214648ca43375c98a4653e5b54931522fd1f23e5197995a4c4bf25ccd263352269f2b5f70d2564fc4dab5,
  0x13911341e6290dacff10795a735320f5913a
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
private theorem sub_9 : ClosedState 218 (0x2000000000000000000200000800400000000000000000000000000, 0x22000080017ff200000002000000000000000000) :=
  (br 87
   (br 121
    (br 75
     (chk 6 4 2 1 3 12 (p512 [
  0x759b07170f66ba3e5a95645ac42b86bc8437514f63191659857434a127ad722cb37ea9c15b9eddeae5f9670b1015e97e14ebf0634d9576b7e99a16643afe2e9d,
  0x13f13f1f29643acc575412bafc2fc8
     ]) (by decide +kernel))
     (br 143
      (chk 5 3 1 1 2 7 0x608a315d6a3d96c9aa5296aac4f5929689d6690160abeb3 (by decide +kernel))
      (br 133
       (chk 6 3 2 1 3 10 (p512 [
  0xb32fc5997ec11165ad8e05759a2c8e464aea2f3528a7a8b366cf45156a8bcb69616ac755d5c8c95d94aaa1934b464ab9c8a5b0460afe8b4f1354e56b63aaf3f
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0xfd013f5826492332682c51822fd8b1508d508bf4ca75660fd91b1c4864623a26c9123324f64d83d8e65721df292afc8c97e52935609fa304fd918fd8aa854f29,
  0x3f91d05251562342f1fca321c568fd6ba66b74f6387d2840a67dadd3ca307b26d410c955936992bd5c60b1a928731fcc12853651c5d7e09cc911a5f94a649fc2,
  0x92afc92a3a3f4c11a886c666a1ee563e486b0672a18aa9ca58c13343fab666a844eb26028ca268a941465fa25b5b5590125a958ad3d946555134ad175d101649,
  0x9277ed04c10a15f88f2b21a4e886b056a46ce60223290b2616689d2d170d246a697f010959d5232957efd9e875116b3162c7146fd11363a348692353d2b7c8f9,
  0x462ce44c9369d6492522c5890e62a2a45a85562b741156264f6909354850f3f2824566a968b35ad5c39a2a4068a0d47ca034560c5d7e7f2724697e6494b08b5a,
  0xc8bd31cf98089b58ad418aa3504459669580a2a31d62a1918b516b013d486a0262acc80a4662901458f6c71665aa4303a5858c0459cf421d274f60218b01589a,
  0x43154e8a9184216038306d64a4e8ba1c5f27c4f5923b8abafd324e8fd40d427b22e4fcc1a9f232adae9b15691a2a8b5895c8a863967014852d5a859c05754847,
  0x21d5717060a2b4b21e029e859b06de8b628f924a19a7b3f4732d97e1f2cd40d364f43e936c9558ff48ccd5be730112224691464ff0fa99809522d5173147cc95,
  0x55c5c09c739193e648c7438952b52b45892afc5fa8463ab4f622ebf3353649d252f73d13643cfc6b98e90a7f5b598c156c59b1e722fcab324305574f2df2510e,
  0x2cc3bb1c63a1c91a7ed7272958c948dfa668599af01232a18aa742f92a4ac919574f4fdae31d7eb124612d7e27b01598438e6bf
       ]) (by decide +kernel))
      )
     )
    )
    (br 139
     (chk 9 4 3 2 4 17 (p512 [
  0xd88d4b98d4e1cc64cf44e94e8d0cd7c9ea29e02c1858b90854b97ec52031522a80cdc404c53f8f50fe62dad16c12d6164f92fcd6cd29c204ea5390160c2d0eb3,
  0xa3254fe4058ac114b2b8a13249735b34184b5409329d318c9296d7254c11363a9824ed6c7f12e4292360b14628cd7ca221fca333583154f83f4d72319a3248d2,
  0x52a727cc04a12fd9a16a46c8cbf53a8caaaa66b99621b2d7b83fa6d8226cf73349bb2c52afd470b1820ccbf2c9362029ca7b235ae2a25cc162890a7b01192c50,
  0x918d72f9f25b848c54f950927454a52c49d5a9114d480ad449e728ecb4af9395be464e51d96956b77b880ad4a122afd3f87b8f72154b8087ba963aab5f85ca2a,
  0xdaddfa3f9826b98ea6116fd45464a02f753c4e8f5809cc8096d244c64de8aa7add2724294a021ae4ea2b2cd79181567a9091d245235f8736b848afd835ba1aac,
  0xb94b4dd4a6332a5b87b92d4a4762a731fad7add0c1adee64ca2a83010b29ac557e6b93d0615c9ea4e9274e61a2959326542f71927f0771b515658c949d2d2944,
  0x853a242c54a44fe6cb98a0a233d2858b5510d506b6afc05fb23091c84c63997e2ab232fe7a40443ca53d359234559a25cb714a637b9213f424f013264648d9a7,
  0x15f2966b0b63bbdc455fa2842dd2e52b24bf7b9cc6ba4248562a287fc
     ]) (by decide +kernel))
     (br 83
      (chk 7 3 1 1 4 14 (p512 [
  0x28aec06423345d9ec8c64a46458c6977f82f52e4c9ac3b1233592e1da048d23208e4bc669a918cd454a9306528b0990ba51a3460a86467b85acc466166494687,
  0xc6ff05fd7d773d8a12fdff23638d3a85aea319a90a027e84051acd1ac9964901454fd305420d66322c325018c8cd1ea9ec0464c76e65b141474b5669271962a6,
  0x11f2fc16ac92bc2c57d0b0fd93bfcf62fc54d7ea18
      ]) (by decide +kernel))
      (br 89
       (chk 9 5 3 3 5 16 (p512 [
  0xfad867b787ca036f83823d5c8e9ea990c13e9334f03930a2a3249918aa1d5d2e6ba2c3069e9f87aa648fc946bd3e9624b075f9ec92a9e2652553d7e96a1e1729,
  0x2fa68c74c9ae8b3dc2c628bf3245f8bf9392e83c04939fdfe4dc8ca5a334669766e3d58e753147c95218ea12a4ea62ab483a6e4ddf24958b0185a1c5dc6bd3d5,
  0x9b84f455ae2544aa658e7512ec50a12d69a7f4585ea9a8d0758098a5293a7d2720f990b1d150c7809f2c13a93a992464466e5089d4959a0af3760d3c548cd31c,
  0x27c4d9462d4675f2022756a40532977fc7c3c97a48ccb06ce64dd5717a46ad431cea990bd2e9f34f4d8730cd3e9ac1ad6a4c8bc6699d2e3fd5705a4daae3351d,
  0x5033f67aff1925eab62f45ead41432725cd626f5dada6466c9456c9766bfe023e47fd6c3fdf3012740feb9202a1b789dad9f4919ff250f980a662a9f18224f01,
  0xe6b87f5199a5fd1d5f87f50c544de3a9394149eb63f98a6b1014c9423ea744b8373351117f1d2b7398a9231d47325c9d24a93afc93a8c639199fa4b218090745,
  0x8b29a3ed6d2515b4c8fe6286695c7f4e6823364b0124
       ]) (by decide +kernel))
       (br 148
        (chk 9 4 2 2 4 15 (p512 [
  0x60288850addfaa32167c9017e9013e45ba2c99668b783a6c4056eab080d6d565bb1e9e4e43249fce60683bd47b9af0127e4e5f2c114227f7b65602cd4564b23,
  0xd82ab3d93adb013e5324f55f5bd2720e3d9ad0b064d16be9ea96a1bdc4e68a93b047ca725f9926ba02c768880e0c7eb2cbf2aa8cd1493b5e8263446b350b0a6b,
  0xd121e5a5f8b1283392fc52a2b1daf8f728623aababa3f2d21e161fa53e0242cd1969aeab5b90327f0b0d15b8d6d710ead8ca8c19af7afa4eaaa7a2de9631c33a,
  0xc0d1624a4e9a23dc8ca96228a9197caae26b70fd5588fb2d6242cab14ce652c64d7c4cbf46bc4425d6e8b818c757c8ca822c5a232516b789a6c7c8fd3e47a9f2,
  0xc8cb2ce70b142648971cda225cfa3dd010f77ec754335c7b98e1ce874f0c54aa025090148b448091530632a190164c955625cab42c96a161ed6f4fcc16490b8c,
  0xcb1e2681a1c9c9f260a2b2527e19341496a6a18c71929cc9495dadea3dd1550e9e5acf527e4bb243b93a24ac725cd6495eea58e88ebde275f1ea32e3e9f8ab53,
  0x14f1f2993443f5624a9eec7282d715d93a0e2968235d113e46e232f53e69f8f07
        ]) (by decide +kernel))
        (br 133
         (chk 9 4 2 2 5 17 (p512 [
  0x193658cd6b739a2c9c97e4b8489252d49180d145e8f6f5558b92b4c992ebf4581aceaab2b44bb2ce63e4b511c4063296922ab19611e02338a1488cb56cdd4687,
  0xfe0fe9e286b79f8d6338182618a472d42d4ea9b0ea6b11a55c649ba7e6149bbd6862dc75468238fd42c71ee3dcf6bf11a3d97eff5187b8f7032ac7b8ff4fd738,
  0xb44a548bd45b8b15eb3440ccd80c764a4754b0f731e4619ac73d8fd3250cc752c992fdfea30ae2dcffa69320ab4896a12e7e7badcbf3fc888b117f450ae7f9b9,
  0x2d5030d9cc2ae020d6ab488912fca1455038e8f71824051d509a2b72fd6a3dc2ae0248a6e2d59a7badc7bb2e9e55c5b95640d43a696b0109b608c12767256855,
  0xb2fe6e4baac48e6e099ee9e2dc3f858b456e9b25e7f03080992c13dd564945b99a83c8ccb8f2970a98f2978cce491cfd3648d254e53f2726baae9625cf735d53,
  0x74fe9e9b26e4b9fe28b014643d84ca6a236f19a370579baee8f9ff4b54d3623e35b447b92e990d1266728ce8ca694a8a9115ad151d558974548a8da609ee9b17,
  0x29e971ee2586b932aac966ebf9a24dcb79f86b87f3741cb718f3f1b93
         ]) (by decide +kernel))
         (br 145
          (br 77
           (chk 8 3 2 2 3 15 (p512 [
  0x27b84dd3d8e9ff011566bbdd6a1469e8cdb7c069e3dc9c99a9ec047bbe64a40549464f90ae17e57508d67bb4488a0240c537f956b520266c942ae6e9fb5e2a9d,
  0xfcfe13e55b5c3dafc5cabea6add63150463d8c60dcb11fd423582c96e5a9acb120252c3792932a15581badd4627c8898eab28daef70977e8489f4d71ec6b3fe0,
  0x2d4735b9aeab14f5b9ae7fa8cd62beb78c635cd69c947031ae55946a79fec10a3bda72cd5893d4dcd731cff0119a638cd2b8d71aea340cbf358d72d4bf2acc73,
  0xf5444c12978316e65d5481b5ca796a60ebb0d103bdb34669ae28d8e3d4ff192cd1fa4899a952b87b20e
           ]) (by decide +kernel))
           (chk 9 3 2 2 5 16 (p512 [
  0x72fcfe31c63a2cd713d938d79bd04b51f280c944c94535e82569a22fcd15dd5f508c72fe862fcd67b0d1216027a9014464e9f27aa9a861ea68ce563afaddeea3,
  0x34c120248bf460c445596e5c9430d5887eaacb50f67fafc40d561dc675fcdc4c956d712a4589b9374b6b71d27dfa66adcd62647e88e11e4eab3fc4c9ab60d3ed,
  0x5890134480a657e40cf71eeb75c8bf1a2b150c744ba4e9f1a2809f33903dbdc971ce0286b5d57151fa638d752c8531c2d54f3e916b70ab27e6e938f666a76023,
  0x4b535bdd6e27e3de0c9ca2217d1d50a9acf66e7aa4af76baac5b94913f3725cb7868a0395315fa49e1b4d1f23353e99658f63e4bf34431cbf939ef011ee344cb,
  0xf81cdc7bc9d7e27264bdc5055b4653980c9c274f72b848602573dd161ee573d858c04f72b67ba84c681c758e3f4c11fb5b2069ca7e40cfd9e8634ac04a9ab649,
  0x6c93d04d17ea725a99b4d12e7f99a999eb2c7b18a8893d48539808d110d41e7aafa9aa1c04c57e81ecd63f13d2029ed06deaf90192bdc186024e84f185ee1dc7,
  0x254f7b9adc7f88b638cd1fac19334149c5359a63ce6024dc88a02fd3345
           ]) (by decide +kernel))
          )
          (chk 9 4 2 2 7 17 (p512 [
  0xae823249745a4a28d21444c94b56af716ba0a6f3d5b839c050324ac517e3fa8dfe2642acffa49731117e614d1a9c9d390b1c45012debf3717e7baa67fcb62b1d,
  0xc880afe7e56d014b8c729e92a6ef718e42c054a07f68bf4286827a89788bdc7bcf429af75593656d969fa988b2427325c55b1c4fe0635ab629503b5c042727ea,
  0x15a80a1d7e2d4f996c5596898f631cb724a469ec464b55bddc2c5018c9015f9ac7f5185196ef925c56c550314681a3e609398aac4819967f16a5fc0536ff17e5,
  0x1576b4f8ad8f756c7ba8e8a3de2628e2a15cf7202771017bafc7bb1d575f45c445f85b1fa4958a58d4c5f98e66d0c93a3f0319a5886698c7340e962027340e32,
  0xca5864aaca3d18a0bdd3d464ad9eed12d4a0c567247c4eaac4dc4e562e29cbdd1596d4d6e47c8c8b14d996a7adc26d6a6b95b32d034b90311aa35292d2d62b53,
  0xe52aab92ed11a23dd96b518263bd47bc4c2fdee809a2638f756d6a31e2b4faf8ad242370325ee7ee5ec6a1d3c0d94fa18f781946d1182819467bad4519ee8fc4,
  0xe8c12563fa72911d62a32453ce64e4b555946f726c2d5565191592a756f5327a7b927658fd6b9278a865c9cd7a784ae2aade3da2172f71a31547d6a47d194044,
  0x89a7cad8a91980949193391839ba7ea358ed6192ab32ca7a264dbdd010c924556404f727313335476ba0adc639fa58d274b496cac86ce5ee3dd634e44b5eebf4,
  0x2028ad14f518a529eaa31ef131464fe263161a28c
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 90
    (br 143
     (br 133
      (chk 8 3 2 2 4 15 (p512 [
  0xf66e8cc04f959bcc223592433159892a6e96a333160a06ab15a4c9e6608b2aa679b34c10ff679966d524538cd9bc960252d191969912e53d8cb7868a2c0622a3,
  0xfc6b9cd0e4dc9ba06379827f0fe734d8d74dc55cde9bb34ce0c1398fe6f5385d3345e93119d36405fe570f95e9fe888ff80a1c669733f4bacc4f61a1fd6d3042,
  0x1cc8091243606638a6970de5396e3e501a994d26435d4d8214d449e5552949fb34b913760a8a9fc06069b0a5405116b98e4dcff1129e95a549
      ]) (by decide +kernel))
      (br 121
       (chk 8 5 2 2 4 15 (p512 [
  0xce7a51c346899a56716454608fe58c3501a490d36a5dae9b13d359f621c971bcfb519363ec7d9fc4f4d69712f8ca8c464de9b7ea9c9e8a789a8a48490d35aeab,
  0xea3fd42fd14a97a6b0d3e63212e43a2444a330129292a1a68982d7a0a8c2da4fb366e0fe67ab8753fc50a8a7fa247f4b9134e8a6ab3194849b96da09ff011031,
  0x4059aa28cd4f64e891fcd62247f7d82db5d3a9721a7e88960cbd40d0d9a959514b6d8c9e9ae5e33489c34d135c509f268bf65a1f28912ec13f5f64bc12f60b5c,
  0x12f1f2233274ddfa4653d4f99c14ac93e4de2d8894f49d608ff3f5f67f0ea1013e68250a259a50460a02
       ]) (by decide +kernel))
       (br 85
        (chk 7 4 3 2 4 12 (p512 [
  0x75b8b33dc7328c7eae6be3dc3dceab9192a5a285ad92c728d391ae7ba7c21d8e51ab4569fe264c46b972938c139a87535ac3998263b3c569ae5b99eafc4d2311,
  0x26a4f8eafd1370110e679467bc9c242c7648a7aa8c79c9553fc4c4b897113196b94a283591fa3dd722cd4b2722a3f69331a98a52a6d
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 25 (p512 [
  0x259f0128697b24529217faa611552a26873fe5e25e875c536c714e3f46ba853621d2154d137fb043267aaf93157e322f53625eb957cff1f74527b3160a7e22b3,
  0xda1fa634cbfc5395a19e32464ad7d8d7294d6326c1504c99e8bd0c7014da7c232fd45545808b9464ff3ecf9326621ac4f9f3571fca731d83539789719f372922,
  0x7ec4c6389dab9357ea032113155d218ca5b3d7f86d0ad325f240c31a6e1a3250d60a24132bd7e94b8aa8b0129c63835cc66721d46234fb53b3ca68872f501ba8,
  0xdae265faa310a54935889fa2eac728d6f1313d54e33037f821c4c7fc0c7335d3e9b0872329093180b348cbf59e465032324f95a50c496bf41809facd0996394e,
  0x6378cd39d4c515158095725e1a7b8cd7c931514f788a8c98a5e5ac4bd9b3951beca9c0c64a728a93929ca33dc9d455f218ec92b53988c4d6e4b52f3f47330421,
  0x59ae80a65fe2e64bbf4525fb37504f729252632a08fd4354a5c86d7fc0444d9e7fce4ad22626f716b99e56a7e22a32020d719aa6cb305467d8ad54e068994e06,
  0xcf32d9a33c77988cf5068b01202fb0809f25d1ad1367a9c4342dbf5ae66a2644ca17d8a996d133ed4eb79788927cad32c50972c593efd23228b832f65ea0c046,
  0xceb7abe730f92027ea2267d4ce681a5c56a264049f2956e658fd1743361acb043c3515285ae56a8a98a067ca262fad735996cf1a2344d65ca7c8a9153f502528,
  0x3fc7b848a6e894658e122f9444ce6333658c
        ]) (by decide +kernel))
       )
      )
     )
     (br 133
      (br 67
       (chk 8 4 2 2 5 17 (p512 [
  0x1a86accddae52c9712f96a7ad719c63a329ec05fe2a4a7103a28faff568a48d7031cc8b0e681aad2253c52e931512eff24486a922467ac128a35e5aa5bdd7311,
  0x8dee2857124521122528cb01818c14853129448be65ab90c790898cb67250982488a9c654b24ac125ec780a06ff065305662254a7baaa4c52f31c8aa865ecb48,
  0xf2224c186a2a41c8b3cd9a91196598991f4a10e640c82658091914266995153e5e6284f3539431cc53a2c42996ab48a944ca6a2654219e7cc348685d59a85822,
  0x33a6490962608b13052e304b148532112b331cab0979ec64c1cdca780b5c8099a405965686f262f92b237c05661e496b35e624279554a7c0480a42cd516069b0,
  0x459665ec04449429729c20566a90a37c9624057a81903549b414f014d5670711679946
       ]) (by decide +kernel))
       (br 85
        (chk 7 3 2 2 4 15 (p512 [
  0x730460acc7325b034d87735c970da7b95253b3c538fd723dcb31eed7459374053f53c639af57454609eea75288ea6a3e462bd19644972a90f27ba0658a2d2311,
  0xb8f728c9b997014568a6bae4589ee1730d3e4a54fd55428b13dd963dc639ef0d968c75e8b130632294914fe2b3120614980cfd0791a6e969ee8ac749b9ee26ef,
  0x46521404f70ea1dc9781a2a7c9377
        ]) (by decide +kernel))
        (chk 9 5 2 2 4 21 (p512 [
  0x986b3de46bd4d88cb5c6b2fc8e9af0124435d6e4e97e5c922750b735e0663a6d161ee7523aa52e45b90160bfd463fd31304d70d63c91d35e06bd24663b3d6711,
  0xd6b687f3cb5c64cc497925ac8a12f66250dfe2868b01119809922852d5cbe582b30a796f0331c574b8f732503474731ee6badcff13f81dc42dca7bfc96c76062,
  0xc7af44bb2c52aab2d1ae3e69a4c99e4b5fec79897332c8193d8cad219b45a5d5c64b424bd5931d1dabc345ad577f83fcd32d32d9af918e464f943542a4a9e422,
  0xa0242b35452031d63bcc3359222ecd12e9f9374bd1dabc0c7fa467c932bd2064e537a2a1a54e3a85808cd206476f23a99a1ae75ae87345c9ba2c051525ef9508,
  0x98bd3d7e538c9242cd30443582669374486d4bc049b96d3e5214b59a51582bf4d8819429729c19266cb4914d94e25ca709b25e7a979747933602d74583cc3450,
  0xd0caab97a32cbd9290332e8b8b1176597a608cf819b45ed245fa0699809552f5572422de47034b4f74563a224ff1fe3fd166593a812355aa32025694a25ecd14,
  0xb47b9fe1bd7e39a648ed36462af3d134b10896b99f3909b3c99a5c97f191424b92223ab735ccf3a8cf2fcb94cc06068b0cb2f4f933d03304ea1025c91944a72c,
  0xa720248992b70b23686d4494e6f0de45d6e1e61a7cb04e63251d2e425d62509731914d3a9ee4bd63210e663ae212eb75e8574cc06069b10a508bcb5d823dc86c,
  0x4b980c0eaa20250c0c6694c669cd4a9711a3b8cb66a2a7b81d46bb29f28ea2a86897198eeb75e8c72b51da68cac0519454989fe37be415cfe7b8cd32134a548c,
  0x3350d51602236420e6752f2a1b1c8e93d47
        ]) (by decide +kernel))
       )
      )
      (br 123
       (chk 9 5 3 3 5 18 (p512 [
  0xba7c92a7b015fc4f54180a2240d112a58e26281ac431a8aa0a856f1d20637ae458c7dadca731e027cb34b1868d0559495654c66ea58ab88b5e4622295ade269b,
  0x6e92b5c6b89135cf2ad2dd57231354b4b78e8b94749f25a1e54966972639793d08acbd6e5fcc53725a319172f5114852d5bc7443ab428a4242952d7519113f45,
  0x80c863aa31015f9f640e4ebb94e6396e3f49f0ee4de065088aa7aa1b3e22d72a69688b88a944f97256be48eadd465dc1f67549ec6b90d6a5e9251941888bd446,
  0x1f713568a9a5e9bae4cf10a81a6ea525e9695f33d5633cbf4f8cf2e52e5b84fa2cb752c442e4cb528b9b19352025ca157e5a67b3125e98a7a868ab33ca59b92f,
  0xc88a024453ed77d93d224a10daa53e4524a9172a4a144ca85ae25d972f17f5f9b91733cb721c5c6a6c5888a9290dce5ed7969354b53d434889119b91196ae4f9,
  0xd8890d0924596260c4456996f99a8a732e2eab0226628716d258b852c5d3e6b84354a8722a22a812a52e215114fb5e5e2fd135b897962872acbf2dc5fa265ca7,
  0x4e6257d2d40d01908988b64b59eb949c6497256c4df232cb952c31e9e9ecb425c7fc793f2725a9393d4dd2765c0c54daf1305b8d789d4e6293a9c9ea4293a6ea,
  0xb92969132d9e2ddf213ed7298a523a3ed1d25e96a97114853e43480a4f114752ecf23ab78188ed7e262dccb29e2e8b21a49ca796ea9c0d5f4de0255d2d3f464c,
  0xd749cb716e870a51f6a9b3d2e6b0674ad4a6314c12e
       ]) (by decide +kernel))
       (br 83
        (chk 9 5 3 3 5 16 (p512 [
  0x84cfa4c74b5a2e79a6a3bcf5fa454cf2f44d97233d2e4064e4045bbee2b492ca2cd0d809b55f19e8a88bcf4cfa493110461465272e602af854adcff8ebf622a3,
  0xe4809731d4281b5febd284172a18a86d526022dccf9cbe444d272e4d7a48db0d608f333d0106888544c065e8a9f249e2e455179ad247f8f98ad7c22602909014,
  0x872cb2118f131a929592549724d69229eaca8a89d25828ecf622b32025f843c04f95e8a28898eaf30150941293173fc908c25ccf422eb755d625c9425ec345cb,
  0x60e6b0d60bd80b34f31acde558cd4fc649e9fa7c92f4e603211f6464b6bf4c18a8fd3067b131f2808736688ca636d7ea1d0a31d154048aa026b0d6459563edfa,
  0x444d2f7c88986c5443c048094b48cd7070e6404fd409213352e335121170133d0e1d4f386c654216c8b06f4688b2025c9bd125093ecd18e609fa4051d3f67a33,
  0x256efd4294b44c8696b48d177ecf47ec044f56e8707d679aeb119e5888748cb17e98f1588aac3e91221e1a7f8f9898439fec13e5137e87f92f52e4701669213e,
  0x991363a6c5ca261cd6e26d136388744d3d7e8405ae7ca3a4db1c872dd3d5e90d3e489adc7c99f572f4436468e867be62640642c70b1449225c8b92c51633df22,
  0x97a271508a476423fd623590f010fda4a3b3d42bcc4b8fd22c979192f3344faa6bf3988ec04f9112c117e3445c9febf7ea15e619a60a14bd0c6534ce19e2ab78,
  0x2c52f21c33ee6448cf91a845f90e4bc8788891b3cbf428a148c4610e6092cee7311531c4c242fd33d0d4760257d1d21cb144e2a3e44e557
        ]) (by decide +kernel))
        (br 78
         (chk 9 4 2 1 6 16 (p512 [
  0x1d127cc04b11d48a8ce22e560f92068a5780bfc555ff1d2cb131361f62a6795545a45422ac3fc0493a3a5fc548099e9122a9e8ff4f49b8e9019393d89c0d5b11,
  0xd313045f98e7e8c77f87d2acc78ea07010fda99462df3956d3d7f93d8e881bfd1d31d23154d83fbfcbd0ff19d129b1fe338ab3fc7527d823fdf315112cf5982,
  0x1319c9f0ff4f51d45afd01202345fa98b2c3f5a2989821e57f153e88b44ca50ff32cfa52ac491388c7474406fa5b9f24598e6710365b2417a8198f0165a45124,
  0xce54301131808893f55b1a260c565a224a321c911013462a9b5e923202b33cd130577fa271508b2cca341dfe4acf341e26c112279bf542f91a2304a514ad13b9,
  0x6aac7437c544089b438b7204871fa409ae5e204ff21d468911263a0e5988ba47495162a2071d41e4a7912241cb33c9ff2113791a5f190795272eb792f57eb2c4,
  0x89ae799fe2c58e81ce57a51451bf4b731cc193243966cb11632d222dcf34d8cb55e4f030b340e7a8a832c756ba4f5bac8758e89ca6c814755928d6ebd978fd20,
  0x862cc614854a565251f72b4853d4d89b13f9193e5bd248915a9948c0e3a28c8ac7463c8c489cc6088d3fc915f85fa93535650e890b321c923064a48a6491c644,
  0x1950cc4989ae22b27658fd525031ae81c5465956526621965fcf51593a46462fd4b48d5f60dfe22a48b5de64ac63beca30ee9097e1f7493252b7eb2c8a9927da,
  0x35d3d3fc8a9636514659ab7592965e27a9faaa52bfe4719324658d71fe6ba7ad12cd9e50c84b78896ba4e32c8b488893455732d1d5262a345191a32d4be7a525,
  0x7325c97cf489851936798bc544b4a52c53767a2a4f52b4b5fe
         ]) (by decide +kernel))
         (br 88
          (chk 9 4 2 2 6 20 (p512 [
  0xb8a8fd23aa290f031825fa0621dae971133fd6e40d6b3fc81a2783438bac0d7a3f62e8ecf41aa7a35c873fe06404ff0d751cc583154d8873443fa6c35b5d5711,
  0x1d80a7a4f5ff0317f134591d344a14f433ca521e021fe97a7ecf48e7b0326e62c6d4d512c1518a11fc9e91d3fe0622582a31fa638a31c4c7658975f91d295428,
  0x8982d8eafc90a0222d6e40d0e28e2ecb4dc344c8ea404c9202898e90e6887e9fd3611223a894c84bc8d23016baac339423f8a53fc63b2c1f5232330421aa514b,
  0x94665b3445a9451997391e666c64474cd80a2721508919e703206a31e69718252e063cd2f3d0fe48d394d607151428186b56e3a2862e23a6bc0c8ea8646b70b7,
  0xf9196e43b2c5e99632e469b11d65a8e62fd10a47513818bf16ea52a4a9a2e8710e7f659ae7982cc04c122b1911d81903609158ca248b90e0b3013e9facb5183b,
  0x55090350c7f97ea124444aa450a2e871427f659010a18eb2c81b45464548997b19474aac04b79fe2191d3fd42b7095c06829a8ff9eb2c6699632c999ec85360b,
  0x4516f33f2e9f9251399a48d722e43b2ca19c8a4ce63216e65d2519908bd6084fd04bca429bc8c515154f5972f246b781a8c405191ac7f12ed1818fb2fc7997f1,
  0x87142f312e5b9965fa7b2f81a2c4b8b71125b8b245b2e4665497798f31dd8211d5b9e66b90f6f0ae2de3a5f8d68b0d69724635c6f32e3a7f81a6c2249e892575,
  0x25e81adc298a126422b1d52922fb9183ea85e6224798f34bd5732ca2d25070f31d6393ea16698249c2fc979196e64c74
          ]) (by decide +kernel))
          (br 136
           (br 158
            (chk 7 3 2 1 4 15 (p512 [
  0xbf6ea55cb3434ac8c12476342b5d4510aa5c4c89cd692cf15256a621376b5644dc8ca7ab3414d491aa653dfab9a4c54a08b908e8b2acb3429159a8bfc55371d,
  0x1033f47eea4baa9440e72910b79229b2956e55d8c91a5f59183315143f5aea2ae4ff2627f8d755e066088552c4b9a22e512414d4bba6aa58c9ae4d12
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 17 (p512 [
  0x197f3118e0f31d52c52d7e024ad4b49c63c8e92a11ae439827e857e574ba48fd1fa96d2e62b911d25e98abe5c4bd8ec056e3f87f56d3e21d569b11d80ab6b315,
  0x8c2b6927f8c1bfe3a27d3f112ad48a2cad8a32f4d62b93125f533452b475123fa6d7e53c5ba5e891fa52922cb2b6b318ebf14b4b139808b3548cb978cb52d855,
  0x1f25ec05312635f20901369038ea8c6087ecc5668187f6387d35d3165875206895ba6e5e2f4ad24e4398e970c7439fc5294ba9a46b30ff526022e4989f63a56a,
  0x808872ac4ba6e525facb2ba80acd723f47c973452d2c1aa62cd8263d264e2e4cb54c4faccab149a9a6c208cf2cd8236a8e622dc5699733e62b32569b98363b2c,
  0xe93972a5b04cbb1e72136b32dc7f9a29740c5997e5c98e2cd0331e4e9cd7467a4e1fccf63ab46793ea789f939372fd8f1d24e40d554c4a3a088748aae8b010c7,
  0x1966214b326e0663afe3a28244b5d3109b215ae30663492e498982ba8c1282d749ca5a48a5b054136c34284f250455995124d8509728526e071d518bab5d271a,
  0xcb2169291939722dc5fd74b99896f40d2724ea09412074f3590349d0f2f2624c59624e8763d2c4c596598b94dafe1a2dc5bab263d7cbd1f62f53626d66fd0fb9,
  0x4629490a26b955b0498a6a0ea4f9826d284c7183319682ad23497e9492562e6724f94263cb6321d40565aa4aa47f956c756d9412eb3978659566390b4935c19e,
  0x4bae45295c5ed24575356890a5cc7422cab98a445cd2ca5a5e4d53927d
            ]) (by decide +kernel))
           )
           (br 158
            (br 134
             (chk 8 4 2 2 5 17 (p512 [
  0xc334bf4de4232d5952449cd755ca48f235b492390c0d53809931d07751897a8dfa48c97152a36682474944c04c9ac91741d150af2f988cf89957113013263ab7,
  0xf4cf32e6264cbc5699e55cabb066264cd41fb414be028a835266ae343013259a0bd80b5cc91a69e0246924c8d60701326b233e263ec48b045ea074d22b179cbc,
  0xcb67a0f3122a52465dc56b55c6b97e26d7a55aaf4f80992454bd25a65a956b98c5c4e59a4c84cc0cbd526b25246b99e48ce4d0a934d6084ca92b4c068219abaa,
  0x52433cab8197a890d726e06990cbaca4223315a0ae490aa4c9149486fa29eb945b04658c12f4
             ]) (by decide +kernel))
             (chk 9 4 3 2 4 16 (p512 [
  0x748523232ff96845e0289344c92569091753e4635c91a9a9aa2e4167dd480a2a3256707153a7a4e4856d59d259633caaa2acb4b45a4b98095396c8c89cbe62fd,
  0x80db464becb6acd0b1723233cb710ad724eb380cbe921ac9f28233e5e9a8577f96f03097b5de63447f4062a9b22eab22aa69fe9a927979535b50ab3ab9195951,
  0x678a2359924c9832f59d24939a26b8cf7f8d11418c9234bcaf01ba8812245ca86599af014c891d3d019095517259b3e0e454cf4d490a2a80a14a980f9e74f54c,
  0xa32528f281a259655897a4651b5c42a964daa7031465bd364b8972de9b48992cd2c62459a64c75f60864932c91a828532433646b5c0c5f5176bb044ca4264c74,
  0xb2f81a6445d96799195ea0e47497a835550e0625e9941d822e49925ec12b28c992cd59d5c225e608966af47f2468ec0d362468ec0ca0923aea2a9cb354632443,
  0x3a7eb90d7a7a7e898e9594e415d229c8415cd5467ace5f030d79197ac10795c92355543819820c14fed2895ec1c439461f61ad7257515ac94b2317b1d272a0a3,
  0x204a5035d55731d102571394757544af425d152b8d733466a246b99a53d535557375918d1155918d19
             ]) (by decide +kernel))
            )
            (br 63
             (chk 9 3 2 2 4 15 (p512 [
  0x57f03206809dcb2a072d459012423e52e51b3c518a38abfc33dfe876585297241d0f4b196a31724fca380a2b1d146264b98090e8acc431d212e63a79c4d56fd,
  0x7d809157ca25465244fb44a4be4488d74f8d17990e285313e8b91bcf3324d74b98f014d8d74c5271529798e7c9223e5313ee265fc5420e44b3e026489b689154,
  0x4927cb98a8a58091540443a266b839012a4b9304c933d12404b93e48aa84449f2bd4b6623447d5945266233cbf68c545097a40cbd2e89f3b9330122a475a2799,
  0x91355c5536c7029651b5d1d2fe82f327e4fd376b9214dcbf5c8cf9394f4fd3748547231365190ea5d4c9c8a7c8cc93ee3a33d950b367d55729bcbe030310d909,
  0x687808a4983131f25fa2c9732c0ae8ea852d5992e3fd972f14915cad7ca6280834cb5164bd96878a889be51d1319097b011f3152265699687558a11572312f43,
  0x335d7a28c5ea1a5c8ff5ed12b397c048a84392f0d23477809e6bf16589859c9d161f2b3868568f25facc1ae425fa2c3fd662f5972f1ae7f90a3fd962b50d32d1,
  0x524b926c44cd15594251b3c979e66ba4235d270d79cc4d310cfc59332f8ac346b94941ca9d652112359c35422ad2148d0a2b2b
             ]) (by decide +kernel))
             (br 178
              (chk 9 3 2 2 5 18 (p512 [
  0xdcc9a2aab2f1559cabb2380cc43354944eaa4bd233fe324acb5d558549466cc4194ffc3a7248cd489d65f253c67b34aaae4678d7451375ca7f233e4ff4960321,
  0x8cf10e2951235c0424f2f555232e602fd2b24565e5f85ea65455196d4d54d4b4fd2247cd647ecbf42a0b05431917e556268c9fe31ca9996cd5d5591395e9964,
  0xf927267bfe02206cf54d3526b591238099e48d35aca8c7ea024ad354b572454cf93afc52451a4ecf455fb2f60879d64a53e4ad4e4569fa2e4bd3f73240e7301a,
  0x96e65d8c5ee5e9fb5c32cbdadbfcafab226dae939f27fc946694926eb949c6b97903798a0a975b50dff450cdb9d56033919666b244e4185696b9728acbd25514,
  0xc66d0e465241ac6ac3c8d5f246ff05e94655a2646b7a089b99af93cc66cae8a564b92645ca829bd165e504d73fc91b364b011557fa2627f5b50c256cf408cf5e,
  0x284b94944dc93d4e925647f99b55968ff44e4a15651b066acf1f617e4cb3c66cd
              ]) (by decide +kernel))
              (br 68
               (chk 9 4 3 2 5 19 (p512 [
  0x351d50897818cb3ba0435a2e3f50367a64428bea2a063ba942d99e295aeab1f2978525fa850c8c1214779ba06b710a50a3a60bfc7e8cd509823fcee81a1d4701,
  0xd5616e7325c31b1d033f42848610ca1979e6334bd7c8cb2852f7f94181acc658a1599e610e069b1e649cc13e5033ce96ab4391d1af230cf19f0391a34678a2b,
  0x5ba4448cb7adce47996e11af30e6b7344ae28466c0c8631d6f7fafc3356e7f87ec8cb3196599422fad9e4294d14e5e622c6be0cde639235b9ad361368518ecb4,
  0x59a97bfc45cff0de23abd214c69f9fb5b668f35bcd697598b73cc6f16f6b0fd4c6461bc57599e616f314fd253cedec18fb1f6b72622dcfa92a34939918e54cfb,
  0x75292e4c85ba9499a4819932cf2465fbfd42fb06720499638678d6c742bcc67ad6132bf52c97918a52849925e5e79c0d161546b2be3ce8aa52b46094a992fc29,
  0x6cf92848681996871ae40dfa7cadd462dc474f340cd7131fa40de63062e8719681982a355c542dd9a2fda24c4b72fccf7e87950c5296ecd14aa192250a2efd0b,
  0xd854f1ea12f42272d799ae819ac3e54298bec27341285f298b2c7c8f9464c19c9036b8d72fc50a069779a6d0e1fad732c609175f8bf1ae3598d2ef31f2ff0609,
  0xf91f268a947cab56e2fc5fc0cf30b93e59a3fd7eb31722468bb35facb4b891a3ab72826bbfca0c5c25ec16b9722e5230d1224adfa63be486a727c8bf2352ef34,
  0x7f866ae4ff2f63a22cab48cc4f30e6558c756a5644de6f90b9476630d0bd869f67fa3b391e666856b361a609fb191fe669ae548c72e4d13e54a1febf32d32434,
  0x4bd1d28c
               ]) (by decide +kernel))
               (br 128
                (br 81
                 (chk 8 3 2 1 4 13 (p512 [
  0xa2f64a35c4d9155c94a6b818bf2848726cb917b317ea64aba0640d7e4d8cb40cea524cf06b164b94592e30c0da226c8b0d6679e43aae542524bd16690c0d331d,
  0x2c53e6ea5c0e4658c5062b27182ad99ef9a985ca0440a862e284bd17303979ac2e52e4397a20755575315071626e90c5c35d31608cf68cbe92fd17a284bd358e,
  0x27e97c0ccd102439aea11964288755d726786d5258228606751490ba55c0de614245583493
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 5 15 (p512 [
  0x908d3ccfba492f819acff4da1c7e8a52464e5c8778191731c8b9fa79d250309bbf692b9a071d908f91831754ca99e7594848197a659173e4c140e96909ad0eab,
  0xe85598cf14229a5c99132454fd8c8ff83acd7a3354545493a6e5ba2c56b2eb3818a13fc7ec647dab48c8b3142cfa48ea4bccf81a2de64c438a062b996c9206b,
  0xd724a18e629ba7222f4955eb681accc7246b735a6c50e920b7358ae7318ca1b1c35bf59625ca9c1cad264669fe41d493a883c54d6a11321435b1ae3254d413e6,
  0xe645c932ada442b96681c857e14265add173fcd71222ddfa638cb284c721d6cf241cfb10a5ad1a55d1768a6ef31166f1228ea969094b15779cbd314df06216b6,
  0x850b3c752425fa6435a5c398769f838cd40ccf56acc97890d550a32d723e4b9488851f291166b9332488f32ceb69ccbc798ee5cc84ba2340bd32389a2464f918,
  0x263a6badc11d5ca5c9fa8a9cc9d9e11d4ba4ecf658cf5bcbe068b04582c8e6813ca859a3fd4a32d0314a4c9ac750f333e065e8d73fd3242a7c7f99a56cd6978c,
  0x5c5b9accf097668cb978cd5fd244ad9e334bf1ae4639a85f62e6978c14f92e306568cb3c27d212f8a63a8d1142c735a15e64743ed7ecf19e33d7e33d3f230913,
  0x3e4508a65b9ac959fa2156ebf0cf489179ca5721093972cf2de0666cbc919324887e9332305f91a878316f6f35897678992
                 ]) (by decide +kernel))
                )
                (chk 8 5 2 2 4 14 (p512 [
  0xcc84969213cc559664b986f2b90cb6885cc74d723a6b9d47f936f331147197e8c1335131825299b192f28ccc43a92f969961dd195ece43288ed5cc1bcc861b5b,
  0x35f359055b1e2666889b048999aa186ce432cd12f63a978c11972f86cc4b5abeaca5a10f1322cff1663ab1ccdc68ab4644c6931316665bfef228c3ad2435cffb,
  0x7e7928d131fe21cbf28d13a48915c4f37e8ab2ccff6399af909793efd6885ccb52b2f5823068a1f2c15c66a21cff2e497a4f0d50c644bd825089394655b05713,
  0x1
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
    (br 140
     (br 83
      (br 84
       (chk 8 3 2 2 6 15 (p512 [
  0x72aa7e9e6948fd7f8e7791727cbec6b99a7fd063e3f43db246931e22324a321a9e8f56691c79946fb438112cd31e9b0b0d7978a131e9aa0c351318e43c4672b3,
  0x14cf3cccd143151eb2942c7995dae83a2c948ff79879905496b9554fc648d7172f3508fd58ca5ea2e4ff42cc10fd46a7ad7428671e6971314f52eff27aa5a7f2,
  0x7b12935cf97ea6de63050d444519e6c719a79b5e16972526388fbfcd7272b71ae87518609fa731e65190ad7146c74dbec798a10ee50c8d82669463cd6228d6e2,
  0x31ca11156b9f2928d766863b5dfa35d5a18ef31d4b7094a26fda4b5d42a3324638f643a6c568cd3d58e305ae2b4d77f8d731c4a9ac7a972
       ]) (by decide +kernel))
       (br 144
        (chk 8 4 2 2 5 16 (p512 [
  0x3182b366899080d2ccd5fb049e92f809aefd51a748097e55a6a21466c35733f459a4655a9e51c05420ee5099b0119b0da495f565ea2c4ad23446a82b32ae3ec7,
  0x880a1b490cd51a84f55f8fd3d4a10a114299608a12e5faa31e70b6b9560c179c7d0129a60c2c5caad66971364f4cf55a16404fd3d51619e6b932f32ad2e5991,
  0x3d56ccf5f9922ae98a26ab32480a16a119af545b045b99a4050d19a7a9f286b0480a8291bf54233d0b0f5216aa525429ea7f012b57ea301d4f979b04cd8f8cd5,
  0x47d13085ae4cf5089c90b013e4f546acc5985ca3e85acc4d3cd42679
        ]) (by decide +kernel))
        (br 156
         (chk 8 4 2 2 4 15 (p512 [
  0x342c51602669eab38fb1c6b92f8f91f3ed452ad8247c42916972ad8e156c730491d249950c543694628d6e28d422832f1f6a32859a1eaf33030b0d31126d8f0d,
  0xdc8d284d785a2624e32d245c9168d23e33cbd6b8ff42d669728a6ba8602cd29e558fb53caba48ab29f492654214659bfd1335e224bd250a17f8f655c05eaad96,
  0x4b956799926bc2c326168fc447d97222d23495ae5592359c045987d6b8d15c8d722cb71b5ea216a333e6b2f24e5ca8a15e233d19f130c62
         ]) (by decide +kernel))
         (br 75
          (chk 8 3 2 2 4 13 (p512 [
  0xaa3058d9a6baf46b9852e9f2a13d6025e481324408b63585d334b14f4ded77f8c11a45155721582639ac8b798f54fd1f21436946cd31ca79fe57858f531d56b3,
  0x254919eb12860235ca7c0435cf53e6d29957d8231cd71d4cd0a1224a697ec7248c229ea12648960c0466ab62a2fd0126cd70d760b344dbe46399a7f8816ba85f,
  0x622ba2c5f9f215cb12b516c724e8f867a251f2c47e97e2bb04c74d85b1b4919e74945bec6b8d73997e6386b98f5747de70b1623f4b1639aeab1ae51562509f22,
  0x952c4bf1ae5f8bf7ca6c979
          ]) (by decide +kernel))
          (br 81
           (chk 8 4 3 2 5 14 (p512 [
  0x8c8d42d7149a59fe3f4c79392f948fd9e8fd8f8ff504c71fe8fd2c5644db1e4643ad65fcfc5367e3369648cf35fcbcb7808c10b77ea22a1235ae47d453355afb,
  0x2ac15d42765292d145cbf6aa334d1468c1282a2b354f508c1454608c2a1235330110166a2a46ab4344b68a99a3f51522a3a87fac65b7ea2688d2489a64266028,
  0xaf9274362ac10defd1826798f230b37ea143d6be9d2927a8cf4f5fa3f4f9a28a12e4c18aafc4a51f7e915226fd7c9a28d1821
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 15 (p512 [
  0xf4e6fb17e3795656aaa64c4c45bcd363053d2544ca34cd1fa25ecd3f457d4b97de44ac9602035de5252b882c779a8448d2f668c71f2cd1b52a31de64fbed669d,
  0x3d566b8899315b99eab1ae508ff88bed1624e3262692a949522656bd4d71e69797e44d2a8b1ea7b63949668f5246c7454d7116338c939c2c3259a6091635cbf3,
  0x52c8ccd1ea939fe6b9014a4cf668a11c582b31fe93927808cd6ba562c4bf42c545592f1fe7ca162b13458cd2626b99a7dc8c7e8ce3355a64c4d36c713117ef53,
  0xeaf8eef3509f2855587a8d2bea2a202f566a4a6d156508a144c7b1fa7aca4b142de624e94a5e6f0ab5e5426b80a1566156b133c42a4e2c54a6bb047e92f2c4fd,
  0x9ca4a17aa2c509317aa356622c5f8ee42a3e731169ea2a67c4d3614cbf2e21cd424043746ace16cd1fe7a8c14a9f2928bf1ae8923444e4ef917a7ac949513229,
  0xb21443a5e89a843f5922269395d4950c4489972fb59a2c18d133f69224694a8464a2a8f891d15421ecb724697a5450a14ce2e59e730031fe7b203235092f2028,
  0xbcd72fd36fb04f68a7ee1481438c93fd2a3ec813265eb311342d23558237d9230eefb42c4a59295c4c55a27075f88894301678a17982790ea11b49ea52c96b90,
  0xb9214f5abafc64a6ccf19e13689136853d57e0da0c87ae15695bd4cf343aac33d5664c2c5f8854f5566b93d4
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 133
       (chk 9 4 2 2 4 16 (p512 [
  0xad15214e4a2a9e55d2353f16304da2089b4c962f54559a55cabbfc4e4ff80b041826d2c4a18095acd0f5809e666a65460794a722c0ae24091a28b5950bd55325,
  0x1a305f34f345529929a324f3989ae35e028ab1c1b5ea7f87ac0d15ab8b9adc324a13fe022fcc97aa6c28437458a12f4f24dd57c0a52b327264aad824f4c29034,
  0x6222c73484469429b6b97e22e0e40ca31e77b11a5fd3d0e2d25fbd4cf35cf917a28d0122ef67c9574f4b8a312e55d3651d3d9a2cc59a5c86b246596622c75336,
  0xbd4a11429b6687aacc4e9215999ec12ae6b93990aa47aaac4bafe062344396ec10f3405834951a2c9684d9465f9570144455a229ace46ba7b211af2d60a2ad12,
  0x5724e5eaab2ae368c14aa425895a25d3a55c8d2fd4640cbd16264c34f94d90d19e86a6ca350b342b8a951692515398885f956529b5ea43459a4679d254283898,
  0x33c9b22a2864236b5c2e5464d9ae4bd2150ce4c9087518e6f320e1b
       ]) (by decide +kernel))
       (br 78
        (br 136
         (chk 7 3 2 1 4 11 (p512 [
  0xf202a312e3d50325e9e7daac80acd827d13e2dd5f2564fb3ca4cf4226955b99f290f55f99eab202b3609292cccf16e59b045b99eb7c0d5234451c0495b3d8e8b,
  0x28c9c99e80bfcc11cc67a0260929256c13f6625bccf89a6c5b92e4acc963a0660a9432d0318e60cc463c4d374d89f40494cb53d52b4427d6e6797e2fcc
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 18 (p512 [
  0x3a269099aad7ca8c519565652f458a9d1491ce64a0a35f92e6bb05323f4c716d80a575b5bc56e8ab7aaa7d16e19b83a2c945f99a98a5a99948972f4cd2b63ef5,
  0x4e0bda7b36b72f25e4bda31f1a2254d1c58d73369235cda3357b2906bb04d63fcd72ae3e998089897a8f9b467a64535457f9234bd9b011a24a8d17e99e66a7c9,
  0x2a68913294ffd48953a92d4591f508c123ea16b8952c4d11a27d9632f4f89f2949b91927142d7948c11b453446cf53fb7bfd5b06b7fab66b9752b74966c8c7da,
  0x8c74864acd0c7659e631d6727528495664dd1f485254f5e74d08b799672f0e62ce5f5324263b2f230f3978c7918fd53d695bca5ae4f4fd3cd2925291b5d57011,
  0xc0b34d9ca4e959f22734da2a5efb1669f86ba9a5291c959a40c91a8afb247250ee7db0617e97becd149582ff4d89fd35454952b16e7997ec14f4818c748d2f7d,
  0xd8a8c1226ab94a96bcccd24e66ab65231c334c963bec56956993ce3ef91625f845d6e9e5984bacc2ca2d1f3e8f343897a4ab32dc25d66285167d21d8216244b2,
  0xa4a51cc9f598d71665f9c460a25161af2948d569925a66913958b326de63353e1567fb1cc118e60a6eca5c45fd4279ab422e267fb044d897c4de64f95aa917ac,
  0xe612e8abcd131e689aa4c74d8f333cfb47c9f59cbc4f54f7f94a2a4a533d3e64c8c3cd3665a4e2a4b7285ae35d921e665cc450a62d7a7ca41f52e12ed744cb12,
  0x6899e5ea6cb322a18ea92f5a24b53725b6540c6b9f71f24f154f5e74d13d455
         ]) (by decide +kernel))
        )
        (br 84
         (chk 9 4 2 2 4 16 (p512 [
  0xed3d2524abd1671f7a95306b7da8c455f64c8fb25d3e64c8c7dbcc26d3e6491579a2e1a4e4fd47d494a53d0957e90a63b44678c140c7fd267a33d3986a2e22b1,
  0xd8c1ab63fe9283bf44f9f30d051c46067c99a7e8b735d5f7da0ecf458cf92a248aa521e6b332df641d162cd3225c65a6da21f6cb116b34488b3ec94cad2a0c97,
  0xf33e63e305411643a92920523608f3a09b497afab2a2a50a834917a5695b96856a73458fc445295a2b59af92929fa722826b3e62b0d21a22b635c488ce6933d7,
  0x1e697ae53e2e4b328df20a36b93f2f3e448582819318abce1a2847ec8cfb2cc0a9a2949f6a4c0e228b2563cd8f2516e3ccd6ad95b7c8c12e4cd40c6b99ac7868,
  0xe7e9aeb327d1a32d2e3f5293e556990a39787579a4626cb94fb444da06a5a262555615b654a5665167a4f4519ec96a7a9568c444a566819fe48498ca51579a46,
  0xbd32c31d36598c73f52a410f24d9ae4689b4ab0431d3625efd3e662b8a044358ea2a84438c721d3635d3e1f
         ]) (by decide +kernel))
         (br 81
          (chk 9 4 2 2 5 18 (p512 [
  0x54da2e5fad11023f4c18f8ff48d8e31ccd6b8cd19a7fc049f5bbec5ea7a2e4c733dfa668f33061a1af2f3fd4f405ea994b95347d133d47d9ea8999efd30556b1,
  0x5b4a51531e92b73587facccb4bcb8a9263ade3e3d50d4548f94580a2a48c5b86b344a58e80bf447c6b6399a3a812d24818090194a15423323ca067ec0460c344,
  0xd25326164a5346b4948b0ee994ac045ba468885d4448a19efd11a5596643c04da24a4cc052a9aca582890cd3064e48d8e5256e2928199ad71bc79abe94b1c60d,
  0x6d66c943fe2a7e8ea99808a1142888a14c8a145d3d2520640ca186c54868adcbcff5053213efd7dc7c22c9192e45e2e9223e2deb74911a559b5f60fa0e8da7e,
  0xccf1eacd23e2fde6fd508cd31c411b4b907ea86925595a5cd3c5c8cd4a85bc7f164454519a7d17d7e99aa5a4856b34fd254dafb102558ab52929568fb2acda8b,
  0x7a8129e67a965e1acb333e4635e8221c22cdf592945999f2394bf47fb1d33011fa294ad205f2334b919a33572fb8f99e17ecd18e47ccf2053ef94c90d0f242c7,
  0xbd294fa7d8fb31cab1eabf3696f1aecf0bd40d365fa34444793ea86934f1f64a452bd4bd36c95823fcb92cc798f5919ff390d73fe9a46c8418335a3e6f35ccf1,
  0x50bfd9e35c7d93722cdab9524a124e757e8652fc1b50a4592a6b284cf66846b5c14b491b5ae939ac7fa5e938d749cda16e5f9428d254b91b4d73abeca697a444,
  0xb5d1331d36d105f9ae313e92a5e8bda78f348da24bc9195696d3c79a861a26c9f335f29912a5f8b626da27c8d16590d5086ba84a588a2c56983250d12862a908,
  0x48d3f2f5112226bce43361aa118e7e96e3f5ae52879
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 2 1 5 17 (p512 [
  0x1e828b1ea809ae3fd8e99598c119b2340c63a226694281a2c6099a33463b06c64facdf60a57ebec7a9ae991f6292a5434f5458f6c77985f47cf50f559b0556b1,
  0xe627d164c95b22c99a7b2c7e88b7f8d717b013fe4622c80a5656916635bbed124bd2322d9ecd05f9ad1607eb357a50a535b192869831f24632582638a10eac13,
  0xf62832306d919fefb1fe2a71f4a52337916b335880af45b15f4f83f583151fb015e90d2ef0130529429bc8b14980a1a45a844be1a7ca5a458d34f2467ca3e2dc,
  0xaad9e59c8479a062544ad2d215597a5b9033cd4247d663d4d70d77d932c11eacbce445afe4d8c16bc54ac8ad7d92a4ca5f1f448ab0fb45bfc9b14b3167b1ca79,
  0xdfa4363e838a165c43572ab1fab3a789b1fa598ff2be2c1e5722f53da2881b49272dd7f497d88f9ea6b2fd0117e8b2ad32892063a9562ae9e3fc7f90168bcc81,
  0xf40d16fb222919374f1422850348d16990794faac5294b7d85154acf1f681a7c81add1622cb73d4d705bd24577db3d36132b92dc8755c04b30509028697aafbc,
  0x7ea2c9b3e4508a13cd3648d3
           ]) (by decide +kernel))
           (br 85
            (chk 7 3 2 1 4 14 (p512 [
  0xf3d6071f26e4389e9388726516b11823ccc10d692bd49b27e35b5e0235c4d8f922e264050e891aeb18a87924288a57134c59e3ec58a2a404fb59d4c7ac0e3ec7,
  0x4de22818dc9b83ef54fc3e4e62e567271014e527919f24454a41d014da26cf1278092779893bf647151362b293a7e9eae60253d45679932919ea09667d8c
            ]) (by decide +kernel))
            (br 88
             (chk 8 3 2 1 5 14 (p512 [
  0xa22e4222d822247ebed9a21c898f33d47eca51320286c55163eceec7509013d5134a480a267ab052a202ff35c3fe027ab04cd4c859917031ae2cc8b50b353e85,
  0x549923e9b3ccb644cd73cd8e2cc59b1c2ccb6798ea2cd8ebf3c8bf25244cff5f99e24efd7dc0c252528dab733d363252a59c44a4932f545b047aa528f88722e2,
  0xc74583ea4ab30b67ea6c9914f495664c89f4dc0c21b1c9a86590d25265419191533e5e33d2f94a2d421b419ec749d164c8b74dc8c7ecbdf6cd1ae326525f99e2,
  0x17cb722464a2c6592945a84798cb2ccf336a548fa2699089a650e2943cd017ea85171519e24b0147c81afcf3210f52949f4f4
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 17 (p512 [
  0x308d3ed124446d4ad0167a6c9399a2ccfb4498244c59b3527678a54acad8ad6e521ac2b5017d8ff81a6c16c7b1fe99448ff1b49889ccc56e405fe897dace3ec7,
  0x2c6086791256bcc6697f2344d16a11161668722c458beb61668b67a643ecd74ad123352b2b59e14f80a5689ada6e2a3cc8095a5fa2c48d16b707919a8b1ed9eb,
  0x1dc87508b34a8fb4db343eeb73908b5096692b05121321b5014950eb311219afb809133348d36a6c49de60ce79a8480c456620291bed6e8b678cf2244499e46a,
  0xd3e950b3404da10eb33989b17eb345a64809367990a2dc870bf819327da6c5fbcce6101428fabf45a8512c116e335664593622d03c1835accbd2dcb883a7c923,
  0x952c4392891a6e7ca7a94c955b47cd6b3808f31f64056e8b23ea79e67d91f16efb3274f819411aefb29ec9459033d64a9b16e5c90e3ee3e3cc7dc047dc7d362c,
  0x314a53ca5286068b25e2d8dafb4f8fb2fc5f84c90a50b5d072fcb739a6c5b93648cd72dd3e17e4d9accf206b77d8b93445e5ae5ca6de68b11649c6d3f5f64f45,
  0x38ae53652cc5129907328239a42b324efb8091f7e90122cff16621d36fd33d2197853d4180bf467c86460fd91a2459b3e52a10d74d92b22a39a469b2fd162fd0,
  0x81c040e6fb809f232516fd15a4944a9422df28f9920fc359cc46b2c8b26f038088b1164dc048908b6793133d0144afcc9a7859a4667c064a9f10345845b2cd70,
  0x1ae3c8e6fb22e028908b6499ead1032063590e5ed0464c96022163e4ac3ed035b8b79199f010fb4490e67c7d36137011075f9f6732068b56a54495661f659916,
  0x4588b1cd6653cfb116855cc043ec98ce57264859a9e3ca34b9
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 155
      (br 89
       (br 133
        (chk 7 2 1 1 4 12 (p512 [
  0x421cbf5b48ba0ecd989822844bb25555cbe44f5ae14681b351f0fe3698ac192860cc51d40d325ecc12651d5e879b34334d792932a1abc04324d70ea55a2d8311,
  0xcd19a8e9ec2acc9a7b045085ea8cc7246d760a3a3a8a164cc
        ]) (by decide +kernel))
        (chk 9 5 3 3 4 18 (p512 [
  0x733e5aca499aa7ae47eb5e963357e65e5f15116454fec5608cb2f5152971119a5ed156d17a86c767a19b6d5047cad2a29fb15192485fb3d1921567f60c455317,
  0xda4f4c5a0aa426e3e27cf33fb05f72f22a808a4a825ec063a455ae4845154206b4da8d7b010892f4b94e6c6a2971405f2516631525e56d7a56d238aa5d9a334d,
  0xa18f8c52c53123e4da3ac72622fd9e6291f33d7233e3a9ebf46098e3f6828ec048f9521d5016098f1540d3231488a031f0ce17b013e63e13d9ecd19a222fd40e,
  0x99ec70d78a98ac132a5364623b154f72e2853935d9e4f5e68ba789c9f30d17b7e99a9cc053d31466ae4608f34066219d9b97a0880bcd6b2bea493e798f9404de,
  0xfd1494758efb678b928c55a2c5199e2accf45d3c47d5281beebe27ab9116a931c8a9f75f0febd0c77d8facf91c445b4fd55eb6819318aa7a1431148490b348a,
  0xf2319a18ea2b023cf3ecd19b9119166a141466166af4aba8b3d80a7232cb9172c515aab8c74cc045fcf6423345b8b766a14c54f592143212425cb153d455531d,
  0xb228457adb2ecd06b66a4e3f54abf19a6bc86023f42ae9e7e99a4ec85390d76099a65e93019e95b1495ea4aa79ac6099a9ccf45259abf8a8cd0fd51c04c74859,
  0x86b166a26c7ca7e92b3ecbab6cd10b39182575393e50d0a386a4aa2d659f668cd90c7cc5a09211625c9217ea02c129a9ab367af31fa5e94d31cfd17b4113e28e,
  0x3360264ae47e97210b012631f17f1519a47d01aca436b5bd049887db34fd67cd43f59e15b01459594e52d43496a4f4b7d8bd31d0d3e64a274f9434334fd7cb3c,
  0x16d3f4225f6a794f336fb6793ecd49cb899a
        ]) (by decide +kernel))
       )
       (br 121
        (chk 9 4 2 2 5 17 (p512 [
  0xba4a29ea0b1cfd98972ab438378eea30c7119410997ea8a435830124642eb208d9aa5cc54619d3f4f080b34ce3452e9b12e25d9a494f553d8e31501a0a1cf6bf,
  0x47010fe2bcf44f61a96a6256d8f4f55815dea2850a7f142404991f4ce67b3466a2e4288bb361667a8c4059a284ae16d9e974d8972daf512ea0cc48593a67b348,
  0x5ae4a285328785b1ca09f28b8a09336322e6893226517988d190d6cc5b1f6f0967f808d11834f859451fad111d52603639e8cd678fd0fe31dea8e97252d6f215,
  0x459313e44cc3464a462823fab6fd244c14e6b223b5b1ae4222d25a5c05562ee3597cb9b062c4809848d6baac56942b5a5c2651d298d61b8ad2adae8b142558a1,
  0xc476829298a4c880b34f586a0618a3599b5b7ea84284cf3460235a5c5e866af52dadbed46304fd03ca429cb3c7f505421b59233d2e4c4d71932f24f236095b01,
  0xfb4955c772467d9fab10f24ca959a4350b2c552974590d11d4959a2d69a97a5892ecd869f2a13f45ea4e304bd43497668d17ec8d46cf12a68868ac443ab60233,
  0x86cd1f668aa47d84ca85273ed827f3d858a173135c42c04f92425245329339809f2cd25a91bf40a5609630150858b04a942a7c434f9509624054549e463f65a1,
  0x111f60c0c508a180952fd4ba8c34450ae54645aac405fa405224050d2df234bd824e8fd54923404f9688bd1f6508a14b6627cb04fe20486cd4b142c514537d8,
  0xa17931925252ecd13a3fa2c8094aa16084b9436954892932c92f42c59250b04a98fa6c60858a03497d8fd246909325c96301508c1132fd40e3e47c3e8d13ed83,
  0x1729717c7a9fa90a842c52ecd0fb80a2ca909740ca15889d4e57a132b142c80
        ]) (by decide +kernel))
        (br 161
         (chk 8 3 2 2 5 15 (p512 [
  0x2ca17a8cd3e55a5fc94d151c2c8a99e4855b6b97e4851552d5215b5c9eabb90eab19e19e8aa848d6b97ea360848d9e3d6b656d7ea332d9a2fc669565fa8e1717,
  0x235fc54ada42b7638ad0d725cfb8087dc062aa332d9b1d1ae5b92e4586621ccb344b9334d710e669ae5fa2e061ea88b5c870bf43b04a6474b79014ca1c8e8c73,
  0x6399acb939412f47f18e8ab2c66adeee3d45095b888cd445eaa32adaf232be679722fe2a809ae48cae9f698b3d15548a535d5f3d4678b1485567d8892968b011,
  0x3e4cd7da4b772c64859b555563ed8b0bf558c66594687a68fd336822fcd10cf3ddf6a0ae4f588d7c6397e335324c682928809a2cf504bf17e60a8263aacfb152,
  0x1469399711196305aefb494508b97c93135ccb
         ]) (by decide +kernel))
         (br 133
          (chk 8 3 2 1 4 14 (p512 [
  0x353c4dc8c92b0648e62c724a17e67c8cda50b36023dd031a254ae45f90136a7250b355a18f014448ab44889a266a03238e88ba924ca84ab0ab80a2265c0d0ea3,
  0x364baa69e35c4385b5f8ea2ddae53cd75cb045256e4b956a945844992a79169b66c0c7a867be59a81a2214255996f5514334cb7aa2a88a4b239c979514131370,
  0x8e3fb2cb9ab6c197e26d257b8c710d8204cc9a7aac4da7a31c5b90eab4fca6b2e72136d1a484051150992292c1153594ca6c976b901a291110e4b8c95fb04445,
  0x92bd4678a6912b6bb9924c5a292b1c7b98e5ba744958e7b8cea908b1fcc780992c1099494fe2f5117b9396697763b5c4c52e26d
          ]) (by decide +kernel))
          (br 139
           (chk 8 4 2 2 4 16 (p512 [
  0x3cc15f8854b4a4c8d2e2428ec0542cf668d718ab19636f18a5b962909f26b13e7f33c90a931d19e90a7a58b342849f678993167a234b733c888eaa18ab0552a3,
  0x85ae202c193f6f12329602cf0990fea7bf5422c49f7d9ead719e3fafd822bf2328450931285018aa7b5b202658bd3d52d2fc44962975b901274b14f9aca49631,
  0xab6091527a67a92fb66aa44d8a5a2aa1234ce292f5476de0ef5b658c55f94927c90c74a7b2c4055bb1936bf3590132eab3f8d12c59e1738309eb1aac5b9723fa,
  0x1314f47a8cf6bd419096222a7f5faac67916509ae45596cd0c99ea2a6793d136
           ]) (by decide +kernel))
           (br 151
            (chk 8 4 2 2 5 18 (p512 [
  0xe87e98363476631551afc4056998860a73014f64681880c0c19e3ea36686096e142889836933706a36b881bdccd3e5961234f0a2c45ee61c7f3069e9b32d9efb,
  0xc58fadcc7336072d0a923eb716ec781b24638668d7831fe062b7012028e99acf06b52eb63f9bc17aa6c06b617c6b22d9eb7222809728e99b3d0d63f941668fd8,
  0x6f6689b3d4b71acb922e064450d23a6bb3c8698b2315303242cd65a848e8c535e223e62a32cfd31ccf1213e61b6360d32524991f286b3d8311f7ea2ab7508a90,
  0x214cd1ea88a7c66b2c6f6ba5c1a2b71bd2240539a48cf4c868adc8b265ea15d7b922cf19e3f5a2b78e9415c867a8301202f50d1c1bf443a65ae35d0129e4cb3c,
  0xcf3dc42a94cb1fa65bd465ae45ba06639034a97265b34183014551151b5c5b853d3635adcae89b01e6266b3d46458c73149f33ccd658d1
            ]) (by decide +kernel))
            (br 175
             (chk 8 4 3 2 4 17 (p512 [
  0x8b9d1969f52cc47d9363dcfd54ae4405369c92551b359e12e80d6cb2ac6808cd4858ecfa7826cad7dbdcb7146bf0f95f9454e58254ae4a79f251a7292b362b23,
  0x5d311f6cd31c98a3a66a8a63bdd361498eaac81946bf06e494fb6698e574fb31e9301b19111375b2430122240488a428692e51b0480ab290a1ac74d9fa524aaa,
  0x7da1d965f91f4543ee3e8ace47da7d6e3459f110cf2adfa66817e379892f632ba92b06cf7b855ac64fbdc5b99efd8ac74519965bc0c3dd460dea36396e406ee2,
  0x19f313347a99a89306f7172aa99afd3ec5159b151ea29e
             ]) (by decide +kernel))
             (br 129
              (chk 7 3 1 1 4 15 (p512 [
  0x332dae9d202a79013f92735deea31a22c5ae8896e495117baa4a097aa6a9f1513e27d823ddae6588ab2d523456eb914127a45d34bd28e02908f74c8b1d262acd,
  0x65cf707b9bd364f845aae4e2c56e6385720290a22f76bb044d89b608c1b064e5b9966398
              ]) (by decide +kernel))
              (chk 9 4 2 2 6 21 (p512 [
  0x9155c447bce5631554813a5bc04f95ea6c589727d9f26bd832c5ea17e2fcd667a4b0121b3d5e85c97f014e62aa30b98ab2c35cc74d9150f7015193e65a859b23,
  0x9b80b5d3a0a35592e48921b2b3c658c588a833d1369c96e25c88a8daec1146474a52459ec713d8891d244a56388ebedaef70fd88a1a19e63c44f97b85254f7d8,
  0x7b99633c7b3ec63afd462f4fd2caf733ca79a25e99f119895d15692afccb7aa6c456021467dc459e3eccb4c911454fd55a94192f718e60942a32f47b98e2dd46,
  0xb5c679561fa88d653628dea43511455aebd6091514f63c444cab27bbf43597a888bd4442f4ab5f99ea1519f644597271823dc4f4d15764ea35f996f522a7d8fb,
  0x8ae47ba7aa51a2a7bd64eab1724345f99e869a3112029abd64e33c4ba2b014d81d47daad227ac9c25cb93d6029b50a8c5b90a508753ec8d0f7679327aa9aa151,
  0xace58e19ea52e4b721a50a223dd729b1a2285115c8994454921a3ee228a89c92e92cc515808b164d8c5fa7d362fc9b22286cc4f54569e06b41d4288afcd11428,
  0x9e33daea17b89b3ec9097a0d7aea4e4890d8b5b04dc45fa56d4f29eada8e42cf17a808bd292a2d8d0ab9bdc80a22475ee10d809bc9b5fc546ba9a3dd1d8891d8,
  0x3a96f592e462be57a0b71beb63f862d0706bf2025899721509113d521156b9222cf15d495ea8a8d188888b3c6f4dafc3d4b9629f655af4c78b1a4f5b37936445,
  0xb5c7b92ea5131529ae24f45435425f8fdbbd3e223347ed8c2fc977ea4a869ef838eb3c8aa7a0d299344b91571123acb5f8ab1a2f529a9b5b8971a24bc459e26c,
  0xb9334669494d90127ee74d2622ac2f336b68a98f1d12d668cd24e66d8e6a12e4b5ee80
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 85
       (br 84
        (br 145
         (chk 7 2 1 1 4 13 (p512 [
  0x6679a27e8d13eeee4a51557d3f638fd22a4b99eb332e2e1664bac50b33c39a7cc783a6c8aa2285b5c7e94a2e6726493104b26df7118e88bc464e285ea445aef7,
  0xc82f91658bf522cf14a2383ca424d8b8c983859678fd3cd032e52eb322a4562e45da31ad032df0709a9eb70f34a9462168ad663a474f39090d4551d44522c71f,
  0x10749c93ca50b4548b9559ea2a3eec694bf468c7ea2b1d2db395
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0xa1e6c140d1630463a0660a953223e4da0ec7305a2304f7888d1254b125b3d1319292160a063d54f45c9135d03476730d18281c4463be45b9aeb191681bdd930b,
  0xb764c861a262d12c458d062a2c44dd6d3d1ee31cb3a7a863249d2be5bc0cc79c83de9f539695f95bec3eee22e2b92c6beb5a2e231d23a3cd823e5073dd033064,
  0x221ee3de62a2bed7218aaad06422864493b2d314b168852b15553459222f211e64c4f752afac5143344ee93a744b652989139cb253d7a84e5277ba7ac92be798,
  0x5661fccfa1cf47d894a22d7628fe445275159ea31967da82b17e895a94f529e9c992b719e9116ea5993630b733d224fa8dee2aaf91473135cfd13e48bd643171,
  0xf7da5a31682504fb50bf44e8b352be652182489365c9af412923e54281a5b298abcc3ccb733d727a85bc34f5192b39e9115046b93b291af1520ecf1727a91132,
  0x79033f53d8aae440e5a9ea2a609aea50fd40d8e6ba6c7ebd5a229e689fa35df6cf1ae44c43a274bafadcb593e649aef745c446b9723d69a21b4135e3e2072d11,
  0x24a0a72639fb15488cb4fbe4519361234f325434fe2628d132e448b3dee2949f1eeb94b93d0ee4bb3c9ca56890da615b8f750d1328c7bb1dae23ec70fd0b32d6,
  0x5c93b2495a4258992911ae35d2a9909a3150727463a434f969faf5256679163d49b18265cacde26245bdc5ba759244cfd0b96599e5062651bdc3f5ee33e5a7da,
  0x1f690b
         ]) (by decide +kernel))
        )
        (br 81
         (br 142
          (chk 8 4 3 2 4 14 (p512 [
  0xf99663c8d420cf93afc5f98e8ac8cd79fbf4a79ea8692342e22445154a53140488a84455732d2e689a1afb0fbb1c8dee1a35f45ca0ca4afaab2328291cfdfab7,
  0xc3aa5ebe19e7ad0d451013aca5113464e4a450549809a32720294d0d218b8f72026399ea4ad679c9c7b99e58c5d1625af745d294d48bd0c8aa52889e6a6c9ca,
  0x29659af410989f711295724ccb492890c04b92957e6bc8c6b89129f21809ea44d0b968af9dd013450b8892735c4fd3149d4a4fd23018ab1c5dccf3a97d18f235,
  0x16343486d7cd711157e2a44642295
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0xe444f92225de3e9fce56f131fa6898e5b9f6968296027aa235323eb79485b22a6b10d214b435a9656e7e8fbf5e6344b916e52d04fb8b97749c3a942f733e46d7,
  0x31b19014f55a2955d67c8c96a8288925565116599f4f7bc9c54c7dab5ee3f9e62c4aa95b47cf7a0be4fd4442583f1bc2f8df9735bcd8e13e48afca5122c73dd9,
  0x50c4c84e9d5f9624bbf456a02a5678acb1cbf1facf2aa29e6b6098f230b65c94a43c44c1bce0615a5cd1fa0d4cfb141526c62b50158ea6bf222cf27aa093d3e5,
  0x639295049492e43a449f7e8bf5040bf5b5f92e9127c3fb062e4053d4a4aa9f54d0f527ca526a6ac12fa3d4ea50b2c5287ebbb1e46404fd3d5e618e88cb463c04,
  0x280bdc96b043dd17254d644bd52232c951f69893248c9623522a0c05fa0fd7aa5a42a2b1740c56e5a8587ea2a809ad0b98b1de6a51013793e25235ab7011eb11,
  0xb8974f91957272b720647e4aa791686b1c4a62e8fbf448942f796bd44f5722e4fb2fc7dd143d836b06467bc843d4f69d0893ecc152cc798a471580911435011f,
  0x5536a4501988754048086b22e22948877da5af7a7adc7e8772dce6638c742a0658c7b12cc721663a5281d3e963dc3dd018ba7aafd8c22f5bb1add771298bb2c5,
  0x4a4f922e4e531a094f96c444b5f280a6250bf457c90a5b4f159b1a9f317b87f42c4064688bdc4f9e680bf62ebf1ee2fc9ca250b488c5808f71124e5
          ]) (by decide +kernel))
         )
         (br 75
          (chk 9 4 2 2 5 15 (p512 [
  0x4c3465c050323b11488f37a8a7068b3d1f4fcb48fa5a7ecc462bd44da9e8188b2ccf9122b75c87ac04fd16f0d98c8d8248d032027ca6464ac45b992c1505ef21,
  0x5c294d7a991d2962218dfafb2227c8c681cb48e82f5ba4e6bc8d3af71926884ab24d14463a40464c2c9fc8dae29d411033f646d14d837d251f445624c4b14386,
  0xa02b37ad2cf224e2facc9133cc5066c98be7aa6d621665c98a2ccb937d047994a2dd7285a2c3d527192a29fb3d59c5d0ec117264c7591830c45033d4bd5b91d3,
  0xa59031e6fb3d562274b145a1c94a1640475919f664c91bd49b4056641c752e56e1eab3648d15145992252c9c4064696bd4345012496e314b92ce4e3248f98a79,
  0xb030fd68993232065994f4b4aa6c6899e859238088197b014b5110a688a074b4a9114a501223453d56242e2a911ea3f49d80880d059240cf932522112404df41,
  0x1924a9e44aa9655de691a163250d2a74f4feee4550d2728a92b0137b5c1e6b17e879b465af51667a8c91e
          ]) (by decide +kernel))
          (br 69
           (chk 8 5 2 2 4 17 (p512 [
  0x388849ca74554f2ba16f36b8938b360cfef318b5f42d0ec71294d4838a691192b7af99f57ccf294b752d77919011237a912a6a2a48e22bf142cf81923639aef7,
  0xa5e60cfa2a567908590a5b1d1fb3122a94c4d4a2fd0d031d152b93890c063a89a852207f29d013f652f342dea1fa9548485bd48eb06858cf99f272171d91a451,
  0x46b59238590b8190b3265a45c8b8999ea16c91014e49a81c8c62cb5662467318a36d3c889018bc8427a1d6ef522a948a70c92b94eb72cebe4d5154a5e7130c64,
  0x54e4489129d0d0b1424460245d3e83c8c4d64f035cafc809223f50142c859f28692280d0c4057f235ca06b71e696815284f23cd0b4b50190acca1886a8aa1936,
  0x14c775152752c41d1748ca75cc84b119e48d422988788a0640cda5060e4cad65644889f24
           ]) (by decide +kernel))
           (br 72
            (br 142
             (chk 6 4 2 1 4 12 (p512 [
  0xab10a4c45277da4b234b498a7ac92925f9234e9595252558d0ba2885cb5ea5ac8083264d7c508eaa742e2242e1a29e9fc8c42a070d6245525af54e53544642c7,
  0x40d7e5bc0480a4
             ]) (by decide +kernel))
             (br 137
              (chk 7 3 2 2 4 12 (p512 [
  0xe5e48f88d9ec71e62981ad425eb1df631c5b64894afcb73e5ea324f37ea747b93e3eca7679035b82fd4d434fc67a9d8e2fc7f06b21d8e29cfe81bec2d9f53b11,
  0x1925f8bf3fbe453bcc64a5a3d48a9ee6f17e877c8f52c45e4509c4877c96315798c9112f921d6
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 19 (p512 [
  0x77a90109fc051191b1dae4047aa1b312524c616c77992316e48e6267b04d77e96b1ef2324b35819113d43e8fe33d0391a835d1315f99efd16f0d22285cb57321,
  0x15404e67f123aaa3e41d17968d181b3ca5aa629c91a8268cc46497e43bd4e681add826bbf47b901434d1918f7247014354a4b40c8345372350d7e96b04cb17ec,
  0x26ce6a1829c42734f87d086a9ce643bdd6e1cc4ea632367b062f1124e2fcc91f7533989ec0480adcc933e4620715404202f54c4e6818919ce4e9f25a7a9ee6d1,
  0x97ea71fdea19e7d1b64e21c31a6c9fb5c24e31d0cd63fa9d036385fc9cf740c3de8a8a9825292331dea5accf93a9c3de46a994afb4e82729b91a5252aa7313d4,
  0xe216bf2dd0f3110341c6d2467c9f57f271255fac5830d09e9f62a96af6ab8b1942a74b5413ee8a1cd230bf3e9f6b70fbb6b3c4383ea1a7348def5f1b6622fc43,
  0x5d7ec12068390b5f9eec7968c131c2dcf760c0c525257bc0672f5246939f2455433cd039687abcc6340e722fc9a9f2f52940a121536c294b815ad3f5f8f748d6,
  0x9c3cd5d8ab5e83012162033d22f0b5f880a62bf5b83e5014c4994e901368d13e4fabf2624f5923dd0391aded2246c131cf90f3639830b0e65b9ef0124703a284,
  0xa54c52591881c9d312857e1a2bf3dcfb5b831a6c5fa472711591b5d8e1eebf32cc74548fa94918a145cbd5f91748d972722a48deed74e915162a1a06515e691c,
  0xa510a26e169c90ec72466798e56953928c76886097a29afe2e182bf31d2983c9c0b6735f9297bae48b97249c
              ]) (by decide +kernel))
             )
            )
            (br 66
             (chk 9 5 3 3 4 16 (p512 [
  0x63dcc921d8e5ac9fa9ea090ef3324192c7a0bdc31de60fa4db1df67f898909e680b1c1668763c9c3258e3fc4d4a3ec7bcacf35c87931c9aa5a63c849544deaf9,
  0xa191a9c1425bc0475324509931d18e7bc4ca74d9134384952bed3a284f549ccf2947b8da43a7a0db014ad724846d24236bdc5094e7f7a92b3254ac135e2f1124,
  0x3ea84509d54e2c664a84751b43aa9c81addf60bfa7a3e9b10e4b4c132489a79138fa947bb5c5fa273f060a6ca659859a854aa73d58e40464bdc432564fa02304,
  0x4b6423244c9925396e754d4da1b44c9dc8b94eb33f8c12fc89a9d2d638b1304993f480d2c908fe5894948479df53560c8c8ba169ccb53af51015b92ba08a2c04,
  0xd1b6623f64e124b78ec0592c710e4a4c7648c91d4a11f69b22a872dc47542439236bbdc456928397ac1112a580a74808a759891c050342d6e4d45096e9ca6b23,
  0x2474d710e6f282939fa60c8c49d7e48dee43a9491a62b780848dae85a4f01475299c90d3046b9825ae029920256cc533e4694d3c3a9fa48e02a79091f5542434,
  0xb327cf75096f3149ca29663dcfb4542e9ef4947e625164e2472116c919929e85b7bcc56e2350347ceb0144c2958
             ]) (by decide +kernel))
             (br 144
              (chk 8 3 2 1 4 17 (p512 [
  0xd2bec74d94b57c7990132662a2b043e54e799922de3a9d5284c51a4c9cd035c9ae2751d3067e0b798972508b93d49d4f9927340c2747f18545a589e81b1e9f23,
  0x5279a169960833d0b39b062f2d0b77b8fe3dc7f22296a1b4f1f3455c8f947d0d1ef5f2c4f31fcd763d0433ebba65822c4809665b83bc04f364c68a84b798b051,
  0xea648cf405290f5a5993174c421d4e94bcce64a54f3d6064fd0127f0b079a9d3b5f639354c5eebf1f2928f323efd217111f2a6c94869f2996384fc44f5217252,
  0x40e023f962791328e9f29d23a5babf112069490b47e62c12226098ef71
              ]) (by decide +kernel))
              (br 156
               (chk 8 4 2 1 4 14 (p512 [
  0x8cc4889eb276093135d2763c8c649f23452735d134a4a0b251d1a3111ea6b9f6929323d5f29d22268c558e27afb42c47d0b33d365cc34f916e42e4a4cbd5832d,
  0x32f549c4f529a99e71360b2447ca17ca3a6b888b1c1fcbd63bcc9f91fb5adc798b788ae4949732760d0411740536a13e4c95b9ae3f87509b7bbd41ea4daddee5,
  0xc51d35c889e658a024a4438b74dc45ee9d0b3889e61d5115a46d1e69b8987f223135c93d1365cc445bbe68a2e64ec110e4da1618f137ca062bf1108953a4a9e9,
  0x2850d4
               ]) (by decide +kernel))
               (br 63
                (chk 8 4 2 2 4 15 (p512 [
  0x9fa31d3a6f17ea77a86140572871111fa88c74f9639823f4f91f2889113ee3ac727c88b059e29c9aacd2926a9692d3065268c6b10ec12c460af52d8ab1de713,
  0xb14e97e4cc9d8213640cad4753a63afccb4b5eef519e5991f30859938c541e2a4f5233ec444f2b34fae43cc79a3e88cc50b639ee09e3258eb34d84e87a7d09b6,
  0x45602bf14e45c79649e7276084ecc450a3e33e4f011124da463253b1d2b5eea51e685903192f37e840d0b5fb465a0a18098abf24a8b9324f4c72cde64f14e4f8,
  0x2cccf60932730fb88a831502cd7e7360b24509329f166f324640d237bc749693a09c5732491ad653cdf1d247275f87e8c28aa22
                ]) (by decide +kernel))
                (chk 9 5 2 2 4 16 (p512 [
  0x4c7ba064f1cdf69b02dc9f131cdf68711243877234616385290ec914a60ab6fb2629ec8dee19ec73de4e1f2f7304a18aa9c52d7e0ad91bd4870e6a57bc5e229d,
  0x4d9934b7bc4c7320256856c2d2996a46f51ea5b92d23ec9404791e664a1d8e4b5eea57c83e982f50b24052b18ec944a9440d1d40491a3e81a548d4558e5b9ee0,
  0x17e7345536819eac11032a6737d8a50e6fd3043ee8b039486494a5b9ce2ef718e3d45b8da63a6ed21ee98bd51d31ca57e863b5d43196a58ac8e023dc21de6648,
  0xcc56227a62ca5924c53d42d292c44c58e56d2c98a9222f31609ef2d09f609a3237a8a1c0d311a27dc9c9594ea6a3a475273cd9240cf37dd142c63b1517f0b23e,
  0x61d5364a63e991324384db24758984db25ea4d489ca50b79b041eac533d1f505a21e6f57c885c949934592346232d3cb1c4d9ae7985293659cc47527d8208763,
  0x9079b149b5291a37b0480c54b14386ba2693a8480b2443ac41eb014a9112853646b444a888a254a46927439134d8acc04f76bd043a9627b84f35c6149d033b8f,
  0xf606142c9405ee871ea6b8ee344f535d1a1dc7b8faa51eed74c88099e8fb4480a3e992c52a58cb33d4afbdc4c9a29522a889f26095b1322a7a98289c0d36404c,
  0x272c45b44d0719240ccf2dbdc733692940d271cc13d7ef53ca647e8b61557ea1a44a9c6d18a8ad070a1987e8f2a17a877314190cc80add4a2dc4a64a3e9b493b,
  0x688cf42e2e7d96318d237b80f249a28da73252f7a78b705fc94fb19ebbc5e0245de63ecd14f9ce6217c444e69aafcb31e6a59387b96cf389a344f8a7599017b9,
  0x2c9923dd427317e2194258bd47bc4c4346d256f74f4e64049b3cd0327c5385b4fa8245e56f75c8c92cc959b52d1e5ea09e2849f81c44f389a2433d01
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
       (br 89
        (br 84
         (chk 9 5 2 2 5 16 (p512 [
  0xd222ff1f3270822a9114a63a47de68919b3d538f944488942fd3346699e638c745e2a9b082668b23f4a179a2466cf489a4e868f966a2aad05cc459e8fc0d0efb,
  0x5a754741259e7f9ed36455291035c9fe3fd16cf0b9294f71f5b848d726f3fc3fcfe8fb1e4e1facf0de609727f99e7f8b85c9f3151ff1f23eb11728f9feb74b8c,
  0x56ca5f3231fe9196e4563a6b8c935d821af2940c878599e31c63d7d293f4872523f5726b98f235385bdccd725266e5a91b062f1103e5e664a94fe6694633e3e1,
  0x206c519aa2ad27ea9d923d47fa9c79a0e5ba07290e6c50ae45932818a786c2d2e4c481ca433eca44c344ebf5424a62a0cda0a869ca4b151830b24a3d525798cd,
  0xe7f10e8ba06c5649631fd6f115435135342c328876293a3e62b1722e94a3e3e62af31fe7989d454de43a652f2d0a74c5ea63982294b97e9171fb291323f9170b,
  0x6c2cfd1ea86c5e962151fa0cf43e62a5ca523e47cc552942d1616e4e9fe94b04fd8b90b4a467a1717506422870b3d4869eb5f52507928c131c3cc95170f392a2,
  0x5eea44ca12b54da28c740e7221cafbd4a70f6439e6a17eca486a4a2629291394a9dea3155a57d414d8a5bd5fa3147aa9c4c5ea974cc7c9898286a428e9fa19a8,
  0x42cbd2714217d8e4860633466a84cb40d2e292909330d0a7265eb312869893325a5c2c8b9134
         ]) (by decide +kernel))
         (br 125
          (chk 9 5 3 3 5 18 (p512 [
  0x4dfa850808e66f3fd1f668cd3f546971e66682de72cd809fa14ac788a742859a5c898b34b97e8b944e1a44cb91ce22c1448cd19afd0c166af494c7c60c467aa7,
  0xbc7c608fd5564e8e8f966a4a0cd19c87809f2404f331e3e31e22a311d47ca13259a731133fc51639fc669fa3f6228b2267fa7214980afa329bca16684fc9c734,
  0xcc4cd3fd36c740c444ce3f53e80a8c5759b2f5b860a2488bfd3d40c1fe1ccff97c04f944a7acd1f2ad050ab5917fb1cbb89495b535b96b4c5533ce5e31dfe9b4,
  0xa8dfa7c8a6a52fd1fcc119a4f9823fd8c60bfe4e4e4c928ccd19a51937012629492d0f69d272857cb3cfd6389891367a7ec78882146d1ec5292a674398f14b42,
  0xbe51d4462a64d3c42a227fa273f1167c99244cff9fa6d8e22a80a2eff1274fa02b91727f8ff63a6d821469f3fc8731c63c7421d8e608de9b18f034b9fc1cc97,
  0xf45d271cc2ba5dfa25c809629eda47fa2629e9745d2744dfa1fab749cda57608a7adc9f3cd476f1299193e798b92c52d2862e5ad6348cff18a888cf48e521415,
  0x9f4e897a8c8b44d622f938cb28491996c719a3fd7a96b052944479831d130165962888a9c051d2e460c44520a9a2450ab602cd202b92e89d968bd2f5b2026794,
  0x7c88533e1b4f252214a322d433f1832d638ad3fc5191653cff65a5ac7bb87522ccf28e2e22c7ca46c727c5c98231cb93f4cd1464c93e63863dcd8289808a31ec,
  0x2c4989f35326279a234baf9714c42c5318ac469e47488a628ed3e52525310f22b54311203299fb1c518af8cb4552dcbb34ce60843a845732d4b18264894d2531,
  0xfd2925e92a25eb745e8a26ef70126280be4136cd
          ]) (by decide +kernel))
          (br 150
           (chk 8 3 2 2 4 14 (p512 [
  0x2a169722ca1142f53e582305fa12ec10cd86c5450b3c669924bc2e2eb923a5186b992fd3e6b62630b4a5150da4ea2ac1ae915a093d1318aa52454c5adb062f11,
  0x2d8a47c50912628ea1ea754c9e5298586bc2c988c985a429e97ef511f4f992f99293135c7f99af90657aa630b3f4a49fb291e67fb162ec128a142cf45a161326,
  0x167e84ba64cd3f63e4e4294bd23682cd4962a28494a2b4f3f4455027ec5c989fa9913652c953af9112a09272827cc353d4c62a274f9456525342fbcc7f9d479a,
  0x63c94992424290d1167566c2cc53f48b8ff63827c95214c4485318bb36
           ]) (by decide +kernel))
           (br 145
            (br 136
             (chk 6 2 1 1 3 11 (p512 [
  0x49f33c4a5ae2f47316c3fb5e2e4587f4848b2b75f42c5092e6bca57235cafa2d4107fadc5d36c119ec711a4b8a112ed71649e9fac91429f2058257ccf35d8ea7,
  0xff1722c45c7
             ]) (by decide +kernel))
             (br 99
              (chk 7 3 2 1 4 14 (p512 [
  0x25055d50866c04c942e1a29aafc05971d22a4553929b5d80a52d70ce22b4f4954b3fa17032ba5352585a063f90328480cc4d7948a142c7f4a480b062a0bd9e9b,
  0xfb2c67a528592933e9e25f014a682142ff53d4e404cb92b347f9f2a790153d0d25297a9ea1a48974e5973118a80a1a29d4f50437ac679a9480bfd4265c9caea8,
  0x283012829291542df2a13f4405163
              ]) (by decide +kernel))
              (chk 9 4 2 2 6 17 (p512 [
  0xa6a4f6436f2027c85fbfdea1fb15274f95089b13e7f5eb04ada2a94b2a7c880bd4cb27dfa26c50bf4fea313d2d8c6a588153d2722d821fa60c04f351a9e2e97,
  0x5785b0532272f53e485b2415c6f1d9168126a20242a8c6d0ea51512b11ae8d3787fac48d2bb34286a0c9e02325fefd116f3538504c93ce52fd48449e039513da,
  0x9ff5b66a065250d0aeb141d826fa0901196379e66b252808f9659275095c50c2c3cdea50a0640ca1a090ba7b051613e819ac7a8d72074f35aba2052735eb653c,
  0x4574f6023f501948509fc7e95e2b1724a4050b6493f074db046698242e428a8fd94929454c17c856cfd1b45095e02cd3150316e62b047f9150b151a427e8fda7,
  0x54141d2735c9fa9e6f8183f94e7307f29ce65bd7e62bd4bd2030310739a06a10d75e97e8192f0ff4f2fd43154f925116406c6c927c456824ca4a24b0150b5c4e,
  0x595d49d17809e6bf7a9011fe7f07f6b9ed7a49d392df5d29c538ff252630709a868415ea0e28d330b14e404335c9af291177fa8a6693953901939af1550885c9,
  0x248ba16bf22e41e1a29dfa45dea53c5f41cad52652a190885b25154a4a79923cd7abf0f50bd2180a7c44992a77cb345f8aec053a6494e4045764a9ea549942c8,
  0x49d3da095f92dee6229c790797eae5250dac927a8bafc5c992324b9bdcc44c5274fe034126a8190ab120683a0229dfaa145652202b741c9f1eaa710181a1653b,
  0x8d29c172998090194a845246d29d467e8fd5c8a76049b2b51d3f54222d25147492857e2ba143414f5fb014e50b64844972234bfcfc045cbf5453245091a3d516,
  0x893e48b96e455f2
              ]) (by decide +kernel))
             )
            )
            (br 95
             (chk 9 4 2 2 5 16 (p512 [
  0xfd4b79eacfe40466c7b49602cd13e7fb046687d4bbcede16e63c0480d5c7c8b1aa68acc51d0f398a3b29808a9bf562a101bd127cc059a58af4d3aae8bc46b741,
  0x5baba2a5eca449616446021e7214967a142cd94bd44f84fa8cc14a6a727a592928ab9992a5d6d57afc5c66a523363a3fd1d335e61ec89b050310ec718225c94c,
  0x9725050b3d9a608484a9a8b3180b34b13144c4ff44527516ae4d52762b06b6334fd1214c4996099af52f5119e855cbd809f2cd446523e4c98583254997c04f91,
  0x31c2958e4b8f9808a34fcc44bd8263c9e9616ca6a535d05ec71830b315929927e9487f18f0b33c55e8a7cca42535780c0cbdaa885adc9f29e40652cd31c85bce,
  0xf5f949114851518f3149c50983297c92f5bcff1f30b162cf25e8598a31d5a67d2c5acd667d7d174f21a7c927202c77e8851e73d4a44d9ff0160843a023ce26c1,
  0x20294d54b797b25f494d53daa8cfa5dac7f8fd678fe7b04697921336ab0b0b132529aac7452d5560885b06221e50b25e85d2d5f909112163f5e656d2cad99
             ]) (by decide +kernel))
             (br 75
              (chk 8 6 3 3 4 16 (p512 [
  0xf25e7f9419ea52b11370b6098b1719a60890a7acd379394f4d65365e11a634c4224b194a8418dea7fb062e22ecd0e74b06e7f95e1622c7a90b378c6c1485e6a7,
  0xfe028590b2258e62a64a0a9690a620d35748562554233fc44b0290a847aa7a1e5123aa142e52754e027f8f555e7ab1ad8adc04f93d406d561624f4b1372f242f,
  0x534b3149484c52fadb36021e698d14abc34ff48486b05038f90d3e5390852859b013e98b411fa8890d444fd9e86b15db7bce026287aaab573fc94a074f85a2c3,
  0x2
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 16 (p512 [
  0x2c04a73f42d93621ca7339171714e29ea72f15b5bb1c45d2f29e0288a26c19498a2dc26cf32527c33a6433a9c43941214ce539bc43525444a75b80397d2e3f5f,
  0x5b4d90b45adc506027a8f542d4f2f14b8596f1194b1c53ade29e86ad941476a63ce962bb4d2424394f43515419283f19a29d8e50d16ff444f39f839a9d5b9789,
  0x2f29d323353905f799014c9bc97ae2ca8994dd2e16504991b43de1c2661643a2254e5f4b8f87ab5c8749c458953d4b6b11eaa7125a5a7260a428ec2c808f67e8,
  0x9b62ee61fe9ba48da55c7ba5c044f49ba594140dfa1ecb788ca498a969909ba492a3694e4cc2d16c11fe88925a690e7993149cfda0987536962b74154d6b978,
  0xd0a4452f223290fe5390e29ea629d253d89b13e25e88a7eae43d4c7ba5c0492a2e539320f3172652937c2ce625f014954107380a23292425bc2e0644488a9c95,
  0x8f336d2e1629c6d2ae4396e3d50b53c045390150d3da0bf6528b149235e64bdfe0ce165044f974f93fcc23cc3b29697bd4ff9387d2848d0de9f13e6d1ea46c1,
  0xa5422530b819cc4f5fa15b8e8da30d06023e63e26e1629e7d8184488e37c047539a14bdaae25ea0daeb661d5b358a0a976b538b10fdaabd67a1d43a8da589bc9,
  0x22e9b20495125a48db1f1274be028594194c0c3594e24a9ec0531a5898a43173fd2f42c5149580a1697c
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 121
         (br 77
          (chk 9 4 2 2 4 18 (p512 [
  0x623e94b05232ca8697a8ebec47dfa85a3aa1182524bd7e8a73ec8b86a5c9c9fa94c55aea90ad9aa56a790191897405290ff239f93f19a2b8d14b8ff5721d7f03,
  0xae5fd3df6058b5ca728cfd2fe027caf46b97e9482bb5cbf6094f7ea86460a39c8a37cc365b150fd4367e9592f5388fbf50e29e4c9a27db065a3f486a2a972864,
  0x969eac1064d5c9780b344b99a875f894a62c12f4b1678cd3046694e7e9314bafdf29d1fa8090a60925508c114d2859e524a4b5d1f609465fcfc2c480a62c14a5,
  0x468c050b9fa57871011f4a76099b5714ac38d160946304575396285c5c4fdf642e2e3054f0d5fa5c8eaae8f97a1427328dfa25dea1423d4bd66c064629c40542,
  0xac61f27eb065a518fd19a25e7f99b49809fb87918fb2429aa72868a727e95bec67a167acb43460253ac723a4b04ad2924fd9a90a3a7a9a2b16b842b0466abe4a,
  0x529c9d741e48bbd602a10a1808ce58946cd91b5c3e497a4642b054e668abb0ecd29cad8fd5394f85a8c13d2d28582429fe2e45d0ebf11f25ea6b0460ddcff9f,
  0x8719a398fefb28c2f5832315a5888b1cc5b16253a527e8a75e90d96bec9687f52a85820a12c4a760bed46235934b44
          ]) (by decide +kernel))
          (br 75
           (chk 9 3 2 2 4 19 (p512 [
  0x1ae59e6486892acf6387ab1d5a5ccd1142fb0fb678d62028aa85fa1ae1a4a5eac75882b4b163d7517858a131c7b5cc31d8254858b1d0b50b2463877a5bed4e8b,
  0x77c9aae3fcf5324ea7cb1ca5b3d4e0f56099b5761c31d57336023367a2852d8abfc284f59fa1d7e7b1f659490c34f94546b92a50a5a2561aa5142293873ec539,
  0x3fa841faa1255832d2b693a7f236b8f9252d125541149b287f9fab67fbec3fab6af8adab62a4fe53236390d294b10ad809fb2942d921fe49e96206aec122a858,
  0x6895aa09f71f0cf359f6204cf5f8bfaf852e4efb2fd8e252c1484bf1af011fe6b97ea1172f97ea9c609a219a5cd351d4a44a5353fe7f877d8b924e7727ebd19e,
  0x2d72fd321f65fc04cf668cf4b4b92fdfb3d06321e021f2d1678cf26444aa44499ead638fb5c82fcbd7f291425c8c740da28b86698e6b1fdf6b106b5fa2f0b103,
  0xdafcc7358bf679230c72f9f26b6886b1fa669febf35e830122a3459e43501455ae7f1a21fac13e62a1fabf40ccf31ca4ab450a2e4a9a2c180a242fe026783ee0,
  0x7fafcd10bf4fdf6218fb1327
           ]) (by decide +kernel))
           (br 69
            (chk 8 5 3 3 5 14 (p512 [
  0xabec1238a110a1dd7350b1cf5918c111ac7324d7093a95133fd8e58daea17da9c4048090a2da5ac12e5f6434968a714f2f60beccd40c508a7c064e86c8d9e9f,
  0xb797202334fdb28349829cc0692fb1923223bc052950c8c4752995a1b15588fb15f4ae5e869aea13d4c190190aaa7f569312b4aaa96abb253f85b1c29a166b8a,
  0x6087fb05f67f1ac514d721d8258b3c358817da4643430a4f011f29383230ca486901274d6852be29a57155281ac
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 20 (p512 [
  0x9538628fd7d94ea3324c70f51627a8a53fd412b72f4f63adebf4381cc5b1dcbd6bb04a914a5e887484e6668cd67a841ac33d016699c42a9eaebf22a91c0d3e7b,
  0x2851f4a9cd823d58f2119e6b8bf1015097e896098f1518e2fa90b1cc1172750a1609cd7e47c80a1a7cd35f6851211427d9fca3608fb3258e3e59e9d19e7a972a,
  0x35a16c75f88d2545e9fcf9162235f235d42a306147cf549d0b518bf49cc73f8fb39894a72a310c5097a7d99e8f9cc649f7274a91f1bcc92fc7ea8512c117e2fc,
  0x86094a7f13dfb4f20253bfc11cd67ea7e2ebf0fd968430fa4cb050319af50b97dbf5420fb50a46c1468448322f4f94ebed0b6390d678cd3148aa02670cbd3cff,
  0xc285fa85113608a599e85d8e5eaf9014f5ff211727c901638cf60c554e12cab8336ab2f48d2519b418095b858a5474cd8ad8cab9012257242c80a1b4b5751560,
  0x8a7f0b06f10135d3eb68587f290de80a9e608894a4f935a1715638509f213c611deba992043b97a4a4c50f54244df2fd0f5489726087e9827549697451fa679c,
  0x2a7eca5422344321a7a886c18b8ff35c449823eef231e1a7c9ea7ea84344f963a354f231013fc80b34d6818fe454f5404ce4bc3592f0de4ccc44cc860289d6c6,
  0x8763bec405ae40481b5cc70fd31d9ebd1a24aaa463ab51a23a4cc04c514f12cb9304cf1fe02d718e67c9c1fb1d2749918e6795a9396d79809f31504cb5d2780a,
  0x4d5fa8ab5c90b3c7abe45c9824690d3465a304a71fc8711a9a902fd5081be034f0fc3bb2e2034b1f8a7c04de6b01793b0193abea70ac94b5ba7a7e53ca480962,
  0x10d1257ac2cfd1fb29454609fe
            ]) (by decide +kernel))
           )
          )
         )
         (br 77
          (br 137
           (chk 8 4 2 1 5 17 (p512 [
  0x891586a5f391ee94a5f1d13f296221fdf2ad7da842a6222fccd538a7088d2d6e5395ac72a4b18f8c7092638c788ade5225ed12525293d47d8254c4463be53ac9,
  0x355a3dc4e5ef111ef0d8ebec7f86f5b91f7ea2a8699e2dccf22e2233ccd1f27b99f2b1467ba225899f1d19b550f788a2a7aa3b295f8f72a42dca9638cf2dd538,
  0xf20957cadcce5dcb74f8a72721eea33341e5827b99a45bc955388373dc6722d3ab71534fe3e7ba2a86b1c7ba2a7eb3d222dc2449d7c91186b1c1e5293dd9ea93,
  0xae4f52c522222fd1628ebd5253ed54688fa3457a4765a4adf227afd31cf788cc4988f57c91540cf760a7c979ee6787bc863a2c48ebdd228ac3433c8d4fd03889,
  0x4450316f1d1fa4acb133d727a867
           ]) (by decide +kernel))
           (br 129
            (chk 9 3 2 2 5 22 (p512 [
  0xd7fc7c609ee1fcf7638a332ccd35cde97860b252332c8d28cbf2465097f0d455012462bb1e16334bf31cd7438cb3250130497afd3e2c4a93f4cb2fcc7455fe99,
  0x92b48d2f6494f0e66f20e405155b9ae8b6086bc54f754a7c35cbfa2d11a4a9e8a9fa2c4a99ebfc306be969f67e8fb19265b34c73d65e182c927e50b46164b4f,
  0xb5ccd50c8c202b7c8cae358c131e16c93e8a13ed0b1eab118242ce689216a7a46d71fcde7b1117b880bdcbf16e65ae4f5978bf4954f85a1c54c7b8d746943238,
  0x9a2b79f93f0d791d34bda7c2c48d0b6386b4b8c712ed74691d256f53f5424054f35d3f11d2e6beb77d8f71ae5694a7a8a31ac9d4b831e02892c4ca23af7304a7,
  0xcae7b9114adf62843351d7bbee5e27a7db34d7080c74cd3d480c96be83a7af71eeafdbc338873f9187525af725aa6b71a23d4a4a7ad197aa615c9730475ab8aa,
  0xafc1d87202f735c52ca125
            ]) (by decide +kernel))
            (br 125
             (chk 9 5 3 3 6 17 (p512 [
  0xb9ae63a143d9236396e57e3a3fd5abd16e638ff45e962de5e1ee7e3dd0f11538969bcd73fc873fa8c97a2a7e85ecc4cd6397327280add3f58d460c153d4ce71f,
  0xde46c709e4b88083cc05fa60b2f6360d6e30491a9697adca79edae2bf836388ea62b72fc12d12f1db998c7b5bd3c25c855bcbc4be62639ae877b86f31c970f95,
  0x24646f95e845d2f4359f53097808f75f9af235089d33d3d3dd4596b34668ff19a3fd0f0123afd6794e4048e94c3e57a508a79fa9ecd0fe53afc888a2c466292b,
  0x5b880d14fd1ef3516348ca780cf42de031d0ca3cc350a2aa92c8c23b2fa98b955646fd0a497323318e69112f0f68b9cea606348c04acbf6473114521a8a9cea6,
  0xd3e5fe97145536bef729e40583564f7b1929406aa28b119cae646c1088b5c2f4b967bf6a64bc98a52fd30460a9c2652f2c515869eed791aa412f3e4e6cfa9962,
  0xe4bd678cf6b8bd214bf1f3115392f1acbf4bd4ce65654f0d67360c4c67aafb07170bf1925fc44369fa37af4e6a710a53dfeb71012859e5b83793dbed24a16b94,
  0x1112031dafc8c25e8b9ff01434f9678f95384e53d4b69e7cb3c2
             ]) (by decide +kernel))
             (br 145
              (chk 9 7 4 4 5 19 (p512 [
  0x1146d78a84fe3b4957cafa1694cc54f19eb1abe68e3aa7a2c9f8d72fd46a7888cf4fc1fe169fa655f27f4119f4f19e85c9497a7e18c7b234bf51a9c6bc561ac7,
  0xc4ff08c484c19897abf324a79fea0a841323d5099325808cb284c97e8ff0da97325ae2fc98a5d3f142285123cb345e9ee65bf4c98e901234bf1015197e66a3aa,
  0xd12347a891404add05174ba3a476e6b70deb791daf91db9afc346721174b6725fa03314769211d5bd6e8292a84d751bdc25e3d9929ccc6162647b2f5fe1124ac,
  0x942428a18ea8dfa40450b34fd19b1d196d78aa7442d966788ba3acf7e84160894b04cb6487ab5c6bb34cb22afd50aa42b8a73456e3459e4e531536de3e55b838,
  0x180911435aea360c544b8bd32c48a3a58942a30bf659423d94f218099220294cc5f212ed7324bf11aa117af9444f52162fca18090b4062242d297ca8d822aa80,
  0x507d80a844bca5461434f3d44ba42cb08532ca180a8d9ad711d4fe9e9ea1a32cad494808b1af52d4bc345e962d719357e02a1668a4a4a914344e59a7f90d444a,
  0x28e8b725acf4bc35461464b9fb5b15c4cc2ca787d2fe025ca24b16588b32d77162202cf32d471720253d4585c1d42cd2524bd1a29d2e1fc975090114da4a5d2,
  0x154ff265430160a8c7ca9e92a3a29ca7a4a53886b733d22908c107ad2602405f2b70f942eaa29c6b45e024c63abf04f57a7d809ea3d5fa33c5e9ea7ccc62e972,
  0x4e52264a5c8b8d6538c63d8a7679315b82e642a0c053d19e53a64b14881f52e5397f018e97929b31286522c4a722244afc7fb3c5ba2245cb75f87c9fe5fd252e,
  0x1491b4733245fa9c24b016794e6496f0717a3f92a29cb7
              ]) (by decide +kernel))
              (chk 9 5 2 2 6 17 (p512 [
  0xbd4210afd3045c9fe60c54f74cc042443d902bd32ca11fec7809ea30e63a2f017e93532ca1202909a250adc7ebfe823450b4565a1fec733d5f3dd2d88c7546bf,
  0x53e5e5ccc53d25f217e92f4953d8685eb34c113d8ba16339826f0cf5398e7b18effa58cb16b1be6297b16335153de92b729a7ca227b3fe822048b96e7ba2a7f9,
  0x889fb6519b2919f3d31c7ca1a9087b63c2c3e65ea785bcbdfa1130b3f4f78b90b86898bf4f93dccd8ad8c4097214e91204b2205254f4d60b245d246d608ff638,
  0x95a608f93fccb8ac5c8f86bb072f53c963dbdc609ef0b5191d45c47d0d1bd223a8d18eadc44b1c67b5cc6970f54b47a8eb635b85729c53a52b760996c92a64c4,
  0xcf5444fd7f848be4b93fcd75b898bdd29454f58ea8c3456e3faa6669967b98b1496395a66d2d1d51c2c305078b9962167ec5cd1306a606bb3dfa8ab447ea728e,
  0x47d8e66d4c8b8c13359e638fd6b9311966098f0d3f4d7a487535d3231
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 145
           (br 79
            (chk 9 4 2 2 5 17 (p512 [
  0xf94f9282fd827b9accb4c87f7dc04a0a9e32cb74697f210f7af8cf2c4bd3ec45464f41c602cf27b6322292a96f70f75f996975dc33cd665c1c57ede7badd1703,
  0x9c2fcd74898244a343e8a490cbf8ba5c60a5a42b3c11acb2fe0212e5b7cc541555fd251d8099e9d1ae56ac5467bb34a08b1889922822dc059a12e2346f2de825,
  0xfa8b9d52252a5d9ea30f2589724062e1725f1d52e7c9271f6294ae3260f3d2227cc5552cb0294a613942430a697a2c970b92fca125cd721306fd808fd455624,
  0x4ff9c8fd30643010f75f8bf4aa747b8d6304f74bac43f69e5bdfe6bcfd8ec556e405112228d1323aa5c88c5449d2e46a2a88bddae16cd72149388552afc2d90a,
  0x6be5bc7c972a68f52e57af71eaa6a22c11ee68a2a5bdf2244b980a664e2927a99f8095af724e445eec18b87b1ccff172fd0b63d6722e63af718a314fd575823d,
  0x33d3d2c4bf1232717eff25a5090a5baa47e8b6246229d27a92a869887aa650a23afd44
            ]) (by decide +kernel))
            (br 107
             (chk 7 3 2 1 4 15 (p512 [
  0x72066694e991828d29e5caa654c25c7f4cd3f1e9f9ee1a1cc6b2b44b33c8d1321fcb11ddf646b062e4a51729a9e93a46ab652c0446c34f50f546b341dc0d6ea3,
  0xec3345f58a14a0a4e9fc0ccb4b8c1468c716cf71ee7f9dc6399a5358289508c10cd80a06206c13dd2e469edea5dc639ee49f1f290c698242a5da253b3e22222a,
  0x404b940cde970a7c0cf66587f9
             ]) (by decide +kernel))
             (br 91
              (chk 9 4 2 2 6 15 (p512 [
  0xebfc5ca029f901435316685c9cd637bafc88a1a0855c97b01455fa57cb93d4cf7b8cf1a2733fd2154a847d89fbf4a4b3602506625064217cc72a50368a5e3aa3,
  0x2a4c4cd63c069e3d467334f9203731ea4c4c72bac1dde5e4c62f5b1315c9170d75f2f9fefb03b22eb67d8b9224cd524c780d3ec63dd1525aa79034b4bf4d2f45,
  0x4959a63c049fa72a1b3c5ca9281cf45954980c549ebf5fe2cafd434b7bd50b1313d5fa97931336ea4355d28298bf58a5744fd7ecda487ab14c133642292888fe,
  0x1ea20691af9394065e2f66eee2b73928a6699e85cfca1abef71393350153cbc62a626689fc057e3c9554048baaa80ae5439f1424c7377739850deb3927ea1921,
  0xaa518e4059a8e86f52a747faa463835b34c11961f8de9e197014b5fe633ddf61faff818670bf679ee233163b3997385a2c809033f5015c8fb4959a0ec6b3ed01,
  0x13a9097c8e91d1d501669ac4b9922749513a8d15a8eac69766846d3d833fd8e2b47e8c78e95
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 18 (p512 [
  0x35b259bc7b42c85ac629e8ed8e027ebfc349125090b7c8fd3e652968a14b54190b349686367a16a507c8f944b34a537b2c3fc6329e4e4fc2e5f99685a2d2ec7,
  0x4e1a2aec042fca15060294b36b74f22a8696316d9a2fcf6202489bd9e7f850c04f929267a448aa727ca62ff4454f272be7f8de7b87c9fead4691d7da95463442,
  0xe5f1537b2d0b4590d2c72f19eb1915574cf0de5ecd142978992f4c5cbd5f3f54e67bfc9281dc8931a848d7fa5262cd1858a167cfc88a1a4351a0bf80bfcb9b35,
  0x3014861a4a51d7e91d88b3d46a7014b0142ac4a70a55897e33d9a7b853ac4f731a84528d156cb49ca9e254f752c440cdf64687db070131853df65f8ff0129e53,
  0x349d5af751a0e859ecaf9fe1d497398af9ed113dd7e57c609fa305731dec606d2564ecd3dc7b99c81808f7568f78e9bc65cd63384d3f4f6ff17a508bd6084294,
  0x53012fb1167a4460a2265ce480ab62e085cb9acfb0a9e5e4f012be90c747ca02ad20256d438ba3a405112029752b3deea315a608fe3048098266bd41cd278087,
  0xbcc050ba7abf774b86d282bf18ccf06f33ca15f962224a12c52e25d72cd1428894a4c5153fd7ec106b2b69d2c4de3182fcb9809626f18d9a609432c63f4cdbea,
  0xcb6686691acf548948c1a535b808fe6f0de9ca024048ecf6087f1330b0fd1cd638e9822659a183017fb3c404c10ea54901a7a64d167901264d137c9c6685e99a,
  0x19a7ea73173dc808a95c9ff03678fd22e93b3d0b24217256c04a7c2cdecd65a5c5c9f288941446aa262f52742f57ecf2860219f014463a1633d6026f14f80b3c,
  0x9112c33dfe5cc5c2c5113d4b93fe4f0342c5144899223c5c65c1d4224e859bd5acd2067a8913f4a5c0d9a85bdc2c67f94c73
              ]) (by decide +kernel))
             )
            )
           )
           (br 150
            (br 133
             (chk 7 3 1 1 4 14 (p512 [
  0x61eb2545cd121a7aa2e979c87abe4bf1ea66c5d113455a18ed14463aa309d5b8ff4b86698f631fead4741ec87489438e8bf56a85468b22e5b8c12d2b735d16c9,
  0x12545c7f0a91f31739a06970f92e532929a2345173354217f25098b35f25ca431722e50b46c
             ]) (by decide +kernel))
             (br 95
              (chk 8 3 2 2 5 15 (p512 [
  0x1946c108b43b1e23151fe2227c99acf111afaa67f8c53fccdaaa7c458c7689731d1fe67ab5467b1f67c99a7a98e444b93d4555f2cd31d5a3d4d18e95f32d9329,
  0x7245c45ee20651c45213258b650aadc4ad518fd7f860d065e28c5788cf422d8216ccd2f4cb1633987929546ad12758cff3054665a7c65cadf24f51d14a8ea748,
  0x7ca8ccb9791716e838d1146917eb3c304f551b146598224ecf51c470614968a82fd15af922f1104bc5cb77ba22cba9d6c495f290a2213e4b4ad16658b71faa31,
  0x649f291c1a2c5b8cf45a2e9d31c8ba22af85cc45218e8a12e46f4855aa303359e7bd2531518245fa
              ]) (by decide +kernel))
              (chk 9 4 2 1 4 18 (p512 [
  0xf63ef51ee274cd398c7444f73f516172b999e52bf4f526288bdc2434f7eca54629ef731d2f8ac752eb710daf8766b8b7045bd49d5b93e27c7baddfaa96598ec9,
  0xa2731f632d0320663bfe223fdfa8b1a23458a2245fb18b9344f93367256c62bf4f927252bdd3ea32622622f2b451996cd9c8adaac348b88b45d8a28c8b45e523,
  0x56cf797a3a305fea319a336a66093a19a894a546f918e4f94345a263d8f71ef2f455470d10e45a2e3dd463dd1f1ee89a068b978d740d5394bf5f60fd334de445,
  0xd163e53268a8c1dc8919f4f14ad11bd4645a5e5ec718e4f8fd4a51110a7bc5d250b9379a26bd24689293dc897ea2a88c754618e87226819527b93a3fd8e8b1ee,
  0x91ae9392952d527b93b11454529ae9ac359e305157fc0d16970f934488a3a5299a9722d25518224ad494fd3d63e24aad4462aa314615b838aa268b7f8314ff33,
  0xe51d7eb448a867c8467be61a23a9f112cf7ea646bbec7e9f28aa827dbfc53c56a1d837b93e6696347460bfca533466c359f17518cd0ff1b4fd32d9f431524f52,
  0xf560996669faff50a8c4e8d1242345faa9678a50b62e1a2345fa8f8de86932505114faa4878181bdfa4e94566d4ca63dc1ae5cc45ee7a8a54be061eb7d2845cb,
  0x43a1af73365e7f85f1ac7ba26cdcbcff6b8f6484f93048699acf0cd679fa3f5af170b96598262dae0eacf1ae67a1c7d97ab9116489ed8a3dd2f8ec44889153e4,
  0x88888982cf32d170322e62a067e93a7b92f45c7b9423dd035c982a92759e40d96fb0c6c18
              ]) (by decide +kernel))
             )
            )
            (br 160
             (chk 9 5 2 2 5 18 (p512 [
  0x635ccd47492a527da3ea32521531db7929445ee3dcbf5bed68b5b8cd18363b2c66a8c6493d5fa2a7ba7c548fb28d9a898cd2a4a2bdcbf45ade5e22315325ff03,
  0x28b7334f71ee4f96f0d548939275899a5490194c5c66addfa06b43d4cb7ab645dfa97852c045be4efd1fe2a9494f7ba8cc707f3dd47435f8c514d92cb2224454,
  0x7ea312e11f51aa6ff63943306a311f51bfc8fcbc3e52245add9a111a7c5d5f15b47dfec70b156cb74be02cd9c88099b2f3fcc719a4e52e4fd4c518b7669ef63a,
  0x2fd14ec13785ca3ac1d8d5b1834f4f8d2a9a6f10aa54d51193c5c56d9a608bd22a80d6d3e4f52914f66c0466983635b98f2f1f28891d4942454ec7808fd9ebfd,
  0xe93c04d12be3a983112aa52df2254a18e915304cd928f74f642474a787ed3ea70194adcb18b9292cd3f60233515434fd8e88094a8ec55211f256ca780b34689f,
  0xaf4f7eca56e435012027ea148b917c1c443f4cd439fea1060b5d3935a0229f397b86bbf4f74054e4059ab79798f57cb7a9655539af9fe28b01304f997ade3e29,
  0x4fd1fa88a9c60a7c7ea1e2e444638a1589aca72d6a1c0454a3b3d0d645e86f70c1a7a967f98e31d0e11da7bdc2e4d762b0543392029e8f9a59ef252727c9821,
  0xbd013dc56cff216868993f97a9c5ca5e7f90a88880a85134bd9a7bafc5694980a22c70c7889ee668f74bcff0c19e9ef1189adc293014454e33549445ae9e89eb,
  0x1113f4c54
             ]) (by decide +kernel))
             (br 175
              (chk 9 5 2 2 4 17 (p512 [
  0x382d856b34c73398d6f5310354a7df621c5b9034faa4636492b2224bcc7809fa5899f550a327e5e33466a2ea3439fe3dcc710e7fa8e86fb035aa60631b2706cb,
  0xfa8c9499e7b91115ba9c04b133eaa19f432dc43a8c589fe1fe81adca3458c70955b946cd0f747d465b8cd81a448b96efd439551ef3940c2856f0123afd4e98c6,
  0x1d5b91519a7bab4609faa794516efd45d13ad88bbe4909f681b04c794d545c98e55d1545d3f4b182a59538a9eeb5d8c67a521aca1a6297ae47fa5f11435f71d5,
  0xadd3e445157fc0ca1b064e63e29517169236227ca7d550ae98cc140ca7bfe227c91566ce447df32523e336732f1159cca4a1856e9f119ca4a206f797881cbe53,
  0xd0c4bd2926230653111dd6e7fc4c2e6aa475ee4760e4385f9f697b3497b0452c8ed559efd097c059a89c347d9ee5f983115b85fae52e19a8e8a921df6cf1ee23,
  0xa70cc21d8e7b8b94745c9e47bafe222c4a73dc9f5085895a2b4c6c72fdfe3dd5b8b94b3dc639ee4ec44cd5b
              ]) (by decide +kernel))
              (br 125
               (chk 9 5 3 2 6 17 (p512 [
  0x35ec910d652a7ea3065ade729abe44bc9cd3692928bf8885360288d0d9e28513214669628995c998ab04445625f95a534794d480b34c64546b5194989b1dfe8b,
  0x4328e2e2fca340ccf97b053e53c359ee32e9e3071f170cac1b5e3dc5cc798898e5ea30cd97c0c4a4672a4cdadc4d6e1828e98e7bc444fd4f88c0ca1e0cf616f4,
  0x6332c659317b8fe17252bdccd8ba8c668a92587367a9c12e738ba5ebf0c6c74390366c632268192fcd9171fab1a06cf25aa4889965f8f78ba8c9887929e938b7,
  0x399ee6698e5389d3348eb1ca731943c18a918cbf978bf0a54d59e6bd25112b6678a6524a132cbf4b9ae19a335ae632fd4f430fe285353348532cc6a38b8a9162,
  0xe45cc13fe224291360d7ea714994a7a60d9735889538972b6c1a026b17aa5ab6a7608a494f016696b27280e5e3e406060659cd3c40cbf1d4c5eeb797a8ca78a6,
  0x2d356399635d4e3fbfc2e4c6c1823ae56e2dd4e3fc5c7b9fe9f43818d03a7b06f711fadb341e48532d114f9fe3f49ea9a549faf744d0ed71838b8819ad3ebf10,
  0x971f7f8652b45889eb04fe4051153b5c7b833428f94c57a52d5b17d420c74f3066b659bc9a949445ee3fa7c2fcb9a49fa2e294ad64894b4f7b94eb78b90103dd,
  0x2f326069f27253d1335e524e5318e94365c9ca9ac1334a197749d43c1c04bb8ada1a4e5367e5344e69af92869fc462aa72227f23b3d26a4e4c10971ed8e5bd36,
  0x8c2733d8747d033398c56ce63fcf98a98ebf1fca9a5e4bcd64450d40c689f24eb3c438de294f9669fb1706b4bd9e07616a6b176692ce6334a91526f58ca6971,
  0x12f0275dea615b153e4cf2d8cd33c9e
               ]) (by decide +kernel))
               (chk 9 5 3 2 6 23 (p512 [
  0xca222232744d832981d544058213b0b315015b92f4f90b27e345113f6526294d7badc5ba7c88bfe9621cb728a4aa428689ed4dfa16e9714c6b9ff03a5aa596c9,
  0x98c053d5198e58bf596264b9345111825c8cf2e49792767a17014c93d2dd0b6889fc064aa31016790d18266c044ccf65e292c18889ebf5fe406168b24a4c9a25,
  0xc2d5b37cbd8e17a9892e5289521572525430144c67a5e8bbe497b1d1129228511306a6cc52780b065245d432a64c53d5188d1cceb012c651a7434616a1b1c3e4,
  0x1faa7c44534ff8094d4fd5b19ea6a629ad8d82534cf4fd357ec86ca1e44044fc5cff335ea5ea64656031d9e93126226af92652256bd492d95218593142d5b0b1,
  0x43d51d7ec44205f2ac94d5c92f445837e95b60cff19b2f29f4b60cc4678aed24b9989278e92114331609114c4b97ed1466c9433ea697cfe024fc67a4af919b31,
  0xdc96122c1335423fd17a490b63c85463fd274bd976309fe0ccb81cac688c126522335f206b4fbd445c7b48bf58a27ccf12756cf9a4a9e4769acd15b1eb6390b0,
  0xf667c9c27e5e67d3d46859114bc94aba4ca1c334bd97a234f818a2a62a7a7aa37fc047fa5e09933df33517252aa62859a60c5480cf49393e6399b2525ea7cc42,
  0xc73e4cd1536594663ca465947211113e49399a60c554619f21819ee9f10e262cf4bd170ada7d3a7a8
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
private theorem sub_10 : ClosedState 218 (0x2000000000000000028000000800400000000000000000000000000, 0x22002080017ff000000000000000000000000000) :=
  (br 139
   (chk 9 3 2 1 5 18 (p512 [
  0x14a7a0a32a530423d4380b358630cf9196bf3dd1122261c1461a0a88cb62a5ac62d45316023143bbcc537c8f952d1c0c7014f5f23cca13162a14cf34ba9da6af,
  0x49a2c544151d406af3d18a3dd15b1a96b594c80bcda6202d350c988e6ab33d96ad8c6a0af764d6b3cdf61cd7e970c52ade63dca9ab6976587ba024bb2d7e2fc3,
  0x79be47cb1a9eafb055382d6bf4383bc155644c434553e4c51558d1c44cc34553e5f956cf31a568c698e027c8b98aa9e220cd2fe2a4b5ee9ebe54ad3062c04989,
  0x44c29be4406ae7ca9296e4cb1845e4cce51ed6f74f842a027cd5d6b0c65ac2ea6a5f101ab8ecce4b4a69f2ad9e2e479a8450ad6ab98c98949314fb11aa133957,
  0xdee2327f9861deb667a2cf71eeab19aa19e69f54b2c0da7cad65abdc6b5c85ec04f91f31320a7ca450e18a3b89ed24bd55e03476181cd0ecb5f94555caaa6305,
  0x2552a71ea4f4f94462ad77e9cc96bdc0f9a4a2c3e59ac3a1afc52e2aa696245553ad85fb0cb94648cd6d9a678b99568f4c49891e7306358720b455a9728f31d0,
  0x6306b8a8fb4554ef314e62ab6ab14b508a57e850c049d19b2d4162a454a562b0c4c882a859acf05ad2cfb415863449a96a9ec04a910e8aa0a9e8fb3
   ]) (by decide +kernel))
   (br 101
    (chk 9 6 4 3 5 18 (p512 [
  0xa628f8af14ba4ad54f7e8d352d2563bce331525a8c92da385b2fcab47c8ea5e0a9ea0219c90a72b93fc5589d2d4adb2c455220e98ae49d242a92431d4d5eecf,
  0xa661b34a3bdcd1116c727a2d705a7a6aaea22d318630d32838ab30e22b517261ab227cab30e22bf14f344c382cb66222cd7147a9abcc35d42ac9fa39869ba645,
  0x379082d4c75ad2580b4cfd25b4328e82b0e2250c4156a61d15255254b4d492949127255593e4dcc7a794b61c46a62d488c15371430e649d4d56c73dda230c4ba,
  0xb949d153d82a9618af3145a7a7a474b95a9594cc1492a0aaea6b4b1a6bfa39052bcfd61869a862e559266c30514550c2c56a5753361829013f696f310182b0d,
  0x9622024051661c159a28e8ca828fc15071171169861d2cff4153d2c50720a83b4c61b356a314698a1bf52d88d1c8cbcc5fbfc50cd3a39e67fc058e1fb477bcc4,
  0xcaae64a247993e4e51955a962a4f6fda691923b0129b4b34d4a1566195e69d6e225055b1ee69c7535444699269f0b527ca4a8266d0e9a80bcd2f1f20a908c38f,
  0xc888d3504ff908d3a5b145f9e6a59a6b152d1c66a86908a520a669a71d1e7075890540cfd62cf4274b5808528a5535571da3bdc52ce67b9a630f033dc2d632a,
  0xe6484fd28a7eab290a0aa1838b1232cd4854a34d0520aa587eb0f5ea11a67eb16b7011054996b6998e66a3240c8199a7ec846ba254915ea598ec5a68cd126a15,
  0xc3475213fcc715650d
    ]) (by decide +kernel))
    (br 138
     (br 169
      (chk 7 4 2 1 4 14 (p512 [
  0xa8da62be4a2b2a9296b071424158a416636b698f951505334fd14319232d13055e52c3d9194b53aa6a6f054d482c758ec31f2d798a4c58e52c8cb1cf755a6b13,
  0x2a6267c1c80a4a8e9019a8a3a8ab92bc3051ef9b2959416236b14f23e0a4463a9f29658d6a2b70551c4f1ac2aeb2a5a1c4ea7c82a9d8247498a8b050bbd2d9d5,
  0x29c1da4acf28e8ca9a28f114c6ba1e50192a3c5aa3a8
      ]) (by decide +kernel))
      (br 136
       (chk 6 2 1 1 3 9 (p512 [
  0x5ad2c9693f83a9229d5ec1121828a10bd0ec715e4858e82cdca5afca588bae9056789315d82ad37f2d28fa385ccc498da5354ded6d3
       ]) (by decide +kernel))
       (br 142
        (chk 7 3 1 1 3 13 (p512 [
  0x67d97e67aad371a67d8abdaec63eca73141559aa14e89e99b6b9b9475fb0ca1ae65253d415a69b93726e82a849ba6482aa4285a6b961c8431e0241490b1d86d1,
  0x15a51cfb50879c7cbd5c94757b4c699f6c70d3a3afc2bda
        ]) (by decide +kernel))
        (br 154
         (chk 6 3 2 2 4 9 (p512 [
  0x1694b69ad30cdb09fa23f614f69a5acfd55c7b55b0c34d13566d634d4b4b69ecf14963863d2d3d296acad250be5a64f4a4ab34b0cd69949a5be56a3065af3
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 17 (p512 [
  0xe92d5869e464a7be52d61abe8e23ea79f71923e3dcd3526c2c8ae230cf734d521871f2af215c56a5d54950862a4357514b5608ab2d4972fcd31a6a157be69b59,
  0x7ca85e63e64ad331a5ed75b9898a4acd4f6c2584a130505a2af47984eb04f734c92e65f32d2ba9e8a920290b145c9225fa660a7baac33696aba5a1a6a5bcd21a,
  0x12a4b5c1e8a1f6c120eabc04abbe67a6654528a9ed754f2329e97727c964998ac3578aed2c1af05499e64158efb3328f8cd7cb0cc6a7acaa9e59573189d1c7c,
  0x8a13155b15a50919c5d96d6d357d1c2c2fb56e62126646d667bcd5d32ab59775aec26296b8cb0e7e17d4fe62f32636ba7861c7d570cd306caabcc68615a5faaf,
  0xcd31263358664da6f95f88f47c66d2c464c730ee6305051ae61ad696f311914262b1cc179aac7c9872d0c34395d828b57c9051e6968a6f9a794b296f94b55d92,
  0xad6c186a5bce035d2925e8bd5852d82942292c51f662a9ca6a9296a85f3690a93e59a528fb4c572574f9508f9414b95e85e98a50d153db9dada631cb2a028cbe,
  0xa9465e6335737dc158e3cc30d827bbe65a52c5eae4bab34a52fea4d3450a03251524163e508a1305055e8b2be5059094b2965ebe42e63e5ec156a4158f612eac,
  0x7e9f6f32ac7e87b7d95673538a72ad9e3ec4ead49eaeaa4890a9c8779b04508a4a96fd264cd8ca2d860b17da9f19121a4ad4335f62855d55e96484b155c04ab8,
  0xb4df2cf29e3e52150d1fb094fab98f3347dcf525466fa50cb0df4a1c8482a2719156aed5d2655c5ed457cad361494abc66d614fa4c654af31262a5053dd567c8,
  0x25b435153752d5711661d3d494934fdf49ea33052948c9214957544ccd7c857cdd45aba3f6b2ca55ca147e329e866b0cbb
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 136
      (chk 9 4 2 2 5 16 (p512 [
  0xce49ca8e60b2a15abedac82d759f5b538aec14504b5a3987218f880a6e9fdad1d0cf296425e98227eb5c0503aed1c13f0533a0f532a6a38ad28555aec9562d3,
  0x145e949aeb0482ce4675551165595ac3b594b3d505aeb3c9ca3acab16b614c486d6574f53e68ecf262495354397f01202524aaa92cfaeb04316d6102ae95f058,
  0xabd949f89a92556d555d1ea92cfecb6b63d9e186929f2474ad67c850130415f25829f32d0b955949609775ad9f5da38c11228eaba2bb4760849c167301a99354,
  0xd726395261ab460c059e4152d11615b054b556cf4068e4b4c725aaa8b5609524b519a3b3c9ba8f014e88e9434e60acf105a198a6bd1d6303082d0577498c320a,
  0x45fac5fb4733c568a18fa3aa390120aa727c8b286c523ea38ccb590552c734e89f21c6493eaf6294380aac529f25aafdfac317eb598a2865572aaea9f2d1f44f,
  0x5255550
      ]) (by decide +kernel))
      (br 142
       (chk 9 4 3 2 4 16 (p512 [
  0xd6074756c575a6142d34deae55a070118e79a8634e9e689eef50a13350380b0e423449d15ba7a4acd1958f903a3ad42864aa78b1264b95d53f5ac052d3d632cf,
  0x4ad37bc84564aca4a6929eb931c619591494fd4750da5a634c22d86a19b94f4b89fb4d035fb34ba88b6188f2f456547b486aa147da6495077ba06b58081a28b2,
  0xd756d3d2fc51daf80b4c8093fa3ab6ab588798d33cd42a1c053d1e6f5050b4e029eaad4e414d728ed313d4160651da6af1a67fb1c4faae81881b0cd3a3aad8a1,
  0xa86b52a6fd8383f4894fe33054063e29434ed6aba939d19a69c7c7e9a2c5ad8bf09952c068e1225a9f6a1c067ac328ea7aba4fcff51d0529252b0d42a193751c,
  0xdfe41d47a98abb4ccd19a7acfc24e7eaba5c83a9c7e99a7da95e651d19adb1ca194a405fe2029f69a0618f4755afc819e655882a45030aa60d42a1b3460d0550,
  0x1fa64d04589f679c6455ca2aae5399b0753cd199f49cfe0209180c1cf529480a7ea62bc49602ab3d4a5a3b4c295a63d47b4fca5559473e
       ]) (by decide +kernel))
       (br 127
        (chk 7 3 2 2 4 12 (p512 [
  0xb415197e93d81afc40682928a5c854e0a590d1d0750ca3a87032fd262424d48e29c4991cf77320257a874b6192126b0109990a5b4712180b0d16c711f6397efb,
  0xa188f4b4dcfd07b8fa7acd91f466967307b13e3e23a6f0328e8b080a858647d2e0fa7aa5d734d606cf121496027c95
        ]) (by decide +kernel))
        (br 154
         (chk 5 4 2 2 1 9 0x23f393453141d012272527a7b96914155bdc53d6b69b3c678a2b053169b162680a3ef9 (by decide +kernel))
         (br 169
          (chk 7 3 2 2 3 13 (p512 [
  0x8daeb629b418fa0ed319e29b411263e8395b06b4795b1f41c9bb1caf668316631f7eb0c1b4334bd47c05a67e8a5bdcc389882a3c2b34580c1e4a654af3363ef9,
  0x14b2bcb4862ed7454e575678a3a02675889
          ]) (by decide +kernel))
          (br 103
           (chk 8 5 3 3 5 16 (p512 [
  0xd036c1482da6424150129ec730e32464b5c054e29f0598b4c18f2182a274b798c3242969215152518ba2c6447da6d61313143e1d99cf362e9ed326290bddf347,
  0x96b4ccd54892b1aadb4ccd5abe47ca4af583d349097392969a78ad2a47a90aa72328f14ed619d9b1a2a7c66064954f08f7a90b6b44c484da62c0c3dbdd5630cc,
  0x5ad193355d3e63e4dd2dad866c84c19c9ee6d25a8f921819ee4c58ec582866c65310d38f98e66a26f3082dad254f5a6f97a8b2c841e4cd90855b4ccd4ea5a2ae,
  0x516cac1c0c485956999a16b4381c7cbe881b34db1927217b6b69c4c30cd1b2850cb5219295b89c1c5dda640cd312e69d3cd13dc2ae06699ef8b4944668a3e59a,
  0xbaa62628c550d94
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0xcc9297ac119b3180c158e1eccd95a49b4d433ec4151969be57e14f214c5192329886095e52c7d03a2a7a92c0469ad22bca5aaeb4b4d8a2be3228acd80be58747,
  0x32fd34cfb2ca5697b0131428632464d358a5a62c0c8189329d567d860c8489a43316284334c3069b031254fcf63f58219b19bd87ad369e3118298926b5588fb3,
  0x49848a3d5708524cda8b4955608ac12328b49498c04a512252bede65153d484933cd01465f2a720618a75335258290117b1944df23e54aaf698cd2623454f16e,
  0x47d2aa62a1c2d4918fa268f3a8893048f44d162273f3064b051eaab91e899313052a5685094962c4cfb4045ec65f29f17f2583aa3d1904d3381531f5ab351e6d,
  0xd4c468eef4d596aea1bcc2333f82a02089a6926871bec67cdae3ec31166095e5055698839c844c58b130e7192268fb3503798fd29df27d92123e8cc041325aae,
  0x340c55e9b212ee68c34e0b6ba6d6d8a15f214642849390a32cd0c190a0ec716a514a58cd06023455d28a50ca755e4234e634d2874115e66be418a4ed65738293,
  0x215157755e0f3d49824280abc978294d7addca6d5e3e13dbbd054d14d5ad3d82d5d4f53b4c98a4a8c94546682c714189a8a669fa282f9908f92823e5a6579e71,
  0xa0a7ca715e7e9ecb5aac2d71333482c0e9a415034de833d156514a0c65211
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
private theorem sub_11 : ClosedState 218 (0x2000000000000000008000000800400000000000000000000000000, 0x22202080017ff000000000000000000000000000) :=
  (br 125
   (br 143
    (br 124
     (chk 7 3 2 2 4 11 (p512 [
  0x73fd8655b1c98a3280824caf7513b490f3a4a8c9ea6e7fa729759947232ff638498c72b89aa7361368794cb0c2d92654acd5a16c33ec116c9d61966a319d4ecd,
  0x67c3fad50128ea0a4425ab9a39867facc4b4c15184794b5fc7b4384ca85474
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 17 (p512 [
  0x31475ad8d3120b5b2b7390a39bad62329cd168e34e82475415293734d414bb349a8a32756b19a79a3ac628b959cb1c1a663d062a98d2c46539a2a625eb0602ff,
  0x625ed82549fc9fab620b03a39cc5ca5d6658ca30a57e962898a3206918291514afd4163b4763aac51d4da2860c64b934cadd366234cc518252da666d1d37a08b,
  0x7ed1c4e98a5294ef3399011a2359724794efd146f73f89aa9afd132406fa26543051a27bc762a4147f23c61a8ca925c4b85ead69a54c0c3250e94bdd9621c9ca,
  0xacccb3f461915415a622afd54869c04fd5ac768e9f08723e061fb59159369bc534ee43ca44389e4ebcc7ea9a81c748090e23c654610e3bae6add64adca42853d,
  0x8cb34c6987f32cd366923053f45e89d58d465152a454cd142a57ea7ac38ed1c9ba8a2e331515674de9aa08fd40e3a0272cccb8c8a69a73182d8de60ea9118269,
  0x28f69a8c1cd391fdfa5750569a9c3f887202609467f66acde611e494f353a5252894a624c69b05adb4c285fac32024a606b3498a12c48aa02538cb9498efd9a,
  0x74304b5454528deb332e322e33182d3414259a8ccb12ad380cd6c6f30c529d3932ca5a72c1a85fa34c98d856b11e23ce669b0c50a3266866983771ee0258d192,
  0x7b98e81ca54160dac5cd13455fa66894a02a316b44a5ca090152546cd146bbb056630c9766da630d4130e61a8cc19b834d3d44a033146406f1fd67497e9a68ac,
  0x451ee8ccfc64a634d2e7411fa29264bf6b6a6a6f2919227efd94a3a9b929556022752998851ca5634067218f153343de9701a09153f480ca66a2ea80a9a6f0a3,
  0x98cf5
     ]) (by decide +kernel))
    )
    (br 83
     (br 73
      (chk 8 4 2 1 4 13 (p512 [
  0xca0b4716b5cbce2ad303362af947505a3882cf65e29aa31f3432e658a7a69cbcff5f9562032f3cc4bd9a9759ad4bb90d9f88782a6a8e8a1d954914b1d97956f7,
  0x78914747fc550114662e5f3f5f83aa0a4148780cbc7b3fc4065e975993d1f254cfd0161b34404a1669059c949202cd4e61a524a58e8ad4753f16b23c50a02a37,
  0x534368c333965a690f3f29a112b90edae79a2c338da1b49763cc96b8b930d66a90b9458b93245ecf4b19
      ]) (by decide +kernel))
      (br 123
       (chk 7 3 2 2 5 14 (p512 [
  0xfa52bd8b8608eea1a7f614e6474910132491a52bd11252a46a1475864596569cbc6b8fda48a32928bad6bf34e0248cd34765230cb99948915b97a6a91d267285,
  0x5131a1a8a4062a89c8c09980a8c8ba1a261328ec064b730acc8e7a5ae969f88ba46c3a18609725493ac32ae52bd0ada8d43146304bf3f586698d32fe0255a845,
  0x2648aca4c
       ]) (by decide +kernel))
       (br 105
        (chk 7 4 2 2 4 12 (p512 [
  0x1c953f80dcc2453a27c9d3e8a33ccc54a4ee13f472449ebcc4fc4d394292945460e5e304c5455292958625a14778699322e8523c48a328aa3af322e86ce60349,
  0x5649931479a330118b0d4bc51e4a8c8cd2753914b3
        ]) (by decide +kernel))
        (br 66
         (chk 8 3 2 2 4 13 (p512 [
  0xe97ac15488b2f4406329d186226c6829164ebf4b551c54639ae27e4e8f643a8ca497a1fe5198e6f1fe7b21e32b380851acc0f7012c5665f983499e8c12f586cd,
  0x74a580a7498a021622ecfc5ec144f6388b08b89be48cc044349ea1414bd9053992ebd609192fc44df2bea0a3f9052fd42c14e87b2cc509fc62a2c82962c72929,
  0x8731c51a249129458a026285ca8b735e929a48d740491986a32acfc62a268294523ca9b9894ae452c0462aa6928b13f315724f56a4892e6723a52a7a4
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0x5e6735594925cf6284a4a949121d161ec9544c9106d1ed8689d244aaf436a1d464744bcfe3e5193057f492c42b860962a35e8c70bfb193a43a8c8ba4c059a77,
  0x8d01494892fc619ae63a2628546c10f64c96630cab6b87b4497e28d0efd2023a88ea84995192ecd4eaf4358bd526529e8c131c43af4da18ea1528618a13fd8c3,
  0xa335cb516191a3a143010f71d51b34ce31c4b8e6282a2d243ea66324fc543f64655925a19194965e3346725e6301119618d78aca440545669568996a6bcf5822,
  0xf6d758b349e821d9aa331c978090d45517988611866d0daa307551b3466a5c3f4cd61aa46394643ad463858b1ccd6b93d1fa1ed9aa38095a559f83688123d72,
  0x4f91827cdcc60a249fa9319548d731c6b95c60a8c8093e798aeb34756b1522e8c92330c9c9398ba4630e5f4928aa3a866192a58c9da4c76021bc8e93f3da5eb3,
  0x5afc7eae713608b358c1bd865f94d434b21ed66c108a59b1c60a026bcfc314c26090e8b5188d474fd4a43f50d6092e63d2522404f92027e982bf0aea4c653a52,
  0x651da4860d244ac65054753a62c8cd250d30f1d54ca42fe7e459012e6e6b1030d47498098e58992252c1246619527b25ccac507e478ab3cc8f4595d5347f87b5,
  0x4645d633731458c92f86d24254d29ca64aea931d052a5632a19191470db28bf28cb0c346089252c
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 78
      (br 142
       (chk 8 4 2 2 4 16 (p512 [
  0xa29aadce5017e8ff3454a56c36952fd41652c904bb4cfda2a5e1aea1264a914ad320b03949393f50335d62163470c3adca58e0b24a942a4a5e224a15ec059b19,
  0xbe9230c992c4b4ab6912f4d3949734943fe5e9ba874912e59ca492a52ad4d543012a45f89325d8a4be725882fd2f7ea074980a52d10f78096a6393d19b0191a9,
  0x454fd13db09fa4f52519a92af479b4a064dd453357d22e69a06b505557b358b8f7a3bf4bba46316c34319a3357aa28bd7fc
       ]) (by decide +kernel))
       (br 140
        (chk 8 3 2 1 4 15 (p512 [
  0x252542819495e892a7aa487d3a9af4728aa6c8c80942ad8ab342f53236a064c67a9493f4a53d8a91540c5d67aa4a7297b36021f5fa455031968a88b49bf54ab1,
  0x8f352c509964c47d6b94580d1ca2d6c65a5aad8a8a5bccff17b010bb2935b1cbe94d584a2cfe530322a609920cb9eafa49c5503808a4b1df22cda6a51395169,
  0xc369ca4a28f6899ae6a56a5482053e79be49eac2a4c05a630cd135c4fd45a48aea14b4a4a1582196fd3fcd30d73cdfb2998c5430dfa5694964a462aa92d1d238,
  0x14b5c45267a5e93951587472465ebf43051e304a36b90e149a2982
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 22 (p512 [
  0x74c5a22845998a50be4fd2c4d1525522926997ea11fa524854b58a63d6552662c10917eac451a2e3068ed19482ba84b0b347c9454f4994d5970112d7cca55b15,
  0x445d494d4bf80cc5425244f543a48ff2cd321657f01285626a54528e40a443f4bd448f2429494d6464cc04ff1464f5136197ef910132c91a496a28ef950a5ac,
  0x23e42d4fda49f2bd2622f602856082dbe427d1219ca35f98abd0bf316029318a164691fa63cd692292c74cb2d2223cd32ea1aefda4c04c11225a54932e02bf1,
  0x1476084ccf49cd56472982a4a80c0c24cd73346290a81b08cd22e36a460a5cf6c291a87173fe922cca4cc4cd5e8f95250a8927aa485f966bd32d863f57d52a66,
  0x27bcc4b1a0a9689130ee7392626194730ca57cca5a71705ea7df228428505a3a45552b4c994962091628f7394c5fa3259a48d49305317bc4c2ce723dca39eec1,
  0x56bf6092e0e54b4908f25a919192f397e8cb5253924a524a1bea44a4af4618c14cc159a196a49495ec045ebf56610a5ed25f2514104995267a9ac0453d635260,
  0xc4b14cb34616623f58a80a84c197a30602224bd3047716a60afc3194934a8450a7296c1522528bd122a28914b4999e9011e4a93258b2909e5e873488a3252c31,
  0x30cf72623f652549f2bd31ccb139809ee4
        ]) (by decide +kernel))
       )
      )
      (br 88
       (br 96
        (chk 6 2 1 1 3 9 (p512 [
  0xbf1fed331ccd0bf489ae852cc7b99a0f25aa730d17e59cf50b010634b8fa7f863a452a6baf4559662fcd67b9053f459a2c59b368e295232fe5f03
        ]) (by decide +kernel))
        (br 72
         (chk 7 3 1 1 4 12 (p512 [
  0xd19ab9604b52660228f1594c1416c5496a8b1ee629018e9fc2a86d3ca8d96fd00369946659494d4658b71d1fb294e5051eec99184a61acb31c69cfc66a968f03,
  0x3ce4cd1918aa73292f44c5461973969ae434d0d6598e35ca4916c724e2a32ca32928b196c7a92d3087659a68ea4d9a3dc669ee6988749b2c225a691afd6b010c,
  0x44a7e6
         ]) (by decide +kernel))
         (br 84
          (chk 6 2 1 1 2 12 (p512 [
  0x9b2d3d5261a92cc4fd14b412627eb4432cb366a0a818997e8668cd40e73050cd65a7efda387ebcc9f13ed135e2b192aa35e2a35e7228e8aa82a57e90334e0b29,
  0x2ad1712b0506
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 18 (p512 [
  0x517e97069b2cd7669fb2f0d32fe5e81956918c77fcfe324149322e6b9fecb11966af48aad3490a4da60264b4e6232c550a344d12d32ca4c56569bfc81b5e72b5,
  0x834593251bcc2859aff052c54bd19aff65a1c2658e9727c45afc1fe87519324f97ed3146458875f88769869da5fe93051bddaeab808ff1fb230bf3ca24459a6a,
  0x12645d5a8cc056611eb2a85499fd1c404f2b288bc04c9a4cf498bdd9a404435055ca3aa331c86a8e8e8c99ebfc5994929a4392f192933151b35a739051b2c529,
  0xca54fcc424e0b298ab4c345ae406823d8b914265ab6b37e8d721cff4fd8e2c6a1a624bd5b48ee6cb595491fea48fd65879a247b2b49924cf23cc51c8ec65950d,
  0x4ad89356d0e3cd174bc0479cc5464d56b495412b2a0bcc1ad46a0c5c7f972b493f5a50a504f266d1c7f901518a34167e494f34167b19036e04a5d26024647d44,
  0xf7e95621c7f831b991d2951715638d725e47445a258e24c47a7e55191b4a2d662866bd24f30117aa49238a9919ec659a31e069712650525368972cc4996e0a4f,
  0xa345a4e02414405163cc54b897afd0b9acdfe6b85995cd791cfc32c93459af2f2924fc8b519ae29b2381cf63248d1945d4922aa4cfc41461b2a928b3de62cd07,
  0x8b8ab1c59865972550a6639bc448f222ac71fca3a488781a943292381ab42e25ed663a16ca323a97a3cc9ace922ccc7474a392a840f2b33f9461967b9fc6f1dc,
  0x14a8f8bb2c23c7f0f29f1571d5c993528509967f59bf448e829898a1eca08f68187b34c8d4a3ce3a14b294654908559956311e6a488f52a3a06d809e65b1d5fe,
  0x9f2acc529323156
          ]) (by decide +kernel))
         )
        )
       )
       (br 123
        (chk 9 5 3 3 4 19 (p512 [
  0x95136b9964e662c954887474994dca3a2e7f25c8197a7ec8c8b20a45c91659ae9a94991cc56a2923fc04a0d357e0de4293ea11fcb58f658d1348e9281afd82ab,
  0x79ae3788f7e8cb9c88aa8ac39b8911358a8de98b0d0e5051d0d791cdd4520a871474df1e43a9b292c232cdaa4a9f315c8a121a9bbf5051391bd12b0cc4b58a62,
  0xd32a44a50169c5d2e20b151a264aa49ca0a2d602d34f837894cded634e8f051224c515619a60dac3224cb5cc35130ee3688e2b4a52e5962e4bd479a71751a1c4,
  0xb073117221a9eca54aa6c765e9314a5c8b58b9311ccd319a94c552615d3716a22a2b9330132512a108bc560294ab44c48bb44c939a6ea911364a6a7b618b52e4,
  0xcda2f5292b93e50eee43501534d144c15ac986aa4d32d6616869ea6228d4d4c61b052925856b808b09432952a9b1da398f16cd319280cfc404c994a954d2fea7,
  0x4692146d196b0c06d0148e922e65abf29264a02d398868a0617382a030360a8ca134c304fd344689733161897c35aea920a96ab6729f23a2d9a6d3a6e1521f4d,
  0xf503214fd0ae9e94745e0a80b4480b268251cc94752f0a38e85a98244af503182a1618b53f438a457e4751569c0428d86698c397a3b0da492f20a97a8c5a8fd3,
  0x3b99763114c13f8bd2525ea722ca819dc7f63e0b239bb0c5e8da8194a4f54540d823f9355154363cd72073751881a4651ad51622a45d12bd59503698c94286ba,
  0x689522c6a69a20bd858219644d8c7b534d2a643985c51ca68b67735ede404d72fce65920335338a3afc77105a6b1e5929a405053b8ce7323891973a39ccde344,
  0x2020167362d46bf0199cd46096b5a5ca36991e1cc404e644c913b8fea30cd28d39a1a3c5c8a6284a569a5cc71715a404bf519ec44a72262591ccb6112a1
        ]) (by decide +kernel))
        (br 129
         (chk 8 4 2 1 5 16 (p512 [
  0xe90e2f47f34d6a2d672b38093f294ab1669f93f2cd0562aa4599aecd0bd59ad482b4d264bca131ca322c949395ae7b19048b1cd7949231230d9c92f80b158347,
  0x1bfd9ca7a52a0daf072f1a61527f5c8a9688d124659aa44fb4cc79c8c914a3454663bf69218e66b0c5aaac9f16a8b0f245a8d39156439466399aa54fcd32e25,
  0x3d62c8c5498232cc32cc2456a60a6459b2ebd32e5e99b1d8084fd3db5a862a4d38ea2650566932e60fd43526a918ad3306d69fe5e522470110e4049330e3a699,
  0x86ca4b7a6e80ddcba9939e8599fe7e1ecc79b875196619ac7fa78bd31c488992f5864dd3eb517acd27e8cb06c29c949474378ae4147ea7260a8e6e65ca4869a3,
  0xa0a9f01054a4d6f
         ]) (by decide +kernel))
         (br 148
          (chk 9 4 2 2 5 17 (p512 [
  0x892286ae4c928b01568bf22a86a2ea3203451e69c8ad324c786a02c3035c358b130572f6d6978c58ba269112661a031d508931432d4f49109364aab0d4754ad3,
  0x1696be4cfc655b1510d3e489a3b4548886a4d019c8f3475318a8a6cb5372f582434c9304f925a192b0a453186a3a932c22e5e68ec55525042034528d73175983,
  0x82186c78e94b28c2fcc430a845e9671920a51caa464d13165ac72e2436923cc86d24fe4c92d35d8ac118f1d548a3a3a798f39fae451a0a1d4d78caa5264b4519,
  0x3cc448ff3f5c92d35c8297e2acbd2a84d4365a1fc52accbf45be46b92d13d43196394351d4d3cc244d72958e2457e618b930d66a120a4883fbe5e68518e6baf5,
  0x8c335d8f21e3232ca1648672948730d6622f5d114489421fe2e91a3ac94158aa917e5948ba33490d299508ab28cb34657a2849135c2457e59c5c48c158ac1147,
  0xe8b17e5997b3f0c34be022fc894897530f014b63a404f319e461ac7f8bae42845f97289178d611643c046b90e61a8527190d72468ccfcc34745edd602c708986,
  0x21c792cc524b33ce1c5997
          ]) (by decide +kernel))
          (br 73
           (chk 8 4 2 2 5 15 (p512 [
  0x38e33f10f4f1722e5fe8e9322b2c8d1c69415f251e3251c56a8f19a6d6c9e9011649fa7880a328f21d86165a6a8ccb1c48294a8727e8f6b05cbccc3b5cc62ad3,
  0xfe19cff30c5f9bd464bc662acd097ce52d8693515a508335f2369e7475a8cd2734142c64adc76023e465a1c27cbf2d93d1d5014150f615d4508e280c9428c8f4,
  0xbbace3a5dc4b87725d966b9877310f6b2f632122bf2ccb0a7aad29ef335c828a335e7ec38f228c5b4b949172cb0db051726945c0479850946f35c95261cc4829,
  0x4762aa91865f966294b38ca7e5d61a464cb133054762ab50a32a62a8c8458ce519af0197a5c8289728cd79f9431922d1fe3a9bc854584babb732e75b5dc576ea,
  0x890b9a39e7154044398b0d2924de029cc7421d12528993ce2b19166224c92ce265ca1a2e4b31664398705
           ]) (by decide +kernel))
           (br 105
            (chk 9 4 2 2 5 15 (p512 [
  0x7458c5405551395095c8acdc4c94abf0f34e54254b1d0e19650bcc4a996273194351d508914cc051e32c0bd3745ec64e543015ac7ca72c520262d6c7ccbd2e6b,
  0x465aa6a9e834ab266c5535b0859cf6723163b4980d1c11e024491d318f6294628beff30d8e474a496c2f32c80982c53b8ff18e60a9301378808debf1e662a02c,
  0x2b9410dbe58a18e43a729902ce2ab4a636b7fa8c4ca7248a7c20491304b55198e1f2b544ad24958abd2baa7a3a1eca31dc873a91222e8ca1d1d11e59b34aea11,
  0x4bc4d60262866c04c521d8697d6c8095a628c53b90b3dc195c519021e542548a1798a34f8cb4b5310e260a624f8be0a324638854f8ce524c189a2e13f154e517,
  0x98a15b15a68c58e91d1fea6a24c521d863e65e32c7c93c4b8c33fd171dd12cd2b713b786ade6b1b1ef94c40d88f1dc4b9d59a45d732e477282ac9d48ab150f01,
  0xa69f21c8ca9229a65ad682c5512ff4bc8a
            ]) (by decide +kernel))
            (br 98
             (chk 7 5 2 2 5 13 (p512 [
  0xd48c3facd9339292a1a6eba9499f8bf458bd525a2525523ccab146a11a285026598c4688a33cc55d25422b5968b4b58e23541282a292345d452a692a14b58315,
  0x554919833d4748ba3a40d242ce5eac98e2fc5c8a23c94a3d92e59a8e3b01282c931e8b91355a3a45e025990
             ]) (by decide +kernel))
             (br 138
              (chk 9 5 3 3 5 17 (p512 [
  0x387b45cab27d6618f4929254cc5e67f1865c9495660231c7f798891fd3e99508a122c974041fd8645a7c50a26ab0b531d123cd05404feb313d3a93e80afd0ac1,
  0x5cc71466b98e2ccd74b8d72cc5747c057a15ca49acbf2023f4acae22cc792b8d7015069268949564d154923293413fd058ca24519235fa967f947208ae48cff6,
  0x327c91d458659ad2e105505e691c64b37e8ba86a36be4a3cfd8e4c54131da227a92942f93f45048ea0a98d1dfad13faa49e91e41662175a22e4d73451235c55a,
  0x10ab3056accbf5097a550fe8e9323fd963e60a284d28b808f31169693f4b5422046b95aa1404d22849e898c8ff2ac7fdd45f96a0ff472b5433f0fe82cb5a2c72,
  0x3378ad7fc652e3cc5a94a15d425ea2432d1250d6b8b97eb946662cd0558c57a15d4220461244d2435252449e284a4a4a2ad432d0d223d4282a2cfe2b482af6ab,
  0x1ae4b1869458fe91166618b8d05458e81a8d261a24bf1ae92a10aa19cd6bd808809432314228a659652d44a8e32504bd10e5c9220cf634fd7a3cc7f1ad43010a,
  0xe48529234a845583a5254144967284fed11322f5e7310c29e8b92851319b1949594bd9f880912b92fc525961a27f1ad42791429145a8c4f6823497a14aa32b45,
  0xab27e284cb3c8cb284fe4bc0448d127992f19035286024f6328b1333114a13cd15097a29468a84bd3c92317ebd1
              ]) (by decide +kernel))
              (chk 8 4 2 2 4 13 (p512 [
  0xfaaad1e2e182898ca8c438bf0aecb2162e2eaa2a2632a50b48f2a525cbd4488b1e5231d0d28e8c3a392f25e7e9a4ae08734c34c3c74fe464d645cf39ca8692cd,
  0x48cffb099ec615e7e28d82975e8b31e659a2c97139869fc596726b28a5d5666b9861ec811ac7e8f67f658895ec754221cf30bd2b8feb3112608894885b1fcc11,
  0x5f87551c75193388bd24aac658248d199faf4b8aea45972489174383ce3a894654a28c518f3232cca556815e3a8bbcc5c9ed2e0b9154813068e19cc135a8c2e4,
  0x4c5191ed83491474744395c2fc954be3a7f29245d82639d46a0c152a3b494c4596c66088b30ca332e0c609ec448f291348ad8fea31872f9ca84282a391966224,
  0x8bae4c92ea4e686a5ebc64d047b1398ba3a2ac8751a44639865a863a5d3f688b525cc75f84ba448e9e6a3a94c96585ab5c5aa4463a950a12e3a91317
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
   (br 129
    (br 85
     (br 163
      (chk 9 4 2 2 5 20 (p512 [
  0x29ea79a3ac7a0a0a304b510abb996246d6376785a9e49d31ca0932506722f56a5058e4e847c1482a234160dad66326d1325111a2ae95d2d59ea095e63e6e5b43,
  0x773b91e699592247f3dd42a5252889ee0fc7b69cfcc2a7e7b9054f4f7b5b3ee64e541434679625266a86c44a0a32506aa33e7b0589e6c2754a4a8c15351f6385,
  0xe5d7347acc58c36321662cd4a609ecf3a797f43459c04416429490188b16aa3dd9e8b1424a50d8f95564d4a47cf7678c31ef411ee69dac3d91e47d8e8282c1ed,
  0x63b3d1012c4f66094aafb58f51fa9ec0459af693166484fd50ac682196b3146446d665b3ca2a4301a7c6423d6686a021e6a0a267eda430567054367a23c36882,
  0xe752727ea86034114267a424f521659832f57f17acb6886d2645aafe61da45ae44b0b0a2ce8a34cc1b2dcca296a7ea4355186688429a694946b930ca54c8b134,
  0xf8f8b38293d5754953dea8684c9225ab247aa0ad165a232d226126b32ee2cd26f54fe3e4fc5c8fa88acc1eab3909faa15893d30d7b32daf7b8b311e4f53959a7,
  0x3d6b551fa50875285a24f4b3c39014353d047731525aacefe61cd127b4f6bc61a9e68dfc5a98e31c9111e2fad4f26985c6197a52922638914855e4ea8d97230c,
  0x1667b4c96a79daccb227454f69f051014f490a2699b58609a267ca511828b09a30144480cd5451a3052e668d6513648f5223354f4609a667c069e43432da7013,
  0xcb2cd110fa8099688a84c2ad6304d12d494a3f815345a99e68a9acbb08b34346096668ca67a434
      ]) (by decide +kernel))
      (br 145
       (chk 8 4 2 1 5 15 (p512 [
  0xf51b3ca089d59eaa9c91d345193cec6345871e77332eb79672cd415898b631a259cf380ae68ca0b4f3322a69ecf65a7f3d20e30cc99bac633c4e66ebfd7716f7,
  0x5d863f4a4abab1a0886a82cb9fd6f2de3fb0f8f20e6fa986f28cd19fca448b161229d4b5964d60e27ccb196a9ce53f8090732d3f948453d480a329f0f580d3d3,
  0xf5435114655316f7ed053929e16b11a4a3222c34ca3a7c85499a953162b553e8265e722c4a39fe2cae96f908af146b5a09979cb2c536de15da2535776
       ]) (by decide +kernel))
       (br 103
        (chk 8 4 3 2 5 15 (p512 [
  0x32aabf18256c66d7292aaa791958d4f9c9392fd29a190549519122a33367b9f90555c1c6d64ecfd63c1a5b1116b889ea8e93f54c8897e7e96b6baa9964465b35,
  0x214f56a459ee4b87554ae47aa427ea0291499012029ec6469c854b1d2aa82a7e15343c38c164cacb2c9fa721eb2d4e5a2aee6ea62b456b44c522c9ea1aa9a7ed,
  0x13d13e9e95b19344a29434e6b32114380a7a9097b40563c19014842456ab923258e027bd4c96a3383ac89ec04d11
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 16 (p512 [
  0x39394453fb0a022f665a0f2925b119b97b4b692c30b8ac7655be228ed3c44d6f47dea889398092da4d0411e8fd0602828b0a5b11101bb93f1d5c91156ad6a6f7,
  0xc524d72af15ea690569ac4504bd80acc4d4d194a929c9ea20b1f2c5018ca0e1d459a74b190b05e73d0262b90e296c621cbf9f9414feee21b5d29a69ce549404b,
  0x6b62e7f1f2722fd0547e3a21d1920b57556524049fca5a6464d1252c1a687ec06824a5695066a2452120e9fc048c91d25ca54d53f80ad461946fd196aa91ea18,
  0xa872920a58d0461cd49c905a08c3378a1c151940541ac9013cd4a5acf39ae144659230d9b62de69a9393ce534d608f3415532c51350ca0aa650461a1c9759a87,
  0x244d0564a6b533ccf61fa86abcf54b9412648ead49d1524d557276d663b0d6621c43d4cb39e6c31e6d31a2568a13d5e6345418ed348e84f79acd4a46459986b5,
  0x194b6327e61a22af2d28c95e45a7ea322230d4654c974fd62b526e9f937618bbdbc8396ad34fea74513f30e229aa5339a0c04698cb7ea1a829412736b8c98323,
  0x9a743466e8c93f4663a2c7214766a293352f7375149a9074d539b5d3d8625216b074ea7e7f28634c9d50d3535843afcff6f17e12ed3274d6a1a4ea6222b4d4c6,
  0xaed84d12c282a0f1d5242e537a09a3195895d3458af3242688c99fc6b13937444fd2b8549a38337b0c8292d68a32ae9374648ca92fd2ff116193f41ca6a0e93a,
  0xfd26f5d1a63f6334134454a0a64a3288b1c66d0763c4c64952608c168b14869694655d8e95a20b192b54928af5a08cb68ac4a098e579a6166b9574d18e96b8c8
        ]) (by decide +kernel))
       )
      )
     )
     (br 69
      (br 181
       (chk 9 5 3 3 5 19 (p512 [
  0x32234f29a7fa9e829333d25218269cf533472e6a79a653d47a68d388ce44a6024f5479c9af3f8c8f535c6d1e64451ed32d488afc9c87f9334d9e93f94c652ecf,
  0x4bf2c42d97ec5828bf24c7aa02b329f8b698a127c609393ac149490127da67fa0b55868c12d41acb390a1ad3838c52c25164aaab4cd12aa4fafc4ec1e224a44,
  0x5893a498de5723da72f0a5809ee1a74da3869d545a6838397883d54f70c5aadc541888a5304b18c853e3269c04c579a7c59a86232b34fc5fb467aff0c1949fe3,
  0x4b833566628764e91c9741ca35f9294fc97304404d6498ec15d6280acc5aa828294a2752ecb4387719abf17e6b19b4730e5f94129507306021f0de5aa3d8624c,
  0xb4c4056615d867b8838f644c6b5c92ac32cda607669cfcb624cd31266983b619b43dd870737a1c6993d50c378af1d2829ec6652971260181e4a50e00d12bf13d,
  0x7a4c808a53054d2be32f3a3849b0caf3deef8708e7b8f768ca33794309eca632a0b0d05a3e6c2b87b1ee2306f839825c9ac88c4cb988398b631bd4735a3d8659,
  0x1052b4466522d70a83c0457a0ac534ef72d29f901121599466f41cfebb857acca520258c668ef30b1b0ca3499ee4a44c95f191ef4107728cde5
       ]) (by decide +kernel))
       (chk 8 5 3 3 5 15 (p512 [
  0xf122a09e6588ae3bc8c475a85996c3da3b3d53c48d63aec360a40407d86cf2949ea426699e4ec8c9e99a43d8c53d6686ac632057799fe8f2dec9ac6b9a7da747,
  0x8d5220a80bcd230a568a9e94aa47b4bb3c18d4f30e5ef7192287111624eb24b6274cf2ccc5293111ea5793ac911d2b602a111a6794233f0e4f563aec36462ccc,
  0x2310ebf8093d0f6194ae4fabc4493ea3629fca1848c8d1914afd1013f45791a5a55e3282d94a4a0e55cff416cb3d5a9652ee979226bdcc7f922345054667a94c,
  0x194a45998f21a0a41d4d316c663e8627cc511e4f8aead533011a261a83299194150eee50d237fdbc68aba2fcd105d79a4729589073245be9e122b5274a34ca53,
  0x2468696763315
       ]) (by decide +kernel))
      )
      (br 101
       (br 163
        (chk 8 3 2 1 5 14 (p512 [
  0x9a7a4cac6821e661a3da22a49d2bc3f92f284cd3ce0216c572bd6233d3a8f1dd6a63577214c50d6a12d454973d79612157a3f522cf0992a51a9f16658d054723,
  0xf4f5405113e96a27c87978873cc8ca5290dae9ad307d8899aa510590a221fc508ea9f2524eb3435abd8633d0134680d744be428cd3c2ce9ec74c88cb35392927,
  0xfe4f8fa638c74c8f35a866c04c520262a645793ab52c48e4648c87ba3c47a1d6b8720b6b1395a8a1e1c8eb465a344a35ac9925a4ead6324767dcc27cea809424,
  0x4f6d6a9c6497a7b0513e24258cf52d23f638c89f64d3412c7b2f8ce4facc4793f410
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 19 (p512 [
  0x61775fa95464dc86d350e485291114e9524bce47ad153d1a288cb59e09728d5a8eb3c50f334d192286a4da54da9911a7cb44e5466691e61d0423d2264b4e5ef7,
  0x236b96fb1aae94c043f6034107f8fd6a4ca52b18c9194151d0bf4de9a52bfca0a3aa6a0af320b2f14f152579d6aa33c4baa56f2bc8ea8ecf2368cf41f88e9b8f,
  0x8f99eb95045f9a6b19491d4bc6695e252cd2bd865f5323cccf25c772f56b230b5cba0e7ed0427cf3b7b4e0223a8140467905619015ac8c8f99eff9c8cf247211,
  0x9e6d3a68b146490bf5015292d6785713a80e145790f4d202a514a4c91920b2d5a8d13f4b551b3c3cd3267a7d2f1f15567862c8cd33d5521fab534d6230c54932,
  0xb37618f324680abca91e6b128688b3da230c8cb35392bcd31e6918f3579a6b1a0ca4a1aee2537726b635ee6e698b513eb311e4fd0c3feee334afa9cdc5050da9,
  0x9a18795a4c7334c9122b4a726399b235065f0126e809017990d97897e5d6fb599e2a76f33ca32bc2cd526690e5b202218fe67afc65d675195ebbc8ca9aba5de5,
  0x79a6a488eb3cb899eabd54d33cd35a28a3222792bc294f517a79d65677eaba1a6f3a299b6f246339a617efd232cdb187ec8e9faba08486467f15391b3e721e6c,
  0xb513925d522756b050675496a1a2b52a53b230b155e72a7c6420eb549432b462253e332d1555a8995855931448e42486b355a
        ]) (by decide +kernel))
       )
       (chk 8 6 3 3 5 17 (p512 [
  0x392ea09f6229f141619664e686060ac682a295e5051163dcc4493a6298657e1e8e699470af195bd1f2728fc949f9a6996790d0fd67a82588fd436ae9fc667aff,
  0x4660a7e6b966479bc24d3f2bcef7723e7b8b687619351a7470de8c9a73f1a64858a8ca0e9ac94498c18c9fa9967e1c888d34ca5c649a6132c9016d3a38d33242,
  0xc45424a9322a53a6b0ad88a3a8ca1a2758a2e6028f13994a7a80abd861422564288aa463a94b119eb90a961972af499251f51159b4c23d66579a65a43b96cd31,
  0xc32271923ca31529c8c90eac12be024a51d23f0515ec94e8a3324af62888b0c7d1bc2499b2912913f15cb6a959982478994151151c659f730d633d4f048
       ]) (by decide +kernel))
      )
     )
    )
    (br 137
     (br 105
      (br 151
       (chk 7 3 2 2 4 10 (p512 [
  0xaa454e2ba61b1450c54b5ac53e13a8a8bcc5284a7a7894d74c327a19f6b30e8e916542d6ee4470abf8c712231b3ed626595435873918a598c52cd7f9cd3cd75b,
  0x9f505357acf421d8351e227aca460c6b51e52a113988a8e50a0eb115b1511551d86b5831986c7438a
       ]) (by decide +kernel))
       (br 139
        (chk 6 3 2 1 5 10 (p512 [
  0xb353cb5946435053e52211141547c999ca345d2c15b051f34b1f2af53ed619e1accf2be8f053e4b5a970d51aac62a0a5185196b8295b47436965bcf94355757
        ]) (by decide +kernel))
        (br 181
         (chk 9 4 2 2 5 16 (p512 [
  0x72ba1aa72bda0a32285196785328c9ab3d5651c67aae962143ca2b4745862a8e5699e15aa5b3cc547aae494ad51aac2ba568f54ec968e7b13a568f761a2e229f,
  0x116287b59a62ab0ab335ea5aa4a3d81f5f24f58af5446d244632cfa3803b3c772bc0f837b3ca755916a3dce9e243292630527a4158a4eb0d0dabce43dd32314f,
  0x111115393a9ed5c83a0a53abd86c916743652445695558a7b8bd2225eb0c8888a2f88c47946379655353dcdaac299327b31a9eb2f73679254c44a60a7b93d495,
  0xaae5257441d8618a574596a20b4758861a2ccf1d5721ec8b54d144a68e5868a5a947589733520b4188ab4889823d66a9084ea9af946429e96a0a8e4a57d2b53b,
  0x2829b57531482cf59e5048b24ac5618f74c48929cc5046a58f941443dccf523cf6cf0a918f117a91182a62ab48d1ca0a7a588284af61a827b22c33d197a8c35e,
  0x14e62c150d1454d622415117ab3c2bcf5485193de523d4f788a2a1f
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0x4a4aad129b48b4d269e8c84893ea144696f914b5f94e4452955c92a74a72ba92a3d562329aa235b4fbd4aea22444ad192589b499558a7d6d4b2bb114fc168e8b,
  0xee56e7a53ca7c34f74169a52d2956e22c9141949ee30b293161a8a92d8295d0b0d7529316b745504a5cfe22ad0378c54f949bbd74b5adce64624b4929292d74a,
  0x28525a0bd5562925e935889eb5d53c5a95d9aa829294f48d417aa2aab2d2338569eaab454f947d2def472aa82971a58f7a0b0e56d3d53d4115dada7c829ea3d5,
  0xb0cba96abb95d4959e618872bc4e95e7931cc3489ae9653c47d11ae91155e82a79d49cc94628773da2aaf24220a8f539054f5359284e58a59d6e9e122aba3c7b,
  0x6b77712933df2829058a801b14b3a792353d31465861898a949586d24f4c5829eb5d2468ca0a1edeb4f358b0d045cd939291ecf24aae92519e92a65f29f0ea64,
  0xda83114f87ca0a2cf651eb4daed6e732326a2467cd7541c5835c4447a2283d046783db3d2388e1e96ab84d51167dc5230b591a5a67a6b3922229d238693d82d5,
  0x2215d575b1655bc4b5594f57541949114158a4167b55568a2a96a7d6c4ea8261d417b98d2d54eab64931263053dc8cbd45594faa95b53d936103b955aeaac7ba,
  0x989f2888d75b2fa66e9ed1a8209990a
         ]) (by decide +kernel))
        )
       )
      )
      (br 95
       (chk 9 7 4 4 5 16 (p512 [
  0xd6b65595b2d7417b8a719a8abde97470f962a2a1fd5659a1d5e53ccf0cf90a447a8ee9f027d1d16518a5d1ca38a84469691d1c9f7baac4568e27eae57acd827b,
  0x9df24a6321263a93ef9325662e4449235cab4a115a22572910ce88915315223bbf43e455c8d4da3a5af70cd33cf748df224d729f5187bc8cab0fd61891946fd3,
  0xf71827ca7d8310d918c78290d416862e305abd1e2aab19a464c75699248c62bf4ad126cd2b682857926f92c55b154584391583b1cfd5593eb31ee7ea0a14a932,
  0x1924893e28ec5222b145b041b93e18f4762a8dfa0c5bf68e48a8c41cc14a6d74b1475199341222445472d7b84961b471922145b58bf48b8c12954ba3bdd5e146,
  0xaa3dbc0ecc7ad9312748956c36d552229ca13dd5a9322a48dee3143aa4d8e6f1fb1708524e2a3397151d417ba7d468b2524358298a6a434f9918829929aa4747,
  0x3dc532bd570fc6493a4555e50d3e1f0672bdf25c833cce3bd1c6299e44a5a9f7e98ea320e8a96a2b4f91f29d2bc829437cc559a2b63f51d6b7b83e59b5b19
       ]) (by decide +kernel))
       (br 123
        (chk 8 4 3 2 4 14 (p512 [
  0x71aeb519e5a942534f6304f92d4a11ae889ef2a8b8911852d586f928e90a5a8bc44f555d6c23939b7af68b918a3a723f4f9b5aad7b16b54f369696a91b5e82a3,
  0x3c5aae2325252d5ae8f23e2c29eb24ad3d8a0be5ae67dac51cf64a88abe5aeaf41e9644444a0e2bc3f41cee6bb0d16ab156bd9ae678a7ab7113462e172ab948d,
  0xae58696b508e9187b48c3f3b8c948c6f0af919acd725a919dd420af446b72361d6bb7a2c246d747a8235ed619b61a4a7b5ad3a14ca3dac2d646d757860b0ac33,
  0x14722ea5c451529a29c572be86339771bccd0dea91324e98a53abc93296873db242865b15e7b91ae614e579ec1f9773d8d743a583dd2ed6a11
        ]) (by decide +kernel))
        (br 138
         (br 87
          (chk 7 3 2 2 4 13 (p512 [
  0xb798599174b30d3e1e6a751c264c72ce8e6bd6e46a125215d1947d424797220a8ca850d3146898ac3a38c53e4a1434504b579bf5236b8c528462b5d233053eab,
  0xf349be44c8d256a9679c8d2d10e618c5a5c15168d1193e4c3166c72d66b9ae9609f1b60b193453530c16d4ba393ef914f2345ad45a8cd5685b4945a8a71fe0b4,
  0x14f2ae4659b4b13e519868691948c48ca330e8e79b3431475a5b04f60
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 18 (p512 [
  0x14ca35da2c10be5399a479193491923349599862253a2825731429682f94bdae2d52348861c64b548d3efd41c19b712a5e64c49f2b532629af0513e56c35428b,
  0xf6ae30cc71866b975abc1461ad45489966919a4e1c689327ca1a119c5bcdfaab4984c4d2c12e44a5830d9689d1f46919485156d72462eab479932b52441fc993,
  0x17d8f3f13e798913cd423457ac120a609e65acb4919193060a5a8b54146297a50dadfa9d51aaca5a8213e6baacb57ca0e48e1a2d4ab4145a95635e0ac743497b,
  0xa753f12337b5c4ea3ead0ea919238693f3060b470a12750579a86871a286cb43e4b1799234147cab5194e90d9696d8e5251f2f49090e0dc873c843d1cf335c47,
  0xaa5d1ca5ab424747a5b1cae96a30c63d764697ad6d751882d743f6baa794663c8d675b19e5992321cb6264f35a891a0a67d1c4b48959a0ef36093129c41cd629,
  0x92d5a8cf47d0523d5351a7c3f91e485193e59a414f6ad11f2f4a1536c217b23868c747d314f60b4759d2c7e8ad35e0a52d6a0b5a3d2d7348d8e414245428696,
  0xa464a3cfdfad7147918d75ac35464657516b5725a5a8cf4b4a76392d2d4ff8f0bd8ca7aa4a5b230d648cf31e62ba245aa0b3d3f8c5a46cf51b5cbaa5a35c7b6,
  0x96a9d4b4a68f38ca3cd6c76189191e9aa53472b5053cc7991a2846d4660a314628f6c1335f2cf28e568a1233054ea5a464752452d35b1c8c942668d131c6d336,
  0x186cd3049eb36a3175306e71919e539210c14f91e6695a6bc14359aeb527e43a8e7990521c1e7578c
          ]) (by decide +kernel))
         )
         (br 85
          (chk 9 3 2 1 4 18 (p512 [
  0x8a2498a22555169696a930f38f99e3e5ae2f53e33cd748a7448d4b26290e64ca25b31484f6265492bcb948cf42d5ae4fc640fad12253da3d045e99e48ac546fd,
  0x2a5093962cc72c44f4f92ba158a8b578c729a91a5ad13d43a9313042796d21cc8d73d8611d4c1488c77ab3c679ae828cf51d1f4148fa8e9193f3233c8b3d8cf4,
  0x489fc3e5a247ccf2f6d62b27cbcc61a7c67a44ff4b09f35d2d3258a2cd628b0f35999e314b1458a7174e8f907b9f9f29d27aaaa5a3d93da08c791b14919e6b11,
  0xb3d7988fa8e67b049ea3f2d4fd2cfe35c48d414b4ae30cfe3cd261a3476395b2cd82c513f324c51d487304f5a3862b24f359ac516246d10f382dac88a0a9196a,
  0x9e67a8cf8ca1aa3111a3a469693f3252d8f8753cd626796b50ca3b145ae8eb108760a7ef333e961674323c3d91e4faa4c716663bcc5496a2aacf48966638c316,
  0x10d3e409153ca54f30e1a7cb247c911839e7231f34146415b47a0bd491
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 15 (p512 [
  0xd464a0b0d9487ad267ab1668fd284b33cc1ea5b2d52379d2c58a227c861c3592133053d43252382a1a97ac4a71f22c5129366ca452c9cd6e0a2864296b158e8b,
  0xa30dea5d1daea16293d22305285622d43a926b309935e0a285ea0fec31312ce0a7ae1d26325391669345d4e45c5cc57b5a429357ca46487586a0a2464ea0ea4b,
  0xbcd536b8af142b5232415e661a8c274c179ace8e6b63d2c4e56a48d4b6485196dae3e4d127ca32ae579e456c935993e539ae7994756c59c8d5ec90aea79a2838,
  0x95d43562af669054453f1123ba1c7c92394abc4468e8ca5a3cdae415191f2af4b59a23446c6642a319e5386798a58bccfe11a40962cd47acc90858a432979882,
  0xa7c93f2647ca360a19f1f4fd2d4856a2b4d72d45ed1c7ecf632317293f50d1fb4919e358b661a6482c7d42a323e1edea8382659329868c92530541c8b9e6f54e,
  0x78b58fa7c8f98a47d112d42dbe59f47076629428fa1ac5b5d461ea7caccc30ad6192d3d4949b50759c143047a95aa4a1b291fa86c8566a114728ef948566b51e,
  0x513daea9cb153d66cd3dd6c6b93d13e62aa64391f0511e4ead5864f4f32b69ea3eb52a4338a92d8f6d75988f4f446b3c909f2a48b13e67a61bcc1226196c7b6,
  0x4b5866b850a0a9d4b5464a4b157b36461bd230c591abcc106562a3e20b73679aea318aaea9eb311a2347cabe52678cf1313d505539234aa343d51994a0aa1519,
  0x470afa3c64c9057579a54654151dcc2a705519bc828414e97566d733f9292c45727d5ecd304968791fa86cb546245390ea9e98a4f4c53f8a757b0caeacc33949,
  0x54d
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 121
      (br 165
       (br 87
        (chk 7 6 3 3 5 14 (p512 [
  0xe9a8f93fcc13d4669a67cc55050d3505998a8d37c9ea82e5e7a2aa479d480a84f90bda0b1c5cd3d8ab06324145ad61b9c549f93f828c57cb4c4551780b364b47,
  0xeaba94827c778b9f2c5a0e5053fcbc04919f22474353e0b296694f4953d2ac9ec144f60a414b630557978a9fc3da5231cb11ae59c144b98e7b8a9a6a72465162,
  0xb118e4953a2d4b12469a9ec9a90eab2755780c544
        ]) (by decide +kernel))
        (br 83
         (chk 9 4 3 2 5 14 (p512 [
  0x33d47723255a467aaf48aa326792e4587f3d566a90d74ba4645a8dfa1fb0510b150d22160a8aa2d8e3d48c891c669efd0a34157a404fd50c553a27452c560e7b,
  0xf57ea7a5eb047e94231d7b151a63d5822962a970ae4c9ae529ea9d8c890a92608bebd5499eb4c639a652c560e46480d247eaf56aab0909372e9494a0e64bb5cc,
  0xcc5018aa4b050d7ac9ea3f54a59dfe1b68f19638b34050520a7eafa852f56a6b29221cb17e8d16142658e69c860a414fd182bd14d609a62c512a18a8c9a2cd30,
  0xa0f0550c544b85ea8459a5d29828a30b945a34598b382a46a11ae35d4622e0a91966977e8cf1ea584f5348363d4c34ec04464b92a4c57aa4b056988ac048385e,
  0xaa40399f231726b99e82a5ca49422753d8c8c52a5212160ad318a14afd414ff64ca4a3e32c7142a49ea464be95b014f5a70720a7e846c06926988f03e91bf463,
  0x2cca128e67
         ]) (by decide +kernel))
         (br 163
          (chk 8 3 2 2 4 14 (p512 [
  0xc689458ba6a34cfd344919a7170fd68a2f952ca514fdb0d063246521171b0d06638b041828b5ac3734c62a1431517361c050511980bd5a60da4cc14f545d9b25,
  0xa20ecab4ca8c595456168268b1e3245490a2ad31827ea8c699fa454d32b98a8b141609a6f91a6cd9e85ad548c93222d836924315021a2e7af927a8a96ab38bdc,
  0x96598d32f56a5ac5a9a6aba5b1566cf46599a63a6a574d18293f7ed543d6328a90590b1e9a9417c9014652148d6629cc41325a8dafd0f96188f28556d31827e9,
  0x4558f4bd652d74114630df230aab828a6315
          ]) (by decide +kernel))
          (br 203
           (chk 9 4 3 2 5 17 (p512 [
  0x993e619fc1f98634ccd7c9af07171354be424b5a608b9adac91a82d309f32e4acd8094134ca0a6ab516a5c95948c162a5044b8a665b4c92b3423da666ad67b07,
  0xa59a03574b663150d1629294553a28d626052d22a62b4c4eb35f228c80a2a6696a2d57ac32025e89d2c59a52456af52d8aaccfe22a4783eb334cc30fc770f95,
  0x33d965052fc5c050512da4975b3c669e274a0e2505534a0a9a65a5b6117a9a9574b5f25360b7d9e973316a132d2f1a65952da6a5ef99285669f051a7492824f6,
  0x6989d2ce92a02a7b3c7e93a8090167e0d8f191216197317a60ae559a0a5a0c7919567f0cd91be4fd2e60ff413f5673f2825acb4cc8fd2d70f35a493f55d753f4,
  0x499669fa3f67b4f27ad11ea7e9a6405964046b2c53226e98a52cfc5c8435921616022f448549b2cdd312932d67860ca67a5054f1eacf32d624a53d19e9ba8301,
  0x359294b
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 19 (p512 [
  0xd4a1599436186b986fd3f8a31f2c5b4c969a6cd35e0e2e19b0555ca548c67b2d2d0509fcc5c199e7ed24a492f50a5a32d2d67c6426b83215fa6ad96a4cc62b29,
  0x549a9f23e50191c1d9b3d06d9ba8632eb21b5924f463ad2b3d3cd1918b9dd52d13ac1282b5b0a525866b20250b4c30d4f7ea5a60b3e323054325a32a8261b343,
  0xf51dc7aa5a4b4f5c1a8ca48bab3d9696ad5fa3153718b730c583931a79aca78b54969a41e6ab9b3ccb6997306b45a863fcfd58e0c5a9123f9a655e5a7f9fa65c,
  0xa92a14b46ba4655ed6565864bd23a7a5a5716260a5e9894d4c5424c59696b3e32050d05a783232cf29ad594f62ccf69be64b15242a2901a483db5d7a3e65a28a,
  0xacf135919fc574ad2f56930e69d1420a5a6baea69e2f065159ef92caac9faa0c86923f4a78cf659ad5ad45abc1462996d32b32d989491495c69e83af4618d24e,
  0xa3592f48d9e515073f971286c5ae6abd05452b2cf5a69e32c317215970667a9a33d963154d2b5015ea5b430cf2f58380c1ec22ac7fa848510a509aca19fe53e6,
  0x7668a0c6507639ac24291c159a505fa7b2ba48dfaabc192550491a831933f1718aa494245cc35770231531b59195151e2f4f5929ac1ae46b9a6acf69c04ab97,
  0xeae8ac9f3214959a335fa57441e42a0b34fdb2830d2566aba8cc8491bf420ecd28d199092f7ee359e35cc324acd0857ec647e99a42b3c5198b4de3248c90c15,
  0x4fd3748c24a63acc9f909a30714d63a923f4b932cf5a294f564a541e5e344f996c642b6
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 85
        (br 138
         (chk 8 4 2 2 6 14 (p512 [
  0xd1f29e88598d8c5ad496195e4c58f43a088918e59ad480ded3d67e461595eafb058396b07d0e5729194a8528eb197252a8453966bd142af8c898a85193165ac1,
  0xb332e8251d3d98bf6c663c640a6af808a327e51a43014158e20a448a7617e82ccbd80b2e7a2922e68f013e465d3e332311a299122cd8a31d5e4c47c97a579fb3,
  0x41b1b4c135b9d3d47808c4ab3012a52198959485699281ac05213e686c72872d27a98a8a30ccba39755c4cb11e9094298d1da659d1f2ce90943414b5312d630c,
  0xd86864066215ecb3e457b167b4113d4952629ade4f525a3871142b2da44a50e53c149ebe69e13da3cc51d27af913d80a4298c14ce959b49465aca17c8b998a43,
  0x15e62a5298d84245f33d146909012027c
         ]) (by decide +kernel))
         (br 96
          (chk 7 4 2 1 4 10 (p512 [
  0xeb4e0f2116b9e8b1d24bd80963286b5acd472bdfb1710a7e93748d1727a5ed3c3f67aa2d1e022cd6210a57dacb331e53190e628ed61ea3fa036b5995e665a71f,
  0x1672d5a659c144ca9a469297e9a60a79
          ]) (by decide +kernel))
          (br 90
           (chk 7 3 2 2 4 12 (p512 [
  0xe25ca51164eacd4e22562fd2465694e2454929c57e0d652b642464b121dfac72ba4fda65ea2e22f234fdfa1226b9a7234fd622d7191a67ea14bd538d4bf63f47,
  0xa715a6588b2b4cb49847b2cd658d2353c0480c7c4e89f578014297a4752625a9ea3b0527f351124860aa1d363
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 19 (p512 [
  0xa5012c49351dfb19126bb98f07b590127e30ca3d553d82a2e52bf52da182ba8ecb1478bbf4c705751d96c19477e88b2334715d8f852df1d0cb22d4f639fe46af,
  0x4d7b3f646a31fa588cb4963e34c50996c3506423f62e2029ea8f0524b191a717c284b94b012033d8e8cb34c8fa1cc751c4fe427e94b010f969c5c485f252a8e4,
  0x295a67e905a3aa6469d11d1ad26243013f67a3f82698e61bf6f64749c93f8e8f590c145bdf31720a8ca3a8b84ec151929586fd07ac063aa3b1ed610c2654135b,
  0x29351ca71967a9f2a19084a99662c1517476736b6987cc84fd28b1945c8b98f4310e7a8998cc7c8ca0a69d1d52404d114f4ca2e51d2918a5ebd4a5c5b4d7b3f4,
  0x4fd4647ed0c3458e69ac5522651934d018fa5c80a323d53932c1599faaaabcdcc9b5ca4b1d1d199091f31426a3b0145c7a89780b2c614b18c9018e9018b880a5,
  0x1501a385ec15638b69af651ccb2948088ec06baa0c84fd63c8c1be0e7ea3248c58eba53c86024751923260e42a2c05172429eac680a9cb18932f60ab169883c8,
  0xcd632027eaf71950e8ec70a6c1e427e8d38c8fd8b8fd45e860ee5993f69c163e232b13151f1216998e47cfd2e519c2c168ea919613f4f29ea093f6326e80a423,
  0x94307b29972927e52d1e424148bbe48b8f942cc6736b1f26593fb5a861629aa6ea194a9fc75fa41d1d50e8a4667226e5360ea1dac90a727e8a0c06871d466522,
  0x3cc149088fc852d4760a4862f9b23a8b9634fc27cf42e992618aa
           ]) (by decide +kernel))
          )
         )
        )
        (br 181
         (chk 9 5 2 2 5 17 (p512 [
  0xbc651722a2bccd34d0e2e59f050cd9ba2a4fc1d2e0ee49ac48728e405154995f2111d41562405314cca43d5a682882c55073f869a0b15a3dcc68a5c83cdd8ecb,
  0x9ec052914d4c60b19a3ace8f13180a7da650467d548fcc482aaa98d1d6719282d0c8a99e8ca86a3dcdfa2528b3168ead494a0e9eb3494b4e6e1419092a689219,
  0x7ea9cd74babc8f9152bee6286af262a3acf653d451e869291d2c31541c8f738287aaef07113050ce8c84559ac0ac49d829ea870a5a3abcb791940539cbafe262,
  0x8ad5c1e51d31e0213d3362ab330cc78299229e320a3a393f43c147c8a3accf94fe0258ad435d2658c649f9f259859887435948ac959b872d91541d1907541495,
  0x5404b529cd6d316b3d27a30c69a4c6996a85808d37ac741dca735c660e13d4bc6428c97359fed38b835c6428a9ec04a141e0a59d718cdcc182fd35e3231e0a97,
  0x74c4c30b9699869929b1d828c333d47142c126eb52aab38c319f0135b4e3231c6798e588c725cc333d0a4151d509ac8e92eb37f97d5054d2aab520a8096acd16,
  0x4c67b34808de28a66c064ac783dcc50d4f82a4a3f63246507698b931c5693283c142e4d6d30a569c647e93a7c8c9c853583861c151925cd34ca86cb1526e5293,
  0x6796a598c97a92951d423052efd8cd947a9862cca13d5324148098669a863a33c8ec1464982530d72cdea4a54750986fd8c9190fe3e4c55491ea18b94f4fc539,
  0x465a72911d314c1699fb3d132126d32c6328bd1c598f56990a7e8b33d48518e61a85321dc69a4c3bb26a114d5653d9090166c960e0d258a534d5f452cf48094c,
  0x514aaa9ea1c74c119317334465fa9c99b4109bd56427e99253e322c321
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 18 (p512 [
  0x5b1f57b34242a4c064646a5a8eb1c2832923e94bf60b370cf91a3e6484596b014a48fa7a94bf60a20afd04d80973412465793a829414164296ad62a8ba5e86cb,
  0x165bd4753d175787f30e34a2d6b2322a2660a9687b2d6460db05b79054991f4748ea3f495c4404b1285162853b2128e91986a7ca4fe234618f64050e7f05f471,
  0x53d6acf2623f48d4159a405a63343fbf49ec156a0ae7f599635cc529228b20ab30b322e0b2f6395f479196f24282c543fa2a47d014555e224b35ae1c31517475,
  0xaba2cf6fa7a5e27c8b2cc8f65c7f334479aeb5588af4c58b3d2aa698b31161fa2f6fa7ca42b301283190ff49b189aa7b6f1ad294669f1508d25d154590127b37,
  0x553e8e8f93f3169883a630547d2d20a20254a4d6fa0b4c5aa4246672c74b8cd34cc51314760b1f23acf9b8575499ca6a6350746683631414f935b7d3cb49fa68,
  0x533c909fcc923e4662aaf08a99e3a5069243ad4476024c51d4551f82a5acdc391f1214b4af9ec1c47e32675690994795f3d4853580c54a527a8a9014551a5092,
  0x15014648ca862a404fd464286027a9fb5d25ad16789cc05310ff4563258e3b413458f232de6793d4151923e2a23ccf278cfb3880c546ba2b054b59a0ff216391,
  0x1747482a5b1566e1c6b8c3a3b0659cd717382a5b1566859d1d836092d25a8edcd9e23373639bc415524f4d711ecf60d9a63a5c476baa084f6c6508f6a77e8c12,
  0xaed720acf1868bd1c829f2679054b62acd28ec71ae4159e5ce8e3f5
         ]) (by decide +kernel))
        )
       )
      )
      (br 145
       (br 85
        (br 123
         (chk 8 5 3 3 5 18 (p512 [
  0xf2d6023f5111dd7333e9bb048babd7e2ba8ad25313d44f56a968f98ad854d6bd04c38d32bc4cb3c6bb0b410c71747901838888525395ad32bcd70cf80c1d6b4b,
  0xe582a70c3b38a3c5937223494f531ae95b23e2e0ea2494cc18b9534c38aa8dae23c29b5d07539014b46bc455ab5111bf858623375fd470ee3794d463f47f1dca,
  0x41ec22c31198a9b95adb0c58e9ab3ae62449ea62a9949b19014c498a868e59ca156a8c48a3eb6c5c5c22a8faea2e839632ff5b1018ed75174e830eb69fb0f7f4,
  0x57a2c3b84a692a2a9b373586bcdcf64fd1d165a2a03492c731bf89b90c8b59e0e12d3c9fb05161534d751c5480a63112024e5426b9af35d3dc093d4dece35d9d,
  0x4841467b23e6e699859ec1496a9257c5428c8f829fa19f5b88856882a3d7f08f1e69298c46b6d31475ccde88afd7233d4a25b494f537
         ]) (by decide +kernel))
         (br 90
          (chk 8 4 2 2 4 15 (p512 [
  0xd8087eb2cad111809fb472869f15a889a31d35e2a9d2028a877436427c90d3f51522aad93aa5afe83c86225ea9c405318888f6584e87f4c92247b2d5e32daeb1,
  0x5823c6f33d73618083c986752b51256501344bd32c3f986af265fa32d0563852d24992bc4893e34547630b24f9a21730127d674760c5448a0e82856966d317af,
  0xf224452e223795eb92ccd62c33d55488c768ed30f28285d41497658d7a1b1c6997260905484a320a51b4cc72cb07888b92cc51a96d396891154a325d2d65b3ca,
  0xa3122cb2f49094661abc4e4
          ]) (by decide +kernel))
          (br 83
           (chk 7 4 2 2 4 11 (p512 [
  0x16570a30a61c14a2a551e5157d2b54910167a8448983412fec383b4c6b9112760e272f5444a091f8b69af71d18635e86186fd43563147c58b147b3d82415a715,
  0x8540483a8450e8ea5c4462a7a1cd865c9071ccb18e7116794341c67a958efd32a4351
           ]) (by decide +kernel))
           (br 138
            (chk 8 4 2 2 4 17 (p512 [
  0xc05a629ec0d649914a61d84d114a61941b0a8749638beae64866f61415521fa63d1cb0a222e589655fb5b57c74688de434b1ada0a518b116237c0468c168ed7,
  0x6d1c112b92646e4b88b2755228d2117a42a230110d6199f476088f6989719662b4cc157a7cad90543572528c329461c454314a86a0b4763ab4689965e92e0c3b,
  0x9e966c1a1c048ca7a4898e33caf13d34686917e95d15e7ecf469ab25295d4f70b41051b2dfa6394932d9f43808b130d192e4aea7a2c58250d8f0118e80a7a918,
  0xbf5115c90d28460a2250a3c4798e2b9eccb6184eb2ca0c4488a854a4f54f31d3f504a0a7e5e8bf63e1537189566b6a0a7efd0fda0ab2adc455e2bcd122499292,
  0x33caf25c445fa8f32c5e9962f5fa50937504fd88969484c119660
            ]) (by decide +kernel))
            (br 78
             (chk 7 3 2 2 4 13 (p512 [
  0x72f4914f5011463b92e57e1d1968bf4b189f19e3ba84a7acda6285fa2aa88bf51968b0427d7a648659436793ea32bc57488a394a48b2c9a8c58299e7ca8da717,
  0xf665d3d5d28e6191d48c050728f11242988af5894f9499e3d51d32c61ce5198091d33c7ca02c38884330e0ed327a3e60e88875988bd80829a0e37c387527d0
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x1ae482a64868cb284af90a8b4f20341698bd50412b4713d96af15eb91525797e9113d9c85332caf82a1ad38b8912cd4115e45d4115e914449f5f966fd34d82b1,
  0x1a8ea6eaf446baa08b92a4af1ea2293e1ec9f33e222be0a31c4f8e85f98f836888093f0d475325ed7460c839192b93f3747463d1d5f411325f8cba0a45fa2fe5,
  0x1a75d82a329ace60214c8095a82d754f04f61bf41bd4288a97210ae3f5a263c62cc311c869f071fa88d0d9ec7202488244853a9530d57a3a476221227922c50e,
  0x45d9ed3242444d18e905435394dc4368f1d5790d445ae3f57b2925e84590d46658d7a1d745090d4748ec1d4390d3c3a982264c37e922d1222618571fd5ea3d04,
  0xd2b4c383c84cb93720b5dada425751765ce428d829095a27a90abb39c2a3b47808868dc9e95c4150dadb0c990d6304a13e90a4352d18b111b92ea304b17e9f07,
  0xa47d4d49a8eb0c1f63283a3a9bd0602af1927ca7283a222b5399490528d454c4c19e92920a9cd6e42129a7a2e9891705a390520b694f45ca22a3296416b66593,
  0xc982808ad8fac56587513c27df43d58265a443048580e0d9e972729b89723d376494741e3a32d8b4f81eeb67741c489a23db2c90ab2a3a529e95b9a85e8f6219,
  0x2d33d3230cbf19e5b25acb32a67c663a30ccb25a60a7c5c94a4858665c04ee314f518a368629424da097b0119e5485c9830136a443d60248a642646e9f8ba8c5,
  0x52e86444d145e5a65b3c2fcfe2225eb0cbf3449a404549724d6289124286a0e8cbd447c459e1a250ac659a228b5066ec10be378fe3459e202888954fb0ca5629,
  0x2624b4bda69dc45a7c1fd923aacccb1871e53f
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 101
         (br 103
          (chk 7 4 2 2 5 11 (p512 [
  0x44556a5f9192fe3aa51a25888a97a8d54a7c3457e548a95aa445fa325884f1a2a31fd6a22d529d0912f5525a9ea1e48b80862ab76121519405358e8913d67297,
  0xd13d42e5195ac745485eaa51a23aa92f56b3917e61c0
          ]) (by decide +kernel))
          (br 99
           (chk 6 2 1 1 4 11 (p512 [
  0x34c9750505048afcd3a38aeb12424d5434e4d7808cd35e0a34d8f15e9e456829919a8294f504a3afd627d22a272992f6029883fc068220282a2da2ff
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 17 (p512 [
  0xa15cadbfc8f12da630cff344c3851a3caf17afd619a61a75b7fc0422c8f3193d4d5597ea747e8fd266424149917b017fa227f8a8ad8cb9aca69fb5b31c5d62b5,
  0xf4d3949011674f15b82a1a405fac311e69a1a80a663227c27d46bf4644f9228ea849768c54518a322ca7891ad98e2e1ac4795e5e8fe82b0c174913fbfc9c95d9,
  0x889f57a52541141b4bf457972d328269c444f5355260256d475f9ae334a31e549142d34f92f21086a7e8e6baa62e13590a9ec6a83013350d4c8ad1870d0ce3ab,
  0xac44595d4ea82976690d4141fd3c83d0480a3282921aea6453edf1769ca4ac866a6f214047eb0cd3b0a7a23afd34c9ea1ab2a92a920a86ac69a1fa5f9430125e,
  0x87725c2bd3d41116a09f4479169cc5c405921dc83a2cf2c3578af2029c94ac3518b328ca51425f94b750a51ec7f50abc80a322ef05618c38ba74434a7a827b50,
  0x62c4285625f9868b1171d50520ab145aa42a58da092215c8b0f26b6282aa7ca5244bf80abc5ea422858a58a8c57a9a8285f1fd7a9d7ed1c23d4f25c4eb0d168b,
  0x42434d414a6a0aaf648a998cf5fac529e68d4b8b8618f7695e9190caa0905434f6a15889ec0490a6280d3d112034115d3160a4f49cd054f80817917058ba7da,
  0xb1b3445cce7e9a73909ca32fd5192e69a757a56c9134ecbc85330121a8289fa79352828bce6022829ca8ac921b219e886a0a8b45cff29a9cabc50a8c484a38bc,
  0xab2c92330557946fd22ecd2864e49ca96a161a9e98835a2da668848d6d412b6a093e2bd5b35a8c466829c84bbd4ada1b344e6ded38b82ad8c449721f5a6142c3,
  0x574a7abb050fe8288b
           ]) (by decide +kernel))
          )
         )
         (br 165
          (br 87
           (chk 7 3 2 1 4 14 (p512 [
  0xa2025de52cd18f15a1b0c455865344168f1534cf616c4f541a3aee7b518358f6cd0c7618f63162a2f35e8683851c549d41cc534d3eb311117756ed25ac0686f7,
  0x14756d4f18a4f50716b1126b5b80aaa2668e6b29c3d8d3334d6d5a8ead880a1a8c8673d896d34843db1e22464c14849ec169
           ]) (by decide +kernel))
           (br 123
            (chk 6 2 1 1 3 9 (p512 [
  0x5314bca3d1422e0e888cd58d4735d04284ad4f97e29cd6b50a635c5ccb9873d91620b315265e292c0dd44f505809af674fc8ba925094e0e69f1ec8b64dde86c3,
  0x52
            ]) (by decide +kernel))
            (br 89
             (chk 8 3 2 2 5 14 (p512 [
  0xea228919b3d13d4843fd062e0d49d7ebd4a0b1c6aeb66798ead8087b504c508f6695263ac488a9e9ea9d92117ad8f65398e5b6bd0c404d6678aa9ed012e44707,
  0x88e1e02cf4594f2854d3f4b3a82a7c444c94f0d3d886b346793efd2027e9012b47b27e3288d042f4a14b59ab5067bd5fb172da8c888b131d5a524cd5943049d5,
  0x2ba8253a2da6f52425e8fd2f6322b4c31ac9f6294735ca7c14fd1412da7d622327eabaa49ea5b679491ea7eb1f8780cbc22aa0d858b809ae4453e51c6b066c5c,
  0xd2034125ab5534fd292968d388901444c1a094119e8b5a8cf8bae4324d2429153f4c127488a9c573db0c6496a444f6a521aa0a2e1294f46aa9b349d2a5fa202,
  0x25b
             ]) (by decide +kernel))
             (chk 9 4 2 2 4 17 (p512 [
  0xac73508c734d15416228f3d8d75d4ad8a713e45aa5922f4a128e02fd03d8deadca4cfb3aeec71fa8a8fd48602b513230f0d214f9a48b2a93015e95596b3686c3,
  0xcb191fa44662a4b3c519524347515282bf4d68ab14a782e5195ebf505358a701979111ac244d7cb9fe16c53b1eb6a322c7ca623b8b92b57a34d1535e9234ca71,
  0xb3a5a6b0508ea3f25a5b7e8a10db6722ca6a02774787733e67d74238ee8b63d6c86a428a9824c541808fd4f86d314b656d1663c4419dfa3b98f4f5182eaa0a86,
  0x5a617aa727c45a859a414952949f45622335194554d444508defd4e90133d0513c9d27a2660ab935d6a6b478a710d2448b8ee9f5e8d7a48bd14e80a52b2b34d3,
  0xf83c04d6b51f286a5a8290d4054228ccf4162251d1164c4353cf69f0a117e5094ed31f2a6b34d622e86a2a7ccb48cd2456a0a4ac441fd7a9694d58e2a0da7153,
  0x597d3c1d901244d64c51541c23d9b013d9ff413162230151cd617267a8e51d67a99fe6b51c5c809171bc77a49159695d45e223e44150d53a4467853cf4b9b08b,
  0x7c445c8b951a5e52c5451a5e4052f8aa9a990a588a2a4145fc44d64354937a9c378f68092958d015195b31c5252258a9c55458c7e6b53b3e0e3367c95a64d6d1,
  0x64b153d40496a9a97c142ba8e2c4a56
             ]) (by decide +kernel))
            )
           )
          )
          (br 173
           (br 105
            (chk 8 4 3 2 5 13 (p512 [
  0x64145ecd482cc52dbf9314b414e3f5192131cf635c369a314cf0dec70d63da5c3dabc8c8de94a9e0e3d52d19e37aa482b0c4b94e435071222367905619ae5f4f,
  0xf73d555534dc326628aa6e94d361a1ee678b3b3cc1a2e5e94d25010f55159e94ac331175679623d60298ce6235d1017a9869690125a98c3482921869dc86abd4,
  0x81b3915c2ca488a0a526624154d62ce42aa51aa6f59c848da59f25ea32d45ea5a94b167a26b014bd394163a40537284b1a03494b54d4be2a19f2f26233c6bb08,
  0x1154f4a7414436c26066ea3c04a4a8af94b435a3a9687b27d7a82c448888b64a8e80cc4a4a22626de5bd
            ]) (by decide +kernel))
            (br 89
             (chk 8 4 2 2 5 15 (p512 [
  0x6a0a7baeb1c7e9ea888a633d111d5051e4325fa888f223979214a5115188294ea6b34733f4c70577edccf61cc8b358c74549d1fa534fd86dfc7ea8c7ec455f4f,
  0xe84667a97ad5453f450ca3578fd1fca32bcd73d9494585271282cf4bfa3d744d6031760c548a9fe255053d9055251d4b47fabc37987150f92fd1d325375790d9,
  0x3719cf633cc55e9671ad4e50d0d30694a850523abd06aa1a6e429018eabc33e86a9a8a5165311ae9432f5531fec98bbf480942949755a54d8b93726e9aa7b017,
  0x3d97a2f62e22d9e465054eca4a690d414f51ff1745ac43d4cf7f894a84bd3d51925d1786845b3d2930e0aa715e5d4af3e692b2a5a404b9464f95952d35ad4628,
  0x1055541ad635eb0c485eb17080a635d2031745b3c30d19
             ]) (by decide +kernel))
             (chk 9 5 3 3 6 19 (p512 [
  0x8fd2361a3f6235d17eb78a166d3cf619a51ca44a99a51a2d8e18ead31468a8666afc4048b51a864b5374ca9a1826698ebbd1e52a10d6b510122d0d50c662aaf,
  0xd07203191fa80a3b115f866943015a873334c53dc23ca37e9177b98baf41c8ba0e7c8c541cf72a5fa60a44ff459394a4f91296491b0d19b1917b1114e7bb048,
  0x459053da745ea0a45ad62315142828a11228f678cd948478ae8ea848ecb62a524bd29c46c542f602539058ad744a94e28dae98d3cf6c71ee66932a6a521fb1d5,
  0x3dcd128e8ea9c4ddee9f1824754666a3c7b91d315495f8893151e2048d23d3a8b1ae35ccd3dd1d53916479ed424344ebe65a5bd4929363183371f229c8f5088d,
  0xc3cbf466a02b2afa7e8cd8eaf4519057b98311ae8c128c2854645a744051651b369e7b1f23447c8ea46a8ca914ecd11aa4b046bad4568fa3054e3051e7b5e867,
  0x28c5234a512d8ba72652fd4f7ec452221a829faa17fa2c538fe9e9054f5821dca72fcc17b845ae68f2fc42942a76691d444a693afd0b6cd51894a852d07982bd,
  0xb4525ef110a31fcb57bab75e45c6894a9d105474c908d422db34345463e4b929542fd11a648f733d42a4aa433e5a40444bdcfd27542b510d414fd508eec10f25,
  0x908b65aa853e27a50c151750d0753bdc50a0a5254e9688d254bf3f91929c892552d51b34286023258a2152d668828e24bd92a9335077b8851657e99aa496aa14,
  0x47ad49498a3e4c129d2951a84444eecc8d14457a17a96a0b114772a445494843391a50a4458d013b9d62e105655231113d475458297e5aaf468a2e83a232d152,
  0xa725a75075519830525a3a8eebf172
             ]) (by decide +kernel))
            )
           )
           (chk 8 5 2 2 4 13 (p512 [
  0x3a5ea13d52d6789b95c4a501889eacf1fe67a9dfa1873f4dc33e03630a4d75418090d4168e5055d4de52cd6394d0fd80a847ccb43e6931114215c7f63ab62ab3,
  0xb59a20251d01cea8480c3583150aaa83470fe23b9b1cd3a6e2de2bdfc51cdd074bcd6f72ba5760a619835065229a9f9ed4e41480b0d3a4150d3fc7fd056211d8,
  0x571acbf0df011223da74838ae2c76751cd6cf0d65bd475790515cbf0c1406c6b7a8e6b67905404cf4eb34509655248089f0d4
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 161
        (br 99
         (chk 6 3 2 2 1 9 0x439ae80bf4455692fe96b9a5aff11129eaf4b5564a47fa52d11228aac57f472828a91196886c5486ca57f2f (by decide +kernel))
         (br 139
          (chk 7 3 2 2 4 13 (p512 [
  0xb33c88a5e0210e689ccb1568c52bd39619920af88c54cf294970bf52a9a4bb242e294c44a532586ada5852a5eb50b8dcd462d587470fd52a627aa9ac94e682f7,
  0xcc9764852c9780963755a8bf41482e65462cd5f5b051c853982d1c5582c52957aacbf8ad045888722b738297e404909215ad2d314a4bfadb344e622688b9a625,
  0x16952488a7b0527a51afc1
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 16 (p512 [
  0x897a20a93014744397e96a8261ca447542405294b9152c5631556a5fc859b2f0bf6ad99a2a5a51e622bcc9a48b547e7252d37272955c6821665b11fa0d2d9aff,
  0x429b97ec394b343250e30c8f35c6196c36b3ee63d45cab4c922a5ab5d2e15b0d584c922286ca5499695d15d3698aa4c44aea9b21a08526026310ec325e964145,
  0x3f50152abc82a82528b65050520aad5f9054b867dad419ba8e52f7097082c32be02908bf4c5011265997e9fa3824d6b7325c127052fe8f214e63a4b456afc49a,
  0xa5a324af5257e21cb74720aa48da3265947c629ae57a856761d4e224449917e405115694ac320b47296a992da3d3c96a0a2ee8b61882a4ccfa3aa48a90d45545,
  0x92e6031529b2167867c5467a62a08f6bf16e8e4dcbd1372d62a8712e62925515399b845b0e965fb3c7a863a5a5a454a4afc33ce62d97f732c664ae34b61ddca0,
  0x345521a0ca46153d5cd86146578af5ac14949524052957a7a52a634120a88cb55622ac3122828eeb528d7f4715b5349326eb9d4d0e2b4b5c352547eee16b0115,
  0x49594e4c95a91f1668a8eec357c141154bb4501c391550482a028a91557b44bb99eaaa02b5a99111ae9d2bc64a0a5fdad871d0fa2fd4f19e5d6976b29777618c,
  0x4a8ee45b0c33d867ab4430e8233e5a4557ea3163486d65af16a982feef8757692b5187559955552d2fd86af0c35c9622c4da0ab3f8eec35
          ]) (by decide +kernel))
         )
        )
        (br 139
         (chk 8 4 2 1 4 18 (p512 [
  0xd455fe4f42bacc7f90d3ecb252053438ee122971df36cb05dee518b130ca56793dab8cbda5155391923341182679670127a5e8c55560a4f5ef731668ae2e8eab,
  0xa14e45c4542a50a19090eb19017ba5d223e4b30ceb58a351c877c86728d6655d2f0110d51e023e54a4ba455e6b1ee09959915a9b362d6b34560b47172f74394,
  0xaa3e67a9285099cbf5ac21cceb310a9eafa8891159a2a33692a726a888a69709d7f9634845c8de61a9ecea7a8e022ae5ec0453947110692548780a8ef90a7889,
  0xa305733d0a4052951d4d50be44cc14192b362df32d23207d67a451530e0251d0162df31128ec9aceff25eab8de3b98628d574458b53c342985c922532bb16f72,
  0x19310acf157a29861a50a3b99c5313e
         ]) (by decide +kernel))
         (br 151
          (chk 7 4 2 2 6 16 (p512 [
  0x192553d0daac14a3bfc556caadc1d226b24a56cadd8d474888f20b4756d92455310c75b7fb2c8a88586a0a51ccf14e62c16224c488b24ad7b9050c6a7d6d969f,
  0xab1c266323e43dd07526e6adc4488a5ab1c1522cf19e869eec320a7bab4222ad8abfc618bd8c925aaab63e52d3dc7b9f2b1a1cc31eec18a7aac34988cf19ec3b,
  0xc914c7541c48afc972cc3dc94c359243522571622fcb1488572cd5b3
          ]) (by decide +kernel))
          (br 79
           (chk 8 5 2 2 4 16 (p512 [
  0xf1123264931889150f68a95d4959b054d68ecb202414f93d84068ecb459154658b4c432e0a88c7e8265586274b15a8991f24594c4f555654f773b5847a8706ff,
  0x1f2f58a910b3a3abcf645c1421ab3bdd212999e518a13de8ea9847a8522294058a652c94f608ca3b2b5b17e17e3550a4429dee8c95a86a95160fb4718a8caad5,
  0x117470c5a38a12bd56285171516b479470d282bb977ad8a61b4a748947578ad0a624b
           ]) (by decide +kernel))
           (br 127
            (chk 8 5 2 2 5 15 (p512 [
  0x42bcf6c18519164caaf01323835349e95744d1cd627aaad1ee623298a64b519a5adcd976b2c22953f568c54667a4b51598823ec31513d4151e51cc482d363f41,
  0xc2a6e1cd615a5fc454922aa3e5488a1a8a947ca89ac0547c39ad16c32222c4758a88fc051259e6253498b3747c3915434b097f1103667e1c8891155f2ac345ad,
  0x43050bf17e609730188a1a15b11435622c301196ad8aa2cca99b51ca6b98a10ea82b1501579465545854657c048fa234711141523951462944f50567a62a32be,
  0x22b012
            ]) (by decide +kernel))
            (br 163
             (chk 8 5 2 2 5 18 (p512 [
  0x545888aaa66a3256d5b454f652c326265a522b3254c622f722a8082f6e6c0c953d628bd40662264a32d485284b59054564aad8c59e9d49118d5ea5aaec459ef9,
  0x4a90a9c53b0e92a6311133297a9252e53d4642092292ab53115e489169295d88a530123e9ea3294a02f5a0856d5580a63119aaacaaac2455355e8a156d5a2b4c,
  0x257ac44aaa7a8c8b54b5922648b568ad47c92a6321488b5324915788b284b9dac486ba9ead42ab45ae97a92894d763e416429ea444562294abe024955d4848ca,
  0x5ac3995b4c53d5a98a574854b5163d959464f592c153514e5695d2d4ad808a725a8b1ed72528aea2d
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 17 (p512 [
  0xf77158d9ea9c455a4c53d0a2c063229e1b294d429ccf9484d556a2a9c5a97acf808b2b3d5b11aa8f54a4506c29bbdc3d896bb8a7578530cef723ca7b9b0d936b,
  0x9e28ca9a52889acb35084896a5c9acb35e80648535946232cc88a33537a86b57aaccbb2e021bc80aaecf2425e996ab22a54e1a232cf30e03290f27b9161387b0,
  0x2206f3baae578a11a49d2be0c458f6f70da8aa9e57a9c28b254c4496ae7ba99164c4b396698aeb5d8885090a88be66a4f4c117b1148652cf2c62593759d732b9,
  0x55e1a67a2a0d701434809eeb52ca948a72d60256b3ccb888a73dcaa9378095acf19e33f174d08b2ad9f07c3882a9cf72928c905a6aaec3a0ddc838f74f45382a,
  0x94fc8182a5301678cf3dc86d548c941b0985928f729cce63d93abc046795755dcd8610130e0a9ab3c8ca4a96a825995d504538ecb39496988aac4bb2d5b53153,
  0x44447e414f53e53535882d6488cd60228d5b630516baa0880d06526f8f880923410631ad7227ad5ee18548b05152d4276028ac1d575393141c2464aae861e635,
  0x30d5d53c8fa7e2af454942cc4b55ab4ae892d14b556d662222c8a95d49622359ac0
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
private theorem sub_12 : ClosedState 218 (0x2000000000000008000000000800400000000000000000000000000, 0x22082080017ff000000000000000000000000000) :=
  (br 125
   (br 129
    (chk 9 3 2 2 5 19 (p512 [
  0x18b94d6d6b3a2d1c2a4a39489caaa9ea46229599a0f764a02aaa8e494b39eec52ab4961c44cda29671114792659d1cb9cf49ca8ea992654e7ab1186a9b16272f,
  0xd73350d4665a9a88cb363e8fb19530c33392d4a5013fdfc22353499294458630ca95592980a3c5c8f7256b994a6b6b222a0a32466d6a32222a51e809462a501b,
  0x9310566acc8faac9e90d122a1336b2c0a26c3478c3192c3ade47e2753d38fd416d617c3b31a9aa4d13142b3a462234bac99a89b0cb35186798630dae55ab222a,
  0x334bf35cfe123569fa9cb0e3e021d52d7516525164a10e5853d9cd654528b257b86f3fa3ec3b5a8c35d133f8de0fed744d2bb4866b0c9ac4cce0a96ba56669a6,
  0xc8297288ade3fad4ac8afdbc9354e2a8fcdd861263aa4ab184f1fd86d733466d16d68f129618c5a22b6b5d45919231ae9d534ab406ee223732ad0e3dd43498b9,
  0x32cd49966c333dac4e445aef1140457cd788c952d54c89d3460a9a3f6daa2ca492a533567d0c3f81eea6d722c172d7549a66696a9367913558cd25d6609639b3,
  0x291246b3d1726671227e8c161a829a8c14d48fce52b35ccdac861cae9e3dc62ab52b09794a6ab93368a0d75499a932fcb31ab3dd5266852519aca8a92a56a92,
  0x4990e3fae48ca46cda9b46334c395a27a718725d6fa984d986f71ae9719e4b9aea9049b5cf74059e37d4efe33ccd26e6bc8c389865f88295348d52d744e2233e,
  0x94b3d1f129456b2a7a447f12e6999b450f73f87f6b8b64592f2314f514cd67cad131ae19b234acae378a7a8ab9a56cf48d2f7f0fe0b67721c
    ]) (by decide +kernel))
    (br 143
     (chk 9 5 3 3 6 17 (p512 [
  0xef4761a4da6a3113559534d454e22ad48d3911143882b242b48788dfd4e3453939b26a59ec568a65a96fa5ac666dac4e4de222adbb8912b6d6a36186f5dda6f7,
  0x8ec310e13ac5a263aa1d877720a305221071928b2940430e228ca037591a9c3aa4c1d49143923294c36392eab7e88ac444497358d4f771014d9869b92e8abcc0,
  0x2651d8626e53c0410e4dc04c13392ef31f24154e9bb0d9a125a389d29d221b55ac363844e8eb5a62c7559394c44dd0fa71639bc8cc71e6142913347f1d68e3b9,
  0xd9a6f1e6875996728459aa4c5906305e6c98ab33d7233d4b3120a678a690e49b3cb339a96cd7e88f1ec98a02286529ad4cc397329aa0c5482cb6eef369a5c98a,
  0xf9b9eea6335371429b9dc82a2250a9c58a0b1520b2dbb896c150159cadcdde6d3075988bd514a1142910a66251e79a0c39a4d9a28a9b21d31638f328a404f324,
  0xa0d29cb3c9599391c653508cb0d23acbe59b1514e29d266187729ccd08f1ee22c30cd2851e937e863c165a3f461b1ca70777eca41d4a1a3c446187ea2ac3638c,
  0x96d73109ca8a8f91a629ab3496a564d44e5f3475ad0e10ec35ed0564c4954748df28f898b564d1330ca998630cab43963114d66218651d1154a930523289d668,
  0xa7254d11536492a95967a3d149c8ce47a93132029497f2856318694d2d39a394b4149cb0c95a
     ]) (by decide +kernel))
     (br 140
      (chk 9 5 3 2 5 15 (p512 [
  0xa5a74925251e6289a845cdae98ab62c50151843d1d5b69af65efd25627b134ae22868a998689cbdfa2c6928daf98a835eb250bf65231ca398f3918e66be6172d,
  0x2961a228088b25d01559315154ba3a9e564c454a1c54a4c4193989ab2d328e1b52661a8c4f55556e62972b28986d30449ab661d651351843a8cb34b889c45414,
  0xf29592e858acae68f69a4c31d9e08b4f68e8358864b1d0119ab32026392ebd28e89867aa539458c72fcc3519014bc4646a48c30d3a2a9698d1c48cd3296918eb,
  0xbe52969a84a281ef26478d730d46a742d8e948d730cd351e5635c86945a6b1c95b4d7a1394058f234a4d328b2b17e898a715d0b4ad4b5fd296392b69d2542851,
  0xf91ac68f1ec898cf47dcd16334ad404b317e48d0b66ad485b1d2e3053541435cc7448bf4e8c72fc5e21a3f1ae9ca037312580af54f23139a495b0b51841a569a,
  0x3ae6cf95b4c669661f5813450634d5a3fe02a321a8095aa68ad67a162e6cf2ad0b95a5c52e92b79494ac8344efe434630cfa4ae69b11348e9283479015fd4b17,
  0x53495b0d2544c40513608bf44e4b812577328a899019594592a9a85a3c7c86
      ]) (by decide +kernel))
      (br 150
       (chk 9 5 2 2 6 22 (p512 [
  0x3c450ba2a9e54d4f2c286a9ed34566e1474733c88bdc619e6a9cdc304f786cbdae48d0d3f4569393066e436922a71148c60c55af591fa9c9ee69d3ca3d157329,
  0xc6ee2850d115478935dd467bc4433c7ba9c966ea39e64c45c5f260ad4c72fe28e8f98c46560ac8da41a1d392b5867fc44aac4e5ed31614f4c554982a4911688a,
  0x373fd8e5a860a8267c345ecf59a4acbd5f923136cd2ac8729f37618d71fc752acbf1477f8c3acb1cb98bf4997acd518135834d4356d5cbe46393d08f67a7aad4,
  0xa2b1121ab6b06721233f60ad1a49494341b5612fe22f7a090544485a26959474acd7548a3b0cbf51bdc33e22fd14682a8eff9890d05785a8f3166ae41fd056b9,
  0x6cca5682a931512b88917473cda33117a42ca3a833986b341b516594a7d556162a5625e47aa4a35955d11353cca62c895698b617b94f8a83dd46baaba33eaa5a,
  0xe5e9fa26ef74acbd42d0667895ce4a94dc6baee85a8ef726efd509411866b9592f49950c148994abf10d565324195989a6ea328349226fd609111774e622f72a,
  0xf4a3c3461c45833913d29aa3c554542d1325e679eea6bf5a34921a15759295611256ba7225f0d49552f7304a7c56223dd234547ba2b1168d0453cd75dd472d5e,
  0x59a3bdcff18eb18ffcc89ec8c53d2bb0b0eb3152b25596a1ec9106919e9154966c5152688a32ad8a638c72cead0896199ea118b3daca9ef729f15889fe1866bc,
  0x28e97b5c54b0ca38a9459224bd2ecf17733ebaadaa621b6159d234f537aca9e27a790b248ce6654a5aea964ba84629ae21ccf89a9ea956852eb630e7b
       ]) (by decide +kernel))
       (br 105
        (chk 8 4 2 1 4 14 (p512 [
  0xf02331d0e9b92653b0c595e627af956529a28ac8fda4bcc7994e63472621529b2b57a564cd3dcacd1d4219f3188898ad4bd2a431c445e8c6444fab949a3e2b2b,
  0x6227260c353161bdc9cc565213d7cc05292973918694bde4b3704b8a153cbe5280a8e2024d9594ba5298ddc5a95952529a28931e682d359a528b551450ca662c,
  0x64a1b2919228e9ecc4c388a5339538ada52a2c452e4e53149461a8a92953418ea16b693053d27b456493d1864da97319c87f2e55b117bcbc54d4b586224c5112,
  0x106a1a3be4a4abef70cd67845a7b47325ee7fa2b312264c432586528c95cc4459eb7134393114720cc9ae90da5c44
        ]) (by decide +kernel))
        (br 81
         (chk 9 3 2 2 5 17 (p512 [
  0xb4a488a829aa5285cde6226f112736d0a916c9d88c4c56a27452229bc0461a26bba8f319284157262b1686a1c42e52888754968e2b74798888d65319cb0e5ef7,
  0xd7688aeabea0aeed744e23490671112da9c889fd865fae4292c351d22949062869ec455b4513aa39772d557019195f317474e4a3a7251d8e51d7e62c88ce6270,
  0x4ecbd261264c4d779a2b2948e6efd08ae4569618638bd5251161dac2735961d0e6ea3a8a2acafc4c4f4ab4deb289b0c0dd4722313acaf48893935e8635e6ea10,
  0x272c52c43153d53a8e31587111ae9898d4e5471229cb0e232917e9ea032313a598b350a2230d0e7f97882c54b10d13694a04bb150188a1d4d4a5ae2274d5f993,
  0xa925e94f3fe162630b6390128549668d749cdc415413462a5887718666b1c44cee63afc6197e26c671dd7a508bc8094544d4244c9cb0e22a728e2cd42619fe46,
  0x1304525830d89cc452d732d4a70c7a3af47f7c89d4350113280af46bc464649c9453898a8ac36389ab5d4f5150b1ae5ca1a276225eb0647291ae618ff56cc388,
  0x5b1c524b35ce02cd15a79a862ccbf2e547809a2bd14e405f28590b68a14608a7b1d865cc4427248a9d82445473cd8e304b929c31ecaa39e63f598c1345115f8d,
  0x1f280a9c3fb5c971ae6185e404f92fd4e133658
         ]) (by decide +kernel))
         (br 75
          (chk 8 3 2 2 5 16 (p512 [
  0x350b66c543d8e679c8c5c9fb115fcac60a6226c0e2cf6b97e2fea7312034588888d16465149b202cd5990118266d1495aa731182564a7889369591191b5def2f,
  0x825654d809315e88b49b345a8cda486d7c9fad70f33359ec78a9492f45c96c9319a5cbde162866ba465cb3c6bb1cfd88821582a78f358c80d9662079284bdbbd,
  0x24d4235cb924e86b9b3cbf9493d2ac0b9acb5c8b6797f111436b97ea1111454b9acada446ee2730566911a2d2646f7066d24bd679fa202f724649d3c2e60b311,
  0x9494998a22bf079c15fe1e7318588f294d79bb1c182a780a1604647ae70150849c2d4998b34a9845aa6cf292f3949553cca7aa4b51415ea72cd91bf429291858,
  0x163311165cc8ca18b198a53372c619e53c14a191e799fe3dac646d72169189bc15feb3142
          ]) (by decide +kernel))
          (br 123
           (chk 9 5 3 3 4 17 (p512 [
  0xd42c9c9fa2b5390e6a5e4ca188b0eb230439b3c64a4a5855b42e8e52cfd9cb0c8889c92253c458667d4e6228698c450b11148e0a7e92542e8e16b1156b0e8b2f,
  0xc5459bc94558f62b33966a8a514d75c8a1943b5c14a4850ac701668ab6bc8ca2a02203595164698d1e2a262cd17eb90a95cd26172b0c14961a22c45a4c9b48cc,
  0x534d4b2c2c3375386a2a57617299bcc4af9aea5a92a388b5493917a1392ddfcbfb0c47aaec6d70ad3095313161bfa26a3d1646434b4a22a09239c93966d8ca1c,
  0xbba8eca95b2734b5ed9e16a58a75264585323d562ad474e55d15667947b2a930d09d488a94e67aae939646ca5754ba4c5452d8282a8b298596330cab50430e23,
  0xaa72fc89a2ca29fa3f6722c3454e6222b602a12febda19631231119322a82b3c7b4d87b5387b23d56d70a121602cd2ba9cc4c889292e5813359345a4c8c3f593,
  0x7372be576e6bd89b23d7b156264ab50a2dfa216678c13de4c679928f18aa90cd8087b23e22a6af67a2b3050489af3daca8269e8b111636b83f66d966e28a9e94,
  0x9315a9ec45492ba60a734f2934514f9c992a2ae46b85ed39b5d3c6089c98288dae975961849b0e8
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 18 (p512 [
  0x6d2f598b318e3bc8cab5f862afc63aac871672f53a84454b189a561992ce5f114ac59c4c6b967151731dd131668997a56a7548b344445513a4cc52b5aa4d16fd,
  0x1353a145998e2fc832cc3da873728b236785f966899532f1ecc743895d0d4748c5894791c4c918d7549828f55c44a3a561fe26558f3989473cd134bdae48d135,
  0x9cb0ca55043462a6291580a848991580af646948a2a63154445099a4a87b5591548d36444ab48d06a79595322aa522a64b34d756e6e35d1312b8aa5e4c626455,
  0x9ae56c44809e6988f91e74950a22ff6390d26ea6a822fe92b98b8a92cf2fe5648d4192c0416a63c167251d41a4cc59a42cf326e7fc04a4be5268b0d1798cf888,
  0x89b3fc7fac4d716713539132277f2228693689a9d7e4c52921a6ba26a51e7231058599e183131633179868c4d0135c68a56aca47495ce862c545174d747a8452,
  0x14d5295e858a0230cd75097b0595a1453d2b61a8a98861b3e6e1cd5614795b0cab05e93b312b58652a8b0b438ab295624ad7e2c5ff111361ff112228f599376b,
  0x2479a6f011632998af494a62304f9798d14c5ae162ff53cb52fe022c486cc5059c90135e6e16c809a3052fc68ac4a49a280cc479a9e9ca8b2950882be482a033,
  0x4b16c6348c734d8cf29c6b96d068f060ac3250f323e8e85c8c44e4a5688986a45f25889b1e69aa9b5953e0252d459b8b1293019581788f53c8d354de82415815,
  0x30cab79ad7752f6399054045d2d92b334ff44de683092a46f92cc91c04ce30a32a9eb32fc39aade7492562cd6f2ade6b5dcc21df2418bf55d0c829737c94b689,
  0x43a6af922695a63391e695d7c4d8e6799131f91333531b7a6480966bf913
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
   )
   (br 149
    (br 105
     (br 143
      (chk 7 4 2 1 5 13 (p512 [
  0x74be1c3f51e556ba6785323a88b0c4760aa588f8ad768e30c4cbf4f70cd618c62d92a7b9568f91a9c4894d12f034b42bd61a3986cd829ee67c8f156f780a2341,
  0x3c441fb1d80a524159a40662414c751d861238e9e69cc05315a8fd23a51e2ab588d743cc896196a4a44760688b0c818a6b5a3921142b564caaa975d48d8e0df7,
  0x40c284cd7ed1c63c8ca
      ]) (by decide +kernel))
      (br 152
       (chk 8 7 4 4 4 18 (p512 [
  0xd68e14c8f7eaae2220b7712182dad5d1171167c043893a588b9a495d505ee7a94730cf58c8b9172fd8a8b9b28c3029f0b2f56d1661d745eaba22ca141c562329,
  0xd18a3152648451ed6a7d962a7ba8220b2f41ca3aacf37e947675693146396aa5abb1588ac43ce0a1265e94757d45b2c162aa0823ed6a09e6931227baae3a4542,
  0xa7aeb056254b305fa9797d063df60ac3574679524b5052a4968325e96c76231508ac16be979113ccf5a388ec84bec56d63e5113d48ec8515c389cc44f53cebb3,
  0x48453b0c96b24f31937e94b96d1c89ab679a8e53c66a5a62abf6551d1390b3c51e3a90bdc292969648ec84f3515728c982464b95e856ed6
       ]) (by decide +kernel))
       (br 136
        (chk 7 3 2 2 4 11 (p512 [
  0x7986508c347a46f57e8c58aa9ca0a4a40d9e1faab33d21588fd2fe020b583a848f3162a4b59325abed74a4c56b6404a4abb151215599e9722aa9538aac867b1d,
  0xaeab48d6227a96d752531d9e50455ac4cfadc4c4393915f4162939948832b462aa54b33b4190a4af51257aa262c4a96755a286fa2aaf59e843cbc9ca7a8f0c59,
  0xadc14f916b41f17152728aa5ac520b2925aaea2aabcf4a59417ea0618a41c
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 17 (p512 [
  0x116b24ab5977c6e2d9ecb94e8f8aab62069199e56d598aa3e52252fd0a2d87161f8a6aae1c47aae96c94202fd47d044160629dae8e14329484cf11350c565f19,
  0xbc829f228ef94be262a4978eb1497a0e314c182ac6b61077ac850348c3d5fa8290562c765251481897335422af16629077bc742d51e7999b2380d0424703678a,
  0x8ea42a19188391e454fdaf83351556a5d1cbb8455258ea6d1ecf1035263a66c8f170125abda3abf8f53165e494f548489a4a2a642484a97cb143f64281ac68e4,
  0x1ef694564aae96b28b1511539ad657879b3e9f1d23b25628b514f79c55291e65168e94c94afa8ec999a4de2a4b94f6759f1d509154743f63a3ce9e92b14a78f3,
  0x7172915b16bad9ee97b152962c53969485ea5559b238289e94f0519e7baff2319f2f56e264b4c51874bd8692c4d63159c5b34909f294b174f8ace47b91d5162a,
  0x59e63ce2b4f08ea7aa93f4f990bd58a073afd2491d154f0a2c852583bd4a2a0ef9509211ee8ea2a2e31d48dfa455f28f0abd1559b5959afc1cb8a3a28b0790bd,
  0x3ca28f7899eb25678ad92f678a3c1e7b2114957d1e97c54f70c347a9e97c8c9e88f4be2a7bc954ef924ab8a3a8aac248430e4258c74918c92c63afd4948abe4b,
  0x30d1329d162daa497d2d8a4bd133e88e98679c1d42f516b4f6425dd3756e2a335ee5264628b1528a8adac5b5458aa5a7b9eb25a39150c38adacf5265132aa79d,
  0x12562c1fb14c5aaa315555c8cf4547d6198b66a4c8a91562acaaaabc92cb425e3a162a15553d6691548e9efd29e53c
        ]) (by decide +kernel))
       )
      )
     )
     (br 123
      (chk 7 4 2 1 4 13 (p512 [
  0x65a89340e9e15303485235042d52191c04a0bf63a60e6223c94c95416baac6489923caeaacbd91926116b716f2329ccf14b16e46ab7ca163251d50467c8deb13,
  0x82d112d68a4b397a8ae9a29b8091d4151f24a8f9ea9322e820ee47a730540468a5a9348d9e09382a5c64e469b6b8668734985ba8537295044593662c057f0321,
  0x35e5fa0c948b768c8c9690629f055f98e12e5fadcc7b1a6e9324a68a721
      ]) (by decide +kernel))
      (br 129
       (br 143
        (chk 7 3 2 2 4 14 (p512 [
  0x66b8d77e91d35cc329658bf430d4582a3e329c94580ad416f23618cf4996130448d865799e999487380b345ad6e61866dad262454558879d14c17a8b55160341,
  0x315e09d2c6bad74d906b59562e4489faa1159248da7a9fa732bd86c12529c9ae156b735c121eb05b589bc387ae1c82a465babd862bc871864db5ccf4caa44d95,
  0x48d29126f547449b5c7ea64828a12dcc991a96c
        ]) (by decide +kernel))
        (br 163
         (chk 8 3 2 2 5 15 (p512 [
  0xa116af30d8a26515304b5252f515e48d371158b5c9196a0ec8f689063346f25a2a5a35f499e63045093a43c4586514ff28b1540511b588ed54688b71330d56cf,
  0x64934462a4be164652344488c5488c2c445422ada260a3f3a33777aa9291fa3c99289abd8ac308e2d91d6253a91a221234dadcf330c4163268a7482a5a2da4e2,
  0x8a5165a18b136088587349a855242ca9306aad11368592651513227af24d42aaad4948b58c8932d54262dac8093649857c04b10a949ebd42aad043d63a91a224,
  0x40480b1511554475617e8a1316
         ]) (by decide +kernel))
         (chk 9 7 4 4 5 17 (p512 [
  0x353c97186415135bad55642d3d0935b915abdc45cce45091e2d48f8ac648e8315175761a4b290b555c9d22a96c7491a45164b482a5d1949971226b755c4552cf,
  0x3f45c66ae3fc42e329cad4b93348599a8cbd48e9726bc4443c056e1e75724437b0c4ea5ab713a61b34f655d654f47fa2610f4323d7250c45011298ca02cd4991,
  0x3d25d26d70ae7f88ead42e17e618c33cd6a66a2c4ba0d0e00b23cf34751982ad42d4669190ec3335ae59445972589060c32e6ca8b20d6a30d9b050c333461a3c,
  0x35bc754f88a02b53057e554a12d4ab96ef509130586aea8729142a1c059b0b1197ea224a54b48d198a82c622b54a67a0b9446beb730c414a1af913619e7150f3,
  0x25ca4ed63d4117235b8b73446d33e91548a15a8b71ea8f60c142de6e55cb72855222c9b60a5458e46abcbc61cf53797755a1d8610179ddd370c35ba5ea184554,
  0xf96f1d316a197f015953d44c5b9375c9871566a4c7a97750d5e16991bd51d55ca1aaa5a53755d2655aa5a232a8cc14b12aaff5156a2a4c12d539464d190a2d63,
  0xa292992a0aa65e252a09931d1a2a2c542be528ac66d63152d2d5397f888a5e79c548ec0421d0779abd7e4dd15252c55544aa0a5fabc4de22b5618b12848f2e45,
  0x9a5897e57a222ac89adcc329e8ec462a514a29ea8b2ac4c956bf80e2d5508ac445bc0488a3b2957b147aa524f5298e8b8c751322b25505524f48ac4d6a455011,
  0x23b11464578c354ca45799b011365588b2ae02275868f1
         ]) (by decide +kernel))
        )
       )
       (br 138
        (br 87
         (chk 8 5 3 3 4 14 (p512 [
  0xa08b3091aa5b0c68972ab0ad619568fc58f93f4aba5b4f25a91ce58a494b5119829f2ab6b923585215652d2471918e6698424ac56099a7ea34a7abab929d4313,
  0x8c47a4d0b9b9474dcc7068bf4cd3d9569d918f91a28c91949bf57e4452357d3d6285f9cc58c960b8f63457f2312167cbf185423e959415238fc654b53b0c8ca4,
  0xcc629365c94366983156f324c90c458f0b111858ab33a66bcc55d8d421e72318e94c758a3f5113052318eaba0eaba1afc7c8ad3456342d3a23d2618e9d23d565,
  0x414b13e45bc754f35c51d394860a22df29295951462a4d4f0c12c521c1c8c80d2d2d63b
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 23 (p512 [
  0xcaa49096ab129203e99c8f21d42c38c9e658bf422d42498cf9cc058e17eb59366bad52e172bf33cc7172bd17293067c64b9508b9a1d5c5ccb424d2da1be616cd,
  0xba31eaeab8592618f1d35c5297248d014c5162e56b5d23a6baba4cdade697033eb291926a14b456be450bf58613ac333d0135d3608349a4647b0ca48a124d218,
  0x4ea625b86f4dd4520d26acb0c4693a58926d70b724d426baaf4f1a2918a3e1c379069312f5349d50a9d863455655e9efd40632c70c78ea9e6b9051ccb931c476,
  0xd237ec4e96247210c1898f3a5abf3122624e9244646afc757e21723060a228b82a96c3126d79b8a798b310cf246a12de92d11618297f1196826d5b68c4c57e46,
  0x4529ae444589ef3e89aacaea9e7ebcc33d111a288ab46ba26a1829117ea6c58a42529e64dc06460c182a62f3246304aca9ecf29e0a21c6794f0588b0ca498251,
  0xd9168311d525a2608c1acd7d86344665296898280a851f314898cf618cc48ac461a2646a1d11558f329e61a232944c88d6458a23396b8568adba8cf45c14b6bf,
  0xabc2e0a9bc1d8633d47224fd1fb496b8d71af0518655a1653a8485cb6260decf10ea5906c32ade6c1093525e626c98b062618313439572f549152932277325eb,
  0x1eb729c61b5c6bbcc42847a845b8a18ca4d865392330d5630dae35de6b529e2944d99e5fae6161423e97247a8ecf13ab7048be48cbf475a4932870b785a242ca,
  0x12705112419
         ]) (by decide +kernel))
        )
        (br 126
         (chk 9 5 3 3 4 18 (p512 [
  0x395d4e55ec508552d162ba57516a5d1d8eb189864926d74052e30a31d6347058d1d1fae8c72c51f54c744a6ba3e541465534530663a5c5a8c344d8e4ba9e46ab,
  0xd53a498994f57e4c58e48c9b294af47e027fa5c4398ea59113251952d399492152d052baa2abd8a5754b53856e531d1af1f18f01798c11ae69d82152aea97476,
  0x24e5280b3489e4d5ebf18e898b1a5263b0d4e2c462b0cf3090c4de661b1c79858c4529406ba16ec33cd5244cb13cd0166abe8e13aa584319a8292d5ec38fc8c2,
  0xaba4eb0c9b18ab7082b15861ede680a4c15f43a0a7f9cd6312d86a70e63d9e71f41a6eaf1623158623a12662d1e2629602f36390144cabaeec318679d1c242a1,
  0x4de41882d2d394e833632909cc4aa0b4b5396514aa724e22285e6474c16282864298d1d1d23b29588a7cde022534b5ac938fb1c1268b274b50e654b1de644c45,
  0x6f0df1935cc9548255114396ea94eb0c1ed11474a541c1bc093e48749c148361b150128eb119a9ea9c28
         ]) (by decide +kernel))
         (chk 8 4 2 2 4 16 (p512 [
  0x925a498bf48d5e2dcb2afd232325fa46af31e0ac3142c3aaa58a7a61c974652380ad4aa8af2d6a182a0220ac358eaf4f8585354fb2b1698c2cf52c4c733e26cd,
  0x14f5b58a3ac51f476824754347e0218e57bfd075164a304f9131b5d6cac8c1b2a3b292d6a0a971f08b50a7aff17e3d50515ea794c1d8655d8350c4c51f4660a9,
  0x22c3157859493fd31678ff80c64404ad274cf13ab18292596882a334b10541d432961bd45b82daa53985a0e465477ac4c4b6622d7052230b61c7c8f85888b4cc,
  0xa9e538d75ac14b4c05561ae7b21650add2f4dc8c4e926949314a672a594952ca495750d558b23a96aca85cc59e1527319f4b538ab2aaa1b56cf4a467d2c94ce6,
  0x1432622ac49c15529cb456b252a2a161af495563a42e6216a92a5a98bfd9e2736b495435153180bcc58a02c3a8215e6b
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 133
     (br 123
      (br 155
       (chk 8 3 2 2 6 14 (p512 [
  0x18b94990d88a8445b24889eaaecb4b5a2267c7450d0551cc5236187c95ac354c439364a51d6184da1d26a12df23126c96394f03bc452351b0cab931aeb1d5739,
  0xf4f9890dae8bdaaec35756b29f1164c7496aba8a85665aaeb0d92192c35ee3a47515889237c8aeca69e474cd5751523abf33e639b06090af547546a78c10ae4,
  0x1110cd61a2a68a9eaeca4a78935143061a88a465595c459566f618a7883a0d4361ca6e263b24be92630cbf4569e24ed65c4cd19ab19495b2
       ]) (by decide +kernel))
       (br 165
        (chk 8 4 2 2 4 16 (p512 [
  0x996c8999e619df46344899f26892d98d1c66a2668ab56a4e52fb5a6c868a92d691183697a96a286c966c0ca3a6261aac2ba4455d6493d635059cb0e525aa274f,
  0x46464a5134459215a7aca6e24a531262c7246829ce72a707aa625b5b997979050b6a12fc9cda58d6890d44c3ac4486a9246b1aadae8c32fd2311582a5a47a468,
  0x16f5755b16fa1c4d6b2fcb702b4b54e92a4c96ca645942872c69c8a90b52da1c7e293051432d445312635d263a312298ca56e65d775eda397a0c4
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 16 (p512 [
  0x222294a5b492c73d2474513d88a2a2b65b131929498a2c61b1d1865196a264c39cac331ae8b958c5cb249c8a95a6424c62a60e53493062a64256e735740e9eab,
  0xba5c9423eadd262cef52ce66cf5439185b9528b28c8e992b596a5c51592525619095b9c829942c5a8e4627349054a2b0728c9ece6b30d96949147839469ccb66,
  0x8e8f5474889eac1a3b5da4a2767186c18f523d454e51daee2c4b545475862f559516ba1dd3989a85372319e5b929818ee112a7adccf29d3620d3926d1616a41a,
  0x9498ed754650d1351c4e5675fe863d511628bfd0d1350e54a1913474ca50eda44d1d8ad745362616d9ca8ec329488bd51daea8d03458f53444895a669113e91e,
  0x52a58a20c1ea265b50e5458e7241529445924463b5d53888d9d6d4f490a2289b14bfd0cb097ea1147899ea3d48aa8672d12228a85b41456c4586284ad7a90352,
  0xeb0c7cb441dd865bb243261ab50e6668695a9135ecfe1f37f41d0e62d43534a1aaf5d5b91d15b4367a0f372d02d8233145bb499ab712d065ec214c73eac61bc8,
  0x6230e4294a3acf41e6c55d83306398b6c35358bca93d44cf5242509265968643622475113266231c88d1da2a6e54988a3916b0c45424c9a231d935d5f8869eaa,
  0xa7972989f2cd23a10348b259b69306525f48a90a9332abead34990afca3a3a192c324e521869b24e4250e0655d433d50303e5ed422deae7aa3ac3126a3a06bf2,
  0x3d41cc8bcab0ca3a3a23b152d6
        ]) (by decide +kernel))
       )
      )
      (br 129
       (chk 9 4 2 2 5 19 (p512 [
  0x18b15ac6532cd06f2fccf1ed2e305431ec608f6a1e1c306ea8a99aaad5c45546a2a1e6a4047b202b4c65159b8b12ae9b8a3475574dd661eaa34755767c66734f,
  0xd6ba30cb54bed74511d518e26096b416ae302a1645715a90d1928e91d48982c39483aa8b292471d1198fa3a91ad60233cc317e618c364d649ec745199e51d576,
  0x3ba734b14b5c4c98ca2a88cdd864e4f54443251988b44609a288d7497dae92ff15e8c891a84c90875690a48992b52deb1abe2248d290c988b0c91a7a80a6e82a,
  0x4755d34693142a3075304c92735d4d9270d5a888dc50d23286d349689b36a1d1616c8f12da18d141a2d9e325231929ca475d5ad66046a34f4b1a4739444888ae,
  0x5cfa4449962a3076ab8ee9cb3c79a2220b3d9c894c152d8ab0c618c35c4d19ca1a8aa663a193194448fa8e324b130ca55b8ae5acc92cd2f1d5aaa4305698892f,
  0x6cb951a5d6b1d25a64a724e6ae60e1a889113450511267ce52252529435198a92913d9490f392923ccc128cca9c89b5e98b306aec327255c7f61acdea4544549,
  0x721565ec454d919054f4cf8c850ce6d234511969694b53daaadc5693627b2354ca322258a45124152d8a94a28d8659d1c649432e5013cd7e2854316e9b58816a,
  0x724e480a72d10999cc7d2218a853045097e21d32574d123d1661a8c948c39c9fc94850992d15ba455ef5083599434b5152d69c91151b44c35b8914b882a7ac32,
  0xb94e53d13964982af2d51923216ec957c349b84e716a126cc148c444f6463256b8c9a22d7193469212eb914650da55723e28d5761c66
       ]) (by decide +kernel))
       (br 138
        (chk 9 6 4 3 5 15 (p512 [
  0xf0ad6795e63dacacaaf4f0415897ea7a644e6d6a7a3aa71572f4838c854d952d98b0c6197a4b5e64a44b63258d6565568c331d222b461cb55952d379cc3542cd,
  0xb553e7253e530d2321fd82f91578c966a1a7a24261e1d4f5961a7d5792f485130b9b2cc494a636d17a7c9672cd0dabc643e70f2d13153e7286a3b3749907474a,
  0x4b23a6891d96a96bf1672a63a9ccde22c720a5aa325c8b52fc60632948b1989f4b90bf7ca32c71724152d464b3aba5d7a1e6b95b453cb55c95ab31864855a798,
  0xd249692d48586aec4c58d149696144e0b3179857dad5d2464c8a14b652c48c351cb749b44654b13469296aa63a28cd158430c5de3b5da4ac323292526724b68f,
  0xc436434b10d61a632d30e3460a61e1b19a390d14256a32243614670e3030dacb0c16af921b8761ad6ff18a8694b90a333113644d2f50956d19c896c344b69655,
  0x25e9295794f2ba5ad24bd4169614286b0c51abb31968af4c54b4b52ef314561a26525574a5214dd137c8c3c64aba0a96c4efe2925ecc4af2922eec3908f968c8,
  0x98444af9e942b6b0cc5ac8a4d2cab4dca5a224166e8cdacd118682a3244549265055aa424151150a2c28cb3b5a5e621374a6234b46494a3305a7ce44c4aba2d4,
  0x5287f23d865fa26832b27f8c32ad424b4bf48e229145886911a5c848694588a9b2323290c147fcb55f4712f68949889618696616ea3aae28e8b52f0ec3296d18,
  0xaccc448e929e94948572f927a4c65a5154f91c4448e930d2265e9115f9662e4ff30cbf3a8d1246c32acaeafd22514ff44cc33e4
        ]) (by decide +kernel))
        (chk 9 5 3 2 6 18 (p512 [
  0x15192973db5c056a20f05265011664ca8c9704dc06aa5995b41e1a535f2af07328d4d58e0a9321a4c837b0cb199f014363256469caf51926b7106c382d5e9ecd,
  0x5ed618324507b5a5a25aa6e1eab6528a989191375586ac4476aab5cf446706a1843cf54357957465395097f4e5434c63e414832fd694652608758eca8ea8a57c,
  0x4b5a45f92e30d634c9069320a26d6341b4ec58c958d2e4158e52d1931d8631d1933d331f186a58596b25968b61828c72fe02af20e80971404a2d6cb4a8b3d8cd,
  0x1bcf320e3e1e6c92864dc16ae24cbf119639472d1924a97e50abcb282dca9b2a5b594761aa1a330512d8cbe4a390d466b28990637c7c82d5f2a29c9910786acf,
  0xd4931a94b0f0d0ab4ec458628c9326cc313661d5cafb5c74829464988741cb4b1ca32845095b05262f99690d284a72ca96919a6a735521b4311d86cf55e234c9,
  0x3107c1a862dcb51f1394ed2cd0acaa392d5970eab6184dcb5a331142868ab5697e5553698923414a4a9a30296d0d054c70e73262a495e5554988aa53968837c1,
  0x85192aa82a3250e0f876197db5d144049759a96498b340493b3875244f9465112aa276328392d2be1a88e1d866354d688b5b5bfc50e5a8fa1a4d486a3f05b598,
  0x345259e9198288893869f2911228c9465c5398294d7c89188a9cb09f288a3357183869f28c92d14e48c34f94642c61a7ca32b5c392d68c4c3e6aa80855a0e7ca,
  0x4
        ]) (by decide +kernel))
       )
      )
     )
     (br 129
      (br 181
       (br 143
        (chk 7 4 2 1 4 11 (p512 [
  0xcdcda3190b33de528c8d113d4a5a2b72cc3f4b19cc663aab2923345996e2dd8759949574b2524e454a2b1d14660bd4f64543dd8659ce5560ab9cc750552eb341,
  0xc37e85b986d7609eb2919e152609af730a3549826f6189
        ]) (by decide +kernel))
        (br 151
         (chk 6 5 3 3 5 14 (p512 [
  0x84b19492968c749ec549ea9311828c92fd252b315203074469622b0d4448a9eec30c3a29eb250cd1fe02bfa087bb0c8719267acc836994734c9ca96a0c55fe8b,
  0x28ef53fc405262ddee18729061a
         ]) (by decide +kernel))
         (br 154
          (chk 7 2 1 1 3 11 (p512 [
  0xd0f594c95935f11d4c89ea031d20f4f558334c135d13296187aa84a3b4cc12ad0129f1167c642ae024e466d1d158ca4a7bd0480a1a23261a4af54565230e234b,
  0x27288c94accf494a22266c24a5399291150d1
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x1304264c186b25152dab09eb4118b61a3a80a2ad327aa19a71194864c14be9067998635caf30f12559a6931538c9a61a72945956cf19e94d2c6ba2a8ebde4b39,
  0xec2cf01a2986ab156af986f7a0866a9a8ac04d1415194a511a5c943442de3269cf5264f4d10755b9a6558d359ac482acec5a398d1a62dd93737b90d286a127ab,
  0xcf3cc41cf76195e0b15e45a0c4591e41caface82aacaf119078b0f683acda6186a29eacd30430e231519269c043d480d14c194a2ab723a7a982a28d78a8af809,
  0xb344054fb4b04afa024a4ffb793d2a5812d5456786695e5aacd268b08099f114a68a60aad158c9114751923ab49526091d5a4b4b0cab22345af8898cca59257c,
  0x719435561731ed6717d6e438fd34c875598689a2d04b4a325197350dfa3dc8ad0eb288d2c2d3115a99a35d82252c123acd3d91d575564750110167a3a619fe82,
  0x65cc83106b9adc153474996928d6eb38e8b128c51b0286b35ea1e661bf4499e6cd19a8698657adc5894630d0d66bd45499a336027bb5c51c5516574fd4045096,
  0xe468d0c18d166095654c3455c46be55c868c1aba654534632c9106c590e3dc22deea394723c569931105dcd8657d3d15944c648ec553221c8f23a9959b4c6898,
  0x8a28eb4d150e1756557aacc0ac28898215a8ea85113061a0c16b9eacf30c30ccd4999e8b23aab4c99168c647e9521628b668b7a19ea14258b34c186a222a4cd2,
  0x8686f162549830d799114768e0a92d92eb92c449b462a2ce8635cae9830d28715678d11fab94f5430d18e8d1b3a87154356e8b04cae4d130e3a19e5bd25435a6,
  0x5cc6f145548a125d5e4f582d10c349a646b8d18e91d
          ]) (by decide +kernel))
         )
        )
       )
       (br 160
        (chk 8 4 2 1 4 17 (p512 [
  0x2c4e966bbdc20a8aa031db98b5162a355c61b6291a8af545448d6f012a7051398ea2654e0a23ab780aaf16404f51ae7aadc40566a69017aa8ca3c14cfca6971f,
  0x6f51646a9adc8eb0c3358682a4c8acbc69ade496a6619534968a91aaf162d2cd14701a5ca48988eac37358e1a9ba022029cc764a21a525875920a91bd54f31a9,
  0x2446729ac1dbe46a9926b70b12d45ba8e3a578a3a7aaf164d46b8cd2bd661e6d734cf54786f10dacd1d472344696514f517e7ad2e5f010c9434a5406e6043c19,
  0x8ab7ec8c55c163248c55a4c8ca1ac1446722931d1fe61a46578bf4bca37e926a9a0a48c49ce571414ad55e2c83a32445254bcfe52523496df4b68c548ca4a23a,
  0x1671d0ab59d194e64688a0e89d2ca3a6e0ab52f06a3c8e9252cd7928d752c336c251
        ]) (by decide +kernel))
        (br 140
         (chk 8 5 2 2 5 16 (p512 [
  0x28a3c450589e6d5630cd7223252b32d4a4566227fa2a94a74928cf7ea22ac91189ac4416b31f14694c0696d11fa82a724e5560cf51aae022233548cab41e974f,
  0x5d3727ab70b182a6a88ad5071ea94a2688a8e9725095919233fede2c461e1e3e2fd2619f7348c5a93654c74c30b1a2c95a344c6493958d8b20258aa6b1e563a9,
  0x5a8a3a6d471fa594716e585395d4a551a8b1f0f623cbf5187e8b74755b3c8fac240a4f2ac320a3251da29822478380a2a11d80d9d15415132224e63b9b55867b,
  0x17524d1f2025b51351d012fc2cd0e8b678cf8f8ff11669966cf47d1e4548aa72cf247475ba0f4b146478712052644d154a4b319e2d4fd5c6be57d1c
         ]) (by decide +kernel))
         (br 165
          (chk 8 4 3 2 4 17 (p512 [
  0x299a1aecf51c8cab808b39ee3f56ef535c1aecfc3a8e7218668b33390d1acca468c168f1f1e6ac879ace4bc8e024d67248c61b3c92d0d078884e5471148dff4f,
  0x8692aee7f11168a5e48d293464b699cbdc9a8b31ec92912689371591a5248c9199294c94aca535d669697ac0448eb22a78d5c451a4b81161a995364b07599489,
  0x2dcb0a5f8ba4b469bb0cd144543acca430cd18aa261865195286bfd13888f54f6534724a8693750eb2585714955958e221eb2944492a23635c6925b5133d4d11,
  0xc5a268ac1492ab29791562e464bd139cb44c924aaf9532de7a45422d9e61e1c8ad752f7f913456b3110b1277026561a688fd4bd37087
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 17 (p512 [
  0xfd54d6ea1b24a2ab6522471d44e731f162172a334cf716e9bae851bf5a25764a5ccc955494a3eb9222afa2c043deae21c972a660bdc7b99f015191583d3d578b,
  0x978e9251a289a4c68b3e731510d8ea4aa29351a66491d16e51d76e75f0589532530e3a64a6f2354e2226c5263a89d7460c9672f712330cc92b60a0d167aa7050,
  0xd1069e3461bf51591a1b392ce59da29cd2403f51972474d71b8df235bc063e1930d44416ea1c459283d14bbabe2c5a6a9a8613b0551c748991120a91adc3f5a2,
  0xcbc5fabe415114dd461fe5e4750134cde0cf012ce8edfd392fe5091f9511d406fe4a91d9cc956f237b91d2845bb246bb04476baa2c94324c161a64a29457aa3a,
  0xf435623349522a929a2b12badcff1835b90135ebe7fdcede21a35d524e99ac3186b724ad11fea79114155a8ec545ba6e6b9a70149860a2a8ea22c323a688b792,
  0xa5a4649a33910d9caa464c063b2510d5b98635e2a2de025fd1522a8099a4ab5c4dcb780a526f3fe4622219cd78ab56c31466555397a1c969a2ff3f91519a5f88,
  0x7cf3222aad4d864a43f65a94d25014f55568c747e9059c9a22bf11265493244f6228eb465b1323a5ccc194a922d4c13f44e63a89e8da280913c3c7c606229ca6,
  0x4448ad4ca199280896a734955496a1aaad8c80d4c80d0eba4b55518164d
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 161
       (chk 9 3 2 2 5 15 (p512 [
  0x239ca52c14c65b150a48ff0124b2991a0e4550760d2390abe9644c7b2ac9692d4bebb15157215ac97a3e0cf8f9fefd6886bc7ed697272caa527fa0eb5abeb6f3,
  0xaed64f48099e7cc8c31e47291077aa922b32f9491341e7b2117e82a5230c5ac4d2341c30f06234fe67b1c35d6a989fe83ad697508ff4bd313563051a67b1d7a1,
  0xd671f4b99c92231d931340556fd2ee4a5495771a2a4b90f541adcbaa9e726bbde972316661d5eb198235e266389383853cc18a98663c1c80a2a086b1c14c18fa,
  0x91f18e6696a9d7ca23391ae27ad759c0466b36aa88ab360a4f52d7c8b330dea524b380c846392922d8633d77aa8c72ce1ed4ec30c331f0eb39c8f580868b1c31,
  0x62a18f1113561cc5fe29e45bf56525a92a9f15bb86bc9492d7def4b23a44d010529aea380a1ac78a9112233903f6393967c7d29243017e8949f2a32ccab0b961,
  0xf2628ed7d46c31535fd744741f2c37e99b5f3df2a8b18a8aaa60fd1563aee4148ed6d164144c50e678ada3ed14f65a5fbf42fdfa7cc8546ab06bcf4cf7e9313e,
  0xcf2fc57aa67f8b
       ]) (by decide +kernel))
       (br 145
        (br 123
         (chk 9 5 2 2 5 17 (p512 [
  0x4a3f113f4b9c04a3a5ab0a9ad71495b9866ba034ba09472bb1d5ed4b136bfbe505405630b13d88f5a98e23d522957b16a8f51b5cafaf65cd15a4a527cd164aab,
  0x45b0a3b1f1454760a898c326d3923a9cae4b4a72ad32623490f65cc04474975191e41501b4851c456ad71ae949019c9fb372266b85ab5d1e5bd2eba0b4b0b1da,
  0x8bc98f94449cd2501978aca2622b39a6a525662216cc92eb398296726cbf31516c35bd2c969394874e516fe1f313518524f69b94711536f644d67a59113e49c9,
  0x58c5e99e3d925505ea47e269b699ae44c31a9c8ff05272fd4454ec30ee415152d51e35cb6a2aac99c7747d8647e269b2022bef94462624489decfd0cfc5c45ea,
  0x6445054756f1f23afd1428f8f6214a15fc770cd3d57fa3a3c7b0de23a993d91f1f20337ae8a29f251d1d390f651c742b4a31edeb0192b4f169b19e44c4b94e8b,
  0xf93263c4e3e5f5414f45b62b25327376b8ad5151d2728e9f488afe3db5c2b4f588a0a9c87b6ba3b5d20a94a72b6a2a2c311a2a3b25242415159c85b6bcdc5dd4,
  0x231d51c4c5252544d86525a7772263364a679a216cbf8f588b0d130c3a0a4b1db382cb11a49eb9d11561a2680d04506c6a3b4461a26454cdb3c95425248ed04b,
  0xa6a4a6366e16f054557fb98497165bb144298e7d222a0a4a7aa6ea141b0c378f523b5f0aeafa65862
         ]) (by decide +kernel))
         (br 85
          (chk 9 5 3 3 4 15 (p512 [
  0x5e1c314d12b98e53e9c8698e218fe679aea3619492cef3314b7a8ca714ea4adc4561a3f632146fdc5969a5d1d29a0880b1cd31a6b799ea316fb295588d2e9f21,
  0x4731d9e62b0c4f6227cb4489d05fb2d166b390d3ccb3a58adc59ae28d1d4e4f34454544c9b919584cf4f6265cbf48e9825951d7ea031568877296c734c6998ea,
  0x638419dc915193927491554c922d6e2f5e713a5bf49ca8e4b8569a3051a288a1a7ca8c8eafd8e32431d86a2ca42271f64c341ed8ea3c4428e2af96996133c509,
  0x88ca264ab4c4bb3d1e5651d44d6f1f12aa693a44d064882750648c4e7246541246aa11688b451922b418e8b731e02a3c598b14e8f28c3b94e29c64d1c50a2d1e,
  0xa2c49757d15a243448c4519119cab0f454758604dae76f80a2b1d30c8ea9e822f4af23a5095e89adc8688f588b72759e516528a8b534e03110c7618b0b1da253,
  0x2798af404d763897405a629c5396f134dd6335e72f915e61a72a79ae53ca79af594e4a4a7ad33054b808a330cd72fdf311119139acc7caaa731123e888b731e3,
  0xbd18235e9f191e6a3a732928e8e92960b44a79ae53cd71466b95f618cc345f962798f31253468ea30f68fac5ae13657c75a65cd830120
          ]) (by decide +kernel))
          (br 144
           (chk 8 4 2 1 4 17 (p512 [
  0xc9157990d29c3ce1a8cac5377b10d79d2e8e436534110d44692b98a35fe52809014b460e5a245017ae4caaa02578cf22a94adedeb4d842c6fd67a528ac46974f,
  0x49197e91914bc5b1caf20a7eb062a16162e8e22e7afd15f158996752489e545fa5a50dede6d10f3296af14979922bfa861a7c9498885896637e0cb38fd525194,
  0xfd4153726c3f4af4468e445a74bcff1518e9e95e2bca33d8d321b2945536a71a628cd32be96c51ea3b9672932f28cad35e9629cd721a59acf2f4db3f0ec320a9,
  0x4348891152696a72762a14959cd753c35370a7a3aca699aef527b459488b3fcf5167bda9652eca8acbc1bd36284f535cb6a3678772dcaf454518776995f4b628,
  0x1470a73fd3725d665b9471bcff2dca74ddecaf99e2e4a12b5e617dcbd247999e88c4d674b19e28cee889112bc77a5877c5b4c7a90d4e54d464ff3f511a5911
           ]) (by decide +kernel))
           (br 165
            (chk 9 3 2 1 5 18 (p512 [
  0x4cc73d857c156e29cc75bcd751b0e2a2269b0ee6387731cf65b8f913617ace91519114f47cdb45398f393270ec30f96267a94d7444d862c2a3c4d464bb45fb1f,
  0x54899a6327293156ec925289acef3a79630a6af68268bd4799727aa234f80bf44a61a82880a0a67a8c35cf6638c7435054d9671334c5052e539255b99ecd18e3,
  0x1931359d395dd5988e1d86624f94d529ae8b2a9b47273152267f9135192f3d27b196890d444868f514679c4d8a8c8b6acf133356347232bbca6823e465c919ed,
  0x94730586d129e5654f3d9fe2cdab60e9301578a7b0e231527a33e222e65a4f5190832459e8a9195ec4459e7af908ce2deb292329487aca4f9466c24552946542,
  0x17c9a3630c7a78a7e0df2f319a6b8bd18938a0cb379c04b699fb2aee3e72a92ce6924f492a7a1a6799c563b2a92293614e98af92922def3a7ca451a725ac645b,
  0x30d3e433e2711079a74bf28df24e60a5b54f566024346899586d84b0a6a94d3c7ca02b1c957a051b5e4ab3a7af958482b44b0ca65a4a505344f90c77cc945396,
  0x6295d53cc194c1425d9
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0xba265a9a24d9fe344b5094a0ab33da862a69a9c809150c74d854ace63c44d17e8c78aa6f956183b98ec322225ec7619a31518630e2b2d2927ea5affc3b3d177b,
  0x5769d1c6287cc947fa8a3ccffa0a84d14444168a51d82564ff4153a62b0e2b6f07731d8a3351d1f294b1c51937599052c58e64d7ea110561a3b118a9fc649425,
  0x94a5fa8c7325e2ad1678c51297a9a29ebf4798b74443cece9bd047e68c54142cd59a3a4950d315116191959cf555486a22aab1486bcdfa30c66ac6639862c4ee,
  0xe2ac3b78bf31cd351d41404c30f561ca44344191a5faf58647d1d4362715538699fac11a6be9428ac44bfa73291158ca5a59ca194e1c618ff639e63992e28450,
  0xf4dd11163a4c0682202cd26ed392c54d123e44da22c50155486a3347a0bf7061fe89c54868b77e94725a8ad6567699ff4118ed10fa689254368ef307ea1b3d44,
  0x9c34929a6f38a91d08969d049d344c39a2aab0dfa304d31a621bf5625041668ed0525809f21ae92b3f013e5e6828b331d33150defd18e79b463e4948f9293e51,
  0x4abfa8e8ec565ad308ec150d5185b0ee5b94ea37e85396b1d1865392f05434538571dca76196afd1fa86cb5a71f06f2b2b1a3a82acc5653ab1b0cacac6565635,
  0x6f0f661a027f29e2b98ecf7eacca08cf8ea1a30c51b3e222027cb34bf20a5fb1c57a5ca291e2bd05474bf638af4be045151da4a4b1108559d0da495ea78a9112,
  0xc7334539170513782c444bdaf0d21a29d4f46652464f54a48f67bf433e325898223258b5e1a1ec50b344ca4ac11feac99aaf808c730caf2d6222dcff20258a2b
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 121
         (br 143
          (chk 8 4 2 2 5 13 (p512 [
  0x7a6ed34ba6c5796b2d451ec29e8eec325a0ea7d4dd2d535aea32cdfa1dd9b22a908c367c86cb5213b94723d6da62ce90d053758c4d8997eacc346d64cb5d2eab,
  0xae5ad87215a8772024b66e908c3505213bd6da633435d412ddad132d61dda75b5786358c1830d4056a6895b9ba1c4b62a40480c548093b215aacc5498296b3c3,
  0x42d325a698d74bc5428e0a89986d11ae17da24c896dce2a454fd2d6add2458a6483908d130c3065b1529241a5a19e809fb6b9bc8542304830d79ba5afd0fe56d,
  0x2bc82d753710561a6e414c128e5a2c6
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0x113182a02203474a4cf63c852512d574ad17e96d861a92a63152ee9892d8a97730c438fd664b4a621da6405291019096194c34929af15b98b319b4783a2e972f,
  0xc90b3c8eb45361fc49849c152d8aa2e264744c9864a4c38e8b189bf44a563210d36088757cd717e809ae9721a4bb4c4bc1e8235d294c6bb1509767a02d1ad90,
  0x296b5495a6639a23d466a6cc3186a08d386d6e522ccd330d259ec860f372421466196698c56826889eb463a146d331e4a2c26b97258663152023e62a96c940db,
  0xd47356435834134c6395e938adac8ac4c34e8e1fc972acaf2ce029682263f5ce4298a84a7cb49098eaf8ad2d17071a63070133c3f6d6a0d6e42a5a5a23b2912e,
  0x165315a7d6d135589aa8ef544d413452d17280931a790192c548a869a1d1398898c569eaba581867cb4e4a68d1c5bc934a58e618c32ac9325da652547a0857db,
  0xf0fa1f5016985ad67215aa5d362bca393a4ba7a80b4c868a392943b4cc7828af24246b4e831523a504b5c74c315e61b1e42314ce92163c74506ce62d162a4744,
  0xb154b4e42405a21735b2020f92bd1ed614eb6cd10d28652a913b2d0a127602282c13f90551c86d6c7e4347f0ff5b49c5456d6b4b449ab696c55a634d2d4557ea,
  0x82989a0abb311565ea92f92c45fae62a1527c93aa10f95a97ecf0c750a7a7e9eab1908c709eac6425c9255cd497ca0b1557d2c64894d052d30e2a454b11628a8,
  0x5b0cab1c3fa8e2a4b47cc554722b2111522afda0aba7cabc4c52d62863b04f98a91590a8eb6ab272668931268ec142bcb62a8b28214f507375b4f65a588a0c34,
  0xfd19c772bc98a5a5f8183415ccc4f98a91590890963470de871dd3622b2d26c456427cafc475798f
          ]) (by decide +kernel))
         )
         (br 137
          (br 151
           (chk 8 4 2 1 4 16 (p512 [
  0xea62b2e1cb285b272d1a8e2ad1678a334cb997e69952b11a29c97531ee68e8a396f413455d24469ab51d5e85b49939abc549ca1b2d10e47448a3b5d7eb3eb69b,
  0x66b11a25cca9a097e436bac57e869a5a8c90568b0c5f9a6594d39c8f94b4935695f6bd0455df298d762b5b14e619a29682f4d39ca9d830b68ea4e2a595672728,
  0x1a26b986fd087415732bed72b526c19318e8b7474b997e59a4d4f152ba3445b863699
           ]) (by decide +kernel))
           (br 85
            (chk 9 5 3 3 5 17 (p512 [
  0x6b26be5242a6e6ae97fd3a8b1d11d2d47cb1c51afcb7532c24c52154b035f11e57d77699212be92b4b1116af951e6e8235d3116f1f4d457d929ca8e92c4696f7,
  0x8cad94e2396b5f47c69aee63a3ec1b3df32123a4895da391dbb92114f2de2264d4d7796890c74a3a63710378fe3aa756c5763a929f39b13d1af2588cb44c5f28,
  0x9ce2d4b28c5c851e5586689955d53555682fd152a0c1e8e314af166b133c51e4aa08cf54b4ebe31c519a616aa95bd391a715c595fadbf44e4a9a393969c363a2,
  0x1514b678cf5749891d61d4b61aba8fd1c678cf27586aed4c8ca5a33ca9cb63ad123296d048fa3b357e8ab9a619f2d2dd4760a33058a93d47ca0a3f1534df3390,
  0x79b0d38f91196d2e7a2628fe2c4f6628fd7496b4448a5b4b23b419abf4526825253d1823f682688fd344c78ecc4abc660a869f20a398c14f946420b4751b1daf,
  0x3a394b28ed314ba3aeea38f863aaf4716a69c7d622dc25b4c5ba8d9e282890c782c7ccf6b94b0d1a9a931f11f8e92223daecf9695d55d2d25a124f96992d3e54,
  0x33c326ef0541c43454a968
            ]) (by decide +kernel))
            (br 165
             (chk 8 4 2 1 5 16 (p512 [
  0xc95e5347f96bfc57e8e909fe5955ea4be516285195952d9ac546ba7251ee6574d74e57aa4a628f829eee5f96ec30ee92892dceeeafa6c5b16e96a4aafa2e22f7,
  0xdf2d29ad38693d27254e3e504d35ccc45794d16d462b536d14660a2d5532a633cb747ca0a44a5a39af2524aa3b5e6b8c5b9a3f217c8af07fbb96ec351c416928,
  0x31d4631d6ecf2dec08b764ae35f88861b4ca30f617e5b2d54628d6ecf7cc843356e519a619282a6c9896aa331682b4dfa4c55535c5aa5ac7a9c7c51ee6a4a622,
  0xd1b2ab62caffaa88296daecf9691109123d9e5eae3319abf48c96a15f473d562272f51fb475359e15e83b4c5196d8a1865bd1c15ac561dc44943f3d8b514ed3,
  0x5dcff18e0cd1e2ee873db3c31541554b1a38d30cf4197e459a6459e8a3b0d5d5057d4895fa48c356cb7
             ]) (by decide +kernel))
             (chk 9 4 2 1 4 19 (p512 [
  0x73955768e41dff5b4995b17e4189b56eaea4cc4afcb43351daf8c553eb663c8424c24c8398a5b05bd92d20f41ad8fd47460a157f1528eaf97e2fd5b64bdd6e8b,
  0x3920a9cd04d153eb65ec7f4d9074e521464bdb0f5714ea142860a1b7b9689b57c54aea2aafcf5fe4443b9056bd7c35ebe37bfc41e2a3f459ac498a428ec547ea,
  0x2dad95d1a69897f4162c889377732ac5af6485354297b29b0d8ed7dee2d4d3136adc648ca148cabc2bf31acc142e4d11a305afc762a2cc9b1a6a09053f8d7539,
  0x421ade82f705fcc52d14e54d4663c746997e98a9e917e88ea5aa7b4dee34d8390b3c64a5a889314b4f71ef1125b07486835f4dd6c69ade3f93926248531a3bf5,
  0xac8586bf5782cd7b5fae75334c59bfe9e23e47e6b474f45f9a634ebaa0cc44e63e66cd39885798ed18ec544362b2d0f560e8e31e9e68c84ae9214e4b8b0643cc,
  0x308ebdea6a3afcffae95f2fc43b4c7f24c3788769d74c35988ca3e96abec3058a2afd2d87cb155f1628aa6ab68b19cbfda6162d366d048ea5b5d19a3f48acb48,
  0x5b15618afc84870c17b8f74b488abf215487bb4c6f1ef539c8b7668a3a72ab9aea326a7b9a68723b218ab0c2fe8e6b96e7a91566a4cffa088adcc47d15a3b36d,
  0x7ca3b1563b3c3e4fd33ea6c1c7c678d330c21ac390a2267d7e3a7cbdc2dcbf35dfa7b88f9a634def3119e7ba232d1ee464f7a39ff3912d9cb3454cd382a3254e,
  0x47642c354c5baee7f8a7698f91a6ff2dd8e18ef94155a0d131cb724e63054863b150a7ce50e538bbce4ad11d68adc868fd989ea90a9d463f4569fe
             ]) (by decide +kernel))
            )
           )
          )
          (chk 8 4 2 1 5 15 (p512 [
  0x86a34a662aba3c7c1cd99a389151dee648c761898c452d13a3f2c5fe30c8f679470468304b63b0c988ea7aaaa64c1c232a14c441ea6b1a3bfc98a92b9b3d372f,
  0x61c46724892180a2c21b214b67a8a857808a325a7745e0c7ea235b9bbfc536b211551d66222aca724a8ca5280b3d11a98539114a64a9b048992fd12e22c31051,
  0x229ad1d4f24240490d6d47a0935a7880c54444af5ab0ea78a3c56832114740682a7cd456cb536404ad304b7dac4062ac725d1613c3f23c968ad4063290a227b0,
  0x3dc4957aa4c055525a456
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
private theorem sub_13 : ClosedState 218 (0x2000000000000000000000000800400000000000000000000000000, 0xa2082080017ff000000000000000000000000000) :=
  (br 129
   (br 156
    (br 137
     (br 151
      (chk 7 3 2 2 4 13 (p512 [
  0x22dd477d8b74da2c429628f8d32ca8f27412c7f23d87732e686ca553126d1186c1a3867244832cd6ecf2b2162c7344b76784558e5bb3d8222a9334eae34e9f2b,
  0x570e31d069334c68eac43682c116a589a224d1f3153d53c5493a8696b4759826c8328d6e699874747d82fb08334e52224c92b56234cd18a8670d382ad262d1d8,
  0x12d1294
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0x724c3eda68c8d33ee523260a9ad1c3ec7dca505a390595adca5926ffa69293fc506228c9157f842aad5782882c542de1a5aa32b120ac5a582c6d2b77dd1d828b,
  0xc8995a8d38e854ae43ed6e61c3652655058c87dc752b688a1d1caf2229d0549fcafa396ec50a924cb7a3ac42b96ec5bfc50dfe16329828abca61b155994152d7,
  0x5062db7916d22fb16e55962c9869a95d55d2753d18e9982d1c969a62c2a6a86892c5931f16e2dd926994782a22415875794b0411565e0a88daeae3169e7bcac5,
  0x9f6f7a7d34678c5828ff64c33cc5869eb214168e53d479e8cdd05ee099a0a9b4b34c26682b133c52da664bd63e20acf16b86bdc146cf449a34326a1ee912c41f,
  0xf29464d0c15620fb7e9ea8cd1c549a657844926a17aca458c149693aff648af55d4b14b64a5af568894d9cb3bdea60af1a6c5b59218a921345579ec7467bfca0,
  0xd5052770e6995f6121ab388aa436110db0dad67a38bd51eef4b0c931cafb58a95554b28d2d2be834314b34e8e6193b5759ca44868e51c5063ea39fb21548a5a8,
  0x325a518b3a864b5a311264245f6b16391141496d2c21cb95b4917dd1d1f5496b0c388a0b476982bec2b92a667a5a2de9658433cb97bbee8eabc34d18a96d4343,
  0xa0c75197aa2a3ee1a4660a222a3d9d1f4d6960ab5ac442acff8f962c9a18c7475050d32bcf651a87470af3d946a1cf69e2dca0a974727a3153d69da48cc56aeb,
  0x63afb07fdae427db4d05167584c77d9a6274f59a851dae4319a38d3414968f7147889fd261fd3efb26a9e9ef4b090dae221a27f8eaae9ecf24247521588fb628,
  0x5044e8a7de682d11414d8b1504938c84da972169bfd350d3a0c35051ae5b8ff34311b3a7a7ba3e59cff0f7b3c4521a191109d2baacc4
      ]) (by decide +kernel))
     )
     (br 167
      (chk 9 5 2 2 4 17 (p512 [
  0xa843b0d6a648b93d5672f4648a91161cdc829727a9013265e6866e4362359a58d71929bacc459214956667a32a911625f11599214959e8cad4416329bd36ab0b,
  0xd4828af5997358c5cdae429ad1e324ad192a6196b6cbe22869af15080cf632455a34d15322ca13453610e7928d972bd86c12228291197a4acbace6e24b351868,
  0xdc888f311155cd74d52e63b3e2a7b9ff431ae32d5e5a89b244b9956c35155221a8ea5c49aad7232c54acd9218b2b173213d4459430d2a72560861945829eb4d4,
  0x9a690b057232dea4bc82b16af921b190143696222cb2bcaba9c5482d3429663a6cd33ee5ec19ba4a29b21121828cf7acbd414d5259589733c4ba5b1129ac98eb,
  0xaac622cb404122cf54e22fb19e8a9727ab0430e226588eb0df669dae5ea5cf486a0268867bec569534b3262234486aa4c19084babe69c54cf2427d9a2a910e67,
  0x17d94d30490a5e7e9a3152430120aab28aa6859c15114b52f8a9114558acb18696a2afb9bd1c29ab13063292857d2da3aa7151f6cbb06222a7157f9e630cd105,
  0x5c44521678feb931c4592f410c14352efb3d65e46431d872f304f31e74d9bc0458a9268a0219ef544501658ba983050b133e428ab4ed62cccf0a92d69167a0b1,
  0x8cd5d732b061cbc6195f5cc4465bfc3172fa9a967fcb8c730cb925e34c9dbd8ffb1c8497b44968d15b4c797a431149cdc31e965669a92a822d4ab296c388a425,
  0xc110e63982232a1314d17e87db44c524e22152c3182ac8fb57cb588b3c4855258a4dae12662b0cd7578cf2ac56849c459e65a5c4985ac459e9a9e6d71113060a,
  0x3fcc331c9b34e67a9ab519e
      ]) (by decide +kernel))
      (br 96
       (br 125
        (chk 7 4 2 2 5 10 (p512 [
  0x59465bb1e9a8aa5f1f0b7b194d4649ec44679ef63252a694d9ed66be464a6dec13d6eb3d8ca6d668e06745b3e562b2b6c8c61d4cb1ada5b6523149d96d1e6ed7,
  0x2e49522482a7b1140482c5488a6f4705
        ]) (by decide +kernel))
        (br 146
         (chk 7 3 2 2 5 15 (p512 [
  0xfa8cd323eb38f742d6e51d2d499182dcab82cad1f0b4d955928e96a4c8d9e4f50142c1e51985cdd43a991923f234866a3de82f515748e3e679359092382a16ff,
  0x8d37858b69432394885c8d199a891bdcc5246cf2870b1ee628c53de1642e422d4b728d9f59829374a50586b5c107055a4414ab379acc91811f4c935d6616af8a,
  0x14b94c7d212969ec2d2b0f7142cf918b385c1451a3e2c49d4d91f4
         ]) (by decide +kernel))
         (br 127
          (chk 8 3 2 2 4 15 (p512 [
  0x350d054490d679674547a91588d2c85d4d054dd1c4d656345058a92d4d44ba5ef54861611ea11a6993463e9d0fa26a9b1e648d049921667a2a4da2e1a26692b1,
  0xf94d5256b0b534536518d745d2e164660a8904b696f5a6a6a1a34b22c5ac16462971fa18f516a8fd2c54c1656cf166465eaa184565eb3b0cc7222a321622eceb,
  0xed434bc5ac4521454b587d2f43689b2d4d430cd3a58b74a8c32644dad5470d8
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 19 (p512 [
  0x666f0b15f4895757541aca6e22496a32cf88cadae27b4725d371225196961c14a3942808ab0d67d19ea3a76ba48e7b2126f0d2562aa3196c9ba8d86a0c65ea8b,
  0x483d63ea1d2c7aa3e86aac82cadee43447e1b6d565634116767a8e9b8aacad378285751d372be224050585929414828c5243015651124305a393d4a43450194d,
  0x91b5e222842475926491a5cf6558da9598e48c7c27b0b315af11968a693a4f4a3b6c052d8c89b2461f5425ac462ad108cd5cb3a4486a32a331d357a94b5662a9,
  0x8206470b47d6b9ed646793a415594dadb2b6bad4a3acaaaa7a246a3d753d9b879a42f50f2519212752e31cd7156a5c2c6bc869a2dd5559e7b23242b5808484a3,
  0x8b3cf60a5553d888a3a851f17c4da168f11985d5c1215893b4747d36b70b78fdac85d0c2850552e8f3723e2c57d85a6a2cb1542d1f2fb3580db448d354de0282,
  0x58b19ea36c16ae3d47ad75799bc2cac93d7a8b918eab2b26ba7eae3d65ecf25a90c7c42c91c7e9a9ead646497c846d7ac0656c32469591f48d939aa7a4f6169b,
  0xabacd9e462db4b1ee9ea029094b8fd64828abc7cf724682aaf163cd77654f741696f51116bdeca596d146aea3dea2027aa238725288dcd23acc2e6e1ae9d3d4b,
  0x5e26a6b9eaaac0419c8f28daf192234914d4f555808a34855523dea7527a26daf7d296234c9a695f47e523de0ab715e8291e5baaa3dc51b465bd2dae47c8fa7a,
  0xf5085c663e3265e42d9e69890b4e56217194a5054adaf6b10d96a42ac87a98b699935719219e51d2deaab975486030b203298faa6404a593680aae5190590bd6,
  0x217014ac2853695d8c6989128c79968915a4a11423a9e48fd564629b0b4be1a48d054dc6320a9793b2b26e42
          ]) (by decide +kernel))
         )
        )
       )
       (br 127
        (br 163
         (chk 8 4 2 1 4 15 (p512 [
  0xf09e6995e1fcaf65a177b9b9154751fa1acca59ea829679087aa177116b8fa1721548b54dc5aa6f153d5a21fa89435934d086cf57b52cc71ea9d8c94b969a6cf,
  0x930a5ed5315f1f8ca23410b58c8cb9b8c7978659873750622d121a8f8969a6b1c7d1221c894b61647d0b57d634988fa92a110590a653a2654147d0b5887f34ca,
  0xc735c5891263a430d415110d331e4288dac24e3269a5e242a12a61a88b0cb08b19eace828c7232829a76b0fd8c9a69bb0e429
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 20 (p512 [
  0xf42ccf12b67a2a2976b1668347552b5576224848caba9919e19632b4a4619f0d90ad491c956224c7f23e4192e5a8fea92645aa464babc52d6b1121657bd5a33d,
  0x593716a8eb455d1198a99e4955f0d32523858a4a4b5f4ac0ff235af2e57d9ea1c54932329b94b4de1b0b45ac4a68b99b9194350b4dd2b3d47aa168eae6422d72,
  0x5ed1141b39197e854f2e8f9414158724b534dc566e494fd26e4da0b1547e4620aa4b3c346471fa58a5c7e865856d4354b0b7688d33261b1f5265e16b052971f9,
  0xe1a99a5c2c283235363e07f9bc551f4ac8fbd457e6f1142e420a9194991525ad363e47cfefd19f112230ba5861bf424cc37ed350b444136b5499966189b8fc56,
  0x76935f91b3c8fcad73211525262a97c44868c73f4b54365e3f4509fb4da584cc653ac928655e427a937484c9978b924667936a11429092f50e22b5324578d730,
  0x5a4d4222a82cdd4b4ad23a0ae42769a9a8cf47d0d2f6938a8ad26d752ce7ea1a95b3c6791630d2b4da4cf51fa3f9327aa4a9d54855e3ea484c96a9b49c552305,
  0x6961ad1f276464990522ccb52e6f1509333d4623b1f256cfb894b254932cc86c54cf4144999e82ad5255096745505a0aa4699055a9154c88fb3ee22971f1369,
  0x26d7529aa0a1b4b09d24d86a0a545
         ]) (by decide +kernel))
        )
        (br 142
         (chk 9 4 3 2 4 17 (p512 [
  0x4b0c2052191a5e232448864dc8c429724dcbd524bd1548d62b58882acbda390b2a4632304b91cbc4bbd5a33d08aad45a966bcabb478292d324cf4553d8f9f743,
  0xaecf2920f4b0a544dac56b15f0d282f5a38cfabc7ecf19067a471fafaa72519e47d2f5892357d1f045a46b5a3a3fa15c6327a8d39088ca5e4daa46992f217195,
  0x7a8b13dcf597d35924354d3dcb18f99769c5756290d9cf519e919ea58cbcafacea9c550b16b97ac71f68d241491acb2c8bec2c56ab0c2ccf5068e8f86731caf1,
  0x92f48d6b055888b32ccb91eab2ba7b9f75f1f651ebaa9afb6718daf849b0e8f2f42e222cefb0b13cb027a9ef47091ac60a3eccb7bcbc61aba57566abc2ca387a,
  0x663ca4b13dd9222cc70c767d1ece34c2d541afb245a9a6a0acccf8fa170d03cc8c91b4d8648d2f5a8c30cf97a469924697ad5720634d8b92bd2f14da3a475d4c,
  0x96b47b398b9794d2bf6318648a75f62bf4d96b44618d14d95f15f4d2d4b358b24c3aba326ce3465e254b394697b469a29ac9ab9230f764a1491a0bd426d621a,
  0x2bc7dae52d2c217f5
         ]) (by decide +kernel))
         (br 87
          (chk 9 4 2 2 6 19 (p512 [
  0x293a8090b7ad1e86196808f530e971f42c47a523cc8f27d6a32da731c8f6193d4647ac05162bb01a0d1c8a941494b6b5d9b3d888b2c8f618a3a3ecb4fcde46b3,
  0xb3212b27acb461a528aabe1aeb52a5071f34e8e565454044968b4b0f64153e9492641511a2d1c88a0a2b43723e3222265acb0e6e27acb2969696d5166f0b1268,
  0x80b0cf516227542c911f5483c9ea6bc8e021864dc7dfad1ac94129701485153f447c82ac6462d617192ef2b297671ee3d60a2c61680cde8b4d18735e16af88ca,
  0x8a90b3f479a474112e7eb46da284809427b2024090132646c30c342e035d093649434124650929504c92c664c8e3e4bb45ea47d0d5acb512b4dcd30c7958eea1,
  0xbb2d2b7ec7ca3a0a485053dc50a8dea3d50b2035d54d2b1ef21416b337121a39ee1ae9652d162ad964f4659eb1f3deb36791b0c9595d1a2a0c064621ab134541,
  0x5a8e2e4b5829fab70c5a394759c85a8f054a56ef545c8c4454742d259ba568f895c0511ac94b13d5257f7a8d15250162d1c95a1657d6ea385b8f74528d2b7a85,
  0xea3d45b942d14d946f7a08f742c7ba4a4ed643cd3631963575351970b486b30119279946244d1242c694701659210f27b25da642d214a4bd4ebd5322f262d1c8,
  0x3168e445ef450bd324b13d96ed71291eaab4647aa3688b7216cb11f4dbcc1e53635a2282a1759196799476d2162868eafa3f455a94b51d1122a7ed145b63ef51,
  0x506b2296416be85cdd2b2831f4968b150f542e96aa90b3d592a2a325890b47c64bd5450d780a3264a8a9d454fa42cf73144f616cb12a9e9ea4f51123e0da7569,
  0x12935c2de527baa73711935d6a4c9eb0b12b88a6a8592d949473cd0b16e85b4525b1a8220a85a5ab5
          ]) (by decide +kernel))
          (br 122
           (chk 9 4 2 1 4 18 (p512 [
  0xcaa64634d192a52159896aa425b0b54acd9325086ca66e325773cc5c92680cbd66095bdc7d2f3dd211eea3918d112d8fa1a40493698559471f435ee853f69b41,
  0xab678a6cb49d3dcf391a8c3dd8668d6e48c558f69596f2d21655a577558c91bde9aa98f81ef3d3f55233ca93dd472390b44486026884dd4680bdd1923e559968,
  0x3dc7f91862c8c933dd2b3d8a144b0d520fd61c8c9ba9659ae42ce42a926f1951a2ca69564e9460a9cb4f79baa4cf0a354c8e5280842cab4a69ac70b79690a7b8,
  0x548d31467eb0c69acc2cd6b90aa53a9910d256679263f4acd74f248d232112286b24137b1ab35d919354b9670114d156cf415871969890acd4d12197862c84a1,
  0x24293acf95c843dc96b263e32cad3cc7eae642192484fefd102856192b2cd01b58795ad058c9014b4b91235cad65ebdd463f4b324c91a054d24218b2159a9b6b,
  0xe858b92a49ba168724680a166792342ccf4051aa30c75097269a56321524991263c7c91bdcb8c2d92810ab9195a5181dc7c699ef232aeb35087b9a72355d5214,
  0x86a32859291d4895994591aa449bf45c9fa638893dccf2b8c93dd8a852167ba9a6299ea310bb8a0a9aa74464f25198e284f72cd3a85c041fcf791a6
           ]) (by decide +kernel))
           (br 162
            (chk 9 4 2 2 5 15 (p512 [
  0x5c974da57010cf8890b828818f882b4f1aad1e6858fb42d1911af34091fa0db49590a88a4682d7425f6b574b3a6f492bb5f1a7758888cabf374bd2b80cf56ab9,
  0xdd461b4ad0c497dacb327a0ac157923249a5262bf47ea0a7f232466c68fa52445294691156bec3f62a48d2f0ab3ee2b11b1aead122a88d055242c19ed1b19a65,
  0x5445474bc8fa569bc543392f7ba6f231a95d4f2ad619554642cd152bc05051068222a8fa6cb5cac8fc648aab5f6315494644dc8fbecd15062a4454754cb791b,
  0xd260b0b2be798c5554a4ad4c788949828404a98ac45a737246284b1c8e6eb388d9e87dcbd2926eab25eb7809492860af712388a564847b8cb97c44fda498a47d,
  0xa68a33472de232319e29290aa65e64c1427a3e5245ac04fd456ae1b48f926fd25e79957016391548c935bcac43aaea39553167a274508abb3cf3a5ad602296ab,
  0x2023ecd3a48c59e8a4ad4c959c451512f7d9564bec63ed29a58d3324b9bcc69993297ec7c27462942c98f89d8c85bb467a18
            ]) (by decide +kernel))
            (br 107
             (chk 9 4 3 2 6 18 (p512 [
  0x32d47e96a82d2c3dbee8e4552622b477b88c84d6bf6588b3c33e2279aa4f7958b199e4653786aa4828b345511a1886c5496db496d668e25b59275059bad6168b,
  0xf53d8c8b5ac89bc7d2b1932863f47193054d464ca5fa2cc58966518d1496322c75328e6e7db1c2f54b91bdc9b84898ef3162bd266462f4b385ad6029d111504a,
  0x8ccdc456b2588fb4de7b2b88895bec96a8425e1ac916e8f91147e86b58fd95db6523dc7d8cba3a56cf2aa4b4c6cf6b3291864da82bd91aa4494f242cf7535925,
  0x88aa0a795ac8d43111659267d923535ee32d539691f4b505a5cdeb2a318a464b1224618ee9b8fa5629b472aa9b9ee96d66162b32d1638aa1630d7aaf95f9093d,
  0x65b8509f469244994190527a3cc7f80a232306fc390b5b9a3154d9e562b525a9494728ef72d646a193d18f88a1a79cb54b18691a8286bde6e2d4a128e535ee90,
  0x8905649fe5a2648fa6a88a1c85c1485a3f2b19268a0a1373d21b5988cb4828c64388d20250a0a649bc874d8c32cd6d569e5122dc494b727b0527b1191a9a9b0d,
  0xde0250d1f5352351e161a29b18cb326452e3e0b64c8dc4f4464613e56cf246889014449b3462a55d1f5361642d9e4151f42eea7f3c8a14644bb444f4b3a6f598,
  0x8a90b234790d4152eb121648d8621d360c3b3e3d41b6ab4ae865ac95a47dfab696d1f50a42d1f2168fc8cce1a51196acc4452b47d726881e64d9ae7b23242a5c,
  0x26d230141515444909598a850a1479244
             ]) (by decide +kernel))
             (chk 8 4 3 2 4 20 (p512 [
  0x8c061a26f01858b34be2a8287da5a91e34d188cf4585554de4242d92243572ae9bad4b722ab1aba42d159a921a6b1c4557f6398a33a76024f48ad5c85cde232b,
  0xb8b516a96c3515444435526488adcd6b631936b979ee47eae4368f0b16386a2228e85c35054456a4950d4b58e42c64c15214464629685c0505a6cdc919e65c84,
  0xb0b14b1973a6c3592274534552764679bf52d68c7c3ed0d4398e195660fb67b1e4658c678ee63cbc86a474b8f82bf237ea1b1f5bd541ef4b55e3e86a0b2521a5,
  0x1f70132467d9c508abbdc951eeaba96baa8c34dfa48a5297b1c9195d4d581284f2799a6b50cb91a9611b2334d369d808cf1a659a829b908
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
    (br 160
     (br 148
      (chk 9 4 2 2 5 22 (p512 [
  0x2d6732e9a48b0b1f8082965f775a444e5f4db68d34be0e19248c7ca945513928bbabab5ad32f2bb4728f0795947119a9acaf5456465ed070918fc0523416ab45,
  0xc2a9c7c4751f184a1345934d7acb45861a968bda1a8f91f48b35690b0dee3f2d28e435627e99b211012031fa5a6ea37ac8c8f9855a54d7a8f51eb138c8528a55,
  0xd5552b3dd826890529443562b4905619e6c16ba027e9698edb46b94a60a9a52c47d4b64d0c54d270589a0e26e5e475fa5ed4722659b174314ba194797bdca1a,
  0x1ea31b4951ebaa1cae3afd2d651883325255596e22a4556955a4466b245ba3ed74492108b559934735d6255cabc548f986d74ac43519a3ac60ac120a18ecd9f7,
  0x23234752d5f0589c542c5212d2fba395a69aaa2947b9632164846549a3c560a5a4598afa1c84aba3f054ae3aa914da597729acd242a3156a3abd62498a92bd47,
  0x9b25262266b92f770af5f95f51c975599af523b0511d3c99a475a6b31ae8ed35632105b98e57d1cd71f66bae42ad91a396e5192f2acb728d62638d752cc7509a,
  0x90b38fad2a191347c588952f4b7baad34b7ad345a6268ca02a523a15f474adea2ac7b4759268a0a122f521a59d47838f682966af12ea333436a7a82b4431caf8,
  0x113325011724351669d5c89d2c27b4750d4b89a6f6
      ]) (by decide +kernel))
      (br 149
       (chk 8 3 2 2 5 16 (p512 [
  0x7642f51eb0597bdc48ca524d5915ed13dcb9969458c8ff90891b354552e021eb2d4652131f45828a6b44f74847fac44f52182a3227b2131d625ecc796bd5831f,
  0x1ca54168b4707ae0d477e95e5c94766860e9a3ee8f1dae94f14b47179a7a6ea3bcc5acbe8b010af2d4f5838cd0ab182b783a9af591a0a1ea83a0b47b58a28a1d,
  0x1141d9590cdc48e232f2228c9754f64244ca4c46ba1ae4d9d4ab3f460bd54f1613f6ba35a32a59eaaf9187e9ea446ee3d51960a1d4a664d3dd4b0d2e0e3f47ec,
  0x41c3d511bc9af2114a4869ad11
       ]) (by decide +kernel))
       (br 151
        (chk 9 4 3 2 6 19 (p512 [
  0x791f2b56da28344bfa7a8a8b1867948ed22db4559ad4234bf2bea18a91516b3d59b357301162ac9fa669014951fa5a9e2025ca0af7202cd2a4fda292347e5afb,
  0x22d6a5f93e2fd75abac7151ee17a375a97f4bac91fa4a247eaae8fb259a22acd3f4162b5614d18ada42062a7e8c29a315b4a24c920f11a28a121a9e83c8d4d1a,
  0x7b8b4aae355a98f1507b8d56a57d4a91d2e9e7a85fc54ad2948aa3e91ac4b18bf48c4dde64550e9f556b2a4a84b3a86684838690a13632cbf45c5523a791f0f7,
  0x99a0cd4a838cd3d56e4347561b2c516229088f45dac86d2e8e30c5b28a869eacb11152a468b0f586d3592f72462d43de4a8f88dafd2d638a91521a8a9b507b48,
  0xca3c54f347c20ab57f9867aa3ecb1154597eaadada33d2429e886b0e9653ca7a8ac32943c90d3d596b5c844157261b45224452152490a23792230d18669d3ca2,
  0xb98ed112158a2ab32223d562c1105325168f91147e9622b133d51fc391144d1569e0c61a9632da2bdb5d1c30cff49b060ff30cfecb5ae8e3fd5758cb958aaa51,
  0x7e96344a487ac851126566b121b1521ac322a888b548d62b70795890d8a91f4549952b2c7a90eba89bb9ada7fd2ef6303213d5111a288c544ca2a6198ea54985,
  0xa248c469737b3164b73660bd4afb1b4b32d92aac7c56aba868ff079869727a9a72158a3e242f347d92162872f47fc14f54b51f6891541cf522a455236890d64c,
  0x3fb370634c9b49c34498b52b4d35c86d3fe4b1116e618fd48b4424d2518ecd30e1af30b39ea5cb029bbda8632d
        ]) (by decide +kernel))
        (br 145
         (br 123
          (chk 7 2 1 1 4 12 (p512 [
  0xc45511699ae2234583868a6c88b256f4b16e23b112ddf6a5a0e475074c8c308f2f27dcf63aa2a97113d49ec1d56584609724acf49ea0f013d42be2283b457b47,
  0x111479468088f28d577b2c62c74588bec8fa6e106cd1494dd57117dd4
          ]) (by decide +kernel))
          (br 163
           (chk 9 5 3 3 4 17 (p512 [
  0xa8098720d1919a486c68ca8b8929e90dd62a31b0d8f869bd4339ea2b27ac35016b9013d5a6a2a6c35e2a8fdd6f6434b0e652121a80c1c7e99a22d628ad9e96f3,
  0xfb751ae7aaea88d2c9bd75075e91d2bc5096645aac5097257966bd19a5295e11941d565eabda2fd242f5a2ac4ba8c908f346027dc76ba7aa8b1f0f5336423f68,
  0xfbae8cb41c6f27c80a0e7aaea7e9ac7f22a83aea7eaf619b154850737e9d32196578ee63946456c27ea0f1d182f552d56565631fb013444f63a5595e5cc44a79,
  0xaaabd22a337897ea66ba1fa751eaab59c33af44cac646567445755e8f555a3c6ba8d07a5c0427ec635cf541e964457552ef63043fd8df61fa698b765d9c66982,
  0xab917aad548ab2f5427ea1a7f1616156ab4aea698b5584fd358284ce5ca32bd669491675935d4f518fd0a365d9d7b0f59e9967de8c68e22ba8a38e9eaab2229b,
  0xc12d416956a352cc4a3afd159b0c34558d651aa630d7a17
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 14 (p512 [
  0xd54daec05452f655a02f5a98f516125cc78aabaa69eb0129a5599680b269629a3ed7479c646395e9b86f31cb74dd9a474f34956b01119ba95e28d82f5515631f,
  0xa45199a7fbf432ec65a54b0fba7e5dae4b96f5bc543ccd7a58f325ca3335ea1af4f5ed823cd1d5594fa6c841eb6f4866ea5b075d9eac4336028aa8a2dd192b25,
  0x9a2df37ae89b972b4d3c524fb0f697a7c7486a224895b630b92bcff4066e63a3c465fe28e9ef328a4de9ab707dd8e9e436960f260ac74f3ff2ed78a88899b755,
  0x2dcf326e4969f3d1153cd753f69e83d2c35e6f5d29e9bade2bcd722cfea35a8b7d2c6b60c7dabb371f64658e6b8f3b1857bccbd31cc328e974f66c047e863c65,
  0x14d869720fabd2ad5325c3d9ae4fa84474c75594b28d7aa9889fc7a93d464a32cec3a595e8e91d4dc3f4ae52d375bcd63fabcb7aa6c70fe1ad5e45a6ea38a897,
  0x66d84b7d34669e652bf431ca3a794f4dec63074f6bc44a79ae475fad1
           ]) (by decide +kernel))
          )
         )
         (chk 9 5 3 3 4 18 (p512 [
  0x29058fa9ab1147b1c5431e3eab3ee6e51cb714789aa6a7c45ee1571549537446022d71d3cc2bd7e5496ab13dc4f5578a91551cf33de43354dc476227bcb60f43,
  0xc6aab17452023d6c6f39bc1c909574851d9eaca2dd254862a0c15bc544751249cb52525a63ad6a5bd4599723ceb289a6b2119a90935c2a9a4b56b52deac98f85,
  0x8a8c9fa232c3e2de62c2a389babc54b0d14bbaa72528e9ba9a92bce3f011629aa5a12550972cdc7455a6ac91a67ba4a52e7ab1889fa8a96362c90b16486b2c32,
  0x996a3969b1ac5e7372d62ae22a9992a58b5a42d74763e21a889a36ba388ac845cc445a54a9ea2b4747d539b9212d252e4a9e92560c4492cdd1f9abdc53e2a30e,
  0x995ecbbdc7c2c6c6d5a3f3d7f91f1a20feff416c71518264d76a6222b30c12b49ada57788c841635160b6165af60a12b6929ec464315115aec7e8e51406f169e,
  0x2aff52e42415a3250cb8a91d7acd5631f058e43118aa6a17b60c7d632c71516349a3ec30a7a8b638ac46be21cb76ac6b8ff7b317731863d4a2c955730e57a4c6,
  0x4a27a92b05ead1449195752125a8c9925b95720a96a4b152aea5bda6c79a1a4d52d25a86c54a5a390546535326a6ab1a2fb4985aa32ff4742d4a98aa33053d42,
  0x5f2421a6b34563a445ff4722aa5a7b4f9aac454a0a59ca3cb5216895726a52da660c54cac14f551451e5aae8d39e72d4d51d7ab24566a6a39e61825bc552d9ea,
  0x52d3516b9ec351d0fea7c1453c34e8e6b87ad1e3a53e23219e9
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 161
      (br 125
       (chk 8 4 2 1 4 15 (p512 [
  0xb98f11a785bc765e1229712eb914f8aa5aa9335267b96d3354f08b53e2261c88b5e3b5d11169daea7cb68f2b22a5dc97305630b720b2d4d563a3c55ae8699b37,
  0xf7948f780a4c5169e86945404a95763a66a2d9e21c94a3a9ea5c439fd7e33c88d1c679298e99a2a51da2883a5ddc13e2666a1c8ec056f2f063d8e3a6b977169b,
  0x6799282d16ce4354d20b693468f290f75fa3a41482c548ab0652415a21a3293de5b4921a8e88ec45014348ea3c9f27a80a2666a0c8e92d274a2acaa93de22514,
  0x514a2c954b2cb2d159226ba96b042dd47518f74b4fe2dd16a51260c97badc60b3ebe1af6916931cc1a9a9b2d19f4b15f
       ]) (by decide +kernel))
       (br 148
        (chk 8 4 2 2 5 19 (p512 [
  0xb8982ac8b5292e83bd5112971357833d0748bd511156649eb135c8aacbcf331665973a32d288e568a59c838c744aaccb4163a2a5a1146b4abeb723b474462b2d,
  0x1ac11e7152270592afc35cc117e1edeb4b66a2a1058ac2cf568cdc1af6728d2f41d1f0c785957870f785997a316e47d2154e2c1aea5639476d7aa2222c6395aa,
  0x85b04cc89d4454a2a51159d164ac90ab18355869fa2ccc1828f521acd304fda5857d551141444d8e51a3a828a557d148ec54c16894b09d898b37aa3a66d14556,
  0x32cf75482c63aa28b789a1715578ab2353d56582d10cd44c679ae95d2d832521a475667b9961eb0b4bd13a5863c75052223d5134769a44ed345688b320258d2c,
  0x8ec5490ad27eaccc12c2d71ea6b8a2c545de3acf
        ]) (by decide +kernel))
        (br 136
         (br 149
          (chk 7 2 1 1 4 11 (p512 [
  0x5a8eaf0aba8e8b67b05734f23b5919e41497294cf5a867c14fa2dc4954967ad4af0a533e8e8ac845a9126295f5918a20a5ad7d9e85cf5164f4af28ec941526d7,
  0x1cd2513d42d7e51d92b522aa3a5e9eaa46465aaeabc82a8eb1a7a51ca398ecf28ec1ae8b532e96ff1526494b31d477f94b41485d54a3a2b2d0a3cb59e8aaa48
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 21 (p512 [
  0x4a0aff33ca5c4c5abdc9b8d14dcb15a992d74764a0c9979576b23aa39fecb1fe83aaab8d2c326970ba788aa0eb553c8ab4492a5f0522653d135965a92d2e7aa9,
  0x555a9a2b9156c996b046b8f7514d79687fd15139788a92fa3cb63a19f05b588ecbd2d2b296945c2aaba31ae899139792d9be1c7f992829ef6b5a91518e4b56a6,
  0xc9216345492462a67bfc82a9641d931344a74a5abaac9497fa2635c7b42d151934b9295652d071eea3c4d0b35e4218e4894635ed2a5a26892acaea2a85885cf5,
  0xa7b7125f01a5955404acc94496aaa3bfc5ab5e6ea32ee9092557a2a8e897a3ab507b9a59e52a2b2524a9bb469232c65dc5924dc52e5e9bd244b556c9838a520e,
  0x5852eea3a1cbd12d52e16a3a433728f135996b54e0eaf2165c95e187aeaab2f8287f3dccf5a4496f2ae8b52e63aa2c2c8991d44972ab9687f9730b4f44b4b985,
  0x6aa793dd923dcffa591532e6e15a86a2485b24ab03db254a6bb465ac70ab528f74f4a532497969712ae962d48ac2c8a99685d144564aa3bfe6e2dd47898a5cb,
  0xfd13a594b226b755c1c6ba3a11d5ca4b15225426493755e0222d4b26e85b2d0727a85a5e8eae4c91ae8ec04f221a92a24a3a3a7fa2a6ba16b93265ab30558754,
  0x37858ff648ff4dc67dac67c2d128b1378aad667a4c32d92475473dc67c2d1324e5a57d719ba946796b6586597f2fa790b2172f7fa274b28a4b63a2de269baac2,
  0x1424bcb425d727f935474b73fcb124cbc2c6ff5162b370ad25c2e60b6b97a261732d22b
          ]) (by decide +kernel))
         )
         (chk 9 5 2 2 5 20 (p512 [
  0x3c851f16a1eacd6ac3d966af19a10e897ab064a86c2c28cb3a5cbca2c566e574499af21514a2a42b78ab83ad4a2a42af12ba6a0e59b34559662ae0ea6d563b01,
  0x851f85a5632ca331cb317765a0e25d667bae65e52c4cb268f9e683a573543459a9e7a859ad5732f0f55593235cb2a9457e3f4d4d5e614a59b365e42d8325648a,
  0x82ab22c63bc152d8e8b732c609665b5c8cb4ad2d7acbccda16555928acd4574d716b59344f565cde8e3d468d1d4d51466c2c5cc767b210d72654509ed3e6ab4c,
  0x20e52c74ae99ea68cb33e9e5d6b222aa6c773204fa7ab35dd3c147aa5634f2ba7859c150d5a8f51eb1f083d7d5595c7460c2da2344858cb6379cb429eb333cb7,
  0xd4b54582a1a8ad34b8c753722b35b7896b052f06b93f05acc95350d782a6a9ba65ea15d53e568f822c9385b5e9a968cbafc1460949515723d65a64cbc7acddee,
  0x5a96a68b324a68abc65a8c959a2b5acc15351664999642c5aad70556893554fd958b30b3b9ac30b32c5acaeb2cd292acabeae8d15799b4544e3e28ab70a799ec,
  0x68939b9596854d5ac5859b2f1775650e5652b6b8aca5f794bd3ca28a699f2b4969f550a98e982668d1334c1d08d192d5caa8b12b282aab2f66a5a8ec36164ac6,
  0xa2dde3a43a1689cbc4b56a7b92da687ba5f2d2ba96d2cc944d1d7aa2b250cd9785e6aeb721d4f0b9548b9214c15aa5c6790e6b8acd7d6e930b75157266cbe0a8,
  0x14567c14bf16a2a52e2bc976ba8b1552cbc8fd28e8e16a548b5a6c154b3de3e52e2614757d225cadc24d1651b5c6bc4e2b2d051cd78ac14f38f9eb370
         ]) (by decide +kernel))
        )
       )
      )
      (br 155
       (br 125
        (chk 8 5 2 2 3 15 (p512 [
  0x552f64cf7968b59ac44b1abb015cd3c2f4a5455230c728e46ab8891522b1182891c547b8629ef6391a6a96c4497c05734505ed8ed25c8acc953dae9454365ecd,
  0x3d0c19e9fb498ac44161a4c56470112d8899335b1b5c918b1c8c32ca3a3cb622307158085e62a2f4ab3dd8b114ac3de5a95cbc809115262b23619231238a8bcc,
  0x74a68a6a5b294beba5b4889530db4d2c5262229abdd1f0e3f4a3a2a7ea1b29aeade594bb92e60a1b5320b2b96a961ee60c8c1269e9ef11a9cb492d2eb248c9e9,
  0x4f4c158cd14ac948bd4ae9a97d
        ]) (by decide +kernel))
        (br 167
         (chk 9 3 2 2 5 17 (p512 [
  0xd0d74ae2aa2d5e2258525444435116bd5c1a252d5daea3c555d6087aa1a9eb043058651d5cb0a9aaba565f8a6c959a48d6a0c592b05a2496ab5d0c357d16030b,
  0xc368b2c9087ac865e9acae8ef712b55e2a434aba7a869171521a4ad972968aa5abc514f27aaaec6a76322df494d53d28e7bae34528ab8d2c9197baaae24ae2a9,
  0x9a9a8bda9622d9221d4218643a6d8f0132c90996888c3197214050e25527630cb3d6432b97896c56a61ae61c4497c144849263a0aab20a514a4c5455a5ea5888,
  0xe21d16c32d2c78acbc49a8af316355d87119597d20ef30f52e457c19592b3355ecbe962fcd730d53242889795f59a5c8b49731548656a5cbef7012c22e56388a,
  0x388b1482a225a52369c6395ecb6ba5e345112236962c56574732e498f3ae841e428ac8ede3ceae1fd6fa28f328b83565215583de4c304bf31d63b28a13144397,
  0xce8aae888a0b2162911223931fb4d8a9150ff1131cf597b2c7a91516661c851988aaef648431cd7b0a9260a9b0519d90a6afd4445a5451faa51a655b06423052,
  0x16c99fb051423a8d730d1663c458a0f2a9d852f15e3e8ea5856a5a4a545c44a4ad22c7216b92162bf4d18a93d1a7455744169a83a5e31cb330e2228da3150ff2,
  0xa92c4fd163211664dd152d2ab6f8891148555689113ce96525110ab49d4d2f486f73d08790919183919fb21829217a9234d47ea7b218885ac44c73d65e22cfd1,
  0x619a61732f1ec97b1ca2a5e4be226195f063f51125e4be2252b0cab49cac57c8ccd54d4948894d82946a5b0c65c8f06b797b20ac349b5c2bb42b887ec8d15908,
  0x17b5bcd3222af0af4860a496229f090e0e5e25ea9d84d155c91a32fd16648d5e4bc45b14b354adf1165888cbd5343448bf4d5b2cabaaef763111
         ]) (by decide +kernel))
         (br 162
          (chk 8 4 3 2 4 16 (p512 [
  0x7325ee16f7b15e5fae48ab2ab8956c38892f0d379de468a5f7b14a79a328acad5da38b920e5cbccfd5766a19b2547d2fa68b3186888b3928b4ded65a6abe1701,
  0x54b698a48dee92b25a31109d1053fc9d24e8e95abc919e6b919651d1557973112f28fd25a2fd19a2d35f0b2c57072b121497074bb19155e51f14aaca8483a2ac,
  0xf74f865a0b234652d648ff3141695ea5b131524661bdc7b963acdc4b48c32b5535525ec9928c55953d59cafdc4c8969b3969629af465675a4b3a5f7bd1d1c9ed,
  0xabe8cae45c6bf572c32f8a858d87611795752f8a9632159851de69b052d2a48b5274a92f6465565a8c891a0e9696eb959c5798a85965222cca10c65ea5ec5142,
  0xf315f232c279d75252ae649e71927b4917b32d42aa8c38ca169e831def219788ca4363799792c4aea42d114990
          ]) (by decide +kernel))
          (br 127
           (chk 9 5 2 2 4 17 (p512 [
  0x124c306230b22232cc38a89b58d1d16305251195a982455aefd15230d824554b114e8fd444a5a3e14acba3c8488c64b092390a3288cf48ca4325296aed355ed1,
  0x1a2c566c916b2b1ae4e9669598ac1a3d74619965b90b47d713ccb62dd2e4552308236a225b5a84551ecb4ac48c5547d1965a56b5b1888a24c56088a8c33fd8cc,
  0xd2518a5a5aa33cf2a314f30cd8ac14a3bd6424851588d249a8b95ecb9a6cb2d2e3e4d4a4dcd8b4af2e2ab7b4ad26274cb52d923145a9a71525ea50b38296ab12,
  0x304a5c2c9d10b16ccb126834393f8722aa5982c3a389e8ad51d874b4949ea4ab1296ab98695c2d171103365ab50cb52eaab0c863e88962183773349985b24a6a,
  0x69ac36165a67b570b59a8b9316aa9291524b3dab8993cd611628a9266261a82ad68f212ce9e9690ff638a8b94f6aa2ab0b4f6ae5a5154f58715a9e8ad85b0e96,
  0x1aefd5e450b0c9ed8d250cd2fcc328d4785a1a535fb2d0b0d4cf3a391f51d892c4f329b61bca160a3c550b4493b4d3cd874b0c35c62a47e6a9296914
           ]) (by decide +kernel))
           (br 177
            (chk 8 4 2 1 4 16 (p512 [
  0xa0e61c8491a3e80bcd2f9e93d48deecd1235b923618aeddec27e91124616b11464fdc3abacba392baba96257613f451ec2a9986abaf296c149e93590cbd9b15,
  0xd262d2d0545890996af92661cf656d71351675d9091948e3e15da3ac5350c311facc965ea4c04a3c66965242dcc182a331f2ba5ea5f0128e97b2ef64be56099b,
  0x90c8c79c169252d1f4152548e32f524640488a0b214b56eab92d4848f8b14b56a2cebb471622d55d918c5b4cf4f7659535dc4868e5a519b0a5a4f64af3a59212,
  0x316d34b0c14860282cac5654b609591a6992468f982c3312acb468e2accb7b88b9e89eaab234d525b4855a57212ca9ab368fa46f312b2e6432f808584c2e2565,
  0x17af3445571ee82aae68896a462248632cb2422f56644497c06ee34701
            ]) (by decide +kernel))
            (br 107
             (chk 9 5 3 3 4 18 (p512 [
  0x4a43a7b6924acd2d2aead6030b25a90cac485494f557616e655e5711ac88cb348528cfd2328943468aba8c9fa90942a52169720a959878c8a13250592b05ea8b,
  0x949da59494648cb04971474d13d959694b6e711062adcf395a32fd689013dc5a6428cb2c3f5051fa9d949ee26a86a4aa6ad2f380d2cc2a928c919b9b062461a2,
  0x5788a1a4464a53408e9b05585253f53548d6a51eba2538f31e5852d5092f11119a3bf5a31527a8290b7b90560e4a20b0b2756a22a59a4b05436ba2922856b0b4,
  0x2e628ea32cec292901496ee4a6d34b2d323246495577aa332bacc84b38d154d3d2f755969fa2d260e1ca3953b4dcca4a47212a685d5caaaaf2bacc44c7987595,
  0x56d11aa99812355360bf69a1524056b0b1fa932de1ea86c65494ae163f50d94b044a50d85bded3570659e723829691e660a94b0c8d4248cb2a46d14b96962d57,
  0x3315fad107ea46b2bd93d334a9ae6285225a9e759858cd2d261c651f1728c94d42d1e232f35185ac2cf3b4d6697012f62a75d858f3959010c93360282a1a5ad7,
  0x58c0c16967ac9416548c94f360a1a43479cb4a9b68a97ab0c60bf428d25ac99a869fa26d290a396b0d052d50d3f697191253ceb29194d7a92925b05a4a3252cf,
  0x15382886a6d829
             ]) (by decide +kernel))
             (br 122
              (chk 9 5 2 2 4 17 (p512 [
  0x3b25824bd1f4f64247d070f74b9494b96c944150b60a4652521b4a9a322b0d3464b065a08fb069a8924d214072a1823052b3ce9769079294c1a6aa72d4864b19,
  0x7b2127b291839199679bf43ce9a2964260a572d0a5c0497a52c5182579f47997ea190c1da28b1575751f4bc69a3e9a23e462ae5fa475d1534f4bf52d5785da46,
  0x2f3050790897aaf219596f9195721b4d121b9c1cc12c2b7c8f2a4f4588f71ef672c36f919232cf474f5824bcb1bbc84c9ae87b859554979f6ba304bf3dd3a3ce,
  0xd5464ef663d1cbd9fa97a3e5ee8eab9473ccfda4a6c4b6528f98958507a3d2ca3aaacb296aa92f55d93629293dd432b90880c8d1f2aa79c867ad116196aae55d,
  0x6ab901798d32fe5ea507b30eb0a6ef6c599697883d1e57239087bc7d3d25691895284ea9798b7b8a14f53b2160b0c1e74d3243ce9b1f41e5225b291613f557bd,
  0x3dc97a3e62b4c5792ecb25ec4aae79a9416169c8e4285c0455c8fa970114a83cb6523cd354bc94a5e25f7bc0b179532
              ]) (by decide +kernel))
              (chk 8 5 2 2 5 17 (p512 [
  0xa18252d1665ca49ead5197e883b0d199687eb2c51e1a8c8b54bcc3496028f93b4b2aa43597234ae4248491aaaa390b4a696b30a9adb5d4b55794a42c15360acd,
  0xa90b21697a3e51d2c85d5c8590b41eae42e97292af19a69574ae7a20325080b2b6955e52a4a320d3b4ca52f55d6683d2c54e4aaba7a2e2c92d2c9acd2394d761,
  0x2da68c18cc144e92685a7a2e50731485a970d4f68e51d2114ba3bdd3e4a4a3a97692d357958bea1a34aa668d2e03110832be168fa0e42d4b10b60d7507a9969a,
  0xa5a160da8927cf748ed34d2565cd57aecf41e6c8cbc83c665aae891d752f8092312da5a0e919a72f624a5c9469bce430d2c279aae5564248646a4864a4b29599,
  0x42d2f24635d4d552ba97a46b52972129654d23aecd463aae
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 151
        (br 125
         (chk 9 5 2 2 5 18 (p512 [
  0xa54580bdc94911435434722262a3eb7ac8f7a787b96ea3853d0e4b84b45ad4aaa92a90b545a8e7b9465b952a52aaa7acca7a52c1bbc451f5c886a8abbc959b4b,
  0x6a224b84ba445991630eda48bf45363acd518ad12b22dee4d48b3fc752547c48a5633e3e88a943dd72970feb35ac042dcf794a92524aaa8ecf16ea3ace224045,
  0x2d63a2b31f4f5fb499684ec451f23a6482768eaa95acf88ad4a4bf4326929492344eda4a51f3f52222cfd95aa68ad10b7529592ee2b4b92859e598a3cae9b1d6,
  0xaa45493a245117ea0ac914ab48fd5096615b114aca15491d2b49151ae68b29159678c39e9ee5348984ed1e3a9ead4f71fac1a49059485e494d553d88d1d4d16d,
  0x9473dc89a92aaad4a3146c55c8a7bdd920fe2cc7f62d1d52524a3b14b79ed1464a3a589110b133e1aaac4d8222286a4460a22bfc4cb0c765a51c5999e2b4b361,
  0xa52535a7bdc0f786d25258eac42c53528e8efd4f433e8e53ca4b3d8643572c11520bbae69eaab3d3d29ebbb168e165b9d3d539acb4122c696f495a63a2b2c5a3,
  0x1cb1aaca6a5cd1c136619934954e3
         ]) (by decide +kernel))
         (br 148
          (chk 9 4 2 2 5 17 (p512 [
  0x687ac3505515018590d4962a8b115868cf7a982996687bd140599e455423a88ad14a53d5525196634d82c32ba404c9618a4bf4cd7a949a2dac9694660b45734b,
  0x2249592a92d280959888c944552b325a7e88b2ce028ab0586274c12c50528a7ab24ab8b31dc909fb4d28b69648b328a7ac855240582c328aae9fa7a9693dcf58,
  0x95ac347a2c7aa8a45b2ed6d3121bb84da5b1f485a22fcd392947404294b764a0a5662ac720a6490151bf4a492b3dd47ac844a6d92d325a514a53d64226d054b6,
  0x6c23f582564b4a274788b0e5625c994945c8c2379327aa1d9624c6118225dea8a9fa990a16397e478c725b0caaa2630e0e5a4cf4b8932ca66a1a7aa1d132b852,
  0xab5bf5054e9213f48896282c4d82c920a324c11ea99928839eeabc75673ccb4d1d862c4a2bf51328e4da9aaca269944452511aba2a7ac947e882a2aa92e64232,
  0x5a172d6688b42cc518b071ea19a9465a8a5162282b443453645a1620ec32cd8a9928b255492d256a525c959974d7b91f48495b1caba8a92b34abd54a2c448098,
  0x9d689014cd54bda164ccb58e4b495c4d82bf1665f94a8fa0228a30e5b775a6164747abf545958574f2a2a6c49a1a8b1534da5685d54b4a8e50c1410dbda4d864,
  0x61e2d3610db992f558595d44488a3ad110561b077b097548d163d9c574a168987471ea4557288d4d972d07f4d8aca6483a4a4352550973014b59a51441e8a23a,
  0x28b653f517491328e91dae85aeba8b26e8e17288b0e8a2a67ab315d31c992cccfa3aaac10c3454c12ba68a3a7994947c5ba0c6fbf9faa116e971491ee434dea1,
  0xaeb445b444d8e66d8657150c395a167b8a9458f72e62a344bac4ed34523a2a49d574fd67cf4858b97b92b24d865764a152c34e9474aca9172cd
          ]) (by decide +kernel))
          (br 165
           (br 128
            (chk 8 3 2 2 5 15 (p512 [
  0x95ac4ad1f5ac8511a28acad66a26ac13344d58266c8cc9115b6a8ab0ab22b890d152344535c593586ad69e0c17aa1a4369e22c6766c85112c6889e68fd16aab9,
  0xb9971e4c97b89b33ca36389b91848e2b255d42256a649fb655f45964264de4ab8f76198f0d0c990a8b5566883866b3d7f21193257ad3c7e8c38aa1a2fa5fab37,
  0x44456da7e8c755de647cc7af8c75ea8e33d694d5497b8c93cc90a3e79d2492d7e8a5ac0c332deeb1d7ccf2f6b3251172115945aea7bd259ab513a42d2119267a,
  0x18226d8e43c9426d2b529829d64819f21aba1a85b357ec311630d0e4c8cd18f855a6be21a85acacd30c334a367c85115fdac14663df642648c131cad28cbf61b,
  0x18150d6460859d65121fcf242c7f274de0ff0745afc26c8b5f88d59b2490a8a4ca4664bd43deb2a48c508ab1cf7aca654950859d64f51eaa299b79
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 15 (p512 [
  0x52b479accaa986c5909211ea889732b1ea88d55a23f4555fa7fc85254363e223553cc88d6479d3c8890ecabfc7992d4b877ab8913cd5260ae492bd6164adef49,
  0x3ea362ae47f875aaa6a4d5633de9e0cf1d6cb4f51c58bfc6198e7fcd6568386896b61a28acc5442d828a969434b3455526d16ec518af792c4461aaa0f55ca4b5,
  0x8eb091f2beb1a9f05678918bf3fd551f8585696f552cc95d1d1f7a96114685d3c519a69929e7d34562264ff13e599ea3d4d33fd323eb04c321661aa4b72aa8f9,
  0x6925a699fa11facaab0d25aacd86c6a29252170d3f69e26491b3cfd0674c89133e5a7f092b3ef27eab29d21a82b15863156923f2d53d457f8b32c482c7deaa92,
  0xd51cc767a3ef5ac8c542d92d117e3f4f566885c8d072c2a28b7669dd921ea66d7492cd47aa9f594cac45899e256c52c5fe314fdac858ac715314ff16382c2e9f,
  0x3d4285eacf3fc8ab1486c2c23ecf51deb5918231d7d0eaf30ef05859fa30d8ac90a3a3ec17a9fe0f
            ]) (by decide +kernel))
           )
           (br 128
            (chk 8 4 2 2 4 16 (p512 [
  0x4a44bad5c90a1688ae68a2cc972dc4596e859726531619b0bbbad2a6d5c59ad2446da42eaf45125b6a1a8e9574eb2d921729719cd12eab496368994b4a464755,
  0x327981cefeb3828a2cf72872a6497959d7dbdc757559692b50c765a16a6cd64323169a4a9e525224f57926a90a22b91875ae3a88d26ae44442c9b22c69ac89da,
  0x68a9f3db49491fb1d0a129a7aac6c131e5621b4958d22c318630d8e5c8792e54618e83e2d73b48c9b1d3c3f63a0c7a3d654958e9e31d152458699256bd94f4ad,
  0xa9d5c3cc875a9ab68d4f4dd14166c32e6d22d6933dd9a3353a335828b23e3dcb76199a16a68cf53553d724aef24ac6698e929a22dcf731d874d065d656a3de4a,
  0x159474cd23ab4d24a793acb19a689865ee9253e6a9b2f647d219599616a66e1cf744465a56b5d64f5a49755a4cb
            ]) (by decide +kernel))
            (br 133
             (chk 7 4 2 2 4 11 (p512 [
  0x89215156a95ae6ab11222a2a9e1931119288d64d120a68a234fb997e192aaa5a88c35fe325475145f451e1b4f90c1422379bad54aca0b2d5c892a8f2d55deb49,
  0xf15d1228ab0eb2829954169e7f8f366559a6c345e98b1b52256851559b1cf4a2d1d721874521a509454357b470bda3ab65a648c5275752b32d2fca3bfcc92466,
  0x53430eaa5cd15251455493264972a3a4b4
             ]) (by decide +kernel))
             (br 104
              (chk 8 3 2 2 3 16 (p512 [
  0x8e56b5b3c6785bcae46b1a3833d6a7ec152d306474834ad9e5ad83119e8bcc1483a4a11d44ad4c12a52d9ec462a51c91a5a64bd4a399224ca33e89b47ae5ee8b,
  0x6ab7222bf588c32fccb4ac9ec942e68aa6a4b218a9051eb47534a387aadcc730e0b49172a78ea41c45ee9b1ea888829eb2b556921fb21a696b2dca329e418a7c,
  0x9241461926acd1d151fe60ac6abcf6223d44e8339830590c7d111fa1270518afd908ff88d1caccf6ab2b0b930cb744895d35fa30cc924e4248c91cf51f0919e5,
  0x9ea3a439fe25e431f04152db0cf52588c547b88e972baaa4f73248ea4b4d829fa0de9348e8e2d5693153d2a467dd4a7bdc12f2390aea64923a2bd42257582bf6,
  0x4b4c33d453cc3a49ea92bdc1fe0e1fea69eb214744ecb6934725a8e851d675568aaeb3e227bcf4
              ]) (by decide +kernel))
              (br 136
               (chk 8 3 2 2 5 13 (p512 [
  0xf7ba6c29f5d566928a88a99e33e9e8b22a9091a4552111d67a2da664b0c5697213b1d90a2a58ad45559e82d5e8e2e5231238ec5430eba8aac6c12ba7fbf67b2b,
  0x18fa2a59630c4f6f645cb60e20f633fe4a4554f17a7fa2651ad4bf22a21cff23cfe53c8ba3b2c92e2d6252462d6e2d4cb69a5b1d28e43a5a65a0aabb16c312f4,
  0x6790e61bdc8eab210eff5651d90d1e9225a89524a398ab91eeb11eeafb2469c566a2d42d28c8acd45ab32a48ff14745456c2a913a488ff5a8ff54ac67acb1726,
  0x899fe59a1c61a8e127472b56244d8a5e62b0505cd55059eafc3156661b2467a3a61bdc919fe8e99214269bdd1583aaa33cc72bb6123b5516a7b98707a3955172,
  0x122c31139ed7c5ca267f9d4
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 16 (p512 [
  0x230cc70deb314782a1b1523e41566838b54950d8aac526196c5c1491bd4a394761b044356a7a91d51ccb61aa49584bc7486d1d57a48a4c168a21ad3a7ae5ee9b,
  0x49556468a8d353d0530deb4595ae42e61a9287eb25593d461aa492c553a414fd4346998259a64919974f12386ad45361b1549451dfe5c9eaa290d2e4f5afc7d6,
  0xe18b4910528552c314669848b4ccda4a644561aa4ad53518a588699627f3dccf7aa2b4f65861bd455d4f82bdd1f3f433d3e5b92333d1561d1c8f97d5552e5f9,
  0xe0a7aa1c33d153dca49ea8782d3d9619aa104b21dee669fe8f85ab3e8aa688b2dc5ab3d4d3068f054547abf656b112234c69b3c599a6b1a398b33dee8a8b351e,
  0x44894a678f53f4ff0ffa4dad3241c6761a4ac595859692cf23ef54568aa921a0ff59983474560a5f90d6498b7b94d4954516eb52c2371474560a91bfd8b11533,
  0x72fc5b9fec595b04628b099f471867abde928a85ad3230d9f4729a30cf5a4a4af715a66c7c5669b15079a48f77aa2b4f659492c68eb3cf72b2a4bd51522a4abf,
  0xfd21a4b9671f16e618a5186cb86bdc525474159e51d8a25450a0acf454f
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 149
         (br 167
          (br 123
           (chk 5 5 2 2 4 9 0x51d0b28e2fcb935c56716cf05fb49a2bad1c68a5aa6d160b2128e2fb8315667d1df701 (by decide +kernel))
           (chk 9 4 3 2 6 21 (p512 [
  0x8d7457dec8aa4666cd70e32c798a513caf659dccf558ff68d3520a414b565aad0e445055548b5f8d7242a2b2c8b099a4aa490a4655e6ac12d688a6a80ad52f0b,
  0xd56916191c84b0863b0fa75eebafb0cb5798e34c35abe3a156c7304af58891c852ac5061972677d99158a429ad160347082b2d369a861dfe8e41916485552028,
  0xb4cc7286f2536434528a57e42f5123a28d13d48a9836153642fd0d12d6c22b45796a60d743ed613d8ce5cc543e96acba48aec8515464fbaca6b115887eabf1d4,
  0x6af7e9a748dea3d4b0c14ffb5c842bd75918fd528aaaa4af968baab3214b62a33c832ad83116283ecd116b5d2e62b492eaa6af617361ae854dd4af68c8419e91,
  0x85accb6bc1441521a4ac359889192f43e8069f28a90ab2a49a2f5123618fb55553112223cc7b142d3498f555b1d9e18e57c147f857d7569b08c134c4ca94c719,
  0xaa1c9096b31acba8632a5d5e9255c5df0669b3c8c8d33ea6a62957a5bce8b011458c8fb15ed749851632a13053a183191f66b8d734cfb8ea6a79a4c6b9f69d7e,
  0xe835c8ccf2d52e3f515296c31faf5638444c56096acf24eae067c8cc95f4fb1227dac6babd8c3b4c754b1218ebd479a4667b3431ccb2fc678ea5c52d216399a7,
  0xc755c4b92648d8eaba92fda294d32e5a9a8c318e4f87b5ad8631c6ba0a7b0fd9e4156bab9230a96ba96cf65861b1d5755d24659f633d57316962e5633588c547,
  0x570c36b98e7995f3cd23cb8c7344b699a90abf6b1ab34c69a2cb590d659e5aca92c4acad6ab9571911db5956d13cd262bf0534ca520af37e8cb21c8996b909a2,
  0x3d8cf495146289368921a2a5ac716b9099a9a868b1e8af50b5306ba4b4b59aa97111119a9a292a43
           ]) (by decide +kernel))
          )
          (br 127
           (chk 8 3 1 1 4 13 (p512 [
  0x84b5163197e9bc578b57ea220dc6743a0d4a1191a3050f711af8b09ef369320a88a3c5c9525896a8b67866a264f95ec3242a5a1658a6c8891185a2658a2d8347,
  0x4749a5c7c7e8972a47eac4cf9092d2d622514fd4863f3d058d16322c6230b106344f53355a242a4b448b1ea62b0d5225a7ea171944862cb490ad245d2c30d8e2,
  0x21a4d344151990a6aa28a6c14f55d6977714d336ba5365a0c990d752d7e867c852d0c33469a60bf6c618e689625ac64aec868a9a8275fa6550590d3523514346,
  0x58511222828cd3056e4151963d25551
           ]) (by decide +kernel))
           (br 136
            (chk 9 5 2 2 4 17 (p512 [
  0x5899051fad130c44d8620eab64a331d2ba3460a8ad6426cc3608c930d52d70b790905456b241e26b5a38c9af3134746099eb1d546296ad79e93d27ad752e6b57,
  0xeb47589ae1a622e266b99347aea5a1af49b1cd496a522527ea7b470cf5de4a2acb15ac1c304fd5768ec3a3e274b21646424eeec342eb24a5755650516b156b90,
  0x1315e548cb5ab5eb225aaeb5d87aa82bdaf6d0fb609831afa75ad644d9a72d4fd6bcb4aec84d385aae6eb1da3889b0c58e5aa3aaa9125a48d2dbcaaab583cf42,
  0xe4234e62cb52ac318e4b5a25c9054b55e255a78e92d34c94c8469e5a9561d76b247462d548e96ad329216b614a5a75d89d1c33d6e89893123d3ada89d75216b9,
  0xf2d828658f6678c77d9935d2a4b495f5d40d6aac8d575d1ae61b3ec225b5d57f4f218e9a70b569ef3215a51519942ccf969698ab5c4549b42e5a2752d2f6cab4,
  0x454ac9fa344b52dc5b98e83afc6995e7dac62a25c499872bd6e91c543592667ca5ae48490ca6275f1f61175d34
            ]) (by decide +kernel))
            (br 163
             (br 125
              (chk 7 3 2 2 4 12 (p512 [
  0xdae8a196c7435e5a8c88ea535d5a60225305b0d645c992c89a29491513ad122b297e89b345193f44d959ba9a74d09da6ca6020f74f6031d4645c929bbc16d745,
  0x1624651649c142b4b929a9bb08a9536522e46998eb113a68c14698d358bf40b745c14f7a4ad45acfda6861d34cfd3b32c
              ]) (by decide +kernel))
              (br 90
               (chk 7 5 3 3 5 13 (p512 [
  0x7490cd52e32908b0c6450a3e932268ea762a2431d4d53d58bf4b09792468ce0c58646f7a49199aa7a55caec553dac91915eb4a0f7947c8c8a23a9931d42e8b01,
  0x506993a57de56ba2c74b097216e79c8d5e4648cac2d1ac8ad1f63b21050abb1545a5aba8791215b95d47a5ad14663a2e51934490e6561ac8a1464c90d7b4a3e2,
  0x1135ad59113ccda44d94264b22689725ad1f48d5f4
               ]) (by decide +kernel))
               (br 181
                (chk 8 3 2 2 6 13 (p512 [
  0x309f89a1c2955d4549f8ea26af4c85de42f524227a66c062a6454b1d242f361b4c9491348490abe3233d4d5a420acb5955f1968901416ba464bdc1507296ab45,
  0x6986898d73446399a9ab0eae3d6ba15d94a32cd448fd405554644058aaaa2721529552be0e44c7aa6494d752160b2427e267aa0211d559dcc727c94a0a6793f1,
  0x3b572437b2268ea648ea02d109d8a99e3d6420f3753dc5756935e2aaf08caae267aa42c12ae7aa424a4098eaa5a22bcd1464f544c8ca2457a2715226c14cc146,
  0x42d1524289a
                ]) (by decide +kernel))
                (chk 9 5 2 2 5 16 (p512 [
  0xe861decc922a94a4279c8f4e4551dccd743263aa5a327a9ee4f4f560b46b252c5663a9e8a533c57a3b958c91547cab9fabaa4279a6b79a5b0c8f8af8cb468b01,
  0x469915a4d93e5595e1a664d7d8363850a3ebcd354919f5d66a7ac32ba2bb2164b45198e8cd55cccda48e9573254bbade40f32df0ac32f269916cd12361b069a9,
  0x8e8af15f5d8a93a79a3f497e945474c719e89b04b49262b732af28a8f9e691a3a4745e51357d1562fd8cb44ba935aead2a5969346ee26c9087ea429b274ccabe,
  0xc4c5fccb35d5990969227291ae62c85458a92d28ab4c853da6abc9094d8ea2648d155368aa916e4588a99e89899e60f326daf5990b060a172a6d84ccd54f544c,
  0x2a7ad3246a994b14325193982d3071ed8a8ac85198ea4dfac311d968ab47479c8e424f652347230f391c855da29575344d926d70f296858a5a119e69294c7494,
  0xf28a5863a34e4291bf6528b19232a52a46a99092d30a83a47215774e12354c8490ae4b8b255da2891c85824742363290d2d132533d1992d2bcabb618e85ca96a,
  0x15797e8f3ac9054a5234551dd3a26314b9556c32115f439fa18a67d5432d5e66bf6c2898d3192aba9b054568a246a2a2ab91365c956c1226ba9e6a2ac444ec2a,
  0xb13052327af33f44
                ]) (by decide +kernel))
               )
              )
             )
             (br 171
              (chk 9 5 2 2 6 19 (p512 [
  0xbd525c8b9a93215a921aec14c9a28b52b254ca5459ec2c9ea32297454544ab1ca5a4a9eb05862d7454f5721a68cb42b8ca466acac1514a5d75ea40515475fb35,
  0x5290c7c4a6422d5a2937e9694a6033d19223b4d33cc323a61c558e24a68986ccc755226d1f1a25888e64b5c90b0d6a2d5722a5ea486022c4536e64bc05150909,
  0x49e64aadd458a0290a2a0d1407165f555276b1056194a8ae9de620b794a48ec94c31a23450725d9ef3c7d146199e7998257cb4a8aa93cc89952a2ca60a4a4536,
  0xd760a2d6024a4f5928d352d7555494a9a8ac158629a6796268ca432d15336eeb19294645ca26d15b96545587052f66194a83d56d62d49319e52d741a3592959e,
  0x52d4d135eef0567bdc5363a534c329a94b3e4219f1dcf94d5fc90ca4b73cd923d47aca51d8c812e67a4cb5e5cc9909ef1db48f5a5c0402fadc62bcb4416eb92f,
  0x7690d133e82ca4b1c563a1d5154a5ae46626474346daf311f82a52b74488fc7446933294e82dd272134464b5c82c4d8afd066b3e427ebd4a69ea4a4669ae4851,
  0x121334b196b8c9a23ccb19e77f1528d4988d5ff2e2d468aa57315063b0cd190a3a2dc459a64e9535935e522a4cd35e2a35cb095f8ac86c6cf17949aeab0ac
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 18 (p512 [
  0x508366a262adeacf5b8b525cc714963d7c96a9acf25235cc753463bf5019199ecb0af0c33d60a94b1ebe58d5fcbade3e3d43d67a67c8d351ea406469adde0f4b,
  0x84808f57ebcc7aa3cae4f4cf986b532ccd1e666bd46b99694ddc1058c8f6c310ef558d1ec7678a4a329093d4a5ea8ab5c3cd9e8aa02c7232bea5375cb929242f,
  0x8a84856582d2501475356786bc553d49e9ebe18633e8a64c04f72033d03459f494f5ea16a7ade54d4f6032383d8c8291931d86559213f49a92f014f5e64a4b1c,
  0xe61c15014d62b49b58c3d854d3f67a28b4d14db090b564acd8545a4c153d90880cf423e11d68a43155760a7ad2535a69190b1345171512e61d6f1d4d6d7990fd,
  0x98e5148f15eb7618c32eea6d14fd5a8f52ee5ddf74502eeacc74c391c56c242e8b49808416471917b5148eb1cf711d5b996b523b01b09fb4968861ec20cd8c99,
  0xdd8611657993832d662e46b0993215a88ec85eb6980d248e959344d391394a035d5ba0e16b8396e80c76425b41fb29829eb5d485ae16a7e92554c152196cf44b,
  0xd296c7416e9382c4dfa2fe5ae53214b5ea1267733c83d658b1eb771218aa466783b99f214b96e21c679216199ac72d6b7ac891c85eb5d16e60df641cb0c84bf2,
  0xad5a269d2990ac6ba584bfac25c85ad3561acc7ca6c865a1267996b53433d6ed189a3a2d6bfae4a990c56d23cd1f4a449afe3147d97ed13242957329ae8b72a6,
  0x8ad66035d4b46ba9abe82d4f269c563a4a44595e4759ed10b7b5ae41ae89
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 137
          (br 167
           (chk 7 2 1 1 3 12 (p512 [
  0x6955a5c1caad5e2282911a38a922cb12af1928cb52fd2552dff3d1755564233cc9485550a399cb967962fb2ca589ef4b25a908b3579496392d60b162221dff35,
  0x7fd2d155243251d88bdc0f5b5b4e424749
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0xa9fb45a386492157cf74cdad250d3608c1648c951d570d0b4c652118ab6860ca6ee8ba38ad325477bc44446325faba485195a91147bfc64850d1d555ac1e9735,
  0xb4b06a98a35a696c10b35a5534594bee7b4725a8691905c982c32d5751552d622c9b5a33210b6aab1d4a6d62b5554a5f75d1196195d5a88cac2a11a68b7d9ea8,
  0x8896f212ae2a45b9a768932c194c1430dfe888c5554b34594d33d1544507a58cc95aa4c45568f8f70ea66ae452d17111330594b4c3468a6696b26d5590a3b190,
  0x50d618f5435053ec4345a3c2ae0a61a1a435f6a322a2250d0c75855586b0482a1a5862aa97d8f518254a25a218e7aa3288a24c56182a56186bedeeb7a581f8a9,
  0x4a2b05a9d77362748ab22d34348aacef722a436d290966c13343b87f1dd866ba2c61abc41932116f5455865799ca687e5998e689695351161d5c6999e7d888a2,
  0x1c9128c9318eafd756986c54448a533caaa449d88a9b457d84990e8887bbd5a76b3449b093646c233d6986a431508324582888ab34487265153360a445a6454b,
  0x7591133158c9111ae63a640f75f61a2321344b49674564855ad2f7225114545564282a2a9920a7bd75a628c418c5489470d2d34d0c7a49a731d69644d3b0861b,
  0x5c6bea9c1caada62241430e2329454b390544555b2a2a19f117badc5d6cb07bb8ad2e51f454536ae465216bcf5ff4b0b76095e5a55757545688b345532444991,
  0x416baa69ea4968b2912934e7b5715e4565a92a322ab6755c5b992a9cb4535716499eaa95596bd50d2d22ddaea6aaa5c457d6eabdae0a2e5eb3d9493d4b49f554,
  0x29a8aa7b053fc
           ]) (by decide +kernel))
          )
          (br 154
           (chk 9 5 2 2 5 18 (p512 [
  0x185d1c96a3231d45a5c4490996324c3ae4c3057c05564f4c333d976f10190a1a1eb01325fb4b4b69e3364a1925c8cf2aede404b1a5d3d2d5a8f5a994f3f68b07,
  0x42c9b588cc7432d9a3fe42c31217f93655ad73616375465297d94b24c79986186d7b5a9f154b4b585aed299a5962a7bd45e6328fc044651d5994f608c353e9b2,
  0x66a2a456027adac54c79b2e0232eaa32e32d309b32c869faab949e65ae3242eaac9ab861a4aaac04b1cf4f5516431f179909015e6324865a2035da991548466a,
  0x405368ca92a28fd4059611d80b1df60c735c31cfd91d66035d0639471d8090f152021f7017ed145256b5662a60a8a514f54b50d94bdea6454f52164da02b5181,
  0x3284c3a7a970190b1c85a1a19ac12e62a5fcb0a4ab1254ae8b9162a18a93d585255ad3e023055d4b51594861d354b53ca79e6f590b5c2c2b7c560290bdc639ee,
  0x7c04c97ed3c27c95658c1518aa8cb28e9f014a5fb7728abcaba455292aa8ca026195ede30c404b147bec8eaad9e4546183d9e6519971daea9701a7844c55fe19,
  0xcb3fd5d1ea1170128c90a5b97b0832ca36
           ]) (by decide +kernel))
           (br 158
            (br 131
             (chk 7 5 2 2 5 11 (p512 [
  0xbaf911a9b0c32cb152e428ca4a197791868893665d7e3a96859c968ab51724f93a5889b888a92c5ea2c555808aa95580a336516b7d44488a0240712ceae6974f,
  0x3ca32cd0c5549227ad152d2c68e9214465a16662aa68a0af3dd577b32ef2122a2c852d25aa2a6c22d52c
             ]) (by decide +kernel))
             (br 125
              (chk 8 4 2 2 5 15 (p512 [
  0x6c794663b475499b451a2808f6608ce0f661c5536564518f75d588af99a67d1c977e85ab2c67b27695be9b4f1fa8c92927c949294893efdac8a95163a2c59b1f,
  0x34a688954d3651d64b1d262a35c7eb04495ae2dd36b18cb3417a30e656a51959526be1857da98d697b69a68a92d46656abed8e2252488aa54d68c742d6227e82,
  0x544360268a235d11e5b901464a9b491124aa6ad42b3973dd6a54da6be28c20b59bc93a5cd67b1b04c1aa6566be404c258ecab5ae94963c9d10a4dd1e5ad72b25,
  0x345112c623275a39055bc
              ]) (by decide +kernel))
              (br 167
               (chk 7 4 2 2 4 16 (p512 [
  0xabcb1a42ae9eacd0b188aa5ae344b1ad286c8468a2a3bc944b8cb51e422c56a2f68b11242888eea3a8e16146aa95e405fa97232467120c1b4df51992b5e9723,
  0x4056b0c320a7715caaaf34d3cd1115e4e99a69a4233cae99f553b8b1454ae7d1fa88b1490a22b3a3921121b3bf5114b92144488ac42462a96a329
               ]) (by decide +kernel))
               (br 169
                (chk 8 3 2 2 4 15 (p512 [
  0x9304d14552d575324451528cae9eb1f55e4a4b448d626094582c64558b72bb2da39feabc456b0b0fd3d52521a688b1ad50d30f0e5664b150993d68eafd764701,
  0x4a3223286c5529a68cd0cfa3b443468eb10c146587297e94720cb757c51d87732bea3aba2dd1d35d62cb186515622dd478aa6d4b88c8c7a9523fe2a59d119691,
  0x29ca957b5c64a2c7428e96b2cc3829792d64196b568b14fbfe32acc546048cbf529688cd3f5634d1ae30b59436527ab042a4a32d47fc55458295952d5d495459,
  0x61430d2258a4a68ca4ff132668d1415
                ]) (by decide +kernel))
                (br 96
                 (chk 8 4 3 2 4 17 (p512 [
  0xc4697e2d48747d732462d891a9696d1d1f5a92e82a6c4e90e2b83744a0c96a3282a2c2034791a22ab9298fdb5ae25a52e0251c8d1f7a90522a8fa33474b6b30b,
  0xeb6db3921d1d2c52e4286aac40519444d11865cad44062a969ea88d7c466be7aaaef759079d5d475592951c2e58182a534b20a94b2692a6dae52cc34359a7ac7,
  0x14d6642dccdb3d8c82bd4bf96235b075f22292949b6888ac3635b68e2036f7b901119a6a22446fa15e35a2de65f5115356f6314d5d4a333632a4a22b79
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 5 17 (p512 [
  0x8ad468a4a7b85bb45258e9473dc5a90168c745bafe1ec36d74d975136579952ff5da3d14968b133d1d5ab5d975f183a3abe9282dd863455d57d1f474b91aaf11,
  0xa661cab34d7ac32161074528d195788330dfa2bd914b5194148d54b4468aaaae88eaad052f5361155e6c6b7abacbb090b1528ac750a146d1554b3a28b3a16d75,
  0x30e68abb2165861ac64ed641ae90e1cd157597610d7acac668bce8e30e5f565b3b5e96b50d715747bd8d7a5bde470114b575594756ac28b930e0ee5f22d562ad,
  0x34c2acd3a39af15167668915796769957870d3595ea526c6454b4bcc30dfa8ad7d0bacd74a387b097b39af610f26bc547abf55ed102ded315576bf251864dade,
  0xeae1fa5cc7c48cb97f9575361aa2c842db155159e5350519f237eb443443f8a879c8caf4956a0d75d4cd5ad8e1a13eff4a43fda3237eac69719232a291d1fa91,
  0xca8b212423cd232c7215156ab129ab58ff2c6d73cd4d058abcb9a2c8d2d7ea16d1a383f5fe42d7235d290a54d8bca6cb2b558856c14d74748a8d77ead4a368c7,
  0xcd212da79cb479afc96945578af4b5521e72342d0b056883f54582c7c8293251505928a9415a32358ca4b1905a28a2ac5212aef64b4b9216594fd7f90b1af655,
  0xa914b3cc79da5ea596ba296c3abb0d5aac64630cb92c52d2d647d47535ff4b55e17211ae8ea8ab58fd5642a5938f8f53f646c323e6189199e91ac9218ea65723,
  0x82a96fd19652cb34556a33d2d7987fb4e9a32c7eb1515514f72c67b98aa2a3b472fb4b1695796a7ba2ad119e4e9ee5cca359cf7559a61eef5688a39facf3dd6a,
  0x115b19eeb528a7facb4b15e03ef72c6f61e6b1d8525a5c8c5a88ec564696d1c51e3a91ad296923a2aa40f3afa8f2d51646f50ff564a396b57
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
            (br 148
             (chk 9 5 3 3 4 21 (p512 [
  0xe648e8a90bd5195490555d214b51960b44b58ad4652165923a28cb0ee294b38ed74f52f6b5c853248cc12baa29eb4d688c2d6490973a29ea86d356ba5abe3f47,
  0x51bf68afb0aee1521202b0b0ab9bf50d618fd2ddf623253466dd602c3a28a2c04b92dd577ad2ca58cd52d9260864d34b319af54c9777da436b0f54853a9692d1,
  0x6d22241da282aba7d8fb3d4f36287dc459f55a28cbb34c099696c7453557486e664d5355d96c308f2dca321ccb7e857ebafd2a63a34c8090e82922285525dd23,
  0xe42f530ec0aee65b5d86057dee43011493cd4d96a96f5232d768896b147f404aea54f715596a2a576c2a68aa99f2d45486d3561acb5df62bf99186af2f2619f7,
  0x641d5d4b4c52e4b320286a6e937b22aa4a5a606ce526ba284c9bcb2cd1d2c136c9dee0288a5aa590d404c1bcd54aaa2b191fa8690d968469eea92e4556f6a5b4,
  0x522292a325499a8aa0b532ba7d9ee1ee68abe929287ec7d49496a612256a4a59a335f1a292bd505c6b24564c597267d7e227aa97553ce4745065d24d74dada13,
  0xee6589566d4d0b1a634cc96195f4b2f2142892c59a5fcf354bd4464c950952fd0f752d6d34ea652dfafba68c934c11ec72dd862be67c04a992d2d6615f1147d0,
  0x3ea69fb5342ca4830f23619f7611af4d8f8710a1649555cc8d771ae79aaa3269abbb45eb4b119ab87dd4dfa404a524c4eb443ecd380962fd1a2f30cd80c959e1,
  0x136bdd847ade54d2f682b455d2ce7da
             ]) (by decide +kernel))
             (chk 8 6 3 3 5 15 (p512 [
  0x89568b192499595a9712ad17551a22ad462acb530eb25c6971917358cc1868868f75952e32565053d6925fe2af30f5828bfa3eb9c16f2ca8ff5163290d361747,
  0xb82e34da5bf4bdbcd1d0c179852dfefd3d4ab618fd3cc50a0a9d156935ac84fb196a68cf4a94d79982918bc98a6bd2545829998a8f37ab463e2945695944ad4b,
  0xae3d69e3ecb943465d3c415f6d78894f21a3049d2a52a30d0d2e4d751beca7c1caaaba1ea88c1e9f21629598a883aaccb31415e7ab334d82a0ed1a4999344fb7,
  0xf71ee6798ab1975316c52c315a9830e4759a58f3a291d52dfa514fb3450b19551485bd4fb3469a8ad2cf38c8fd19e628d132460992b9acf2582d36431f21ab19,
  0x61c442b60f455347fa230b4554920e85a2a585835e46796a448cf54d5f6069b15a4921a2b449294d17255dec56916d1a486bd269659ea6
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
    (br 149
     (br 137
      (chk 9 5 3 3 4 17 (p512 [
  0x5adc48e96678c13357e7b50858d2d574e428f79a59162925097243d1da64959ef9063274cf7c9eac147890d1d4b3f52d55d1598a6ca79fa2627cb574754e8293,
  0x968aaf4af7c85cbe4d131d6a0c1a5a2af93d4b589187cc77e9ead11eaa09a67cc847aac4fa51ca3c8c54cb54152c48d3e21d8e3f46f42d7e6722a28ef945d23a,
  0x4e68231d42243472bd722256228ed354bd455d39296a0a1491a488f1eca9508a5aaeb72fd5e282c52869ef945aac2d90719d576991a689234b5414e4d17e8772,
  0xd3da645ca78a3c8d4d2768b2930491923a0a9260bf51513d5365211f1755e4a16f17a092533e9ef91f3312622b5f2b5a594b143472469695da0c753528252c5c,
  0xdf28a9237a8f9294910f9abcc4f50837c9ea7d258f91f247a852d246f545a7c31e468bb3e3d6ae5fd930a94552990931504aebd70f471535745c50494bd52d29,
  0x31c47b3c8745c52c55df3173790ea7157a3898aaecd21
      ]) (by decide +kernel))
      (br 144
       (chk 9 5 3 2 5 19 (p512 [
  0xd6991d2bb4715e2e526698ab7ea859619f6319e3d65e53df2d315723196af6286788b4962acb6bcdca18d73e65ea38bcae51f475a656d8750c51d9669aa60f41,
  0xaeb65169e51ca294d53d4582b2d23a195741d2351cfd69cb45a95e7a824e031d4b4246024bd0726431ad57220eb9305ea524f591a84123013d63a292592c5727,
  0x45508b57c8b1cbc7a8a13d4cf0a13d4fd2963a99a3d74548cf50ad5a62ca7a91d3d532524a53f56b4729d6355c8c7c9072ba689ea7c9fb232466ba3b73a38aea,
  0x8c73d6d61f43caa55da3b4c988b95493a0c731495a66bb3d262bd4f4c44eb5c7a96221ca6a2ab757829e935c9ae1f5a8f553d52cba1c14548ee1ed5e28eb1d25,
  0xda6156b9c547b11620c972fcab4ca4a9d0a3a624c87cab5c89b8ead45ca3e7aaa45798b5863a51dae5ac5c9e525262a7b46c70b1495c9ea53cb529a6f989578f,
  0x9eb4750ca4a38cb51e3a7a8f518c4ca4a4c5a30b0f56795e4395619e26c75313461683b1862b3d3112f5ca3acb17224525678b9a38ab4c5520c6c54fbd47ac7,
  0x40424e2a5494347262a6cbcf91ea29e8
       ]) (by decide +kernel))
       (br 156
        (chk 9 5 2 2 4 16 (p512 [
  0xb8a1948a160c54c59492f68b235c9ea246c910301504b19014f926cd564575faf58f882cbd5725efb57496d3cbca024059a8a880d152d4551fcbc5c62be662d3,
  0xb1621628130523809f2535233e529142c18a8658bb1748e0a48d2922a9199701568a0c5c91c164a58d45524325fa2484069efd4bd342f55780b3c50a0ac11738,
  0xf941468c5517b98f91ea45c93162b76686d3f4f55485bc555f055046bcb68616b54e029893237a6ea5d3cd1b18a93e42a5296b99aa1216b99eaab9291758e3ec,
  0xe03494b5f63e43d531918a17db04a95594f49b3ca9a1633d2f918f534501948306af0b4564a0b755c8e3ec720aa08a15069e1f2af629ea6b8cd173173254b988,
  0xb634b42a6af8b9eb23152fb5592341480a0a4becb45292b2da4525694b60a7ac2c809ea2476352d8225b173d6d27eaad5798adc68a6e304b14190513773091a6,
  0xc26eaf4bc828adc8e6ea7a6c47aae1625b4f7dda4a993619af93252d49527573f46bec694a5a56e462e7294952d498c120a49aca2d7018fa5acd7d94514da7a4,
  0xf9498b955c2ca7bec48c325f298a4ca7aae165cd2d7de7
        ]) (by decide +kernel))
        (br 150
         (chk 8 4 2 2 4 15 (p512 [
  0x62ae32eab2d48f2a60a83cc5a6c915b7c9ea2fe2e47ca38a952cc3a974d1fb61a9c5ca5c1d43658cb9a263c15f63d48b99af928e45ca523ca1415f27aae5a741,
  0xb57ed4c334b58ad0e6229ea12ae2468ba6c53d222caac91d2ca6aa60a839618acc5a648deab928e8f91d2ba3e531398f9a5d4e2e838a9a2f313e616585073e64,
  0x5616a91a0f3169be45154348cd742c65abca98291729e85b45231ae45ee245d91a4a85f2454cf3e48b87daa4cda38b5a5c8c5aad25169a54aae22ecb42df227a,
  0x9191549c1450deacb16a91bec1fa8fbee4626e2a3d5238bcc44964619b1549925125a29af7122ed10a58bcc59652cd753c5a9ae6797ea7cc5
         ]) (by decide +kernel))
         (br 152
          (chk 8 5 3 3 4 15 (p512 [
  0xd957871532ad6e6b8b1a83232ad2f69e5e3e182678d71a74157557237ad2c4565e58c47c5c7ab46a61a2549af15a195347e964bd93404b494ea7abb1d45da757,
  0x9a2e62b5320a8092345d9a54e2b5b8f92f0cb50e2f0122ef548d0baed14157234beeea79f618753e5e67c04a91495aabab927a7eb459616365d4d2308f4f9967,
  0xb4c97bed12cd19a2d4d14bc659234556b4382ae482bf692274fd12985a82919a6cd7a8a492a5cc14fb07ec8cab7dadcc70c92e56acb1fa20a659053f6da89595,
  0x22d47202a3d9686fb1fa51ca528e80d94a9a0e9ad26d223b5345d2f159a4a7ab9b1b4c3254f94a027ca463f453e528b9293e59a2d573052a7416592f22e22e8a,
  0x34529073a986d524a9a189b68b2ca488f499563443467aa1a9eb55ecfd65d8c156aead3537eaca
          ]) (by decide +kernel))
          (br 160
           (chk 7 4 2 1 3 11 (p512 [
  0xa8fbec80a4b070ab2027cc969694892972d33d47a99669aae2e172d3828112cd65c055d1715cd5d80ca63a54d2f29a94868d3597058f90520aa9c7c82d95f745,
  0x15ecb7a8f512fbc972d3a7c5c80ab31f05fc059
           ]) (by decide +kernel))
           (br 165
            (chk 8 4 2 2 4 15 (p512 [
  0x252345573453d5a6307455845fc5440542294f9405727aa0ad3a78b72b2cb15611f234bd36d38fca44160225ed39488ac5d43a78a111ea1c5d1f4bd9a4a5aefb,
  0x868b88ba5eb969c569ef928654ca99f31757901415ea45ccf3e497d8e9ed10a3ade8aac87ca6a64b1ebdb064145fd25258ad1559659152929e9f291a2a928a15,
  0xea132a3b2d5f25135ab85c977a1b07172accf65d3c34e929aa2e32cb0a874955c5c8af8298aa1cf4334a1b0655ea6cb2c280aae2ab5196a3c968a32dae25e596,
  0xc3ad51722e2bcb95a97e5dd4745da7450f5659a73522e91ac6514cfa1cf48ba0a28b6956596246d31a6a2aad
            ]) (by decide +kernel))
            (br 171
             (chk 7 3 2 1 4 15 (p512 [
  0xe94f94bf4404f9a29ae29f1547e522bcf535e7a92d0d9620f1d27a33e535d1728fbf4f9495a7051aea2aa654c4bec6a9be4d1097d8df3453f59640545495a737,
  0x9d4f19a67be68a69cacad77319b53344406a6ac9af472526bac6a7cbc6bcf44d90122cd1418ac9731e5f2a4c56c645cd119a57e76a654e3f4515e514d7335f28,
  0x2529aa7a476bb1741c20e9294aa6a1929344a1adc68b1d2616ea1a
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 21 (p512 [
  0xc2bd2022d692851235a5a65aa845a857525a685a4ca49829b94da7aae2a216609a7051a32394ae41cd729e8a122a8b9859651c8aaaccd9190b24d239babdf345,
  0x69a78af68b2c809226494a29c45e0292da467c8d9a3571f41cb9d1caea0a8fa2b2f5c96b495ea3ed052c47adaccba7b4e5222b4922f3d20a9bb2c94c2c415372,
  0xae4af8a8730ea8391eb4916d30b58ebed2eab29251e3a92a5f378095d324c72e42bb2f2927ad3e0b0b10739917cf9255768eb5953a7aac4552691b34a38cf2a7,
  0x28e6782ba851f8b907197175c840c554d2facf5cc24d974712f1f22ea3a7e3a474fb45e7a51d17928cf9ab4ca48d3674f58b9534d63e11663942fb34c6998282,
  0x483285072c4b91635babc45e3eb58c92ba615085c9851f1d2873d0a15251f23f178aa4a54c732a663c7c54d735b8975387d4f56b498e91f45c8f96a67c7572fb,
  0xa4b65a192935cc89292e5a7492879dae8584cd7cd2454ed2c394367468b5e9b050b761c5cb4692a1bec69865b3d2f495f23eda337b1d3c45caf8aa6e2d5f652,
  0xe6531d0b4d1c85d8e0a49458e4629d37499570b32df20afb6dcccb595592927ed7652d72167d88609351d9b49565371615258b56572f949432f1eb2ca5a64a48,
  0x2dd1f7d917b4917b98b791d253d4bc61d073f56ba4cdc7e917b4a7a97d36c634e3f732adad29b8cb57d253519e7d8b5beccf5095f47ae9492c2828525fb61aea,
  0x33d065f85ac5d1f4f5376992665a5e2929ab4ccb197431331f7cd8d2908bb4cfb2440bd4dbecaf316c2a9d1c8bd6e92aca5e136b595f499b8b9becd39e8488bf,
  0x48d2f3e49e8e6
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 161
      (br 125
       (br 150
        (chk 7 3 1 1 5 13 (p512 [
  0x1b5c50ab54b112221162324e261b5619891322e9e48d474bc8742cad246858ada2a9e3312398a22811479895aa2cdd465259a3f48290535e47312c256c456ab9,
  0x9f232c33798a9e20c9328c9cae267d9c56a725c53920d529153c87898c726e91aa454af45198f130db310da5755398ad4aed3dae54c67a9e94d1c2256a638a95,
  0xb8891ad5af050a3568d11
        ]) (by decide +kernel))
        (br 73
         (chk 7 3 2 2 4 13 (p512 [
  0x92e49ccc494993054968b0b0d10ae58e1567b7a4a111c1d1c3f5a930daf6f57501988afb5cc316d6bca480c967221682b0ccfa2cdc528cf2dc5b30d6a51a172f,
  0x56962a31165197133e7292c44107699889d4453d4d52522dae4a55d568994159f53c53d532762b294d5259c8c
         ]) (by decide +kernel))
         (br 156
          (chk 8 5 3 3 4 16 (p512 [
  0x72224396ec38b9455644ea82a322c4f97951916a1918cb565235164b7322e51d534488a98ea5962aec45a25b58144cbfabe82d164630ccd48e6a51505b9a4b49,
  0x65056b8d7515728985cd84619aed128a82a02ad509450aed15854296263a2b1132d01989594dc88a1659eb2d7145b69fab92cf1394891c164b6511665953b78b,
  0x7358c54a2dae4c4d11af4f252ad1ae8322ec50d14f6475f5185731451b1aa28a3306bed131a48d46ad2ba2bf6d94a9658a274f5c853b0c679ae89ca66b1119e5,
  0x45c649730d49498c044e93e34491a0cc5548cf48d5a48d0b53856b0c9ea634b18e54a2e2629c7eb1c97182548a931e16
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 18 (p512 [
  0xf13745d31b1b04296ad5e62e9bc064a1925fc44fd246c0a969e89d829fa27aa72dd6f80882a029d5688bc05468ab0c2b48551992b9061b6a7a274a356c4e5345,
  0x93318090148e6e22466d24b928456549619535cc445a89d2d448a1cc699a4143f44a7aa76197f404b93356ec91232d4b928ca58899aad9785c563b494a3fab49,
  0xb5e6261ca461d8e6f4b18633c2999656971b096a52546c38899a9191741422b118bd8c2248322d0ab8ac6a591782b266226265b25639e889524a728cb48a5a7a,
  0xb8a02b199a5bd0b53e622268b850a22a718e83b8b04b4a26d72b460c06524c4d759d1744e4a305174446099a334c3a793598c0494b5e5e1018acc480c9440465,
  0x996aca9e899134dede1f50510b33e225297a89dbc9d534fd6bca42f646a7a6e12392b5cb953d174dd3588888b0d174dd1329e8994f44d0db0a9b6f94ab45a8b5,
  0x7312b2406629aac6b796944d175e86895d8b9af3165cf488911216cb13ab2997610cf7e8a542d3aaeb4663370ac94a8988ae6246cd80854b5c88a2f019ec947e,
  0x15d1a28b99a85a233544cb1882a236917e68ad68e444aeb469e16e61db4cd34e8696d57623634062e5262
          ]) (by decide +kernel))
         )
        )
       )
       (br 137
        (chk 9 5 2 2 5 19 (p512 [
  0x7a2d3e2fcc72bc2752d6491a246334547e5b252246a9276225ada2325577c9ec88a5292a9a8694a8a8c715d6e0bfb589a773da2d5a3e4b95bd6a4c5233f5af4b,
  0xbdc2ddccf2536b2eeb385b1f28b64c5c45d6791a9eabab65c464e16eeb5d06722d7111fc5fad62227c972c92fede48c578cc7e5b18daf83d1feee20c44a84aeb,
  0x9d4454e5c8bba9c876383ba94b92dc50835b1d4b8d4590b16e8b1ed52171a2ad7111294f5830d24688a1b2d57894a62c953c3e51147d87566525ec8c5ea464a4,
  0xd1ca396f575217c9397aab4285a25c8b548cbf2b70d454f556cb61631cb545539b5a8ca288b18ea345539a095d21b531170714645a954d456169305ad227ec34,
  0x97f5dd5f5acb59ae41b1e828b1f2344c12dc9931ccf1ea4895a45a86722bb8ba39ae2fd670bd9ce7d57a08a12e4ad35d1515f5096a2b57f11968cf0f6a117a88,
  0xfa0c7759d5796c2c275416497e19288943235790e2424e682c9b59ec9094959ca3a7379272a3d764648e2248e2e18f872fcbfa724e4f9485154ca9b2385929b5,
  0x29c8bb25472d4cfd7c9c94e170a7b796a37abe3f28e5381
        ]) (by decide +kernel))
        (br 145
         (chk 8 4 2 1 4 16 (p512 [
  0x1515b7a0a3d4fd9a90547e921fa82d7d618b905b390542e63392be45692bba5e9a9775a46695e8b7a8f5988be9e5614c56b01192509692460a5a4b54fb5e96c3,
  0x532dede94892a227c9228aa928b64e6f392527ca0a4e4752d55d485059884d6df397a87ab0294dbe8aa3859773f494cc51f5647ea0aa49652d48bbd622a0e345,
  0xaf99e64a0b3903ca3e9f2bcfd9c9058083cc150745a42f50d182cc6de4a4a38c95a98f312b4c6a8e88c844ca5f151114c642d7253451ea5e8689cc345ea88a2c,
  0xbf959cd89ca424e6b26bd9c5e6be143395e9453454122a8896ccdadcbf11141672baa8aa33d97950517771458f8455055b8aed3c7cf6979177fcf882b249a995,
  0x2ef2d4e40beb74de72f5125b7d144062a9ca92c28afce5453e841515b4a735fbc8f5ae9358b9054453926b31564a29019aabaa39ec8ba2a8b2fb41
         ]) (by decide +kernel))
         (br 133
          (chk 9 4 2 2 5 17 (p512 [
  0x2d8c0feee414f94594ed7a49291931125f492c7454b464a22b1a5ac71ae64ad6624f4f55bd5749494b25310cf7aa632d1875088aaa4b919e17458c157cde734b,
  0xd2aea5c30652c99ccdc5b97a9a8f92b2d71827ab26521eb4549515889255b4f5445454566e1ea609af8d193119782954d7aca464c465a2529694556dc45bd679,
  0x23d328292d33f056babb318a8973268a0c52650e57bd4b919632dae2fa4c6595e6b9268311659529445ea6686b4a6b2a2a62c3146949574a6b296a2a98a8b052,
  0x8cba9946b52422e60a585ae7ad3662186b924282a52c94968b2d18632442952d17a8af0ea345ae64cc6220c256b5ca9334f59288296ac9b0c5320a8892e9316a,
  0xccf5d445a970e2d52e20f6133d495345dd932a54a2a4af6ba72d11ae9cc95ea18705153bbac3114945c8979c9939f28e5f992c70bfa4c84ad821d2663d1d5db2,
  0x24c46195f215a9292532106bd64b794c5507aba4c7a860cf460a62c99489cd253190867a732958cc94f55a2ba8ba636397d1417971ae95d1bc5a95e83cd8c32b,
  0xbd4257a928a9293d43d4f3594c67251d3961d4647a2c23e62a4a521a22cb5c94a7a97a473e35f1a1eb4f29f2551c92cc67208aabccb276e74f52457b5ca4cc64,
  0x53b2a933112965891325292e292ac75961897129ac992c36b9495f66321242486522bccd419ea252f5518434a3a79eb2945c5b8acca56bb9c958632d9f98ce45,
  0x1732b2565af291ae23cd159d
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 15 (p512 [
  0x4a5b114154b22a96aba575154152dc3d1c928d19899a18e9615ad73d6423448aa832152d860afa456b113d505a2d8c8692d88a422c66ba4d524c5054eb265f37,
  0xe3356f4bb195b534fd0b98aa529ec1480a9a4a55bafd2c90a9b2da2852abc8aa7b0520a2bd924f572b58bc7c5aa228a95fb19214e45195ea5aa6b258d9aa28d,
  0x2d90cbc415464e9015a8b5455014465e4043f5212b57561c153913961b249c9254e5f24a69a1932fc3aaf4bac897b0c8a9159796e66a4b0520a5ad111f288cbd,
  0x505292963268a6ac376b8aed3d455cc44f519f0d9694f35cae9a5569625153135d6a4553a1eaad54c1480931868d788865828b5a0b2467a8a5a545889f251e1b,
  0x442aba7cad48a99a454cd172b6d4c88d260257592b1c168a2fa4ec04a90b7319864c4b914ac319a9780ad44d69e7a8b5574a916a549262294b245ae0ad7a594f,
  0x964ce4a28a78c3889fb453d59232461ad55a04ba768ac99487ca9eb592925335359cd2c60d068084ccd6c6ae8836b8cd15ab92033135c989f3631116bd760a44,
  0xe8975acd4274c929aa2a2ad113d8090664a3e623d53192c14ada527c8a93d6428a880d6d815d55d98d04b0a4a6691519a8f988b931b213368a2e454cc541224f,
  0x14516a4053d90cc4fd242a29454b91298ca4a2b26ae92e444c34c5014
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 151
       (br 133
        (br 73
         (chk 7 4 2 1 4 15 (p512 [
  0xea4b47a29319c8d713720d431120e5a932b98a9154c483cb642c3252454bd14b0da3a724c56b3d726a31a23448f98a0e4c54f21a7929ed118ed7908c335e4b63,
  0x2146686653ce65a88a9cd0a53f46cb1454e68e435372d50ac7125639f6a71054959a4b5eab728e8aa8b070d7a794aa2c84a3899528f5a68abca511bd85
         ]) (by decide +kernel))
         (br 81
          (chk 7 4 2 2 4 13 (p512 [
  0x24195ab19eaa518ab18c53c888a5b3951d0d7d888ab56a1e5291299ca8e755085f244a1262a39d58318b636594928efb0b65ec8c40cb47dac616e46969d56eb9,
  0x3d4445ea444fb0ce7d886b065290a2b6b619a74dd8f91ce428af532e6253d176195b45482d354591d8c5256e889964b4fb2d4a7af49bc35874713
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 18 (p512 [
  0xbd4284958290591b0c968ad29c2fa84910d69899d8645aa4b19964152144586b51ea263294960a9196196b356e635114e407d11a58e74f2234709b82c8df683,
  0xe35cf51bccd50ac46b98290921869317c8a5a1e22b54d8b090b372436322e589ae608d75aa6d2e2c4d72d48ad8d1e21ca6939aba9e44467a5b0c8b5390512e5,
  0x8610e99494b596e43b0d976314a1fc91485152730529696c45522632966888cdd6a2a4cd3049ba42b54150e2b47c9a260c14609ae6599a30c8754a84334c1679,
  0x932cf1ea6f29c2855a4c4ce51cadae93190ade4616b1117288cc491c845a92390a7248d0598b1c82e9c8b9392654d32646a709cbd4a18294e88adc31cbd82a1d,
  0xc4953131cc3a3e1cc792d486ff934d87ad2525455110ee63a2c6360ab728e27311989053d4cace69283a6e972317a3d60e3693218f113d54d2624c5a29aa7290,
  0x522e90cc4a4c45920d63986690aa4cd31c63a642668f07509211ae6399f114156a8b16e172648adce60a90a2a88a2c90a9d8635c3d5a2618b14dda71cdaebfd6,
  0x299cc144368eb53ed0eb7324514c194a42262306528ad2d216bafe52c909927ddacd1182649f7299c945445215fc06e0a7db5c345292d8e73950a9c5c9a21eaa,
  0x4cd2c2b4df056389131c429738d086a86228294b5962b399b8a5c450d22290cb45ea1afba392d52d4528f314856a870b9296fb2932d9c8fba3907090dac79183,
  0x51cd70824c84ec455a485115a8c14e5725b20a4158d51c509f739608c151d7217afb2d52988d2c61ed67dab696817aa988bec60a4305398
          ]) (by decide +kernel))
         )
        )
        (br 125
         (br 162
          (chk 8 4 3 2 5 14 (p512 [
  0x9cc469986b98895f5a56b1535858651c048887ea9d8620d6ec98b97b23e91a724c4bd344dac315d36972a31728fa7ad32460e7015fd3961a0c40a829cb360ac1,
  0x2e9eda4336034d528aea2480c7c689126691f4454a5b4d32fd4e62131274b554d3782b0e46c9009f0b4b29753619462d420c8d4e993292f4a394f57d5da58a5a,
  0x8fc056f311376791f5265251d539894d23e932a691a8f3166891a9e9bc44a3a0b315256a4051f44425297b4dad3126288c8d46b920210561d2e3e53d1f1298ea,
  0xc1a3e2469d9294953ec212e25d5330ccf4894d25d4f8180c74bb8895a5495ae3a8b90529d6d4f51fa9b34224a3808a999b01529a22d2a3a256a2d228e731145c,
  0xd10a507ab5a5947010a14959e918a1aed1c345428094d519a739246
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0x72569cc8bcf84452269b3f0e4369a26cd30ee6996e6ba8d83739c8292a99cc45171291825ac06228ba6c9cadc2d7179cb4cc587f19d174d96e4a4c969dce974f,
  0xa4c12b4446beb0aeb9930e65a5ad32dc9899696867a6ac332cb122e235b18665824f268ba3a915b692305a76b28230d99ad88b678b1325a656c428d756cc333d,
  0x67d4c186d15862292d1c21ac33449b88ce6624c4c1183254b5af4b11d085295465bb0c6b98ad2aba8edcc04eb753888b0c74576b6c9c4456e8f0d1ae66d05722,
  0x51c9eaa6654bd4deb31147d17689491a223b37b4a9b5394cb45a45351194a4ac18092921a92c4501304fda390d47e7223f256691f292c12749ab0ab511fc2a22,
  0x4a706f98b5ccf22359a9888a3ec32224451d4c4fd61d4c9b6991d2b25ba3b3d21a8eb4ed7932c21cc8b282a394aa30c539906459534f56a51d65ae0c3a9d6e3a,
  0xb61888a0b5b15ba4d7e4629d11192446b2a9306a6434d71131d6695b52433ccb39d4e639f1054453d34692aca6a20a8f9118e9492851f39b0eb611294b32a92b,
  0x2a22c2a6acd8cb444a4aba584d3b48e73121a88d66a6222869a69ed4d4d136b0d651fb991147ccd476d7872be57c22eb660a8dae13dac99eb695960d6caca3b6,
  0x1871147c26e228fcf41ae4dd7e929e882c8d9233e531d2be5d547526b7311698
          ]) (by decide +kernel))
         )
         (br 145
          (chk 9 5 2 2 5 18 (p512 [
  0x753e31a39c144fc456e6b1494e44c672b982823ec72770a9a8f48aa3ecd809634e4cbb3ccb9a2c08d13eaf6229b2720f288d260a92a2a16a5cc151580a2e96c3,
  0x5455fa2023ea85252f622a71395260a5ed4988adc4e4d18291547c584d18fa0a9d808a4af5616555d8884c60b61224fd24b152626baa4b0ad4688923a8d192a,
  0x4eeacaee3798fa7cf9cc574cdbd905574855064257cbcd6cd19c90520b118acdd164944c64aa2a5a4c6730523e92c542859e5ec44929a24054951539829018a9,
  0x54153553214d8a490790949515214290166901444bcd6e72223018ae2cbd89941d5fac9118e9014e4fd446623344e4853ba84fac727296931ae891606f2a0812,
  0x8c7d0535f3e5d4afa6b93c5ce48a883a7a8299f7b88cb441501a4a0e9b93720a80d25113e94d2d5ae414f541d0122283a022d3f5425154d405075766220a88d2,
  0x927a68c554e6545120e8a96b4d14d39c156e4c482931505494299b7b11a5a979b19429aa3e28aaca4b7b56c5096a2e51abd888bd35d4d2c75ba0c54aea6a2028,
  0xbd2c2d6ba19e5ea34d322a67df46f1fcbe2428ad74ea414fd4b52120233b3d4240511a090520f11105444f339283211124b51f5c98a4054268c553e5054d0eb3,
  0x54f89967a6c4dac61bd315a99e4753947d3d23a8fa7a98c4488c56ba41d3927d11a0d6ca094e3e5312731f63c7c88fc16629f28e9cb3d364c549060a6e629fb,
  0x27c3e6f298a3e4843a97a60c45
          ]) (by decide +kernel))
          (chk 8 5 2 2 4 14 (p512 [
  0x230c3361aa49727aa6ccb8fce410e67c44f523ec9b187cab6586db114568e2234728e889f29b4f91547c6099247d7254b0d4f9c888d1cc9122b9136b14e59731,
  0x65ea51507505724dccd7c8c341d924543d623254165347063b04334b9a79eb29187118694f0cda7987153d445c466e19a5c83f4f8b8c13e42e58a3055b7ac469,
  0xa2bd50e8b93f112d2a6a0a8b850b0cb4a9ab9358f565ca51f1174393f9b22e5dd376190e4f8b97c858586839eb111868ba3ec9359113259763137ac85295a54d,
  0xf943426a
          ]) (by decide +kernel))
         )
        )
       )
       (br 155
        (br 145
         (br 144
          (chk 8 3 2 2 5 13 (p512 [
  0x5c832fcfd51dee82ab0b0ded56c9a0e20e6b19eaea2a8b111bc9eaaed6d39618b55243b97e11ab683b0f162a44f9675768e4447b41f17930b5506228aa8d36d3,
  0x30b6415155185fa8d162a4851471df16b08af2b68b83857ec37b56d39d39ecb7af60ee794a672314f50d72fb1d35ded5b88a8d861ad312227ea8d6a25c7ace43,
  0x8ea2c4da149eaa456d164d9ed412223d8ee83911586f79320e2b648a228aa837b45e9cbc9223d8c0d2545bd8f52baa0d6e7219e9b56d411ecacca622a
          ]) (by decide +kernel))
          (chk 9 6 3 3 6 20 (p512 [
  0x154961bec6798fcfb0ed58f96147ca237b2235ba3c2c7d98a4b972ac8c32d6922d67a92c7547451863e5415e47ca82bcdbd0a4c59a1877bb186190b6f25e3b07,
  0x79634e442ac69caac3d9362b7855257b605565259ec31a6972921a2c5272a17c8fd11161957474e5720afbe4ad51d875b26d5f1516a5847ca933961c142acaec,
  0x253f5152de13ec36ad63a0abb5b69ce47c9365ec269a305619396982e5f2d333cc197a2ac55b4cc7b186d475251f692b3c8eb1d371129252557050cf4dc2caf4,
  0xea3c554db6b5ca48ad316227ec744d9f63251ecd0d77d83ed0b889f2a3549054458210a4eb0c9b55cc412305444cf7d91d35caf55d8d8e2dea496754d6588b0d,
  0x5156f522d4142d47296196f1118a92258e92fb0f560a2a6baac3c9014447f4da2a1fd15575255585edbd53858b6aa4ab45516a36790547d110bd82a3e8883eeb,
  0x43b8a15ea0a4153f11136285ea1847f27daec13c9013e511455a22151128e3ca9268a443c9a27b455162228a8ab8ed6cfba0a8c7d83f95e7b42c85a2f264450,
  0xc6a9275564450525cc50b1216229f24a7d94128572ab51882bd51f3ec7de1c3ed36858792bc8b3459b3ecf7931124d8a1142ab2bd3a5ea3a5650b11f186b27ac,
  0x51b0ec22ac7da7acf14951b0e2216c3f64c52622a324a2b6b53eca1889493e5354954151aac51d4950546c36b8a392e69a3d9b6311e42cb99f68f1ed36504992,
  0x31c67d5ec5adeab172d32de5e95e47cb491381296c2c35193d061c7e835b57c678ad5a95e65d61618a99ae57a8c618a65f936bda0da6231d282172bd47caf11f,
  0xa39494f6d3614954d15e2bcfd18eba30c585867d9ef2662c33ef69b22c67aac47cbd4db4d1e
          ]) (by decide +kernel))
         )
         (br 133
          (br 81
           (chk 7 4 2 1 4 17 (p512 [
  0x1ad6a9c463a2236b54cd1305ea14955d427ddac3d4cb444af94d4e9e5354f29e68d4e633922a928ea496724b55a17315294cf8e82c4b98a8a167c75313e70745,
  0xdecf5a57b51d5323d6ba4a7a5ae52aec74618a4aa6a7c463a86aba92cc4a38752ad255366230d538e8612231d2c2a6cc572475eb2d14255e4aad96b09eb02ab6,
  0x8895f292d22
           ]) (by decide +kernel))
           (chk 9 7 4 4 5 18 (p512 [
  0x54cdbd8b5a9e4c863e47db5c8e8c72d6de35ee6a999c4a4d18a97315d6b1bccea9d5c35ee68f15e7b2d8339aea3e4c33a736b0ce1871d838c735ca7733ed1693,
  0x859618da7b2cd716165b0e2a0c3b0962cba2899344f65343fc547cd16ae1ae45492a22b533586cb22a7b1966b8d7a9a3c6b98e476a632d875722a7a94723a6bc,
  0x30cce3344365ce4678436592e8fb9835ef6a5aac219968f0cb55a1c4788733d965fa5ea654d0716a458fd83013839a71fb0c16d9647a1c689ed5e83092a3a88d,
  0xd1d4953410e9e4463b152d2648cd7ca934508733cbfbd9165b4549f268a4586a5c1c52907648d760855b0df21ae9b68833c7f619aeab26e2357022d86cf35d56,
  0xc7723a4eae6cb5588a90ecb52d5e12cc513a6695709b37e4c5f5499d173919e339472952953c2db3c438de2227cd1d1d45c1c33c6741d1757bd88b31e67a5852,
  0x8ded6108ec46f74f2caaed262a5eca53268a524f5444c9a5cc4a58cf52467c16d6ab996149a58ee21a62675089952482911a58912f4adc999c8899acb4387a9b,
  0xc9827c9a2c0a5a0ce8e91ab2a96a7a6c31dae96a1c6b9568b038b9a291d4a496a3ac920e33a2d0a23b292532d0c994d2c8a99e83a2d53492b683a9ac1a922b66,
  0x3a0cf4b64ca45654f928a7a3b152f6535d055b5e4a32d670ab284de3f916d747483982c99488eaf6a5c552d23a64cf6235723aac972608cb649152fd2d7cd145,
  0x142d751e2a52d6d96c944b63a7aa7aa5830a972dac9355a54ba791560c443fab263ada7a99a32c22e9f1522ac16ba
           ]) (by decide +kernel))
          )
          (chk 9 4 2 2 5 19 (p512 [
  0xe8acd2d1d9691192d1c8a8bd16388b2cc7063c562264ab6a6901aeb0e3a67dac61996888ab3f5055191532339b184062259574b91a6b1b26d62631192d7e8afb,
  0xa7c147e969455532918624d524746d5ac45725345ec5b6198e6bc451f68d4e5a04bc45a649a3c8ea62cb23b252d25b6e2c2a6a2d311535ab050b13154e623638,
  0x539a7dac4554db5b068761ca4456624a5118f8619a7314f92967d4e964454d53d490d367622d591130e97471316185f8ea9e6b84fb0d9710ead53cd750840b2e,
  0xb1d34d41222a6d658664e9f29172cf8cf30ec66998f28e618c331d57112b6a6abac98e91d35d4f94d4e7233c4e69a67b0c9292526a92d1e62a7c44988609525a,
  0xdb4ca6a61a66192e64c748ec94a38a334c22d5667a8f118e861c463f5b1498a99e5b56904d97261aae224c5931d19725a38a349465e6267c7488c7ebf631a629,
  0x4ae4678ae44565b4d3c4358669db6521415cc74afae2156c353c2254256c055d202b98eda48e8c4cc59e64c4466287618cb23c5c93c9755d8c4c63a568b3d1d1,
  0xd84d56588d256b19e32d562ae0214669a7ccb146ab98a4b472920b4cf888a3c46628fa4ac3141b5a4a23b6b15667c46920cf115ad25b4d7ec65245854d1fb5da,
  0x47d8647d3e5929a0b255af4a1a4da428ca0942c3a49735d29e15661d05492c94757d4fb4c463ab68af8ab132449ae9f5e8c32836988c7429ed5d1e22b7abb31a,
  0x14726a678a3aa7315ac4461c7d290
          ]) (by decide +kernel))
         )
        )
        (br 145
         (br 165
          (br 131
           (chk 7 3 1 1 5 12 (p512 [
  0xd9ea6a28a2bdf37b96c94479134593122298d1d014d9472eea3cc5562637914998d8e8ab5344635a61eafd8086996e9b26280aac4450155b0679a38b3a6ec741,
  0x57c9aa7b6916398bf5452c6a2880b35457aa921f34544cc
           ]) (by decide +kernel))
           (br 91
            (chk 8 3 2 2 4 14 (p512 [
  0xe3d4b93e55a0bd60bd4b915e15f113f51f89c5c63850abc89a2e82b06d325152c293659e3e3d64b419c8a4aa711414c916354e228296b4744c4e8f992ce662ab,
  0xd4a1142adce4ce942b7c2d5e4c44313a66ce4c711a5cab7138fa6c968a761626a296a3d4b93e4a2d06c62267acf4a29fa829eb290f520d77898ac9531192d068,
  0xb7aa0a285059290b44d1f44553988445171728a98c14f5a4ce43d4ad829fa8a9319688d2e542252c114282a745729e222b47c9ea88d1c98ce5498589ead5153,
  0x9e851653113d64a42e6347292828ea85a9a0d6ad907052eb5f988b38f5a4ab717a0d8cb388b8b8eaa697959e7a515591bc274cd7e9acb7ace7b8f8b3a8f4d445,
  0x44c4c9ec154d2b2a6cc45048b4162228a7acf4fd506520c54996e346ae527ea2a5a44eb1567
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0x2c6ba2a85aac16b312adae669f21ae537a9fb8f156afb3a3d360c64e423e6289a7d362729b294f644c4b9edead318e6b8c780841662c7192fd538f557b0e3f93,
  0x153798b59d47131a3c45862d25ad9e1635ca391161cc442cd7378c661bd4989259cc4f1e4c53965ca3c4d0142cee6722a3f57731caf89a163d49f33d152d25ac,
  0xa38f58b89e9eb6744d5e8f558f535c828a39fcbf29e22c32d2cbc2c3e501265ae85a26af27256947858fd262cca534789e3c44cc7a39ae80a16772623d5311f5,
  0xd1e8b0aea7e2615d867b698fd455110f592a7257a2631d156bd9c8997b92d1c8a93142d15b3959af8f91fac989e14899ae44dfabd8bd4b56a2a494a628ac4d63,
  0xc89afc1fc64be62688abc988fdcb863a23314f43d51198a7a23b398557917053d8415835f63c9712e8f11333cee5381becf8b15cfe20a67e2d2a27ca644c4fd1,
  0x3b3c8299e88942c718eb54dc2c1132f4775ec91afb1ea751c3b9151b4b5608f929cfe9f3587731cb52e439afc4c68e2fece7f458671ccc722250d9c899133ba2,
  0xef475dc5e8ca459bc9f5a88b264494a160952ab24a1b499a3c4d9e1a6cf6395e16b0159cf933dae9b20a94a2a7c963227676795e68c414f960a2b6730a1ead7b,
  0x3f5938528e56ad62610c698dc83222989259cc4d9e1d5252a5136b8f916b0544d5eab16340532445151eb39223631ea98c06823d50133433a02334914fb064a0,
  0x63d8b2de4f95dad985526ee8b1ac3e51129a8b4f94e35c4c37d8c988a39d4ad27c7c8f9
            ]) (by decide +kernel))
           )
          )
          (br 160
           (chk 9 5 3 2 5 19 (p512 [
  0xaf48ad8c80aca96a22fb1012c4fb58eb692aae724454904c8f69ca0ec3d3a8ac1883af7834e5a75b1392c58a27ab73f539b182dec67a8a13d69311bdaae4347,
  0xea7ea0f6f1f75d0a934d1d2d44f4b93ed25bda6e227aa0f2d1a6314a16b95d1aea13c8b5304a99e8bdb5d4592858da588ae71d11e3da4a52b5e0294c55560f58,
  0x3ed134dc5c839f641d134daf4aeca47d8586db174a6623ee4aa3a28c322e929179691d59d638aa6c41d7a41e5a1fa62af499187538ad6da656cada0eb2a14929,
  0xc44f5476f624ac1a6254e2f117d850a222b6bd35c998ea26fb16f4b5f64b5ae202bd44f1ec3202549ae2dd9a56cada651d35cb761d8e2a14296bec5feb63f5f6,
  0x49eaf2a48bc8c3b4dbd67222b4d660315ad88a9456098ec328a35e5aab2629e992fd17b8e88366c05f656419b51bd4fb61ecf139cd4c88afe1465e8f2639ae92,
  0x7992f98f8f54548a9a23d51f335a6bd1fa22cc347dea6baae022c7012cf13a6ce48ba3a8f91fa2a0247e2a584fd11db7c4427d6e63557170af8b98d559a68ed1,
  0x5ec2a6b5c8f8ab26488d9c9a97aaec7c2cea4d8d56b78e8fb47d616b8bd23f61668b7acf5d117a48c25ed8e9b0134e4747a9424b9a63d4fb3151555c445856dc,
  0xfa9891741ec620e8b8712855612f076999ac996bd4699111725485eb75593245c475495b9faab149c1956d3b192d5145bc74f93f592a6c84558ab908bd96a3e2,
  0xd26bab48c197955d9d5d96848ae68b112de8388ec448e99b3d3462b6322e4748ead4c188a9a7e91122c88adc991ec899a34d1f288b4c7ea3a889115aaae5ac91,
  0x9eb0ac7af216ac7972b3
           ]) (by decide +kernel))
           (br 69
            (br 87
             (chk 8 4 2 2 4 13 (p512 [
  0xa2c32de7291142c18a53292558535969e4c251c23d679ea9a4f45aaac9caf29945f575b26cbfab70b8a91d3e4f542c5c90623cea4fc4c689327ccf4a3c050aa3,
  0x4d908c5d16528aa5b4726a9ea2b0115dada4b1d5faac2b77911b1357d6e5fa6c318f68eabe18a9111d446b67b618c52c4653e47b5b8f94049091396a6a2ae7a1,
  0x2ca692a3596b5b0a2dbe7aa494d858a6cb535adc1c3fa261d42a5923b97f4d264a1ad9ec1ed395498e0f6c531d425b91e152b728ec34a9135253d45d7230a7b0,
  0x4f19488a4280a93474
             ]) (by decide +kernel))
             (br 156
              (chk 8 5 3 3 5 14 (p512 [
  0x3558afa2a8285b3d48f5b19a4e95b82a6d86b70a7a4a4a23a8a8fb473f6261dc7b030a8d42284faad2b6b7618a315c5693ab729d362b4a71f32d16253a159ac7,
  0x4629ac4c34d8c35584da8c67af8b92c4531628595669a3c445865591d58a8eb6cf2928592d5bc82c2d9344d36398b7a6d13ad84ec44cdaf8f52a410b113d68f1,
  0x565bd4dadabe5bcb959d5fc995f2de526bf5b42c4468e8babeab0ea8515b23aab2368e7f2be20af52151120a6bb79569f518b3d6caf9015bd47ad9dcf6c30fb1,
  0x5c9931314db789f44c96a236faed6c64d729b3
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 17 (p512 [
  0x926288a424e8c32ae2e4a64a68921aebd68b471a27c9490b733cab9ec745858a4152dadb0e2244c16a54cf6231d22301428f9444334b93ed13a3ca4a4cd54315,
  0x62b130a90931589593247568e047da7a62d868ed7469ada39ae42e622948e644eba66bf434ca35ca3a4a59b052b625b315850a27a69a4b7b44ede446ba8599af,
  0xa90ab32b062d5838e894c46260fa7cb0ca53da14a4979345613f66244e52a11566189ed744f6985ec9f61972d32dd52f59092118e73214afac2c90c3bd936d12,
  0x192ab7a8b7c4d1d13dbbabb2d0ee8891723b5d6988ec448e9dd3a730e6ae936324b15588ea275d6993d5a93c98a3a4c53d3b9614f496b16224744b71694c1692,
  0x5523f4a6a168290b416cea4cc5a22a4d1475053f5921f70545c42d52ae8e7114a48ed25721865655b2fc8a2169242d0563cc5f241cc93e59a285311227ea0ad1,
  0x872d5ed5da4942a2a7a5152d88ae63a4f45265a9eb1b0527a262a1b0be43dab662ca2a7b13558b731d1d7dc459220f31286035f131b7aba16a7d96f3147442b1,
  0x944151761956b2cb445e227ec867a0a9486629ec14fda6b2483a0a7a905a488ba0b119ea6a4f5217cab49893d45e9250c042e497a29f2669862c4fd2929ec441,
  0x524a2abaa69fb2128a96c445de2e45f1a8e917a4917475595
              ]) (by decide +kernel))
             )
            )
            (br 163
             (br 85
              (chk 8 5 3 3 5 16 (p512 [
  0x8d74619af2544e2b290c32d4a9888f590921a489eaa4b9172bf3d6624c426ce54d242fd648cf2dca9098bf5ea888b6bd511bcb0e0e09b31cb5acadaa95164b2d,
  0x895e89a8a9884dbd41e58e47a2f019cc94898fd3d5868b8a4b0ef624af5444fd40444546fb9c860a84b11f73d2e4acaa6bdbd52112afd0a37d9eb3126305a288,
  0x62ae9f69c97bb3b26514a2cc5154e546183392a515478f5525011cd3909ca6cb73144d6f17302b396e7e8bd2a48ea3cb78891123b672de424868a51662b50d78,
  0xc2d86169bfd253d58c35d423a9821d46f3058ea37d8fd28b635bce4b0a9a7e91359ca1404f53f6721eaa1a28c73f4414fdc2ac2a12c6b716f4e55388d15f7312,
  0x10b0f53f5073ab0c61c55451ae618c3476223068afb2424853d828f57e8f523e025fd9318f490a188a02a31115191d202a1ae91db1d6c51
              ]) (by decide +kernel))
              (br 133
               (chk 7 4 2 2 5 15 (p512 [
  0xd4daf41dc398b654cb490a72af4d9394c468a629b7ad3426c5c9a2b72fe625785acc68a344b9514899139ea5abd17a4b53998a65f23444696b3d49492cb622a3,
  0xd17e4c4d15d5072d525243875b8f625b25347269b2c63e55e2345b30c3da84c3b272d20b2120b154d87b20df699169514889a23449930d43391f25c993479a32,
  0xc
               ]) (by decide +kernel))
               (br 81
                (chk 8 4 2 2 4 16 (p512 [
  0x51114b4c22c4754050afb0ea2f50a9b088b0d4d699f6a93b8bdafd1326d5e4457b2028aa6c5e57e4e8fe5b91d4b5156bbec222774d8fed3139455f6adc4d427b,
  0x1445e725cb0630d2d48cc68afb07ea237b1a65b61a2612d5f8fec1939bc98f56cb630d3b1116763da258a028528a94a5abd7d8fd0fe5f9f71110b014d8d36ad0,
  0x3f5424450ac311161b1c44cadcc51d8893156488c7542b79c835d8711524b947417265688ad9537b888a6e05fb31968c547492a7ab72c24297e9f13d88a52fd4,
  0xa84d78a9454c47f1dd0a4c488a2e7ea855249488a031d30ead8c32e62a4296c94a2e808b54950145cde7769a269b11d30e222031d44d7a35d139496749463622,
  0x27a6ba8a96850b1ecf888a13f5014c63a4c62ec323a67911caa2f1323a8b9392fea2a3a80
                ]) (by decide +kernel))
                (chk 9 5 3 3 5 17 (p512 [
  0xcb6b707f9ca2a279254f6e645465274ad10a3362a305311a4cab7182c72c696b5c8e93cb61af730b94c56e2f96ca61019299a3ab3c6f39a3c9ea62c39ed36fb,
  0x7c474b18b74518689ce6222a4a12c739a485b96add062e69f1cd831394f97e6727a98ace2925098e92ce6e64051128b291868ecf428b8b3f67266cc45ccb467a,
  0x5156392c1c8ea2a18e9922280a2b7b9296a45456c943bad4de8f69a269b15a8098a508754941e90a098e6670fd4b5112dadd3e284ad3447b0b627a39b5d1e3da,
  0x1864c57230d253be2c4c68a829394c47952480e4f16ad915131b7877c9e2c88d6d8617e1b9fa3cdeca77f19388880b0c94c94ee7b1455256348454de5863e4a5,
  0xa4c41e4fe3bdecb667bfac6125405431522a13a5096f17110989ea9d1d4b64e6c7175b8772fc80a2a5fdecf617e1e4fd484bf33f1e2d4853bdeca2ab76383915,
  0x585770e70758c32a2ab72f6284b55ba0e10e5aaf2ce339fcd30c528410d3d83a037b11d4554dbdadd86899ec1fcee16a4689f2ddec4a517406f69ca2
                ]) (by decide +kernel))
               )
              )
             )
             (br 156
              (chk 9 5 3 3 6 17 (p512 [
  0x84c90f944515b79ed4e265110f6a15791522a89d356ec32222f48890aa3898e644531293135092e9b68d6c6796e4d467d4d4d111a9a9a82a424b5f331ada4b0b,
  0x2d9ed9c51531a489e98e61a8ca4adf3e446df5f7d96f1ec3da848998e80a22fb088a34a1609520f67ddbd5f2a6a6901446ba445f7673e467a228aa854644c33a,
  0x9e8485eb494f565b3c14b38fd15e4d9fabdbb9134c6a644d052cf652635353c46ba2dc995349aa9b8f053dfcb761898bf4c94b69aacdbc8096f4b69aa48b2a15,
  0x513a4a849695aa69355d460d36deb1d9c416d2b729ab1a0a4c47aa0b452e74950949415135956ea7bc87a9ae26234d72fd61d342e76f90a6259d1f2f5f313186,
  0xa263c898d4d593024c5fa5262a8ed7ca4abe7cc7d46584c2e7c4c6a67cab36f57efe2924dd7c1e4fd80a2664d356e0a3a9a436f5dc4c55f51aeebf935a28af9e,
  0xda4857d86aea2e3d63e6223ac335c619ae854b431cb71a27e98ec327a44aae2232f6f96cc4bf99e63c4cb2a62284d74c602414c6a7b1727a68d7e23497dd4c80,
  0x88c33348ad148acf5fa15d98a3a9ed14d759e224c57358535495424c482a7ab0c04d105cd153d68c446b99aa2901c09a373a4bec67a2e1135bc5cc3202cf1871,
  0x14915c80e1cc99476f07a269824169a5252545501c3888a8eded314980a627a9fa8ea223f511518c724a8b8f4575baac9
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 16 (p512 [
  0x89315360f8b4d97f575174c44c5f282a924d4f93460e45e23450ab64ace989854c5674d511596ba222b3ac2c342c9b1fb31689af3d26a968af4d52d8bd36b721,
  0x51074a52d4c69235d314b69a3153160e8a44457a928ad3464a3b45c593d29a9ec054514d98d8c53869a27495356a2ad054049561a8b1d0a361b5ca294d406628,
  0xb0cfd39bec576927a8fb1f6699576f0afa9e067a1a33d969112bf3db0a9b8d2de346bab099a4169a2acad9f7059e8fd9a8b785d8d9257c6195f64cf55d4963b4,
  0x6d32222e6de4baac66956586b6f94fcc43e62a7da1735b18afb0c56e2cc296a579494453d0ab1ec8aa4cc58620abca264fb0c55ad5a75b0d14a4fd4d58614266,
  0x67dd4e522beb7ac3113e447d5656507ad8b0b45f69f03cae56188ab468a3e888cda48a9a0abcdbc7eb357242d5b335f22e48326c45d057d866a24b94db0c446b,
  0xaaac30c99adb4c2b70542d1d619a61f35b83d2430cf611782cc5567ed359229a56b44859f242da2c99acb430c8fae4b7981af8b9a9cb62244d111eaab20afb2f,
  0x56adaa6c33d6922ceafab7052165eeb656ebebcc45250b3abf05688ab92d25ae8e83d53182b5d290b52a6fd35e6256a52b9a68579072453f5b15e56e2e223315,
  0xd66236f5a5f635eba8bd6c051d25f6add7d1347daed127a574af2f63a6b82fbee924053d525f25653d3e4d14a5fa2be147636baa701a6cd43156757e227c99a1,
  0x1732921571d88becf916b0b23a585016b91147501295368994d63d7316a518671edaf117dd7caf8a30b1
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 133
          (chk 9 5 2 2 5 21 (p512 [
  0xca222af450f9aca73253d50d61888aaea72d27296a2a8bcd68e584d725a58592ab26c3ed9e6bb0b6f41c55a228a911454c7add862aea61f661dc4ab89d1e634b,
  0xcb2917256d4dabcb6722bc619571121aa2a94f50a561a0f2d3e5922bd2d4d4f5514284a53d497949f2c958c142c994a6a96ce62e4147aa8b111633e60b391927,
  0x3469a988a4bd51d152a6cc6c32d2624c69216e911fd4211565cc60a7c82461ab0993314a4d13e65b398bd4c33cb941e2228b1194a2a7c8bd4b4f96b84f6228aa,
  0x96f0b1c76225cda45585bc74cd596d3392725ca27457dcc44c62217a55aa4c727ab7ce5f64451dae8af35c98aac86af46ba93575acb68e173614a414af5949f2,
  0x75947cc954d56e7220ef51aef93251d23b21a4dcc4c54510e5ec450dbda3a5e58147461a3aab262acafc1d6628edef26a396d1c0a52e53d8aa8b11068e1cbf8a,
  0x2d565ba2f0d0bd0ff7b22d7eab93127a62a6311559f64461b5b20e7a8242f92654262a1aa2b0ccd3d64a2f2909f286c1eb622b5935ca9186b699aa2be5219e95,
  0x5b989119a90d2264b3913d88889dc464cf50598a2e92d15f62155d31c41d31acaba8720ebd26204c4e83915c89254f4bdbb96f35ebaf93d48e9f28ad242bd072,
  0x9ea735b0c19ca634f22a11eab2fe6393519612624396e9ea4a5ed8d0bd8eda4294b6dc6629ae1ec6b9c450518e8aa9a435912224575e2d28aebd1e68d8c5971f,
  0xabf6891ea2cc47ca2a2ae9f394985b99653d178aa8b312ba8ba9ed7ce50622e4951545d1d3c8cb478a4c8525498f945c3056e65d3d0739b98496cb3127b452c2,
  0xb9987394c4bd1ea68a9a5348ea42a6892b0c61a0ee6799c9394967a2af39b5c1422e724d4b59173988c4c30453e7279558d1c3822
          ]) (by decide +kernel))
          (br 131
           (chk 7 4 2 2 4 13 (p512 [
  0x5ab656d144a531b4969d59113e6af21263156992122aab26b5b4c4285497c91155d7cabab62532154a2b4145d1c4c5365595a64869b2469d1c55ae32d496234b,
  0x34e3a4b4d33db0ca4a826992d56a6c2a5210f8fe7caac69abe5b8d34b5155dd562bf2d56a2c061ca525b
           ]) (by decide +kernel))
           (br 165
            (br 152
             (chk 8 5 2 2 4 16 (p512 [
  0xdb4d8655d13089a0df655996b7888d7325f255ccb192ab2dd1335e521f67b1968708f1eda66ba7cab8b3c14de4f8c94a626ab027cc9b8becab88adc6bbe6a71f,
  0x4c27a6cc3a394730d922b6a9bee725c5474e5562acc3273490c9b8a9a5a957577c831e1b47454f994adc54afa7d9539c8d30d32af369ca25932d07b2dcb0dc43,
  0xec2c24dd1d3967956a9a3c428d328ec34e430e8ebbb1d97888af94765cf6bba2c19aac8f27df3571f22f2548d164c44515565c99af9b888f9cd241068733c7b5,
  0x1471929c8fda39
             ]) (by decide +kernel))
             (br 146
              (chk 7 4 2 2 6 15 (p512 [
  0xe6bbec669f6a096e34e3f63135608c35adf27aa5a4d4c5abea093586b34f908ba1c5497a378ba9d7c963131831f3d5a614566c5c5251589c35357d96330e0b39,
  0x2b414f53633d56b51f2d7115a089eb362e9a8cb444f917a9e8c127aa9889ea2b48f09e97a912d5f23da299a2f5658ac4e8ed308bb0e8a5e4b989eddd4588c4e8,
  0x45431c752893e18af93d467a868a66867936f98aafc9ea822
              ]) (by decide +kernel))
              (chk 9 7 4 4 5 18 (p512 [
  0x12fccf2ce9c94aa6a1a3259a2cf11525823062b2929a304b533868a9f3951cf527260b265245d5f3f4b596e4c678d3222cf9489696b113d62e8f2925fbe62735,
  0x1388a829f35d4722254da14554d8ba8e8fce5f6524a11119e94345435f32d14944906ab864dfb574550d05a95b1543936fba793d157a7c34fb6695e7a9492d31,
  0x889eaad2fc33e228aa2e44557394d85f44893aad88c4d495051f063c4c65ad55bbba3e1fb29a6b25472828f8cf8b8c9a7ce5a61675dd5388c4d1f1fa2debbaa7,
  0x6f9cbe63f291ea1eaa5a0a72868cda734d33d0d456525c5292b445cadb897144d6d390f6cf8894d14a9c9415dd0d94b242962e5796b1145457e22cf55857c44,
  0x6d7058672a4848e4d699e8abc2c3582b2a8a7a8c115266962b0bd69ac9899451679c9af1334c3267b931ae45d453359215643626a9b2461d65a60c3a2c05f74d,
  0x361a7a8aca2f0d29af527a4594eb4c45a62d29ea8b11455f7391ea29b39868cf47911515397d90d22a66d1d7e5253922a66ac4a9344f950ab45c8c74e5f2305f,
  0x9686a9465b2620d93282c9add86fba79ea1f2455630d345113d43e59a55a8a2f27ab4d0d0ab86a8abf3c8bbc45f73d181b0a9a041addf70d3d58e3468b671855,
  0x7282845d6b89c4505c98cb182fb334d744e2a4e4fd3d505a68d70cd618c39cb249b7ccf41936b32ece32df6578619430132464bee92196ab174b7b3460b24c31,
  0x1132acb756c30cd3a284bb2463e8b014369a55d115150116f6360c5c31d172dc8763e1a27caf45c60aad92f92
              ]) (by decide +kernel))
             )
            )
            (br 137
             (br 167
              (chk 8 5 3 3 7 16 (p512 [
  0xaad7b34c1dd7731d1631da6a52826883db0dfb4d64cb4aead2a08a322e8a14188c765a4a45598e8b15d88ad6a39a8c121c969827e8b9b0622a315bb9a2e72fb,
  0x16b7c3511949455066a3e47cd6c3d4c13e6d6476b623a94b0d17a0b4e72c92ae9a91162929508a53f467a82a926ac9aba54c44a0ca63a222adaacd19c91757c3,
  0x4a7e99a8a8949fa88c84cd17e69956add149edd587a395723b5b45cb99a61825e9a729b5ab6305ea66d5b7c8a33e622ab9c8b53f4cd456f7410a950516698b59,
  0x10d3d4869174951d509eb390ab5c8a3dad7b5148350ca44d4f945e4223a9b51e5257545454f955d7c445
              ]) (by decide +kernel))
              (br 169
               (chk 7 5 3 3 5 13 (p512 [
  0xb1115191e5baae5a28eae08eade8267a8d8b186fb5ac439cc5c4a57e454aba927aca4306739b4c55623a8baaeb623d6b11f73139454cf4991e2d4ad41e1df747,
  0x23b1514d94a627da6a68cb42626396e2218711ad92d15d88d6cfb55d140b6c33f5f6505562ad460c9a0a628895f5f13e5b856c4506f
               ]) (by decide +kernel))
               (chk 9 5 3 3 6 17 (p512 [
  0x1d7ea2b31abd6cb591e4a452c347ca5315222869775bce5462a4ad88a62ce47cc55a6139889eb0d35cd3c3e6c5a6522535d33515a291156cfd455659cbee8347,
  0x3e479294d525b39164f5254e6aec3b4c92a526a62a8e88ea52aec85454554aab2722963a8a9f28b9712f49c98252a2aab9a91598860a2aab1158e9f33945c515,
  0x4369a608adc4662fb26a304585654f5f69ccc49caaf5b8893556d697c9297ad159224288b0caf23ab72421bf06afa2c3e4b651851d74cd3d916bf1167ca3ac91,
  0x645986ba2b3294753156e7221c9ca7b31272b9d6d0a2beb4ab731475fa8ad15f60f9586723d67a446536b24298d6c2527ca6b6b10a1867b4c516ab222d390d7c,
  0xab48d34c4c1ac898da48dad869b3cadcc5251a335a4aca2b655c75294c46398605f1bd865b30e8751c34ada2afd15649a2d433913d4c4b6458d12e4c122c56d4,
  0x1575b58f5adce47cc57364a5311ea488ea6b0f9a2a2aa49214557959e524453548490de5299edacc5b2626cab8ae6c3e62b5baf863946458a1aead32913d4770,
  0x8ecb4fb25ad3b792dbdd2488afe8ed14b0d06bf5b060ce5457a915ce8b2adeb0ce69205cca5eb793167a16254c849c93154c4488be6b64a49ea62a91175093d3,
  0xadd4741b5aad7b25a4c62eb59569b23a28b110a6c3511476d617cc710d927d9a62227cd75459aa634161a5a3574152496afea0cd488cc48e886b78b87cc85150,
  0x42a725b0d38b890cb4b0cc6be1861397ca3a88b0c8e
               ]) (by decide +kernel))
              )
             )
             (chk 9 4 2 2 5 17 (p512 [
  0x45a22e6c32e461972fd0c32e622c94747eaef4d94843b0c32623639a9352b71145505568c9115beae6c347457d736199afd9ed1430e0a454a6ca63a56cb6a71f,
  0xabafc467208ecc57256c165a344beaba68d0561061a7e6256855a447f5d4a58e99b3d13230ebe566ba68cd4294cd454fd0cd415924455f5ce5d121dd4d3f5632,
  0x1a34998d8d06326aea8c272a32d5862c4ab2fc4454741a4824693154757b631936b17ecd9ad3cae963a294122ea0abf456895d1111a2fd61917b1b3f459a8a08,
  0x622172ab30cd3a9ce6624a43a8b94daa61d5fa3469b472c298c744554d51916698b9444d32dea73996898aa4b50549cd96ab11d52a5c6592eb70b711a86a24a3,
  0xb470c37ea2ac7867a2ab4917735ae22146b911533ee6c350ce4a4a22276fe5b949446d7459494504de5d3d29602a39532ba9ea2480a8ea3a2c454d1a22bf7d57,
  0x257216e850fb7752901a68df4507a42a92379493451165ed232cb7cfce6621131128e34d0ea6ae451e22a52925c93da395b452631d3365b5305b8914451db4ab,
  0x5b5b61973452024d51d51672cd272868d5b0d6325b4d586b7311674f51516e8e8b957d91a4d165266947202a3a7a4f4895754b1152442aeea486d525121a2552,
  0x32cfd293013252d1922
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
    (br 144
     (br 149
      (br 105
       (br 143
        (chk 7 3 2 2 4 14 (p512 [
  0xd94a9c4bd3d51c6094a5752e5de7aa77ac44a28af2028c8ee9b07d33ae467ab49895eaca9e0a293454c45389f30e62fd97a22b51562c4c52b6a58a766a5e0b41,
  0x5695f01799dcc7ab8a63f65ec315d51cf57e9453d42f3454c6ae5155979d5466bf60a28a98d54ca8c2a69724c62a82bf65e1ea9719e61b3452d5f19eae79c04f,
  0xf2f560a9b054c515033d31828
        ]) (by decide +kernel))
        (br 152
         (chk 8 5 3 2 5 18 (p512 [
  0x3c5447505265e64568f011729ca0e8ca7afd4994714ac728e6687e7d1234bcab2cad48ad74b5a2a6288adae0299658cd2d47990e5c98c28f1daba46fd4bd42b1,
  0xca325485a602b1c7565508a3947b2a338758c4054254a74c565c544b92314e52b354b1968ead433cb9315f28eaa60e89a2b3d23aa29013144f51ca982a2651c8,
  0xfd03ed26baa3c756a24c4bc1c5663a7c8a3c75074994765d5d73011fa54a5a3e5867a94d30cf55952d838326bac9c04a951e3a3e52d89b142fb050cd2d60b495,
  0xd251dbcae4038f5308f552d574e8a51ea7cdaecb0744c2663a30d572f30714d335931849382dacfd0cd525867ac754e284cb2736b23afd51d5629632c9366c14,
  0x30cc1122ab2d48caa4a485a
         ]) (by decide +kernel))
         (br 151
          (chk 8 3 2 2 4 12 (p512 [
  0x8aa55a2a6ba3d4a39ea65c15154463a41d4d494a145482b243d4fd21d4264a4b116194d0552c4a9499eb0544444545548f525ccbaec74516e688911b0c5572c5,
  0x8d25aa860a9c9d27cad19a52d7263c1dea2c6c317dae8a14e8a156bd45cc162206b53942f5445f2cf20e94a2a25d1549947143557e8cf88ac482a22183117e84,
  0x4f7ea4a799457ca84455115c92a41cf944488d5eaa4448aa238755d420f561932a92944452e44542ad4e8b4a4cf9304b58a1bdc1c50c5430deb1153ca45c94f5,
  0xb9444cb1
          ]) (by decide +kernel))
          (br 98
           (chk 8 7 4 4 5 14 (p512 [
  0xa1be8a14183997230cecf444c9cf63a972222848391dc3ac76b618fd8999630d1132c41d86a1223255791d48cf912ecb2b3110a7514ce30e0e65a4c50abd7315,
  0x7541586a0c1c45b2c65a849ebe646a909bdad86919963f49d8894b0f24ed745cd34c6c45136787a97248b3d2360ce448d167c8f914e43a22cf14183a9e65c8de,
  0x5c9624b58291a2d25828fd48d2989d741463a2e461a4d2d679820c33999707305ea2e483cf50522682a75f232a13ef54151db5b0ca4a7b412269ec962241433c,
  0x5353d7c9fb13252888fda78aba0bd43f69ea0ae444501a3b0c918e64b43cb3d230a7
           ]) (by decide +kernel))
           (br 83
            (chk 9 4 2 2 5 15 (p512 [
  0xbe4229267998ea0a268ebd652a127a7eaba7ca723e4a15489d2b47e95b291f451d7257b3b3d7a96352c9499e54d5d861fb5f56d570757e9eb4750454cf63b11,
  0x9fa5143ce9a7ed1df2a08fd3e467a03073cc3cd9ef533b499180692af17498aae555504b9866962579a4aba4a8b0119ef58e94f0cf25e3aa5a7301515132aa8,
  0x7af520e50505465861625cbcc8730c4ba2af93e8c6a273d4141660e89ca6aa414a7a2645479ac68a4a9f55518641c5944eab29c584b14757eaaf35fe46af0638,
  0x3e59e3e4a92ba80b0460952c720a7e9418eae425e0a8ea2655d1347431b0cc794a335535899304ad31c639838b3e86308261c1c50547609f4be8a0952c183d56,
  0x252fd0cd3ec04a3a928a8a49738580a7a3364a3363231cc34a9073f4f912a12eb92560a33e326b12e6791eaa41c9120ec353ccd22a57d2e27a97abc74fa931f2,
  0xa5a3aa2852d9eb935d547d
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 15 (p512 [
  0xe4617ad5c61aba54c762229666c1c54962558c353cabd6eab051869b98f23155a48c755e027ac749baae4e55d7a8c33d63b11b18f319c33a9ea10a180a652ecf,
  0x2a5154faac14808524d67aa2e0b2914f2d57256827d4f2d59aa1809eb1d1424197e286b2a7a722559a7a883952a1554ab5cbe6ae51c96924b10b53d60f4b0c34,
  0xb5aba549498ab0c26e0a619077c93e8e24d2d12635c145094af5438f59b8f94a4f331c0cecd80aab4920aaa9432d052a2de683bd69614b2a60f471724197e2e5,
  0x5c9e62b1d11d5a932a7c8c91ca4455e6970a5a3a82534ab41e4614a559331d9494179bf5420be60aac9f13e574b555c750588ac43d450aaa7ad2515af9495ac,
  0x780a269950543291262bc938091d5f8934a90544ca55c94548d4f3046692a5cca453e3244e7afdaa945534fd19a24e2b0522b1d17951ccd6595519b4757c8cfa,
  0x20f349ae53d5f8f9254ad0adab8ad4bc1cacc44a793688825e0aa94442a60e59568c94aa76aa3cd0124655d3c919fa7c99241e225151d809073e51549b0c8a90,
  0x4755a853a20ec33cc4c8526be61c74f9445723e49953d7bc59f4619e688831e924b997012a5118ea852715101619825295e24c8ec053d4a8974551123a57c057,
  0xcd5160e192c327c9328f5d8e8f34ba8451c871726b3e86130c8d2e430c8733a0e79d1c799f28e8fd2f749a39ad426587ca64a915b1132c83a4651de622c839e7,
  0x2b44bc75220ea499cd3925d322d5820f34ba0e935c89320e4ba46af182618cd4756a2ad5e9b15e6398249a544995e3d63ab935de4568d648d3a48e726685353a,
  0x24c219824ba34498993355e60a549192ead04cbe52357ae45a8cd
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 75
        (chk 8 5 2 2 4 14 (p512 [
  0x658e57bcd63304679fa63c8e2aab15679a4616f1f53ccb1433cc4e13d6e65d5d9a53545132a4c7d0715d8fa5e53c048ec444745ab34912d7638292d88d5d8f0b,
  0xbd4f35c8f88f9af0541d1197ad7634999ecb19632cb725a60bd69624c52e528ed7c3d51d1beae43a0e29602f333c52a5a6b865c04cf46511b1c8d8e24c1af054,
  0x5d2bb6933230632cf182a29eb2908350c552da5b1c41d112d6965794b7e8c72bccd1a291a227eca44ca46bdac715ad8b73f4cd8f8459322655288b1caf629154,
  0x19b4516b1d2ba7a9fa14f158eb5c2528b679fa8ca0e514d761c809fb5d0852bd3d60a9e2b4b0cd82a9a5254d4de3a2d260c15079489d35cc14662a22d01679
        ]) (by decide +kernel))
        (br 99
         (br 103
          (chk 7 5 2 2 4 14 (p512 [
  0x195705465131fe89c465b4b05951fafa9655d4f559ff0529685a3f1120e2ac83a849337618cfa5ec32ae462ac8fcb442b5e2aeab377a90520a83a025acdd2763,
  0x64be3456a26f015294e49bcc88d0c608bbd648b4be0a7f83da76221ac6687fa75ea528d14056a8b142a48ad8089d4e5197aa9de615982923a1b0d561fef58986,
  0x19a468bba17052d7115583cc15015aa2c4
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 20 (p512 [
  0x2cff61b0452e5e85956a58fd8c2ad234e616474576872d22a8293720c4e60a969159ba74a724b0c9c97e96c4eae1631348cc314e7e9eb2947c2b4a782c569711,
  0x61956750f27ea7455a9e46a110b24ed6608b4d2565918cd48d5d64905a5cc4a5d0e02414ab1267ea02cb021d6c8342d9723156f5628618a946c14558fd4148d4,
  0xcb8fd2c91866c1d57619562ac97c8d3a4bd622a5265254b1fe8ea9f2315685b04a5a9460a3a838c1466166b0cda4a9aa589cabac32158229aa5b0ccb24d4a2ac,
  0x9fe1fa64a0a91a848cd2602c31fa415579888ca2ac161aac18291c5542a498b1310580a2662a52f55387b2943d53668a34578ac9ad313bc044551a57982a7202,
  0xa51d4d53d234c6d2ab8088a982284c18082f1acc158c151394915246a08e74756c828af35e4648e26ab1ad8a28aaf4c4ff1a294a63011fefd246284af3062aa3,
  0x6949d5982fd13132d4f7eac62a2ae7ad1c57106bf07da3ab6af169144ad509ea26c9d5284ebcd4357b0c5095a2854357b0e2bc3e9435b263474eb2c9192383a0,
  0xaf34527378091511c19cc1238c1324de41c6720eaf419567353b0c8e9faaaa5a7ad0c2951d4568e6291d7aa5285c4c45852a85317e8a57a8f5415961ecc15584,
  0x2a60835907476168b4e929153154983da16738f86f4a48347c4651694a3e9d7e88b7a95d15b8aa8a989153369a285314a6730514fb4a8a4159a3d5459cc64cb8,
  0x4dc98a3a9931655a72d1b58b5c54d751cc116b8ad64a4a2a6091d52c048abf56a40420a7380a52f520a7a942af080c55315360b1d1153060a217698cb5d4ef32,
  0x2bc35cf652a0e56caf41e8abba4cf50f5334af82a3a9894a4062a295314553211d859627ac14fd23b0168905
          ]) (by decide +kernel))
         )
         (chk 9 4 2 2 6 18 (p512 [
  0x312365a260bf8291685b0c9b23e42d3693ab88596bacabf053e46bc8ec6cd1e62923ed34cd5c8c342d1a47d62c18c882a8ea5a526098ac31fa60d9661c8e6f15,
  0x7ec36684158691d14d753d13129bca4a47c80ad4a74968a50ccb26e9e89b36962d65597ec342c344c585b045fd7cafd2c187a4d3d6e53c8ec61f34d53c9c9af6,
  0xbf197371ea1aca782d2e5227a4a94ec335c6194e30ec612e96c132ca595729e022d54129d06a58fb345f98655996a6a8e2fe9e174fd608b5bccb742c798b7459,
  0x54148d4b6190b6bcf54e1eacb44c7999757091a854365c047aa033d09b419261e6b1a8649c16af0b588fd18630dab608837cc1461a26514cb44ee618660c16b2,
  0xd962aa9ea8696a464daff072cb4f10e4ca9425586265264e90715b6524c8c9f29d82850992c5daca580d5e165e55752c91d0c83a9ea189b106c3abc2c42d3655,
  0x653c8c539014f6465851d52d74658c591a03391114a5ea294252c383a9aa98e8c32a577a78b131462ce55d89d5c324951acbf2d6aba9648d3aa128e49d0d8648,
  0x314d127a55b0c4f6b
         ]) (by decide +kernel))
        )
       )
      )
      (br 133
       (br 81
        (chk 9 5 2 2 5 20 (p512 [
  0x2d8f1f2969ec4c2cca53e6965fc5e322843aadcbf1a2358ee4a91147d57898b1464bfa2896a0b478eb1d564b49e977add2d7b18e66d8ca396366a6b4f3fe46af,
  0x7acd5a84f41427a86bf1f262a1a82d2c4f5f2869054351d5cb365a30cb30b3a5b1ca6acaa4b04ab93279892d3603351576059b3d18e92a1a60cb45b94b619665,
  0x8ea781edf263af68aa1a88d1d4f4a54319b17a594f16743434a1ca459c9492a928fb1ca289b2fd9a8ab060a434f33e4ff41420c619e67f96f4b9c97e9a886d2e,
  0x1074b8890116e3e50533c7c2cd525090d4ca0b2d20aa7a26a19fed392f414ad24c4994319cc89293426d6e4b93261c66c64649ec351d4165b5766ad41f265cd6,
  0xc33fd365154724a62c450d3e52230d2f515137989109aff31488c4c9d56898d1d438e8f9494868a992a327ca0c3049528519869f25ca6498c759b2d1064ca92,
  0xcb1c335323351341a85496095714ec728e9e98ea4a2c7923e79b061b1929230e22166836684c5868999a9962c4053a60882ce6c7490f26893acb25e94c458f23,
  0x1a82d1c104c597a92a1d8c8998a8892f3fe934b63afc829864e8b722cb923eb1a268362c6799699ab84ec0480d24276027999a996389ca6a9e89b6b56ca51394,
  0x7c990aa20e7286a862dd1d2534343516474994e94d92d5cc392e4bc49a658629ca96695b58cb38eb1c41a1a5c8c36393121a66a64c550b04a4a226684e996a1a,
  0xda4ec
        ]) (by decide +kernel))
        (br 75
         (chk 9 3 2 2 5 17 (p512 [
  0x2c721a829058b93935e468c8ada5ab32dc59d3c65a5a324a72d6025750753e1b4320ab190d415015a93215d4f1f1354a69e7fc8ca6901ab8b32dc998fa4d9aaf,
  0x26a78f880c3496be4ca96320b2f5bd57ae865cbd435ab5c86a2a13acb0a73e47db1a4e5e91b34b196691bfc868cb91a5b1d06b99b63398774c5267f8d759c7d3,
  0xab3cc9314aab99a335922351d4450224cf31af4348d428b232ab88b50a22c10ab919e6ab95759a754e196baa92a19cc30a2252d3ab319659a4ca1873598f64d9,
  0x32cb1916a2bcc969ae4355b52519ab996b31423feae93059c1d9a445af4317e8c94b65c58b2f792692d19e55d76aa534cf52c8cbbade25a732fcd7a1c756a33c,
  0x1365cd43a79fe2aeb309b458fa5994e8317e995091729ccf22e4eacc998f85fad51717e5aa2ef3262b396b34a1ac64352f45662668d1cbd4b7f8aaa5b433fe3a,
  0xcf4f4c5524515e648ae5113fd31
         ]) (by decide +kernel))
         (br 87
          (chk 9 4 3 2 5 18 (p512 [
  0x9ac63227a83d8d4b29743252b2907a5af6b32fe41d328294b94a6c80a8e27b478aaae46564f91a36529268ca426952a49d459b148695994a264a5053ab365ac1,
  0xe2368a61b1d5622a50cacaccab3292553d174dce466a3f2909cb3603458293d19a264954067a7531d3501141466a7b1531d0da39738b8c78fa9c4f5e655a6a8,
  0x32d8632d074da6646cd0b39ea4a44c99869f2495354a58e60d7129b0d3e44c84759986c75a88328e8aa02b35f8b90bf66c045a97e2fec70d79886a22bf30cada,
  0x6aeb19074cc3492915abc14a796a455255352955d1f8288ac94a7ca61b4b29652e5292a0abf12986cb6864145560a535ff5d20aa6ad4a6a6b4f29f290c729743,
  0x28a9152cd2d82d2c538f3b1a2a82afe2e20a96d8caa91726632535355aa0b571193266a9cd6c1ceae3e4a741a02a50e6b310e4d8a55bd2e3e1062dd5d6349447,
  0x5d6356d270d15305968b0aab4d3ccbba9e64cf66a233572fc324bf61abb4b2ae6497f4f1728cad4a78a52fcb5a5a5b0d8992d4f51508dab96a2cd4f1f3394a60,
  0xbe872329e92861d5c86d8e32134b49f3615e55ba596355cc3a9eb920e52ac41874ba2a9e5e6c62654af914baa8f352c367a27b87232b55743fd925c8abd54ea5,
  0xb323e0cb5759a0f4b64839a970751cbbacd0d9691d23b0d5156352d7e41e2b4320e4e4aebe50db78539a2c3c1d39a5844d5661adccb2932da3861a0286913a3d,
  0xd1d07a5cd42ce3e5fa0b291737c845a157e1ed562cc264c32d956f92b30d8fa2644461a4a8f96ef91ed072ae838f98face972d24a8f91159a0e21aab0e6b9c1c,
  0xa2dcc4362a59c656323259c7c888c32dcf37c8f628e0fd5cf311d674b2228097e2f25370ef92c6bf2ac5e6e655c7e3214a598ad5745fd35f28a8ab88
          ]) (by decide +kernel))
          (br 73
           (chk 8 4 2 2 4 13 (p512 [
  0x52cd571f29a79956869052ad5b5bf162a47b16a5597ea52cd3249692494a70ff40532baa953941c79a0a5344716d394cd5d49978b78f92ddcc6baae3e4c62719,
  0xcc9792f50d31c595d4ca85f210e7cd0ca18b75758c7ca8eab888b7ab6324ab26cbfb1d1d1322698d0e1b2d14a3d8ff29d571323e9ae6294f871927b2d87ccb50,
  0x10728e9789ba2d5c898ab1ed170d165285e655be4a1ac697c443e50da38cb5950d50ec6bf2c655d631f2599e6721ae988c383d8d152ce5f0515b3da0e1
           ]) (by decide +kernel))
           (br 142
            (chk 5 3 1 1 3 9 0x4c455e534321abf41523032e8f314453591a876316f83963a3aae1934351e232d (by decide +kernel))
            (br 136
             (chk 7 3 2 2 4 12 (p512 [
  0x39874558e469d055cd52989afc6b97594a0e2b5473255649468b425aab59e28ac5c9455e26a18a992a1ab53a90729654c9415552ad0e2b524aacb453a3458b2d,
  0xc344c609874916622d4755a52436ea2b443582685171358cffa5b245768a434a5ca49caad866bc8c5694268939a48ad4953514b55648a
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 18 (p512 [
  0xbd05c5c943355a4a94986a2c1ddfe5699a9893a09aa1292ad828712461ab515a3248d284bf2d5362a48d33cc13e5563e4ff55d0d59a64ea24450aa445c158b2d,
  0x5a9915211a4d508794a92556c14d14e94b35c8b33c9199267b0ca5aaf05514f99493112a10aa1255530d30498936f91f2aba0aad20e4c60a27565649827c94d5,
  0x2c2acc33ce1a235a2898b555c7b136d70a9aaa0aad25ed124a5f861a269941e966b8bf41d317c8c9828c368d9452e5ea18619fef956b3c9a30cad2848ca4b071,
  0x13a56d013e696c941464a8e41697310b36b9871955c7cba94519b23a396639a3e48e8612239a1c9b13a5bc8c4d531a3aac4c5571f50ec64bcf30e679c6543abb,
  0x733c7e298e689e1c2a99e33c8d6092f14f0e4e85ab049d898b733ce74b4d8f6434cd27461a0a66a8a4ea343ca26cf13b3104ed24d615cfe3d87d660ba9cd0cb7,
  0x8d654a61ac11672632f82a769625280b2519414a29fe8ca0b2fab891d1c91abb3151486a9743b1d2460aaa1824ecbe32515318285b4396e234730c3b1be51315,
  0x4619562c51660c14b9aaea1855d626796cc3458ff2df31609312cccf306730d1fe16d62434ea46505ab9e5322caa535d5762a84436868ca0a4148d20e7fc344,
  0x4564d0ca28c93fe96335455356791ade56e264d412e5f4b11763b9aae2af4b2fd23a191348d7350cadaaa8291930c9b97a0e89a8757c59571827d2b442aba56c,
  0x2ab632cc66afa4bef31941c62c4c4bec689a530d1
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 161
        (chk 9 4 2 2 5 16 (p512 [
  0x348ab1e96f38388aa3e3ceb6ab1ac2fdfa7adac2391541c9e8c7aa9e651a2f5b55d5c3cd6b29cac9eb4f55e528f8c7963293cc58bd507668538fef38ad2e26af,
  0x14a7a220c329e52cd8294f5260204bcf62eae987012dd0d7ad2e461fa31d5a68a8b1f28b239b901145ada9659b1ca29ea4584358e8e96aab336aeb193d2023db,
  0xfd25b054d6c64168a1ea60aaccb28acd2be4b915305576379892c14f52fc8a94a599417aa9efd03367a56ad4f52ae964f47ad04c913955d8dfaf38b8cb25b1d5,
  0x2475b5ac4e49ccf6228f9719691f6b89eb3c5ac7df218e66d3d1f2473925262a3ead7a8bf44488d7d2386d2ca08f50f98ba534b6692d2fd8f5751c4c4a59aab8,
  0x94921b2956d1f156bfb592d246aeb3c58a224b5ea5392d3d4cf2ce9e7cca47ec54948ae6796f1fa5826ca44e5ea8689cd062af31252ba928c1add055747ab923,
  0x78f8f94055b32c3e62e5dd5b7e90d638cd3d48ab0c7ad9cb0c5e7259d1714f1fccd8bbd48ba2b49196c78082d99696b34c76bd2e46a32468aa3e48c21c1d1fad,
  0x44948c5869f222b1d5154b88ae65153165dbe463349922a88a02ad345458fb1cc399aad88293a589aeae25e8bab53d4b4afa2f572c668a7afd0f24ea8296a8ac,
  0xaf23032e025399f0d24a949ea28ab53062a67d2c52ce62f9861ccb7c04b1558809cd4b33cf616a1bcdc5bd57294588b5062b0779823479acc346bb2c86cb48ac,
  0x1eac1adac65390135ccf0cbad99ecd0a7b9c565e2fcab97ecd83bcc968b3a78ab2cca97a9172ac80b2d4a33ca094eb353cb7b2d9a514cb4462a18232e2a96b35,
  0x1013f45656366c7c659ea
        ]) (by decide +kernel))
        (br 137
         (br 99
          (chk 9 3 2 2 5 18 (p512 [
  0x15f2888b57fd2cae94b7fb4e8222b4b19a3f6aa304f95394749b24282ff49696ada629a8cf94b4ca6a6a86a8229846d2df25bd578894b5bad53614da5bfe5b1f,
  0x4d23272a6b14a3a463cc9150afcaaa827a94f48d7ead7cca42aed35aca35591114ed32acf91557ca1a7fad4589a6679f3294947c9a731a5851a22ab0af3061a3,
  0x26cc550b068228f57182c90cfb5b4e722af5b52e5a4b51d41ca5b3ca59472957eb11e6a914ed37a853cbf34eab6b2465b8c128d862a4bf7a9a34b888f51eaa6b,
  0xd6c688fd444f95594b5bcf945a8c2bca555ade46c529624c55d49aadad4f64862b042ceaa91ac57e2aecd15622d6652a4669ac455e9e56936a92ae5288ade522,
  0x6adcb428d1551cb7a5ab7191117ea1a5bc8d36cf1a64e5350f569aab1d558ab2feb65ac3e4d35551155ce4c3cd69e4e4505a6ff222b714e55b3e962ad5b9687c,
  0x89f3472d653d5ebad0527150f553c56e46a7dbd561e67c99aacbd5153f5491a6a3c4413a66946831fed37a8b588cd5312aa79ab67acb69666c1f9159aa634b15,
  0x9f392965893a2ad4b68c8c4e94b5f5392764a2751956be452d5751e729889c97e98d2de691c35422324655f395053130ea4931476ae8b1e698a470d14ef94289,
  0x5f7ece42adea7e8ff60cd49c8ff86acaa4cc41a34753e729a8a72fa9c93b2558429c914594b4dab5f2494d355c5895669ce61a23b31232a08b34d69634d4b4d6,
  0xb33044469723059a234b868
          ]) (by decide +kernel))
          (br 81
           (chk 9 5 2 2 5 16 (p512 [
  0x9a5799d8a284b72ad192162b4b47c4962ab57c8b72fcab1e67f85c953415aa5acd1fed317e69c761a2c47cc5c771663b9f3390c57ca3e2d5626118a53aa62357,
  0x178b2ce035387f84dbf62e275173b90d3d49b53d2ca3af75b22eab8fb4c7fa3e3b94e3048ca74b166894a2acd34c669a634cde429ec94a2a2bda6456335b15a2,
  0x26c4195e67d2d7b3d94b31bfca3e9c3fa8e50947c3aad0e3d42bd114f49b7ea1ab13b94f30c6f45ca7a2e33d7d45eaaa38f52bcfd444cf4d9174b15f51e962d9,
  0xbf5423fd5e284af8af7eac5290a97f9163fcfda5b170e22257dac505254e6223e55f4b14b18afd3e6222c4f957cf457ca62e19e6189f45d2c51ccf4d8b616c06,
  0x2bf18254ad54e2ad2314291bf58a0ff5bad4ab58c34688b3589233e51632ea49533d27b41608b528e9caaa5acf47ccd53a18b5596c44679fa949f229a3ebe43f,
  0x3629e72d0c5305fa1325c983155789295aa0a62b58fbe445e6a9696b48d614e652555399ea3e555654e429d7e559629ccf49ea72c547dfaf51666b88d1fa5258,
  0x4f5411dc41b0e60a923fd2362a84a694d8bc7c45c953459e3fd2
           ]) (by decide +kernel))
           (br 105
            (br 143
             (chk 6 3 2 1 3 10 (p512 [
  0xe98d5c29cc3358f64d54b4a52dae894a2235d5c7fd2e835b0ea1dd3a6795b334336af4b4b5fa8a8679dc670cea77a95786a6ccd854a1b2945eae2534745e96ab,
  0x222599ec358fda6a2
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x8cf4a4cc459898bf5627c87e99c8e95b415a58b39a39390f57f9f28ba5a1fb1757cf69e0a7548a9528a929d3955bd51711613483a7437a9d864e556f94365357,
  0x1c1eb07a5d3c48d15a3a0e45706af55e1c7f94d0dec33fc7c8a7619ff399e8cd2b6229f2568a92b6a595fa2956f50f941cf52ae96af6283fed6ad8fd55c45195,
  0x28f9bc9ad74baf8c7867ce62a62e5253d2ece19f3d1fe91d2c3b8877fe4d7f69e9e33caf97d19e53a927acf515838773dd2c4592a9898a5086093a4394e4f7ad,
  0x5427aa6ed6555770cf3fef2b8887494439364e9627763cf633d293feee1fe83c462f93035b15394c68e67dae9615d26dea26d6b6b192d3afec5c8c9289ea6371,
  0xd53aa6221354e586928d655d1ca72c45988ba74ab7cca4b2c5448c439ac64aad8a4f5628ac1d5f4b05fa1cb311543887618eeaf1153d85899dfe8b8a68b098bf,
  0xcec95652930ac4525065693d43529648452d683a2cab30a9c8bace3db2a4a53d28eb33e459ccecfb5ce443ab616a810ce43a459e41c9cda4b34e8c5435623d50,
  0xa50d9687b0f76b0ad9e94294c5ca3c94284d6b51725094727d825255b41cad458833d522c50f61ec615592d3d496a858a94a742e67a9aa5227cb51a59f649550,
  0x421ec3ddacb5a722724f9ea64a3c941fe41cf535a3922569479cb144d59e51ca983a9c53a9eca8796554fb089d1aca733c6799ed7297a93d5249f2b44f5eac54,
  0xa707a916a7454cf33afe3dab75f0f58393eb392d8b8cf19e8bca55b1d9fe29d078ad3c8b8a78683ba0e9d1f44ea0eaddcc22b6b9ca6a98a924e53162bf4b5c35,
  0x59c
             ]) (by decide +kernel))
            )
            (chk 7 5 2 2 5 12 (p512 [
  0xd9695b6689b2ae2b1f0856197e558bf3362f4f0d7ab8ab2fd8a17e58bccb73fd2386a0e48cb52329492a8fa742e4f994a3ef52c46b89b2e4a15894f0d66a234b,
  0x3f43d652588ca88b5aafcb71f3397e8b527afd8adac238c54a57e27afd558f5434fdaa8ab1673d8cd6cbd95b9c94
            ]) (by decide +kernel))
           )
          )
         )
         (br 145
          (br 99
           (br 136
            (chk 5 3 1 1 3 8 0x56d1d494a507136528ab5be1a4e62b1d1fa5bd9b52eca345498a8a4d2e52c3156d7 (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xa0a51a2c99345362ac4050d3ccaece6b76314f4e5293fc66cc428d423bab2c382d2e92434d118268a6c4d9236f14959466bcd4782d2ca69fab7907a5aae5acf,
  0x75795b52d0d454a750a5b5920f45618b094280d3d815054528aa7d6cb090d4b549aca8b4b66896c354953daf292723fd0729a56c06962b6a5b0cb75592f28c8,
  0x65bfd47514ad9465853955b5c96a8eb0a6a9ca8aafa59011051469965bfd451671db795d4dd0d1339d272a5a83491ff738ab1456e0e324b0d2ca5aaca594b2ad,
  0xde66b9fea114134e9645996af04150db1d1d156b8246c7475bd158eaad46b115e3fcab8084bb2c7f8ff4c61a29a98d252d8ed741f29965aa482ce6c65255b0a3,
  0xe8e20b1915e45a6f0d0ff56ede62d4f56697698a882a1acb20a86d2d152021ec83a59014548ad6e3aa2abc5791d416d29155829d0b4b05eae9fecb15d65a9622,
  0xec154d9c9a641d5b139ae8f652b2cad87b69a5cee2dc1dc5799a572baafa0a33501435326f20ab7b18869fab48fda0a72cd14b31b7b2c86a0a5a59aa28d798d2,
  0x1669d2cab1577321a4150da5936af139a5b27495394b25f4f272979a62d4d135d961870135d3957c64a5d246591d0d151ce4fdb7cdd3b152965254b988b39b8a,
  0x5d1e4751846592e30a756a5bc5e692aad2d4e3fccd1fe66a9e333908ecdedea5a5e4dd2f0a548da42460254ab45799697a6f0d1694be025be6e3361aa13f8519,
  0x2bab9d6c3cd22c1dbc4bb4d4337107ad87f428c366abc22ee62555e2acf35344c5966ba3a57a7450a9cee47485136a751cd47fab21f5322b67fa84af619951dd,
  0x14f0d1a6b2c436922d8b51229935ca5658b559853abea1535874b2de416b616e79d8c5565e83d2e922fccd26c7b2ccab6594b58d071fe3d922aeb2d3b31156
            ]) (by decide +kernel))
           )
           (br 87
            (chk 9 5 3 2 5 18 (p512 [
  0x5e52a166ac43f4a28f50fd873e95f86b4c8b799ae7f8ff1fe45d6c8a9e74b34d664e57751cf341cf619a609a76310d31517b1c1c7b0cd809a28889160d2d86a7,
  0x366593a2d5023d886a724ca329b2e4fad322eaea9e9491729f298293d41e1a464977ad2c6ba2e9b9413cc7b52c7e8ca8cce68e6ad8329ea0917add8d4b8a8d33,
  0x15f06414a1a2c5c9ba0e4356a7fa2ea2d045a91525d72a2d3c7e8971ed053f5fe17b9ba7b014163a9969886acb4b2ac55bf58207c4d9464c90546506cb0a3bcd,
  0x953150f68a8c31eda72915a3e62a9966a743fcb27a8adbfcf5ae91d41cff5368251c8b916851e71d3fd7e3fd3d504f55b8aaa7aa0adcf5a795d4e42bbfc50d14,
  0x645d47a595b9c93d4e47b398a7a2e6b4dcae9435b4bc043d9e622f394dd42196a5c0532264c354c540feadded4b618c34cca5a62964d9e6c928450ce42070252,
  0x45058baa5a634c1f5a648b2cc11ec3ed2c599fa69a8cad982a5ade2ac517f2dc9b27aa7a6a9bb2c8eaae2a4f537196a926f1522f3962883946c314fa3c5c9e99,
  0x9b39a5c04558f92e50a09f371733dae9071414f60ec35fcb35495b4053d9c8734149113c80a5445dfe7a98628c95278e74b2822bab68ba5c8ea0aa0a2f3920e4,
  0x66a2ac396732cb1a8d879e861bd5599c8f553e5347698f517d86a2b610553d62ea7c1cb19a34d06b3074d3cda7350f54f6c2a6ca4a48c345da618cc32c6a4c5d,
  0x3f4455faab9b81aaca454852ca6b7ed6ccb9a95b1eafd28e65ab6cd9c94f32c9ea7259d3741d4fb1d6c2b93d558f661ca7b0e94a65375ec65c5c55ad4d783163,
  0x414a385709965cdec6a589f8bae4889054f59aad163a3c343599643505a5b5cad8c3576aa3254a2dd0729f4d7e95d29f5b608fd55858586cd
            ]) (by decide +kernel))
            (br 105
             (br 83
              (chk 8 5 3 3 4 16 (p512 [
  0x345c56cce79a7d1633c12ec68b2d91d2970714b839627f13d56a113d4e59e3d4515473d43507040bd4a56793e8ba58a5c1d5660cab0cf7a9494352f61d2d3711,
  0xe44e6bea39354e5fb0123aa3a96adcf54121a809f3294d95b09b30e0e4fcf4839e686ca552f5232839077aa9240529869154a4cf53c7eb0eb612ca5d3c35a3af,
  0x97ad8b9202b185ca5cd44053da58a35c95af32f69f4592f22cb62e4c30fe27a0b5d04d3ccfe27d2cb3a3a8cce4b3896a78c52ccc183a5d563f55d2450d27cc3a,
  0xa6a1b0151cbe8ea4c53d86ae42ab31bd84f52f5b8695580c7454a963997d82a02c3122609722f2a7a029983929868c12e6323cc30e0e8ea32670e6
              ]) (by decide +kernel))
              (br 75
               (chk 8 3 2 2 5 14 (p512 [
  0x51eaa4a5b4b1158ed7496c5c80b2d429915a869422e4ff16383a22354e464aba3fd533d15b1529a889fa9ca7a8ac758a222354e488cf488c556261d453d65341,
  0x586728d051fb2d4459f1705698b017f97213d80a5267d2c56e0e8ca0aab17761e024e54b60e0b5d7a8ad93180a524062b4f45d962c68eaba7fa2ec522ecf9691,
  0x1465a9315306bba6e414b93e4a97a92933e5a5dd5b59e222535b1ac3ba5e33b3d42105add8c9b65963101379926b0cec78eebfb3e9e8b202508c596a2253d876,
  0x2b4cb2e4a49eaadaac7c9561fd974155b6592fa4b
               ]) (by decide +kernel))
               (br 79
                (chk 7 4 2 2 4 14 (p512 [
  0xc5188bd1d9644716264f53e4435ea65b34445491eca3bd89965c5432ca14446e33aa46a292a1232f50fe30d8a58c443155db1b2e7232c3fbd46796a8bc453b37,
  0xe94f4b4f510ccf2d4968f57c9de0a0cf7a90150996678c96326c7ea02a18a8cf4147aa3b3d88d1c808fd1fac5968a5d1d964c52d18acb131a4a5a555093d88c5,
  0x1fa9
                ]) (by decide +kernel))
                (chk 9 7 4 4 5 19 (p512 [
  0x213c65d2c619cc2799e3fc5c3d997375f8a7ae452602c313c32e024a49e9b28e1874bcb83f89f4ba7c5cb299651c9e2c5290fe27b1673370d6434c558aa54677,
  0xae73098ae696265e6cf0cb559fe8e9ea67a529d13d989fe3cd9e94ac53609b4a73e30c9f073cc670f60ae8b23a9555b144da2e7fa7415b33d2983c35114dac55,
  0x5b3da0e33cc303e3f98661096304cf5c94f3089e61d2c8e95a79a02504aea9f477a9867319e3f8794dd417a98739558a49eb0732c45e8e9ba3339107634f5558,
  0x8ce83d8d9610766a727f13c9c9171530721b2fbd94f2d6b6a16783f22acb282ae95d0ce83d9480d25437b5f91d2528bce441ca3bdab64da2ecf2fe2337172569,
  0x3a5b3f0f470aba6931314fd4f5293e65a41ca327a8393da3abeb98894765c5c4e901ae9569c88096b7b1329794f86a0f65101519364ebd5421574f59c869e67f,
  0x322a1fc405313fb2c4f4b4de2628a82e8b26d86bf17e7a92a5091100d463d56630ca7a6cb383b3c79aaec653c4c60a8a880c57169b0deb322ac327a30dea58cc,
  0xee3788a99c4f4d98f51b0d7e22b3d080c651133b0c444fe5153d40496cc4ce4c60eb51628ca7b41a58f31312ca5a7a9e69b22ac30c33cd365729ea0c1c96996b,
  0xcd2fca5a92a18093d202a2afcab58ad417e559fd8a79b034120a8894f94a7aa90ab8891d809861ec6f22ac333a0e06f45b0cab26d9e404445eaa2d748ca23412,
  0x16333cfe9b2022e577559662847a916ab2cd9f4b0cfbd956c384bef6adb3d9ac30cd61911559669e967184
                ]) (by decide +kernel))
               )
              )
             )
             (chk 9 5 3 3 5 18 (p512 [
  0xe87f6692e6bb2c7ecb56a4bc156b19e98af545429d865587aa9d6651d6ea112e25dfacb28f2d1164be923c98296ad61a3e49e89ed55397a8c527d395cbf622a3,
  0x42cd0c31fab935c978ca92c18a94f4546796256cb133dfa8ac148aa62f914233d153060a7a9f3191498a94f9ebfd520ff7e99a14f05a4a8477262b3a2e19c774,
  0x7eafc59996971fa80a849895d45d4f8087ed3d4794c1452602a3a7a65c647994f45e0a3d4cb8c8a2d75411971750ac59a40450ac6cb117339ae4b949405293f5,
  0xa63015aacc4198aaf8bed75699aa82aa897ac7654c5418c87fa9f3d19f059685bd177aa64c54152d51ca7ca5422034f4e4ff09198d1ca7a5c80a9f67658f9304,
  0x494a029d66b2c4556e659aeab14279a2229cb63cd4f35e2a10da0a2eb132c9d0cb50c5483a9d9a2e49b14296996cd1636698288c555219a4d9af150cb4bd3d66,
  0x3052d33c66e3c59d9e5b19a539594b57e549eccbace3fd068b1924d898d3d6a07fb1c0
             ]) (by decide +kernel))
            )
           )
          )
          (br 121
           (br 165
            (chk 9 4 2 2 5 18 (p512 [
  0xf9a634e2ea74bc1c4e59a9a907698cd34ca71a75513d2b5a660a327da293534ec619a65d1566335ae4048a9a66493d2ad3a22b5b41cff457c894c04cb4b5eaaf,
  0x9298ae4f5559050cf465161ea8353c055b08b52c5445acc33c7a8ad80cbd3556c9737638f5116659454f56a3d4b5639a7011fe65d6a515638bc545cd493d58e5,
  0x8520a3065280d2459905325731928cbf602699474659e20af51ead79482b9318cae6a18aa2d4f2f1fe2d4b13587f19c275429690119d961f9ad0e3d8f545d4e2,
  0x1ae5f91514ac765a92454a534542ff24a869a24a6821fea3c159a46486a5ca37ebd5623fcd358c4350198d5c8099e21b8b639a634e52f518eb1946232c73053a,
  0x6988f582c6498a0a7c90b1532d9e2cca5147b9d150d565159483ba2cd711566983013f46babe35d97631a221cd765901a4cc42c256c151566d1425d9a69996b9,
  0x14e98745c564835198e45a84cb18e6994242866a84c32157e28cc734d5a7f23240596534bf508cb9285098c7956a762a494599694e50620d1c568bc8cb597e9a,
  0x552f1731c8c8b560a620fe8b529575998332c7eb443f98e609fab54b9471fc929a2c71ea509170f535e0cb2a44ea3fbf54618ec33451712e9894a66bfc829969,
  0x450bf465ea4c90620da6514f562529a4c04698d6a716a699fa7aac4524ff50c55463049d2c4ff0abacccb2760258b349e901a2ac6d316669a9c7f9495089d65c,
  0x5cd2d1865ab4cc3cd4972924f51558949306021f2cb4b68a149809f2a3a852db19
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 18 (p512 [
  0x766d55454e44e6027cb0ca3a1a5163b5d1fb41b1d6da605ad563aa0abe4a5975b06fb59ea22eca2b2f524e8a2ae924d50156d9e22d5b156ad93ac394c1d8f37,
  0x45d827ca0f011fecfc39015049eab29a92e54c1eae5047a99eacd5d1794dac0769ca6ab5a7b1d595fe9497328b79838ff4e65e47c4f4973f5fea2ac68241ca91,
  0x6bad494a2b4130eae3447aca4b12cd1513229a66c15192333980d8d96c7141ad9415848293a80a6e3e7f8fd47c6792e27ca6658a4a3a9b2a4cb25e0e4762e45c,
  0x28ea529b28e94b2ca3c56ba3fcc119630ccdb1c5449ca425efeb497232d9ab1a0d6da72f119a386795d07b294796a8223a7335c7aa0a6b9925fd741bd265fb44,
  0xa8b09b0dd0e3f95d4ba3e1fcb147e8ecb0b4bf52da38a3a9cb5ab894a9cb51866696b474d45c98221d865ace53667d57658a3bd4bf29aa3d8c25e3e4e54d86a6,
  0xb8974548a8ee4ba835b69982ab57c7c106b6458a5504a0861c15829693b5b668a2d951f29aa2ce49294d8c905a29eb471738ad041d8a0a8e7cc54cf50a5a51de,
  0xb64a54ab11668a89665917ad8ff3d57b56cadb5ccbab95b6990632c65dac659ae43515b19a75b4ba6ca08972baa0a1ad328315ab9ec32dae5c9ea2d4f51eac3a,
  0x33c7fa3867d1d6a4b9150eb054354e28e94a0a86d547aa1b2dae92d434f516294905464ff4b9598adee835b6994720cd313e419a6335053f52e4162a9d2c69ea,
  0xafca2aad5f5b1a62ced39c969988b595ed355e2a29a8cce4fd3d5636309b1ee32828679863052d86a029b6695645c55a0b7b30ccb20a1fa66a6f327f92d65d1c,
  0x1f27fabcbf89cd34fda4ae7872727c89ca8a98c059a8a9157e9197ad5ca2a2a0ee58a2a53
            ]) (by decide +kernel))
           )
           (br 143
            (chk 9 5 2 2 5 18 (p512 [
  0xd68f5755bd465d9332d36494b5136a3678b9245565f4be9923dd7d861eca314753536b5575fe5654d24a618c132d3e489930597826aaa496f7051528ccbdeb31,
  0x65ff2f080b04a561886cbd11ae8c53fe8233cff4143f50d27582549664150d3fca94dcbf0a4046098e378c71dd46c31361828351d86a725e88c972657d050889,
  0xfd4b5114345099e4bbfd4626e63932ff6589d19cc518acb82d8c4a54a45475465fa45ccf465150cfaabf4a1564b1b2d9a584b95268a26c28536b520b4113665a,
  0x272a3618ad5388bd34c364867d1e0a5289cd155d53499186abc1453c36b3291864e5490fe4bae44d8c228d865ab3cb9b05fe4e6b22b29cde55dadc447f971334,
  0xce464a930550462a923054d0f627d46c32d5fa8681edfa65d1e6e454b93250d5167a51c8bd345c87b58bf50d9c94d4e4afaaeb141682ff0a399f813f65b5915e,
  0x5c4a6
            ]) (by decide +kernel))
            (br 151
             (chk 7 4 2 1 3 13 (p512 [
  0x68a8a14444393656887339833fbd68ecf1422b50db0a6232d314e8a330c4bd6d1513e50b2d8a314c955457706142fd57541a3dad62ff1f25862265c5c7ea9329,
  0x32d111ea508d6658f532eb6c519688c54828a493248b05ea1eb595a4b914eadb18ad53eb
             ]) (by decide +kernel))
             (chk 9 6 3 3 6 18 (p512 [
  0x355b159a8cf16557a73152b62b43f28d9f112029e8f92e6233522a808c525af940421956af0c57ca03712233551c5d0d619393e501149404cfb5b3451b0e5337,
  0x1679012d5477fc1c514ff80c5c45dfe7ac4488a024447bbb8b92be9e446c653d117acf41ff4f45e0e3262292b147c9073f483abe0288911133174f8ff173113,
  0x172c2244ad83ae42bf1ab9915314a1438a14f96158c5168e9eac42be0e51996c5c1947d58ad11c56ad77b2d7396793d21ab133d6aff3d6221eb11ac901041d55,
  0x2cb5d7f826d9b0102068acd62603494543fcff7319a7ca2acb0cb5cd2d7fa8a0c5a2ae6af15da2b2d2d7cd1c12d8a5ce0228a8aabcc7b2f069699f718b85260f,
  0x4f91492bccf9ea6b6b4559a33d3d324a5454f9618af4b4292a1ab8f965843be55f01535154468b2916b2d4fe454fd3d55522a2e6b2c54cf0835095e6780ed6b5,
  0xa2b43f5241fd8525a2892a93391fb35508754e45ae73491013fcae839469b105a3aad5e4f549272b08a92c67aa4d149cd3d97151f22bccb80a5aa4a2a55ca54d,
  0x54204e92f079e8da92a7301579251452d60e599827ecf622b11258884668b6757563968fd20e5694a2b4c57fc467aa78a3ce6021fe5cce692cf0b90fe7ab098,
  0x96d3c80a7a7cd15495c93d3fd4f4049ea9586c50c141d494f6024f49a89726d5e41e93014168a0cdb9a9301b1a9c8285fc1c83a6a82d1480d3d962945c8979cc,
  0x26ccb5795628582172658a395d5f455992f3928aa794d306b95098653c972cd5f3507958c977ca021f27ecf5010af444fd9eac6a4a026b7f851d1c9e9ac9ea6a,
  0x1472ad4d25c35b2c55e0ea692e1f34565d543993627596b30a1
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 150
      (br 148
       (br 126
        (chk 8 3 2 1 3 15 (p512 [
  0xba5897bee861eb3951c7a986a79934b91ae424c4998e44bed4224c8f33c8ba6f6f5ca8664c742fe2ecaa82a793230c4531c649424c98e9d9192632d5741e86af,
  0xa82665ef347c8fa0ec348cf563aa448d0a4f4c5436966394f9c8a133d0d3151f7991f16e9aab28ca3f4b6b8f37aa8cb794f9c87719251e8b171ae45939a7a8af,
  0x26296a541d92295f220ac9918a188b0c4649325e8fb5d451e6f5508a0bcd23648d723e61a8532c712f5092a47d4963879a559e53c869f6c76bb04464f3ac9197,
  0x1232ad191
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 18 (p512 [
  0x527b072ee82a1a45d0daa8c56486289d549735513ac99e8bb99f1715babcbd239cc4c556464bcb917254d5454972ad7d897a46a95c44bd4baaaaf17cad1622d3,
  0xd4158a3053ac9898f53e4ad292525f256a0aa6d1c50482a1ac1669eaf30c344e0a7cce461a9a9ca2e25486a0e4ad0505628c14eb26460a92250e0934b9bbed0,
  0x4f29a82d148aa0a4354748ae24bd0d568a7cdd1741672b912f1d7d9951434f5045051267c351508b48c1482a5e7daaac10a14ec6431d8697a2e8282da8491123,
  0xd3d64c351d45507a08a3585573e44f597a3d1482882d6d4d61a3267a2f1f18656972315ea1e68fc3592a388abceb218705a2cbe96464455829c8c15054d7ca0b,
  0x34d49ab033941626b8a8e4bd1321689dbdaec7b68b0b156dacb0485aae50c4ddf74f565865955918635eaf6d60c442de9ac1e6ea3a5e23ef65251d465154c84b,
  0xda6e44eae48d5782a8c5754245a0a2958630d359ca8e48d053ed376bb1c1aef350cab30e1a82a6e8390d4e62611682de58aafa7852c4d0b105a1a6ea3abc9792,
  0xcb0c899375ba5ea3c743cd49a7857c4d0b29e8b850c3672a3d2d728cb34638a331d6e106b74d4a51aea096e9c8f34d99ea315fa5aba4d93261abe1a272fb1ae4,
  0x5bb4444d234890b1a35725f4f48df252cfb43632d707f569052474f7c93743632a
        ]) (by decide +kernel))
       )
       (br 133
        (chk 9 4 2 2 6 19 (p512 [
  0xfcfec112555e8e9bb1c9e9fe3a97e35cff638b95c59b4b7c889d5d4b18ef96895752d370e25cb04cd1863ac3632284d11fe55a1cbf2c62d5257fab261b0622af,
  0xc7a1898a956acda588ecdd233fc9ba634b19aab9e656a3aaead431dfe5ca3a604a566a6546139a5b362e9727a628ff284ab24ac58685c9427f8712e6c666c9b2,
  0x3164a2fd1d5655ac788a8c3fe9235d42b885a9f6d720b31608d729b2f4acfb8c97b50d578889bbecb357448d36ff2a73125e98bcccb94a8c923ac953989fec70,
  0x3ed230ad28519c0bfcd133449a8e91a26988c5609f3051fe508a3cc4f93fd824c6322455b0d6389cb14752728309b7fd5c6894b186a9d1e6260d5752d39a186d,
  0x435da3498286bc65137f88c9a34754e6228f314bcbf3fe234b28e21a5ca32f97fa2641482d4d599886745de64bcff4345bc4eae4c519294f944c82a327cd5d9a,
  0x2898a99aed13e457693471a3138284894aca99eacb0561226d197d5c187593fd31438a55f975a98499f2bfb7937abc441b4ab5c5497c860986b899af9aca263e,
  0xc8c1829313e5a34712f30c61cc51da3a9b3719a4de0b5310579ace61866a0b81346e6436460f386b04cd346863e523ad8cd24705a9905105a3cc4bf4766f6f1f,
  0x1fe82cbd2b2b24654a1feaecbc6b232cd0d6bf7
        ]) (by decide +kernel))
        (br 87
         (chk 8 3 1 1 4 18 (p512 [
  0x4d23a49f283b1da213aa1434409424953b1707f50cdc50cada61ad43672c134cd15c84999b2b3fd0d8c851a0b234ad5720e8e89bce4a97fb4c6b98695b062315,
  0x98c524c7a927414142852b7ea1b1969c7c11650bccab30e1a41517628ea52d3917ec73345098e2d4409528fae2ad6691761bccc09e666a74931832b7c87f0934,
  0xa094544c76928ff44d231ff4555d525ccf464a7244d2ba0d6e22d31422c250d8d2b8c919648c71ec973e519689132269eac69198f392e4c162852c4cf92ccf34,
  0x79d1c4ad86a7888c8d07a0a9244c56e2711226d1abcf44455b59a564ad2e4ac89b1e47391078990e0ed7351e2e9291722e92cf491d6e7241d052fc8ecac61956,
  0xa0c8d434ac95aee79d5c91b1c2a65644454b1e46
         ]) (by decide +kernel))
         (br 138
          (br 136
           (chk 8 3 1 1 4 17 (p512 [
  0xf95b1c30cfe8b97e629062e5314b8c39182d66eff45c4968e9ea964c66efb48da629e6bc8c4c5537dcdd8e48cd758e864c42e662d30d13160a5fb1e56c11a357,
  0xb5652311e838c332cc50bf5aa84368b2b998cac91a5e5fc744e54fa588ed3cd791a5e7fa0e09bd9d4b7ddbcff4bd07a1861d2d3735c68937619af0541c3ed56b,
  0x15d32665d4c2a67b370b8a8cb55282a54a569733d1525cb166e13ea92e6c254c7daa4b941e634
           ]) (by decide +kernel))
           (chk 9 4 2 2 4 20 (p512 [
  0xb15afb44e321231ac9351a5ed70918e986474d76285bc4e827c97d51cfe35cfb9889135d27056892312662aa489a4661a6433ef24398b310bd3166268b0656c7,
  0x7ea794a48daf252e6a788792816af35fca39a98a6796f134dca5a8e678899fcc5adcbe1a35e0b391e6a384da0e692a4bd29ec582cc5821827c8f34e99e9ba3f4,
  0x412fc5099a5fd25253f8ad2862fe4aa14e87fc94cd0ff35e4a8299b230ffc0ae7438f8a3bed4f9b89191e79d058134ca38936bc965e50d3747c7f9af0d11ecb9,
  0x9532cccb3cd419892b8cb36965b486b34b9102204c1868e21070d4f44e5f645a7dfe5cbe4829174dd46958675c8db312623ed471969a5c619fe1230d668ab5f9,
  0x7262ff54c98ace0a2c31786bec95aac48c79294834bdae5f92b9892f59bcc35c8bbecb78693d1e70d0913c8ff478a4a7b233ecf33fd045fb04a088f6ba56b97c,
  0x7d6644d7e44d8b051539ca3e89a96126b595a1ab9988a7ab6586972f47c9b8b93fc9d12597a8d824aee2f98cb4c0d7416b63d956c1798d71fe35e72506865351,
  0xff50850d3c51dfe4ec954b171fe3cc389ff0da094292cbc929025089cdb4a5102cd29a92b0e9737282a6ae417f255099a645732b7c91744c833cc5a9460ff174,
  0xfb18a284d70d64fa24c5868bf4f5f2436324148798bce96c10b944e7a5c58a2e45d3347fa2e605e68722e97cde1a23ccd0cd33c716085ea7a38b368212351a96,
  0xc5cd7ad9732aca1cc4d11ae98c36264f45f97268be50d15d345ae204ff43931284bd5b8b735d2386c4c9b8f923f41595fe2dc92a9b37a3830e7268d8d7753e2e,
  0x1431e6b8be5190f32922d8513fd04817c94244e334b11f2ac5fa96f63e47c
           ]) (by decide +kernel))
          )
          (br 105
           (br 158
            (chk 9 3 2 2 4 16 (p512 [
  0x32e422d54fb8ba5e798a90c6cbc5c55e631195be4183470a35562371a58608ff9c9e62d6e34b9b94f55d1197a620a3b8d2d4f898a5a62c122eb9182a5c363f19,
  0x26abac72f1fe7e897aa5f73728e61855a457204548c1d0d548a95687ecc5139cc8c6295760952113676f34b186a9839317dcad9f110ff41d0d2e6222e24ad9cb,
  0x9baae2e24448b2491a26a9a0844e0e7faa64a2cc89d6df644c488a5a2d7252c5d253ed821135495a913f498a26a522ea0ae65620e2e53920ea91ff478bd2c4e6,
  0x9eb1f64cc48297244ca929486ae58a4988554d2b49445d4a5592b2315ba5c4c2daa41577b52c89b149386c7d934127243592294ad1235194ab90b3a5a46a9226,
  0xe8e2277b435578b8799325995f564994ac14f58f95d2bb1321aa56289916391a269120e8f98b2b0c353e0a89bf440c35722e452aa49d44c850956092259eae79,
  0x21aa922ea7a0444e471f25e45c7ad7cb91ea89b160a8f88ba5e44efa813261ac125611254c1e46167bcd8
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 20 (p512 [
  0x4ebb5b10d508c31874721aa14494551c4168f074355241c61abb47515175c882a6cad9cc8c5fa0aae8aba8e7da0f4b98a3a24b5f45e2614b82cc5139ccad9f11,
  0x97b0e9737177b3a6e978bbd2c7dcbeaaabce48bac615b193ec4e9674558c839fe3fd4665cad5fcdc4d68b2f186929f731a5d1c25ca5cbd317d883abf4b898a5c,
  0xf64bc5fbf505918a0a2f31476562474b4dd3923a2f3612b66e4be26fb12f2fe467d8abcbcab48e274127251cc3a0caeb63ec4f977aaabe97ac74b55c1f6ff1f6,
  0xc93cabd63f1914f3fe963ee4a0fb2e4f560c665e2a43354ba3c655b958465ff554959758d39296a4b2f2b256a9bec5cbf62ef914530e6e9292598856cdd17495,
  0xf4725f6516a8eae5fa1f6b2aaf2f45e1a285173eccf2244483ba75425ca8c61a2e528895c8c350a54285463ee5e9329652dfe679270d334ab92fa5a5625e44d2,
  0xac33d6e26c5649230953d4b94aebe8b90689c150d1325597b6793a52c9aaf4ab3cc79b3e1a7dc7c86917435724bd231eb1f89b15833911d8997b0f5979fe3ee2,
  0xb8de63a53cc9c7e56fd1930d5ccc42b7793162648c95a275b594a7a2ec524e0a86891a1a79a2e45dfa234f5226a5a2f415865e8927448d2f15d91d6e0a86a3e2,
  0x3cd123cd2659c1422647aa4b38291386b159241d1744c91a8e8bcac42c74b089752499958c99863b1f12348a26608ab95b1461a2e62b2462a0e8984999e44e92,
  0x9b891d9e268b92316a4b8c37a84fa2759928a3226a9146994a8cd2748359c147f8fb20d2bbcc5e3e20a4168e4354b234951f45c8fbfc82a3f13628558ab24495,
  0x954ad1d12f33c4c8b9ea8ed1c1dcc731626226a5c5d5b31c79a2e971fe89b149386c7c25663acf5f28e959e7073fc79c3646
            ]) (by decide +kernel))
           )
           (chk 9 4 2 1 4 16 (p512 [
  0x1bce8e4443069e4741beb74f67c4cff2324c468c4e0a9a9fe7cc7c9a847d3645c4ef6a5cbcad8c3136d10c3a3c459e344838f8679864eb44c59c89d7cc8d8ea3,
  0x3134467a2d5b9c9317cc8c47d2eb39af432b6bbbec678ea8c9f2f326219a47419e931262890a5619aec513188a1a19e62d4d67658c533ca0c5d572322e97a1a9,
  0x190bec46269ba3248e5f65679314e42e45cad6622844897b172b72368c4c44e929cd0c58c9f4e62efb25f198f888a331735cafa3e2fc8562adc8b2f219f11aa9,
  0x4c982cac62a2627444d3ac1226629c89d22632fb8fb1c5ba224c5114e498a229c99e2645e6e1fcf3978f30ce4645cb3d548bb5cf3222b0ce4f94dc91cbc4bde7,
  0x6126a590a45c4d0748da35b06bbee2286a5e47647470abaacb7ad8d788ce58a3fc50b24ad956a5b4451c61b44f998868c4e732327291996609f3431862754931,
  0x92d5435984c6a697ae5f71f11d23a52e9ed130626838d13cd554349941d37b2852c768e23a89d6c8b50d4b978a39a29544c1569b2968f1116d689ff3991895a4,
  0xe6cb3ecd71f659b04599234acd7549f73d131465f67fa2e26c39aacf391b3c9ca62246b535d176593
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 138
       (br 87
        (br 149
         (br 137
          (chk 7 4 2 2 5 11 (p512 [
  0xf2d86bb046b99a63a4cb11aeaf97e4da9d1631e5bc16731905b6696a0ba46d5cbd1874a68ec714ea3b3431d4f4f82a0f4b20a63b26a78a39f2c328eabc3a0ed3,
  0x51c9f17f93252688a75f98e5b2c2a48ad314c24684fd24bf29eb75ca2c628fd27df33d0832af1e5bce44197e4d8bfc98ab3cc82b1cc5942b
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0x4575b286bc7de47cb14cb24665c79414f97990165d2c7c849a6a91957012d69ad94cbbc8bfad6f932d8b63a7862d1ca3c8c931594f6c28085aa8586f94464ad3,
  0xc48ba6a53646a11fa9926e596d6bf996f927b1105390f013e6ee83d648ba0a4168a4b8c57ca225aeb3391fa9b8cd7ca0b19b19015d4f91192ade67d2027c8c9e,
  0x5c9f22a56953a2ea9c14a3a2e9bafc80cf68a0c5a3d84619e645c47d868f011015c9524052958c149aa8f0716dae8c3af8ab32e3e83d66965353d5145a97262a,
  0xcab828c37cb06962d55b1356b9430b142c3126404cb669235894d5257efd1f211ac3809362ad6242d4ec1b1c64a3929446f2628a4a9a9bc0529ae92933f013e4,
  0xb24d16c364c9aa8b53668d714f79aa6cb2d668a9f0b588a2bcca299a45b0d7e23f053e416b0550b0c51542688b553d62584a3a46acda602c719aa297229cb126,
  0x535d4f2de7230d5f9b8b716ea3ca559183391325246694269b4c0482c4696c71829c9965158e3cc42d4763d16e6346a610b639fa559cc9ba2d8642c932164e86,
  0x8dae080d2e8a66bcc91c2d7ec113d5b9114e596a990649aae54d4b58cc309d508db01668c31876352d83372162c4c12de52ac8a12660240454a534961a222034,
  0x61d8c16aa1618b1659695668f4b149a78c3b1c8e02296b194b34123a2c154b558732168b06b80d8d4b16e53901a5c8c3f602b56185ad5d53cb51174b82a46f35,
  0x32c34692a3c742dccb6897279d1424d7e4b9974f0a1315f29ca223e51165d8c619394f56e2fd4f2310b5c939516aea5ae228ecb30c
          ]) (by decide +kernel))
         )
         (br 148
          (chk 8 3 2 2 4 15 (p512 [
  0x72732312389d1c5259b4316f37828c12730b88d2c92956619fa568cd4954529de64967248c9c95b4b139509fa88d162e8ea0e15d05050d1df2c328e8eaae26d3,
  0xb59a14151e465fc4d191428cac4919235c98617e5caad230bfa3a6a91bcd3935e26c11423a94e0c14c9424dafe26466b253d1358b361a564c14e4cd13985abeb,
  0x31cfd30d5665d055fa18668b115a6bb369e638cd2e63b0b9b8fd3ce2f571412dd56a3a322ce5ba8f131e6bf91a169b9494642f647131ae5ea734f60919505492,
  0xab29e53d170543433492ace86d1d396594f50539adc8d070adc351191d0d0b29e8ecdc0bb190b697539b5c14adc345ae0a5f85bdae82416734f898bd334fd32c
          ]) (by decide +kernel))
          (br 133
           (chk 7 4 2 2 4 12 (p512 [
  0xd2b36131d39918d79286bcd5531ae35d62c12726b90d588c128c6bac4c32759b4b166498ada2b1e6f19147a593928e629ae9cd8d3791a6a2fd4b2869bc8d8f11,
  0x325fa6eab9573d929378bbe452d37929234dd5a6689b143233149ea47371255c537a5c349bc1582157232d43fe469bb1da339186a7868cf54b7c8a5b1e261af0,
  0x35c66a6aa2a9663a6e1af4b1
           ]) (by decide +kernel))
           (br 137
            (chk 7 5 2 2 4 15 (p512 [
  0xae722fcab102529ae7f60be64b4b04d95735638cda5859d4ea3d2d3d829fb1905c9d49fa394e26cbf13a53aa49c93e99929410ae6394f392b453c944fcd632d3,
  0x2a3a156d73cd1d82d5c3ccff17b4735cd597ac50ad646729ea75f2585056882f486a9268ad4c5246ab9cbe505082956f94e482ad5833d8f8a38fe3a89b22cb52,
  0x136ab2b68b9cc8c2ade6b59fe9e863aad0d9
            ]) (by decide +kernel))
            (br 161
             (chk 7 3 2 1 4 14 (p512 [
  0x4ea33358f010cb31e02a2a22acce45643cd3d3d809a2d791a0e9b8f314f5660288c8d3792863a2e68c0435e0288a8ab31aea2aac4e5fe6b9394959a9eb2e3f4b,
  0x4444760288ac6444cd82c7c9ea0a5259a5fc5c8f95b2ad1f80a0a83bcca293934545445962c301346b723272668599415659a1
             ]) (by decide +kernel))
             (br 145
              (br 85
               (chk 7 4 2 1 4 13 (p512 [
  0xda38b907d88a329c8c750ac48ca760b4517e9ea224f60a16f4b0f2d35c8c728eb1a8ccb61d3c5b9014dd4f698a0a6e9ec051115d2dcbf7e92e79d8eb71d14ad7,
  0x284cb2fcc70b732dfa3f4a34f8add253d56434e7afd9c852e2e4bbe51947de623e9b91134e7af
               ]) (by decide +kernel))
               (chk 9 4 3 2 6 19 (p512 [
  0x6d85192c4a4c0460c4465a3e80901a68f94053251623415290528482b1c9ca9ecb68851c04d73e4b93342fe03890c131d5935e033907fe3e034d29a65b466b4b,
  0x2c24b3d506d25a8acbcd82796b85f64a888659fd19293014468279a783fab67fd244dc951f17d465f34107b2a4f9889628c84f9e6b330d8266cf68a64465a3e6,
  0x1965a9370125da6638a73cd83390fe488972dc423ccaa47cb751917534c13ccd347d05fe31c232cd1e51154ec347165a3aa73957eb220ca0a7a7b141a3a2e9eb,
  0xd8c33ace8b9194466e51eb69f698c18b366a1a80a3a474a9a8dff6f2dd8e9b24aa49018fab661d259e9491398096e86d6e823e4972d2a4a327cb345b88f619e6,
  0x420d629f3cc53e024653e2e56e92b359628a33b2c32ccf3725ca794f4754e29d5f4b836952cba3bcc54e2eff232809627fa0a1623d99c9765e1c59e8e51d67ad,
  0xf9468b85095d868b0a4a2347619014de823f6f25e5e7390fda69755653d61adec75b0b160850be5015f8a3117808fe869fa8c982f327d665b89cab25ca3ab127,
  0xfc4059a9aa8a9b95934e7251b2c8096661a2d8e4dcb345ca38ce8ba6e284b547afec317f7ca229f0ae798fd444d1a084fe0e6e23ef34b8f96bb2c2cd32a68c64,
  0x6155d4968ea9a3f453fedec718627b055356e798809728c963414dd35668b526e8d13e9745da6474a0a0279a6b6f63d3c4cace19b1d4e5679b94e29cb13349ba,
  0x1d20b3713761567a3aa6b70e2414998c9869293a22cc32de02cd02d8f6f327d17a388bbe5195366e2fccd3cd1711ea9202b1929054053245c994bb4c8ca0a51c,
  0x186a0d15
               ]) (by decide +kernel))
              )
              (chk 8 6 3 3 4 16 (p512 [
  0x1808c4d1ca2be450672cd9295f8e860cf53519b4115665c142931959e7a9ad8c32cabab9353fd598cabf5b166659562ad19ad85ae7a9ac66c64655b69d1e3ef3,
  0x2e1ecc751962ff065c5e02cd566722e4a94367a2c4a95151982c7c3e539524b109f2b6229caa62e4463e146a7c5d8666c945595b2962e69e53e8ad31425397ec,
  0x16b808c3adbfc30947146a13c8a4d16d64e4aead2cb26c508f25c9074066f458899b1729228eb527c6180a1a2da88afb171452d6024e9
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 75
         (br 133
          (chk 8 3 2 2 4 13 (p512 [
  0xea847da963ed4b59a47110753cd437c90558a229345b1c979727994a2d7397f9391724a71ebd66937464b93cc82aeab19378cb36ae26cf3638a1444b93ccf2a3,
  0xcd4317b0598a8a2cc75245fe1226b94289316221f68cb5cf32b47d8fa35cf341d4248d8a2855a8ec142d55b114e8b12fd0516282d5c6b8d7335e650d2b39a468,
  0x4348dfe435733917a26329204794d9569128a9897a215312f65e8bbcc448b14c5665c84b1f27d2e5ae0ce9b488f94c5e64c507264459195fc3542cd10e2098a3,
  0x12310ea4ad57b55c3f96a41acca487c9427f292b56b9
          ]) (by decide +kernel))
          (br 149
           (chk 9 4 2 2 5 16 (p512 [
  0x46f6aba6c918e9191f653c047d99632cfb9ca2d9ac725e22ccd232464c1b6bf4fb3e5e62ba5abccfba194f30646246a79f649c64d11e6c1444285e655a2d8ed7,
  0x2888a4c0511c393147d1129ea4deebafd1694dd7245ccb23d0750d142853161dfa3f54558ca63ad31014652979a22488cb202d360d3644434c9d58ded570d34,
  0xd146d32d16b91fa22d0745c466583317d178fa6c3cc9f7ea84499e683a2e3ed175e849c16ca1e6fb45e3e2651765b36624050509380a238708f80a237b1495d6,
  0x2b69e23c9bbed1713e7d0f329f5b7ea843e932cb1faa70829e701a291729dfb1f1f6b5901b18b0cbcf3c38cb4be6e9366888982fd20a3f6221b4b18f92f3cc80,
  0xe8319b435b88bd0d7efb1822fcb5564fb6682fd425eb04cd98bcc91a2e304923692958871304b17993745e0220b014663e568b2a9249bf46d126cb31e4999701,
  0x14f3f4baa6258d232475b22f1f66b2c41820e2f77a1858e3ea7a2
           ]) (by decide +kernel))
           (br 145
            (chk 9 4 2 2 5 16 (p512 [
  0x8b95385c9175b2accb4cc053969c74378f6535374bd3a31c478f2258f6bd08f4a4b653a844042b59f5a4de79a096a63b2c808c1a08799f4f253e52b32ae96d7,
  0x811f47b50b3445cae379354dcc15063eff4d88cd14ff252ad44456d428fa2265a7d4ad3156345112d92f4e4d1bd8a52234932d164dc348bd53ccb47d7231c7d5,
  0x1f3d853962f32c74f559111fcc526a9e91656d3c809723d8b92a4de4588ca7c7ba79018b8a1949054cb35961fa7cbccad53c205723e88b45c7d65880c5ca78f8,
  0x7fb1c598ff4787fd04b3c5e720e3494656765de60ce9919a3e94ef31452fa9e7f9beb62e47d0f37e98e31e92a144516142ff53c4ca8aa7d2ca79fe8b15b51683,
  0xb48a6d9630e538b332ec6a7c045197765c6479ca542cd2baa0a2e67bfc4c867937014a542a78a7bed3a3cd8341458a0a21a748b07bad91fcddeca48b65e8f74b,
  0x26cb19f279b04445667e95b4f22e5396a564a0c04b3a2e5ad8d7a45cb333de6a7822f41526034f0891fcde3d8891fc7
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 17 (p512 [
  0xf8b35e95b65cbe862d54116550a2c52b2c7fa1b732728c94e3fcd3a0931aed6c7c8c15fd0d8e3fc30519b18bd56c45c6531a5cbd5718e2cd415a97e82d0e0ef3,
  0x59af460a14b62327fa62a1459312625df0acd35d5d2d5974b97825ecdb1d2c988a2c052f4a6968fb4c4bd29a5b2cad894a5f453fe96bf8b880a53453fc7ca0a5,
  0x3919a4666258d7b9cd9da620a306b69b1313fe82538f92635d32c9ca322627fdecf9c093147d06c6d31fe698d734c912e57a183572f50a33c6ba0cb30cdcb946,
  0x280a859a40418d4266866a37f89b27a9cbfca5272cd1832f8fb4c47c8fc05a62032f4d5292759acba58a7946cdabc5c26e323d99e558832660a4159a505492f3,
  0x711ae76b3395353d6f658631acb3a72b593e43cdd46066d8d46b720cb0a6e2e6b5ce5412b59a9eacc66cd4a2ca45253d9ca022e697a93392b69e4f4b927d0125,
  0xca6219afb9b880a7a9cbed9e558fb5047dc45055186f27d9613741979393ec9b2ad4f1fa5b4c4bd0169c1cb59314a57a08e6e8f94f19b314d47ea224752953d3,
  0xc64fc14b123a65cf4a2cd6a69c87b28c9ec453927a51c7d310f6b39535ad9a47e7acf07d8ea6243a7e6e2024fcc4a79352c31198bfcab15a265ab9ccbc0dcfd9,
  0x6233cbdd4cb314a6bb048b6389ccc43fd531077b2da75872c69c98e54c4dc04b34e44dd8e62183314e4ff5c87ca3c56a72b75049ea72ff66d2e3efb2329a8b7a,
  0x1327e96b4b26ec70fd0c1829ff534d529336
            ]) (by decide +kernel))
           )
          )
         )
         (br 105
          (br 149
           (br 143
            (chk 7 3 2 2 4 12 (p512 [
  0xd405190633ac14b15c93d2c4a2df475475366b4fd0537e91f0129630dfa80cc43f64697a6a7dce59a2628891146582fd52a9c9ca321934db04812a51d82962c7,
  0x12f2ac60a9688882cc501474ce9f1368b8c4bed5b45ef61f6c599d17a588095b1d30c27d6297a86bb4728e82a7aa593d4be8a27af
            ]) (by decide +kernel))
            (br 152
             (chk 8 4 2 2 5 15 (p512 [
  0xd83a2e26aa723a33ef70753d1711eaba48a74bc97a9288c1ecb630c399e8e638b93e82768e9328eab5a94b4beba2929cac6ada9e31c49a3d6b054c9115ee2ecb,
  0x2d72284a945cafa2e9b14e8bae6731122683a8e56d474068a284126bd82a237d12fa2db428b4708f4a4ce9382942cd2235dc3d9467e5ea9b0e156b53f52f5386,
  0xbea4ab612fa3a92c3c392f15f41ef27d91e9ba5867a968ed7c44aa69ecbeba16a871c4c12c42fd42589521a45344bec5ac1d4a292bda7b5f11e7e912046675ad,
  0xa794a8ea12962660a2655952d368e89b4757e33e28f7144da54b4e59b012a42851d26e0260ac4a385fda63aa58c59496b2a7471f6b5a72a2ded4b82ae447a
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 20 (p512 [
  0x8c1eb233c4054e33c809fa29a9efe9b893b5d247c96b4bc97cdef27dd944bd26cba78c32c4cd19a4e91e30af45645f9e461339491ba84cb2929b8b99ec463b63,
  0xa56b22f010bf4bd42c122f0746572246b9c05194d52f2b697a2e67a0e9aaf4cb24c40849cde326093c48d4e65937498a71429327e1d9a2d43351f7719b2f28a8,
  0x5f956c718762e0a629f28714731ec231d828f41d7a61cb9b0f4711e4bc672d70ea728e47a5e61cb5d3d2f8c8c8cbe72fd41d431320a9bad64160e9788b94b692,
  0x2e5056592f4146798eb1948b4d652f4f6222f462ac428b8f5ca92a1264c78d6538dc4cb1c5ca929ec4453ca77e9492f4c758ca70f1d2d614ef9af95da3a0e1fa,
  0x52f4cb18a4dccbbda4cce21d1729f3f8f25280a0a979012c529b48b4c06ba0a4a9dfab0bcd2f4dccba5d95734f17a2c42e4cdb4af4526d226d62a1338b1638cd,
  0x7c87bdb0e40451d3e8b99e9b0cebfa483e68f87b2af41624fa48f31365393e67c3a4c4a50150b2d9a584c1079b357552ec231582fd13262c14b114e3e4baa968,
  0x235f12566c1c88a0a97b1e975916961d174dcce414c114d5903e6391731d7a284c142bccacdae9252479afd2f0875097a4165e9bd2eca46451de68bc044393e2,
  0xd62328f2caa4a22cf28a88e2c61abac512550a0a5a6224fa388099769285494460e2d7054bd8e3e4619e691a0a414f294af466b2d112e68893c66a232f125a4a,
  0x284b194b34236d2549022049332d378ca7212662b2e02608c146461902a72525917397be47cc0542202a1202c558ae4609624de321c57130497986a17ca94aea,
  0x3eaf42f5234a68ec8a5ea10f95097a812970127a82a5e932329297e5e596196b5c0519508f94144f14227e1d374bd26
             ]) (by decide +kernel))
            )
           )
           (br 155
            (chk 9 3 2 2 5 20 (p512 [
  0xf2320220363a495233d72948a499e26cad47c05396694919e47aa4a49632f533019e94115d6058ba488f17a9b27a8b5c85fe0ccd509615353d4cc04cb4e6471d,
  0x9ed6ef6316df392b68a2731f44452583264fe278994456fada3d932ac4c956cb2829295b1f29cb2c6b7f85ed6d866711655c5ec65bc8b97255b2d5b09f65d8e9,
  0x5244cb2d1f4f953167bec4672ff0d4c468e1871f9ccbd2998d2c59ca9a82a4da6f656c3e6b67f33c47d32a4a7c9e8cfb3e1e724644f8c59ea5ef90f92e4c33fc,
  0xc9fccf88ab43cc05360fa4d987114650d1465890b014fbfc9c9630fb47bfe029796586b363e27c558fb4fa6c27254a1d61225f65fb0c80ae48c8b92234947e02,
  0x65e2d3110a3c4573a2a9f2511668549a294719273290c186a8f2f619172cb63117594b8c0622c34bc9ea324c94d5f5114bc6b6199e0f66723ccf519111873902,
  0x258c50a22c4c0569525726685dd3d4da926596b0fd50a1acb26a21c9f13cd7e1e8eada6d6aa7bfe325364a4e6521f288bfc3fe2266a3292d8c669794450d7fce,
  0x4a8fa6e2e9a9f2cd10d3fe6294d3c204b128e3e5e8a32f62e2c65a53958bfcc388a52ad1f2b19532d2444c3637f99a152ff54e3e47e6b3d20e1125f93e635a62,
  0x11f0be97b61b1936ff2d65af0eb19495a525c1911495015c44049f5ae2f632c75b98ac42e450a3e898088730c9ca
            ]) (by decide +kernel))
            (br 142
             (chk 7 4 2 1 4 13 (p512 [
  0xe9965ccc4b7a62f380c5c2cc5e9fa4c8ab2651f5bcaf4126a8297e58b1c4d9562ae6a4467aa780c8c8fa232f17e51e3e5ea0f131f63360a17efb0bd89c157329,
  0x13d202cd146a120213d629e95c9aa22c720a4153d4795f24d46a73cc65a3e5254f4f45
             ]) (by decide +kernel))
             (br 148
              (chk 7 2 1 1 4 13 (p512 [
  0xe5974b97bcc6199a8b8ab45ee24bc5cb26b8986bd24e0a2e2c388ab41474d4bd8bdcccba78a5c34ad2e5651066054563a8ebd898f99182f5431314f89c364b39,
  0xc85e93b1345c50d3c51542fd618bd17ab91956d24d49669d41faa132e9e5259a30cfd296a094157692a11f6cb0b1a4a4b458ba6283973132cb0fd3e69e988cd2,
  0x2854933d4f18b05187173f52f41c91a0a53d1348ca2c15115
              ]) (by decide +kernel))
              (br 145
               (chk 9 3 2 2 6 17 (p512 [
  0x25428b24a619ec379e63daac349f2cb113929fa3fe02204c182a6d8f3913d8b84db3cab539fa7c87c94eada0a9f152ad057b193a26cab539394bd8e82d658711,
  0x42969b1e4ab8baf4b196b1fa484ca04bd2ce52696ad8c329eb22969b22dff011362925ed1d868b8a37fbe54224a24b6333b34a2c5d9618625e8995c9924a80d,
  0xa340480a5ec32947ec4d8e3e4a544c80c7ca591629b4b8095679a854f411620c32d5596694e814d44dbfe02608c345c5cab26184dbfe2e89a64c55e8f9304b14,
  0xa587f5be9e2de7fb19633cc32e96b7d3ca4d4df213cf30e279a3d17172509e67f31462965524cb1aa7c58c8f9e4b1a3d9a58d870108c9357a8b8b128596fda38,
  0xca4d3cb31e6182795e8cd2fd96f98b87cd1cf34054e20a869e6c18fcf479a0256d018f90156cab292f35086054658c04c3515136394957c6594ba4d3e2f350fe,
  0x26461ec71f132bd18ecb4943fe4af92264954f514c35e866d259619acb2b8bbd2
               ]) (by decide +kernel))
               (br 137
                (chk 7 3 2 2 4 15 (p512 [
  0xf1419290a97be4a08a197a3e75c3d1c28231a5ed1cff0bda3d9542a4be64a594c152e6226d1935b65063a0c3fab77b4daf65e29e3e293314d5051d50d5cce4ad,
  0x5ec953147c27e627c93d928a48cd5260b31496de2332
                ]) (by decide +kernel))
                (br 151
                 (chk 8 5 2 2 5 13 (p512 [
  0x15624ec6451dff1119a56ccd8ca2ea7ce47993e4e50788cc5963f5934945c986752328698288ce418f05186aebf68e4462e19a5c986fd53a6c26d8e8bb2e3f4b,
  0x5d8cadb1e9294f41c9b11e52946685fb651e651f1e3fd36bd8ca6220cb0a8292c1cada4a98d8e2263cf93fcb917a56d8f7fc6531446723cd251e641e0a334b54,
  0xcea624c60e8be057a4c525b29054663e23298a84f945941262b39f28399c7c9fc98a0a8f8fe7c87c9feee47ece83a6eb621d4753c504a143be4a79695ca8b316,
  0x9e9659f1fc98d74549f23e4ff3913163a723fb2c0f8fe51c
                 ]) (by decide +kernel))
                 (chk 9 5 2 2 6 17 (p512 [
  0xee620a340bec28d457dcc5194d6024c60b6379853a32fb5bc588cd297413384920a9f5398f312221e4cda59e652c9f28c66d04ce3cc93136b13354e63ce6b71f,
  0x22444a391eff566724467b411460b182a6d3e3d8fd7f8a51accd2b8ff30c4d9ff010c38896339638a32c441a030553cc6961469ea0b455d49e9820a1669628cb,
  0xbeb0c569890eab9a3bfc8294f1922eaf87b106ad32c2b8ce63a6c519964d8c31ee8e9f1868f7f8c30a332d7d57e0317668808ad4062345146a3bfd7230eb3392,
  0x435e731051c4505a2827a577f86b67e0c4b222c3146a745ec62926394ea3c14b0a2ecd28e58d866691751e633d0b192a7a0fe63b2c8f4f6f74114f35a98ad152,
  0xf30d73a5c46733509b504874f443a7cce6585ea0a9e8a76b2de30c8727ec6a313da9adebdb2e8e19acad269e3355f5853d27a66a93532df4f9c8c0d8d7b32d4f,
  0x3c085f94b5054749302bd618a5d04bf1febd31ea0a1aa15c9634f45155f336afad37158dfe5c9711476d9ed2e2219b4b021d24bda58b9d3d722f57561c0415af,
  0xb1f2a59e626cc33e99abd0b7d1d697fb2c4f433d4df627aa5c454f14fa5a858654d7966d044f5f2a7aa6608c58bda0c059a52ca5af58739145a48a5d24f2a396,
  0x61e8f6b28dfef
                 ]) (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
          (br 99
           (br 69
            (br 136
             (chk 7 2 1 1 4 12 (p512 [
  0xe91a9d1367f90efb518872ac44ad5623fd1d5fc2c9ba3aa1c1cb9aaea585a8d18290e492027e8bd872b1224dd46978bad053926cbfb78cd8670514247a8d8723,
  0x1ae53d61a5956fb0cf5a84da34509369d1377cab50e2628
             ]) (by decide +kernel))
             (br 73
              (chk 7 5 3 3 5 12 (p512 [
  0x36894f589933ccb10a56196255bf461c063230dab9b929464f31a3054059616a4cb4434626b106b508cd58932344b11a2a29026116f397e8c380c6461cdeaf2b,
  0x88d12fef6314a798651d46d10d116e52b182853de65f9af7b56e331317589adf434dc8990d6ba725150d9b899244a3a6ed11078c9a2a115752626b182c2c44cc,
  0x1adf25
              ]) (by decide +kernel))
              (br 149
               (chk 8 4 2 2 4 14 (p512 [
  0x4508f3588a52fc87142689ac2863268a9f0e292a2a72a1cc853932d12c44e8b12aa3aa11a2345427d828f32af1d80a142c501a582b60229562f350d23a3ab6cb,
  0x2d0efd09d6654b2c4d253d734c5578c913149abdaca7c8e5221cc54c8ab30418307b890357576b21a258ca5014648cd668a3146b07e55a9c6094e55b3cb19cc1,
  0x8725e58aae8f5ac6654f66a8a3ee62a52af1d232669f629562295862e6f330e46247132fd56163191e7490ae80932a4d
               ]) (by decide +kernel))
               (chk 9 4 3 2 5 19 (p512 [
  0x61e74730a9ad3c9bb78a0a6b012b7390fd294ae404ff4b7fa3a06adff01ad9ae35a8e5ccc58d62be0de62465abfc9b234ff4b16a31d5e5e2464eadd2f9ba0ecb,
  0x1950a1c50912588a17e92f41d318099929c8f3493aa579898a85432964147ea1b4798a8655e5f134dca48a4a6f197c86d82c2dae29491a0eabc063a8520a7993,
  0x57089344a3aae509f4a78985d28d373940458a022df1341e9251eaeff418fd1750d1f651aacf92ae4bce61ecfaff25e11937a84b535946c314f4662622661a63,
  0x85a6e404d10fd89a6e91e1e931d07d509f691962285497c84da8465828a4c8e024e4c140480a8f232df291a2869364e61680d5cea44cc30c389936a125297937,
  0x61a4e53109189a62c5252988a29982c2c42e325a92f82882cbd433455a2872f80c1c35d82629323354f91a0e3e4c152c9961c4e66260a47497dcdc89894c4e0a,
  0x993661901464adc4ef7732266888e33c51a5d26732314ba1a3294a466289cd24c5664d652d2351ca397ec1288f32b53244cc33347d94666a248c9fe7cab447a4,
  0x46caa482e9627d2445894aa4bfccd7987dd3c9b2e6a4a9ec3141536327ca92ff8090149466d1d2f50c6698656d477e9f2ba982570cd2b8d167a8b5f26455ab63,
  0x8c97f2f4d5fa2c4814bc99132a4bfca5a5297a1cc3828c3296264c298c149abf5562445fca52f1317d96a26d0648b04b186c4c414f944cc27e913334829f2ad2,
  0x106539628296a3fcd64d44d499c7d3ecaa194fb9d2c409324894a113196194d26441932a37f8571e67f3152f4383cd125ad049895b
               ]) (by decide +kernel))
              )
             )
            )
            (br 145
             (chk 9 4 2 2 5 17 (p512 [
  0xe4c1a5c145099e7fa7230cff475a2fd19a5f833474cd2fc414cd2ae3e5094b59826a67d8bf20d47014d8a12ac8095b050bda5cbc9b8b14ad2fbd96a5fc76229d,
  0x7e3fc2f4c27ebed426584197d4f52cd755a8e0228c812ac28d868e9fefd1424796b1f0f950a028fa148eb2da21ecb0aeaa5a5f471469799b3918150922549823,
  0x3ccb3ccce453df2c57e87f9874b0ff9c93953cffa59374bef70524aa79f6564998e9817fac42f54e2c519478a7378bd2054950b34418fb32d9a8eafc18abd379,
  0xa486f514b515a334add14ff9ca8456aa6321c5824e58a1474b0e262a3ea4d1c97bcca596f52e8e52c7d245e655a842845d54291448a156ce5f2106c31f4ff012,
  0xe7b1a228cb1808bd82ce5fe35cfd19c914ad391465fc046bc445f92f44d7a5183da0cb52ae3e5be22a711e52d2b899fe3fd0544e72cf08f4be268297e7f4db04,
  0x4cd750af433c7f5098a6ba34619ae30cd75a8d79bc352215661d2c6b8d744e96a2c7d6f0ab8997ea118a7ec454a089264b6a71e6809437da8cb32970b17e35e3,
  0x1295ce46ba2635d13447134b1fa54d294d586a0dbeb24ac97a0ac3257130acc0513415876fa78f35ed394ac88a0a174a3a395b95b0e8a404538fe80a8453c894,
  0x822971f1f6a0c6480ac35b9cdbc4ae9253672292a147e961f47cd246ba7268c7c4bde64bd2b1a3393e93961dec51cbd94a72285868fdbe2644d73624bf113b9b,
  0x46537412027fa2635d61526ba3f48fa8f591f280bfe8228e5eabe42d9549618a12f58f07da0a56cba78a188d2c23a61c05619a879bfd4730d1d080bf6e688d3e,
  0x2b6b3abeaca533913959602a4d344ad2f626b2a4d1cb395329347
             ]) (by decide +kernel))
             (br 149
              (chk 9 4 2 2 6 16 (p512 [
  0xed5d4989b04a59f61974b528ab3ec80d2c2f19b55e0a4bd0519733d0652a9253b047ddd6974f157274ad8289d3045b91f054be9759618933ed376b9573ee3b11,
  0xf450a58cd665e3ec16e24d5e0a7d91916f0547d49a5b0c17e43bf5428fa966211ac33ec2324ea84d161c15ae2534b4e4419ae478a74d97b5b979584a286abd7,
  0x52ac5fa294b53ed191f71d09b3cd6a29ec38c9579bcbc245866589b2d86f2069616ef70580a74ab907a29199c9051faf30acc660b7b438fd404bd19f5750c79a,
  0x249b89f46696f3912923cfab12a4a49068f996ad152998c8fb44cc3156498b230b311f5061f4937983ec14bf9495797a849917e4e5314de5e9aa96d11e68e8bf,
  0x95a589494e54b539311a34d54d497e99580811aa480a14aba4ccba7c64334d1a3a9e4c55f2631f53e96fb1012f4cb285e685afc53cfa7d96e2f599185850cba5,
  0x43a9ac31270b262cb0c34c997011423459685ac430ccb80ce4345524c
              ]) (by decide +kernel))
              (br 155
               (chk 7 3 2 2 4 12 (p512 [
  0xed3652a9e2fd6b114a5058e94716d7b52e03ab28a3a8b162cc56b899314a2c14b12caa5a8a6b98b2f9c94f22294cc4d713951cd7988d1316530559c6bac5f6c1,
  0xd7334c09f294c151d1868ec444047a52996294d7588b330c47e3ccb828f966becbd997070c35bd7b7dc7c7dada7e996529053ed9a5ec82c2d2f47dae50c3
               ]) (by decide +kernel))
               (chk 9 6 3 3 5 19 (p512 [
  0x3445963e51141c7ca74a38d7159bda6b47ab8852f69617ad786c6429a85aba625e8aea8452e62bd535822335752d4d4e860cc68b0519a8c8871a347a5afe172f,
  0xfd214acca450a9582405053fc46453225865f946bd186576aeb2a153a5741fd425eb0421d9561aba9d1fea28ff5150b730b3add0cb74b79830d2c5fa9646c154,
  0x8ead4276729aa3aab23a35d8305898274ff44696b5a1c7c2329d23e306e623260b3c9347d07392fd1d252ad882b06725fa3b574d88e9febf0f9576ae5e8619ae,
  0x9234b1055e5364cc04aec74b99112cd1d23a99518ff588a69f30166ce5354e89d0ff5349d2d75b171b699aa6d1e729abe4a586199e53be42cc997ca767298a6a,
  0x526a7fd2557142bfa58b3d24a5ab6949294297b57a0c4c5fa5280c1d834316e33d6623a7fe4d739ca6a044a8cb1a58c8a8d0580cc43e4fa46a2258ce5820ff41,
  0x52531d1394669735a796f53d19051d3e5226a4de1d2513655d3e329d49c4c4e5695191e28cfd8985fca4fd1a294a225fc2c80c1e962fca32726bd2d572fa26ab,
  0x3a1f739608850ba9d3049cadc37ab25bd5d4782848a249b173a3beca3afe1b29a59474e4a394551f0f0514a508fb415599c90510e8ec110d3fe828ca8e52d3b2,
  0x2dc4daf5499c8a14ebe46b9469c8c118341565e61426bc645b4f34e5823ceeb575260a1ff4186cc45a97e6894d52633350915089aa8e5ea854917a66c64a3afd,
  0x2630b13160aae0a414832acfd15651a4abd2144d56a44a72c18c8fd0abc3abb052725a9314968220c89526321f3414157a415193e50ac1262306828edd6ae28e,
  0x17b4b4351d2eac88bda58c13444e9836f52e0a4e54b86cc4266967d888d2e628ecd47c8c2d2565b58f9c589bb98f9b4894dccab4c54620ca3
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 171
            (chk 8 3 2 2 4 17 (p512 [
  0xc8b96b8b95b8c1434f92f57f750f93060a9d898416ea8fc5d964c52f2fc4eaf4baa4c60be63247e6e227610ea435639c8a756c647cad426582a795a8ecde16cd,
  0x154f9b90525297c4cff1fea7cdd7b0b26e8297a7fac6a3855d04bf2628fc14a0c3627431299ba8f111ae4a4f99789b17b1724cff5f88ba3e675a85c4bd98c147,
  0x97171a22b6a78c897d1d7e558c34a5310a5cf52f6bc7cbd06520d425ea9eb72ac3aa62bf829312fc629625e87b539af4186c4d37089bce322e4c3828ff44e1a4,
  0xc32a55d3e50d136598c353af435ca70d767a0d363d9571f17e7c8ff2f6
            ]) (by decide +kernel))
            (br 143
             (chk 8 5 3 3 4 13 (p512 [
  0x9668f233c872f4b70feb897b4150c3e4b79ea4ad108735cb733df3390a94498a4ccc44166243672ff60851d32babe4829437c9a2314d128e999cb0482b353b13,
  0x9f4710eb35388b9ff1119af9172618c37ea7cb1a721ff634e4c3608891f33966a444dad63d90598d1d6efb1fe1fccd6b8b1cdd3d45d751ae7cb3597431a27c8f,
  0x4559a9c3f89f1ed662724d32d9a68b5c7f89eb0d453fd823e50566a748b917619395989b28e57e2ec3609fe3269ea6eff1194e982c30879ca8ab36681558c888,
  0xb193ecd1eccf1864e68a3fca2acd752aec71712566862dbd8655adc7e917609
             ]) (by decide +kernel))
             (chk 9 5 2 2 4 21 (p512 [
  0xacf5439194f4942dabecc52561967372925269ea2894a92c32fc4da9eb35cc8ca498a2929bb0ca5314b94893d3a85e99e9b2ccbf41c2c51d2f2d4bf85bfd8311,
  0xbd9acb0ea4193e6ba025391345c50c8cb71a2f9b79171455e9fe65c8d434c4a7cbc97932b985cd3cff5ea62a4bcec68522e4dc187179ad8d757da5e53c30e8ab,
  0xcd5a8bf1f74f3fc669fa1fd0e5fc4d4322f2f4dee6bd129253758b96f58d75a18c345d4f3fe463fc9aa871710146682928bad05492df3951e2e1fdaf230fe91c,
  0x5318cbf48cb344c9f2ac99a3f57e598a7967232fcfda4c053a4641f51e43a6ca787fa3a6a79c4c57c824cbfc26626618cea4cc48990dac9fe28f1398bf47ca32,
  0x5a3c8d433ed134dc80a861ed665596353de64c6267de3c98a329ca529bd242c4cf2fede3387b344fe4a537a49e5fa46448b448cc144c5f6918b71a3318984d56,
  0x3addfe3fd4f17ef33ed0b0b11fe1a4660a2cc8bbecf380b043e4c6269374bd23809371e6b2dac63b785097e4d18cfe4051922efb3cd1f6366829f014e54e58d4,
  0x48b929828a1d0602cda4c8c8ba8e9b8d129ede344fe1f455a1cb78996716ef9404a2c5c85cde921f49121c29d0591d6545b291746547217371e67ca0acf1365,
  0x3fe1b4960c2c61a4aaea82304d12fc9cc1441c34afca501538b9434ff1478c97248a9e86bf56e41441b04b9105ae334aca2666a9d3219d1735c7f1e70d272a1c,
  0x1fee625f013e529494405299aa4b498bbcc6ba724e61a4952916b673fd05436e61e661dad0d4959a7e8bf1fad74e6631315953c9ca0c79b1ab688b906b32fcb7,
  0x66cd5251a292a53492524c529a4cdc20c3f5529ac6525338fe2e525
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
       (br 156
        (br 149
         (chk 8 5 3 3 5 18 (p512 [
  0x120a9b89769ac6c50f9515a6918f66b8d7b1a9d0157cf47a9ae668c31871129647d578ba0b4514f4f6994d4dd051578ba2282a9ed3579451af1156d0548d8f29,
  0x4cc74065e1a71182869ad35752cc789b144e84ec7d966b87c9ea55d2325cf9cca6f112631f15753a3f17131ab9493d68a526c313699232649312e44da647ec6b,
  0x4c57261ad69612a47f168c879a248bd5c8ba5cae4184ba2f233ce96d318698a5e79b1d9a45cb1a872322e91ac79f57c048b90144488bd4c3699016388f9868bb,
  0x9871145e5e0de4f9565756c649329d12f8ca22a7a58b90b99899b1944562d30f346562b0abc48d862641352bd362e88a46b92233130c88986919112c4f598b1c,
  0xcb274b1963162cd91a5e2da97cc622c723215b58e9b3117a7a
         ]) (by decide +kernel))
         (br 148
          (chk 8 3 1 1 4 15 (p512 [
  0x1504628afddcc32be7b1718657c15a6334c563c8cb294f7daae3151f11786a228fd2d5329efb0c98bc75a63cd571ead34e888b4d862b6a7a3e88d2d6b54d8f2f,
  0x7b73111a59f6618c357e3ea7d151d6984f49ea6b4fa5a3ad3abc5c8fabcb4ab647cf3a598e45d8731df7431ea4f48f936f55642ad3697c383bb0ca7145ae97b1,
  0x1af114740b3dcd72d3475f6ab851b0c59e9a448cf888c3afb4e971f17279a9e2f4798a157d72619
          ]) (by decide +kernel))
          (br 145
           (br 87
            (chk 7 4 2 1 5 13 (p512 [
  0xab2c465623faae3e2845199b5944602c71ea8091f4dcc9aca0a18653c467a5642c557114f6b6415662027cd1c7c8aa89c5caca274129da634445c4d014158ec5,
  0x23594f5ea2dcc36693759c0427ac322eb64da9c325424c9191f45cb344ab0d1780917264648f7470995ccf44ea54acc05621f29b53b4c5a9136887f96e9b2c45,
  0x1552233d564445190bf3d2db472334165ac48f855adccb186346
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x1a763e119bda621ee1d6334c4daf4548f2459a6156d1619631167851b4d2f0fb286c6cd30e6689b285a6c31864ba741429b98c445e8bd2c56e61c66023458ac7,
  0x228bc051d0bd7aa3a51e26c5a0b4c5ccc966a22334ff2241f6b78ca22558ff58d8ca71192c56a53986d316e44513226ab4d868ad4a77f847b445ed8441993196,
  0xc3075619ec893e4808f55e566889f2a72ba0f5051ea89accf953d9d3729652d13146c3a2ac7171129b8898b8ee53a84416ba8b90545f1697628cd09915dea15e,
  0xc45aea6a19e671ec3ce2f4b2276fc595c7f8cd3fe2e17cffaed7c4656b1d11f192ff8ba3a9726a327168e98b47622576caafa9c12b195763ec0aca2e60299588,
  0x240517af880a631f6694b4665e19cc5b24f98995c898c322e8ca6ab93263e991562ad664b94b2ae02a12b6a39364459f1d538cb26c98a6e7715659c5ca6b3245,
  0xcad415d5fa3b0c3fc5e021863a575170aec7e62cf0975192a8ca2f014c91923cc326ac92644c5867ac049733d3a2031f2b71115bc28ab7a8afc06fa4072f8b1f,
  0xbacc3d51629c53936b31eaabb197b59cb51f28b4e8c5a0adc13a22c9d369069bc39fe971725991158519284ae0c78b1425595d6a2631957c33c459e14651d9a8,
  0x2ec512a58c3d3cc8b53901226558f48b8bb3c61ab27a9fe22f473fd674581b986af9313bd1ec62b645b0cf53fd3acb11944d112e6f2a088fc4ccd19a80d8c9d8,
  0x53c7c209564ca2f0114e82a
            ]) (by decide +kernel))
           )
           (br 161
            (chk 6 4 2 1 3 14 (p512 [
  0xa35dd472b263855a96c764861d14ff58cc70c788d64af1f2cd0b5a5cf596196b379c7c638af4b93728d9e13764c7ccf5bd671d18e2969ea0a9d55e2731
            ]) (by decide +kernel))
            (br 87
             (chk 6 3 1 1 2 10 0x1673513d8c8a1404f92aec625c66ab2c929b19ad8f9a3c7c2c4d1a3a6a32a21af62acd32ceb6c98fc4d37 (by decide +kernel))
             (chk 9 5 2 2 4 19 (p512 [
  0xf7d94534c69d3c86d1e6a16298d1ccf1664bc5c98986244b6acca72dc4396ea330f0efb2a6889193cd9e62a1a06f264965aa6cff30e3e14d44537458bb4e5f4b,
  0x2ce2e88a624f99e63262ab5a8a3de48989b51b271753901123112ce7f9ed86d38f90d54d37097678accc43fd6e8e34ebe28ca6a8a89825d35a6b333ca6a5e2f1,
  0xa622e35c6bc5d4663867ad54f14db7a8e3343f67c5da7199b8b333c9d1874ea8c1734509f5992e7fa85711021fac69a25489972cda6d9e614cf558ff4c49f33c,
  0x6f69b1a71f14733e328997d2c51d44d16f39791d0679af118ebee6ec708729d870953168ebd4eafa50a9233cc56158e0b929e22a4b3c55e8e4454d9eac49eb15,
  0x198cdea6d3061a631133535a38f90d37d8d355dbc88aae688ab56cfb98a6ab115b3e59251df71f0adb3e3b4f14144482cc4f947e8e1f69ec58982c5a74733c59,
  0xfa2eb9ac63fd174067b1923f312b31d2328e90d476af2f13697ac20cfb1c7d9aa784dc463a30aa4c450d98bee6e088cf5471ea1a4f48ea234745ef72f23a8891,
  0xbd7cb142cc9b226265ed5b1f6ada3eb325d922caa3ded5b23eb32228faaecf29e7fa5e321164dc4453969aeae42e53653eb6f316bc3bee62b1978679335b28e8,
  0x4712e48d942befb1865e9671950861df71132f315c8899e68925d931f0ae7a917798b5ab71367a3e445f73d17a56c614cafb0cf89a3f315c888acc9764843a2c,
  0xea8c9775ae6252561574b091152717314d6de4c5192251fabc4cb9a264066a22688dcd6b4056367c5cc3a2ef9a3867c04a399e8bc7531a79193ed131497d9e7,
  0x4c51267a264d56756429ef2aec4cb3d7d19232fbad96327b1922230ccdb39114c67afb
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 148
         (br 87
          (chk 7 4 2 2 4 14 (p512 [
  0x2c316280b4cc131d9a17acd5fc64304a18ca3f0523a142cd574a3a9e8be1da7419595f53c5c91450922c31727aa9c414cba38d39591162b1e4620f0548e8745,
  0x9119e91958a6e4dcb0ad3050d3b4a0b758e91d464cb6b991415374d69f2b11765b0e32d5b53d07a08c35a50782a6f4328e69ad2a091730e3e638a118b1d1522,
  0x5cc5745d6956c82a2f474d5411498
          ]) (by decide +kernel))
          (br 81
           (chk 8 5 2 2 5 15 (p512 [
  0xcb0c34d4ba3bed4303cae4c3186b594afb50cf5a5c5c619672f80830c56cf94898349a5c5d2f097bb8cda3a5f1f7986998648d6d1753d2f23e9798ef350e3b45,
  0x1422cd3ac99a8bbd4a151e5ef320a335062bb1141461b2e9630c88a45a62b73134c48b0c2e60a8ca9e3e2971154e5e30c48972fb08a23e8cd2d867d972d38b8a,
  0xc45cf28f8c347c8fb1e6250eb232c69bd49ea769e1195a6f22290163b0cbad0447d5343586aed668f231422953527414f493ed834f8b8a797539bd646295172,
  0x9928ec32d666c5c1873153cbf978c33062e47c7b2941d4cb435869b97730d6f3145e8e28537183176bbecba9594c53735df68fd
           ]) (by decide +kernel))
           (br 165
            (br 167
             (chk 7 4 3 2 5 12 (p512 [
  0xc61a8a2caf34bda64b84beb6a2d959232c29262b056953b4e2e5b96530e232b16660a022ca22a9c45d8aafb2c4b89745cfe6794f93698d32ccb2b0cf33358f23,
  0x5bdad111f657479d153d182649e73519291192b89e6cd14a33e6ac369c5c35d82284f5465592ba86a0a7aa32c9698a918628475539170d4158e88cb
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 20 (p512 [
  0xbb045eb4c61a02649a64bc7c47e0282a226bcddf618e18ea77a9a72f32d057991f2228fb4cc711108aa747919434752228f99b0121ac963b0c6163e5fd764759,
  0x122ef551536594cb30e69bd6ee9708b98b1e46cd25e4acfb8ca3e4ad1f7a895a6f774351f25e14e61cad378ca0a30e3f3163a2ed704ab058626452b0d9a6585,
  0x3e30d1718e22ef55151682bce5e1314154ec33cc58a3e19d4f1708fb4cbf3d62e5b8f579a5c29d8679b1e561962bc6505030cd6459151ea745c7996634cb33c9,
  0x64879c64618cb30e46295e62469d4445ba944494e9b95cc41892b53a3e3cbd58ea91452c56665865cf4bd0b332ca1809e7496984c87aa628f61833d37478bb4e,
  0x634cb2b0e3f2b061b4e3f471a6f3978cb304aea2eadc7c1dd8614f052d3195351e658c332d41415113158f470e6f391d14275967d867ae465a95e632cb7264a7,
  0x597a3cd2b18259a9ccfa48bd4ac6794e5e9cd86d33d62e0a169c5cb718267cc4f503f64c8f69966a711e538a4a9eca3ec752dc3a94ea12576563996c38f829da,
  0x78a4b037328261c34619931f4dc30d4150962504b1186a718711bbcad8ef518665b26a99561e6ae2d2f532c525865bd5d8e4b92b3cc10ec5222bbaaf5f9e9579,
  0x48d42538fa629630563caca39f66585aeea9ed5d378ca46f31693248aa48809928f12a3cc7cf30a75291191cad86b5919405474ae829b94926250b0d6b21b419,
  0x9791f8c923504cb3ed53142438dec32a661a952f63d1c5f8a15251f1568fd5c8ca4793116cb15d29cc388a3f2f6983ee228fa1d77111b48fb60a6c8ca4688b0c,
  0x529862ba61c44cbb3c8d2f1662c5a630d8f1f20a1163e7d91f9b91f
             ]) (by decide +kernel))
            )
            (chk 9 5 3 3 4 17 (p512 [
  0xc6232f08b5048f9e4a0ddcc727a98b0c26e3e98e2c588f263a835b32e8e47cadabb4711f3d68f87958c361ebe3d52b3cccba787b19a98dd46697f2b50c8da745,
  0x474f51fc386194e49b3429e2f75ab8a4ae4cd30c7d94f1f8291754c58aac589753362ea58ecac45d876692e82a830712e6192b53860ad2a0cae2e604b18e93d4,
  0x5614a6199a182baa0b31b7d1cf3316464648cb0d5d14e5e93a599312cf01186a9a8f194a853d1e7afb2ae8eaba4b99a196bf4f6a7170cb47d19a38cda78f345d,
  0xc52b3480b245d8ea9c98a0a4bd9ab292e4bd0525e3a5a62f4f95b4c11daca0a14b1dbdbee3e97852a3a66bcd2f47c8fdcc66a3ac341ca48a519a55b0ccb8cd5e,
  0x8b4a9ea7504c3232869eaa7a3a9b97969476d626c895948093d406635d15f98852a4d9a7aacac325ea3c5c809864f60a83ad21865cd36324f4cd7aa2e14b5d51,
  0x14ea0986f31e653454d3ccb8cabe83a3e464a4c145295d60cbd86464cb9b95d88cac29e62caaba9b
            ]) (by decide +kernel))
           )
          )
         )
         (br 149
          (br 171
           (chk 9 6 3 3 5 16 (p512 [
  0x12aea029f2ae62d388ac42631f658a58792c55682c45453350141c80c5c446ba66905a2ac244563136989723e89952f918664ca9899af11292b1cd4a1c055f3d,
  0xcb8ca028f956c714db594a8c89305ac14f366a6e8e20a9fa991f4655628f1997b4e621825a9a225ecd45cab698c12d4a5578f318255b4e6347898af14a899471,
  0x889a68cd2468aca5266a97d1426ad38ba234f0c388cc6970115d33571a693752e6a25ea5bcccb19aa5d14798d32dc79b4479a9e8b1f22e8e98e2f8c157d1e320,
  0xe26d32968e91d182c725eb6bf98b142635d69a32465114c72230cd315f4551c5169a23264b0c69a7d4550d37cfc742e63b316684bc648cb0e5e3cca745cb8cd4,
  0xcd165b1c27632889172d48894597abe8ba9c5aa2e0b9329d6989d1364e9ae61c65974b2a618642a964baf234d4b25eb74988a8a35c9709747e0a54d459788956,
  0xf91f255b0ccb2be8ba0a30449a2e6085ce6460a554f1966897a624aaf224d9b1914e82c47262748ca22a7232994bb4c4194956d315385d4e888d74972ada661
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0x3280de5491014da86d165b1c66879336329e97d19b19828a188829d2231ea68ccc5459784fc8c27e6288cbf2646407e464465ec3186ab7a8cd4c56365b4e3f4b,
  0xcb28e528aba4cc49aa4652a62c38893183b1e0226c98bec8ca624eb2cd72a6444750a5478f6a1973445315ba74285824e851ce63ab051e3da86a76194355851e,
  0xcd28e9ec5c3385ed064645ca7bd47dae5131910ec39751734798c4455b2679a0e5162e20ed33cc88cc57e16a516ee83d6d969728253a9266a462ee91d069ea28,
  0x55588b1c143873047b8ca6261d1148d967d9135585ca271944427cab88a8b3169ac68e22efb3ccd72b6cb26264d138891129dea14f11a493144df2d39e8c3bd4,
  0xe97861c66b6a7698c30b141632a4a635360c2c632c3c8c98cbc2ae4665deca3aea97b4d8f1f0afc4e628b8bba6ed32a6221eb110c329e23312620bd5094b412a,
  0xba9251cb9b26823366f1d069c5d73669174bc655f0107acc54945d0169cf419ac3162ab8c917809014642a6a3b3633172b697045e9a8ec653166a7a19b194068,
  0x3ff266699dc1c651d05ea26cd8ca62d3069c4e8234d0798b14a7865b34bf8ea6a978f345c8ba9c29aa18ea2e5256553afc32e3a8bac5a64dc4
           ]) (by decide +kernel))
          )
          (br 87
           (chk 7 4 2 2 5 14 (p512 [
  0x4cf365c7e7a8087cadf4714ea0a3ef348e6a575054d45f917629174eaac8facc60d4da0888a82b13162ed30ab2dcc5a3a3ec79b863ac71f2b73748c8fcf68745,
  0x350c404b18b84289b538c94ec051f3e4ff79aa683cd48fcdc58ea6aeaf61a71341d8a51d4f29c53ab655c65074148889b5391762b4c6994e688d35588cd1d5d3,
  0xb1c1458c641f288c16d71
           ]) (by decide +kernel))
           (br 171
            (chk 8 4 2 2 4 17 (p512 [
  0xda8298931979f247dfed331de6a9cd48fa2225f11aaa0219eff0a7cbd4147e324663a2b6b580b4c8c949a5a1ac779cdc2026599f358b9373cc56d8aa5c4d8f43,
  0xccdae8f1369aa61acc51fe29d496184c53e64a9c8c93eb514ec34dc7c8b45c808b11acbf2caada5d0d3fe32f3a5cbc0c964c9d80d3c4ebfe2e29c5369e8ea3ea,
  0x8a2ccff2baa4c74c344c8ea268b799055044de048f94f8c9f2a094f0ae4b94e86cc5414dd6c554a48c362a14cdad8cd1113d6ba30eb7559e8b52bac30c57ca92,
  0x574a486691450b1e8e46505aaa034b699410ab4490d5896b4719116ea3d2d6b1f0ba2e4589fe4ea6c898f827d495fa0f4747d8a52d479eb4e273113182ab6589,
  0x88d1c678f651e33935369679996d315b105336b6c3
            ]) (by decide +kernel))
            (br 162
             (br 128
              (chk 7 4 2 1 3 12 (p512 [
  0x51e6977d8668f5799f717069a62fb88c7e960a0adcf3282ab8ebed0763cdc33e22669832954d22ebf14eb3519637998f2f1724dcc19aa6283a3e58d1147d8f43,
  0x6990ac3bec30cf35194b1974f69c5c51a6abc973314f5072c68f91f4c44759a9e98a8
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 16 (p512 [
  0x39193d69f230913d647070a3aa966444c5658bf996c914665ae45fea620e8f198fc5c8b9828f8316aa64ae56b889f737030e227cc8d13bd864aab117dcbda73d,
  0x3f430c2d1d65232a3d7e3efb4dc7abcd462e347111a3823e8e52b04b37d95f0fb889e6102838cd1d4f1f0cbaf98a15711465864c43269711192f514b88af7635,
  0xbee223ed1363cd479c66931f23e7d865aa7233ec8c8c5659ea6f5ceaa3d4cd7998f105419141ec7c8cb0a539975deaa44cc316e61c7ccba3911629317cc8c91a,
  0xe8e831064b850becb130da69f12e5c962f314b53479a3b61698c768cde321879356c698c7615f7533cc29cc7bd8b6c46972f50c8b9934c69615fb1bed8f370b1,
  0xcd19a9050d2fb18ed11867d97b14666bed13a3891b4482bec8993e105a379a5aa431489699a24ba0a224973453e79ae6623ec4e8d3618335f665b1c499867fb4,
  0xa5be57f130d354e9689cbe2244e0f312461a73744e22979a31d62d1c52cd1315925d4a3aaad35c8d33ecaad2eb212efb11d5eb0a3262ed30a58eb1e6e134f531,
  0x412de469ba5e7f8ab0fa52c8d8e4451920b4f0da40a46a769cc4b39231a2bd3d66248d13a09139798f28e2ef35889bb4cc70b97da9e89cbc69848b4cc7123688,
  0x69c766e060a26d3113e66a15d698b97dc44f941c7ca63132ab1d97840c458f2ad354bc639a697a331322eae9a22ac66632d30bd8c9a2a3a091144e5f2317a29d,
  0xa473579869c64d18e8506471131d4b45c18ef389ac69bcc58b5b13e208896998e1f6d31f68cb1d7a32d1122266b4cc29855eaa6c7918d322269abb23247171f6,
  0x13788cbca5a471911352e6226f1145ec648c63a4669a6eb1cc45f
              ]) (by decide +kernel))
             )
             (br 154
              (chk 8 5 2 2 5 13 (p512 [
  0xa34cfb0c15c9eb0130e7da263fda6cf11364ad228d5b5cac62e05f966a3809a6fb97c445899e215727c8b12e57a17e3c9f71140464d6988a02d38b85cbee5f47,
  0xae7ac062eb285e98e2faa334e2f0191b3ca0907404519a6538ff458b166d06463262629f01274cf262404c928d624c59f23658619a67ac043eeced1a4cf44f6a,
  0x5eae4c37d8f565a8c5ca0ed3107bcab226d9634d4134428c9d32ef3177a869996f520ebaa1a436b298ae69e2f2acaf4cb1ea69c5d872318e6989125c51972659,
  0x5fbd42fd377a88ba78
              ]) (by decide +kernel))
              (br 151
               (chk 9 6 3 3 4 16 (p512 [
  0x47aa9e7dab653e6f59679f3194153179d242bb63919f619288c8cfb3cda6334f518ec323216ef6f32628cbee02246f341511246464b75890d80a8c8cb4e8f41,
  0x19aa95d415220ce53a6d3f318fb4c8685fc055b43662a78836b8a70c388a2e6ba33011866bb15461ff1f0cf619ea1ff1f8ca1a23f1198d55a62db012b23d66e4,
  0x678a1588d73fd3143547478cbcca69553cd4d466b62f4f91825c9ea8884cbfd4d4c56253c64aac8e8e0c951d596096230cff1624b94e8ba6eaa7dc64acaa6bd9,
  0x93b318fab615341916cf262b3808836b95911f5dc4faccbf98a326bc04c511f6197e6b911436b34751bec86b1e7a95945d7b31f551eb371797aaaacf4c4c58f5,
  0xa32a729a22cb729aa19899b4723eb299e404a733eaa2748c9011d4674daf48b98880cc622c723218f5529ac98f94dad84b98f31534c30a730e638780acc8c8ba,
  0x11f08fc055b98
               ]) (by decide +kernel))
               (br 160
                (chk 8 4 2 1 5 15 (p512 [
  0x2f6765cf5e634c0cd86445a66383352b145e8a5266630115217a4db4e266394ab10bd3cd175960226c8caeabd1928ca8562cd09530e026284c957015ebd68f23,
  0xa751d8e7a1875d54351bd434cbd88911989113d47a97aa332ec62a65ebd633670bd7ac1c8b8cb3d531698d3232bd61d3e023253117a50d9a48a63010c986a261,
  0x63b0e698d35e8d70bf5d62347628b134e7b1314619688b4d92334ff14e1154d1e51232f1ad303c9f260b14b186a3288858adc
                ]) (by decide +kernel))
                (br 161
                 (chk 6 3 1 1 4 11 0xc528d3d21a4b90d41c3d4c788a0ec1276024c4444f2f532cff22280a8e7b234dc888f51237ca8cd79e98f1f (by decide +kernel))
                 (br 155
                  (chk 6 4 2 2 4 11 (p512 [
  0x6bfe620b6c456558bfd4f9ec64222ff64ccb8b853632ff223312ad6b1f1014f54927a8b8a356d654f54967bfe32f30b9112c1274a99535b8b334d9f1140662fb,
  0x1ea45e02588a
                  ]) (by decide +kernel))
                  (br 158
                   (chk 8 5 3 3 4 14 (p512 [
  0x632f31324ff4b85394630ecf230f793193222c32d5ff1912e14e4d198924659a5c5895ccc48bb2da664c5ba8e69cc4cd30e977d8cf3fc7f9f7191f6d13e6931f,
  0x54d5489c158aa32025955f7aa5c599674355f51d3e23232229886598731a387ac4522187194453e186aacc4cd7c8793e43e4f3552220f23d7c96f052225cad62,
  0xaeac4c519ea798a970834660220d5f5898aa329e59d46d122eb2be59630cae9f21d48b2ad4e3e4ee8f1eacb2325d55f584a9679133d56213a69987472bf63538,
  0x24413a453ee8eb7a0ccbb14aaa8ed320e19a58546a9c5e022050d5348b8b7d3eee
                   ]) (by decide +kernel))
                   (chk 9 4 2 2 5 17 (p512 [
  0xc97226cb988a1a2bf1126d161365cc7d335d18218aa33051f5c98e091136c15193b1f4cb0c5ec1cb4b12334a347d075c858c7d074cad431cc3888a783d3e4701,
  0x1d550c18fa2625c7a1f56b1115bc4c152257431d0da38d331eab132b7237f97b4354f574346c686d1c60c4de6b10b15a9967aa33070fb28e9bcb9ea235595a4b,
  0xaa8893457b131a614d89a8da2b5c7d8b471565ba0a918b714ed325d3ead9133348999a7515331d0d88977304a716a53e1e462ddf6a317a8f91932d114fb4e8e5,
  0xcc7658b7558cf2dc9f09d27d8668c8c3297a304d12e48ab5899851835b9878b7d8c77fa8c124cd6091144c993fd425cb4e3e1865f9a31132cf52d22a4f9226da,
  0x95517530506559a65d55563d9d7188862d8254a8c68adc63dec3a9a66689d31d6ebd222f532e4644ccb13aab304c3246bd8a733d6a3ed12559968335c2853a26,
  0x5a0a65d8d221f661aaa62aceb74f8fb2bb6732d875c52e3ed6713eaa89f64d5fb3a9da62a462a92c1464f96387f9824e8c363957056bc7c3cd123e53e3e4f3c7,
  0x57ecf2318e306921ea65d9e46a7bccd71967a888a9cb725d22344bf17ac734e26c52ce919f62cf233ec5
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
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 141
    (br 73
     (br 87
      sub_6
      sub_7
     )
     (br 105
      sub_8
      sub_9
     )
    )
    (br 147
     (br 149
      sub_10
      sub_11
     )
     (br 159
      sub_12
      sub_13
     )
    )
   )

end OMA.W315_119_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 :=
  OMA.W315_119_H2_R1_H4.closed_to_goal
    OMA.W315_119_H2_R1_H4.init_r_bits
    OMA.W315_119_H2_R1_H4.init_b_bits
    OMA.W315_119_H2_R1_H4.main_closed
