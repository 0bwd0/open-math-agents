import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H4_R1_H2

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 151 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 157)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hb104_hyp hr105_hyp hb157_hyp hr151_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr119 | hr105 | hr151 | hr217
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr105; subst hr105; exact hr105_hyp
    · dsimp only at hr151; subst hr151; exact hr151_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb104 | hb157
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb104; subst hb104; exact hb104_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp

private def rootR : Nat := 0x2000000000000000080000000800200000000000000000000000000
private def rootB : Nat := 0x20000000007ff500000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 119 ∨ x.val = 105 ∨ x.val = 151 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 104 ∨ x.val = 157 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000000280000000800200000080000000000000000000, 0x20002000007ff500000000000000000000000000) :=
  (br 127
   (chk 8 3 2 2 4 15 (p512 [
  0x92ecbf2275724cf7471493d88b3ed491f63d8f51267b3ef2e66ec6ad1152c5163db06b65555ba593d21c29e0cbdb594b1f2aba92224bf60d6caba1a8294d7727,
  0x2c92a1a89aeeae25c44d235ea92b14547da742ed2e7d9aec54cbe422cfb116d74ba1ca98b60ce5b5db56abad65542baecb14d9eaa594f52458dacc952c8628ca,
  0xf656cb14db5c2d87ea0abb2c43d886c513245b5eae1165320d6b2eccba96b589d459775735d2e136494cf5725d7ac90b6458fb116f5524fd29645b5d2e56c7b5,
  0xc53056b16260a2c78aec8ebec928bb6291f5e92147dea7e8f12438f1fb4b5ac65d3d82a267eaec3364284a2d2f5703c5216096a9d458a6b15
   ]) (by decide +kernel))
   (br 125
    (chk 7 4 2 2 5 11 (p512 [
  0x24bbc460886992b121d8a828c518b095a84758a9751c86a1d9612e51cd792c25190a38691f271ae4b9477898193c7422702628c578a757a16a60d1c5eb5e5af9,
  0x21d47514f71396597a84c9c65c843cd82a694d14d64c76a633d4d3161afd1fa42489c7ccb2f59
    ]) (by decide +kernel))
    (br 137
     (chk 7 3 2 1 4 12 (p512 [
  0xfb591fbd9ec47aae8f99e8e86755d4e19e8fa396b67c6755e2e9b11747cf94b94ea78671ec1d83e7cb06b657d4f29d47cd89928f9b127cdaaef9475835ed1ebb,
  0x78b0cbf95fb5be46baaf1d2f6c19f22598f5ed1eb58b12b97c15c6bdedf2274c500f7b56d929719255de21932719df225e3a14267c5b47be43
     ]) (by decide +kernel))
     (br 124
      (chk 8 3 2 2 4 16 (p512 [
  0x39426bc8de214b3fc5ca73dc7bd8c538ed4f07c8b867c5cb5d9ca72b83f0924679912538c17bb5c849ef1d8680fc35ea19a78952f73cc67b04c91eeb52ed1e9b,
  0x93d5e1b6115d78a1b19d1886c246bc9eb609d79c9cd71aecb24e6b8d7658ee9f4b23a5395719e9e2f99a4662e4349921a535164ebb0959e92541446693172ce5,
  0x21918d78b8669e48f315e2cb2b6a09417a8c1a48c114c3146ead8a68f3d9976b0f645d15658cb35d27299272127ea0b4943512454939ae65bc50d8c8c92ae08c,
  0x35c51e8af55246bd3c5264e439ae0cf5361a78c9d8223cf14c884c354f0763153260993273dd6c0dd2d23dae4b9876054530e8f4b5
      ]) (by decide +kernel))
      (chk 9 4 2 2 6 18 (p512 [
  0x655b48696465535157705065bd4bd78a420a5b3b2cbd82c8e4e0a72c5829b24ecb296b19763c4b5c341b94f092f71d4db3c8ca4e49d76a590e4848765a5e2ec9,
  0xab3948429aa5a9cd70f697789fa4b4fd286430d10d7e9eeb0c664633cbd14265bd4b488b789970910db399a3d565459092a7691673daa64849d4b90f5b658f14,
  0x5f53c539e60af17678be9b5dbf44b9863d95b1eccb12e53aee3e21a61d6d4b0ab91f09525214d9ee484f7618a6a8b094852f1f828bd29ea2d24a4ab662ace66a,
  0x53614d771778af4849a345de245d4729cc7e7c1f126673dd360a68f22cc3102a2a1a42545435824e4c378a6c79b5c515e74fa5886a96bd68515476d63342589c,
  0x60a09d4bc3527183050f719d6b938cf439ec82a2a4650986a6dea26d1509365a972719a518bb61a0b1d24e66ace4d8c333c87868cd7bc8c434f72c495464ad26,
  0xf0ce669eaab90d21a8299b1747ea635c670fb043dc3eb519e5a99a8f4d88b45cf719e4da3f4b5ad06c31ae52d418b89ad94b18e8d7474c14788cb048ca4f0d51,
  0xb12951dad8812c69625d770986a8a32c1ec976098a18262b5c8765c344150960d15eaf32965daa62ed21414f3848a49ae7ba2cbb788f77a83b264788763f3cc1,
  0x52e4e854b44dc7c92a1a5264f231275281768c532659a4358b1717e479331d788f720a5fa6c3c582304609ec9b868f147e135b5adeacf14b92a7a242872aea48,
  0xa0a4622e90bc50da487ba4642bc64a4251d8f9490ee3246416549789828cab53a5250da2b3447e3225a9aa72a4d6e1aa28f749c9ea0a810bb8ec3490d861249c,
  0x9eb14659272726d1d1393deb6
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000000080000008800200000080000000000000000000, 0x22000000007ff500000000000000000000000000) :=
  (br 149
   (chk 9 4 2 2 4 16 (p512 [
  0xa1f381504b12c63e4633983eb5b068a3248c9327e94e62d8c8297a87a98c50f953b04a547458bf53a12c5e9cc84a0a325e2cd17a67a6c19e4b26e128ca955b17,
  0x4a2a19e49693091af15509154dcb5495262d50923262bf484a8a5162a4dcd74753647577250666b8f1424c535cde35d1d91a657af9105454e60f9052f53292a3,
  0x365aa4a2652516a8127562458a7484fd0b6458f547f3622cfa54c145aaf5921ea5696c8b1824596392a6d9f232c24f4678b645c96128c91d494c28faadc2519a,
  0x8c8fd4860a20aa6ab4bb4b9219884b105649ea78d8c9b67884c148299ecd1e299192fd102c5588929faa12c42b4fb9e9427abc4294cf84c64849e2b5a6d7b1d1,
  0x4b18fbc47aa124262a264b15398a64d8f8f84b47c936bd4c649834528a789fb211458491f2f4a72d62a2747d9ea25d4e32514f190ab4848c528ea4ac52178c94,
  0xc92629d24c00c60af
   ]) (by decide +kernel))
   (chk 9 5 3 3 5 20 (p512 [
  0x34b15688ec44f55394d162d4cd20a5a99a1f222969e2f91425160ab1346306b611e514b4b6cf058545bdbd6223d4fd8c8b30da48b5d1d7c850b0d4178af53723,
  0x6a9b0b54d98a6ba2e6ef907c99b051e260993110bd88d04478fe7e888bc68235cb1929277cd2cf6314b529a82ab4a31114558a56a3c324e6a711e23d52519623,
  0xbd4455725a50a225ec346b99a48aaef18c98556c64893aed9a3f5af8d2b739a486bc6465d8b112ae4dd26621af254451924b572928899a494994457a06d3112d,
  0x3f4cd14e4aaee93aecb99775da3e564fd7dce459e6cafd8c7896b58e120cccf39a6e97170612d57aab961889fa31f610f7272ae45b5d631576be5c5ddce4a0da,
  0xa3ec8b2655a47c9b465fa42592c3232b08a1094c57ecc498ac28c95b63ca3a2de32788d2c8ea723c527b591d4b42f8f13f6723c65ac308961a1ea65251f1f705,
  0x6b0465e12b1ae68fbc4fd928d758c8f64861a4af1505319384ea1abd47c1ed9a45b2466bf632233694b4fd4e692324b1a3ec518a60d24b1c9450a1a435195e98,
  0xb42b5475ad932711f888a331aa9a3e9ec454d7891182d157a26f21262a3d1462a1af1145a988cc252711e672a6a95159262c1582fb0f109b6095a6ba94818f88,
  0x2729a33e2221261c45fa5cd3d60d4782830e3a98df4a147ea745648aeb3c266fa2f9164290949d1e575fac95a8f132478c450511178c0c889092a6a6c75e282c,
  0x21b0901f608ae8e91ef15da6c4e59e1114cb3ca12c484c15fa103a6a22679331d088ce6a690a1afd056e1b1d4c642848d722331207099c93947c1482905adad7,
  0x8f20a5391ebb00323e0ab59eab320c4082b54a3cbc60a29622
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000000080000000800200000080000000000000000000, 0x22000000087ff500000000000000000000000000) :=
  (br 147
   (br 93
    (chk 8 4 2 1 4 14 (p512 [
  0x945462c35210b9da5217cbed5320a8490586c4d82212cd6582b9f6538cd3eca74251e4b532526fe3eca12c63a4b67248be63644d090bd84916538914cbe6235b,
  0x96295f6cdc4d6328a1ff19b9d2df25147fa8b7358cb9a8b4b11140ec23e52aa294b3ed63658dc7ca9e0a13166d2d09a9d1c7c91d4151e3e482a2b4b7faa63fd0,
  0x5ad1354c5299e46d6689ad5211262634b44e2a1f73d52d93051fe5a84a967192257a504c196a224650d3fc5e9f6cdc4d6b58e7af91fe1ff730
    ]) (by decide +kernel))
    (chk 9 4 3 2 6 15 (p512 [
  0xc63a82a96575354c62a06c4324d8a246f13e67aff18a66a7a78849c152133d492855a525821e22da42abc1596c917a3c61a42484b260a3c47cc8e3a8ac45635b,
  0xc51dc6c67905435174b060933497ca0afb538fb2f478a647da8c67ad31b07b16c31b2c930f9f6a9c142f5f28284365c8c51a36213352959e828cd3e54991c743,
  0xb3c7e7b19eaa9af1b1fe789092125762a8ecba58cb51c9ebc44986d5e89350be5f64151510b11222ad11e889114f5928ac4c3e4f167a2a0cd849f2cf454649f2,
  0x90926448947393d8762721dda52362a2af98d8c92f464d3c7f94f2658b1b658a121a82b1486a0a7fc548290d62a2b111092196119c9767a1a454cf1af4fb9884,
  0x59e0fc1f846cf6283f10cf6304bd1463e58584a1ac51094790986b3c3c4ae285058aa2e2616984b3c5ac8c5a4995e90967a2b112d232569264b562bfc2856a4c,
  0x956b7dd1d150ae7dc6d26b10c90f97891ebbc4c4459e444b14560b4b3cd164656b40c3e63a8290559d1df629668d7378b3cf53cc8ebe636a729e6196a434bf41,
  0x4a94de2475f31b6791d4c5130864f421c1606cb1312d498ac2445e3258292584d2c3d881274ff14288a2e96f90bd285f2324ff2bbee8e1e23e6d6a7bec7dc0c2,
  0x20a9d2a6cf8cdcc41a465cca28bd0da62c510642566cf3d88ac1597a3a58a5bfd1d0bd5198250be5f7471033eed68aa363e48b14d7893a1e765425533dd2c8c8,
  0xaaf738dad633e061f36b53df69328a629e211eab9edf23d4ff444cf819213c5110af2320b15659254c46299f051f26792d29a2c92b2c454cf334f66585ebe4f1,
  0x1f681dad1b0f93fe9612e371527aaaa06b1a2aa991141484a0a4c6231523279a125cd558a9ee962cd192124762a48e7af123af98db3c9098a14f4662a9e
    ]) (by decide +kernel))
   )
   (br 143
    (br 88
     (chk 8 4 2 2 5 15 (p512 [
  0xda5d2345dae414bb28aa48f635f0691bc45a9f6c90c93d891a62674dbf5ff4b22a8999255489af52b325fa6b8c3aae6baf4455e25fdfa997f8a6c85193fde71b,
  0x32b635c972f6fd3ede619aff1fe9b95a7dbf47fc247fbc6061453c47705424fd95c849b9179594745d7629ca9c5ca3c8c82a324de4a86c2453a6f314d9094c43,
  0xc1b1aa619e4633519324f32329ca8af127656fd17625d3720a5da5763258bb8983f4ae8114f0d4d8bb3f44bb25fe1fecd05725b3c53a9460a6e9b13665c8de30,
  0xad84bc5539bd8a358c659fea0d1539919459591d7dbc40a745de37b43626b1aa623acd28462a336335c64a6c20a8ed4eae5aa8a8195c241e2c18973ddee26262,
  0x464
     ]) (by decide +kernel))
     (br 75
      (chk 8 4 3 2 4 16 (p512 [
  0xf668cd8e86497af1a08a5bfc4b15b8da577759e125ec8dd7c25d5d6789aecaf83b1fa5f0a619e13631ce564162679c5cb3a262f24ea6ebd212cf2a6adc75e2fb,
  0xd5e71b212424a08894cb25e2669e6cb07fc24cd5060a07b84bfc4b7ed2c7899632d5a445524854546d03a08d72047316335d7a659931117a6798b1d84cac414f,
  0xc5304c922679913abd05090d784a82648f5654f63d4a11d41ae7b5e9fe0bac524d93092127fd06223
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0xb94b3ee6ec91112127dbc57a2eca99ea91af47e976f3608a5076b3aed929b7f8bb40c5da3c3ee2e4795b2ec7bab8c1d1d5781b242ed5babbfc4c5117fc6e2667,
  0x2615a9e9fac156cc3c8d4e29e36c923228afd41582f34d852509629ec2d6369bbccbd0c55e932fb03f4c6bda5a061e35b22253abaecc387ba5a062a6bb2b67ba,
  0xa72128ca2257e2e53d2c49aa7035d8fd7982659a7aa3c4991357078aec89a98ad49c5c3c4f52ec44a39f6b38968b93713178a8a7dc15111f717448fd40cf156d,
  0xc67b15934b2af138494b21230697571762948d274d7255822950a29d532a5321064db055ac922a3143f9929b95a260ff535d9f6bd78c5c3044b0e6bd95829c5c,
  0x2908c17ebcc5ec4636d72329094b4b592297115252122286919a9888d150da5d5c86a965ecfb9ba57877e8b18fda2a045061a9b8a9a1acd4acc50febb7e8bb33,
  0x823b54d92485869b8288d93628b597eb05e6a7090d6dea7e9211e3094c4418c93d936ffa584dd4cc32f478a131d3ce563c62232626505092124096ac516a9d26,
  0x927918713ab8c9654fe3245b26c81a227f9184dbd462a565699afd2629199ef18e83348cfb1ccc396154e561444c9f4a95dab623c25d5e96c311f13106435451,
  0xd799034650d26d1112d1d16c65bcc79c6eae3fca5c945e9ff4130ebbbecaba36f505ebfd6388a3a52d1d669eb0923cdc7da1a8d9e246c67986fd1865a89b30d,
  0x9b0ff7a9e2c94443fd3665af426d927fbf447596334cba5a261371195d5c7d83f11236982996489b23649c451d5e9
      ]) (by decide +kernel))
     )
    )
    (br 163
     (br 171
      (chk 8 4 2 2 5 15 (p512 [
  0xd19222e627fc1623031e2a28b5ab68b4792b20a6497a5acf6f12b6ff628338c91834595bc47893a7fc0c19c9d9582dcac9d5fab2fd589455cd3956d2b40d7713,
  0x6461896415775323b45136a9ac5fb2b29295833c14fd425920964c5fa56cac7b32de24254b0c362963731e2b097782cae4247467cf54914e3fccf54d324ad7af,
  0xfd4844b6e62db7356d63192221c4f50f154d92ca88f54d9ea7116494d778b148ed14a28d7325e2b184878b5c9b23a7ac451919f0990899415314
      ]) (by decide +kernel))
      (br 129
       (chk 8 3 2 2 4 14 (p512 [
  0xf0ce5b19e4b23acb918bb31423b2447a9453942b11624194e7f89bc432537424a762a2a4ad9e474a714567a3a9bcac3feaa67a836b3389bcac7b22c7fdaf0ef5,
  0xca79067da1ea615da5bfd2318ac99bbf47e8ff424c5338c518a7eb0d9e1ff555254a3fc7fd34cf14a95b0c4199731908325765ecc4b12633d14aad8e97761c8,
  0xa696c74c11324255a23d536288b2c54e2747d5150e26c811ccb31024ea9c679124aa1d9305162162c564860a965e8cd4798a6720c588fe4ea1dfe0e63051e672,
  0x8f2cc3fcceaca
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0xb8ce479e2bd1969095d494a7525e232cf5a2a5b0511e8e9ae969e3117c89b29cd18b129d36672224164a8c915445193c7474b0f98aa228285899d7b2b7ec8d13,
  0xfcbdce545788c12c24db3e422227a97f2123c88a2ac3d4c4454e29c7aa62c1678995e963474d758bc47a8cb58e9e4454e4552d5ad160a23cf10fef54b41cd0e6,
  0x988990ed371fa84b0c4c996c9629053e47ca226758c870e575593f5312c2788cd4957a4c5966bc144c6226586382866a1d7af9a5cac4ad9e19e8f275395e8509,
  0xd4d2f58a3e56337338f911d618669e3695760a445ea13666da4f57cc54989315eaca2c2c1454338ad264fe48bc537ae94f54c8ed9482bd68b091f23e511aaa0a,
  0x5252224b57a31f095abe461a62fd24a2f5317e9f296c1696fb20a56582455962f4649f2a730c7c8c388a1de222309096b5be4a2bee6e1f309127050cd5088eb0,
  0xf0cf7ed4ca79fb373390505557aff30e228cbc418b394942ed7a67d15e249492d15391d5fb530c5ae91d4dc9aa3a92d1456ce5e219c33cddfb6bc385e9199ac4,
  0x51865ac45092aa5897619a4aaa688a0a78aec50ac42ed625188dab33c64a0905326221f31132d7b310a4cdd457ca5a21c56c951d788b9a4a98c450512d56df2f,
  0xbd3f4f9196c
       ]) (by decide +kernel))
      )
     )
     (br 93
      (chk 9 3 2 2 4 15 (p512 [
  0xc849310ff0946e7a8a884be4cd1e63ccf9336e7153254222aab878b363a79b0cc981882a3b2b2fc9287ed7d1746d92304c57c8fd5acf495a0646df25ac5622a7,
  0x16564c50d8d91b2751209b86be50565846cff0d9689aa4ac34c6220672192ec9ad72b088c24cd1f6fda2aa77b222869e6a9d5c84ac286aa72d0b4c25fb1b9ec5,
  0x3fe26f18a8959e73d56c4f6064b0c5ad9667dbfc5f8fa52d5b464b37face25c541f54a6688b3edfea997c59d5b11a063d86292b3dabc4e0a970989faf1275253,
  0x57ecf2c63e4a5256c9c38f1adacec58486298233532ff0f360a72296237759c529fe32c5f996c131516334c54cbe4348799976966c2437932848a54270e29656,
  0xaff33cf319ac19e84ccf4509fa65c743ec7fa273dad8a167c45e210a78c4cf33ec7dcb5f22f4c933495d8c7c92b669822f47d8892b64e1d672b66690d2caadb3,
  0x4818fd1fb033fe2279a323c48540c81a228f3fe2618313968c9334f31fe8899ef18dcf4789214b5198292d89889a96f14b6224f4265fe8999ef98dd6c6683aa9,
  0x1254152b3c
      ]) (by decide +kernel))
      (br 83
       (chk 9 5 3 3 5 19 (p512 [
  0x912366d544458a8a9e31d7e87892648d9a5091119eb6cf1fa3c63a3c6233d27af56483b142c107360bd49b7987f1113990962a27573d4899ea8b8fe88c55f31b,
  0xf595a0b1521a4e98af31d87d3f5031922d9f2f12227c9e681a6ca59117c89b79c5429905324f31db14b388540cf39ebece67f1578e92322b112128691f1d7890,
  0xac6132b20a67d2c4754b78beca58cf7dc0ea667058e564dd150d3c62a1f7090f54455795a06445f6f11e219a9b16d871556ea62b618a58be4adac6c9959f73d0,
  0xd03b592b5ad037dcf4828f97e8889eb2b62a2715788c3ac2a2b0d630cf3cc79e7ce656d6789a2c257578996c8e9053258689bed1e3c42b68abc60a19eadb0c4d,
  0xad6899211eac19588b30df65a44592d1124681963959933d0a6b9b3c4f5fa7cbece655d133ec255f691ad60775720b233eeb6cf2464751319ec524639b065644,
  0xd15a4e58219f577cd6c296f154e5715888631cc79ad73d21b150e6458c53f67afb22a454e69b1e22b83367a8ab0439ab406334f1478a90fd925b818dc91915a5,
  0x847a1a62c262626de75b1f2909e21f6f12f6a5b2e3ceaf5b679fa33cf33e40edf2798b79f8a94b1735adf78755c788324f9316ae5ac24fd95a4654cfd3c5f73,
  0x4459262c15690c982a2633e222b63a1f260c4672a2bc430622a2bf6563c45ed8262c143f657118189b2c32b79cf460a3a4458a6791d23290c143c54984a9711b,
  0x14b09d23e0a88a072b13695bccf111eb59361f2a9a3c6ba62
       ]) (by decide +kernel))
       (br 73
        (chk 9 5 3 3 5 15 (p512 [
  0xfb3e6e2b46f09623c244758afb0f92fb2c7ea2a869ea2f5f34f1f63ed09ad8ad8ee2a3cd62ff4b826d9e58c2466a9e0e62fddd4f9587c9e2674d8bd65c562f1b,
  0x898719c7da5d9ef30be47936454ff3ccfb9b83e8e6cf3fc2f8f6bd3252f031fe3f4be479554d8a519c15ce6bb9113ce7a25b1416aa0a134d1391f536bd7cc543,
  0x1f5f96a434ff0c251aa423c9db0a1af912f195e8669af15054be63a92a2e8ab0e3fc8f33c258a5ec8ed6d2b484869372067a434a132e2a90be48b915959f6fd5,
  0x622bd1f2284f1445fa44509569971735c2a58a1cc9d5e9113e4bd58a5e2a45c670ce8f25c888cd445153d612424f590ab447a2e4dd2145517b1c959f2b1421ec,
  0xa2f8719a7d9774085ec2545788cd3c5fa324cd3d4f122e88c1441517848b17ebe48299b1d1862b48f32ca992f1d84855de305426435b628fd57c2d4cb1f5f23f,
  0x15cff445171fa3f66e6719e7c9fe23af13f57a9707c91cfd9e8fd0bd789fb3d4b
        ]) (by decide +kernel))
        (br 173
         (br 88
          (chk 8 5 2 2 4 14 (p512 [
  0xd62c844489d828ff14f91ad73735df23fd1d25de221d371fe86a36f93c4669fe0f1485817c9f66e7f658c517a6b9e2f92eecd5089ebfd09246aaa96f94c62315,
  0xd77ca466485ec4d2382b14849424a936cf9c911415232af0d20acfa5bc4649e24262221d1133c22284a84aaaaecb9b95798cd54d137284d77ca0b1d22250a130,
  0x1d414aba268dc35f21e48da0b5733c6595aa120b1164c243f8d713d35cc72b3feaeb19094349b92ecf19e5e8674dcd788a4625dff3d8d8aab34fb2af0d41444c,
  0x1fd5719c9b9379aa1ac51812949ebfe368ca0a8991919e4da7b818e844e367fb14629ff3d07fb166e55daf
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 16 (p512 [
  0x50cb82cae422d63dbe4c90f54e612a088dc24993daf4619133d917058889b19c971398884dcdc9720b1927aa4c76121eb373c6432b21253cce29f094bc6d9f57,
  0x36f92568d9fcbda9686a5f3e54ccecf1f21aef93248b3fe262c289c26563248e9930925a7f0f9505fe8688ebfc9ba96123b1fe7cb2e36434c1a9a65a1286c6d0,
  0x3cd2d668431961d9fc977ac266ec512a86a36a5953b3b2e48498c6c16ef679a968dc244f6124d847789097ac466e3ed6722c8985fc75e37320ab188d2e424479,
  0xd3fa648b2d62a0dc4317a7f788a30cd53d6b8a9e27f9c91522b5f0b3339963fa6642f914a518b33f93d52e220ba4a9127f2a4a35e8bdd7c7fa22a9af5e2968ff,
  0x2c90bd4b8f93348698c4ea2c46d92799ecfe42486871093da9631946d7bb8ff1e6cb07f659e763b396330488c6d2d1ff21061af6224451b58e46f116a889110b,
  0xd4b4fe30a969fd822ce5092a6593abd4b9aef10cd1d9163989d0f6ff4351b218a7a127b32c6328d2e1f4fb4247faf6b18cb1edeabd0ba145e210e0a636122864,
  0x4bd9b8bd4b84cbfd091375e9ff113f86d099609fd3af513a4349d3f87fd8ece2ccbd16627a991814c9127d4b57a6c52d609fc5997e9d9b89d6bbe452c4d9427,
  0x19c970bd36bfc8e9e67f1314487f25d9696c143
          ]) (by decide +kernel))
         )
         (br 193
          (chk 9 3 2 1 5 17 (p512 [
  0x1646679f73d788438fd25e2b774f4b19e667d5c79a2b3781890a32fd212f119e40dfa3fd2378cf45fe1223a7fa26bd32de248cf38cc543fd235e94b65be636b1,
  0x9235aca58f97fa6c7fa1a494ff45cf318f606c6a59e67f7ca0acb11d44cd77c8cf6697a0aecb334c57fa862a2c66b8c51fd1d9199e8b8bd89c54fb1164d8cb5,
  0xbd9738aaaf17296874d87cbed1340d65b597310f371094debe12efd79a7b772ee4d97726e3b5723a4267b1711d44ee6f98db3c436125ec86c4c7fbec79bf67a9,
  0x4f33d9553fcf38da5c1e7099691db9c5cff152461d906315232e64dd1996c5696818f121d372e681cf5f652d13296bda7a89b2515097819f689a04f652d7355c,
  0xab3b14ce22c91a3601c44b2eeef959cb9a7a98c5c65bcd2e294f92f4c3090b2ec76714b78a6284a065543027a9836391a3a8db2df240d873720a819e61f250af,
  0xe81bec5ad163c5037d923192919e73721287658c9b251d3ce36237093c662425821f689c24fd7c91b2f62e7f0762b4c13c436b149d658c14d8b9c5d371fe7997,
  0x17b4b4f348d030e71b2f47c9e23e4f3668f346d0ecb23a46cc
          ]) (by decide +kernel))
          (br 63
           (chk 9 3 2 2 5 15 (p512 [
  0xa5095e98698bc4abac6c114a2563dc257a7ebe43fcc9888c11fecd22ec9849118d97a3fd0d10e33c1595789133cd2b256fd20af125678a46bd7c92381ac67bab,
  0x174dbc4a7be636cf2f6c9ae650a960ec834590940cf33d96155d0946d37958991625ea1d3623b3741461d9df62cf11898fd17a5a8974cc24424fd829eab3b245,
  0x5edf6297153ed138b95cb29ea434f13e8fb9687ac45133cee60aebd2da1d3642484c84c9cf51522684acac1212c90a32f51784829a952a2951d50843cdc86a63,
  0xd1720d429e96c31884d969e898ee561f4b10ec8340c3cd6241a851608759c0d133d973186bdd9c8e9fb3716b888f93c6f681cf5f6334730f995c54424f9959e6,
  0x697c39731361ed2f771e33718f446eef9a5821e977754c61d7aa59f33765895e1cc3a96bdb5ace4456b5cd933cc9ba4a968bd336e74b8bc544f4990928119a4d,
  0x2f62661cac7b32cf3196424f19592b91e1c444f19b8cf031f62124dcacfb789fa1053e4ce4bcaccb3ceae334f11fe79cde06b126e444f909
           ]) (by decide +kernel))
           (chk 8 5 2 2 4 15 (p512 [
  0x31e2470f18ea5e6e18a86bc488bf439a6c25d6984cf62e52c8ea128cbf454e3af126e2e6f344466b25fa8e884c75e33dab91323b1117a88a3a4da848ecb5f31b,
  0x3aa2c5c7cddc19a96a5df27ecdc60a2266cc48ba0a4ae1298bc62b4b1e24d8fd799035cc325e27e83b91d3c788735cc76298f117a508eca794e2a53e7b774b97,
  0xb1896971e28ea22475116191d4bcf6ae28aa784daf511b1c562e08616c2565157848b9d8e2a79aca979bcac3ee124450523297ab905446ee9b90355d3778822d,
  0x52f7b23b039ebec45cce1f878bf4f54deca27261acb37c3aaeb1aa68a8c3212f1186c3cf51581dac2237b40c4b8a8831625fa2ca7bec119e6570ed2e5854520a,
  0x11d2849b26e4bc8c7b54d0344cbd8c93c4ce264c123af14ba6e3f4f123a7edcc96aeeb3a6e47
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
private theorem sub_3 : ClosedState 218 (0x2000000000000000080010000800202000000000000000000000000, 0x20000000007ff500000080000000000000000000) :=
  (br 165
   (chk 9 4 2 2 4 19 (p512 [
  0x8d4267193ac942c70ce249428f7e9191fa22561314677d252939274260b2528aa164860a0c50afac9326a9a6c31c964d8920c53599cc950cac56a5664c95eaa7,
  0xee439f51f648f719ca30c719e567b8c52850631592875484748d7ef50ad2fa5493ac59295d2766a58458dee95c95558a9634e55b8689595ac11771517e5315b4,
  0x2b0f15dcc711f95958c72466756d544ac9232b2b5c90651915274fd4856a47d2b56a1b39ac833a5620d4256b043dc28d33152253628cf6bd0ad44932c53e9051,
  0xb3cf70cf4ca0d4214a7b913154d8a12f4a3294ff6286722c8f88b1155e9172556d1c5a88a9e2bd2349d5085dd8e454cf7947d7233d1547d5a1428710e8b12d8b,
  0x93725a95d8458e5a4555223d5b2522e95a4b4978860db49cd2451cc5fb0912145eaa426564a493a8a41b3d3f26f1526e939f692d1c92ab32b78afc9c94608795,
  0x1dfef18c87d95bf47d84ea1cc72a4ad7b8c78f87b91e3c47d4c99ca918a7ea1f063f4c510543aa6521fb4756cadc149baba8ca8b299687ba3e7f8bb2423d5a96,
  0x8a838abfc1aec633cf75ca8e5e829912a3b14bd4194731d5b2728ea28875561a28c9b3dcc78f95918e56d1faca8b5518b39a495965e62106c733c509068714a3,
  0x1f7555d49bb1431c877bc35150fb242c592892e3482d569240cf75266e5dd398692d26f152f454da523b0d14629054b45da3cce51d8e1
   ]) (by decide +kernel))
   (br 149
    (chk 9 3 2 2 4 15 (p512 [
  0x267af118b297e8fd089bc67b054a592455211958a9772158a26d7a4855767bc4abab29cacb297a8acca44c6529cbf43d6523c59f2123aac977aaa4682c558f3f,
  0x4245bd48fcd42848b67a62c53f67214b0533c828cf7aa645a4b5a4bf4a39fa9bb04575ea7ece6435719d35e0a2f48762915ac93d22ad7b1a3a31435d8a43a2a5,
  0x3d4d49aa3aa12d3252fa9299e9eb15e222f3d51ca964929262609534a4f1a4a6aa15f48bafa63a2dfa51d3d1294f58a60bf451e52c98195b33d039b9033c4cf1,
  0x99e58ea6b51155099eb1a3ec79c850c7ccf2fb7b30e54e7a98c5450a3f39ae821c7f2ca1226e9950b14455474a6aa62a3e26542b917b67b0ea3a3ec190bd4549,
  0x3214e58afd2524f5411429292560a635d84863a1281c14fd9c96328f0949462c7642c915b3c55362a3e67829cfe4dd6a7ecf62a2f6d4cdca72629194efd1658a,
  0x2d1d1554ebab1b1cac91541573211162537d07f33d722758a8b82a6b3922a91a3a31d135e9035a56328e43953b1929b4e14a9c5c8b9f4a0a8f21608a0d8ca49e,
  0x1614757b21281a3a414849fd8210f4745d7b5d13735e7a2ab15b4884a4b3d48d8c26a9
    ]) (by decide +kernel))
    (br 145
     (chk 7 3 2 2 4 14 (p512 [
  0xb1fcf7788f13dd5da98a4a72f5434fd4155523a86d747ed06424e4678cf5e9825058af113d82b265a0be45bd41af417acdcfd414b1a7282c7e2a2a6a3bc64f5b,
  0x4dcc58e91d788877e905649ee6b44caca8a43a0a7e8a19f835e2af52c68e18e992b4c12449f8fd9e64a6c13d7
     ]) (by decide +kernel))
     (chk 9 3 2 2 5 21 (p512 [
  0x91e9cdec98cfc5489ec24fdab8f129c874167e10e6b274bb9693f116f193c4eb6c911e41ef6ab8a710967ded3f4d88714f5710e53cfeb614a56e0e43b1516f5,
  0x8d949477f9333f2722252981a13317d8c51e262a647e90e1768f21ca782a2f3d21296a723ed4e5da925ad4715ac115a96a95e32911e5dc7e26293214e4504879,
  0xfd11d7ea668e27f0d4954915592a5a29d76f128e86bf65248503424539aefd14e6b93751ca2ca6d26d2a451509112ad2754e514569b5093f8994151ec117f7b9,
  0xa2ca126c0f9265f8c1bdd5c27536c714205d2b539b392950dcdf6b5a9c22cbf48a1e0627ebd0fe47afac128a35e7ec559c9f8c721d821ecfb62c0ea6fd1165d8,
  0xf7ba8ec1b594718f6b14ebb096d6d8a10f5b9edec18a8f35d0e6383ed1f5b53cfc4f5e21175b5ad8a4b4304c533a64bd45d7611f5b4f56b5395b8fd5e26b18b5,
  0x628f694fcf75d92d21b3f4f4c118a5ec24ff17b1d13d5567e8b97260d15f7530a361ca7b3894bc67e5649cca49d2e57d1ae7ba42c13c4569e298cfeb635c5747,
  0x189320d9e206c11ec89a0ad72f95744d5b3ed173f8414a3c4c8aad1294557a40d8aa12269d478adad624df486a2a62a52a10fbb9ad65ad8ab1c954ebb10e4a53,
  0x1d33c8ea72f72ab294557a9b10e5894741ed7630fe538f735ef60c5b0963599f9052648b0509c49d1eca490a8b62a3c4da8e8eafc4d9fc3ed1ea789d6cabad6b,
  0xa726b93a5acf6c53044cab45550ebd9fbec9f8c141c5c98a7fb59392b5473dcc14951d15ac581a2c7d9033ed29568ad2270d9c90d6b8f719e8ebecbdc4d155c8,
  0x18e4790e6b2b44386b1fd8a23c7f4ec4c4f5594890659d5528f1d20d7a51d3a33c4b65267b1459e8e94af54a5151719f0d2f467cb582087a3
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000000080010000800200000000000000000000000000, 0x20000000007ff502000080000000000000000000) :=
  (br 73
   (br 141
    (chk 8 3 2 2 6 17 (p512 [
  0x593ad4a4a5a4252b4c4fd8a831612c99ec5c24ec53f5e256843a4e2c672c51fb157c8b1474b931c6398a54a645498e8f19ef92b592454873f47cb2464bd56aa7,
  0x2a5dbe5623c53d15a62ac3094c5270509ad0e939963ca3e4dbd5929908731cc9679fe5e8c92eeabb14bb0c59bc55f215b4f4cebd3148f98ec97a90d4652d3d51,
  0x45649157cbd44257a505fe638962850e212a146419cea50ae5277883146d32e5648a1c9b2528ac9cff7a8aaaf47faae93b14a0a57157c8485fea1043a857af12,
  0xac612f11555e9fa4dd39474bb19ca0d5c8ec9d8a5052b8abe44f51d2b6124264e19c8727b09505fa424bb90ec549df2c92a6a495b4c577293373c6722a75b26f,
  0x663ac2429572589f49e862a5a8ea5dfea0a4e1399b93943af45da3aa504dcdd7aad2fa50
    ]) (by decide +kernel))
    (br 122
     (chk 7 5 2 2 4 14 (p512 [
  0x2909f24f4c93e4fd5ca9c628c7848cb265255e9157ca42a9097bda0a7e85f2f4c567992ad13713dbea6eb96795f26ea0a727cc259219c9911e4ea6e9b32d7ab5,
  0x23ca0a0e67936991327d4945ad364387ea647f8a8c79fa946399e5e839992971fc8393a91485320be9d4745299ec94597f3253f505f2b910e67d9
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 16 (p512 [
  0x2a571d2128749c6389ccc4c59596349c84a5d5a2b49721d1224ead53c1451c895ca5694bf5922c4839767d94a55652bd1fa5d8426629f90e53c14fd94b253703,
  0xb2d6b18995e9627f84394f6b574a0af443ac41cd776292b5e9621f652ae50f0921a92c9cb1a561ee7349d7a58c742f576ff788f72b54715a5852539c242b6aa9,
  0x478c52c4aa96abd45dfb5712535de33f0fd35d316289eb154918ad74c6b73919e3f68e92c845293a35c6ba951d212cf628d74e48ebc46ba3c9d1fab95ec55f32,
  0xc24ada7a12efd4fd7b1d20a5b4ad414fb425ae92a3b212ae9ccc59223cad48441c9913dbda1c1f6b95ea6e12f1678315255e8bd529fb3d0e66b8f128e674c8d7,
  0x668ce62850e993ec197634b89aa84a9439074d9054d54a4649ec245f3ee3af15e91f062a5eae29cc5b1bf4b0a4a27b5b47ec629c9ea6eae2b4b9122cb4b93983,
  0x720a7baa672504b4ca51f212cf224f92935b90b24636921fa5adceaa6ba6217ad74c5f24845d97251d7af1415ff3f22e8491658c872c6fd6296a0eb0912e428d,
  0x7221d7784d1d217ce1c8e8b4d152d145b0a32a55e962f70f9a9a624f6b63f68214f3d24a4349b5c95a4f63af126263613051364394e5dc9bb9aa6fda298735cf,
  0x62829fc314adad2bd78a0a4b5f29725a2949d23aa3af5e22730967d772b4bbc758acf26e5e88eb3c27acfa2a7258b144753da29fabd78a0a47555575391729ba,
  0x43be4b14c41f25eb5d8a672b614ac57ca
     ]) (by decide +kernel))
    )
   )
   (br 127
    (br 67
     (chk 8 3 2 2 4 14 (p512 [
  0x511e4ca0d529d20a2fc8f19651d8e124dd55324914c8c95a87ab5cb13e4c91ae94d2425ca36bcf6361331b105a0a4a7b4b62652d1b484a3947b4a7ef1415f6c5,
  0xf56a4e41f5361733744d7e0f74b8cd1c4653133ca481a365fcf5fab11167d8b54962a20c608f130536b13e8571e28356c4c916899f7475f87d2845f972509f67,
  0x3d4c120c1ea7ca6e8e4e512bd18e6b94b1b40c28f5d234bd82a1a7c9073e4c94367a3e478c6d034162a2a6f94
     ]) (by decide +kernel))
     (br 76
      (chk 9 4 2 2 5 16 (p512 [
  0x5495e24f529315fa4555b12e7f09b5e93a41bc44d8894b8c541bf460a2f06455254f43e9724dbc481a3648bf6a66551d2744eb042258262bf456d8a4ebe4f6b1,
  0x7ca3aee963c6061ac5b2cc9b5f8c547df652d031fa56e12929f6c51ae7e9e2bb115a59f71f318cb2928aa7a7b0929688f9d57d3dd2cfb82d4c20d8a4f5155e91,
  0x7a1665da3efd3c46296a891764b98e9dc18babf5094b4f51eac514a25cb344d8a7d88f25c17214c712f1f4e8592cd13053db24454d62d8f93c6128faba4548ac,
  0x1fa81a3652d0384a4a7db148da0625ca36293a7f0c58d9f63593b1f2ae5a86b16dfa35d397c8f95fa24399226b94b35d034b5fa2b51978aecc6bd1fa7a8f13d5,
  0xc489769d609ec5d96325e12ae95d8da269289d2ec7f31606244b57d8f53c4cb1ac3e5226ba2a831769b136c71225d9f69709b7ea3681a26789fed64652523abf,
  0x340f0a2968328d7e3ea5ac508f11f5b4b58a176fd948bb4c50346e2ac1182b51124e915227057891b454cb242f94b50911340e8e6bbf4736292d3f44baec4d9f,
  0x2ec893f5151124ebd47e8975d87ec6d1
      ]) (by decide +kernel))
      (chk 8 4 2 2 5 16 (p512 [
  0x17d8a3a1281bf4f50fd4558227a9d3c4fd424fb648a5112c11a44bae5627b0fb425826345863c0c8a93a628c544d03589134fd0321289976629ed92f13d64b29,
  0xed7a630bdc95e29688f4f4fd326062c44792e9ca9309a58a51628ab04f517689a7ac9458d77d9ec2373d789fa4c42fe62b0d1d374e69635caaace5549fcf58af,
  0xf17d96a4248a98ac118af5149849829291545bc60a166c52251f23e5691f9ca8f4b40c609f28fad52507ca5cd762bec8a91b3f8e66b8ad2d5fa314a141cfb78a,
  0x8a296bf4bfa593d818bb47c891fa869ea7f31c8aafc26e3e5da7b1b193035a8f5928d72fd3f56d3d0b5a3e8eb38979bbc5f6bd22a40e4a12f4b40e123048da96,
  0xa3aed030c99e897a58a581c24649622c6968a8fd81a2c62a2a8d93d304c57ead44b68e9e84b906c5475e2fb0abcf54949de27e8b0a63154d49718a5d
      ]) (by decide +kernel))
     )
    )
    (br 139
     (chk 8 4 2 2 5 17 (p512 [
  0xe91526c3f2fde26bc19150bd9ece4911f28abf4f127244de2aaca44b90951497589453c652c93f88dbe4425457eca53d53854e8ac90b92956364a7284d2dee87,
  0xd8f13e4416aea5a5c78afc8fd8c9aa0a525595295a9b1f33144e56cf0675893a63d66939964f4835f91b09b64ca53d212b19ae35df689bf48da7a324314ce3f7,
  0x94ddc2ed92aac9c8fc2484af294ce6961764a592568f1609f34b59c9cc25310c93e68b1313984d5d36584ad41c788b93163f0949cf7b199327b092928abc4f98,
  0xd74952b13a9b98b3d176f714e35e5689889d15537e90949cd7256849ae8acf43fbddf2b10bd9459ea5b134dd317d9291ee
     ]) (by decide +kernel))
     (br 145
      (chk 9 5 2 2 5 16 (p512 [
  0x4a6d7a28e6bc54b151531658f72968a88aa7e9b32deabd414a5b24648d765a96c52263c5054fd3640d963de968aac4f61453c68e64a7ea4bd43c5ea89cad9f25,
  0x929c8fd1ae963d65647cc1ac6a5d6c7acaeba1ad153f70e8dad59ea722a7b92b35d8a5a878b159235c8b44c9fa272b1ef4b589314ac5b09bbddae959157aa0a6,
  0xc94563630610778d1ec68dd6c1ea64a2d3a56a2a7ea074b121a598e4c6369b1217a8f164cac4c44c49b35c7e961fa86a36c11ea7ea36c928ef1ad8f13d6575d2,
  0x84ebd5154b4fda58f595a2d9eb522a939364853f95893de55d2a6adc15622cc8b26c9e9ee28afd434e254d32479f493a823153d9595d50696a9648ad98ad3abe,
  0xc4ddae9b7b8a09f27eaf2b3628c920a7ea6cc522a64c9c63c4cd758851a6e4391e5f859a1ca323e966b1eb2b2631b0c9304b64dd071f937525391ea215935dad,
  0xd16d3254a3c57a4b5523d53d2fd954593948464bf53d4b532c506d314f15e9164cc5486a7a3f53d4357ab143d049592735d7a8288b1f27e8a63f8fd3e516b328,
  0xadcdcc74cb05ee52c1e2997aa1abd8f86b996750f94b9ae5f89135ca13e532bd16632d164c878a5cb3264fd5eb258a1f4788fabd5898327a2847d7aaf49ba62f,
  0xfd2c4484a37aa845cacc7aafc1eeb97a91d78a6c5cab59e2847e9ea789ec789617aa6293b3ca5c7d929927a26e995e8fd1927e98e789453c4fabd1374557a121,
  0xd6c78a759e1e35b4c519262c77b8cf68ccb13652952f54c67ac91424e84f54af7455f20f74da26bd415fa2fa89af4f92268fa95e23e5390857eac5154387aa5c,
  0x43486a934544c2147e90aa54ad9ef50a397e51bd53128e9cc9d9e1ed27454cf4c562c10fd4394b4ac939ea789fb4709778a4e86
      ]) (by decide +kernel))
      (br 67
       (br 83
        (chk 7 3 2 1 5 12 (p512 [
  0xe98aa907ab3cf72d9f51e0b63fbd43fa43054cb2406ebf18a789d4315f64da0d9e162becac8a9231b7c91b275033c4369160da3f27a06789c41e4ae9923d92fd,
  0x219fcadeacf27284801946c57d93f4f4b09e2a50c578972b19591522a7acac918dbe43e93626d52194a113d3de1a3d5e27d2a48691354a75821a4b307bbd56a4,
  0x42a4b531824258a86a4e22d3a26c938e647d2c3c5
        ]) (by decide +kernel))
        (br 78
         (chk 8 4 2 2 4 13 (p512 [
  0x93147c992c789878b3cc926e068b1927c8f99885cbc44192e9cb14c989bec98a06959e226d2b898bd7a895afc8f325321ea909d45098ac945878c4d31415f6a9,
  0xda7d64895afc7d7ca647c83597f4b32c2fcc9a5996a5938f916264bc626132b528475245131f25ecadeb250f5638f933cea4647d26d9228ecf5f9152d6f59592,
  0x5b32c2d9972d1f4588b93d4b665afc7b9963a9929b19689a36a317a489060ca9120c48ad5fa7895d0
         ]) (by decide +kernel))
         (br 126
          (chk 8 3 2 2 5 16 (p512 [
  0x44347d6094a5c8b96292917ec72528da247d0fa810bf62a8418b2b3dcce5fae6122370922c64c0e8a4fd45064c6eef3d09ccf6eeadacec531c4e5e2a2d1e26b1,
  0x4d1b25ca5678a58914b912b3285924a49120c116b3a4a42c927af94c95923689a643ec97c7a257a44c89d1cf920d7e3e48f22cc7054d2e319ad7a64a84b595b1,
  0x94429ea22c8f1eab34c946b514a5f9670313951dea448142f59c982b33d864bd5162e4424b99ba63474d9097dbdc9e8f52e59e25641bd44af625fab2b55ec544,
  0x4287551a6c2f5927aacc13519f1a10dac461989b2e68eb1a
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0xec549ba1a788b3304b56286b947478b540af62a7d050a6cc525d7a82aa51211ac94e4adaf41d57b5907f1b4b55e88f28497649f44d92e11eb3284c764aa5eef5,
  0x9b95af48989b25e56a51324f51367a449583ea5d8ac93f8166611b57b092d41ecce306b20389b2d94b4ad6acf17256c929325a8955f504478b64b96b1ed36675,
  0xbda8ac9a088b484a34c8a95a93961c23cf72717a478bd3e97e0a33d936bd83d2c5cad626c7d2f6965647d4967e2f56b2b6785acad13236678cf3147d227473a8,
  0x8f12268dcf52d416124ca5c488f9659e28f1967c9328992b1b53d44d2e8b62b2411ea92cc9108a47a84a35e859d14a592e5091665a45924f50d0f6658fabd067,
  0x54789eacd162cc8f4c92d40d2ef727ab109920eb51629b2f4e2a91195953d16ab1a983db3c75479f44b47d598bd2d5364c92e898286d2d4a93ed13152f91e27b,
  0xa32c62aba5aa5a0f6b332d7a2f5374717b397bbe44f45b3d96a136b55882a54a5cc345ca332d7b8b926c3dd0d52952bd225257889b27ab5a9425ad40cd6a0f67,
  0x96bd58ca59635d0c52c57b27484f192851696bd9696d33ca512762c3486a132dad8584b6cd53984cac4b6e7278a8b1272b1b147d8a327ea962bc52d0fe6bc567,
  0x4b46c5ccf50d62b3c23e125fa4e49d093e847ac70955499488a09332721b033ed06265092134b2531b9c847996c502d9ea8eb99590d1099e9f6a3b1626bd033e,
  0x15331ca91f486a7ac52145c98aa524a969063060a868849f7
          ]) (by decide +kernel))
         )
        )
       )
       (br 61
        (br 107
         (chk 6 3 1 1 3 9 (p512 [
  0x4b4c93c45192f3f1622c52e478c52c6520d6c50babb45484abaf52c57b1b0f95d8b11da3627af91623b46cce15ac93e484a36b12ed2e1ac7caed1f13
         ]) (by decide +kernel))
         (br 93
          (chk 7 3 2 2 5 11 (p512 [
  0xca12bd2131b7ca07272123245fa7286a5d477e884b25e24f4839128f628adce4892652512ec3a9425d477899e7d5e94714a5cc242b91e28a2c44a369ca65f313,
  0x4c46746c56884bc60e0fe5f414fd25e061ae377717252a12192a391f8333c4
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 17 (p512 [
  0xf4f158c7c285fa7c8ad2e53256d163c5929d4b8fd3c478965a2d1c86a3656d476090725d72cf1ea2b51d41e7a2b51dada8e2aabd2c5e2c50be4259e58ca57f13,
  0x790926484d5c8ede4ab90a26aabc248bada524e532c92e642be46097a24ab649d097a9f232606cf0c51c5fa78854c2592b111b849f646c8da93093ed8a0e264b,
  0x995063727212516d68da063d5460fca38393628c1fa38b5af481936132f9ab99c789095191659a07073f8f915b13e8e45a3646cf92bc9c81917070cf83a3e9b4,
  0x532a0a127ca5c346177b8a4ca5471f35767acc909f24c90784d6c494f52659e58b1d9231c9732caaa1a9296b31c8f65bc6063c5654c54b22a2aec5455f2649e2,
  0xa7c8fd2c54164a6d2e33c7e992305327ca6d8f1b2f259962424f9628f13e5058ca6255d4531c28ca2ace4a98be4f15e8cf2f4b915d2f532f5aa8a4b46f70c141,
  0xc49d4a57a64bc5151623e9328abf537030c922536058a2abd264fb33a6cb31627c8965988ecf23c67a2abf9b8f12137f11d7e8ad15a54b14b16492c17b09789e,
  0x9f13a9b5ebc49fbe52efb28a19f1d7886791e9731dfa33d052128ea2a7b8cf32a5c2b52e8b0fe6385721223d2d7b679315fc3facd7a7319e5fbb86392f292121,
  0xc11829893ac901b3392eb118e4b9094c46ecf4dc7c325374799e11d64bdc52dee7311d7ba0acf28cbfbb8c93e43fcdcc7bdc7b99d36474509cc98b049fa3e28b,
  0x9b1498484db3c5f7a884bd53164ddc5e8c7658f53c6b612d31cb8b13e47a9f3391321f4929744fa3892e3ccb84af536f724a19c8f31c47a8286ce55522af11ee,
  0x1551312f4b9678f158878c5596
          ]) (by decide +kernel))
         )
        )
        (br 147
         (chk 7 3 2 2 4 14 (p512 [
  0x18fa51df25f5e21f4a964a743e67e83a332d4595b4b21a25ca37ac4c8ea3296a969c90d265097890d426ca94a2b1b0ea1b5164192e424b94548ac6cb4c4df2bb,
  0x24a83bc43d5825e5550fa7c9e2630cd7a1e35b58555968f966d5928a7d17eb
         ]) (by decide +kernel))
         (br 137
          (chk 7 3 2 1 4 13 (p512 [
  0x725d5d0c953936249f33d51dfa1faaea9d47ad8b57acfc4b936424fbbd9769587eb24649ea94a7b7b61ed6ad853afafd31e7e5de373918e13a6331d097ea0f2d,
  0x16b56c4bcf4c73e4bc9f21f2bb4acb5d1e1251e075d2127d8a75993a1769d6085768ebdc251b7c96b2c3091f684bf453be4819fa4d97747649eb4512e7c8c
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 20 (p512 [
  0xf53d4548ea7a62bc54e4b1e25f0fa2e4a90c489528f54f515569591e28a972649155ebd47acc6d69b12e5dab253a7e3d49d49442572c5122a79e8a7adbe6c72b,
  0x37284c2ae4aca525cab44c8ba8284bd5ed6bd8483cae4b5a4abd8a829c775915ac190bd42d97322a7a80ed62e496f94d817b3d52de3094740cc7528441a2d2e5,
  0x1b4b83c4977a8f164c25211217a9f73f0c74a5ea78d2d1b5391d1eb3d2d5477c8c516af94c5055f8bf4dcbe294bd4849e94916b5caf612f114e574a75c97a31d,
  0x2587d274ac97e2f4fa3f4d9154855a25c3f0bf772629c88303d39ac80daf4b33ea6c258914da2dee04bae97a2fd8c4093253a6e3ef523a6286322c4c9ea5694d,
  0x54bbc4f9109569722e5e27c91d27a8e9d43cbc4f913f52dfa7ce6d4e9b976731465fbb84f12c788c92aef1849f297109649f2c70529ac96a74dc6cb6839a7516,
  0x94b924b61526124e4c998bdc4dbedf34b1317b9094b5475eeee41cfb26e9aa0b6d2c682d85492124a5377e9f24de6b31a5ad75b0fb22af93c54e18a8e9d4424c,
  0xad3eb254e5a8fd18a40d3578d8cb1a3e9b92d8395ac923e416c6a39fa3255a9b0fda48c9b6ce6122929d425352f447eaaa3ac62fd8afd988c558c9b2f4ae8aec,
  0x3e51e4fc850ae7ba2c97258bf730c1314ad4b94e4c4bf6bbb852bc4ad3e4c960c7e97a649f21e2f78490998dad36fb1391faa3a6f6d5849ba8f557d848bf4ad0,
  0x51d7f41c98a1215d070fddc8e83f17e928388b2cc5f20e57b5af6495311e33d2b45cc1ec6bb09acfe8abd8971875fd3f5392e5287e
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
private theorem sub_5 : ClosedState 218 (0x2000000000000000080080000800200000000000000000000000000, 0x20000100007ff500000080000000000000000000) :=
  (br 153
   (chk 9 5 2 2 5 18 (p512 [
  0x651d4d8862f926f96b94135cf314a2c4f74d8c949891192b925aa4c248499a9cd66a6162c924636314576bbe46499a4b583054388712654d0e5f91982b364ecb,
  0xfaae4f52d1099ed5f462bef92a6afc24525f22bef96693d5256b84e5c9ea5ba34397f212bfdadaf1b0c9172f9b38c98f8c9448f97b8c9798f34157e09ebd0955,
  0x1262c53978ae41e2304e3397cc25594dd4c435629c87c7c97a65d131097cad2bd138bed7a48b12849b30f6754eaf6b1264b6be9e8fd426d6213491f284d4d5fb,
  0x33a6bdfc466726bd9ea62fea2d4d0710d84cf5762ee9621244ab29b20e67893565e2c90ad2ff855a53633576bd0b116c418b6cf1555cab284a4d36f92123f529,
  0xdb0a92aa8b11932d526a687212424895259f838a12e55315e3ecf4d8bf292afd4c35aa71f6195360da39394957d2d18660a9b1f15f96a3fa36bd2c60a0e9e8c9,
  0xfd4c0cf6747c4ed75d8aca8b5f0bf1d9996493d67d9c41e8b6120f4d45dec539491079c94e5f9e709359090c164c7c293539c88492a7f6697e4e4ad32572bd12,
  0x96699278c7cbf99307a988397f96bc478a0b1f505192268ca3e2e6b22b2bec7c83a3ebfcb496a0ec3a289cd65619ed9c26e3e8994e5fd7c5851996867514f18,
  0x3e8c9194353d04649cb4c192679c7ece07e449272d1e31faf90d51478c7d414648ca1a9e9412837f35e5a14cf333e3f6722624d814a513968f18fd7cae25b3d1,
  0x15f1533f9af1f44c2f4633ce3e93a269725b0730e61ec6cf1ae93d244769b5714d83a
   ]) (by decide +kernel))
   (br 143
    (chk 8 4 3 2 4 16 (p512 [
  0xd14e414f1a9ac5ae1fa9b15a1923589d762c7094dd367f35c4259a0c13fb34e6a761d2cc391957e56516c6535455dbcc788849f731272cfbd8acb3d5766d7713,
  0x6e66d832b94e19a5f4248325c0633546cf4d82726ca30e6b3051a6d9a97136a712e63172414fd9087e936b9335e212e9b2ef0ecfb186b29a9b32cb31662cd36b,
  0x9cd35151fa788fda9a12990a778a6a9c90967a9aad105566a620b45585865559ec1b1cac668b9b346b2ed9e1595eb34282bd66acd05109a98974d1093c57b150,
  0x530fd12e659260ad4bc259e4b2621434d305fa67866cc6129b0f17e982848934b9cc60898c161267b0eae32c9b15364986a71626ba727eded151a3849fb87af8,
  0x3c57b1875f47430f3e33c25ca28fd9e98a6ef7
    ]) (by decide +kernel))
    (br 123
     (chk 9 5 2 2 4 14 (p512 [
  0xb4b8975d973182c92b4b1538fd12ccb2ed8a0fda7a634932c788c3bf505a495a4e5974529a6299b2d7d89cc25271274e593192e657d73c6d2453cac95d8e9753,
  0x7a508f92127c9fe734960949293053f461a852d0c15e943911f645d844594ef15688299a6d1f29107360c66b5a1c6365d2c668e62b59e3f8f112c2626db4922c,
  0x8ad045ea442f52d82d847c9869399a84ca45e86330ec2335629d29e4d4a78ca4af14c9394ac7d97621c978c9194ae4abd039de50d4d96630d4f5719e619922cd,
  0x29ec5ab94529ea09614968b792f26358331176b997ac5b1cac5399e2cccfa48a2dacc316a0d98741181b5986b15e94519261d065a60d6b1626322ac35092d604,
  0x85ee4da30935ea92258c77f39865893324cb43a5cbb28a0cd3c68aa1cfa6c12d2e5d85f68a94d269e1fb5849af498a7226d824155acf18266b4e00ca164962a7,
  0x90bf5394a451bc460afa334c17e89726de27310e9cd7c2e6924f482dce722f4cf32e8a0be25a5eee3c64e3f4aca3ac9d253d2bdac1969312d4918d2e67
     ]) (by decide +kernel))
     (br 103
      (chk 8 5 3 3 3 15 (p512 [
  0x1a373dabcac95a1256a7266953137394d5255e884d65393e5252ab6196919314a797afd564524c54e69ea28beaed2b7cae4609397e99ac349c4ad6162c26534b,
  0x3b377c94f4c50d78878c35fb1511d556e698b46848cd4267b572368a9157ca1208d9fc974da276b2aaa69f36312e3faf6556c7735e93d53e922131d494335366,
  0xfda4d4d7344c3c4f99682e67256cb6e6b592d89ded27262334b9a937d7cad65b48eb0eb5d25fa84c6ca2a265cc66a26b0cb6f6938589fab4c252d8dcf42ed2d2
      ]) (by decide +kernel))
      (br 73
       (chk 9 4 3 2 5 16 (p512 [
  0xa2f651af49b90d316c25aeaa315815054a30355306aa92b52cdd32f92d2a0bf462843a4e4dbe4cd5e88765ac62a3ecfd4753116262884a1b5f5ad535ec55e31b,
  0x48a2a9266a5af91093e58afd1faad18ab952862be455d8afd5892b5252d11d628a150692fd4c4989fa84b357a1579898b4114a2958a504aa94ab4d5d2d64bf67,
  0xbbbd8fd42452be4f30b52c48490953ec2993cdf21fa928e279e059a2d6bd9fc7ea0e87789073cc3b2ed2ebd28a25d7a284b12127ce1d9acb95c544c59a18afd6,
  0x8872f4c37d93979e1c32425d927ca8461b1657577e852b0cc91923152e5faf43f5f284957425923f5255258a23afd424525facd5ecade32905061aa2b34c517a,
  0x5f254ca9cc54166cac8390da09453cd62fd05e9966ba72b4cf656524cb12db9aa6bd3cc54e8aabcadf22fc973e412e6795af4f34b464d4c1459ce05415eb1ea4,
  0xb590d5ad2d7cbec4e5459889bd14812ae54ae
       ]) (by decide +kernel))
       (br 97
        (chk 7 4 2 2 5 11 (p512 [
  0xecad4f15054d9b09192fd4297a3f42e5fa89d5c55dfa5554d6294b44d772d1e27e92b44c315fa89a1a3f52af65252ca5b069b16c78b02a9aecaa97679cb62a7f,
  0x438a7668872aecd315fa852f45fa0e11c629fa8735de260d275d8fd19a5ca9420f25475e2868fb52dfaa153ca44ade29692b5d8789390ec837
        ]) (by decide +kernel))
        (br 83
         (chk 6 3 2 2 4 10 (p512 [
  0xb172a518af31fa304b95292746d63497cca515033caeae8d90e145a5bf592204a7a3a495923e4c14cbf5e621c3f54a42ad6f93c4cd5885894af919b2541e2aa1,
  0x1f62c4f3abbe50512
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 18 (p512 [
  0x93248a9765b14612efd3e5623253a52d7617ec1a5acd3e62aa10b19597d62862c258219afd648669464d977093e67a3e62a851f20bb37be4a2a3afd8aaf5e67f,
  0x1c425fa4e62a9ec6c5e9133f51b588f91f32b00daf47eb24d67da5c669fa7c8c1434f94ea6c19d7aa394eac5e8fb162aaca592b1a2b83438c13347cc547ca129,
  0x25a9d13233b16528a91b4f4a7ac29ea2757172a145562f9318bd3242f5fa7ca74b9a922f48b66ac45ea571517aa4a2a959f6525152932b3ec4ae1373a98b339e,
  0xe26b118354d6344cd6c523660f1e4965a1cd1b9e90d4251b54c5698b2b59e5227b8389aed7a46c67147ab0bb19c4c15d765f8667304bb25765192d0a454334b9,
  0xa12e62ca4b1455fa3f4c52fcd717b15789ad0f83182669922d92d3f4c1334f125620e9b53ea6b58a5bc4cdc1c54359399496b95a7a1e27ea2b6b60d3d8d96b4a,
  0xcd7e585374bd2c5f9e63f4f13e52e1e69735d471b8a9093f48db5cc51f2a5a1b5518a26d0a6591b6baab3d07e9f29b6bc543f62a6498a524cb58bcca497a64a7,
  0xee3f5094b9af4b0abbe69298c6de6284bf1425c98a2ecfb44d7ea535cc6176972c43598c7ea5afb176669f6bd32cf32ba5a5fb1b9e87c97ebb3f4929e632cbd3,
  0x43527508d29732cd717e4bc54ab9f696cf46b927294d74294224ebf25e0ab1319292361b5093f62a974f5e6bb20e84996084b5e968dbf4568b15f92a62bc57a2,
  0x418cb26c65ac57e22693a5af9162fd1f67899a62953588c52b4c799652a6d1349d7b29182908cb63d275ea5b154b92b46cfd08526dfa78a1a65ca592055cbb4f,
  0x79a94672cc6f13279a6c2d864af70e7985eac4ce2f4b163d6693996871626291d414f9939e6bf2568d90d3c51b8a884af51b948bd92d1632cfd29e93ca515
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000000080000000800200000000000000000000000000, 0x20000900007ff500000080000000000000000000) :=
  (br 97
   (br 149
    (br 143
     (chk 7 3 2 1 5 11 (p512 [
  0x73a8829fb5713d635387ea630549b5c4ca4260a1218264afb05475ea534f54c51530460c8dfac71263068aa987312c9b91909454fd8e89330482906a93f652cd,
  0x56d2320684a52a9bd43ebf452a62282b9325577a8c917264a4dfb7d28a8485c9931d48c7d7ea846483
     ]) (by decide +kernel))
     (br 122
      (chk 8 4 2 2 4 15 (p512 [
  0x7264cd3c59e2b4a928652415093f494a82918cf829fb5508d3f652a0a857241cb695b29594336528295acf3f58a28e31c7e9aeaa3f58a5493750ae467bc63b21,
  0x28cd928c56793f8e91d314cf5e86299af128b09232c99882b68a63c245ec951346462bcc78c7466a8a9ca12c9508992aa8cbcd1d5c945494f346683290a55153,
  0x63c25394dd42788a3a2af1466460fef120b1914b1598b3c549e648d059c8a71932524a9cab3233f5e20a9789fb2398909a0cf44f5152b42657b3178a331d1925,
  0x41de3053f5473cc2f4b9536fa4c68b152ca2731579903aa8
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 18 (p512 [
  0xacdd9a41452e0a8e883c768f0303998f05528c54c48ed1e063050b5723aa1648b11294f5265e98ea5304496525fa7a62bcca4ac6a2929292a9d6d0752c75fb09,
  0xa932f458e3a43a84c113d8ebc450a724968e1794e8388f22d0e132c590ca4ab8456d283e1c67d5e3a41c2f2968794d4c4a5479288541cbd19ea18e91d9a8cf8,
  0xa2c1c454c5538f1455ae83ab47890764829cc77eb24f14c93729cbf66c744a507315e2cf49c843231550a06ab86f2943067b2518f15828992842c4eabd8e8812,
  0x48cbb8cb244e8c77e94d1934556652678cf475e22aa98c74c50f131e3a79bf68e4c42fccd94c74bec8c4a63a92881c757262bc542314949c422652369658aa64,
  0x735e7ab9788668bd29a5d962cd52a46fd8cc743c5290c2c2c0e263f440d4a83ac5610ad2074756cb952a7af107d78cc483a863a3f440dfac541482cf6464a4c1,
  0x8b3440de2c582c8c274fd66881aa6a4cc57256d3d08f33e074706d48d5a3ecbb44d42a74dc8298755e8e2068f2b49b63a6ebd0c75e931163033ee8e3ed9e2653,
  0x2966a14788c122a94a7af1be99abd8984a6ae639fa9fc4e4a18560bf63305206172c10bdd2e623054329173392525ec65faf3206067a62b92b57a81bc4456aa9,
  0x18b1546481833cc58217ac124d9a5f441cc7becc54f7899717601936a711e871e2c71628aa527e9
      ]) (by decide +kernel))
     )
    )
    (br 165
     (br 143
      (chk 7 4 2 2 4 14 (p512 [
  0xf1eaa3638c94551e3dca3548c71cc52a6254d54648e78d53c1440d8e2128cd64a9538f529e0acf1052e6625646b9eef5336321367b14c4b35cf72a647a9d9323,
  0x609769b28c4e946c70bd4e9124ca6e31d375191e23bd4cd0ff15a4dcb47d136f5325ae5f4b90cd253dc968fa7
      ]) (by decide +kernel))
      (br 145
       (chk 7 3 1 1 4 11 (p512 [
  0xe40e8e31af150490a73051eb1999b243f8f19987ac55336b9634ce4eff24a2b763149cbce490ab60a15311bf55505b53156cd6f5cbce63251ca3abf9753e06cf,
  0x4c9fa6b1ec1ec9b789033d4a4d167226ec6f72aaada4ea7cccb0c547e9163d88ca921ad1653c15e
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0xfaa39eb2d2a53a147852a5632963886a93091318a86b62bc44b61286b248c91264b1c6289888f4756de286afe4e21b8f06b1edea7887ac557b6baaf4f49e66ff,
  0x3788609e222d1e5fc540d7153f91cd77ad1c455e20fef52c5574581aef14262a674dd6e6e22ca38f6106f50d6f14d8a6bd4a145c54609163c512325053d455d,
  0x456b7313ee8e29a5ccf550a5a3048cbd57b150515d952325ea3d57a292fd96ca426cbb3ee325ccb9a635737d1dae1aef5424cd047aa88335c54b99f61acfb5cd,
  0x21ca4ca47bc2498a8a7bc0c14e45c65ee5c9e284a4a62bd43d52194a4e92a132d172c2a9ab4842c65ee93cce0ac91192c4c52fd03426521e2bb20c58afc45919,
  0x981c8458dee3cd4e4ce432503e3066a52ac64cd35425e71982bd44dcfd3d68e40c53912f5334525fb2149c4fdfa7ac94429eb1994856d1e63c343d6b719998c7,
  0x6e8693aa526e996090d62a2c6390e2f5292353a4a58a3154ea92122946794f093f6324d54121acba9e4221a9bc8453a8f4123229e1aa194ae5e60b952a6a19f2,
  0x7a42c142f652a9a428cb3dfb09103569061aea5265372422754a4ca9c53a1c33d424e982bd4a486b1456946304bd44856b0419e12a167843b053a4358a7b19e2,
  0x98ab763525398293149449e9a4c90e496528694724a56e1a7b19e8b9bbcc798f73cd769b9376309bc35e682a3339668a731492a6329182b924b4518a495294b5,
  0x21ac75884a5830d485724a463af632f31e2ab9820a31915586bc47bb357a4a44a4ad67c849cc560649cb1a4ef14d4b90f163aae6ba6b214565b0522a96a721ee,
  0x5ec55031475ea2a81a72fd13386a2a43662
       ]) (by decide +kernel))
      )
     )
     (br 125
      (chk 9 3 2 2 5 20 (p512 [
  0x68674dd9f1d78891284948cab95046b90ef17e8f333c1aebb7fbc5051e62edaefd60cb464ab626a1cecf7309cd1ee6416a703176516fe28aa58ebdd4e56e6f1f,
  0x4e3c4c99c8c949ca790a6450929142989734757de28f8ec0c21cf727a436b67b887a9a6f612274126f218485f8ce6b919a9a4289bfc8ca26334b92c25ee32a5a,
  0x4348f52c9e3aa1272909e28489321229d2721d92f713f515495390e7eca490893648a7335327eb153d8289ea8e90a52425214a69aa5242cf0f1335312868efd1,
  0x93af4a3ab623dfe7b83397ead93f94bfde24a59f14f874fdfa5a4f10f7669497e922a52e633ef74d0f1988f167ce47ea129b9ee494cf53d1429d9a7b9fb210f1,
  0x3093c42fd9affa4a4ca390e3fd9a788679b85accf4721f0e3c5051e3297b90519d3711da390f7b2527890ef7a2882a1c60b5e7e3fcbf23a2fe527bbc4c53cd05,
  0x8cf84b160a7897356d27086bc4b184a527e8f18ca942e5e2cf1095299f210f782a1b318e86730662bc529415fe485393348f28c0db0564bf44348f205056697,
  0x33450592fd0ae99cbf66c2435dfef121a7f9e327090cfc90a248ca4292cc48499ecd0a7d6ccf9
      ]) (by decide +kernel))
      (br 181
       (chk 9 4 2 2 4 17 (p512 [
  0xf0c184a2a05847532fe19d275d9ea19c4745a3c21c8f35b1e0a1fd152aebb24ca709d2eca7788f184a3c5cb1e3a11c08d76671e27e85d91ea5ab9fcbf31dff03,
  0x8aa2a127fbd4a16494709d78894ccd7a9893553d431518a99d5c2f56929de3450c5456627a9e3398ec4c4888f3c57622c16494a3a72fd3d4d63362624e8b24cb,
  0x5eb2e41cc799af6ffbf81eeaef1284bd6b8f50fa5487d2a49b5e9ea49cd717a7aa3c60a2ac72a4ba2147d9ac14588fd6b8f13f58eff9c8871e23c4fdaba74c51,
  0xa925fa0e63dfeb6ff0a4bc4fd19a334bf419fa56af4a0a529e98aa2bd60a266c7142a49ea6712999afdfe0524f544bc54f9489bb2bfd09a38c749cb295a7ad54,
  0x6ca56c6b23a85232bd2d267eb709abc9c11667358fa19d36555475f93f6381ba3cc2a2ad749f2e2f4f520e6b98e9b21264d26fe2aed749c485413e9539f1427a,
  0xa62866af49ed6c8ccfe3b7f4a4a49ae23a6ba9e5c3d6aaa3858e429492964bd494d160b071ee139ada2b0533c8323aa1139adaf482a3a4f59fadb34ada0e50b2,
  0xafa331d03e5264
       ]) (by decide +kernel))
       (br 93
        (chk 8 5 2 2 6 14 (p512 [
  0xd97c8292d24c9e31f9f4b46e31ecbbc450b24ce8f1828484cbfd2d78a52d711300c226268fc788fcb91d6bd5c4799233c9c669821ad421e76755e3e78a9eb733,
  0x9e0a1fcbda4f05678a115fbda3c6698a0f99e5ecf14799c23de2d70f1379063f450a3f5b47a9e3b1319e4fc3719ccf3cd05838de3f9493cd4e3f489a9eff6b8b,
  0x31304ce232c16b8c13f8bd28450ab66729a9497b96b5c969fde22e42dbc43265a9fa0e4b4bd938adc9cd711298d5f568f15b555fe7f0de8f906334abc7d0347a,
  0xde282c754e41c67a3afd3c483a9d1f7b2127e93626449e0ac922a8cbf51e324424fd98a4a9b3f8b9c0c52a121b5920ce3b2c6b9c7c3ea8582fd53bcc8ab0e325,
  0xa10765f1ac51e0e7fa4e82a3c909fc4f545525393c6a6c183b41c75133058ea9c424fe4a47bd4d571fa53
        ]) (by decide +kernel))
        (br 189
         (br 148
          (chk 8 5 2 2 5 15 (p512 [
  0xdbccf720e6b282969077aa129b99d1c64a8e7bd4c8288aa4e7213ac71fd7354d078e9e62d2bb93af327279d5d5327286c754e57d077b8669eb1d3cc7ac868f03,
  0x850e7f91e21d07192a74d8accb5092b66794ecd1eaac98af11ea7894e84b26265a45062683d9d5f20aafd3e673918e518a1314f5b9aae2328abf498992f54d82,
  0xe3d54e9b0f129cd63d54d5a55d515570fef1136a2a9e3b130c729e9e0beb615b53d9a62c1cc77986353707475132275f292284f58698b4f6484788c5bb3ccc4,
  0x3f4abb3463a3c5885e3fa1c4fc8f43a
          ]) (by decide +kernel))
          (br 137
           (chk 7 3 2 1 4 12 (p512 [
  0xea0aa090547559a791d416663d59f5b0f58e992accfd8e31c2340cc5b3dfc29c8f26662cb5e27e85f0ff8aa7a8f0bc7ea1cf63146493162c744cde264bfd16d7,
  0xdadb160a182c77f87ab243c58eff99ce498a2a3f8834c58e1fd39466661e264b1c8f53c743d63261d6520b6719b4f0fd91d6e72cf27e2fc760f9fe1373333c8,
  0x12d4253f24653cf48c9417fccc9e83b247151
           ]) (by decide +kernel))
           (br 129
            (chk 6 2 1 1 4 12 (p512 [
  0x12321291ab5214548ace463afeff2aef30f100dee172f16390947c74928f58a99a7b8f12428ab363aa7212909093d63a609312c5ff471fac9
            ]) (by decide +kernel))
            (chk 9 4 2 1 5 16 (p512 [
  0x75bcabb4731dfb3922aa4a1b2d18e838536f3074d83c4fd31546f73fe3a41cc742482af3196491d425ae1ac7b192ce98a6723ad71fc475421b91ec79ccceb753,
  0x3d6794756e4679c663b3319286883b24f53c47893ac71e2bfb5dfe10a54a2aa70cefd3fc99a729e99e15a4f31de30722aa3cde464753d5a4454ff3c91e284314,
  0x4958ec392583d3c83915495094dd1dfe4fc9e9ac7a97a3c67a9ca6c17af735de264a7e3c4f79ed6c1ac6b94e5653963d6dea31d7b4f13f18f5b22d4a25b4f4fd,
  0x1624585392658a6de3251ae21cd74e98a49891bf543211e68287ebcd05bf8939e87e9eb392475d5cc659256c456b69f98a8f078c56b63c67ec707ac36b6d721a,
  0x583a8ecd7987ac1c6798e9b15b78a3241ece24cbd62a449692d10d4dae6faa298ef301653641926ad78a337f17a3d54591927398283d559ad959214f54dbc541,
  0x8f473dd36bd2faa294543592315fea10f1ad8d5c1d0d679ef2d7ec8c9c81f20e3f43536464a548433ca74d91641c2460c1c4d8aeb04bd8698a4268afd242434f,
  0x4e58c7b10e8b62bd44395b59d9e539317ba2acd8287bc143167aa39457bbd4a14844391622dee4dcb5922b5391e31d3fc26e9aaf9eec923a1ee9aa088390ecf1,
  0x7243507568a698b5b7f851d729fc85198e8246c63f435151ea9689b23d7a66a331d26e3f98aff788679828a98b2d0fe6390ebd0bd78a8a5c8b9304ad678672e5,
  0x6490941e8e9b23219d3d6098a5c83387e3b17dfa4359a18ac951d0e334b9464c9478f52c45390ecf51c7a9727e8f53350786c5467a3c232f58abfd375b2324b6,
  0x31c83a4221cfe0fef5538a7
            ]) (by decide +kernel))
           )
          )
         )
         (br 153
          (chk 9 5 3 3 6 17 (p512 [
  0x8539465eac78e8a998e8699b4d0c74394e4789cbc51942484c853631cf13dd17051573f90747bfc4f5214e4cd82905565094869b1d1ea7ea1a4b6428fbcd938f,
  0x49c2cd47aa4e7211e9c862c1509ab99d972424549b78b1dfe19c8731c868b129e428fa6c86887639fe6b7994d4d5211366691654d4ef72ae3d6db9712626d7a4,
  0x90bd63a4243262690aab053cc44e7ea6a431d1555299259d1d556fb19abe5c485e23c4a97a99a2330710a49d54f7458aaac690a12f130483916cd488f51e25a5,
  0x119a49757adfc30367788f5a491ec98288f1164d8bd47b5c42693277f8d721c8a99c7f0b190d2484af441ca733c65e649cf70c96b8fd3cc9b538f78c8f74fcd7,
  0x27b9077ece414f07a6a27411493d60a3f5e71914e3f9195888b62c259219a1b9bc7f31c639ae6b07f305ea7b29a29c9b82992f78fdfc2830d465ea49c49e4739,
  0x23351322a1eb157fa1af120b1948e8246478a1a3c553b38f11ec9366c1420b2378a12c09271d0d74e8f16094184bfe72435073fc83a4f49293691054355544de,
  0x363a678d749e922925091d67d949eaaa9aa2abdb480c75ec363af115382a3afd05eb1ca78ea0af51faf38c9192d30547482d244f63b531e68ed349ea9aa4bfe1,
  0x48c82bdd071414651d5d5eb6108b6ba0eff282f1089bd53d4
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 15 (p512 [
  0x3b15789159b9fb9f7b93d2f48691d3dcff21b495085650719cd68f31d7a23c8e99ea319ec796bc64f2311528e3a0f54170339cb919cf92d0bd1ede3979393753,
  0xf867d9e8abc48e99f211e290a3ec929b41968fd2943d50e3f9074154e7e9cc1fccf3587c43916c71ea7e8fd4383e9b81f24283e3d774dd8c20b8148563475192,
  0x29d6262cfc6289b4151d7898e4c63e29d7efd31a5863b2d2bb2727309abc4c1323fbd58a679474f49e98b8f5fc3f5ea5ebc672116ff1af058a85398f19325318,
  0x9eaba334f59a8d72629e9c4f55287f35c8f136b10f6c57f9921eac741c7a99aa731462a2b5d3263a20b194c59e19a4391e33516678d61accd5ec164e28e629f4,
  0x5079ba6c909198489b99d056691f17a66a0a674d9210fa60bf47a9fac90b97a9929b53d5cac9413065a0d731c877a9fac11ea96ca62a1ea66ca63a41cb190cfc,
  0x10719d371fcc717263a8efd11f64a3c508d26290a2823b19c7f31deaa712d315fa87049538ce2f86e33cd719c3e1fd5d51ccfd38c947867c2
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 73
    (br 88
     (br 127
      (chk 8 3 2 1 3 16 (p512 [
  0xda7f57165ada7b4199bf415c9726d770302ba647d1d94f2253d359333f5150cec57c84b8cebd12e25d72997886f2a4812f47997d9a19a8abe463bf448bc50f1b,
  0x684fe4a83a64a31764d9f6389478f21a56e1349177577cccc1fd965d92e2b733948529fc65a1c239069784bcc5692e438c76294741cc518aaa9e2bd47c4353da,
  0xa5a3878a0a9732c87adc9c90897485f22b5e33f24e1d93651a0e0b71f4c90e414876291f4545f3ec8aa3aa15e9292640f729244834b9770512e5183f4a55b096,
  0x265212b90e7f1f278a5c4b8aec26a7870
      ]) (by decide +kernel))
      (br 126
       (chk 8 3 2 2 4 17 (p512 [
  0x55f94d17af914e83c15e29b1724e9e2604f1a998ea2925425195e8b94f525819091464db348db14419124b8b70d18a86d1466c0de626cf1334ada568de05f287,
  0x4f8d91b998a77bd5df24b13383907519ee0c945bccf92823de663e6367dd3d2e1f3072ee99916975f97c3388182907204916488d97286e05f249481334f95391,
  0xc721257bbac619d9a4b8839fcf719cbf2fa92d3e0a142c7116970ce38a9c29cc7529129f92ef318e465254869f0564895252a51f44656353d3d95aa629aa2cad,
  0x18ec51f666bcc3357af90ce31521336caa0b24458f36686b0fd923357d5160b572129885ce56bd916
       ]) (by decide +kernel))
       (br 124
        (chk 9 5 3 3 5 18 (p512 [
  0xe9f42125ccacf35ea6c2e5963e93acd4cc540bda7c752962a8a5266628cc753ca718eab937332ee1a4363229cf1264b510e93a324daf463b2c8ea72aacde2b1b,
  0xc948612d792864c85293ecf18ccac5a909494b526c5c9f57a4f50546486a4b452a42fe6e2d4851fd0e6bcac3c542f76585ebcd461b46294f21d7a4eae495a128,
  0x32284991f4d70f6bf95dee9b0a72646725dae4169e4f559b1907424f33c68a3c67e3140f8ce798a95acb565c14fb19266c26423c4515e29494fabc25212423c4,
  0x5e8fb20a992959a324cd5a8ac8a393a7efb41de220e82b2dee19666c14fb90c64788875c94e474bb51d2926694943217981f1fd217d8949f65c99a90c247dbc5,
  0x666c24f786ca49498e55d523ee4e35cfb1f6871f65dc9cf75e8d778884bcc35e92abccc7893b3d64c949992510e7ba24bf659338391d2d499b149ba52cd84c84,
  0xc25e9e6b8cd2665ee45817984b83c24a7bdc41a0e458bd1ae8ea8c99ad8d75d9e609978c250d7dc9c988f39ea9a4ccfb193604a53358a5cc25078e9070bd49df,
  0x4c
        ]) (by decide +kernel))
        (chk 8 4 2 2 6 15 (p512 [
  0xda6279c342b4b995a1b292624ba2a9d24254e1217cfa94a049c99a5692e3eca77b8d3bee4e254ad102cd49612c922a22b0949484d055a16131b35254cbc5af05,
  0x1541d9642499242cd95a06f14388fb56ad19cf31e68729c9910e334ce3d8a55687f65a0ec907b7b8f71f55a5390d8390947532f14d87ba7f494d41dc844baf4a,
  0x95c1d922950706b5c98a97206bf21245b341848b4b97caa939869072964a9e8ad81c9de224e42a12cb25c49c7f6592f53106c71f64b8b64594e32ca728ea6cd1,
  0xa5d5a65bc4519094a5ee22d2b2b4629ee7d9464cd3c5d8c555cbd0faa7274b9275388ca074f49cbb24e9707622c9d1ed274b8bead172cb10a4cd2256e92658f7,
  0x94ab44a5362949898b29434fe5c88b1023f8da45b2c94a1a549029b43a36435334a45cd944ad0645a94959ae41c552ef307f29c84
        ]) (by decide +kernel))
       )
      )
     )
     (br 90
      (br 127
       (chk 6 4 2 1 4 12 (p512 [
  0xa8e8bb47f02a122a4354b41152848a952c845051e8a90f1908ea9572142bd265412371f8ca62f51151230d66933047aecfb27666555198da85315ebe48a9fac5,
  0x9917756e9
       ]) (by decide +kernel))
       (br 130
        (chk 8 4 3 2 4 17 (p512 [
  0xfc0d9233c64c0d8b31232bd9165d864ae49d7d8c962919868f529532274f32ec90cc50d132c5839212322f4c598d4dfa119669eacf5686394ecf14e892963e91,
  0xea9d192659470d31d8b211725298ea2a1a18e992a545435195e90962d04146cf7c88cc251524efb24b035e9723dc8724e7b90e992a72510e47d324860f2b1768,
  0xf4425925ec645c8f71fd967e895b3ca71cc9b4255a6387331d324263e324999633ccc98f8fab919e799968fc359a15acf132b0a1aa547c4ad9ecd7a8cb33c439,
  0x474ad9ee8abe42e59e3e593091094ca
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 18 (p512 [
  0x18e8f31418da725067f5b3dca0ccc398be19e7317d8a54e8e325ee53e675710ea1242a0cb5f2434848f72371d455f2a108f21b097c9eb411477ccc4a0b257afd,
  0xf58485e972a15062a998dbe4336b2a691f46c45c8592264c94ccbb26aa1242915061253490b25418c88b2aa6698a5b483d54c5648c5326132119a8aa848d9f73,
  0x5563a1ea66a4ef3a0af62a19c8532c8e972429462853155e12436329692d90b3c6289665936334f553aaf3317a26c8733cb9296c2296824b5031526653462c74,
  0xc666618e574cd43907a7b2c285415ea6c515098e99a90a332b7b87992595bd4bb4b466a8250a944951979aa67b8f3424cd29a40942b995a6426591958a984a4e,
  0x921283a64a3678993ed8b2118b27ad85e94a40923271124b4fb50923090c24e98a5c8a196aab0717741172938c7586127da3b2124296a3a49d7a49dea242fb66,
  0x73141e72c920e86a66f31ef198ebd449d1e6797b3ecbb3148549c7d976628c53aa644ad9e15d768f1f6a384865a7ef38383cca167c640e6c52463b0907ac251,
  0xe99240c753121a43503a089918ea2af4a514295c9452a830d22b27848505328691ab9908456c309486362cacf2251504dc554248af45ea66648a52f49f0d8c82,
  0x4aa649ba36868874dcb946d32a111b435816792b4362a8122a43702a52365ca1a49d77210cf62841b3e425
        ]) (by decide +kernel))
       )
      )
      (br 100
       (br 141
        (chk 8 3 2 2 5 15 (p512 [
  0xb8ce25d9afd3c642ad1fa2b59a5091918e4bc35031022958a6395afd799093c466ab4669ea8f0c54cd425699afd8e8c70f536a427eb147e8fda790e47ccdf2a7,
  0x2b3d5fa81a1b4f4b894bc4f593884bf4869facf9b8a13d58f1d1377d9358482b8cf370fa8710b276284da9e84b1d5799be48489749de6285294ce3a19ccf4a84,
  0xfd1525c943094cc7ebed1929e294a166863ccd0353dea284bd2ec5c94254a525d92ecd3d45db1612f32127e8fd4245f1
        ]) (by decide +kernel))
        (br 143
         (chk 7 2 1 1 4 14 (p512 [
  0xa659e6415124cd9e1e64cae4ad539333cc4499c79b2c84a3219f092b60b2b12e33aec964dcbf6310daea8221a82d7525b184654efd263095065623a84d6e66d7,
  0x721a19c89828abcce3b5b1ea798fb82a3284cc426666cf0fd2657256a9c538a719efb5044d9e62f9eaafcae061e67dbf63225640eae9bc76137718e99ab695a0,
  0x40d370f64499cc
         ]) (by decide +kernel))
         (br 83
          (chk 8 4 3 2 4 14 (p512 [
  0x523411b29909e25933932479051e221a8e869473ee53215055a25c019093395a8b1b44c9e286c858a0e247a34264b2219e6c546444ab502484cf3dc4dc0d8efd,
  0x6bcc20aad7d95d51509958fb49c5c95b098ca3c33932478249128b33c82aa55a4ad8f251212127accd3f49eb625a0620b2121290c953995c1c164e62b87d8d6a,
  0x2b2246d22c147a8b9314665099b1d1ea19af13d440de27aa2e3a3ec1d59e78aa497076314e636895a5d3f8ea2e0aad3e44692748572628f940e1a12e45ac3055,
  0x1214641e4fa669
          ]) (by decide +kernel))
          (br 153
           (chk 8 3 2 1 5 14 (p512 [
  0x93d5273c45c9e27ac152e10990ab49d284bd494fe1e67cc241fd36a7bd410c9131c8f3e4cf3dc9eb649426df3090f99aa8265c9ed61e22f4c2f93f448c157707,
  0xc278ab4c70cebb92c847aa127d848c14f5938cb22ca912ebb31c4d91e42a75f212f612b6b5c9c45a1c63a6c938ce4398f21678d71f66bbdd1d58e7f190f95c8b,
  0x829b427aa4a5c8978da596535f61f665c25055d88ecf5493ec82b2c21b054b99e50ab6b727093d55497d8cf0973dcb926d5b053cca78f6fd8696119a65c36122,
  0xd759c6bbf4b4b354f07bab5ea7eb3d050cb8687c916d74154f9e96135caa9ae9b7dc744b4cd2ee127ea0a0d78ea8af110d669faa17dc946399e848bd25c87212
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0x199c8189b3ccfb3392b3ce0e7f2528194f95a5d7614a959765485da743ee3a81a5b294ca0e2947d4255b050b92ecd794856cacfb4de3afd06a438f67ebe58b21,
  0x4eb3c97568ad54c14f97b82650706b4ca12a513281a724ea6d723ec4ddad6d2a50956c1482a1241572cd10d52a0a35c6059e819424ba8e96a9572fd9487d8a14,
  0xa09f6f7262132bd342b92b59f0919e4d897b1aee571909b849323f4a12b6b59f67b2122763a995c95b26c84cacfb56865c352b172fd1fa819574b46740d4a294,
  0xe9b53d2b84d1d0d095284fe7ec1c848f367c9d772512e424fd67a5242531ab89751ec62c2a0a637b2448488933dfb391ae98cfc65c9df656d91504a7aba25dfa,
  0xb0983cac84a5a5150998a822567db3c9d31494bf5422064ad073cd8e6590962ca426df6639093c656cf18a82a0f3d5490520a1971d7899a50a83291e2c55680a,
  0xeec6b94a4c740de727103509ea2ed8a04922de2669fb3f172628c50fce64dc0c678da4bc253212a508a55cc25962c250a5c65884bc4a14bca4c52127ab3d5a27,
  0xe9f6cf14f7da0698c1463a127b8be45976252bb4d854e8a7335ca79fc2ed4278bf46290367a644e60a26de23f542ad7dc74212cf31c82aed0614582b2cad7d82,
  0xfd2ae81c248b176fb1037a9167
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 103
        (br 86
         (chk 7 3 2 2 4 12 (p512 [
  0xb0911f34902205fa4c92a26c96a64a74adea4152914a5c847408dacd256a28cd8ea0ac584853ae462c249954c84828a948942146420a74da9f3314290cadeb19,
  0x3d44cca77ad844b8ce4d8b90bf30932a121a79aea81416c24cd5b3cc7b94e9b3032b7a9f
         ]) (by decide +kernel))
         (br 83
          (chk 8 4 2 2 5 14 (p512 [
  0xc91ef53c479a57073347899b1b23a79bf5721734250d2fe3a99c6c4c612f320b2babbe41577c8f98ec2484a3e78c5478c1d8a0eacd3c61a11e79b14b941e0aa9,
  0xc590a4448bc48d8b2244592364b788c5336424dc75723152118e7a99a99204484fb62a4612fd1327a9493cc6b132fb24225cac285294ce931b20a816284890a4,
  0x2781a0e132f12fcc57d83cb347899ab986c74349274690a8391e4ade224284ae495a4a51bc4fb628a366c1494a3a4b9394158a6392931445cc4cd25247d19988,
  0x20c03a0e7da2a484439332b21b3984b15191ea83a1ab9043cac8b29b1926d725fbcc1b59a46d
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 18 (p512 [
  0x24309f7335caf45eaae23c79a56b91a479a7273849092f5312863ac5157798972658a4ab3484a3a46d724a99a336432d027b1c9991ef721d7a2f4f766a6df2a9,
  0xf645ae5e65188710e9b076478dac52e421c8f11eb9b0ccc5c8764c93721848bd105629722e63a10a9bc6df64505f2e43b83a3a5da2c9978957125488f11e68dc,
  0x4baab1b938b1cad5b2b7332b72783afc2fca51e6a1668a57881cde27c803a864a8f262fd7b89d2443f8bd17e5681bc60e08353d2184b3441de23c506a533aec1,
  0xca4f30f54cde6096978dae49f8c5334e2a1084cae6e358f32446b16e36994392b3ec0b8f6518f5a7ac64b1cc798e6258d63ce3687238426b73325a789294b4f1,
  0x3848911ee84c8532f51367da36f124226d9b0528e2662a4860a1ee48a6e12f90f3849f28ec1e56b903b358c618a529461f1f27ad3c95d8c961647dbcc7b3987e,
  0x7bec2fa4e7b04c98e4785dee439e69b2b76b99858cf326eb73340e0e4653926cc992266bf4216c29e936f11194e9361426526e3a13afd42522f98d88f1e69b10,
  0x2844a32b9becad9f74f08b7a97b56c66a1d4309798c5334f51f678a947a8a5275f71945494917031227cdad3213c7523a78bdd5331d3656c4263244879b34fda,
  0xf61067f4c92b4760e7989907f508f398c254a9b1093c4f9958f617e663c4f98d843bc4f97d8793c41190e39a647ebed2a3c44ea84914dc64244f17d8a7a32fb5,
  0x75751d0738ebec8d9f733091989e24cd1b21d461ad1b3ec8e9e6629eb270d67da1d430910e21d32489273cc21e12fb24b2b0c584c6c8d89917c7d95c5542f91,
  0x455
          ]) (by decide +kernel))
         )
        )
        (br 127
         (chk 9 4 2 2 5 15 (p512 [
  0xa54a525417e9230909a6691ba0909266fd5091b554b4a36a14dcfb5ebe424843c6e12555f27acc4338b9555275a6b62a4f97da0626661deb1d244ad8dc858a99,
  0x999ca42f4a58e9ea7ca329d08f9ea4a0ed5b99c546597761df6a985da5e671f0ae1dc0c488ae2b4b9172470aebf4b88f3389743c6d9a2847522acd22a64c8f2,
  0x92ccc8aa62f309b575e30327278a127a8a7d55318a8fb9e854aae9731e664c53355498c55fa3d63f1b5e8f31066735c4254a7e9e33d14aaea0b3314990952475,
  0x214fd53c8c9fa42c549091e9d0a14bc7de62831f23c5dc0ca6bec31aaa8ec6de251c96c9d3f24e9f93f5dbc51f14f2863a3e47aa862a4263e09b5da4ea1244f5,
  0x6f9998f91768eaaef119a5d9fb1921c9497e2a69f93a51bc4f94b90efb19a7a887262853f5f34f0f13f4d65f8f56387ca5cc7abcce36bd0ad8da06485fa4293a,
  0x383e9388f2a69ba5d3f5694751bc5f626cfb1767e923090bb8a8a94a50941d15b2af655cc78f8bb41e72f110756d76146a13c5f62ecfb4887ea84f110a78a453,
  0x79aedf6548de9723c876688f282314b93d6b67d8cd84a5c789eb2756c6c8a9fa8c85d9fb09466b613709496061770930e9fa4e4b451c9e8e9e88f316a6adbe44,
  0x55d8849e2ad8f85dab67da3e23e12f13e6661fc8725c8f7987dbe44b996a0c2552cd0973f49b5dc0c788cb3c5f6474f3848673c4209e31d3cc4752d63bd5720,
  0x548874a6135b1767c996fb142f323e3c4cb62a0a1f6f13d49091f455e2ad07aab6b7079985564333798a13d431462de6423c48f4247d50ccdfab90f156878d35,
  0x12922a8f9f2
         ]) (by decide +kernel))
         (br 124
          (br 141
           (chk 8 3 2 2 4 15 (p512 [
  0x799af49ba4249e6a7a87321dfa23a62becf507326c872457a78931314f366bf6523d51d1f67ea434f998bb12e4fd4dbbcac7aa834f07326caaa82595ecde2a99,
  0x6976314a14869f33079a567aa3a458483351d95a727ac25195565243486a56629eb098a8535414e542475e315244fa11f2755d762fecb084ce50e4e51d4db1d5,
  0x554bb262b0bcc0a0cc6aea4bf4f53ed8a3f59b291e21eb613c47d6299aa0c547886b32d8a314cb66a1c7a98a6
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x3a4a8eaaaa30ce6593f1b42b9af470e6a0a8b27478a12252ebb1e225c87518dac513d4364e4d89ea1b27566320d726e128ca8484a464a49c50b5c978eccd7afb,
  0x657b2b18a1729bb161290a320da3c4939e2bfa499642552c50c5938b996a74133496299aa71e63993a4c899424f3628cd78aed4a11d5fc9d3f122cb434a2c949,
  0x1cd6384a0e18a9ca845091f6b0628e2732771f4f8aa647eac22a54741d42322aaa862b255043c63a13279a862a3c58a7d122a08a9ad25dac6fd454f14c9153ec,
  0x5e23f5573d48a93a9932e42c51321330545498c257ecd13227e90c65154259a4a46ba64486aefd41d8abb1214b921505725daa54a3f4913c4c5152509e71529e,
  0x651e2a9b5e89719cb93142b6bd4c9e72717a25cf35ca4e2e51f075dccc7e8fd3d5215c93a5f9312759a5490713a3f942f53f4469fa12e7fb091538a829886bc9,
  0x729e8ea325188ab1d9655519838f64744753935a8e4f5b031d46a3ab6479ee4e83907b1dac4396c4e55594a3221282c9478922435431d12235d323ec65ee185e,
  0xab21504a11327ba0ef10f31ed1dad9eabd8434f245d6d7b539962c2a09c4f154b14539e6cd5286110917d434f0c72e4a58a8a1505197bb5c4661a8291983a2a8,
  0xa3c552d46483aeca0ac22e6525d96935cbf04f0b8becb2ed8b7b01bd8b618ea3357a788aa42ab9ad4f5b2428489d53d49668659c481284a76289d4758e147b3a,
  0x8aa4e338cb284b94baec0c3418a9094b52127519233154c8a53d42653fa0a43151634a68ebb10998899a0b14de14ab91194c93d84c548e93d8a85f7eb17463f4,
  0x8a98a315337328e4394e9b0b9314a128a5caf4998ab2c3f8571fe8e
           ]) (by decide +kernel))
          )
          (chk 9 4 2 2 4 18 (p512 [
  0xaa7a86b34285318da5628e7335dfa29ea14c4999964dd044c8792a4a35ca1a8d8cb46d2ecd8a81fc9750b357709152829fa146fd4c8fa2e493a8d3184c657af3,
  0x8d8cd3151b7ac557e24e53a9462c1c66a5c47862bd6531517e5cc6d5a0ce9395d4a52e25e36cd5dc248a86392283d85414c58aa90a1485fa82c65321fa28cfd8,
  0x8aa3eb0a52414951ed29455fa335033f495c5499a751f14aa77ac84279ea49d1b23c478cb93936315298db34fd19b2119b1d5c8cd19b1d19a62c6c66c944b90e,
  0xc94a42a7253092563da2d42f55c87f25c8f19c31a1d9a1c4426c2b94c443b35521eb612071f19a7ac6c28dea7ec5481a72938a1124bb29c8e92e8da2acd7ecc4,
  0xaa49995284a6213651a66b92525c89b41922a966c6446e4e8194749d424484754ea12edfa29d0917c8b0f21ed16a122a32ab0d24ae95a7ea3f4723645cfe4225,
  0x1172cd8a8cd28a1e2a54d97d56c24a2d063e92caca08226c298c249166bec489ea29294927b3a3b334ac7aa8298a65e259d273d498b3525849093c4496563343,
  0x115938c5869498fbc4172ad2964e8f884c9d1f7ad9d252828f9eecd14a568be0f18ea94ad455360f74dbc577031e2668be15a2637d4c8bef
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 67
     (br 121
      (br 83
       (chk 7 3 2 1 4 13 (p512 [
  0x60a195e3c27af52897e6b399fc25916a788dd7539a485921a7d7e8dc62a362ba3ea9a60d7383d2dea1ce0b271317ea4e3f8cf95c64c6d3615c1fdea7ecad1703,
  0x46cfd1732143f9591b59cb92d536296b98bc470fd16f5163bdab63045195b1924952cd6092c14dbd43d4d651a863
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x5a4a9d1462fd3a99325ea13a9b28c5c98a64bd4b14289093262a1264912f50c9909823d4cf3258a8a892c853b2d828b124a44bd4cf19e12b4733d927ac1606a9,
  0x6229eb949592fd0ae5ca1a8d8571fc8b2061282b3606b11921429491e4db3c50b165a5883161293b3c13b0d6094a5a8a533d9b2d7c83e43f359463d916c529e4,
  0x7e8289920a868434b52bbe62a4dc9495c9b9fe129b12abf6589b4550d13a494989730d62be542212c7a2c590b94d8c62cb348da1ac57e99b19c7d31c1365b1a6,
  0xd720d6f57ca75322134b1827b2131b1f25cc35848fd3e5f61ac7b1f27a95c8167a849d0f69587f98f09928f54c6462548131e369962afc4b8a3ae45131c977c9,
  0x68dc0c102468c649652cd8493720f5b1f37b7a8f93d61aa16796516a4ba36cd1fa7a99a7f1354a4351a5728d88da94b5262b3c25079bb3c1ea6b528f53f47a9a,
  0x6d364198ecf0f51a4b54d93a629fd32a310999a0e42903668f94497205923572f533460be53a1335cd6cb50d74b14b2d029537091f4b56086b2d5228512e958b,
  0xb23d4999454242ae59e9b09b1824498b5b09b609fdea26ca59173731c9990950c6c1187cc6c8ead91e41ad59e20c7a96a5c850becf508c83628834e8bc5a98a4,
  0x99134cf7a90545999337da747a9f6895ca5c4299a4497212ab514a669fd324b4cb20b2909993dfe9b87aa06970dcd610ac13fa953a00d1b28484a0b731824ce,
  0x927848cf86b1408160b14cf19705528cb4cc545c9923d4c9359422865665a7516c706b40d0d2548b678834e87d658958d6f540cad8f935a847c8f58a99e3d4a1,
  0x275151f3591f42d82d93a41a64ae49cd6b5192528b6658f51ec7c99228612a09ac649963dccd72324991ac65
       ]) (by decide +kernel))
      )
      (br 127
       (chk 9 4 3 2 4 18 (p512 [
  0x8bd3e54258b2429e3aa84895e8bd24289b253a2f563470a13d4f924b535e89d64a0c3d5821f27e92ec1868bd324f18d8c95a9493c5621827eaf4b144b5d3733,
  0xd67b14683638fb479073d4cd2f45ebf4789fa2c4f6458b62967d8fc8b16e8e22ec691083bc547a5a0d7e07f225298398e2aaa6be43ebc4eabd1f28292d789029,
  0x8b038489fa431621453a2f5ea18df64588dae4b47dce5630bd9c8bd489476294c2c4f62da0c7d94a45b5d4606653cf542636b5b04789ea4a83f359ae8b172304,
  0xcf45291654b3606b108398267162508f17a8a9a860ec9359f65acfb4183d4fd154f645d6c32636a5b4653d63299078749caabef1e05e972c56488ad3e967d9ac,
  0x6334b58c94782a65f61069b3ecfd0bd7c99251d394fde2a11f6bdd2626454212c59ea2af1097adb34fd1f264915789faa18d8a966c5cce4304fd649e3474545c,
  0x2ca36b891d6e731521278a0a32cfd6485fa1b83aa90d56e732923254c7e8fea15197a3c4fd5f87caf4cb4dd1e9619309484bf3c47c8fe0da8c495ae9ea7225d0,
  0x46d7109264549ed2e49d96c98d90932ca31e23c6128da1a829aebd09e9397a42952c97db143c5967e8bd32ca0ce62a49d151422d64e7ea2b5b628a12f4bf1f23,
  0x2a2448f25a789473d4559620c4d1ec4c946cb22aa128f091313e850a650732cc723cd6bd24e9090926652a3b2696454ad8869a89764b1e7b898bd0849326b4b9,
  0x6b9064359a2066bb34f1448b328c9b3f96b1f284d2d5321303060a65074d89b25d074485aa13073a93b39262bab5c78936359614c51281a26835ec547a87b93a,
  0x6bae48186d44cf1a7b24aa9ae89a1a82bec556067dc94648c124263982b90fea3969522457e990b945a4a5a8f52d4cb
       ]) (by decide +kernel))
       (br 130
        (br 71
         (chk 8 3 2 1 5 14 (p512 [
  0x4bf5f6850f57ba2a22b2b4d9661ec7aae42d6c1958a935a9cb367c0c1f5ee225313c46b9ee62cb57a24e99a32f728e789f478a6660cb592112f932452944d6cb,
  0x7d3d5525ab24f72627899267192d74d93f4e54533d4e5b19e538c10b63247592a122fb3c1d59eb589d5ebdd363dca92745c98e548ce5aa6ca7358cd3245ea8c6,
  0xf564ae6314bd5cd667b0864ac5f0ea23678339ae1832344af4cf0a667dcdee49478cb47d2d46b8eaf54ea6c33c67a6c9d28d7afb060af53a2759e5187aaa44e8,
  0x3dd331cca90a65aa5a1832b7a92d4955256c512a53ac7296ad8
         ]) (by decide +kernel))
         (br 57
          (chk 8 3 2 2 4 15 (p512 [
  0xd3e57e9d206a5a824ae4a0d6cf295165e864acc5998ec52753212ec9214bf33e0ea919a26445932259c47c99f9b24ebf13266a0ea97a9532a6993dccf3f606a7,
  0xf45ea0c751fe2a2643f9fa48b145ec545eafd1240d2510a48d828b192fb67a947e8fb3248b528f92643a9722f656a58a8f933d8ab51165e99e33d2d528851e2b,
  0x9a7da7e95334969ea4bb144098a8a87b1acce5faf462a0ecf0a22fcc97a8672fccb5e82127a83cb4466967d99c65be47da5a59996bd7b85fa
          ]) (by decide +kernel))
          (chk 9 4 3 2 7 20 (p512 [
  0xf4a58ad4c48d465e9ea314bd1af237cb1cfa3dc3898245506629e2bd0c1529364352548c4dbc4c1a9b265a1e2b102762abd5c94a2c4eb2b058c9e6695a0d7ecb,
  0x662d50225cdb536481a9fd5b14a9707f3dd62a323292a46b314648df252b1f361e2c5275151464e9364d29424b331ad47789ee848b119297212b39389b2cc5ca,
  0xa3925a5ad68aa64fb2963362a94a4afda98b11ea64bdccf0b367915a3bf43f9ee3dd369963c0c1464d93b530b9436a663be4419126b93635916f15895d4cc4b9,
  0x1624e949aa89b3e98a9916243441af486ae5363da8e663f47b8c13f4789837d248bf92af419d9e5498af595b1c958f64aca394f7b257637e87b147b4a6c4dad4,
  0x71ed7a628757e88b226fd265935b9187a97b1917b0d0d75a90d0f6bdd184db3d15a7c8c518c951e5a5e947554d727a58c54b4bd2e419e267ba6c4d8f696a0cbf,
  0xb42484c565a2e641966a325c599e26b16c4ccf6bf0a7ad96617e3f3d8bf28cb6f529e92cb64f531aeb5875275152723e8ff7b56d36324b1458f733c98a268b0f,
  0xa4a5c341f8f61ac5b2654e16d46f77a87abc4fb05ebddeaa489999abd3d57319848cd3e5290fa5487eae48116c78a6ccf2b0b2cc60e838a87b89b525e29cc8cf,
  0x7b52e0e2cc1ad728c9f50d2a5ee465fa0995c8b93d99a2d93129695bc537230b9a785ca6267275fb191231ecfb7b8fad713b255e94f0cfa58a9294bd4d947234,
  0x56c81679623f5928b2f44b62a4acd77b97b56e8e9b11658b1e182f59592c21a7d14d23ad916d59ec526b6258f7330bd295464b496fb1
          ]) (by decide +kernel))
         )
        )
        (br 88
         (chk 9 4 2 2 5 18 (p512 [
  0x7895c550d91be57af114ea2a629c9093ed7a4e4f12728ca276514a59c0c434b944ca3c0ecac99186f48c264de91afc5aa1292d6417f5360d594da363de3df2fd,
  0x6b907851ef37628b935d2a5fbe5964e52b15966ca45199642a1a2364c9971543572f9508678cf86c8e064550d4a4fb4245f919454c51ee41c345197e418ce633,
  0xaf4fe63a42bf658bd2145097a6699c50b242f4a799a52911294550a5ecac4acea4899299b2e36f921a648c51445194e7d7c8c594846eaaa38fe9490d425360f7,
  0xd7a5099ca916a62a12868d75e9427d428c71926b86297ad751def254ad2314f4cd9a9294b336132121a92959998cd90c644593618ea5b5c994e6464a65715084,
  0xa8d6286b13635d4cfb052e6709838b67b907959f62fcfb00cc717e5b319bcaa8f76b94b9c915958929831543493d26b3235e8c916a31f37493345ca26848391b,
  0x10d4c52119295c0cbd0c921a32a2
         ]) (by decide +kernel))
         (br 126
          (chk 8 4 2 2 4 16 (p512 [
  0xa87ad4cb5182cf2757b191454e52d9e99e4e6b713919331e2fb41c62b1b1b1e28594b2446d3f2fc9722c22ab990a62b31453d6929293d9ca8e3d4bf53ca59f03,
  0x6cc52750a21a90bdc5eb15423054e14e5ebc53714e958f6cd0a74da56b9242133a099ef5538b54e9591f290ae58b0d25aa28cf66a7a7ac6c555391ef4d565417,
  0xa5ad620e8cbd5168986b8d9397da44a5ad63c67226df2831188da52bf26c898eaa31f23d52241a9cb6cf17226cb6256a526c9d4946792e7bccc599e2c55e8a52,
  0x4249144c83297552b284a26d72124cce4f60ea41a6cbf2564d91391a84849ae48ae44da36a32daf486a1251df689a361ac7ca045c966359f63e4eb39083afc97,
  0x12b35c5fa9d2d26666a14958b94257e4795546c91caca3a2abf23c46598c748c989729d1726bc5448e5aac8972153a78e3d36
          ]) (by decide +kernel))
          (br 103
           (chk 9 3 2 2 5 18 (p512 [
  0x59196c9e92b22c89a2a3f92d90a65ea0b645cac83236b325645a9d9a17ecd3d489a0ec95564a116f5868c94349ac8445a57392f69594b46c9ecad4e63bc64703,
  0x339cc6d46146789eabd304cd22617b134d9f683078a45393d57a6699c17a5c99aa18a93f9285397a997acac928bd7a98e78b26522370d4ac9592d24f1989a1af,
  0xa6e0e8da1af111c8c4e6364ad1b17a1ad2241a657e28f5311360a36c91d48310a7a92d36454b526445a1290a6647932f50fa49d1312e8e85538915ec4dc4c455,
  0x448ae6724b4f51f72564c2445a56b9c1c2589b4adea7dc4c4180e899f27dc37572925622e1a8990d52d0723cbf107ada2c4b2272b0ea64a3286a6c45a4a2c695,
  0x28d8cd172f52f6570917f0730ebd8c92e5369598749df28dc4c7cc34969022f5e286beee62574727225c9b22e56f71ea968f73ed06335652a6bd172f595851b1,
  0x893f7aa94a49077aae6564ad274652517a53bc592297374cc7320e1fd9215d069b0c121536d392b9b9098d92d9a3d4833ee1a24b2b4e44188f22e56a9bdc92a7,
  0xec9398f53119370383d9365edcd2d8a8a314f56e929688e671b2267d9f252c99a2cfba389b3ec3de967dd1d062cd2d136bd30278b0499a26b99c86725c92afc9,
  0xa3c264a90a1afb11ead89b3ed929c891464c993a2b131134256a4893d44d19a4845563a9a6c631725a9ad7a29eb92d4a74fdeb2b29e50922aa9325ddf614d363,
  0x6b0f525aa69b21249527838f724a5197f0717f094584b4ddcc23d07509164d9153dc965e45fa2c9b556e62fc0fab10719c33ad9872335b4d8f73317a4182f4c5,
  0xaaacc05c8f41d42
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 19 (p512 [
  0xad0a1e28aafcc5226d75ea653a1f48b18a86a53490d7434838a9159e88b22b3f1fd1b6292b5ca4ef50b285282958fe9388f3163613ac13dcc50970750b254ef9,
  0x3322a89c958e8f17a64854ccc99b252b47c6c324d75c97a1d4d7152bd20e89b253618289b5d1b4e4c963a147a9391729127248894b1a4a5acb4fb5ea8c959ae1,
  0x506a30a938943336289b0f73388d1657e6292f2b244febd4c8cf9ee9b5cc9684da84b55e8434ca9b52854a6c6b92295a95ea5fb044b4a95e92d6489b2b64d847,
  0xca5628c1898a14ac671925094ac58daf426c7b22a7bce57aa33f91319a62a2a1f542225ea8319a5a8da9ecac7a9fc65a4441a5629225e566735c5ca45ee32c19,
  0x1a2b394daf44d87d659921f48aa0e9722acda129b5ecadee3350d07d535493d566c512b608c151d2d8a9eea509b4ae4a9184d94295a727527295b062a0fa50b2,
  0x24838b5969253eb2e664f52591a943d8971423256745212196b392a4413d96b51aec7a5909142cb23215e96979987b5183db2d232d9234cc36a12998c791b5c9,
  0x65b5c496967dd1c21359508fa31d53395e8cb284792148b2a59333152b56288b172a6a5b1957c5496b3325b231738398257c7d4b4c965865b04cd19ac9428cd3,
  0x32f066b51c7a87d659824784baf4c9549b4ae87d6594264c8420d96b3226455136b8cb1531b5eb1c17289a2a658cb17af68ea308335d9651dea142d75c84d548,
  0xf72570314e4b98e5c97a6299611ea72f4c532e7a32d25196c53dc279ee95a7293a9e0e29d2181892a9e26f1256669e2508a0984a10cb1e5428f5e8cb2fc5f996,
  0x9ec6d1341c86889a1b4196a36c50f6ada56
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 121
      (br 83
       (br 80
        (chk 8 3 2 2 4 15 (p512 [
  0xb09656d631192fc7644d354953cd2fd03898e9e8abe54a25c455f27eb147a9723d4953891ec940884a9454a622a5eac91ea47916b9469152e4c929e62bf5630d,
  0xad9253cbf06125e12c95887ae154f35c62a04c0a3a232f55c9f246d15292f940d82a517eb1089304a799f0ac994bf47a9090b935bd5927e87326694d2c5cc6c8,
  0x84862c243047703318c52ba6636f5115109628f98aae6fa18262d35490bf456634f8d8609ea63df4a591f3991f6b8f5a7c6d321cc39c6cc711f3393347e36639,
  0x41d8e4e9035c873ad8a0c250718e228fa3247d275022e51b4b4586b1e453d5525b1cd79590922a9ca4293ae4a912584b265222aa691b090c11dc0c94a6681b24,
  0x51d4a7d27499a4a94a8e4ce6a4962a49e0ec524a83b24
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 17 (p512 [
  0xe99e3ab044e5aec925264982b11615150d608a95c919486664e56a26d0da0bd492252fd0b1b3ca2a52672826096a64d6d36f51292e5fb31b38989f65db264b1f,
  0xea4f1827ac6c4c4f5948993d509609bc648c97a95d37032424c91a9496152856bf47ebd47aae47ac0d921a5051038d905a2bd425ae582305411832962840c993,
  0xf6a588b0c1504c97eddc0de64d2e5626294bd47a95cd619267ca53d45e7ce6116cf18c52cd6232b25048b2373d51d829cbf495a36a3b269e2af1b938b9192325,
  0xac44098e455098d909282f552652996295b2648494aa49158c9d48a8d22ba2d4117b56e2a939328da8249c67a66949771bab8f5434939e486ac692f960a14cda,
  0xcd6cadd7d37332c298ca47ea133d6486b8e6634a5334f51913d60a421848d2473d2e492fd13d4e58298c55331b06d3599e5287c8f940cc4a4949408fa12dfa91,
  0x7b04c9be90945539486526054107cb0541486fa21321506526b23d7252d4f55c9b212c9a2cac7c90948572122c5115a7ccd3d6087cb053615c730d7469726088,
  0x3c4a6128a88687ec9cba0e57a5a2c0e70d5293233d235152564a5233d234cd7215c7e94a2ae736791d9ea2b0d27a5c8fd6791a9d157434a95cca6b69b14f6786,
  0xab9cd9f5b20a918299064b529ae465290754e4972ebf5925251924258652b911a47c249487ea132925b2464a425848352873455022e652193454a48a2e4c946b,
  0x455474a4991329484c95d9e64df4b0a5217269528b9648b941d4f679d47ec948a8921d932304c918284952648ec4c95dae0c9b1cf4e60571d69615c27
        ]) (by decide +kernel))
       )
       (br 93
        (chk 9 5 3 3 4 17 (p512 [
  0x23eccb4b4989923ec29ad4a5ccca4d053184b34338bd629721cc8cae542f9479615247d0dd211f683c1455d2d42942284a55ebe484882a12852989d65b252f27,
  0x4b839faff23652696b38a5b35ff77161998ff23d1d484fe2f4a11fc66c752d485f28cd8c86a6226e369e8cd416523f4ff8cb261297119648a1324cd7c82bae61,
  0x2aeff99b245e881ac4a17fab21425eb0663417e92114563d1dbdccd5f2bf1b1828da2a9eddc4762a242cd4766628683637c98740c66a675f20e67a375b13d267,
  0x60a81931474f93fa2ccf5725298865a64cf2c6424365a264aeb2c4ecb5036489b14299234528bdac8ceb114b525fe47ca19490d2b6fb988ff8cb04589424d945,
  0x4bd2c498bf45cbe4588a4a6264c25153e4ff210fb3f6127c8fd25a98be537250f947c64af472321fac12c418258a3a90bfc7fa6e0a2c4f98d864d054f819fc21,
  0xf8dd1e09c99ca57e3f50528a94b34b10fba78a68b1ec5289b0fc7b13d52eb63dbf4cd7f856dfa66bfc92d3e52137297c9fc1b8f92c2b5132b937a3cce4d5314a,
  0xf51d4855b0a56698b297c9fc929f28ea321929b2522849bb0a62cd8482f6c298c262a1fe068f129669f23e68a424f94a64a414cb8a83db34f933c669f2424f93,
  0x42433932cd0737c97e2fb3c8492d40c9b2859a8b17a50962648b1ac8bd214a1ad8a52648aa85fe14dadded0348652485392d5250cd96a62c9829854
        ]) (by decide +kernel))
        (br 143
         (chk 8 4 2 2 4 13 (p512 [
  0xaa3b2c7e87a99b334baae1ec676b8cf4dd412f490c145c86bc35296093362bf4274decdad9192d47faf48d2644c84cb5c974ceb6afbf63625c448cefd315f6a3,
  0xc4ced71825c99e2b4b14adfa8a949828fd21a91b04649577fab25360a7ac84649577ac666604daf4ad7aa24b1a09672625153160bf5f6970991fc9d266c94b98,
  0x3fd5c989eb1b3ec7e8b1183153fd1c14d377a8cd3d4de2d4a1305151fe8d8ff82a2ab13f99c8298266a4a54860ad4a9448fd41482d048dccc94a
         ]) (by decide +kernel))
         (br 63
          (chk 9 4 2 2 5 17 (p512 [
  0xea53471f25a6124257a8190d50c1c284ca5e99d9a214508c65288594c244551b5e90742be44097afd5190904ca84a2cd2fc8493242942f91074f49b84b252eb1,
  0x574dccd2e2b56a48456a5cc74e53119af911a9ebf53a3e54762b2452d7a31dfa294ff32d161825ebe45ea728185e93d157c95c285926099d3616b093e4515024,
  0x90fd3d62aff24737139968c73fe2a909969d1422627ca84cb8aca433cff4b9371b60a64569161f68dab491a4a908cd509634ac47074d8fd11b4855a2b543091,
  0x2fca37e9ea284fd0e64798f250815fc851b6788f4a45193647d1c5fa5c316528dbd62a106bf2549b11647936b50854097a4ea8c7a97e1cc7b15ccf5ea85f222b,
  0x440bd4c53f47a93a1fe91bd4fd8ab048a89b274c591a12f95e8c53d44b8814d9168a98a18a4b1cc8f2fc9b7a8bf7ec245f88f2144b18e5fe3e2af952a845197e,
  0xb48cb504d92ef54160e2750d31ca341c547e8f916c7b2b4cb20ea3a6e2a31e37335eb0447440be49604b20612a30cebfa788116c8bb18893053620416e1a92c5,
  0x4f927482a42ad116b57a9292d50a424849f645b34f92362d48b909f22129722e2a21283c54674d86392ef94e90946c90a56cf45662f50cd84a527ca154a4c52,
  0x629164792e4dbd42f53a262bd18a812d5212454a294bf0f55fa04bd51be4435fa4150d16cf96684aa
          ]) (by decide +kernel))
          (br 75
           (chk 9 4 2 2 4 18 (p512 [
  0x90fb4d8c6892130d1222890656a144354a3395919e2aa16694924e8d99c7ca859222e0633406b8d9028ad65234d9337faf4959330318519d9a4253364a85fab1,
  0xd60a7b0514252b1e436968dbe46b8f59ca7b1915b7fa8a1eb216b94b8ca7afd99865c85312ce94ae69ebe49997298bf5f69d12a4cc1ec9b99c8cfb5e884c14f,
  0x5b26f4bb192908c426337310966c6d3393b3c3d94a54867c165214af54148d8a83fe2a9ebd4c920af94c8a5304bd1726094a5ec1d3d1ea3d4cb86826642f525b,
  0x4c6a941063290b248ecac7e8d31bab9294570e9b848bd29a4653f4ddcc1069b6099a19a7caf4e6237d82b8a76713dadb364191757999ab2653321a9ca7a4ca67,
  0x5f25718c5f89630a90b34bd5684b51a647ea3666856bf4e67c84b06ba589b95ae450aa5162ae285038d8a4d95192568cc569614a56af50339ddc9e98d23a90cd,
  0x669197caa4ad2662b45d2057d3fdea7e86128
           ]) (by decide +kernel))
           (br 71
            (chk 8 4 3 2 4 15 (p512 [
  0x97a86489b98f5b84915c3884a2ad749c7b99d84ca0a56bc55039583d53252ae4c94e90548c4961264b14f9282336624d93a425424c4a15282bc9cc74cc5512cb,
  0x7a8c1524295c15cb63db5cbdc1d7a15d074c8489422862af94c450ac22e65298b244c5ea64a953a30f0767a6c3e54a42484a0ac91024266248a9493927238ae9,
  0x15449cc84ab63f456cd62d9cd9e22e67631154cc238c773a5c9c628458b935b14b57a8631f252d5b849ac46df25a9f69d5e823635be45963694c26972706f636,
  0xfd2e4a5264548f645be48c9165a9323e6669d2825046b1ee2a998b5529328914299b247a95a5086b529374c898d2c2da079f678f53f503284ad9ad
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 19 (p512 [
  0x98b51fa7cccd7a469330dc3e6668e9ad4a9d142305fe3d94a0ff5ec25055899dae4648b192959819aa8b0911b849169593d253ec07f5b4ac5f27b0f0751d9e9b,
  0x9e4a4b12fccf9b94f504b58397c18aa7b1c6e2f9beb6a31217a82bd15073fc83a768e19c2e8a93d982f9588a52747cac6520bd4ec1d5719cb19982949ebd0f99,
  0x1b9ae08c3f3e8f5999ac425054558a455621825cb14b10f62857b7eb1c8d9fa1ac5b11b3e9e16253d9e6bb199c55d3703f35d8ccebf03d58ac12e450a0ab16b9,
  0x6bf35df2314cf24a9bb1cd77ed1e9626633932589094a46f2ae9fabe7cccd8e266c74dd7e31c48be59e6b24e6391553cfd33dce3607f331426751cbf7d823b5c,
  0x7678fd17b8aad33324e63b3c6b8779732e67a327a99b3794a0c41e2a212bd24e7eca47a98f15ac9152866a102674dcc745dcc18aff5fa0a3792924ec75dc6f2c,
  0x291a5e90735d3a35df217dfb330fd6381fbd5098ab3c3059e5c97e19c3e2953133c63bf69e314c19bca413af53e4c5c18d731c11c1daf65e662fc9d09ec71fb3,
  0x3cc7a4ac514290a2ab10a120e9eb18830fe6633da319e83c194f2465320e8f7b3391535d591427a95c6729ecf95a2c31c2fb5d0631ccfb983f63c3d5af971396,
  0x628c89d314b1a3a06ff19a31e9e65ccc2c58a3152d4c9075ecd74e84b274c97a94723286d2d237e862be49d2b4266c56590732cd6a513396b24de294a78b9b9b,
  0x32e4fd97ac895996f93d68e5728e33c2f68e81caccf4f1
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 145
       (br 103
        (chk 9 7 4 4 5 17 (p512 [
  0x729c4cd7a2ba209ae064da2a7ec753978c6c4b8c725c8b495e222cbf1e2a7258be0b6f547d150bd7a98222e0a56d747aa33254d95f58c63a8f03a789cbd6272b,
  0x7f17c5731e6627ef5538fc9c8f18c8a74ce0b1f4d90731c7a9fa40d0578a63631313f536315214c60a1acf5819998cb248cab69f4b19a98a0690a5a29e4ca069,
  0xb3e4c64ac3bd60e40cb328c25d1f878fd8c414b94894778c9cd64b49994ef51336497290aba3d54f05454d1b27190c74c5927ba7253bc463a0a464f115cc7928,
  0x5834cdeb19121b1a8f071e28e8f1c18fd4350724e8387d37b19ac3f65a31e661fa6e9f5b18756e0e232c12c7074564e41da31e35b12f034cf3e41c40cf70e6af,
  0x4a2d6b0525a7ec4c9092149d927e95b0dae89e99241e736312183a1a41eb23247898339159a4c847bc65ea2728ca43053f63a9b998c14749089728deaa4c1447,
  0x38c79994e51537a38c79f8fd3631f3e8b06e89a4e3997e478fd02e42a72f5458b1b07273f450c84c1947b1af68b1e290a6d4e484305eaa48a35251f53927232a,
  0xd62afd44c82a8e0f13f8bf0731c7e31e3f331ea2c563454b91827ea629ca2b5d8fa6615c7ea707e5983f399372f82dcf50d968f52cd424150d3f42bccc7aa9c6,
  0x3
        ]) (by decide +kernel))
        (br 88
         (chk 8 4 2 2 4 19 (p512 [
  0xe334cb40cfd1fb1f18ab399a1fd1665d5ba785b9991f32e4b053d881a2d1b0fecb1929b08b4b88b598c14da64ae18ea313259a5c99a7a78c6c4b97e6ba6d7aff,
  0x664594a44dae3157e4ccf722d2ef9508c73dc45a4e31d4ba789b92c160616cc725cfd46435e4a9998e4bb263e7b20a7c878c553d35d9627b8381841666a0a5e3,
  0x1326451434265ae4ceaa22a89a32a7b0ebca6438ccd258eaf5f249ca38fe9ea2a35c5f4e5f2b32fc15cf13f9ae9b6591319659b1ca31257c946d72d8971d44d9,
  0xb1cd778b2c316be35dee93a3609135cd695a5c5b067307022db1e7b90d6b85c9151b2752e9b20ebf0d74ca4ab35e8d3c84571775183745b1c5eafc27b5d96f91,
  0x3e952f146423298a6d9a6294b4ac9b78af4669220192e7b8ce31cf1958a3b3697030b9d88ada48c198827536cd8cc7c6b8c0
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 17 (p512 [
  0x51ea26278a6ccb928829fcc74ca6628265a65251fab34cd8a31c78c944b9ae89a653b1f0978298e8182dc150331d162b73751483a06971fac7a0a66f73d94ec9,
  0xa50bfc82b1c122f16598f2702f4b8b39f2972ce822423d71e81a5c2bacd322cd3d92832e4e9ba3cada5d164341ba3a414a95664e24f414e521116f1c7a5e66c,
  0xde4d74d91967cd749c265665196cf6f97baf49eab624a45bc519b291f314f54c8fd2850d18ead9971f0b59889778a1a2cdfac5a6878b2d1b0fe4b8978e9729b1,
  0x465b5df2c599878cccb328c6ba6ccb2922d66213afd8cc163e266245466b9ac4cd2b788b98c9ae9b19a6b84bc9e6652e4a7b12b2a6a3359451c5613c425c8f8e,
  0x50528e4b982474c751de2a0a727f03dc1cc74882451dbc942f17f8244fe6f23a8da5ca32972717250b1df209b16d1e4cbe5ae9d0971ecad378ad7f87128e9c9d,
  0xb0da5067295a24d71e2609fe9ca563d9ae9d7c8958789f3613069e9911960ad60a15d496c249cfd46d2ba0a62f915a58d474ae0a7c8869d682f16284d9ae9cbe,
  0x3e4d63da5cbf7ab14639ae18a5cc85ea4289b2451d78a748e9ae1e27ca5d8aa123aa4a831f99bfc5689d788c19c899464d718339378f11614c96b1d2833912f2,
  0x78ae5126b8f51216099a5ab5d3a1ae6b1fc7e9e2cbd04509ae2b69728e42304f93f662991f3256296311528daec3d2c8e9ae3056a9b32e3e31c8949cd72c60f1,
  0xc858af514735e6662d24829211ae991d58aafb2c315ea42a5a1a4854e88e99b151aec50bf31572609aea14c90520a1d51315659ee7b1ea5a99a0fa96ae4cd568,
  0x4352513aa09ee852425851b8ea56a093d0a726e668a91595a369957d821fca322d2b0ea6b
         ]) (by decide +kernel))
        )
       )
       (br 127
        (br 153
         (br 77
          (chk 8 4 2 2 6 13 (p512 [
  0xe9d52528490a723daa69d30ebb8fb24518e241c4ea5cbf35ea63f54b35d573c47c9e2ab9af532b878af4c91af831073c55735d7b531927b508c935d5355e3eb1,
  0xb6f92baf49692e44d092d61f8bd0db1f0723689a1b572b85a57af94e42e6f26ba0e92bc4608f93c65a3da441ee9a828b7212423d8436d2ad95df2a14e8bd16a5,
  0x152ec4e8ce8391a7578a4a46d153d5256089d304d71ae5b7c94b25292aaa7ab04aa95a1fcbf1f92963e269c89d47c67ab98ef11394e91263c9d2ea2628e8f1fc,
  0x9d22461d075d91f2763af11294ba0e1766bbc4f9a98548fc7e90a7cca4a69f3532b8f6c1182b51
          ]) (by decide +kernel))
          (br 95
           (chk 6 5 3 3 3 12 (p512 [
  0xb78841de26f4eaf43c4f618d423f5494b42ba5a230c63dd5d7610abb4e87b2ec62982fd5889109d7d98d7a9722a90a122a4f16696a3c5623c5475ea0c509828b,
  0x63a0e4a4f17ab1431a741ad1
           ]) (by decide +kernel))
           (br 99
            (chk 7 3 2 1 5 12 (p512 [
  0xd2d4c1274c68b116244690fc94c545ca75ea2249d42885648c9588414f5bf8d61d9d464d2c58a8e3e7b2425c992264bd29ea9dfdf2484bd4e4aaa72f951a131b,
  0xd5c1c4b8c52e4dea30753256b83d6c6099260c6700e2a4c9620cc42ac47a9929d2b92
            ]) (by decide +kernel))
            (chk 9 5 3 2 6 20 (p512 [
  0x98f667ab87b0470751893d4c7b0ae15c7b33d5c114d65d8fd2e49d2baf4a0a127c876324bd338f15259b29357292993da84a90f6abc7d2e0bd214d69715daeb1,
  0x826bc546ba75ea25cd74295735cabc6cfb8f91d35d6a2744ba0e46ea66b16c55cce275f641c67a598d7aa30288fb6b17c7b5090a32ea9af489a4349a3a3e2d6a,
  0x4554d84af4a5ac65daa655eb6c90753581f74bc39d4f61ecaec121278987bd9091e3395e87b60c5764a663e972ae6ba0e52cf946e2a35d3a1af4b0f71b15a8e9,
  0x98a2a4c17aa7a9d2268695a27445ab48935d0a2b53f15c89508509edeac90c644d1d4b4a14e83ea5b0d44d7635c4b67abb31636bdab88aa9ab92a4b1aaf092b6,
  0xa968a514b6281cde274ae6b078ab6452b69d52cc6fb0ae319128b2b62b6c994b2a7bd591b2368e9ec968b91fcf6a119a5243ec35424353d2caa5e0d6396aec6b,
  0xd9ec2535b3daa62538531c1c68e96b1c9c5d94b3ee4e0d2bb23a8dada46ed2b1a4ecb91583e152d31af49494b938f5143a32b6a9c1ca5c9cf6c9c795b0d76293,
  0xc852b653696b18eca9ac72d1070c9ea675e81b1921ae83c354a6b1928b37866850b34c1188ad44d7a4a46b2e48564aec7c93a5c95a64c9cae14f1d8cea123a5,
  0x573057b2714296852c55255e8532d6832b88314c969254b57a6314a299ec7e0476b1acad142198d6c91427b47c1c509ea1eac51d95358e5a3ec18aecce28456a,
  0x6084631431aa6fd2d5063e4fd212244c17c9bcc0ac25ac0b84a0d7ad729e8990a65d132b9ae21242d852d53d9252c2272e3fa262715a6bcfd7b47142a48ad1f2,
  0x11f1e2b49f2c52d4c123682b2446eb68faf5130d23e95b5ea3c
            ]) (by decide +kernel))
           )
          )
         )
         (br 143
          (chk 9 4 3 2 4 15 (p512 [
  0xe8c118219a948ca7298af4de9b0c6a35a84c4fefd0d73392f0520b413ec414c17894262a6452612525312d60a7d9494c5335312e4c96a7d8d71fa9737e0d634b,
  0x2e6b8bd305123f5494b58a51d7b8aa661218d090ea66909949314cbc431e8ef50f5ada62a6b26820c926e12212cd4151f4720a977d9052a6319aebb31c274c92,
  0x46cfb4b9bf06b1172232c39ed821ed531eac158d6d64882b2c3054a64aed9a334318f6bb35c192c57e99a2c6cde1d769717a54d768aa6c4498ab192e9c9aea31,
  0x11f539b97b4dd534bbec60ab646dfa35c971ae4baeccb56cfb828338fa60bc4c54c8cd14582cc44bbc47e9093c57b1b236fba98fd1fa9b31c8d9f6971ae59946,
  0x6788fd84af6b71b0f125d766585d9e309037a6ef6cd997315e905105aba8b31535923c53d5353129278932a6c24534f58c94d84ad6375302bb361278878dcf0e,
  0xa723c4c95dd5ef60b57ea8357456b7130f55a99a78899a0a122829909bc1ad509648bb14225eee98e0d9b5e88abc4fd2329ad245abd49c95d525fa66b24a48c,
  0x18ca52ccc70d6198c6478b99ec634baec51d151822647f2746f25d927bbda6c23aa
          ]) (by decide +kernel))
          (br 88
           (chk 9 3 2 2 4 16 (p512 [
  0xf612929f67b56e0a22aadb14a39198aa4a9eaf45d94656a0a928b39f2bd4167a46d678abc455cfe1fd464555b4bb343062a233472ee9631d194f5578dbf53353,
  0xd95a659ae639662ec9735d3651dfa236f93356a4264a2fc977d919434b1c2498a7a78c6c7e9e303494a5a7e8dbecde51c9392ebb32c5197684d2ca3bec40d494,
  0x59a5c3f98e4b80c9f982184b94553d7e99a16c971968b0195ed6494ad224c13146098af1166cd09b31cfe1d44720d7b4b947a5c14568c1315fa66a64f7031825,
  0x897429973d7881ef3654a5ca36684b9663e9ec5f8512fca2a7e57b5af426c6bb58993da85fb1b24e638c92648b4b93d3149b98e4bbf459b34ae1fc672ec45c9c,
  0x1274275365d80c5d8f14d8b50195ed6bd04257a94a0c8b061419161b1aed619b291d4f6a18ad2c2e457172c59485ea336b1ee2a3166a27ea0c548a8f7350b64e,
  0x85092a59b053c484d1428531c697a9cbf65210a5ebf4839f66f20a84919334f9658a2ca5427ba3919554c52524c87bc7be42ecfecd2123f5731c4c5334de2ec7,
  0xa9ec609e226cbb1fa1fc9b4c95c36bd08a86e4aa088b19a78a64f6a12424dd47b58b9a5f0e12e89bc67e22c5e8f6284bd2ba5e4efb20a9085d67264c2465a924,
  0x12e4597e2fdfa8
           ]) (by decide +kernel))
           (br 76
            (chk 9 5 3 3 6 15 (p512 [
  0x316689cf52e40c818847da064b9ec8d94196bd45992eb58bb378a12b48f2ccf6a9bf58a20acb25caa92d40cde2e45ca332d2a465ab4f729097378977eb153ac9,
  0x7128c6f8a93a28c9bcc552f92521d9296052515baaa6f317c94b84bf58abd16a336d651ea6166bd32cde3f4cd3d8cd3c44c6067da4a54c7bab99c65c1cfe284b,
  0x4b8fd3e44b966635d87ca0b614c50656a262a0f92b9e28f1f278cf45da367d8bfb59252fd2d2b8892e478946bf2ecc72917260a63154e88da7a928419847918e,
  0x8a1224ad4b98e5215c8f28c4d94633a371d1f2508f944d463191e8302ebc536ad1068da5c898f9a99fa4c52549cad3794b44c56a6289c1cfe284ad4baec8198e,
  0x423cbf819eac17e8f9244c166903183292e45c9771578a743f8fd54ca99fcd71e292a2661bc898be4c10fe6344898be454bc67a495093f45995a6f11d46d073f,
  0x1946c57a9fc15af52ee2a285031537e8faf91faf56296a0c66f1f67f2fc5191e7cb14518fe47c559a8922a4284198c5192e7b32c8ea63150bf5c953297a92d3d,
  0x54a5997031f3132b6bd8c63e56b2bc6deac51293f5723895a3f58a53d0754c7b1fa8495ac50f6a9a128d8cd4265b15508cd18315428cd3144126e0612eb93043,
  0xc133444eae1a65253cce9eb5c5c866a85032e97b4b5038aa7a9710994a2a23c8a9f68dbe5961157e929456129720d4223c8eae447b3606414a34
            ]) (by decide +kernel))
            (br 100
             (chk 8 3 2 1 4 12 (p512 [
  0x510dcda8f4b46c59bec4b626849fa8d9f74116647c9652c515b62976314f57e957968bd475090575dc9df60854b9764d88ebed3af11094b9ae2dbf45abd6373d,
  0xa5a0747339fd0710a3c5168291b40e129794aec839427d96a929213ed661e313479ae52484af4939f625cbb899bc7d9ea7b14b46cfe4c51e4b8f53f6834dad94,
  0x1490a062b5e266aa421b5d4669689cb40aeb550482c263219c849e2577d9573c6263ed3149460a4a2e4de3d99c3dc1cfe3c4fd20b272622a4de6719a7886f494,
  0xcb1fa86ab4b924a60c14658cb40d5a508fd5ce
             ]) (by decide +kernel))
             (br 94
              (chk 8 3 2 2 4 14 (p512 [
  0xd4dcd74e851a858a12d1bd3f47aecc52d64497f27a3893a8ebbad9319e88da5d7f51c2b8c3ab4c14bacebb27e2fcc593a6e4ba75e2828379128f1e27ccf59afb,
  0x318a8bb93d1e97091f25850346c4250d6598d429889b609193e411f194c69689d1d3d5dad49492960a7a3f46f66c27ef93d4ae9b89c949f92d3052e4764e29f1,
  0x2aa3aec1eac5519665d98c1fd767898a334f11fa464f1119c298c574ba4ebb27a3e566c58d841d7749d771517656d1e26cad37b5c334a38ace4a99614dcbf26d,
  0xb9304f91828920689b1462a
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 20 (p512 [
  0x162acd5aa249498a3d4949494a6065a9eac17e8a3a2a1d50a7ab04c57c88c91692b046090af96687ac5481d1c4d97681c946297642bec3d62a948bb66a2de29d,
  0x83e5668f20cd728c33a0e5992d3c47ea85aebb1f296a0650a1315107067509f6f15d946215f27f6683ab2d03206ada2a42bc42b5034598af55c89ea0e284f94,
  0x40d5b215e27ac148a9153145d97447788bb63d157c9d47acf462a2a8e88da84857ea06336ad474c57aca5727f0bf28f0323de27c854ca5963e4a97a8409fc8f5,
  0x5f67520ea398a7aa44b49f3636085dd2c8b3ec84c0c8496685083aec978498a3c86741c972ce52a1668f93056a3148a98a484272845d7890abb2b4a0bd481982,
  0x3294baec508c28fa96a127e8d244e0ebb31c8f28de241cf57c8369faa1214f51f24247907b18cce2890751d5596ca54242aec284f58a8f58d8f96aca3898c53e,
  0x310a5088b53e968d9ec569821f6f96587b20c419366750ca5ae13d7c9c48ac842845cbf5098aa7b4d25aada7b0510a81850b351340d1615aa1215f62848540e1,
  0x5c0ca0a4a5084b94341adc4c3d6b6c191d84c6c3c4831a55a51996fb20e153a3a0ec14d8fd21278b3448ad5063e4b3939053c437b36b5a2c632cc416a63196a8,
  0x4541f52e4c68f410a1a39970911e4b9093d59651d4fa
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 61
         (br 107
          (chk 8 4 2 1 5 17 (p512 [
  0x951bec8f9f22cc4ba3a7c9beb651df627e2c48b2c2f9abd6c33837519414b9177b1d84557a5091624ebd59be4ae315835cc285f256aed1f130fd2c6523f58b1b,
  0x1486c645e943294556228ec12647bb24a4942b11ee26509495762456625d8ebd0861890a56d62a3a8e4ef90a57b9222a665be52e52c5112eb13dd3612e50a5af,
  0xad424b3212bb93894c25310d498a12612363e1ad1f5caf45192e494f111f3392f09a98f11dac45095965a5a0a12ed053091b2531e84c5448aa7195e953648bb4,
  0x15a59c6451cf76598e59c9c304b3a99731f109a9a1a8a8c1928b3a08c51b49131c
          ]) (by decide +kernel))
          (br 93
           (chk 9 5 2 2 4 15 (p512 [
  0xccae8d9fc7ca0a7eb24ce3f44a4bf509595ebe47ca3ac91077cbc467a0a66c57418cf47c0c81a1a564bf22d337c864a3cbf5ee0b570c9415fa03f0578c7d2f13,
  0x8ea0a67dcd33cd8a11223eaf4cfada3c589094159e7c9fc33d4296afe0e266adb242a4cd5ebe4236f92b95b3246ecf2fe4e14af90952659acf0c15899e668cf2,
  0x23c32d82bd82b264e8fccc13237966fda786947c6b07eb263a7c8951a4b92b4a61e2cf2aef925d3d2e1324a522a2aaef993c6c2f509215f22cc63df28e9674fc,
  0xad24309678decd93883d1c3f4f1a98fd0bf53bdb3e9f03196494fe278be33b4e6791d3362f4fa5fc14416ae478b6294cf23c6f16d5b5ebe414284b05077c8cb,
  0xc1d293e44b59e32d7a434a3c95216492541c456334724256e1b5721b8f7c95b26292d1e13270e6938f763d2720f732e65f8fe73555f34f47c25cd6599412f889,
  0x2837798
           ]) (by decide +kernel))
           (br 95
            (chk 8 4 2 2 6 14 (p512 [
  0xd50650be502cf15d9f9690b73f5ca522f45eac6ae28ecf55ed656ef65145ec9cb125df63c4669e31524e1e2a32a454a047e4d96babb3c2e45cb2cbd78ac66705,
  0xd17e4f5707d22c229664793a6e3f8ae3996cba49ca3c4d1b21251e268dca44c8fa96937c1c74898a14b8b6fb258a13c4fb1f683a264255a41d1c28cb97a851b,
  0xc452c5cc4d7b1ccce4cd132e473239472aef516c1e2856698a3c5427ac766a3e5874fd7b11d424fa56c6c8aa8e8395b4b1fa6095aa3bec53c678e95a4751b2d7,
  0xa551c89a2420d1d2694244c50a2637a631d226835eb144d9133ec929f75520e20e262f9bd7a51cbd3154241c8ea845b93a
            ]) (by decide +kernel))
            (br 88
             (chk 9 4 2 2 5 15 (p512 [
  0x20971d2648b1f6336b2338cd94bc43c5724d9065ea72f90da294cd20495848fd45b254246c4ccfb8e8c9434f71d60a9b20a78884a3b3346d41648c950c4e3e97,
  0x2c3f606a497b358e9334e5090b2489bc11333c75722452a857c8a90bd339532712144ed631462c75fb0382878a8245ca4f70a246d19a784199e4e40d5789a159,
  0x4b32e9ea9842b24c59394b3f42e5f223c9c5c8f133e4e8547d46c71f27e84cc9cce2f86699d4628d7740cfe3799649c838a593a158e3e6268b2ae8189578aaa1,
  0x17a67867942cd30465a6650be4a2f74d828bdcf941d46414b312a3c4598d30305ebd8291b7ca6cce26c2bab65ecf9566ae6718a78ae681c1e267f14b7e8819ef,
  0xc9b41e6620e9b44d2713683a4ec94764a5f15a23b091f4f950a3e3e450ae44764f1b1f2990a1215f244dfa615999c7d8cf3e47cd1c999337ca3a4154b1fa0707,
  0x4cbf51315a4ca07271554757a509f29b17a50966136f746df60d
             ]) (by decide +kernel))
             (br 103
              (chk 9 5 2 2 5 15 (p512 [
  0xad9df23e494a454520b0315a4ca36264669397c95c3255a4c99cb6b31297a882cd59b5656b9ca8e4e514424fec3a6c84dcd0383893a3c51a7f5b26c4cbee8f13,
  0x66391551966998d83b5ad5b28e55569465814f59fb595bb3d5cad96e67271151f5097a9fa15b0926460bed1b8191b3ec8da675b8f860a6ab5a13152ab291558,
  0xa3c248b20e4cace522428adad354a4494ce4a6ae2f478d4d4624b0563d1c29e45c65218281ceaeb384b269622af928c54a7263885599395192956c245095a8aa,
  0xac9c38c908564c24fd27a8ca1aadab8c981d3d2e475931d4848b6abbe58e26d152b69e842a5ab9314bd9a884a9e2f1e3654f5931d9bc6c548fa929162b56627a,
  0x451ed6adca60e17c9b52c8b0ff073ec97a7ccc1743b0fc5fa79462aea5c24fb1e37f19a7e9f6424fb8e92c789fa5dcada67578e9f29b0cd476ba8687ca8486a7,
  0xfddc90aa6948fe2fd3dee4257715e6e3dd3630494bc48e85d1e27eca48ea3242cf70e1f319b3dcc6098778c7d2efb0c94d47a84b5ca5c2458eabc763e56dee3d,
  0x2e9f6b0c72ce06cd9194e4398fd734d9155751914981ca6ee22c7be6c4c62a8cce4839ea8ca4b55232b9be464ca69e49425e124c49782a6e3f4b20656c82a3a2,
  0x4b95a2cd323e9162f8b31f5252
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 15 (p512 [
  0x4a3e26cf78eb2606166275364351593be6363e4515927ca748da243c48ebe57af70c57c87caf48b28dee55cc98dd3ca3b1e0cd67494c7be57a2e48564c9e66c7,
  0x347e0ac91394d8c9a585e9534f19293d2f1ef97ba5c4c5274cabaa08f592822e32f747d922cd054e4f7554c97c92725c9b23ea7a82f51368fbf48e9fb250f79,
  0x152742f51532c9d8e922f90737e91b7c856e5aa58291b26ccd0e656a653ac93f91f0c5569237d33453d5a2f49d3164e398811213ec9c39d2c2747522d963c4d7,
  0x434cd17a3a8759c846e269391b49f1f3364be4304998992765a0644e3e4b4c91f41f5927caa506294eb05133265fa8699a32d131a50347e0aad4e91d0a2f515b,
  0x5fa454309523ac743e90620cf15291d37af45e91b2371349e66c97c8ada9428cad93af4486665e94f29f4b1ce0e2f5f6cb15264c0e0a22644e0ac98f85ebf519,
  0x229459119294654e912c9226b30f564864af449d92c1528c11f6c93e4a587e2da06475981b95abd4dbdc1229d5e87bd2d66b9c1e0a8f12d24a66133c895aa148,
  0x6df228e83be626b309b7ba0e8989d44d577ca8cb08fd7ba622e4f5658f14d8c94dc13c5b2464e57227070fb4dcc3c1d3a9b32c47539305360de52a6cc9a5bddf,
  0xbd3c43395a49478c5456bdc8fa2a675ec14295ee2859664be481a1abb8fd314f53993628f0930417ca522dee83b260a22cfb07bb25472f6968d9cc7ba
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (br 141
          (chk 9 6 3 3 4 18 (p512 [
  0xd2583312df22f52d1fa454fd84ca46494f54df660ca9ae78719b5784c745acfe4a48faba3f334b91d122609096489d99be58e3045b1cc1cd9a60d5c7ec7d4e9b,
  0x39cca5898af44366b1d21253b2448a5b397c89955ca72b62f67a56c9acf6af1d4e466a5a3363a7ca45e243486bc52d45444a125252d304bd78ce55551c9c7e8c,
  0x2da141aea70353d3c0eb0347c40e128f9f79b2127ddfc5c99a1f244a64c12b57a3f6074f4b8ad0be6e4d43ecc6a52a69914a8527264b262aaa53259b2926af95,
  0x652fd638bd40c7eacca321250a660a33e93284bc4fd8e9094cc6b7ca5c1d499be52e51b1eae1fa631e266a8cbf2d6f92ce6e33478c744cbe451c3423a7c92cd6,
  0x912e3b651189d1f2a119a8ea94c9b985cbc5154f57d3260619a3b3e4bd256508cd5663a4b5f2fb2e65f4757ea1a7c9fc969ac8ac0eee16203ae69709728e3a42,
  0x6be6520bb11521849fa3f5f72919a5190a539f71d23a55df26b16c55cf940c28dfa78a652e5a8f9425767f258a32fddc5ee5254c4b3c6ca1fb294f47daaa54cc,
  0x44a324cd1d5c91d48be45cdf20899c992f9b587ed951f2ca81a3e97afe1c4a6d63e53faf8f91f26b28d4f97015b5098d1f737c8a
          ]) (by decide +kernel))
          (br 149
           (chk 9 5 3 2 5 17 (p512 [
  0xf090b060a7ca9dea3e51540cad3044594e2598ec53d64b4f0a7828a2c25ea64860c154f9c8aeddc305038ad3d5b1197a9452b507829f36bbd89cc15253e67f13,
  0x74c523aa5de484a3b651e23e464bc6f212cbd62cf4acc564b6320a90a2a456060cd3c6131d455034c92914e42890a6ca764c155a14219c76458c12b4a125a5c5,
  0x40e7aa2c2531115789f2849093e4f5a9a6412d9aad8e8f53e48a95d8ea1281a65050f56395769df2c11ea4260aad908c92f6ad18eb50669e33d84a631d8f878e,
  0x8f8993e47d47441d321f2c2a325184ae42f51d4c88b60a9413260a857b2523e294f960a9c32464e051d508b99098560ab5ea9b19a818f52f4b529c5097a997c8,
  0x52120e4b9ef1d19a23e3a83bc4f95082864a98a7a78c2519063c96128a9e3051e264aa71d29227f7324a8380ed65cea6f95e84b98f051154860aad0f14563a99,
  0x1c26ae454a12baf59f8fb2330541e96a72ae13d062d83d5827f0dc57265162152ec707f01a0e41e06bf0ad5a9f641d7e5f1227b9e2334c92135792a2a17f252a,
  0x2b43b1927c90a6b22c5c9ea18d5a5306b51c9e4bad63c42b4ae1f8370
           ]) (by decide +kernel))
           (br 137
            (chk 8 5 2 2 5 14 (p512 [
  0x6c335ebe51d5091d4e4b988cab6536b2e607d9cb1c97828c725e33093f5ea266f53f55b14f198970723a979692d2929cd9d5b1f65398f8712e4794e9ccce3e9b,
  0xf93f4da192fd3e4d64b4b9062128a9f2cd3f415b054259a1fb497cc1c819ab14c96973faec4247d669820c782ae64250725c2ddec076b29e638b64b8cd7a25c0,
  0x250c906c5b47a9cbf272204c530460d15fa97828a723e52173475ccbd142977c8c1212cd96bec4ccada67072672715b829f383198a7a1299e6c5097e3ed334a8,
  0x2334916b0ce724ba8ef532ec197d435fa96cfcb0a1b7b262a29
            ]) (by decide +kernel))
            (br 153
             (chk 8 5 3 3 5 16 (p512 [
  0x1ab74b33e21ac0ce59fad983b3dad160af0d1f34923a245f2a115a4b86720a7cc1caad9d06bd5dc9c18c4b4b825c4f2c496a9a0c5b18eab857478b71d4d8bf1f,
  0x5b94d3c3f68ead97ba7963828fd77071192e57603189765c388d2d4b88307c4b7b96722c5b51c4b8ae5323c3f212a74d8befb17d0c186d5c1b59c20b4766d554,
  0x1e27a9fd42478f551547b5ab7291f8be3343150d55642f522a850464894756e9f2929eb586352c47dac46f9458bd172f921a19942428a6ca61221b6ba2a6c509,
  0x4b0335e98256d6b8697f10dcd8cd4216d4717cbfdad8347a6ca7b06258f590a4b6320a8aab6949651f4bfb5866d7f2b94f6b4194b19b2b8a76b47885242f5514,
  0x56d
             ]) (by decide +kernel))
             (br 125
              (chk 8 5 2 2 5 14 (p512 [
  0xb07f8292d2f5fa4cacc608173f8e69b7bace3f4425fa4cc74668bdcb54b5e8ad4a4f950c647ec0ca58cd2b5423c607214b82b6f796c743f52e5992d56c366f4f,
  0x1f538bd4b80c4b94ce62d6bb2428f8fd949297ca5c8fa9d3623cc120c5e953599cc9b2f91d3e4a71737b94f0533e7c26576598a15697b046838c82fd4d4b0be8,
  0x831ccb5aa65685c5694c426528edcca9a9652e0b1f4b816d1ecda392947454c9e4bc7d4e9b296d38a59192b4468fc852e54c6330e31a5c18ea619bdc2a7032b7,
  0x5392e1f89756d4b29d1e635ec213873dc974fee641840e429ba5c50a9ed62631940d09a592c428c947962609069b97ca284b3fa96232cd4a4f11e31d7b87b896,
  0x103
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 15 (p512 [
  0x907353b048f149bbca425d472ce427b8fd8a88aa12b9dde5283a2e0614e1eb394dd5307639d1e129b40c16ac72ec97b194e4c464a5c20eca448e6a74dc163f4b,
  0xf5828305eb0515733be482882d8706146bdb5e8c426335ba383f2e453d46f110548be6c66b0b0ad61290a324962a24a84af484cb496ab60a4150994aee4e4548,
  0x2ccbb1e23c6f259a629b1374f828cd2ae7ad1cbd94c95ee24af918242a5b0518242d550722a4852d82d8c8cb247c8f12e519a3a5223d292652164c242f460972,
  0x2ab490f18aa4aa3cb42c2c55549b7ad6ca7c660a20cad1e30729ef54c451e52788cd20a9489920f36c92b69e205354c43998f474d96153e73190bd2e76353e12,
  0x64b1168397eee26247a522d7694142da3e12cd93866bf47ea4af11e27e96641dee9ebb12d49446b9a321fd36176636aca7c66b6139408cd2b68f2116a4c64abd,
  0x832fcb321292ac68f1665f8be27a9951d55484a2c1e4f290ad84aae3c4837b8c94b8ad18cfd4e4c90b317d9b0711e4bb0f1f8e86b41451c975747625cd615d6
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
  (br 79
    (br 153
     (br 141
      (chk 8 4 2 2 4 14 (p512 [
  0xcc4d5b33cf3136d1d3d4f570a9a69361375725de626d1d48c9721d924644c90e21d92f1589192ae84bd46293a8abf57ad70972989ec25368e9ae4b4cb55f4717,
  0xf489a9ef91f28ec858a5ac531f31309623d3c2854a44a6d922d2adbc4fd4244c8c5899423274665be4b4a4253df253d13648b184c748eb3cadbcd2e14d09cbb7,
  0xf93f45368c5db2c6597649b24475fed19975314f65d7d6b0f5a78c9336463d4a18e80724d6b6055f7ca9c3fc8cbe4f55e8f13
      ]) (by decide +kernel))
      sub_0
     )
     (br 123
      sub_1
      sub_2
     )
    )
    (br 136
     (br 97
      sub_3
      sub_4
     )
     (br 139
      sub_5
      sub_6
     )
    )
   )

end OMA.W315_119_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.W315_119_H4_R1_H2.closed_to_goal
    OMA.W315_119_H4_R1_H2.init_r_bits
    OMA.W315_119_H4_R1_H2.init_b_bits
    OMA.W315_119_H4_R1_H2.main_closed
