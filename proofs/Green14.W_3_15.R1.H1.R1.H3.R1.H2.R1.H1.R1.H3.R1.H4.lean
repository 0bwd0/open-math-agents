import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H4`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H3_R1_H4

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 ∨ x.val = 141 ∨ x.val = 157 ∨ x.val = 133)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hr104_hyp hb145_hyp hb141_hyp hb157_hyp hb133_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr104 | hr119 | hr217
    · dsimp only at hr104; subst hr104; exact hr104_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb145 | hb141 | hb157 | hb133
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb145; subst hb145; exact hb145_hyp
    · dsimp only at hb141; subst hb141; exact hb141_hyp
    · dsimp only at hb157; subst hb157; exact hb157_hyp
    · dsimp only at hb133; subst hb133; exact hb133_hyp

private def rootR : Nat := 0x2000000000000000000000000800100000000000000000000000000
private def rootB : Nat := 0x20022020007ff400000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 ∨ x.val = 141 ∨ x.val = 157 ∨ x.val = 133 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000000000020002800100000000000000000000000000, 0x20022020007ff400000000000000000000000000) :=
  (br 135
   (br 69
    (chk 7 3 2 2 4 14 (p512 [
  0xa2b2cfa97431f27ab14ad26b251eb1d2963b9923257240c15762443d68f4b3edfa185a2add6b3d28ea18bb4f52931410d6f5742947475ea086c71225dca542a7,
  0x3a8698c9431e4a98c144389d6396f51509428c77ab14495317ea922dcbb4c60a2753f3f5eab1182244f930692848609770521325475425ed5724f0596ca460d8,
  0x5ca8b271323064ef54c4b
    ]) (by decide +kernel))
    (br 77
     (chk 6 2 1 1 4 11 (p512 [
  0xc538aba9c975d95603b51ae4ab5bc7c2feb629ec1225693e490a635b5dad63ed6bb7d1c2ec5c98655d5e0a20ab39f4fb1f282a869e16e5fb3482a1292aee8f29,
  0x1055bcb927ebca62b129
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 18 (p512 [
  0x4d1d29212829727a9218f9e44f6629085c956bb8f8ad94b043d5294090e2b45f8cefd30572a310a7a85daf4f5284cd9571f61a74849595c83d586bb4eaa54e7b,
  0x7711e3e47d0994a5d763ecbb043ae4aba38bb94c24485095d99a2ee8aa3cfd62067a3bf412afd438ce7f1bc4f5565ca524a51f1778f956774ba0e2ae8ebb4e8a,
  0x562fcbb0c560a0b4928298a92314bb3366a2964aa1a5ca443884a9e548f52f5121b51aab12920a7aa0f4755afc5152925307a39fc9ea0e9f14ba1a624c6ee28a,
  0x298c752ebb4ec7c0bc96b0546619528e8b73ecbf3e47ca126f18284a9c4c9f2849627f182aba4e7c93a84a5d7620ac1212306ae3063ea1524a791f56d4f82cb5,
  0xca723a3d4ada7eb9a2afa2f4531e54e5d53f5bc93d0d452bf8b4baec4886f25e8a1dd46b75588728c28d474394eab05c90d4e0b1a3a3b453e464ae4ee57c2adf,
  0xe90c9392e4492c5e8bd98931214bd3d68e509dc488a2d1c6f559fd76a72f2649317ea722249f7d9ea30cb126a56c4f962773ca7e3056f4baed721432d89e3fa1,
  0x567d8fb2eedf4707aaeeaf1d4e8485357aa3b434c42ee8e2eccd9f91d4eac5733d165a38c33f92e4c4791227ad6c9726231d124b844d1d3d142813c95950cb94,
  0xb14ed1c2f493c15767d9058e87da864badc47505a1d5c50e4e475354ba5b6f2867da3b4520a7ca3a7ecc4969f27e8bb2dd028e896add6ac528e2f67eb15582f5,
  0x1eac70bea32e47a9422e545469052f4ab519dc92a4e3d481a28a67f5d87f1fa1fb3141cb5849459faac98bed622f4f5146fb1461f4a33baec0bd98bf4f5559f6,
  0x13f0bb28d072963a31d45156f5416832d16e2ed4b63a8b311463f97a7a94f52df6
     ]) (by decide +kernel))
    )
   )
   (br 147
    (chk 9 5 3 3 4 16 (p512 [
  0x320aa0cb4a6982f505aaf4a75d9ae16abb35ec3099e92d1f653a2cb5a8c8294d52d4fc2902bb1762ed8a61b0521948a3146c14fc5da7efb15750e9a9acb63eab,
  0x150908d2e51284b04465417ea0ab299290cc4a5a0b3f5d8a5c24fb1725ad4b51933310fb7e909829764143ebf54544a633f58831682c12c4a57a8a709d2e5769,
  0x8b51425d7663bec4198a22f3d31e127aa232d5a8a2d2c4897abb18e4c5766099e1f2a12964b471165d9f2679595968b3d4a6329d1415dc7d63ade5aca352e124,
  0xcb4a68a3a3c7c1dd76bd31df62ec60cf47dc7c9a93e63b345d94e67992bd4b9297a9213f4316525e9ea7ecb44d5317e9f294bec335771f508fd1fac712ba3a87,
  0xec525ea718aad5da4214fbdb1cd71ea29562a3d2c8485c98f755955d4c986bb18631cbda9761829eb2d66ca428efd315298897a22d1127a94c265a212bb3f494,
  0xc465494b4c97e9ea22c8c96b4b4145aa0a8cc24cd5ccf420a649f6fd5d84cace083052d59a64aed731f16bb992e285f608a618c545c14fb60867cb4aea7b0518,
  0x73c59bd7614652b1c264c913264d258e5caec5954963ac5f633c7e8cf2958ac72e45190530cfd459999fa12b12c21fa90dcd8e5caf2515258c8fb32662bba5d1,
  0x53d2b176586973f2f2519faa5cb49fa9624c9aa5c84a4576b90b1639724670e539ae33433c58a2ee6c9b1cb99583154533ee6a18b91f3
    ]) (by decide +kernel))
    (br 159
     (chk 9 4 2 2 5 16 (p512 [
  0xa2ec515eb419096159c639673ed315889898a67b1dfefd6645dc2419339425fa2eca32ac63976c92fe436fa5d1ca082dafaa2b3cb710cd3947ad8777da8dfb1f,
  0x465d9f75f2967d97228ca1ac4ff7ed34f54753590cf49886d3145dafc67a0d8e4ad315c95b4ad5619f614c5f6324fb4aebe31d3128a64b155b3ec2752fada8df,
  0x2d59e58ae496aae6ba74415355daad2e2ec6196f4528a4b5255d962ab262b95192f2e5356681d59eb52dccd19a5a9ae8b0cf6b92e5b972a2a8dfa16afb0b15a9,
  0x126c725a97a8c5ba3a97ce44e8b796a92aecc45cd8a7d89328dae31ece2e482d9c9ab1e63091ea4e8af9ae63c25899a9fe8ec86b6cf0c1559622ad7655c304d7,
  0x94914298bec96a632b639312f4f55c85a98f674b4c51773116f2ba2825a63a6a5b4bbec63a4a9a9727fd2dfa27535514b916a7f8fb638d751bf4b3bd64224cb5,
  0xf902da4d394b68297da4613ec1f65a2ac9d98a5ea30c3595399aab2888ab31e6295a5f0925e126972ed6a54
     ]) (by decide +kernel))
     (br 165
      (chk 9 4 2 2 5 19 (p512 [
  0xf41c83d854531c7e9ea63c84a78a325e123f58f65679571452962282d7cb8aca524cfb0adefd1eacd9e852d5c55d8acd9868b92e16f175d8abb0cb766c26532d,
  0xb58899a4d57a2d5ea9d131524f5485766b888bf5053d4afade12ab9e8bf20a668cd417163350636c2652970bb6388131e8a28cc75594531e6235ca12ee126694,
  0x52cd1354e5fa27cb3aeca38484d4ff7ec852b242c7b285a97240c44f516f5cb04af8959928cd7d1722e8cdbd73092427d9029c9f284a6242562cd09f304871fe,
  0x8569f74718af51f34984aee7a8b28a95a12504f92564e66387146c11623ed3b091625fc868e2d4c52425e9753d49d3e5095f8b15aaee7a13551d461ecbb5fc26,
  0x5567f0f94958e848909254c5f2a6982fd0c33166a98c2576262444f9c3bf433aae50adf09282f5588c520a7a94762aed219486135c8530cb0bf492943b09317f,
  0x96b095d8bf2ec5f9865dbf58e4e450ca56f53d17485f61eabf1ea4956a98a0abb18e43a2e1632b4e5354968e524f5494a3a8e7afd112595ea1eac1a08bb5ac8,
  0x7aa4a41af8b524a9d6296f5847d514b9a4c25773d09e91b052a4ad4d454a842dece8b8f52b6ea30cc92dd8abb84ca45a93a4a49d3d83da75fa16aff20a628bf4,
  0x988c928d452ad31848f563aee43470bd126629089d2e4ab5a842be451d17889eb61263457e8b0b044ec945d5ff3507dac37530623312623f5253d49aa4abd20a,
  0x4d4bb3e4bd55cc39f7399883c9a44eac4c3958f513a5ebe5319284493a495316293158d14b90f5314c320f194966a2731198aee121eac70a34e9ea84ac460a82,
  0x3044ea25394ac28cc34e8ab98a7295c24c78f51eb3590a5628aa331ca297709486623d52550d2b16a1f7216387731d7735b2b3c
      ]) (by decide +kernel))
      (chk 8 5 2 2 5 14 (p512 [
  0x8abb0f9b9a2e0a7dc26f62ecfb5147d98a9788399abb4ae135b0adbd5766299e889252b6a1ddccdd942ecfb67982fd3369f6f2d28485099a336f70994d5e5ac7,
  0xbf5dc64fba39214a6862ef4728a525455292f2b28b2f2d33112fa3a62fd0bb4c5fa94c643068e4bd3156dfb41ab8979413ed8b5b12651451526618ec4c5265b2,
  0x5564ba84a2add318f95b4c4a1d856f9ecb5fa2d4668cd5747194a320d75b17e9b0c394cb458c665e2aca7157292f6b7a7c25475705591729829f64d5fa4a5450,
  0x17e2acbf84c6756415f7470b93fe82a3aca589191058f987232bfa3cbc4bd82a0a424bebe486333d2825068e8c88cd75215ee7a57cc15363f3113a559395241f,
  0x82a7217e5afd27a538559fd1759ca73ee134f0ab57e124f467d9d87035bf6ef1f41d2e5144268b0553d0c82921415199aa529c909
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_10 : ClosedState 218 (0x2000000000000000000020000800100000000000000000000000000, 0x20022020027ff400000000000000000000000000) :=
  (br 69
   (br 127
    (br 125
     (chk 6 4 2 1 4 12 0xbb2847b2dca196e66d246396eaf1265d9298a90a9e99a5b8a196f154f69252d3f57bc450d6e60c1511 (by decide +kernel))
     (br 73
      (chk 7 3 2 2 4 17 (p512 [
  0xcbf4f51193d4fab73c43e9429f163055d94a970f1a187ad351d3e89a9627d7e9ae31c7535c6ba945fa7532253033f4c729ca1a7e6bc556e35c8a9212cadd5aab,
  0x2b78a0a6724a7741caf618bdbf4af2ed621ae46c140ca592166657a06f109faed2b8291d6e08ebb5ad7c5093a578b781af61078aa06475d8b72ed3ebf15f5b84,
  0x20ac306b2658e8390e4adae6f13f09fd6d
      ]) (by decide +kernel))
      (br 85
       (chk 8 3 2 1 4 14 (p512 [
  0x5e35186d23d573158383f1ec5f31d0e31c83ac4ee7f0c1146621e288b1e862ec7c94ac15087ec45aea705a9233135c4b90322af5239f57635c4567f432fd4eb7,
  0xec54439768188391298a86fd263030c77ea06bba3898c0e5216aaf28481ab65dc1450be492a7af58aac42d8c14acbb23823aec9d0c7275e3290af1ecad15a5a9,
  0xd378d1ca486e445ae3f46f63911242d74c43f9e853edea5bc65281aec7a8d30dcb4b1cd7a38b52b44160e1f2067aae4989af3d5d8a3a3af51845b1f2a14
       ]) (by decide +kernel))
       (br 76
        (chk 8 3 2 1 5 13 (p512 [
  0x5286af3e4a13d62a2bcb727e989138322a48662c312b61976579ee06b1034cbf6199234eae88a15fa0d6512a4bf7a91d295e23b83f9a62db0c5da5c5dafe069d,
  0xa4f70308331caf285862147b4f9053d45fa0ab717e8290a5ca7c9ea951215ad33c44f63a4192256ae2a51869f3fc544848505dcc5439ec445f90a4babcf57e90,
  0xf90ae952b45b8fe578a92626bcf4757e8754f4f11a64196ef590b0c1fc8e34cf1648cd4f9ec5b81fb4d862
        ]) (by decide +kernel))
        (chk 9 5 3 2 6 18 (p512 [
  0xea869720a7a8fd19e2a9fa7a2c4a73c6674b81857ad4f10d6177153e8760c47e8628acc56718c3f4b2ce2ec573e4a53ea0c2bd7658a5c58881a9cb198afd36b7,
  0x3135e967b2d22154b445fa2d5057a9f4465053ea42444f51195e08e7d3da5d7608c528ec77256999e2470b8abaabe1c5757ed683097a9ed6bf1625d8238f6bb3,
  0x3b1213f6aeb3b0c5f98c2b94e3194d369f14a2142f8297e26232666fd1eb155892919daf2ce2a50b5f13e5491198ace6bd2c95b5e55cb3abd11afe0c57a22223,
  0x9f55ab116a215622153a274a56089d2c505569058880599c50b046686c0ea8299caba5dfa609ed76414fd1fad32fc56da62b4fd4469747618af142f917ec3838,
  0xe57869977791c4c982877254bb34c7d3a90efd1055d9a62fd050ea82aec42b4dfb1503bbf5865dc0cf62df0313482d0cf91fa8290ea10ea829f20eafd2b8f643,
  0x126d03037834387722a8730c61a227a90e6714c1eafd6190f07388d314c7ca6a82e0c7a8d343c45070ea31c5fa3a6a978afbf4f583a223f51582b0d0a0775092,
  0xa481a9d5ac91722e4f9568ad838c709778b5c910fb2b12e61c1d114e89705d33b5caf5390320a69c1d12a52064c507469ea57d3a12e699d4ae12f033d4de222a,
  0x67222d73d9fc81a96285f28286725c5a9aea74fca58433d87b42a76662bc9d29c42b5d439e84ea9c33aec4e94e7b4484bd2b4f5fabb4a49ec862230c9b31c8ec,
  0x8c8a12143f52f5dc644a606429edae51c69a3b075f92988a7478a0a2fcb92a5058390388a24771e282895c1d76af22a7e95a3b84dab4cd234912069d3385495a,
  0x3c40ca85050de4892a239ec568b7b0ea1418889fa67a5b1ca595a22af9
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 85
     (br 91
      (chk 8 3 2 2 4 13 (p512 [
  0xb3068e18303484bb3d45a976fd1419fd7e222876157c9e98ab58e8adcfd0f5adf2a710ea691d5055e49895534c541ca756c8e98e93b590f53d4352c3ed7df315,
  0xeb118e84f2554115e28a0ef92c23e4df1dafaec51c63b15fa41612425f225d3114784c444bc160611b054744151236b143f6235f3e67e9327a9483741c6baec7,
  0x6e8395e2b4c7888fd3d63a4e488d2d0f28a94bd4829930317d1c3d5f22bf0931e22571217ea4a31dea3d464a0e7a9ed4182862bf4f506e579ea839fb051
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 18 (p512 [
  0x3946a120e51a1ef5bb91d4d53120f112bc588b128c952955e4d52b2af09888515fb1153cf4788a734cbb508c157ca4528c53d8538a7b49f67b5094715af926f9,
  0x5af56487f13134dfab79e2928fd4548a9e2819f871324f51ea3ba661e43cf124afd5192b8185dc0ca11255da4d5b4782c741ed5718b072b87b1bc9f3f8bb1298,
  0x263398c8af87ac49f3168e2d7072950f5352d7a81bcf61faeca378907146a12bc5ca7a63946f50c77ebc62a30c449252d56262d1c24d3d569faf125629b479ca,
  0x1e29f90f3ea2a2629fbc69a454c534cbb7e9151c52921d5b070c1515fa2d489848c52b4d7509274acb55792b49cc121e5f7aa7e8f0527e41d311034fe72afaca,
  0xaa305d225fa2ede28aa645a6125a86d05f314d5fa3f4a55364b4317621d42425ea14ebf45462aa5432ee82c110e60a8629aa546869b5cf653d622867b2c576ad,
  0xa4549385f0722ac1ad85da132917715a185da2b2d182f59e84387b95a1e7fb587d8f30916a495a65c8a72ecb1224b2912c53dbf421c712228d1ed8a20d622a62,
  0x1e960f65198afd41e821ed095f8b18cd1c7da8e25cc75696a18a9e95b51ca79f9ec5a93a890a63da5dfa3f42536969909a5d1deac914a83a9e60935305072962,
  0x1412968cca46bcf47e9ea1
      ]) (by decide +kernel))
     )
     (br 91
      (br 136
       (chk 7 3 2 1 4 11 (p512 [
  0xe7a8589825dc14fb8484a57662a5f0596898d1cb91f64ba1cf57e83d525a3c24f75aa0496a4a3dc9b4ad093ec3f525acd2e8e0bb25e0a7dc265226cc930e42c7,
  0x4ad7ca31522ff167abdc51a9c5fb0451552608a3097cb606c5496127b949415eb291e
       ]) (by decide +kernel))
       (br 142
        (chk 8 3 2 2 4 13 (p512 [
  0xfc5526f125a90a2a24d151646b7888abc4af3f4789ad7243df23f45c9e2af126972d502f51472ed86518bdca49941a66192af484ada0af54b61e2ed2e499f6c7,
  0x5ca528158a4e0a1f47da4df3150d24fc61a24971ec416668acb41ed5a4aabd7629a52dacbb538b9054754843aa0a8d27e7c92ead161829f2951f24895eb52c29,
  0x2e58b25b312948cd3418d056493340c65254c95cbf5210e22ee9e2bcf940e52162fd5cc3c87853d84fd252979c54d1025c894d1cfb2ec76af0819c54db08
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 17 (p512 [
  0xe657591194a58e959474ac4b9f7290d65a992c7408fb5c9f55e31c9fbc4f713e27e7bd1d46bf25ca395efb4992f2af2b1034b13694a57151730f22aa5c95eaf9,
  0x324e49f3dd0f45686a321e4cd31a3a5efb18e66982849fa28dee7d0f61c4c961a1e22b0543c92b268619451b1cb9324fb57429154146b9f733494828c7928c52,
  0x29b5f59cf7037d98e2bc811f52904f3ecbcf52ce19cb11ec8daf8b997c0cfb4ba4c488878d46b538b943d624151914ac73048289f619aebb30a35a6c4196a28a,
  0x4ccaf03b35c2fa6aec3d9ae3bc0c81a1c588f64fd574bef695816922890b958a5e46cfc7bc58c502c7b234768391ebe27c27e8ea32d405993035f98d172949ec,
  0x8b11ac539738b14f6b0bb28d4e589ec3598d0a4250329cc57aa041ad3325e127e9f6265574b53f25f0725d7628ea33ed8a16ab114d1f5763aa162ac7172949e2,
  0x5134af0f5304c98195f29629945a99a5d8cd2ecb55889e94437584714685dc54970e252a24870425d2349a3d94d21cab88e9f18c6b9767b192a18cd94972b157,
  0xfaf50da40e6296d3464cbd7626c8725a5dabe2af115e428af40e9a3d43b8917a992f15d88d4bc6b9725d8ba850b2359dc1ed4d81976648c90d4ee1f3d54e25ef,
  0xbc71294256851dcf56690f325294ad5eb110a234c981946146cd2b4c9237167aa9c469361825c94ac5dad2f819ea0c318d2c96a5ef514681abd8a2bcb5254a3a,
  0x4a8cd8190a2bd32a68
        ]) (by decide +kernel))
       )
      )
      (br 79
       (chk 9 3 2 2 4 19 (p512 [
  0x76360a1627ad1cc3093962bf3ed4ba3986fd16a619eaf75c8a32ec9324e8ccbcfb12d7b8f5296f9698f78cb0c7b8b930c19d8669be4977e8c33ed2f84b253b11,
  0xfac328e9695f0f5c8b799c9718634dae4bc54499ea56a9de23c4465151f3337e8f92ede29303fc3c83cb586f54ec7434cfb0eb5fa38ad1ee56a1d2f2ed864256,
  0x8617e3d4bf5cd1cd35884995e15f3da692ef12e46994e58ab462a65930514629c509a657d1c619a7157e91543caf34e0a2bc4cdfaf9176c92ae8a9ea96cbc455,
  0x13ab9618b997bd4508a1789ea5c8bb35cfb49883aed5e45478b167dd1c78cac5c85ebb9792f25f2719c872670724e6b8d72d90f1521ebb0a5789fa24d767aae5,
  0xca341d8634cd7978a53e864a1e495a7474bc529f6ae9d16ab917e7d9572ec839fabf25cfb0bf2bd4663a68bb187072b4fb3aa4c515a65c9369290f8394d1a69d,
  0xb5f15e7504d4295e8725e0c82b68e3f9ee671ed07438ad4c90757c618f6519af47578d330c5abdc891aea70cea110761abc30942449f50af10a31eda65d81d99,
  0x284af16a4699
       ]) (by decide +kernel))
       (br 73
        (chk 9 3 2 2 4 16 (p512 [
  0xd5b093dc5dbd6522ecb50a97b976c30f5414c35d8c957ac572464bf1865f89730cbf84b253a3f52f415476387bb0cd7529451924f463afe324bbf5093edf311,
  0x760ff6b0eec7519bf0e464af15e454cd489271ee563f5078eb0c3d8a2c95f8cd3252e0b1669e3490ad5d8995fd1df6f90872fd862a45790225c5fb0cb1628c93,
  0xc65317eac60f0515e6b8789934721c649e377618d797833aeec32d8b511c6318e9cc1c4158ec507b61b5cde495074bc5dd865b09d789ee638c78387520aad265,
  0xb0d461ae8e8b2f117eb90b6c70bb788c57eb24428989b49763ac5321ae439729488735e2ac351c1bd86a3aed5a25299bc4af97e57977150dec72565da8e31c63,
  0x9e2bf1863d4b5a398a13a5131463af836bd52131c62bf532152c32bd5ac916a2ed626b8bb53d8635c5a90ac978844a5cd72bd0210ac33154763863abe254a56b,
  0xfd4543aa4a52837d94a52bd733d68e61cf5b398ef12721bc98ccdfb1909d7e
        ]) (by decide +kernel))
        (br 151
         (chk 8 3 2 2 4 14 (p512 [
  0x95c8c3638c307b6997663ca43f5a6539763dae418efd2d50e316be94a762218643ccd110a56390eb106f3d94a4bb143da9d5a244c32063ba229d15282b1532c9,
  0xf2b90cd5d95c2edf29d3d8d331cc31866996a4158f2b1a63edf3391196392e7dab50eb114d3e4753d90e8287b57c2d4a7a4c1442be5e21ea7b16b0509b2ee92f,
  0x82aee22c31a69491522ab98293140d498e83bc16be4447ea3b054263219b0530c5dafc1865f9fda65dca469a225d8bf1fa66c752b07d17aee0a15b053f5153d5,
  0x3158e870c52eca18aa525347f27e81b14bb4d65651d8b2663d68ebf59c8285b27542d72b7070b97ea0a771058a9e21eb154cca169b1e3a2124e9eb2918e4b652,
  0x11d1ae7aa8ca71f63d4c525da65a89d
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 20 (p512 [
  0x8f7a097ef5141a3c749593d5dc1572253474ac5d9fb2149c5bd8e9390e50d6b1fac76490928e64bf4f55fd2c568c52edfb2d14d2623dbdcbb4f5fa52c653b11,
  0x94c710e639770528e152f74269631e0af59487ba52c70327a8672b9fc58a1c21c857ec647ecb47aafd0210499262f74f43f98ebb1623d9829ec647bcb484a569,
  0x2be8ec7518fd14734cbb7a9f329162262d3414893bae451a067aa7482a1ec783c741f976a7a0ea1a96326d65058b4ac4654256a0c1eab12eccf4ba38a595ac52,
  0x62a9d06740b15fa20a7890343e8e28ef1a69ec19ca13c4af7e94d82c54a19e2a50bb275421dd5ef95695728e7f1334fd0313a9497ebe3fb5c77286378589e2a1,
  0x51f9471511519b253f5636b63c144e98e5744ebc69a3c6627c9350957ca63470ee132c72e68eb10c7669724c83f4ac5426b5f1fcbf3387b40cf5a39033d47b26,
  0x7266328d66b8fe8727a379077a992bb14615e838dec5216d641d4b15788bb55c6b9035886f3fbf4569352962ab58fd58d0c56e2a5da67075c8b1163253042953,
  0x891294c13e816d5af12fc7e98b0f51843e5218a7121de34783abc5062a21d338790f83894973154c90f51bd43360e32576609078a83fab4bb96b3cc9c8795f0,
  0xfd19ac11e241851205424dab4ce13a5cd7d471bc335a67713a2ea1cf63f4cd13a6f05e389dc408ba878388cab45684350aaf0f51a1435d3a64942a50c5294fd5,
  0x3246ba336513a5d93264a334d5045d88ca0e93a1d3b35212a192329569150b12fe8a2c4818aa74fa0f683a752aa10b12edfa608c5098b1c815085f5d89d26d72,
  0x28c3a90664ab4a2a6aa68bf24443d6232a8cc11ee2a1eca32c458a1c4eca4996283c64a9d
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 77
    (br 151
     (br 99
      (chk 8 8 6 5 5 17 (p512 [
  0x32e8770d93f2f6b2c55332f2b2c2632cf0f525cc98494f4a44259e07d215065f974b55d8cf295937f828d320cfd1fa7ab3c93105619fa67a6441ade3a4a6232d,
  0x83054bc7c9fa9e23e9cc5509ad8a7276d622456982c328d0621c63304a34b9473257e60c81e6c7ca0aac8fa975bccc524fd446f611a56c251507d84a2a1dd428,
  0x24f90b23593a23b312857e29d2e15a4cbfc930ea56b0d2b8aa947e9127c90320b093065255c931267d8a881a0b154badc50592788a530da6474f90f264d04d31,
  0x56bc4f57fa2241613291357e9ea2f20daec69cae0b1522ac3869c560a8cc742b48994b
      ]) (by decide +kernel))
      (br 103
       (chk 6 4 2 1 3 10 (p512 [
  0x1a049d4d57a92aec6090523afb20b1fa2bf48c905b29ea8f8c15365b150bd4b8ae5b85d4c53914788a74b9608a9982972a6a37e882ae5452cb3116e60a862b3f,
  0x8b95d3951c5686
       ]) (by decide +kernel))
       (br 138
        (chk 8 4 2 2 4 14 (p512 [
  0xaa3106b58ea9595a4ad7e4646f5d8f14c52b4e4f927e3fc8a178e27caed6e0631d4ac8eafcb75285d96e56a565ec14f93d4699765b9ea5195aa11765bc7d6297,
  0xcd39890534c989f31d4e63e474d32ecff5fa9c3fcfa9683ea0c714986f8f83fd07052d495afe06b716e47cb72fcbba38bf21cb77c8d317e53a8ec31065fade3,
  0xfd8eafc529f25f9eaa68d330c9f2fd724e929465691a699be4af470ff3f93a284f92f5fa1825cbfd3217a81cad7e40d868717a6989f2be37b0cd33583fe0a78b,
  0xb11315052d619fc2ec
        ]) (by decide +kernel))
        (br 150
         (chk 7 3 2 1 6 14 (p512 [
  0xbbf57a23afd40d3d4a494c45929d13314b1d8b90e45e722ec99a3a9cc5c81a1c1eda6975e84b9a634d5b5b2945d9a699648bb30cc924c3f5775723a2bccd6f1f,
  0x10f032fcb71f68ea7a2b62bc5d1912a82c74c94f5e2a98b741482bc440d575ba5c789114156ec194897164fb33572bb0f54d51d2962e4a6222ec8bbc48
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 17 (p512 [
  0x70f11eaf9bfa8e5163a51d1d7fa866640c95a8ebf2dcd3078af53a5baec3f5034396957d3ab1176265e2c99e830e134727217753a39feb12925160a7fccdf73f,
  0xf42fca0a8f0549576c1888c32625194af13d4515fb1123e99899bf4ad5da56ff4ec0c6996e5fa121a65bc0e56212c92e541464bf34d761e25cadcd30f95b9a65,
  0x3115a3fd6e47cbb64a5cf21e2892d45d9224b8ec30d76a327a9499b51e9aad848bb57429e7b2b1734729ea3a7251e56ff60895b4cbb0b4d155d82ca49caa6abc,
  0x829fa2ed292527fbc69a60c95d5cf159e622fc7eaecf1649834ad1f1053da5c5c94a7a8af471fe8710ea76991f34cbaa2495a3a34d5728ab92060a54d1f325e3,
  0xa81588c3539390b72fe0a9ca2f09ab97606758b4cbf2ec2c63aa3976b71868f91d5c9e25f9763b999190a721da65f976fd1ea428a71dc875e94af14ea8c14ea5,
  0x513ab4982fda99171fe53977872d68ba568e87b4246f446535715a325053d89cd5dff1f6986494a3f5627b21cadaae60afcbb176474bb2c63eb799a5c2b51d28,
  0xfd2b57a59d5f8fbe5762cebb2321f2d330e13390bd5d8bd7e98747608890f63c47b509f6fd294c15f8813fc31e38bc529849fe7ebe441a3e82a2e7fb056f3310,
  0x9ab8bdd34609fa88cc4fb1f6b587b426af472f6ab94ea0c7c2f4a721de3299cb4cc387f9f25cbf4b59f6ad95a9d22f1f23e43a9da613efd29ca38d67d87f926,
  0xc128e9d1824e51d9892b4e65256d538fbc4c391d5ad113f54f59c2ee8e8f91721d823fd5a53e1e8a304224b129e8e8fa3a2574747c58a9e62fd15a53853c168f,
  0x8928e
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 103
      (chk 9 3 2 1 4 16 (p512 [
  0x10be4b50514e8d1e55a5b1fa7a9f282a5c82a8e969093d4fda9947b5a0c278838aa431d638f54445dafcf917a494bd8a88a9647d7ea4284c642fdfa8ac753aa3,
  0x2d4e88627497409dc40a4cf6f712e5f8a1223052dd252fd762a617663057e9052fc5baecfd8a9174a5337b92520a7ec5d291fb2d1fb1121282a86322848d2332,
  0xa651ca5a5cf67f1062185ec467e20e562fcc73ee660cd334ad2e127334acfbb58a12fc929ea5ec448a915639ea1bd772910663a4c58c5d6e204509f67f0fb2a5,
  0x87dbf642891fa18d398f8ff2dccca6970753b848d2cfd1fa772731f609ec5958e7d917444f54748bafc454fd9f8fd4952999c149f93f96a6649bec2c6667ddac,
  0xc7d8adbf8935ba0e2ac70813fcc7509fa18df6176f531c8ba3afdb98639826b15c6f266638f82ddec84c449f87eaf6324452945e5b3927ea9a0a4fdf61773f84,
  0xba4a9aa5b4b278acd2d4e3d427e0c5754c9fcac5760b6b2a6219112ae7e41666b784847d923ed2d8892d8ebf48ebd642414ab274a590e4254a7a83355926b714,
  0x2de1bc5c279021b9053d4a9c25219f81b126829faff21282ca666b72f62de324c535a587dd1c5
      ]) (by decide +kernel))
      (br 139
       (chk 9 5 2 2 4 17 (p512 [
  0x990ea35e88715c2b90e330ce424568ccdebb2fd6234cad0a651c454a54cfd24284ac4519625dc7c8f91f7e93956d7247dff4b1e3333dd6e59d570e2892dd5697,
  0xa734df2336623354a8158898d4c699e25f8be338fec306f18df2b10a13ed5a69a1c8ea953aa31a629c37aedfa568ad29c47cdebb2bca65f8ad0debb29caf2fca,
  0x539ee42adc7baf42dd118296a5ecc5721a71f1767d1eefb1ea20cfb5ba2429d395e884aed9b3119a8ea4a7a8bb4ccf75bbe502106f75286f21c891e4669eaad8,
  0x2fc2757a7f97f6b296adb06b58c62ec9d7fd5d8223f612f2b39356095b6b55e72106bb5bccc414bf3ed6e23e999eeb730d7a3e44257b5337844ace7cb4cbf089,
  0x34d56c82cc6ae3c50919c23ef1a9aec84ac428e5d92659d0689a6ab655d5d5e1e2bb10deeb71428f9575d97e52eb63fd7f23ebb30df256c6987fb0cd347ccf4d,
  0xd764f95e1a71f0fe7d29af457aad820f747de21ee8fb0cb184b4d4a4151f3fc96c4482c943052978aec84bde63570f9a9867139a9ca5e21f6677f83325a0cd8,
  0xf6bb2e613d3d1f0ee4fd4c5dd6edf7f1925e8bb4f5671771f3ddfa1eafd252f125a78c15322fc5d8bb5fc46b652c949fe4e87ea120a2ec7f1f0993f9f41fa78b,
  0x29a7af97e95ab10b17e9e23f47e9d1e23794b4ad7af71a67b83fd2cf77da6214e57b4c7ebf0bb6be8ea7a3e28ead99c5d9474253927d8651d1f2995dee10dab1,
  0x1213f419c
       ]) (by decide +kernel))
       (br 81
        (chk 9 3 2 2 5 15 (p512 [
  0xd67ebb29e6689729572b11f65a8619bcfb5d8815892d4fcb14bc7c54cf2949725d4b93397ea78e86b1625383b3da0c829ea51dee4163ec72e47ca7a8fc7622b7,
  0xd4bf929253f48fa8a94abf152be8f806a724ab113144a9e8f9259492203ea71e4b15cd1c47d33af902bb252a3b1e0a414f53e47ace4fd079a3902968fda79053,
  0x7cd1d8f928589f34747e2251d67afc74a38cd9c9ea214a397afd149a59de629f95f29a7ea04b922ac7998a996a78bf487bd4a6a73151fa7aa463e2945297b192,
  0x3e5721f2fd1fa928d3284daad3d50218e3f97afb1fb1934d3a5fc442861e34d537a9e225abb0eeb111f4cf4e534bda3a9c53471a38de81095a697a9d7e878d5c,
  0xece2f6625fa3f250ee5398e528bb1e2a721cc7a685d9754f26a29e3ec713187bc5fa47cbb176f192c147d8bdad6fd3d5ee4e4bb948a3aecf78f9120ced30ce49,
  0x1ee296a19c9eb293f47ea7a4a94a9acc419cc78f30f4668eafccc7e94219b397dc7c5e8f55bd531b
        ]) (by decide +kernel))
        (br 136
         (chk 9 3 2 1 5 18 (p512 [
  0x3a52c303dd1d629494d3053f8faae4251cbb2b49fa9ea397afb2fc7e97b197b87ead6fb0b2d1cf77ec647b49a744c6a65c93a4fc7b1735f7b8a5d4c5dc16532d,
  0x9946b4e432905eb0c8c93595a62b12ae2fcb5989f62d6333d7e89abecbf186af9f6ab849475ac7b1fd0907b2adfafb57e3e34ca6b06fd3ec18335215fa2c51f4,
  0x699d4be98e5b8b7588af49cac2f4d33d90ac90ce1927dd156e49aec578ab608d331d4a4bab6122b53d156a39622acc7648c72ad43091eaf7548229eeb4bd6720,
  0x7b83f6ae3bb4ca58b57aae52529aa09f6c714bab8992b4b73058e1ecb757aae4228aa58f6ff1feb7062569769cc243f4bb7f993213dd2f1f28ea594b40cd315e,
  0x94b1844168e890cea76984f9fed33e57628a4a96a63d2c69cf53f4d58234c9ebed39579531567db1c53840d2e8ebb0b8d2eaed31a65d8bb2de635f8485bae4c7,
  0xa8a5c94fb4e4f55b97349d1c56dad8e1935d96f4727d72f713f3054d4f5fa52c3ed86f76388d2d47ba729ad9c9fbed7203ea12d340e8eb155c8482926449927d,
  0xecc7a59310c295a4a5492b57ac45b9315caec44b1e122ecc75845d98ea10ea2a4b558976192bb1525aac60b312567d9315dc7607470a1928bb989314949aa4a7,
  0x7f192be55c5596e5cc16629aa4b0923a282fd232a5d4e62af9f7031194c5a6263193ee8a06169952b19f83ecac6998f312626093158a86ae07a5aac495b265ba,
  0x60d5cab85ba7357a59399fcc4fb2ae58a
         ]) (by decide +kernel))
         (br 142
          (chk 9 4 2 2 5 19 (p512 [
  0xb1f4c4a63251f2fcf6ff7e82869b05206ff0a6af4fd1d6a6414f92ae6b486bebb1025c895564b5578ad334f2b115e3e6a6af9fe3f55f3fd395d93f58c7d6e97,
  0xf2578f55aadd423c48198eb711f9f9a6995293318f8f1ec5f91f9f8f26994d588789fb575da64998f164a9ab721ea9a8e9d98c942ecf931dfe1a653cae3192b2,
  0xdc50576a4af63c5394cd5f7ca9a464a7a8af10bba397b99cfc7a9e34db39474cc648d359cf6f95dc7c8f64fd775363ead1e2334f14ce7e3c5f2990919f9e2a68,
  0x673152a63fd53419563c567afcfd5e20a831f2791073f1e27e8a1455065584a4ce41ce61e890b23e92b55a4d8e0fd8f894bc4fd61d4c514b9828f17a96b5f96a,
  0xcf257d533fca99fe4cd6747e9abb14d8f8d698b367e0b19ca530f0f541606669053d4f67c9e34d099a24bb9cabe55d6c95847df6419425acccf140e9a878fd3e,
  0xfd1c3d87714e8ec30b133aec415865d9fe3da9c5587e6496b2acc94c89333b1e3efd16a3f4ff1fb335d8ff3c6062e45ac0c3a8f93c69abb0b581849b34b59ce1,
  0x83132ab63d5c4fd05504d62f7032f662a78a8549652f5a67d97e34d2b3ee2a43cfb4e97747069d06b69594d4c515276d7570d3359fe127572f662a79993120a7,
  0x8e57976f908666903264670ce3b9f2792b498beda65f8a686798d5d763ec7fd04828d330d724e99cbb2067a9764990240d324ad56c71423c4bb2e49d272b1338,
  0x23f3f10f668c92ad
          ]) (by decide +kernel))
          (br 127
           (br 75
            (chk 7 3 2 1 5 13 (p512 [
  0x75bcc4999820fa94aa6bb2c56e2c4c12dcf6a10a58a97a8296a4cc7b4a75ead13a2dd764a672fb0c92c672193393045f298ce324a5639535d8f52c458e0d6f1f,
  0x324ab2f45da24c718e5d94ac10cecdadc338872ac67608cda42a9aed6e3d9f4338f64a4bd2eca5608b12ec5d9635
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 18 (p512 [
  0xd98ec10fb2ae7292abc55ab78327255a663e31c7ea0abb24a7c9fa57f0e7918755d762198ec116a5360a52e06909faaf999674c5212e42bf2b41ccc5dcf67eb7,
  0x9d5e156fd0a5338aec11f6162d3414fb3394e28ed399b0cfe7b1295796257c6088598a42c354d760cebb538931f2c398294aee9e142a5c0cfd95878aecb51575,
  0x829565ea24568f5294ce082d32b9fc5ea529d2a67760d5ca589e2c4609629f1dc325fa7aa743c90a608c14e8c13270363ece87698fd1fa9d2c44e95ab910abf2,
  0x9f90509f82ac48297a85989670bd7ea0b1518ea556854cb93398e1e45db4e6251d7b9f86499d3f31d12fd08d33929b393f4e56b5ee6257ca924e3f254c8672f4,
  0x247c7ad9ca192a64ce0fdc195631aee61b1c34e3e5d95e5703ba84ad61d679285d93ac32958267bfe4c1865f99d625e98e2ad3d0ae63c7ca0c94a6a8f3344967,
  0xed94f56988f9eac79986395ca75789898f474ad330833e9f6af0fba6a8e57c7ca58a58fa6615d5e7f29881a8e9f8d38fc94468bb3d5869c8ad2353ec11052958,
  0x74559059aa82a7a56fd11f7e95a2262b391526494a5691f0f2bb13aef25638d31861fac57724cee3047da749924cab05eac49d7e89d60b4d0f7f1ea3c93a1427,
  0xbc63921a3abe29aa3d255f5966213a3b962294c9414b11fd1d4229ac78fccc1864356d216985fabcd317e7da7e6634e061394c5fb193ec3ecf58a9fb3340cae2,
  0x983871fb6f4383f2bd1c7e9dc51e4a4166229a9c9e315414f5949530ea48992568c32acfe225054cd2c431faa9dee3ec70b62ae96bd92961d4b6992b305255fa,
  0x14b1427a9624c5290a17e
            ]) (by decide +kernel))
           )
           (br 130
            (chk 9 4 2 2 4 16 (p512 [
  0xc93e608f9206825faec998f131cab8fa529317e55ac54230cab2a663d1d33133618bb408a9558cd63a641e31f4cd122ae52c10c9535e251c936395681ade6325,
  0x1d33499562056231d2929655d1c99a7c94a8e31d6ebb3587ca7ebb90f6397730652b70f9b296ec318e8193f52cb72bf1269aac0ed537894b55a7e3e30c619597,
  0x337e8af1762c533325734531c1e53f5d822b337c8babb639720a195d14c757adc172b72943e63b046396a31d1a31c7b5b8bf2a582aba6d1c9996ea39474a5765,
  0x8a97629cbb5e8bb4647d31c64a845c84fb4ca92d56240d498a98e5dcc49f93fa4b1e2edf21a6879777921cc798c7ca583eb4d5649cd44fc3bb2a9eac9310ed73,
  0x7d36beb7788266afa6a1eb73f5029f15a47cc7539622fc3c95e4bc5455d8f1fa988929c448fd43d4f6b14b3f8bf5390314ec71ee3f53608c929d6eab033add4e,
  0xc68263dadfa40d3345499dacb5b1c608ad4ad5e63ae42b62a4ccc998bc69ab71764b5329995e19c8fa34f96083cabd6e45453515ab90f5329c12c99a9586c105,
  0xdc54973535d85dd4d2623ec753974a9a6a96a674f0792668ab1c83538b9256c73f83f9f7154cd29a7895234f144b045384c94f1f2855b878c35d8bb31c9894e3,
  0x63a4cc95dc1
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 15 (p512 [
  0x38af0f3ded6304f6509391538796a78bf487a6663a7278c549cbd47aca43dcbb78a5263c956e3ed4719c7b2dd264e54d51cc34f8c70964cadc6395e4b96d571f,
  0x26cd8c331ed62369747296af8f122aa5b1e8215ca5d069a0d66724ca194adc28e94ade975307b2de2aabb39472f5330c72ad6a5eadc5ea6663250fb3c99252c6,
  0xcd3d65254ca9e7656524bd28e28eb5a4bf663391095d8b72d4a52f5ee3dca3abe3c6a73f4e43f50255d062a13b152f6522334729ab79987b27f7f13fbf9424b1,
  0x6962b4f563ade5251c16d86c12be4badc45656949f44556efb0b73f62a2de52a1998bd5244668e7bbf53598d3431c9da398613356aee3ecab156c1b9c54a3ac2,
  0x65624c812dcf199a8434cbba396b51d53a4cc4a48f752c8cadc8aa8a8cb047ba963dd6e3dd827d05bd2cab8a9a678a86561029adccab256a39472ecaf8bbb3d1,
  0x23299d3c24e5747051d3b453c54b958f1999f42dc465724ed1e676704eaa7471774110255cd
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
     (br 91
      (br 135
       (chk 7 3 2 2 4 11 (p512 [
  0x25c9ea1bc9700c1d8af5ca24bb82826576a5a248ecc5397cc7c46a9e7c8f95ad5323b47838c52ed1d928b5be6732916a3189126295a524551d3d6a6f941576a7,
  0x2ec9ecc440cc531cbb17651c968f0528e3d53d3f498be498c157640ca3294a9a8e831769762c744ff1
       ]) (by decide +kernel))
       (br 159
        (chk 8 4 2 2 5 15 (p512 [
  0x51113e63b39a68c51ae9343833dfb1190a8c8a9f288a5a90825c152d8487b51caf28ea992f1d819110f657a823f62281d1e9628abbc14a0be4a5a8290c45471f,
  0x28f115f4d8a8f945505849114551d908571ec8291c96a56a6a6243cf48e86f3fe0a84c560614c84a0a90aeccf0df03a5a5c82a5a3e50551d198488eb3c84a2b2,
  0x82a445367a8abfd763151d18b3d2131557c0c67a2a245f2455fe909538892125b1520b4728f5b638770cc51e227fad60628f054449ea0b0922a92be55f4b2866,
  0x53e4ff14331592a692d4c4b237cf4465417c8932bcc71be9b1515e489f225b1138a2a4b539a6c24106932bdfe84c841bc93679318a98a51c43c44ff6090541c,
  0x29b
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 18 (p512 [
  0x252cb0a3583828cf41482c5478d948acad1f1537ea0b578e8a9b3d5b47c7e91a33d9341f0ebb212af11fa988754c5dd05fa972b6948a9a7abb7e8a384d5e2f2d,
  0x7a84a2a59e07311fab8992818f940cfd9ca522739755e1250505326631f10330511425ea225fb214bd2c316961155dd2dea296a7d4c98cf4a5b3c3167a67bf62,
  0x1772951d8a81a2b251413258a6362b2133a4cab629b058187b3e61256d4d908f935d05314bb8ac7d5e1095dab73d2bf1533cafc0c2ed5e7a8c98498e42607292,
  0x75f54d395dd4f9e8914451725698e1e8ebb182272a32eefa569532920a53d577cc551f848bb23282c54c740c28ea3628c12ed5d5362a1a4bb51e1241607291e2,
  0x927ac529dfa4f54778cc46393d78a072527a51d823fde3211fa818f13f448b058f1f1760a32ee83314ae0a4952b7cc54f251c5ac44a39ae20cd767a8c9c864a5,
  0x1b891f1065d96b3118e88977251e329a387b3228aaec8a906c71fe94c865631c61d7663a0683a42831768aa067b488f145d110cf2ee2af99c89ec0c0391135d3,
  0xb61112c720aa3a731f1462ed294ae0a7fabc7f9f237a3ea984897305819052f546798a8624b9b5c1482ad23d48bda54fb5a8e13570d23e925c892513e9e47d3,
  0x57c5e7247c82a82414bac17e8a3c14ff272198f71f1764ae7a4c4c18f9e60653cf53e42bcc17cce42e4c1b5a2303518c53f4c11e47fa230328e42414ff57d192,
  0xa52889f4a91b9315c88d475114a632305314f529a09492534146450a3284d7515afcac8ea0a0b9a3c155f54d5e1f6cf4152e2beaf3c4c17fc7ca3925a78f93fc,
  0x88a0a67ca482c5457982ff1825da9c7f99f3d0af464f53c63a2bf093c511948f54747ec44bd9e9118294550c9cb371128b292eb1d98d1caea12a295e444a2
        ]) (by decide +kernel))
       )
      )
      (br 150
       (chk 9 4 2 2 5 17 (p512 [
  0x39e852a0f0920ec933cb98569824928507849f6bd4745dbd65234c4b94b2958252c60d6d3256c9f56d5c7e85dbf5574960a52cad92ebb5e94d6999967a8e3f17,
  0x7ccf88ca452e0e9390728cb57e841e9649286123045abf509ab91d35c56a3a5f5fc46c1c28d9325e9693c259e55d2524e69aaec533c9c9fa5aa4a4450967976a,
  0xc26bed79ec4417705a9abe6794353ca7d7c425155da0640ebecf8387ab0cada96a9909455530bec77ab3e72314a5061ddd7a62a1e54ccfa7c15825a50917aa7d,
  0x2ec5de728fa92cf0c7a4c15191764ebc4d09e31556c7435cbd84893c26a61ec9fa86bb20f5b2ca5a96528cc17ed7d9e0bb3f6be34eae97494871760f6579a651,
  0xe63a2a83d255acf0c9a998654d3f186a9d2427d87318f8d725c2fa8c9fa068fa659e2b67eb0cd58f5819154169e95b3e0e2b69fbf42facf7ed4d153c6722931f,
  0x8a57098a8bb1495ab22a7b144998f5dcf462a9b6510e4b98f1556d4c54946c18c52cebb4ad821aea31ec9fa86a5cc48fd264a4548a98f4983824bf5251fa818e,
  0x4abb2ae33accf47da822ed821f7611f7490a135d465fd333126214ac314aa9518891e4af4cc9412f594d576224c587b063e50d3f06bc267f2518a5d92ec19e8b,
  0x107424fd02f2ee0e295831515ba6a7e53541928a54d5824d541a1c7c2
       ]) (by decide +kernel))
       (br 61
        (br 75
         (chk 8 4 2 2 5 13 (p512 [
  0xf957699f23c5af392224703a983576983ed5d769f8fbfc275fa3f632424fd829198a88d40cc522a7ec6539222fb6084fbf4608d25cc45521251104981c6546cf,
  0xf5098889c9fabb23ea3177116bd4c3047ea2ab1315a61fa83a54ad314d71fa62a0627d0588860a237d274238b6757a9f5762e4d7538b9a063b11c62aecfe444b,
  0x41cfd09f2054f60a0e305a63c5ae52c5c922bb34dfaf91455d89f69a428189aa631f7ec44a69fa2b902379221829f11e0a4f5393e5923
         ]) (by decide +kernel))
         (br 135
          (chk 8 3 2 2 5 12 (p512 [
  0xea70fe54c64d1c4960aafb4ceeb388d2c47e8c478a0a949465d1354fea6892d7396b892a86c306bcd5fa9cbe50e28e3e49d2555a1862896d32bb1f22bb054f1f,
  0x8e9f5d835d77531a63d5774712a46aa5622fcd354c6997e873fc1428a863b9ea324c58ef1d2b8ad04cde286ad3f47cb04a18993f63a9d2d8c105da996c4e9bcf,
  0xc49faa6a3c546b8b2f1107a3bd49aa7a3d5622b652c92a62bd434e5ae43815f35afb5e2a10f152731d949073fbe434e8e13557d1d531ae2bc60bd68e7704a9de,
  0x83a
          ]) (by decide +kernel))
          (br 63
           (chk 6 9 6 6 5 13 (p512 [
  0x15d83abfc3f48d1d5febb8384fbfc7cb0d0e5120a3a844b15fe3b2220beff83aa45da22bb8de2e54e43afc424a340e96cf1fa56830dfb413ee227c8f98399e57,
  0x2bc4d46f504f16190583aec2651
           ]) (by decide +kernel))
           (br 72
            (chk 6 3 2 1 3 13 (p512 [
  0x60a350bf4af2f469946ad3eb5c2fd767eb0e2ecc93c53a1053d4fda3aec5dd2d5e252f98490920a7fc549d9f857c76060fabb69c1c61946818d78f9433fd3a87,
  0x17efd2b45199e414cf28cafa19a
            ]) (by decide +kernel))
            (br 84
             (chk 8 4 2 2 4 13 (p512 [
  0x30def119f099489fa12bb20c9f51c1c3f503415075794644505121a6a7a5893ac92de9f6982f5fa1c40c837e9321e27eaecd32bd921628fbf509888fd1dd9e57,
  0x78cf4e90909e8d2be0a2754a255a622260aecb1275eb470af7ea12888d324a95a3aaf7a857bc60a1ea9fc843c5094fd772bad8829728eaed0334ccf8a8f54850,
  0xbc8eaec4aa1256dea528f54eca446a12534c165dea4e94a1e264aedfb1f212819465
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 17 (p512 [
  0x563f156b87e9774146434e13113e469a12789f3291762ede2ada522bc9f4c62b0513a0b8fd1bb3e0e09d27b0d0314b34e8e0c59fb5cb12bc9f8fc148fbe50ea3,
  0xbed38f8f1186588ad3ee131107d5d9a705a386785d2851127d8a579725dbf45693a2755e4f99f0928e414f95d8a12be522244f2bc9d3163ef11254155e20a892,
  0x4f8837e89d4cc95ae30689264699fe9d0c24e8fd4093347222574bb16dfa90b5c505a681925444f94c95c81a8e878fabc40d762eeb61774b1775b9e881aed092,
  0xa2303838d340c3249f7e97eff1a705206454c57e983670f14a4789d5a681c1d0e2c4bb1a68e8fd0b17ec45334720614ece7ca1cae1769d20ac5036a858a52c44,
  0xd314a27943b4c5dab6213113065217abb2849917a7fa74a5a391928678a2b05444b7a569fbfc06f474fca54483ba74a54cb4c8a9091b4770de8ea9d2c3f68e8c,
  0x93c8952b4a585babc7cde1f20792a3eaec610fa948f96b8d7a39fe9d3b84e8b7570fd3fcf54e9dd3e2741849d5dd1e0e13e6482dcfc4f7f8fd40c9f88a741789,
  0x56f127295b042b8893fcb9538ee615d92114f2b0a53b90e4f0f15390e5b4e85da0e889825150c370ae53b3c88a1cf30305091a9ea3efd4e830d3afd175112228,
  0x3114e998fbc4c293f52e865c97e2547d23e5ebf5ae1f3572b9571e29d4fe0f1515a628a72fd1a1f4c5115121f53e1f4f14653a44488a8a5b484f3090832659e2,
  0x7a9865c91f414f93b8aec10aa254a1264da2e4f93fd8206f6bbe5071f4ff4e89d475ea2f47ca0e7fd2c7c9ff3928e9e95b45143213c88d27c7a8921f29d7ea42,
  0x1dc57286c32b23ec64
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 86
         (br 143
          (chk 8 4 2 2 5 15 (p512 [
  0x3946cf49ad44e946889a63ec609f267c5c34d4b29bfe7213a33d052d865a594c60a8c82a2f0903e9765328cc17e8f984a4f115a94b49c3e91a51b4ca5b3d3e97,
  0x3a3f14ca37e8ff17305609e2292679730519ec99f97d495450da67c4451c5e120fa4890e5319ea37c850e9284c1421c9f29946f919e699ae63c762a45c50e069,
  0xa63c43b93aab94c87d0d833913a26af91ae7ca4c9d3b99e2758e24cfe3f55357c7dc445d45c78aca589270543a8c14da63c4c134c43c54cf51869946c387a7c1,
  0xf13049d1222ee866f09d425769318e889fe872ae17460d7718d0d579f821d9250bf4f11753b652ee1fa3fd8e8794df22ed9e1e4a14262a4fd151ff2133cb9489,
  0x8d484
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 17 (p512 [
  0xcaee2a22a82a3abb788a135cfb324122bb7c992f10cf7c9ff1509167c0d3a20ebb22e7d99e64a33392334f0cf3e98a33e22abad425d075d92a8c99278c0e1293,
  0x182ee123c982831a6991a65da86309820328c1fc6f17c7e5196c418f220c75204fa489ae9d1e21e3693edfe67c8450ca3639867c8ae8750c54a2851b3dfa20e7,
  0x92867d3cc982a8613291195850993a56294d72edf29c9fe1465dbe64a213053e4a19f6c14e6522441e52a489c478d363a48443d419ca571d18295c144e653098,
  0x284a531497788a1d2c82c3c8298b274843e64a9ace5824741dd03928a18ebc53a888d345cc92228189d9ab14678bda7c145e9ae9ca0617539a1c945e8f9324cf,
  0xabb0bba1bc43fb1e38a44415767db057a1766987f2b0bb95946414c9928d769c24314d7929f6286757ec862229c9712f113fd1d20a4159e7fd0c90a4efb81cf4,
  0xdc259e082d1d06c735c419dc871766790e7f51a84829461f5272453a0839c541486724664efd162a2aaea1919a6c14a49432ba3c0c0fca35d99e45c3e5052da9,
  0x1469a967da86838b79770517b4b92d1e1219e9d34caba8651cfc4fb047e8c934e8f0990c4421c6d2947e8387fb047d52d6b29417c775d8bb69c1c60d0e8e18e5,
  0xfd9aa4a90b3c9a9fa9ca3a24410ec57e92278c1ca50c2c1a3af4608a5b3c67897588cf9ac7460d539f9821f4c54ec9c1b68f2b7e9354e52b2ae9f9fa9ca4ea2b,
  0x41482aec1fe
          ]) (by decide +kernel))
         )
         (br 81
          (br 103
           (chk 7 3 2 2 3 11 (p512 [
  0x39831512a46a44f305162639ae4744c5830524b094a606348971fa9d207094984ac14f947543191f251e0a8c86e4143ea4d8e11182aec82c752e46505445af3f,
  0x3f4418df7122a7ed1c7ea7c889f222e88aedea529aeb524e3691f7ea0618b2735e4a35cc713f113f50623411523472068faed82175350d74758a4a9948
           ]) (by decide +kernel))
           (br 143
            (chk 8 3 2 2 6 18 (p512 [
  0xe2f5fa2ba4492e4c5997e9a705505ae3ee3a0af34cbefd2b7092be84ad6974f87ed1e43111054e54b5d95327aad92f4b2bdfa25d578493d3c509699093d64317,
  0xe78a464a10f0f534fb9c89114a4ea058ef91f261a7224b05a38fd273151fb3f2bf0f6b8fd1fa78d1cf96395f4bc745ddf23e50534c4753b779290560ca4a3ab,
  0x63aecd7a98d3a3c94112d721cbe11c8760887d4d4752e4a35d2e9f29a54c9f2d66224f0f9a8c39f99910e919e85c98a9f2d58249c21e0aa0b5c82a8278a7ca09,
  0x16510e8925c639a624dae5d9225f0ba4497648a845ea7aa187725d7622522c10de21c255aca949d7350eeec78c70ee
            ]) (by decide +kernel))
            (chk 9 6 4 3 4 18 (p512 [
  0x3e0b0940c275ae44a725ec5460952819625dc3e4a29682a4f094842f61290a728308925e0ad788892bc51541d0331cf520a58abe7ca2eaf1ea828f1a3b4e3b29,
  0x4aa6c144d62a4567af99fc7446a9e2ee8607d629125891b0f20cbb838bb1154f6ee45535a9ce55f26ac17c8315a7093c62e27469ce5057a8f93d50529651cbb5,
  0xbb1fa4c67ab14ec5c87a62909a618ac348458a2e5dc1c891fa98c1461a0af1a38f93c50314a7cc95111eb219e8f51eac735cf11a705272f98a858a2a3fb0c3f6,
  0xb4cbb24e2ec83a2c25624955b112fd13d51e970901db05095d95e5894769a7c1f4f95d95e833f95b1aefd18a6ba7aabc2458abd261fc6b20c49986d71ae5e986,
  0x89faaea390940d623f50362cc4c6a072524ab5c867b1109e1264eab89f379091a62555ed71f288a0cd649462a7a92bf52120aad9e4ada7a909474f64f095d8a3,
  0x2a729aa1f4323298cfc5e93935ed7279ebe4a98fd2bf0998a425145a9a67daf42ecda6085d8f25f3057afd17e1fb276b8fd4f893b5c9f41c5f5896d55d7705a3,
  0x6464cda8398449aa5625d8875ac49d76505634314ad79ec94b59394d6a62d65abf66203643ea64995360c9c57e7ea18d757e82a9c94a0ce62a17662c95311579,
  0xa0aa74730c9f628975d8bd17abb31444a858254c6294249977478388927c9f9a70758cc46085f2868e49d311faa15882edfb4735d27190bd24d1aa09523493e4,
  0x25d5b2b6a6a7ea997c426f2a11123c54154d8a2f4f531576c110fa9ab70727e698
            ]) (by decide +kernel))
           )
          )
          (br 96
           (br 143
            (chk 8 4 2 1 4 14 (p512 [
  0x6282bb20a5394cd30fd3e9105abfcbda099e1eb1145e123d5177891733cc315e4b9764894df3392feb58c7439574b863dad571f85314ec3a195f16a9c94df30f,
  0xc2349d3b92e53a1aec538bb49caf3b90e49cf91ff575ad2e27455cfebd03c4c5acaecd3abc14cf1f85be0abb1415d92e53a1a7cab8fa8ba862834329c29a5d7,
  0x2649d29c112993b90530ed74b50c7f13a3f4f94b8b39f297062409dc444b94a6b27f8feae4141749dc888c974
            ]) (by decide +kernel))
            (chk 9 4 2 2 6 17 (p512 [
  0x4902bb4ac3ed768d15e43b160a0c77fb149d45de230c8d31503878d351cbb43c424f15da1e82c1c22abd3157743a79153146295e5ebe4f10bd425f278c967329,
  0x7ecf17e454c569961938a728f0533c7f6b222bea2a8bd0e6a49c81295114d425a221ae5610646b148ad0ca1a44628d6813ed3e204fb44672537ccf47da2a6283,
  0x272fa87953a19935f545889095657b3114e49d771915e8884faed7d33e8725828fb4242fefd494eeab9052f5a6177095789f25690df45f4b94e2e54c88cc4c52,
  0x282b51a65d89f43d4798a56bd0bb938a550a8681d360a1fb053e43f60a7ca8415e3582af66b15092af6127e90325d9e2a45290e578a71fb14535765f96b6199f,
  0x449c14d57cb9f7098897b059895d4e4a399f4b2633f0a1d2d76fd1055da97271fa3d59e4258b219ad6c3ee82a689f33e4a506724944394a9589d4094df220731,
  0x8aeeae5660613e4953522906a6aee8705139465115d91751e9620e539ac3d511a0a9284a8a9cb1482b3e560c369c451727e30ccf88a2efd908992f42ed125ac4,
  0xf5437f8a5aecaf1fa6299e5350e2f351ea83a4a20e6b7f8f54947aa4b078b925a19173fe6abd18e31c54bd5a620c7731e8790f7ac1d76222d323295a4a5de9a9,
  0x1417ab0cb53144f8c77ea4a296532ed43a694b4ac7e94ebba0bfc444c53d5415d92b30ccfa5c5c3d4cf6196a62867b
            ]) (by decide +kernel))
           )
           (br 76
            (chk 9 4 2 2 5 20 (p512 [
  0x995ef91f2679fe49cd53a2e4c34141b52a52aa661abc54e0a7fcfca793e8e9fe791fe9d232cf8393d274cf13faba7295a86f90f533d3a5798b291fe7ca964b15,
  0x27534d79e8f19487724e3e95578d32866998e8795e5763ef120678c854b2512e20c792ec29b4d8a1f449abc699e46992731d5e3c94ca94a8679e27fc74789194,
  0x793d41dd2ad35488f90610f27c7dae49bf469a1ef51ea3d62e88c84619eaf14e8f940d2933c34cd63fc7c4197e1f2bb7aa75223e48fa866ba0efd126a6855589,
  0x13e18a0e57bf47ebc42edfa81a4d530527e6b8639626d1fd07698f547d3d5d841cfed31fe638ee7918e2ecc73ca55e23d43ca54c50f169c5d11908f111f62a7a,
  0x8ff45c7fa0f2b4c49092a24df33d1393e52a648c97ac7dfaf11e28199e628a988a944a5762973f0ca4a9f244b4c1fa0ebb1769108d698f2970895898e8fabdfa,
  0x115e3fc1c314537fa5da60bb9cc1c9787bd44e99e2568eb1535b293e1a71124c6babd439e83793e5352e3e49d1127a27b534d61ea0bf4595fa919cbe42ed1794,
  0x9683a4ea1cd62e9d22223ecf44444a0e2f942ff9aa347f8895799e5d9a61b4368f2ff33ca6614c533e0e07988a2e579ff3954a549099e135a0abd4b275fa29b1,
  0x4431d9e838d34493eff0d31e4a683a5c41da7170cf8c8c988861c7449d871124cd72227fc7d8a19e7d30c6519f1d10769bfc7da4c889ff1f9a8679124994d072,
  0x16cc72ecd31a654c
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 18 (p512 [
  0x85fa2072992b4c7c9fa0fe7fad55b6791116279a3d2c8b9fe2ed7f3518a3ec74699e28e99f1523a58a7e9a87d678f194894d1e2b1917623b2954d4b7cc3d3b07,
  0xbd22afd33cd64152933c2ed7a5a97cf93ea44fe2ed174d49fa6aff1a7050da8e8c93fc8eb15768291d81ca4252f52bdff154b9254845367290d5d3f40c889f24,
  0x2ed9ec73c89f2bc2ba0c5f15e9311d5da0729212cf0fd2f57681c54c7488cf29cc50895da7c07d69a1e755293e8722a7ea062f50378a1282a4c8e8bb24d03a18,
  0x88769a126d27e84a0afd1ea9f9a682c75521577aa12bb1a65dabc2369a7ed2c34dfa84a2282cfc62a0b0f1a6256f54d5762ecaf24d8a67d6c5d9a68299f151fe,
  0x29fb3ca6971063b8b90ee4184c418ee499b576454830615d98e93055205769f1fa424f1474c243cda9557947083538ee439b45d91d235a63c55e6133d6a41482,
  0x56495f33e2233e0a2749f1e5f2274af7f8d734cc7256a9a2e8912b5d9a68ba7c8495362a2e314933eb246ba2f052421953d5a67252e6a958d79fbfc938fb4e8f,
  0xfc2453e891631517663a223bbe53a33c48be61257d113fe7f4b13d9584398e952748fb5c90a4a8f9ad121f4448db7f9f8d752cf94ad058a83ed5c82c547ed313,
  0xc7cc52987f1d2d631ea7058796c454cf499113fd3a414cf48863b3cf14549116b8aabc8a99e88a7429d9f3f1fc0c6b88d2558e14d5240ca931cf9c383c97e8c8,
  0x122f9454a61f8538c9198490505749a2477077d5abaf95793915f151417fa228924ecf638bbb5d434acc907e3babe7e13af92241a512678fcfe17a3b94cad83b,
  0x5bc475f28a94c9ebed270fc5fca7190537cc3c88a1e649fe8a87735d937cabc678a2192f9a1c24
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 73
      (br 61
       (br 87
        (chk 8 4 3 2 5 14 (p512 [
  0x2a0f292f65198b07c9125d76f18287ad7c8c9f75323eb90865d902424f5249472988adc53af6998bf9583e98a9716c4158a25cfa832fd762ddf64cc41cae06ff,
  0x7e51c75e220c1886ba0cbf448babb28e0b471050bf1151d767da7c3c519419f63d42d0fb7e9e23ecf17caf47d9d63a50cf51f64cd2d4ad7b28ebea3ae41c62a9,
  0xb288a0c6b17e7cb1eafbdc8ea222fcae2fd02272c51ade2a7106b5c1c8ea665d9031eb1d1325ca53416491d1025fbe5098c8bf28c419
        ]) (by decide +kernel))
        (br 78
         (chk 7 3 2 2 4 12 (p512 [
  0x22e47e9ea2e6232d1fa84c6576971114bd33678c33dd3328cd77e8c37cbec2b507949ee998c925cf51ae4bbe4378f2ff5d87eaed3e35c6f0c3378b67dbe546f1,
  0x83bd4bd5da3acf1871125a5d8a93de224b4c52a45c987117e9f2c912f8a99a1ee3f0d66bb245da84678f76ba3446a8dfa84c648895
         ]) (by decide +kernel))
         (br 127
          (chk 7 3 2 1 4 13 (p512 [
  0xe133052fcf50835ba228cc0d2113e83932f13caec7ea0e2b49f78a66819f67f0b71e60a7a85694234adde23c6427e8f14fdf64e5112668315f53e0a78cae0697,
  0x20c5b16ea399e2daa44f09517dfa5c91a45456b3c50a668a95ab782897adc5b5bde22dd3e3362dc5b8ac15210a92856e4cbc67
          ]) (by decide +kernel))
          (br 75
           (chk 8 3 2 2 5 14 (p512 [
  0xe27e5bbf557102f788a8c7e9e25fa7e6b8b77b8b967bec828ad1a454ae451a059e0bb2a652cf176548fa28c7d24463055b8bb2a45c8f7519f4a588801aedaf03,
  0x104f7c866455393f5621f53eb9272414cd5b99220e5bc14f94fbc45d8d72fc3097e27cd72fd76f997841502bb3f59e4e51d2af0533c25f578e99f5b20a67aed6,
  0x232f9425052127c9099795c414cf4fa72162fd3350516e7ec56a6426521aefd335ee8
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 19 (p512 [
  0x15caa47aa226b82e5766191c2d8de81946d71770782883af411cde2d9eec30a36193ed7788bb096b3d7707146f75f822284b0e074727c5b4ccbf3dc7bb3df67f,
  0x62d8de4fa44a50a23f60a3ed5a15ac3325223249fa0a64a35ea52c75e210a66c1441c77829e24faec8c88e2ec5b4ac678f31d4a6be0ceb77dc0c33d29819771,
  0x991e22d6713d60a22b3f0f582c25f21bcf17d8f2a30f24c85b56c0d72910f582882bd65a334bb848f57b905678c91eb112b82ca1237aeca716f0311a2d8daf51,
  0xab4b7a7c9905d9eb059685bc14993c85b9c4f52665dbe612a313f4c60a64c0c5697a2ee2af77885f9f62d9f46b0bb82a7c3e8ee991f633cb6ad409070dead324,
  0x4fd3d42c56ecda2867146468a351deabb16ecd5c8a716e41d3e4caec8504bdae37b0c30f16b9ade0a55d337ca8c5bb2466bdde2790bb7c87c8752141cfd1f282,
  0xda2a55c8397a4f96ebb829f72d1765e8bf5b9732fd5b4ccfb2edf3095185693ea33e53f19d0a4548a8ad2f68ebb30e95a15eef1109415767a9fa265033dd9a3e,
  0x18cd1053ed0a8d32606b91fa312b708633c1e0a5345b425f21852d10637905969b45b568674c8471bcab8ce6116d3e55c6f09956d87abbe417eae52a065bc145,
  0xd7429092fc5faecfd1fafb51884de52d2fc0ee4f95a6b9f469828bf7c9f6a30bf82a159a8119a223054661211b0556833bf5114f8bb19a4f976bf0cd5b9aefb5,
  0x464fb1425fa0a9090520af54290532612bb0f78ca3a19e0acd0969eb111ee5fbe5765712a15afd1249f308cf0ce7bd4c41c54bf368
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 78
        (chk 9 4 2 2 5 19 (p512 [
  0xb0f72ecda529f2fb518568b52f54f5da572d0fb618fa52b145d9fe57e8e95a7afd8192518e1f6cf3e5453a8f90fb454280fd767dd152a2ec6b5a96595bf63311,
  0xddf62bc5f1f4991397e96d515093e53fa1a5efb2ae2f94250d0784cb4508b53f6132715b4b86799307849eb21172c75d8c7066508cf4f4a17eaec860c36797ab,
  0x8cbe44f97e1f27edcd5f1fa97afe32ff17eb7a6641c5c193475f98a7aa2a7cc745c841abe2e2f8f99791d3ea5d7630c8198f2b35c1c15a972863392e54ccf84b,
  0xe2a90bfc64bf41ae7567962649e24cdf20ea7cb3cff3c52f1d7d81bdae4bd9e58aec324ff9fa2a67a130395ab49998e1931d818a13251912f92857a0cbf122a1,
  0x45d8bb454857e92b928f17dc65f2990f91bc8ec55e29688a8faa1bc55e4a4990f73f5f284c659e494fd4256220428d33a3aa63365e3347da1be478c5c998f12e,
  0x76cfbe9193c4ea4ae4afd17e4bbd63a5d5254745ca3a948fd5e94af13edfe3d42f57610a7aaed9efd06d5dc943dcf5789faa38b897b345d88abf586528bb92bc,
  0xd70eebf97bec998bd2d848aec632fdfa2f64a43c65f23dd091f6a50fb3d57635be62e17a40a84950827e9af1917c7d67a8c40c92b248a9e231431e2a36b0cb11,
  0x4bc663a0fabb4adfe2edf2454c30b92fc955d8d6f9789c41ae56218b649475464ff3e5762f4f18185db3df6851ae929033f5257898e7a8949722faec30e8e142,
  0x2b0af6498658850cb4509af198e91d7f86b97caf7c85793ef9325e2bb0c915c61cae3b032de4b8b2987434bc81a6664d1d1725e3afb17a4b8bd08d6797afb19e,
  0x1
        ]) (by decide +kernel))
        (br 125
         (chk 9 3 2 2 4 22 (p512 [
  0x5cb7a9ae42dd2e8fab69fa06220fd3c5154455bafaa6b730e3a54cb77c94d56ca51af6b2dc294f993a8e2eaf1764155f11f3cb356e4fc97a66ad2dde22de42ff,
  0x5bbf622f713135d1d978b77cb35022733d47553212b77882e52d7e9f23e5e2bb1464b4f75da3abf14f7eade2e971335b850d4d2e666b7408afade5247cb74142,
  0x2f1fa414851fa56aceb52a59e492f44552f5dbe4525768fb342732f998ad818a33363ab75c8a116a2dcbd7ea2b2d172bc90e7910a38939518bb3f56f090bd13e,
  0xab45ea8e2228df2445151ae51e230316af7a98cd132519fa66cbc455ae93d0c2d4a94b60a5e9fb11162444ad84a2af95c861ab5e33f20a19f09415767b8f92b9,
  0xab98891514378a2b6f4cc789ae56a7235c6bd1cb799c249ea2a797c85f922439946b1f413d6e8ec5419c872c60a42586890ad4e4a3cce12f940a8c979fa5185d,
  0x12c4619025cb34a94c8b942405f32aa4b52059e5894152c0e224444cdfacf7b9fc14b037890350c84a5a0ceb727cc34494ab982852b156f3dd053f62e3dca094,
  0x88439fa5bc1496c5c3a811d6e5699e071d1fa8ec44a55caa47c8c230d9a2ed09267398a8c32ede212f82b3cb1296062ecb949cd730c2e6ea6bc75177e8831bca,
  0x8f22717d03058193116deecd0b719d76445ee21c9f3dc85a291d27cfd788fd5c8819ee4b5173dc5cc4502cf212f956ad419c5b81885849ee25b031e5331ef177,
  0xe25215b91d4bcf94f8bd4c90956bc440d02789ee2f5053de9a475fa1fa5bc1496c7493be55a3e4fd9cc54569868b8ad28a96ccc6715b27409723c4569620ce42,
  0x25a84c14571091ee9f2868a42672414fd2dcbca465a19cf71e450c26620ce30bf512810817e90a37932092fd26512b915a5e98af907e
         ]) (by decide +kernel))
         (br 81
          (chk 9 4 2 2 5 16 (p512 [
  0x5cce4f87d1dc712452e3e57e810d77c87961ae4999025c92f4b8972fcb941e2f090fd495f24c92d1e4b58e8f94aa2af11ee5e925454b72f5e2889a582ca632bb,
  0xf6f72f69f87c414fa3892e67b1c2d5f267890a864a4720a5e9054b8f12d5f27720a3dde29f97cde22ef74250512d7a89140b3d7e3f499a8ecd17e850b65fa543,
  0x8485b25dee30c9116cf2f90672d83dcfa334ee2127d3faf4b74bc5cc3abe2dd2e262c325cbd4565a3e4bd4544f96c469ea973cc75e20f2f920a5ac9d3f16a96a,
  0x92213ecd1f579a985e5632f5c92f638fd2e4794262e971537a98e408670ce5b46840973793d52f29829530fb5f0fa5e96c9796e972be2d8b74b9e497a8e12f33,
  0x8c723b2d2727cc247898e79489274f9bc29a97408265ea5ea84639fa4092e5a97b1d21242477409731718635d8e5cc465a41cc70639a4a6238814f89e2f96c66,
  0xd77eb0ccf1334fd118ea726388eb1d9e33dae9718eab
          ]) (by decide +kernel))
          (br 87
           (chk 8 3 2 2 5 15 (p512 [
  0x298eb730d8a2ddae4fdfe4448341c97358d71e23267e36a2ab750c54d02788a6a22894568e07d829e2b77fa0cbf02b9431651fa09628ed7d535ba5c88c1d7703,
  0x89110fb1918af11e2a198b0517e41c5e0e454790fa1f42f48fa32cac2f111541cfb191055ba0e4852926b0562a5c7e85b97b5778c7cbf7faec5b98622b5fc58a,
  0x494b764d0e3a1065fa04b90ce4197ef10b75b0832feaef907d3c465299023c48113d6e0b7a6af50556a5e2e3d484a32214c54b8953c97e811f22c62e2553eb98,
  0x448d71e294adc788b6ad8a841a52b72b52e12b15ccf5711f78a32b71922b4fd16e5689e814197f477c85c986fd23e7ec942baa67e8f154e7e99adc4fc99e6e0a,
  0x4cc16f3f17d07418ad3f45fc1c762fc872b05bc94789734d
           ]) (by decide +kernel))
           (br 129
            (chk 9 4 2 2 5 17 (p512 [
  0x90570f8ce2136b4bb1d6e53d4709ec1613293f44b50a7e96e2dd52324ad41d6ab9888cf51d2f53c6199e6b16cc392e2254f9796e792ee5243b5056e8ccfdff2b,
  0x385ccfc4ba2a929e52d07997986949e24a67a4fd2d5cc74cf4c8678fa629ae4b8d75382f99cd75dc1430cd79f94e968b967c755a177051ea416127bca43392eb,
  0x3b0719e639fea38b135d2d30c3ff46429f60a2dcc31027d848ad0929741c3260a755cc442e6be5f945454bb31e5e35cbba3837b0c30cbba3a5e718e8548cf1d8,
  0x12ef13d4f27ba644a4be1212156e979e25f02f3396c77af9053fcfd3c4de244cd20ac51f5060f1a6c14fd20b2d3dc82c252ead13396a3225b752eea3abe5cbd6,
  0x91a30cc9508a92e4852dc67a865bc765afd0b62f4cd4f5e25c92f18e2badcb92a65a27eb733c970a111c5baf92e5f08933d2a3298a2f8fd42a0cce03b97ded25,
  0xeff15d093c428a4241529549624863a215219291d978cc548cf3fc7fa3b877aa121445d2160a8320a324f53dd2d2f8849ea8291c3b19c5f23b21508ff58a5c4a,
  0xc
            ]) (by decide +kernel))
            (br 93
             (br 131
              (chk 8 5 3 3 4 16 (p512 [
  0x26283fefa92ac4cf1fd0a3dc794c8c73c4ff50afc638f5999fe0ad828cf330cf2911a629e5e2266b71fb17908c509f4bcb19996f173e6122e45ea9b058a9ee97,
  0x673b96ec3132f52f8849ee27aa446a84789fead4887f284cf2d467ab4679fe5f0aeb73ea0cc584f17c831067719e7e62c5f1dc83b792d3dc77abd7c5889fa1af,
  0xa8519e9792d466527f9154a60a2f4ad788a92b42b59e3693c3f70e82a567881c5a1ea849fea10fd618797fe1cab96e67cac7f8ee97e6c678f2849f27f348568,
  0xb52f47b8794ca844f98e5bb149696a84a3282899789f47ca5a8c9093e87d1e6
              ]) (by decide +kernel))
              (br 136
               (chk 7 3 2 1 4 11 (p512 [
  0x4b794327e814a612a09293f541205ef5f05931c93aaef77ec6442542212f71c47e8e3453e842b3cd7638a12dcf7948f7425732d1ae5c8572e6127f9172fdeb21,
  0x3247e96a3f5025cbdc93a8a5c84098f2f1025ba24be9425696e9784c1
               ]) (by decide +kernel))
               (chk 9 3 2 2 5 18 (p512 [
  0xf92a1e24bb5cb728632f9078e1df2968f93f52f177b9174a5a51c4b717241a5245de2f920a0d4d74ac542e4f18b9f282a5e125052d05bcfdfe8bbc494c2642ad,
  0x2e494c5255f2711f22dcbd3fcb99ea674d23209ebfd6e526874d8289e9734d17a5b78c545c8b54662b279f8972dccd19ea696f150b9678e2fd96892a3e25c83b,
  0x19c835b9fb158289ea0c6b99a348f93c8da9512abd0d22f84a99c7948496a12e5e2324f50838ac1482992f154a6420c6f6192e525196794d19b193c62a3e4bd1,
  0x4b1335064fcf13f52d2fc152eb71ee33d6e5c9fe18f2d45cb93fdfa7c9333dc8b9fea12e4b112a3f5628a91550be632204b91533fcce5c962fd186588f25c90a,
  0x4619295893ef908e3d4813f507177b850af4f54a4af93f1e52978bfccf17a3f5fe668fa33653194b43498a508fd314f541c5c4567e3c9334f8f133cc990c741f,
  0x51623f55f33e3abda2e55e5321418ff1e52925af110578cfc618af0920ab2a4a42656cd91c00f3618a67288f1909051130917d213f5623f4b52be0754a0e662f,
  0x623f4ff8a8cc509198aa129091d22a50bfd432c48f3faf9291e28ca0aba8cf153f41e27cc567e33e12031053e58e414a133e2a788a12c5097e9447ca0a7ea128,
  0xb15c92f45d2d788cf7fa5c3e9e2339ee3c497409fe50519588c9255527120a3247ca12b14b4a95c858ae495409fe8513f78a1213ef17c99e22b050ce25b4d486,
  0xd745cf755c5c91f7c98630d425b09f4485e6f0c55091a67a0c30cb94698a54b247c8c946612b11ae1dc3ba7c
               ]) (by decide +kernel))
              )
             )
             (chk 4 3 1 1 2 8 0xcf1fa60cff334f5999333fcacf7 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 127
       (br 125
        (chk 7 4 2 2 3 13 (p512 [
  0xb3929ebfa8e8e8698f6a2b06669fa620a6d86671d978c70ad4ce2a4e93283a189985dbe54d569331d9c82667e99cbd4316eaf0a3c7e3b399ebc4578994767321,
  0x31c7f177334fd1f41499a3e4cd295d4c13e97eb715e3e5492f4af41d0c5794b5845d906af47d5a16f61c7cd34a582106af47d6
        ]) (by decide +kernel))
        (br 65
         (chk 9 4 3 2 4 18 (p512 [
  0x9c7ea0ea11429758905484fd5baec5298629d075d93941e9652e8652d1d9fbc4f63f54b083d2de27eaee5605890e52d1ed67b1fa3f5624f5334ad675baee06af,
  0xe2690e22748933a049f91d4967a4565232666b75d882891275fb3316f4b0a1244ce438ee0ef0731482ab66622a82d1d6f2b696d334e27505224ce83899bf5921,
  0x7e4652120a7e8c94e9f419c795baa47eafc5393af13daa625e83bc43c50562d763fccc4cdfb4b61cac43a225b8b62849520e53912750952995a508fd33912244,
  0xce41eb4d5d8fe4e9a72978d2c3d99318b4ce7eb727e9497b2f14eab9311632f55cce3c52f5bd4c5ba227eb262dd474e57f9989fadc97979ed770320a7885ebc6,
  0xb1ada634d3aa11a73f1a6294bfa3a722ed6af59094d0875372b3f0a1a694a29b3d5a4a3a762a4560b331765a93e618bb5bcc4989452d565336667a94d465319e,
  0xe13a628fabb34d5a2ecc318634d759e8bb678bf2d53a34ca4c15358bccc5faea0f6b12d5a65b98634d3f3117a5da9a34d6a4fc65fa61c77214536223ba741767,
  0x614bcb733e92a115f7e8d620b07504fd5098af52be41586bd07b224f94693a1ecf94c88d1fc7e9f2852f55a234fd5b8fd67e2e66bb0cf5d9497a8416ea9faed6,
  0x16b194f51557eaefd12ef51ae7a8975e992f14e905264b73d48ca0b3d20e568f58aa7a5147d5bd7af129a1334134deb2120a90b3e7e5bc829fa5694f5b8b4d95,
  0xa7abea991d53cc1aa682d1c94a2b8bab87f07fa3a2aa7883a63570de0d9b0bf3de2da61f35741458c856f15a4ca2a9e92f2dd315ebc4f234c618c95153954ede,
  0x485624cc35d3d731dd2e3142f6186bd5c974fb4c7aa0a
         ]) (by decide +kernel))
         (br 75
          (chk 9 5 2 2 4 17 (p512 [
  0xf47d2a53ac912f8a9f27e84ca622550efd9cac46296253ede27b575d83b55cfe10ac527423aec7f99a7c3588e11d8a4e84fb04ad4454a1fa88c153958c7cf6d3,
  0x858ce4d75ed0e0afb7a74a1294c64cd6b0b99c98e9645cc92c44725e6f26657a7c5895e4f8de4bc8395caf35e6d7611c9d18ad72b48a9fc238311faa15d8c53,
  0x9491af109f4e5fac93dc8452443c5a2e0d7a6aaf33af8d7ad87d30e16f798cabe6ba78af17cd71ea788f1649f482a3233ed248593859fe0c838a655cabc1cae6,
  0x91c578d2a722a7e9e2d73394f27d1529e4fb24d70cf8a9fb051fa82bd47a93e23bc4fa3f51533c67b046698a7922aaf5f9ec64a9652dea7886b17d6e2c4a0c64,
  0xf15bc9fa7a8b12dc9f334fdc2ade305152bca140e3215a40adc8d265e22746290aaf1a59209d19a8436ade1b4fdc3ae47892a6290a50b34669ea416062dd2b78,
  0xf4c1989319c99eae52d3f23f1523e9890c9eb5657a564c63e6b0bd218671f4a68197d6e4145ba9ab4a2a2bc0d1930e4ea326ba729ed5c3151578a0b3f97d4c20,
  0x1e37f10597e5cc3d3ca7d7c8396e2de2b4b13ac719e14d3115d391bde33f27f0311fb791f61d0335cce3f49ca629f15c3
          ]) (by decide +kernel))
          (br 61
           (chk 9 4 2 2 5 19 (p512 [
  0xdefd6991fb5a96539dcb6244489764c9f4aba664ade24a40d90f65908bb1625d8aa84489763c464bf45dc554241c5734c8714a488bc773ea2445666a5d0d7eaf,
  0xec548fd58851dfa898f8cd1529db59dda634c2857669c14f514ab5a0f211864ae0ea192947d3d9c84f8a6bb5bbc460a22a196f03a584c844c14c93c586a7058a,
  0x244a99987d1b8409124cdacd3d6c4c9433316252c7c913391f4444ccb7d5dfa4ce4b472b8648b1628c52c54347192a3d6d0e6b22a7eabe4a4b1a39079f9578f8,
  0xe997e83f4d72d99d073d60ab12222162a81b3d764398515a588b12399c871ae43944142f17caed3e7f1335b93a538712b4592642e83783899d6d0e7d47cad87d,
  0xd5d963570f13f6af1f4ce8e14a58d5dae152b115a60a74eed32e651c374f93a8727e5c85b9986f1fb4b286238b733788fd4bcc12b41fb4b1bd2f5395b0534c0a,
  0x2b059f9827d5b95d3d466972812428519a7a9929922a48a42790c2888a13c51f4cd157cb045d4f164a753ebb25e2ee7a132f13f6664c4ad294b18f94b296908f,
  0xea548592af1f7894f8c8f14651f2c45086e89061a84da8d0da9999a90a149123d7c2a99a4a90a2344a91af12531960834bc491335213c9219fd2c2c90a27a99a,
  0x5f7893f8c86692ac14e511238a141519446963f494aa4513789d222839faa914b1b8fd2a99c7e93ab91e2449a42ea677ec859259c829e290cfc8fb175729a669,
  0x3045b850912a93049d2728896f4b238cd2b4de0c9c3864e1cd733dacb6a713c60a7e8a84499cf24bd
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 16 (p512 [
  0x98a66494848e6b5b86b2ceaf83aec08e64ca6c333b4d3f4b206a595eaf8763e50707c471fa6f24299a7c7e9fc83844aa4de8b8788d66f3f97e4fe0d535d8b72b,
  0x6e6b1053c477485868896d5e0669a8c7074388550c8a9214556e4ca22455112dabc9086e1e3314553919a215fa88b0ccda23933385f54c268c13494c3395e908,
  0x54b0eae838d71fa305ae464f19cb1c325397e983030c7cd89120acf4ccc7338f1298c9a19acb71e22548d28a99a42475b8de83aed4e19c3b9031e282b05862c5,
  0x5869085353f076f28e2d88545d86c1ccc08f5729cce47d7b60d332af2f147abdcca6839fc0431d99c8fdeca9a66ae6f1ad3ebb22230ca64c47e905569e23c489,
  0x3b9d5c789a72f07d2b457a4433235a62c4d711cb65720ecf1a60a678d4d321b4cf569bcfe242bdb162b73d4bee630caf25e53c185b162bfa9d5c7e96229ed341,
  0xe3b98c3260e63a8e870c72427747c69a7e60d7d5e3796e4fb0c14545198468ce6683ade4e4b62b47889d7e8fd649f25ecbcde34c45c3062e3f0a667698672b65,
  0x18
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 139
        (br 125
         (chk 9 4 2 1 4 16 (p512 [
  0x12a7051e2f957a0c2733d7c97a2fc47d6e7ca4e5f9ee63518f108fae5facf15abd1e2b75d8fd5bd4ba987cbc42c6725195e5ba3a2dd76810f17c91d5ea750697,
  0xdde216f52d76182ad2868afd3e44f8449f2a1254995d9eef14083798f50c774bd9efd0def10d31ee5b29a7c5e9fa56a1d3a2dea396e1b518f72dcc117a8e9eef,
  0x5b4f8d303eb720a7e91f568c13e6728eb0d4630511182528d6a9d0c56a3aa31fa8f9e23c5ee3e6b69f3f8f13f55b1a6f92947ea8d0eaf0b751c30e5a2f68ebb3,
  0xa4ebb2d6a594b8f9eed34f8589ee7eb0cbf49d0e0f73165a255fa82b0c3b23a93be5467f0f14a478adc676189d0f13f576671ee78ab6529f26b0c1a19e2a9ad6,
  0x8a5474fd444a29e2f90773f53ebd0063197e6f4ea8c4486199c93a8e57698fd51a1c9388d2b4992c5fa49c67962fd40a527c8ad788fd05b7ebdc38972314f978,
  0x95d9397bbc47b8f7789625d8bb5c861bf4f94ec9c0bd969fac50f962aec9cbdde22dc225faf70cebb4a43793eb15c8fd0fd3e68a9aaec61a0a7ca24b7a52b140,
  0x286670cf6f0c133e9d7ea42d31720b69d13a3b93540aed9e48582f716f8f8bd272f91fa8
         ]) (by decide +kernel))
         (br 81
          (chk 9 5 3 3 5 16 (p512 [
  0x2d875b358f11e29f0a13d5e2495358c99c6186d378a717a6f27eb219abd27cc3a3892a7e23535d9192fc852325f96b0917e2852596841a44d78c94b61aed9e9d,
  0xb9eea39866b8b730c6b8d7828d78cac4a7a584cbc47a9863e96a58a7c415626f5dae4629fa7a878b0d1f2d4bf7c97a1eaa524a30da627e325a8def941c4bc7ed,
  0xc32b67ca62254f5bc8bd564b76283bb0c8fbe4f544bc53e25293c252d0cf41502789f47ca0a3299e40a447cbd467a325f87bbe5317889733cf927d024b37aec4,
  0xd06b778850b0cada7a30ce3531864b6a62f652232c32de67090671fd9e51e129499b271f27e85b0b72561bc4788ce63cfd488fd3c4faf7409530774b97e7d244,
  0x453962414fd67ab496a327e9f23f4f967ce430ca77896267b5cb74b212668f78c97e1f4773e431557a5d1c3baa61f2a6a8f530e230cee1fa59533d4914b94b3d,
  0xc6692e3e5861fa78add0630d222d59e15ef941ccf16a789a657a0c9099e91a383296ec519e618b5416a678a053e3f4cd14756d8a53bc45799b296b8cf186f12c,
  0x12f27cf716e93abe6f11d78a5
          ]) (by decide +kernel))
          (br 65
           (chk 9 4 2 1 5 17 (p512 [
  0x8b3c245fa568cf3e9bd763142d9fcaf20ed30ec358c9294c64a53361cac7e840a9caf928bd37aec186bb4a4997cc75e207f78cac968bf1332d678fd37aedea9d,
  0xf95e3e4fd3583f3e5a649c4392215ac92f68afd1617e83b25b07578fec3958c12145698b112f43396983912af4b48c8ced71093f63216afd6b8fd3e9434bcf94,
  0x4951d2f6522b4b57b85091c774c52141d2230caf305077a8f74cd2eb7788f534d092127a95c4c8d73d56e3e57af107d2b5422b522245328137aec1f8ce5de863,
  0x896bf4f949505a9b06cf40877175293dc33912488c11c51b4708da3922ad0f5a3992990fd29c9914e961deee84a040875792a3a98882a9229b05314ad96b0e66,
  0x9f28c9092b59e4956e25c2b4c3969a662c24f92b9393dd5314b2c5617e95af90bda292a56c24305fb2d14f2253d28f537e8c325a9892f534a5ee2260ab71298c,
  0x24cd072a64ceae5b9ad5e0d63f58af13fb0c3c4812d878b0481088bd5534156e6b578f70f594a667b96ef154867252b141c4b10757883bc5295392e6b69d2c7a,
  0x11af1215273dc40a5e9f15a2b4a73dde23c51d94b243c545b5a5ebd1fa568bd3de52b10a6978ce4386b1e2854454e2056
           ]) (by decide +kernel))
           (br 75
            (chk 8 4 3 2 4 17 (p512 [
  0xf94e14f2f2b4966f5d87ba2220ab9a5b24a509eb24bd47dfa6f0ae8710e4e8f12ee53072562e496673587892c9d09d0a5ababf3395a3e6303b92d76359bc76d3,
  0x74554c5caa694c24cd93cbc25e232be66abc1c7a9090fa33922534089c9fb5356c4a531a2a5af712d47da735ccde2b7266539ee14d833051111f7e982f12748,
  0x814458209f9b09f2b57294a3a4b17d7e993536789d2c455cb1336a6258eca703b67a0aad3799c5353d4e4f14a6a612cb3c24a299a5c81dd72fd132f125a7e663,
  0xb49627c8ae3fa64525021c97a9ab04424b9a989640c4425a3e95881a9a86cf1575fea6c197f258cf47cf7569bcbe89250ad255c4b7c9055887eae4a9a762223e,
  0x54c40a14324b6
            ]) (by decide +kernel))
            (br 87
             (chk 8 4 2 2 4 16 (p512 [
  0xfeb7572224a50560d0d860537cd5da65b0b761819c1f1fc1b15cd64f877571623f4f10537c9feae83853d5cd66307e83dacb598687698875f827cc6f92ecb72b,
  0x4c55c336722ec1da6a59ad4e28ef12050505319aa669a7c573faecbf2a6ad9827c93361c60d2c3f97baf87f1dc609f22067a9999c56a22609029fa58b8c45732,
  0x94b44294a3c49d43c1c829f24a52db78769969d2c245e22dc5312a47c4ed3618ae0f13de9a3c5f26b0a635aa63e41f13a78e6c3754c674b03bbe6aed34f88fb,
  0x78a0aad89f7c83e14b
             ]) (by decide +kernel))
             (br 67
              (chk 5 4 2 2 1 9 0x5b07b96cce5ba4f4b4ac83986414fd2fc998d70719c83b0c3f66619c4ba3933af95e56d3 (by decide +kernel))
              (chk 9 4 2 2 6 20 (p512 [
  0x5cde54cc3358771bc86811ee60a1290a6656cc1a5ca42387730e96378a13143bb3490bd5121f2cd4a88941d220d23799c9107d3399a379ac0f8de4340a7d76b7,
  0x532feae2538b64d07a5aec314abcf5a654d77271866983f4d647542d32eeaf331762ed92529625e8c6f795a9c7cabe2384c52fa2a4299d7cada0e61aa660d2c3,
  0x3d53a7883d5e282b0482c442586f4cb249493abd5da246b1114ca94cf162378912f57707a585c98a78d5c4b24a848991fd4288ca42e622215457ecf42529eb4d,
  0xe88e4c4ea225dda6771fa6b41d3f5f12f2583387d1224eaf9a6f93242597a64a2532569bc38992264f5214de3fafd7608610c7f0ce470ceae41686274f12db0c,
  0x44ce0e5e4cd2b531416ae62e224163e771213c6aebda667f4bc245fa88819d86a147de24ea7c19dfa9794f1760e2144b14d1f1929a8ba2b96cee4cd4355c60a5,
  0xd1934cc244b6f7959251f2284bd608bd4cd1d335d8c152e3ef10c12d97660c7752c93a66254b17e9ee5dcaca63e52b97a75a69f09920e1fa81aba151f2ae83c4,
  0xc1a9d2c2594298aa62050a38afc618790e2b55c9472b6a3b0c4b78aa67f1425897a10a3392df2172c92f42e466f94c9bd7630c142f90fa895dbf43e8b71114aa,
  0x7ca0e0cec32d8bbd4c9ecbef64b53395d5c8399a25ac5d5d4361822592c34e80ccce3bbf45ab3447c7960933055c8c10ce2cec13f6df5741c4b788f10b65eaee,
  0x67829b3c6d2c55a4a45895abd33d326f07ca86ad2f40f8b6219ae961fa62c6290252a8f5778a874b3f860d4d4750c1424bde23e583c9b04fd33ccc99b076f066,
  0x3f43f5323f50556b4c4c844d2d52f10ca2a57e2e6960fabf16a817eb3c58952
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 142
         (br 103
          (chk 8 3 2 2 4 17 (p512 [
  0x287920a913d56e4b4f9a1aed2e12ebb2dcf595b1c8c87ac0e5a3f451e06cd9bc7ea2a82a0c3ca32246a69763883a8435dfb192fd3a0b69f52e30c7b4ebf6b6a3,
  0x84972d5ea9d12d2c44560a41d052b65a4ec0d772928ebda66142ad48482bd47e9ea5b9f44b5fa9916e4ca45762c4819fa3f65a90ab44b5fa993f94e0f2b725a8,
  0x194c56f968b11fa5a95a88a5e06534fb4d52d1be2abb03ed191bdae48a0e41cfa3ed3359d074f8b9255454851535c50cf76f1926bccd2ebb1075d8fe4baa5fa2,
  0x10323e7a9
          ]) (by decide +kernel))
          (br 79
           (chk 9 3 2 2 4 18 (p512 [
  0x7cc63ecbb1bc3ba053221e6f2957af9518f918630e3e96bec7ccad5a1ec878f695bf55b4560e0debb2b66b10787be5ea1315d8bb30eae3ecc95163efd4b6229d,
  0xe4888f2b70c93e5fabb5c8abaeca383abc30d2f15f2b7c8fb2a610d86bb338c51765caf695be4f61e2f922a2ec8130df264bf43e5fa87c953235d5b2ec578af4,
  0x3e2ed2f54c9c95a3c4b95b87f6ba0ec38a933414f562cb46199243c752ddf260e0a4548ac1511186f5a98fd0cd508fa3f5155ed6fb0aec2ee731f14d5dc95e23,
  0x8f90f1ea618fea31f282a66bb8a99c1928fd1ca77e8b151a222f408a7ba3a2a14267142974caec26542a70a764a8f1f78b4c97a6a30c649394bde2618c35caee,
  0xd254cadebb0b75d87d35e3e30deaa3089519768884692ac31ecbf7aae4285115d8789eac33e62a8121e1537ea437357cafdbd9326b334f4cd5d9331e22e5f2bb,
  0xfb15243
           ]) (by decide +kernel))
           (br 91
            (chk 9 5 2 2 4 18 (p512 [
  0xd574fc3dcbe0a20622bb518bd162bb4acfb2eb6b0a15da56579f6f90fa57b2666123050f6af25e638c7949ad892ae638bb1ecc52b75f968bb7ca7e88a8e3e97,
  0xabd8576f141843eb699bec3d420c1fb5c1512629ed46af14531c78a0a409f7150ce3d60a3c50f485932920a5ed3f0dde22be523c6433d5d894b14b1444669ea4,
  0x51cbcad8f5b0a3e4185cbd6a64a4834e65ec38acb43c4fb17653df6b10d71f61891294628ccfb3d92b04c43d0528502bb29e3592999bec2c2815d98e2edf6910,
  0xad863a9a31d1997abec395cfc415128394f7a861bc4c74166628c6399b2925f33628788d68795256aec262bb316be7d86b56cfb31586a38f85d9e25ca8c2ecc5,
  0x315c39e41061d06b9ea2a98915509bcc5aa635c7de23d50f45487a8d8e8387cc94a3ccc7ca0b2fa2863bd6421acbb27b450a18f66f5dbc41fb051e546b920ac7,
  0xb28a2ec6b78972a78f85186b4857644bc67a12a5ebc503146b98a93312b3ee8efd3c482b2478c845da6643e7a4ccbd4f7124cd2b1bbe5071492f42f1c5768197,
  0x687b30eafcc4f956eae3c67220b5d55c5092af18a8f93355b5ec94a3f03a2864bc4c790861b1e66bb14635883c0d2120b0f1f3335d86b12a5a8ba891863c5767,
  0x3f487bd452a84788fb43e0a88c7c20a4a99aa33da56a7129a
            ]) (by decide +kernel))
            (br 97
             (chk 9 4 3 2 5 17 (p512 [
  0xe9bc09663cb505adcbdea26492cc45ebe4578ad2f5f2495392f662a714e2f533151027ea5e35cbb929ea9d1254ea948a892b368e5851552915334a540a25e2a3,
  0x72fd0de56cfb5789d31c43e8ea9ce4ad508b95ec55f22629f97f472631f3e6224150f10f9ca235321eade3c4d5762e549205417e95d92d7c4098e56d2a1acbb4,
  0x41e329d0795099b4d24a31e2a4ea650241c3786bbf50787ae447eb2b59627db1c2a5727d98ea582806f50aecfba3850aeea73941ca2a4a989359f89d2e6662ee,
  0xc1c628fda9a7b250c541ab4a998f119583c6868fb1df6af0b1a68bb4c8539625dc3d7243c469628a9e458ae42c68f1905f9a8fb2ecba994e8b1114589c41fcf2,
  0x54378878be496a6b5314d3e54257e3e3e66aad2e643e7e31567bdc94a3a8296c44a190f46757075d83f666465411e33fa3b4d5316751dfb5f20e88afeb654ca3,
  0xdbf48aa7e929127e95af11fa315ea888fd44542a995a9c2c41fe66a7b5883a224454ed340e567dafc275fa266fd4869a51d574860e3f5074a4a3b4d058a9295e,
  0xe60a2653331c37a627e856af5f22f4ad8a8cd44aec4c9fa9f93f1bca52b59a49452d846f2b53a3d4a12b5527b78881c15192079b4cd59133210b982a321ed07c,
  0x50aa6bb1426487ea0ebb8785cbf62b5f1424fd317ec65f217263aa6bb0ba41d255d85caee1e64d7c94a2a7e98f417a8bb40d150c9978d6c71fa839124c88d48a,
  0x35e7e8788aab4acc150f446ae43cfb24a7da1ea90d750de2879f6ada392d06f31d5af144505979fc66931455760ee8f8b92ed245ccc6be176c7a085c9ee3209a,
  0x1192a6a1234952a52d2527897a9922a1f27ea0a6722b0750b1cf51527c92a3f4fb56890ca60e3f507489dc7ca6290a7b111e2
             ]) (by decide +kernel))
             (chk 7 3 1 1 4 12 (p512 [
  0xe19aa120678a8c508055e8fd58a5ceebb22a7e962454b11fa36b4cfb4b9152c51151b5c3c5051354eb2576a71622ede2252c5968d32ee2a414d32f4fb28e66bf,
  0x2aef92f4324f9948a2bf56247cf98a8b9be4ad1fa7cb253a970bd829e24d5110994e9225cb2440c629cac52
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 151
          (br 125
           (chk 8 3 2 2 5 15 (p512 [
  0x9bf4b5336734504257a9cb151f9ebc49a84b6227caf4ad14a2f68e4389749d332ee522ed7ba9b1612669453053109751e8ad328ea997258cfdfa2b4bd335e29d,
  0x317a9396e2de227c881add279494123f1120b2956881a4ebb34c7b21d922ec989f541176bf2065a4e31124ef92066789f49c5728d76b91f254d4f82ca68e2046,
  0xad4f4c1169389ae5d8bb525735d0cf60a1264cce0aa68a7a9a1774f56c2499b5d3996ca44e65a2f4ae4c5294150225c5ea0ac35c848aecc321cd70975dae67f5,
  0xc93168f8d399ac4cf09fa39ae5189f4b992bb206b0a6a33cbb9f93f34e722ee5b1113149e0af9169848
           ]) (by decide +kernel))
           (br 149
            (chk 8 3 2 1 5 15 (p512 [
  0x5b4df2889470c3699763c4bd64cc4679a65e88761b5d733f12e6492922aa910394c44cf03b588d38899e87206b76181b33c7ea0a8a9056792937b0c88d4d76c7,
  0xf60a46575306221ec329e35f1a73dd1c61ae4495053d987118189f4446b20c7f69aec14ea916ea3aee0acf29a699152ed3d10362976c90d361976bd788bf5642,
  0x1ad4e3fc142597e40cfd3e4ae20c1f0ed8617a53a2af12d26b8f12625babbe5114fb4c564bf3d9fa29a56b05753f430de22c62aa12
            ]) (by decide +kernel))
            (br 93
             (chk 9 4 2 2 5 15 (p512 [
  0x632466a84bd938c95145b97af12e6ae5148ca7419dfc62a62a0ce425c7c3da722593355d591ede291292aba4eb97c8d3415092a64253a7d119a3a4e84ae6229f,
  0x63d4d06cf948bfa047e98e948829328181a0e2241481992c720699a73290fd7c87b82a445aaf238a324cdab82b352eb72fe3c54357c25e0e25d6e8cdfcc5d1e6,
  0x5735c4b55741e3ca394735cc384a634d14e3d986c909fd35471dd06c3b36c710341ae64cebe58567595aba3d160a35cc725a84b24488bda695f829428cbe419c,
  0x929454b518e32a0f0550911928c754c9990564ca559466cf7f22294a2ad718e2f6533996b3c3b9254ca320df1f2329912a5a932bd66919264bd2ae639bd2240d,
  0xc7e8f6284b141b24948c7195293e92347828a12f49f84192ea163973051632914763c46324cc488bfa5d475c88d94c144254288c657e4a53d22250932972b683,
  0xc97e64d4c329f2414bf32613292127e91f31757a69925251f7c8326130588ae4699fa6489788a75627b0fd99a7e22263a6b79135849865cd34939275ca2a94b5,
  0xfc446b8d79a91934d058889d122f10f128a866f0d751c2dbc6f30513955d8f3f4714093b115e877444a1274829055ca9c4e5fa5e9f282922976480dc14f913f8,
  0x1133514641912224839a8fd265937f1a63b8d31829ebf505419054654631cd33
             ]) (by decide +kernel))
             (chk 8 4 2 1 4 13 (p512 [
  0x396e20ef99c89f30d93330f50d751e0a5fae488a75463e48aa664c6c2b93c5a73f1a64258b8885f9a62fcd382a22a3a38d341425cb127c9d698ed8b6bd5cf75b,
  0x89a6d7232b485e8aed32ddf267ce425d6e0dc9731da620a63b5c9121cc929d8631d9e30c9689734c69e6e7e28e66d7af94144458476b3a0f7f1e3391f3291a6b,
  0x9767a8c88b4cb7106379e216e6713c38afcc39990315da6414bd0e253afc9d4442bb4c41b0eaf472fe266cda5cc369b2422a7d565f28
             ]) (by decide +kernel))
            )
           )
          )
          (br 154
           (br 103
            (chk 9 4 2 2 4 17 (p512 [
  0x96a65368a2f51f10af92862a524bd515fa81111454fd5da96c782841e9b1548509212bd4e5118c85eabeb6a8426576f5129a5a127ec143dc84a74c7bbc465aa3,
  0xc76193f11264639092be9fcc52d88bf45697616d33298fd3da5d0647c5a9154b55b093f672fb0bb5c6122edfa1769d10e8890af95a98e4548aaec93a6624e5dc,
  0x3f4adb8a5749083a72bd414ad848837aca44e972285024c85f2853f1196aec8891152d476393e1dc5ec443f6a6c197711a5c888ad3e51148686c99fd763e43dc,
  0x97b15828a12b4c8c552717aa98bd4ba0ac9949113d4a18ea4093aa9d2c95a4e8a94944503051057aa2aa5ca57e4148a89f82a84bd1078aca5118c881266fd284,
  0x5ee90a13192fc2d93360a564ad4363cb450aa6888b931cf91734754c95a4a52dfa999ee90d7d924c495a4a8131c88a3e52c5b4951f4098efd49c4c63e41cfda4,
  0xb5c9c42656c725645
            ]) (by decide +kernel))
            (br 79
             (chk 8 3 2 1 4 13 (p512 [
  0xb0bd17b4534e965865b2788a74648b1519862f52d2be0e30d5a3d51f60849d33a4a2a57aecd73ec1ea9d5d982c37c84168ebb25c518a5d1d275d8bb4bbf622b9,
  0xd8c91e5193ec3c92564907879f68cabc87bd4879f71f6185e9faf70fd7bb25190fb28dee4bafc7e8f53f4f695a4252d2b61b4c52d19a3a0e19d863f4c33e9eab,
  0xf70520e466be3f50e3f41acd3339463dabc60bd68e2c4bf0bb579ea4c50758993478287d3f47a9fac324e8fc1623450f657ec21253db4c62aed5e43dea8f8ad7,
  0xfd3dc43d4b49d76419
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 17 (p512 [
  0xa49d2b212b4a56f52567ba4ec528b412de3eaf5199c863bd4c53f4c28fa6497e7dae45f894a8ac53d612305fa9d9092931a8295b4fd8b093f45b6127ed4e5b11,
  0x193f2052b1a65692af90fb6397ea9cc5fa1f4bd1851f4f45eca41aeb931d2b539075dc1519608bb3e4bf324fb17e3dd317da57090bf98a56fd16b649a7274653,
  0xb931c9498e928a1ae4f63f5f6ad0a77ea5ac9292a6a669498b2ba7c149494d828b49f67f31eba18f059f881a5905314c728ebd2b68a3147b9f6ad17240aecbf5,
  0x649152668213a66d1cada3e4a68ea9ab5f73922a9291f4ad33639822ecc15c93f10f1f4ccaea4e1f48d2b576b9314ba2451549438b049897629d82b944925296,
  0x6ad2743f62a92a86922863e3174b0fd23f5f3d61f530ceacd847aae7225e47e93aa10ee3dad6a5dccf5a7b048aad613aa1949274ac7a99b290af95698a5d350f,
  0xa42443d3aaf629ea43d27141a3ccc57aee570720e49d2957a868f8fd5b5422bcbb9587b4ad096487d8c9f6ad17e839925695931cafa9ec92fdfb2518e204fd10,
  0x50a3879771f1a6648671e53a63abc518ce28c7b175025aca32665dd0c9596535e1e699ed3a47d2aa129207b585429d31d41bcacea1d3c5da624c519119a3abd9,
  0x2fc98a56879928
             ]) (by decide +kernel))
            )
           )
           (br 136
            (br 78
             (chk 9 4 2 2 4 18 (p512 [
  0x99ec51cc35d98a69cadfa24f7717615fa1b3d53a5a4ef70933d19ebd14631586af8a5beea65dc265a18651da68cbdc5d97a30d92568bb5ac264a0f695d1dea9f,
  0x65460f6bb30deacf23e1fd5f53e121a74b3ec534f9a5ce423345a5c9cb78ea33cc39ca4f211765a86197b452d5f617651d14b58c85db0da73114646576484af6,
  0x4a2736b18a29a865fbed8617afb4645a9f44c8fa971dd760bf61993099587d8fd8c8fd819195db0ca72724652d2f576973d896ce4bb1ec0f65d9f27d165fa52c,
  0x2d2ce7ca948f8add14953050e4c9471f27ebecd32132d62ab4b294a5f85dbdd539685dbdc7bb04ad17f097cc94a3a5651e52147358f75728d6ba597ef50a63e9,
  0xd92192a728d76262c197a64d163252c7b316564c41fcbfa59f6c5095c654b7c8f6854187d8f6834acbf4abf4649270f698bdd3da98438fec52d26297a3fd4e13,
  0x849f6f92624fc43a971f49
             ]) (by decide +kernel))
             (br 79
              (chk 7 4 2 1 4 14 (p512 [
  0xebdd053147eb0ccf96d1427ac17e9ea2c44c5ee3d962fd272f55185f60a8c9f6fd193091e4619f282a34be9f48399ea9ad4829d5760fb51bdc4a96aa9aee5ab9,
  0xbf4f525a2ec98a568fd35fa4e5eab71767dc146087e8967d30d762e29c97f4b3dcf520afd519313f51f0fabb3d8872d4a6a729ec7df649c438c38fa4f476987,
  0x6
              ]) (by decide +kernel))
              (br 92
               (chk 7 5 2 2 2 15 (p512 [
  0x94e4ad05b69a9c7aa0a60a546b8fd3d6cea943b0c40d4e58a0a7a87da0b4b63adc539627c9ea49e0a5f86ba54a52f4f55ba8c28c35bf586264a96785ab3d772d,
  0x20a3912b588cc4a95a7b2427a8bf2d4fb4b9327f2ee254927c833a14772b47aa04bf3241ec33b3a34468c97a97a895385
               ]) (by decide +kernel))
               (chk 9 4 2 1 5 17 (p512 [
  0xe2b55b9867d1411c68aa98fd61abc418cf5a85095e2b74d1f6875bd4dfb3913d6298f2b0c1a9943286121f650b0c30c7bbba8d9e1fabb30c5d99f095bab65a81,
  0xdc31caf8285bc14bf63d822ed6b2512715b454292a3e4c76794530cd714b4fe9b1f5bbf45aa0a2dd057da4a8723e69bd546062d34c1a999efd14263499284a98,
  0x2145ea35fac35d847d0e57bf43f5865796e2dc2360d2ebb14584a7e31d457e85b9770994a0df6043a3f4550932fd08594a3ef56994735c5aa84c714735e1231a,
  0x4848498e9ca4e5fa0abb17ea3041d1d3d84a425d8992165631cbd9cb4deb2912b27ac1106af7e9475f841bf5091fa4a60aaf129829535a9f44168a6ba4acf095,
  0xcc294f62cb496992ab9a73d568515a657c24a5cb444b0461840d4693a1d82cf0fb41986b71653eca3a5a92a385194acf30e122f74b525a6c7828295eec918f05,
  0xba3882beca31f6bb146978fadc53d4b6188ca0abb0f561d2cbf1fad3a3cac51df64b5a630d763eccf639393288d12e34cc15094b2d1a72506bcb586519957a34,
  0x8f19518bb52c518fd2258652d943f576bde0e5acf29ea5a7e3ec4b4ad3d58667a06258ad4e5317da0c8c9f6a37b8c93d5051ea51931484a35dd2c2c50e5aa0af,
  0x3e234a325492a42f51ee7aaeca52b68f4b0c2b2931588955dbec9885194e3f21ea7051052655a4a87dab485142f50ea509327f5d94a2ed2e4654e2ed254c420e,
  0x9928e64a5afd3d42a7317e9ea5ae
               ]) (by decide +kernel))
              )
             )
            )
            (br 103
             (chk 9 3 2 2 6 16 (p512 [
  0xe5053ea0cd39055d9eed725a5fbd4949fa3f4fa7a922234ad3d4916087ea4a5e92250c14f98c95320a7aca65a1ef470fabb5fa045e9027a849542f98ca74f6a3,
  0x2a106bb5ec65f23d5471793d57651cd2aee4a83c1445576a594b54c979c85e577438285b93a9caedeb2d24a1474cd43157cc66524b5050a92ee0a17e5aad1ee3,
  0x5316e489ac5b15a83a868a12da4a32a2a66bb15b2ee7e99d1c54d475dcc58e2ed39213451769d0f55dafcc70bb929497ea2a2ee8a495454ccb2cc58f05043c96,
  0x4bf213052b506414ff255d87b31c648c941463a2a0cac952d05454f6b75087f2c4b74c92d4e9054b48a9627b4baedeb291828385ad7d472ee4aad85dc9507509,
  0x27b8fb305072fe1231e0a87060c0d078297ea76194516e3d95a83c1521464f925a1227cbed194155a106b720a815e9212b5074e85e8fab74152f151928288caf,
  0xb85bbf58e975d86ba5c4883eab4c1a9b06bb2567d9314fd2b5b94749dfa2d6c314cb792850aee0e2b4fd41cb796b1d07050c5639f2828c112d9cc25054b85698,
  0xad8e29aa92547e8a6c7122508a681149a694d8ac1c25b3341d491edfa8a83ba0ef91d43f91a911fa7d40a7c44adc1bc64a7c648de897e9820f7094b4afb05025,
  0xb93d43d466b51eabfa38b53d6a74b30c2ed3d106af9492f68e3dccd538abec8a97e4194b638f70d7144bf8aa84378f664af5767dc6459e66566063ec37afe83c,
  0x16f4799a7f093dc5ca865b87aae545af8
             ]) (by decide +kernel))
             (br 130
              (br 79
               (chk 9 4 2 2 5 15 (p512 [
  0x3aa6af588b126507053a3adcfa2b4fd514af1721bd7657be4bf0f1a5a1e07e662c4bb5168eb7518b1304b716e830b15ba8df615ef926698a5666d147ab05a681,
  0xaf3ea62bb35e561277ecc5412f4af0bb54d872d28f337dae4579222984a9ee8a334489f2649e48fb045ba4a60c241926b198861ee1eafa38b4bf6a62e42e495a,
  0x771830fa591f55c7f1ad274ccb118607b8fadcc32951247cd72bd634b5182fdfa7ad25151f28790f3d4952eb0cb125a7eb2452612969866f5d8879fd3314e4b8,
  0x99850b0cbd1fac91a66f95833b0c2aec141cc6d34f5afadc5b97a6f0775e92ac99694d3d541131a3aa71f1927aa9b3d16e3d68e5fcce4a3243c95e96c1cfabb1,
  0xea52de2ac315e5e86f2d9254c4f62f4b71865b9ac5b8a8673142587121cf74754e3e29f2d49ca7a4e98c553347eb6a31fa16cc927a8ab0e6255c64d1c48c551f,
  0x19c49531a5a667b1225695799a0ead96e3052b1ad4e20
               ]) (by decide +kernel))
               (br 91
                (chk 9 4 2 2 5 20 (p512 [
  0x4f575da8c4acbb6184b51b1d0613f47d3378aed2e6b1768fa8663972146b925c18e833268eafaec5354384ac6623f67a31e5a3144ce8ea325cc1abc40aee52fb,
  0x6b9927ad1de20fa668cd038b1e23b5d8f10eebb28d5e28c51d4643d2d8e3c442450d14b54083d51a94a6299e2c3b78aec949e29992912ca2a523ba59296b93f3,
  0x5e63ab622ac70c75cd0614d32457a268a813dd1c649eb5f5dcac4a52d0ee969f84fd332645251a4cb34d7789035f06f1ec77495314a44a58296d5c8acfc92a9a,
  0xb4d2ae97afcb4ad844b0cc92443e41c92b368f337898307d2bcf74341c9694949507afa8e58b2456d0778bd6522534b0fdc186f51d1c9763aec60860a9c4f5c9,
  0xeb92123355e7ea0562a3106324893d87d4cc4c69a648cd4551f449ee8e12c25d7cc4a0e3f5920dcabd1d65a6c949e94b5169b3127a9fa2a0661f23e8ae056722,
  0x1e86929fb0f2463e266832ae2188356c911231fa3bc58a4cd2921c635823c9334a4713d43e0e27a99bc5a254fa59334a4669ea1fadc3c94a7e42806d7538449a,
  0x878c12bc3f3353d1f2069989e57b168faef4b56c5794b4a531a3ab616b5
                ]) (by decide +kernel))
                (chk 9 3 2 1 4 15 (p512 [
  0x25279ebc55f431761a72b5bcbb87a5a3264e5ec438c71ac44a945d1ed4ec1cacbb8a8a1314a2ca5190d6bbc9c96976a30c994a1eb634d5b4ac428f164a1e6707,
  0x5a989eca7c557226627b0f35e9632576f19281b32484959122a30c5a5a1de25d2eeb59f74f568aba9c892ec29e3e8a8f55dae452ca4539e287608c924e949923,
  0x5e9eaa5a08cd2f6624ac9498e8729e192bfd5d6778d7e665ac2eabd2d0ad4893251b5e7a4c5091f25db1e3f2517649d2dc893f4cc5dcb6ca5dd6ba79454c49ea,
  0x5656799d3c438af528ad31c7b12a505eaa523e2e972fd23e2631f49dae29431ef250ccd3d95d354e2653329a259918fa66b94a57623e4291a5d4a4f144b047c8,
  0x862ab296dee633d0d3438b2d2c85afccc54ed698a4e3256b8fb1c3250a2af5f99a3e4c498a3e2fe1f3d02e992a72c6bf333d8958aae42565ca8b6b8aa7a56e5a,
  0x418ff6b2ecbb151224c8af5de4e96
                ]) (by decide +kernel))
               )
              )
              (br 79
               (chk 9 5 3 3 5 17 (p512 [
  0x62a56bee8e9d15e7a8b53d69259d438a84ca3e7aa74c16196e3c54517e17ebd2be8e1ed6f151ee5d96230c5b2ee4f1928a1e31f524b57ecc54651cb750df6b9,
  0x6750d821bc8c9ad320cec35160e21546bb22a3f4913d5435d852e7aa1b5cc9286bb928245770f29e622ee3e7b08352d5e494672fd31215762eda67acac17a8fb,
  0xad29a428b635c57a92c547e965da8e4af11761da563e8bb3ee925ad193341b8e26f3ed7a52d2b3ec99a575f578fb8f91915e41992c310a19d5ea19221dc7897e,
  0x12298d04314cd6095a7e8d7426562f6634729a2f662b70fda5ad67da831f9e8c921c5d9dd27192439068d18a5da3f3d1a65d95e5ad34699768fb0a5fd042be56,
  0x7312626095e648e2a0a72bb1462ec7ba3983332631f7e88128a3ebf47da6741099ab4b52f69a14b69cac7b0f6a312257a3ebb7ed1ca6ade2a17b1518b3910afd,
  0x3f498a675f19a3e8cd3a8c9636be43d345d99a5348d1d4877e8af3d5827d8af51d1c51850d2e8e7d93143d33afadc214bcc669a1a
               ]) (by decide +kernel))
               (br 91
                (chk 9 4 2 2 4 16 (p512 [
  0x655a5ed34b5325764542bc85628af2d69a4a4296524c9af1e43bc47e8715d8f62354a8151894ce4c912253532bb639592b2bb95c94284c95798e43d465da52f5,
  0xc1428bb5e84bce54d57b16525c8f143c5e95ec50bd4fd9a7ecc43d8c5334a1a724521de23c5f71f22aa6a8a5cad73351cf49c8649e34b5792223e57932f12f44,
  0xbb2668715e509765fca4b995d149884c59abb5ea923349125c998f947578994ac95b24bf464fb2127ecc4a48998f95ef12a63f54943d15024650f3c42af09176,
  0x13987ca48caecb995c54585852e55e2e57aa48a0976a7bf6322f45dd354317b3921e5d96b286bb2fd39a6b365221ea497b754fc53a92f717e314bb5ea92fd988,
  0x9761775752e8633451976bd286ab8faada687d2c2948fb21e8e1acc3b5d0c5ae92fd2be5c8b915b094fde228cbb5ad36663ec66aae5eca4b51f65a92f1f9c86b,
  0xb91765ccaca5abaa6c7c5da322965d90f30cf3754fde21ef755c835b14b563cc438
                ]) (by decide +kernel))
                (br 143
                 (chk 5 4 2 2 4 7 0xbec556f31c3c94728f3d9cbec272a59ed3a297250b6fd56b243f4f65bcc787a524e5f6a1 (by decide +kernel))
                 (br 156
                  (chk 8 4 3 2 4 19 (p512 [
  0xd4c52b15e51ad70fa9d2c1f5277e869abcbd928bd2870f8a8c543dea31d774a47ac3d4341133959414ce4a15e6ba869d15ead9e94d7ab2415eb2c565266a62fb,
  0x9a9a69894ddd53cd9532a6af3e887d4eb32b078a770a08750cc6e217a5086bb5ddcb5aae7ad1e52454a2bf494a56c11fac7098b167a7ea56f1a6824b73a3ca4f,
  0xf14c69b7724abea62c78c2a87475f61f53262b49e3592521274c5a74763de2bbd6c69843d693f8ef4721e789294968eaf0d750e2a989253f53178a9cf76b0bba,
  0x252b3a9acddcd334c43c9e24c57a509eb0f133a6b576928641c28dcd43a38
                  ]) (by decide +kernel))
                  (chk 9 4 3 2 4 17 (p512 [
  0x73e9310f66293a5cbf41ed5e2bd43255f933133a3899d1e0eaf1475defec5b4d0e53c78a974d177532a7094c4275a67895a2f5af250d3504d65adaec5b04ff2b,
  0x2cc43d60e2644ca8487bd47ecc499ae79b3392524ac12b6b21761da52830a24c9ac41d8a14e7b5088354ccf9b0d39298278d655e55c698df25336fd6b8833050,
  0x3d4c12b4c9a686bd2cbb4654725afccc2ed0f3d94618ea71475dad68531e2b333bdaf40baf129b5362a8b497e8f13f4a08fd78992bb1fa2af475ada65f9934b9,
  0x771fda68791943e0e519411eb294954dcdaec35e2a94ace2856792d2e8e1fa6b94655cbd21de34d43c10ebd789734118329282abc64b5a965a4f12af1994ab2,
  0x4519761ec5099d59a38c7c6c66962f42955ea128d435f8505455dbf54d52cad0579769d7ecf593251922bcd31dcf63f90610f8aa32af16750e1ea749487a867f,
  0x295a4c8de29aa159c3b95f5f5068ef109914347338a0d1d3dacc657635c1474728976aca74a3b1c244bba48c12ed420c156d1d5e50cc1214af4e84eabd4352bc,
  0xdd4f55d3d335e22954151c5768ebed34a4d0c59e8e20cfa51686cd608bb5acad8f657a74a3d360e515eb292ae5bd571466bcf541a3850d2686252ac8de9fd7c6,
  0x874fd413386b9acbb5194918eaf2967d9475d99cab9faa3608bb83c645354b54e87091a6a599b465767d9433f43ed4ba3ad7151fb19a685cb04fd466833d05db,
  0x15ebb0bda5bc4bf29a27f491f7455068e2150255d4ac128e0fe5396e823ee9aad292578d6534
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

set_option maxHeartbeats 0 in
private theorem sub_11 : ClosedState 218 (0x2000000000000000080000000800100000000000000000000000000, 0x20022220007ff400000000000000000000000000) :=
  (br 125
   (br 159
    (chk 9 4 2 2 4 19 (p512 [
  0x1618bb30e0727093909f27885eab6a4dcc12eb182993211ae9c96b19054e0a62a4e13115d8f10833ce1299c1536424183095d9e2d71fc771493f9095dc9d86ff,
  0xa499ae42c5274984bcca387cac4f3498a0c14b0a32bd3242f4c984bcd76243053c5a64a45190f09464ada1243be57e315294d4b90bb306525ca3290c15453f4f,
  0xbf57294c46620d758d24589435384c6414709304d351496a92948b2a4d2d84867d96624b549a2ae60a4a49aafa96c24b28c3acbf6232108519b454c5725145dc,
  0x30c43987454784257a61c146990ec594882d25550fd6ba7269a02875c8c31292f5865fc247ecc53aa307ed1d3d4a60a7c878b3461a7abea5b114a6b20b17e8a3,
  0xb053f555989471827b16a69976c93e494af5734512d548a3bf482aa5725d87f2ed0220abb478bb608834ac5db14699ee5a55b988cf2f612fd4eb0caaa0234cbb,
  0xda4e12b54d4accb496a629d1769892d4ad594c6d3292523f5293de628490935d77531477ea6a4ad03192bf35d352ecbd848d7ac90996ae4b9aa65fa86a48bea7,
  0x5
    ]) (by decide +kernel))
    (br 147
     (chk 9 5 3 3 4 17 (p512 [
  0x10cd2ee128c9e2bd20afd9892d514788bd80c5d290995cc141764b2062e84a3c80a8aff60b0c5d94651d0e6195519252986b990830cc918682a95264bd363b03,
  0x4dfe4250520b412f4ff1a6525b196d6c79d2e9a12c6f2fc79a7c4ea3c3c5099488f45d45414a28bd9ab3a8c6993e51bdc64c4cd26964e9467f5285167a66c14f,
  0xf11dd2280a4e5240666274969f2f162a8c62845e5b294cde266a6451a0afd5e85496a4761280b2cfd5885e996f13f592bf19a788c52f62e4a54b4d53d828993,
  0x60a8e8f319cc13e6129f0ad84a0a58882c2480c66962850520ed6975dbfc5c96a2134962a020974993ad323a34c8ea8cc19489380be54a4cc4eb4c4753a849e2,
  0x4b1425261099ea9229b1425cbd829327cac53e4744853eb113e47a9679849b34c13c6868b29a989827f65860c14589f260c2444ad669c744c4f9589927f0c122,
  0x12b234d6b565264a4d734eb64cc9ea66add669a22e82a4d3565a5c66945424993f5295da249493a40545669015156a275e2a58eaf46289d314895e8c54cd4229,
  0xf4f9a2896bdd724b6524a5e232c668a196835de73d4e97298d84f11aea38a3438d721df3298492d1f2f135c3e65b29126bb8c89491e4faed4513ea32c2b513af,
  0x7642448953050f969c75425955b7eb2480a428b9a61f4548a132e12525f2d329ef79484259aae95d212a51a73165c148291252a92295971d3f572b113a699494,
  0x8084bc253a212d362a944e85ca7d76808cd172a29e26ba7c6998a5c96aa5a48789769f18a78a6542f911e32932548d32263a56880b2c44a653e2d491404f9425,
  0x4ec2469d144250132d766bae449a5a4859a4cdfa80a644757223a2059acb
     ]) (by decide +kernel))
     (br 153
      (chk 9 5 3 3 4 20 (p512 [
  0xda5c7c9463c4b3abf05325379728af75bc7ca6aaa21353c3a0aa395b26b43508a7a5d473e55b165c3a8e56d32f15e84156e609e34f16f4990841696ada5e3eff,
  0x72bd8e85ec243c4d38e884be57b2d52652d71f25651d3e45659e5294669a6c564f366a0aa290940d9e87b394534dee2ec60a6c8728c2b70533f160f978b3cc14,
  0x7e92d275097889754c748e855829e32167a6c5885ecb45ebce323ccb73254d29ea116319172cc85d8c9a733df28090979cb45d9a63f53a408b29024ec26c234d,
  0x3cc4156e69d545bcf45661269827b095ba8ebb34c3c56e975ebe63a20ab93347ea0ac13242c52e6496f2128e9697a4b9e71d5f87896ca99e30915a4e97a46555,
  0xf47176b38a3b3d7512f2146446bf0b3a0b2d63c5d985a6d94a38eade138b17a7ea5a2ecb1182f3324b7848aabc45cc159a2129729e66976c5c16422dc5bc14bb,
  0x9484f366adaa2905119a3aceadbf4b392e80bc4b0962b72cf032b64b4bd5c901788f93cd9a25d4d818b15bd3e3a252cf3e44a59ef7078e15054663a80d9c4759,
  0x9680aec849927cc64f7a9a0ab720a524b298b291e761848b94159a53c408cf32e135309d78be47ebcc96ca632871fa94a72aa9e29aa5a14d6796305908f92755,
  0xce9704e828d32edf24242a4b527e127eab4f1264b6909c1b36bd9dd9e19b693e4d0ad241535a48f1b299c4f8cd1c4a433d7b534860af70bb33e3a31f097c9010,
  0x172949695e996425293c4949e321342b4a531967878da5617c9213044a4938e854b431d55496cf09499ebab2e1234ccf8cbe6
      ]) (by decide +kernel))
      (br 129
       (chk 9 4 2 2 5 16 (p512 [
  0xd2a47ecc49cc243f6629b4b867c245ead4a5cad5520256cb54a34c7b955468a32d4a556ae52d2b2fd4064266861931b5abe32ca32de8e24ca964879aac163e87,
  0x7d6703b568444cf473dd523dd3a931421fabb8ea3d8659ca2a9a12f1d498933d8b72fddc27b0e3ecf0cb34e8eaa93d7e8a28ad5cad424d394b57247aa59e22c9,
  0x8895a16a4b51c5f5c8930cf474f5222a49d3c54b1d08ea567ba5c33d1d7305a796716527d144bd2c4bbdc24c912956e4adee5f0bda8a49a731d4b9217bd3f161,
  0xa5d4a3c51d09745a94fd0b75c902ad1d8b9840642b92968697262f7d392923ab9aaa474fda1ad6973dcae1267bae457294be202fd2f4408a94b57298d1480d84,
  0x3a587badcd3a3c150120b3d52ac43b869977472dc5bad69a2d5479891d34cb92d4549725aa3e90a3b315344c68a81828699131d7eb24409e215a931ec8b5c832,
  0xdd1ec320ab91455dcc6224a54351c5bcc54d8eaf4948fd2252123a40a6f052f69a8884de8e9ebf42a68e8f987051768ec866230c3f9465a8ad4a51d4de422dcc,
  0x895177051325560a95a7aa5888a31fcd32743a98a82a24a28aaa8c9d789a6a58e890a967ba6f052eaa3c748ea7662c321230d82a08b0d166224c5b926c2a6c4,
  0x28b1d0978f98a5d9294745d906811eeb92fddc1ee3e097215131f5c83d8c71f4793149a6c2e4305472960a9b84a3a50d4b3f51d98c445ad6eaaa56554c19
       ]) (by decide +kernel))
       (br 81
        (chk 8 5 2 2 5 15 (p512 [
  0xeb0c4baf562205012e5470c1a3ab6a1c44a2a5a9cc5ca29453053956e238b5bbdc9e89b8f8cb30c9ba3ca7962979492925cfd274f962862d1c26cc39bdaf0f1d,
  0x38bfb5cad40572182a6df51720a8bd15fa29452c4505628a5202aec166e5654d22ea3d1488a028cc24214f1969014bae57a4dd291ae988a52b573211212a60a7,
  0x4d4c55849d4a6124145da8afd98c468e45c894b50520a334fd3b89d425015e85da6cc35bb0430dfa4060a84d3416e5dcb612f913e5d95548509829f3318fd2c4,
  0x2825ea32fd17a52bc4a4a330918711808d342469a1279b147986b9ada705948f93cc88880c14f361997371e633485446025ca53173f9053e52926af118a515fa,
  0x13b1145c22efd9ca3290ac482a1278a4242673291371f0ce4b8fe47a3eb38c5485174a48fb5e1c4b52178a6e30cb1
        ]) (by decide +kernel))
        (br 150
         (chk 9 4 2 2 5 17 (p512 [
  0x2a224a549a2929ac9097cd4c3f50542603435c84ebcc5b9871f3dc56de27c9ef171175d9ee80c659a1e669c14679e669c65171a633c9499d86a992ebb3ddaf4b,
  0xe4809faa92727ea32848fd88a0ad30be9c89ca862e5556e28b554251fa3aec3f5363c62e3c4fdc58d39b8d382d3d864047eaa53922e82aec459112eeaa9cb4c8,
  0x56c5c5a8d75dd0d7a20b4d2942b911a3a4c830a52e55b8899f4314d4e62e67a53535bbdc41867cdc9d465e620cd33ce7254d1947e8e2d48fa334740536465014,
  0xae6515474991653d45a1882d84a3d15771146461aeaa4ca49cab71722261a0c56d398bd4d9e3c42ed5da78d713ec3ad8fd2d4a3a0369a9c44adc7c66ab64a4c5,
  0xd7b2923a8291d5e9e6c520b1f27a6b9394a6ce4f6b630cf1a3a3f7314a78a7a2235b3e5ae18a939b86b1fe8e8fd4c1730545c5dd351256c445aea3b4d4a2e42d,
  0x11151c5288725e0a12e9321
         ]) (by decide +kernel))
         (br 123
          (chk 9 4 2 2 4 18 (p512 [
  0x4a7d2b5730590d14486d212290c25765752121262d495cd3d525a469906619af4b16e50d415cc85829888f17ab928e52cd360a94424c35da84809215dab68b29,
  0x5698e5c9ca6266cf62e1fac327295993315dca594b4d54182a134d8f8c92a72b504a5c04a588f2e541829e317069ad4c18289762c444e96a8b529110c32dc4f9,
  0xad4248720c9b30ca9953a3cc456a029726ec18299f2c261d1cb94f57a13a679870962864a9ebb0c9275769320cc334c30d9a41535a4861cd57a78de460cc188a,
  0x888b4cdcf1908b5244b4c4498ada80cdcf145e97350fd88a3f3d16d5d861b3eca56e6a26b534f58a1fab09e2c32e5318bce427c196fab90eaad678bb5b89d648,
  0x91f47cdc62e3223f4d988d34de9e8110a30ca4a861f2db11566428b931a59494c480c85692e6619ae93c593122e88a62a3d2ea634c22343679a72147e6efd09d,
  0x1c854ba684ca934d2f4cdb087c6b97f4d90e53cc335d3149e2c98a922f5aeaed4ca6895cc549404d7119a3a0295a2f69a5a3c486ba446965f48fd2ccd2935d5c,
  0xd74c69a46c84a594ba494bae931a78a
          ]) (by decide +kernel))
          (chk 9 4 2 1 4 13 (p512 [
  0x4e0a79d1dfa4450515ac512145d9efd33435d8679911b284e86717484849e2bd41602404f162aec88b4c1f4bf84a8a4ea728c8f10cf264ce62a73115dd1e6b4b,
  0xb717106adadcaca328b879b3c90a2301a1867c06a64651119e6bc04b741a5c88b4c2b25bb0d7626295af4c930da71f2ba5c931a98c3314ada1da620c6b90e58b,
  0x69a3e20c8fb4d434bcacf317a8f98a1f2d33cc69a0cc55dd1caaa02948cf335e652441a872b3cc6098a8fb357645cbb9af29315a7218295311160a9a2e575276,
  0x9117e909629e33d1e6889e28bca68a1ac4bd34a4c164257ca6acf738f91d222fd3e4f12e71f11943919445768fd1c84a9e61b143c63a889f3299ce1c48602252,
  0x67b4529a78aa694a6e1e31d464fd9c8fd23b45bbd1c3f9395de8e27c7fd4e6e2cf774e49baa69b4bc7c9b97625cb19e89b90f7b5a6523e58a1530923abb3c48e,
  0x3c4c54a494cdc4749da49e29b89729ebbc1653212224751115f88cdd179e884a22c594ce482ace8b8fd45d1d3c
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 129
    (br 77
     (br 136
      (chk 9 4 3 2 5 20 (p512 [
  0xa2e49c8ad2ecb7bcb3ac5a4a0ea7b18d1f097baf42f4b78aa5aafa7b1d17a61ab28e91da48c92f464b0c8aa7f1d0c92525eae6965d9aeaa274c33e8b54751f01,
  0xc7e95ab14b93a25634e127ec5484cfc4b91e25da664cc5762dc9bbf4bf518b723cc31fa9d0bb849fa8929d82057849927d494fd55460a8498a1249a74d1a3d6,
  0x989d56e17695b4d4b2fc5497247ac45960a9697eb74cbf42a4c75693a96856ac4a72ed2da39fac91690752b4a18aa626d20e12107314adfa4245cc54ad4287f6,
  0x269a853d25cda3fd06a4a955a45420cbb8288f5bcf4ad4b56b090c78a8ee5386997f154384995a3d902479730512b6997e87588b92d45ca2449a8e8727a31cbb,
  0x8fa9b9579e9311f45b98660a35761a6b131c2623eda5069bade8e1027d1acc328e9ea5aa50c39ba5a9d187398a843a8469a928f0aea848f8aa7eb10975dadc18,
  0x21fea52c6ba96898aecb1469154fd5a9922a9f97e484a92d56231c96aa4b552895294a92d5129327e4994e57d3f58d375568a4f49eb049ead66227b31a3adcae,
  0x224a722a949ee5088929e563fc955db0cb49725292a2ecb99096a5f86591e5dbfd52b10bb29c5d9b5496185abfc812e5628d16
      ]) (by decide +kernel))
      (br 142
       (chk 9 5 3 3 5 17 (p512 [
  0x39428faa74996adc3b81da8ebb147619dccb1e2573788a905988c3aab31ab99da63fc8132ca310565a94b14b91f6382263ea386f5d84317d27050e28fb0d6e8f,
  0x6a7d252aaa4a99a867e23ea325cc71fe63ad54a2842599a9093f94c162a2aacda0c6f25cb197b7f986f1126bf20abeaaab520a78a52c9988bb0bda698652c7c6,
  0x1230ccb2fca7528d34f4aaae52d2fc7f8b98299aa715e2a1867b14ea514b0119a7ea2461c558e990f27e8c75160a29c93285e23c4cd5f8c723e975a9554ac5d9,
  0x5285f9053bd5c5f91282a9d472f6c7618a1414c73d88158a8c69a6617e671dc7b9f85d986672fc770eeb19899b20a5d4e47fa733f1ed4e58c618ff5f94e6715d,
  0x4f320b731fe789925b6193322ac324c3f9525dbcd7e4fd3129430c6f1d8aef3162649e652a4da6a722a3d87b648b39867b1ff1514e78a02a5568bf65b1ca2972,
  0x6aec5db2c65a0e8e7707f992fdc5a4a95afc828815e88127463528ad3c4fd4543252a78a0acb3d94f3c4f315c5699258aec999e6bf7fa5c9c95a7999247c78bf,
  0x65976c920a5cc8334dfa1e2d32ed3f4555a6ad2b2e49d0c37f93aada399c2d9056693f2c4c95d8a5177316585
       ]) (by decide +kernel))
       (br 127
        (chk 9 3 2 2 5 18 (p512 [
  0x51a6909128ac9532c714a6094d4fe4a7a9375fc5fd4d8352e2a424c126f832969917663b0ca78f94b18e0c52f1f3365fc948acfe6647c4162a8faec8fcae7ab7,
  0xf07b2b553a6a6220ac13f42d98269c7c94c558612f2b3248aab54a47c4e9123bb0c9311249a95422f6b99831f45456a945fccd2b928a72ecfd1967ec7c5694b1,
  0x569532b57a2f4ad58a5da62527eb4d051a6a0ac460a94c350884af4a528e8f10656a1c9729d6b15182b4a125e9ea244c32ee2a2ed259e8c152cf54f450c9666b,
  0xb063e50557183735364223f8799c94aa85b20c5e906a72aa975d99652d7b3367e9eaa5916991fb372127e95c4c6f6a58c3378799b8bd2ba3c1d5315894a41a1c,
  0x94a609eb331e6378fd478fd4dd534b8972aea39be9607f82cc4c120a975d8936182d8febb52c97538c165c7c2eece336bfd9d3794aae2ae51557a9cc465d34ab,
  0x53b05693d45894e7a9fa20b4d305766754d84d1c61
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 17 (p512 [
  0xf501ac894c14fd40b0434dea30ccb4e88940502a528a51d67265722573932eaa2f4f55752ba0a6f318f87f30cd32ecc598795a66b189c92ed34de6280c7d1ef3,
  0x4b251155bab5628f09ed353fb3945989093d44b94a51ece2b2c1256a5358fd98ae4336027e9820c19bbd525534cd5293798a76421123f53ac31024eb347aa6e2,
  0x5d986186851eca144c54454b6935b861aec5b8f6619762dd2289196619fc186bb8a95a928b72b4bb28b8b84a4d7a425411467e93225d6f311762ecea5bc54959,
  0x14abf9887b1262b4913dadc16d6e1e5265fac5024aca124c66942518c35d926b763c5421cad2ee3e1470926f318a84ca4d126592b2c6bf97651c9144c7c3a95a,
  0xe27a7ecc54d25adc5b95aa694663a1d2e11248add472646b2ec5cb0c35a946196ea760c7c4397a2b4871ed4a0992cb4cbb2fc6b3f52628d45335415b8f729c87,
  0x51bc5cac4244bb11b2b668b1a24b57ea7ab71966197669af4c9988a724cbb24284a62c90f69b94ab71965d852b34995b8f54c59281a68f732c95962a68f6529e,
  0x1993310f19498e3dcbb3a962a1196608912edee296660b6c725263aecb90837ba5293252a7173335b84baec99a52a74c5924c4a54cd632128e34cf7a2a6eb18a,
  0x17f4cd631acb
        ]) (by decide +kernel))
       )
      )
     )
     (br 136
      (br 82
       (chk 8 3 2 1 4 16 (p512 [
  0x69d14612d52d052852e5f94745106648b93260284a1c41bfc80a5a84add96474d332452d37a3c1452d8b67c0484a02b7458c73fc53eba5ec1463c045ecde56b5,
  0x264a2e5a4b495aaa5cc145fc067a3252d192c4a93018eaa4608c15694b0bd35afe020c16796e83a38bf8ea8c52d923251d968973266e514bf28cc717ec3809a,
  0x865dd4f26e4758f2b498cf31cd318267a5d97090c92fd8f0113d8aa5a32c8f30c7f29c82a1e1216ec545429cba65c158280a2c3252b20e0a4ad1a30c41992cb2,
  0x9315b151972d25251442cc62a4f65a95b4c6598656a4e62d5f5c8d31d4cb4c89734d06c10f71ad2e5fa56538a59ecac98263cad
       ]) (by decide +kernel))
       (br 67
        (chk 8 4 2 2 4 14 (p512 [
  0x65552b256d312b8aa85013244c9a6bf61bf4828c732d3f196639a79c95b152fc31cd33260a9295b295885f8becb24d7a2568b32d6e2fc49adcbd0b58ab2e7aff,
  0x12cb93ab49c992809015ad464aca1105518db09608498a2ce52b51d43092649d6989ece54722a753256abd0ce649465b85bc553d40526297012c4d31a6c92dd1,
  0xbf618a5992cf5a8c380a74456bea4949a293227b554acb1d1586415250932c68624c813e9c451986608cb83e3c5b9465398630cc950a2e1222b2d30e0220a92a,
  0x4b433b0425cda4caa483196458aea8eb14f65628d068d11aa39159c85391f3d3a92d649055752d32c20ecb1c65ac95cad45f8
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 19 (p512 [
  0x9a6e8f22aa72fc69a6e2aaa3cc484ca60a8e9f465ae57a116b10c382aa4bd282455315143592e41a260a5faec9f97f2b20a177835b9055ead44c4b782b2e7aff,
  0xa13189fcad4349c16522ec53977051165da7e608c12ed4e15249977054dd3984ca56e0b760a2b5d22aad0d6214b64e94b9ba8634cc34de8e64bf53234c9330a4,
  0x8f17e51992b925ac38eadc649551633750c5d85dcc53f34d6231cbaae47d498c747828a3cdcbf26f250fa1f4d32e5624fcc11a6bb0fac91165d996ad618a7176,
  0x8974eb4c2fdfaa35caf429696a6ea992c81b184560acb24c80a8c22ca306ebad8e0a5ec242932b8297a64cc57251c8b126609522fe62accac56b2c8a902bb618,
  0x6a2c05471a73f30dfac90cb33e9e47a4e4988f1261424c90a451c49d47b4c3f8b6c58ad65cb469afc29d82a39a67bd2c34cfe5fcdd864544ad2624c3da5ccb56,
  0x5cdd8622c45ae45693a2ed271772d84b3c5da567ea02c33ea4c1ed3a24e0a33e3a2d424d9ead2031d17b499053dcb5724ad074c4959ee98c15474058650d4b29,
  0x2c9497232e3aa934c33c6353a0f2b5f88f284bf15a7bc15019bb0c49d0a3c81dac6224be93c145dcb59e1ac35a564acbb828a7085594fdfad311d69afc27b159,
  0xc723d5a958609765b469534ac448fd4c93a7f31cb5a560ba455693a8f6982da532d18e47a57051a6fd508c718a4699c58d52ad0ad47882cad4ed34b501a58775,
  0x53c3e8a3a7a7eb911e6293a2b527948cb2565683d866970a2d7ec693a3d765384a9f4fd45c144f6563f501aa901a5afc264a92752e5f902404ad5acb572cf0
        ]) (by decide +kernel))
       )
      )
      (br 127
       (br 69
        (chk 7 3 2 2 4 17 (p512 [
  0x6a714b8aa7a1dd972ed966091d45533089454d6c313a63176934cafc5892117f2b52c84cf452e0a5fc554e4953d5554b50e664a543498668fa6715c3ea5d76b7,
  0x1c5ada64ea966722b37618c3187152ecf34c833527238cf05274bb0bb79ad5628f0a5b0c9d2d562499dc8713d45597359264f5294543f4b558992691f576971e,
  0x22a115c1b169591e6e69a4ec308315e8e939290574199d634cf36bb22a1
        ]) (by decide +kernel))
        (br 165
         (chk 7 2 1 1 4 12 (p512 [
  0x5186fd989053245b9f453aa42b539424fd4bb4c82b2e9b1f0fe414f61accb2824dd87634886319c8729e8e08c264d665b4c2dad673151695365251ca78aa6683,
  0x186629a7053d4a7ccc3253161d1ccb044ad2a3c14f552a6698ac43d88f29d86658a2aaabd0976994e6396ef
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 20 (p512 [
  0x78338f705324fa348908ec2d60a4c9267d1fa692fa5d7620b1d4844163aaa8970bd210e290bc4c99493f536664f62a2c7054f4f123682bb20a4167a94b2d06b7,
  0xa95360c8ecac12f0550562bb9e835bcc8aac666bf08fa57734dcf647d961634fe0b1d484b1c7d2612b4994e1f49147c14c920a7ea7a9f8829ecc147dcc2d8c64,
  0x998914ca12c927e26469bf5090b68f3485ac15093eac5760be57212c711d454a55e9e6414b5295628f65a0c4998660d96193054244bac57620dea20ca9a4abb8,
  0x1fcf10b12ee7a8ea8f270b18a8c34e91516c6f2bcdc475627747848a94990ae93a742dac50ecb14d4768e23ed64254d4a51d109338de25d2705256a789998bc4,
  0xf5eaeca3862c84dec306f61cf5e228ef347c4851f5ccc937b0c8fa4a3c5865a89764aeeaa5a452d1c5d94d3c98230d315cc7d3d496824866f2b2e669a2a84a4e,
  0x8e14535534760a4786493248a9cde69aa42f47e95c7b1e69d4b9f4d6bb0c137a3e58d4d53c79d1d8e5243267ea2ca54d2eb475d8cbb1ebb51e7a1477e92928f1,
  0x3f94aa64151da48f32e66f24e3e97c58a717cc71ec7f12e69ae484a2a2348f1ec5c8be50912970754bb4e0a2cac5c14d3aa8f32c6822f4c3062a12246992e9d7,
  0x52505453f5091415392ec15363e23c059bc78ca69220a414972d683151e216c9784aaa8acfd4d9e8fd23c9311f5554917e0a27f1d42433c7cb9c54766f282535,
  0x4751533c14f10ce5bb9a9ca393d4547f23cc335b4ca08849e25358e6721282aa6
         ]) (by decide +kernel))
        )
       )
       (br 91
        (br 142
         (chk 8 3 2 2 5 14 (p512 [
  0xcb2467a43054897758d9a3c50128a5aa8e17684d14b5a196751ef659d472fddc5d98e2ec8354d2e4151f636583c6c6bb45854e2a9fa0e5ed3f41ee6bb32d872d,
  0x244ae9b5f638c71f4934789fa357215262c24f513f2e4f644a630515263a659262c8b14e5daab3f4c4cb7889999654a2d2b29d7ec3143b1a9216c830967e9e24,
  0x8e18f0554c479fa418bd264fd64931484c782a4444a7e8ab35760932597631e42584c798c1424d8e5cb26562ec5899267ae42ee0a8f0c624576658dd17630e25,
  0xbb32c24a95c158e244a54e5e21e29328d725acf12ecf2177051ea57176f119267ae51641494cac335e2bb9f866aec5da0a51cfcbf771e220c97848679925b8fa,
  0x4fc9fa528f99a
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x4ba6d1cf790a7a9490922466a8eaaca48f4dcb98aa2cb199e8f9864095252572152f76396323e90b35762eeaa3c4f530cb96489088358b1cbb06e8ba3b2e6305,
  0xc38a94d256c342642bba285fa1c5f2e4b10c71dc84b1aaf1f1ec12ec612bb1e3d2223e90a64a766aecaa85f5da8c48506aad2c2fe5629e965db0c7b8194b9669,
  0x15a5499ab6cad5594937a0c5458d261b4838a92b52eee4256da6c84b5aaaa30cfbb9eea693d5e45accfb1a5343197551868f8aa2c58cc38499a107634a45f504,
  0x93f51c7d334c35dcb458460ac2a6c7d3784cf447972be88f2e65aa68b990c544de2ab69eaaaa7a95a4b41b182d94acf3354d141a6b0ca6a4c4990251d8e2b552,
  0xc9494d8fb2461aea33cc118365909975518266a5a659268fd1dea3347bd0c8fd2c65cdc6597650e9b4713f1e2cf4deca32cb0a3c938fc944947ab2d9e4994762,
  0xd61849a52619228719a9ea924855754ae447a05370cf29642c7959435349b98e8730c40cfd9231cbb1731547c4993752d1687a3863a1cbb9832129b1f2428fb0,
  0x47d2117a25c247aa9421cf592b2451a428a952bf2f65d8f5526963d4be1168ad2ccb43cb42447d5d8b58ec58a9aa
         ]) (by decide +kernel))
        )
        (br 142
         (br 82
          (chk 8 3 2 1 5 15 (p512 [
  0x5e3d522b65a23ccb3349d2250129a96a0a24aa482a02b5a2882a5ad32d57224e3bb0ccf265e28b0c712761b2c6599e8b828c322de213acb5a8971dcc71bd7ea3,
  0x494e15a4cb24f308f3ce126999705639ec33c9d1063d8df6717ca14b901414cf479872d131618bea78808bf291a661a642ea9ead95bc417d2730da630cb13246,
  0x7a648973354729c4b91e56997451e6568c34c996c70c25497e4bae60a34c69a749711ea906749986c71269ea7e4c95ab919e83afcac3b865a5c8f698d332c8f5,
  0x4bafcd347c424834bb3cc305d619
          ]) (by decide +kernel))
          (br 100
           (chk 8 3 2 1 4 13 (p512 [
  0xdd873f45ab434e566592b32c90a7296c1c415a65fcc53f618971ea82a9c9fa629d5c8f125225331b0b0c67a62b9458f11ea2365263aa4bd2e4789ea82a9d2299,
  0x3b2d83ae42574d414f627e6b0e32b1faa783996c320a4acf5a6891678d30f667aa4972849d306b565a2c0ed866384b20ec3186c7172cf958a1234691bd9630c1,
  0x314712d4348bd3db2c3f417dfa7b19d262f4bf65bd41c5769590914e713f60e19e78af4bf3d596910b52c5769585aa5d9616a931
           ]) (by decide +kernel))
           (br 94
            (chk 7 3 2 2 3 13 (p512 [
  0x8bc5864b5551a7730f7050cecf5d83730c5741d974705f4ba8e538a730d9a57c41d87292c331699053f449b357e415015156a24ca7126cf14e67a629fb0de32b,
  0x1e37353a0ec32d6aa979585312876311549e3e0a29a56c253920a61a4d2923e7ed665a4fc1bd4ec333de2bb12e30e0e4e6621ed0730cdecb09
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 16 (p512 [
  0x95891f4a49fc14fd147838f39f8fd4166257d053f51f31e2ac32722e4cd82ac463a7e31cf6f169915314f51ea8a95ab90bf7a9faf341424c81b0a3e63b0e5a99,
  0x9fd7d26c3828bb19695d64669ea2049382bcc838b5a0f61459e629d0795b0d7e4fc98a929493f4c5e2c33d4cf0f13f586679eabf5085d4f68a91ecd17ec319ab,
  0x536f22eccf4565230d2998871336928f14390a12524bb9f99e12b613f662b982ac43d4a75c98e16d5f0b73f4c416d5fa6a636114dafb1d864fccb31c9fa6222a,
  0xa9d7ec31fa54c8b618431dc518ee63b34f5102239a611cd3669eb4718e4b8c732e9e6f04a91329b5916c7b0c638d32fe9e948652ed2b2b5864fc9793a4c9ea4a,
  0x4d32b28a9a6958bba6b1ca6d9c1771547c1ebe107469fa4fc938294d789611fda6bb24e50a0a47b2e5a4c50724e3b883c9c371bc7751b2c24e0f2b20a455fa83,
  0xcd639593145529b5d545d93f53bc42ecf341d4ea96994f525534a53f18e5b18547dcc949053d4de2da66f114e7e87b4fde2d3508bda4c7722b6b0931de7ea6bc,
  0xfcac196cd3f51e4a58e1bc931ec8b32cb60a72b51ea69bcb9b993f32c22e9a9f9ec4997c8928e224cf29e9ac28cf2eca72ddcde24553f27e24cfd8aa9cb998f5,
  0xf6f108b32cb2ad51b2d1ea628122b554942f13a92c235052b41d87128d7f4305f48a0d76931461e22464e2faec789eacb41d1c2f94f32e8e51d25788cb24d075,
  0x196254f522d1a3d4
            ]) (by decide +kernel))
           )
          )
         )
         (br 100
          (chk 8 3 2 1 3 14 (p512 [
  0x6252d331d4b0bb809fa5260ac318620a9730d9709a68619214ae9b05212cf067a132d4bb2d4a0ba5493b2b58c3c4b94b9862ee4acb2ba90882c864a9ca66631f,
  0x7443986cb10e61996ad41e522cea298f0949c8494d49d8e7aaa7050a931e132914d4fde63c49d90a0ec399c9441465cb410ea9c1597094b94e7a92b256f54252,
  0xa3a63370cb569fa5241dab59e24cb12daad33d4a98ae60a2d50513782b0c2256582ae65b2112d52e127e865c260a18652a7465ad44eaec95976c78089b98a8d2,
  0xb52f4c579aec828a51767bd365a53e721ee94c1662cb17261850a62c7133a6b0c3e9327ea441758e224c54a532658c74252756a94
          ]) (by decide +kernel))
          (br 94
           (chk 8 4 2 2 5 15 (p512 [
  0x5d3d2d4bbbc6c3632aa1772967ac22b58b4cc50d862b451558a9ea95982c2d0467986698d3339635d8d330ca32ed2331828b1b34a0a0292b2c4bb1661cade71f,
  0x50bb4565a5f86988f61cacbb2ff2710ebfa8e264a3196a399e699768f2e6624acad50d55a2c560b2910e628cb2e4c39692b196499868714669986f525a5697b5,
  0x47aee4ea28bb50d3d1ec2b4bb84913452c652a12176676194506588e7aa1c2434d0648cc50e8f13d6999a2b6823349198ae45c90249a8e32e6220e83378a9e30,
  0x50cb42d602989614f5374045094f49d6a5d9a7590bf4e94f6584c94fd27a3dca9cf51e4f66e998ad23d5305b
           ]) (by decide +kernel))
           (br 88
            (chk 9 5 3 3 4 17 (p512 [
  0x2c9d405eb2119e5dc5652bf17e142f53f68ea096d948bf0a3a5ca462cf64a8f9150a56598e49bcc18f214a4cb8aa9b2b1e65188722ca365d1c4554d95afe0b37,
  0xc64f62aa52429f91f4c55d4f62a52ae60b41083839a6a0852bd4fd34d4190884cacbb1e63f4f349ae45d9e681828f51863d4c5109768090593c24a197667a925,
  0x79d8ccba5212e5628e3f47828fd4946190e262a725d8e29c90a957247d030569d2c484cb7a9fa698971e6296cd2d53d55e631f262a7ac661c548f8c72b52595a,
  0xe52a4a044841dab5a665946a510a4b816526d325d33315cc143358e484a54264a15d92973092045a48fa2a81be841a1c32e2b4f30d4b2b13149521be94a4255a,
  0x50223f4554c5d8dc678978fa4a2946f310bb2b4dec319e6190933d962a4f6871255d8d645c9d1e28c8fa7ed30ad3f6429f90928b218aa4c516d2c0a4e4ad3d47,
  0x865b34fd8aa3f4710e619ea264f34952612c87a389729c6b1bccb52cad8e256c732cbb12598953a6a7b27084d8d33258cb43c7cfd0c74a612b088b2ed467ec5,
  0x92cf5453f55f47c30ccd33ccb95879a5669d1527568a334ccba392730d76146c310693292ad3cc65a9432cbb9
            ]) (by decide +kernel))
            (br 82
             (chk 8 3 2 1 4 14 (p512 [
  0xec95e611e49c14f31e7471154797f3719e5fc1c67a0a22b0549b1c414c667925454d6414f6a7619291961f4a9618c1678cf32d2f050d324e0ab514f413c63f2b,
  0x5aa75e6568b580c244159f1565a2c7a97e65878a52c12b49497e5a952cb82854996f55142a4c782a8ecf40482b34549a65aa0a4fd4b17e65c050566894b1dea9,
  0x4a29c9722a2e9127bb0e0a186f358c69a9c69c1c8390e19ef1285866988293a94b3d2e1e2cf53c84554ad51ca734e0b15a58f307761a023d50533d2f2108325c,
  0xb1d054a64af30a356881419093d50120aad9492134c2b2f541482a0e429732e67a3c4bc7de60cf82a8d86cb05d2b6aabd99634d0714f214044ba3e80b2de67b2,
  0x16328e112a3a8cf794ac6cf21c63a0a5a9724e9331217a
             ]) (by decide +kernel))
             (chk 9 5 3 2 5 17 (p512 [
  0xaa4c7a9e2cf1ea4dc49d5c90a52c182bce3e9912949cad33642404f58f8c77e92b47cfd22a4558eb191f4788ab1c5da56b1ae4ba0d7152571f49c14f14058741,
  0x47ab494a8447b1c23cd6338f65fa9c7e95a8729b3795a4d87051ea7985c97e29cf767bd41774760a624c5870519f4d9093111e9ba4294a4ccf8a9315244de627,
  0x31ec64552747efe28a63a93294f51f958ad19c7d2ed1e296afb3c98c7c31e4a98a4f7f10e45b4665d8c8f9e263cad15185849318aa3cbb6b0c75d91f45563358,
  0x48d4f63e94a2ab9989472d6a3aeccb28617e41aed2666e8f219386292956bc53731c7bc849b976304fd63c5494c7c538456129897576a59968f0c12b48e65887,
  0xa425168105aab4f53ce5693438932c64cd426292b31e2a24e430922a4f434c86d6beae4b9d1e9e2fe95dad475f490a4b4d18a8fa9f3d29a4ad4b8fa42f51fa22,
  0x49eb4711628dea5fbb82e8a12b491408f32b4914985dd1ccb1bc244f44b9271f8490925cad90ae6c62fca322cb9146658cb11665cae963d5074714612ecb8fa2,
  0xd334ad20496a6ea1102bf26e29e428fbd454c045c97e24ea74b4bf6295a17f2547cb923ec51ea2ed7f152b502cf15218e3b9ec496128f856c24f5b5a045251f8,
  0x8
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
     (br 147
      (chk 9 3 2 1 5 20 (p512 [
  0xe6138b1a68492d25b09a18cfa58cd7aca52e0f5336670719a7acc482a3b010a7a97074c4c182a644a4f5a38932750710f4b9994b8096311d8093b334ba958ecb,
  0x792ec94a66a1828bd64844a3c9ebfd6b093f8932d482c24d3050cb61269a74096b5274a933457849a68f12182a5a9e94b69d145a8b54b60252d3323280905b2a,
  0x2e4ff47ad61228e4156941e66932664ea7da621250a7c5f2626796c82b4c3fd292d9a64c4cf2127782a028f5d89f24c47aa47f91e831e483ad494a66a1252304,
  0x8cf274c1909fa5345d99e80bf52d8cb1e9653ccf31c4b96a2536112ec0a4f1e22f092932164905a3aee878b252a2a8e4988f5a893508c119e49c151932465d33,
  0x94515a969fa8519a7eaf43fcc9b2ac21acff515614bcccb0aca2c30937d1c8ba1264ca45aa0a2ed729496156905465457eb3c27ccf849fa524bd5852935b5c80,
  0xf29e1fccf969eb4b10549a02ac91934d5958921679092e592bb94887266466968b34cb1a962af3352cd6b9aec9fa673d7fe6cc392e2c2aa88c46505318d7575d,
  0x7c3360e7eb1e9f4b1fa28e6093f2ddcc58e3a978291741c97a093d4a5472c71d4965a17b73594f51fe494fd5d98ec928a639feb525283cb6974328252d7b998c,
  0x33e5b29cb9251214bb342ed9ac728a4b9461febd14d76bd98f3329a1936584a66cf838c927c1ae52d71facf28ab9a52bb2c28ba32b9069d14b94f96328b735d8,
  0xaee677b2128c98e203053f95d3f54e4a4fd6787eb3cb6494629fe94c2451dfe94c65761332669d1f269ad267b14d7929722f66309203172ca34d4d7a88ba32a3,
  0x59492a3373282c19099ea8f6128e9ebfca0a4a4b94160c84cf6c251dfe4b463a5c51dfe4bac29edcd7641467e1c6798e97141a4ac6a3
      ]) (by decide +kernel))
      (br 165
       (chk 9 5 3 3 5 17 (p512 [
  0x368650d770990a33291764248329cb094f424d6a314f30e92658cb5cac2bb8088716ad730c28d866b96c43b2c2daee662e50769832d4996b35250c384bd65317,
  0x3e6e4047eb5c1ae4bc24c331d9f3796c64699925887f4cc47b4cbb50937658bb32c56d2e60996c734c31eeec59a6f5182aaa8667d14539a67a882ac4a5668a6b,
  0x599c9480a622ecb12f4a497afd131828854c4a135dfac7c58a75e509107478bd538909fb0558a03477f965414c732cbd17aa3c045e9fa2858e12ca6c05654bb,
  0x30cd71fa7b2121870962b4c9f85dcfd6a28c7a9969d90d847c9ea0d32d6b28f4c4f584d1454b1e8e30eafc24668bf2d48735ca9336129d043a3d4384d14c7243,
  0x383d25fe2d47a99f49105aaac3076390731e865547fd24a49ae64c2482c1c84a0e6bd0d73331763d58e7e9059b85a8d729b834ec243fa0a5fcdca6d1483b1e02,
  0xb848f51eab2c14fd63b3c26a828cf50cdd612e54632da633c5899e8326405b2d8e212cd32a83a13314b5774719a849925a90729cd70bf7aa035558434d87828d,
  0xf8b92754630cbf3fb345f986fd316a19594d499bc8cb162b50fec5e1e0ac711a2b60a7ea9c30c9982962ac8fd33612bb1921975b1615192bb2a741252eb920eb,
  0x1963aad44153e5
       ]) (by decide +kernel))
       (br 150
        (chk 9 4 2 1 5 17 (p512 [
  0x35d90ead9ae31cadc2463b0cd72ee427e861b1c31d254dd3d84a3e82b2cfd1fa23ab697a8fde569a2899c851fb0aeec64a431d265f9872106f61aeebb4967f43,
  0x3f1d07cc1e4a8f9056691f8ecce8a10755c97bdb4c41d4262cfc619018488ba6d1d66cce522c62d92128525415930923acd1429287b224de99b0d8ebb18e494c,
  0xd2519ae8b54667232482a3aa12d4a54b9aeb642466a4a1f55527643012ae53e672910e891215299a9965b1c25d17849632928ba4b094790745d1f1932116567a,
  0xd864a8e90129280949335014263b29adcfc49b0667a8e41d099987cc74cd1ae335193e5464bd5c4859a7ccfc4b97e8c9f3331ea46482c746199ea1549f21427c,
  0xe8a45c4757e8bccc8eab64ea3ed31964ccd34ec86c363080a0b29998d72fd632b69ea9257e8a41e5333848bb9af5b0f999a7447c7da64cdfa9729234c9b10799,
  0x94643161337275a757066d7e120a184b34d34e8d31975f2b347a28c52755d0a55f98655e2e2fe3acd20262a0ac194ccc909a6658d323e8f1053e5a6cd11f69b2,
  0xa323cbf20a9b28e83b2c3160e6ba0a8fd844e8a9205390c58ea2e6bb349bad61251d092128115cf
        ]) (by decide +kernel))
        (br 159
         (chk 8 3 2 2 5 17 (p512 [
  0xcd8f5f8ed6cb995f17f3350ca6a86b1c760a4943feb67d2664ce9228b49aba142935bb28b933603551575260b311331abb2ae6a3b1cadca60aa1177a4d0e42bb,
  0x6582e8d09839014250551cc9ac2cf9a8595635b52982ac5353f68214a5899a971aeff4a4849fabd96acd97ec724299b4c4858e83949293212d5ff5527a678c34,
  0x82a0e57652c7242d39281ae66d5e52809290e297574cd84c15553f63b2b1471a6638cdb0a1233547aaa8698e8ca4a873315f638c794b3e0a34c468d32fcf7051,
  0xaf9fa414c333cd7908f58e8909ff051ae9ec75373308b34e0a8486b97ea18d734d932a5630518e58c265208730d8e60a8f05678cf808cd35ccf05856267d1d01,
  0x3250720267c8480a7a69c7423b4582a02b0a6c
         ]) (by decide +kernel))
         (br 156
          (chk 7 4 2 1 4 14 (p512 [
  0x556d377e8a0ccd011a69bbf642a31455253d404ff7e93356c99b26122fab1bf425da6b193d84a02ff8caec6190959cd3285634ae326299a197374cc99c663ac7,
  0x8e3afd0b10f71d4ae7a629598ba530930e51d2984c1c9b8abc5d639ea8e94be42ab0769917325417e8abc5e123f4849af8b8cccc55d5fada668b9358c9332134,
  0x4f52e9893d8b9195
          ]) (by decide +kernel))
          (br 93
           (chk 8 5 3 3 6 14 (p512 [
  0x3c94605577f9592aeff7ea4b4905a6b6bdac6ff82d049490742519c59974799c8432e8a28b0982aaa2bec923e61c1642a090961d5f10965a3e3717f4f30e6743,
  0x6982d06ae3fc64b2d650ff36abf1f0895c91fb0b3c4b8ee30cc980a12594c767d144c460a0e5fbfcc7828c78cd1c41e0b41b1865ab35519a9ac1c7fac31f1fe6,
  0x33928cb196d35262e2cf4d4f4b38fd53f165258f3327b5d20eaea66c5d1e33091318f92651dfa8e8a4a8e63c151d4c4225312634782a3b791fb170c123e9731d,
  0x929ff452b6a2a02ac9018e8a4d3d474f51d8cccc9997e64935514aa9f28cd5c69d2573172b69996729d4982863d7cd32e7471077fa8a949961964da84c55f8b7,
  0xff59460a9e53e62311feb529ad59a71d1494ba3241501465731f2025f4ff8c8ff8fd8c4063e
           ]) (by decide +kernel))
           (br 81
            (chk 8 3 2 1 4 13 (p512 [
  0x247aa864223af57eb1cd75b22e41541274515a645c6b5fae6669b93713334d7a525431d1a72519e698852f5731984869112a514e80a6469ac4466127ea76429b,
  0x34d426197b378e898b0ca18cc26ae29280bd51d1a64b97f092cefd99817cb1bea52b92745c9824855f5a5a68cc2435cf999bf4465052c3498ea52474188ba449,
  0x2c4cf47612908d331c69d1c7773105243493f4f541ccc8c94d505479085cb4cc71ae66c0433c6d82a6e3153d1ae
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 17 (p512 [
  0x3d298ec66ae17f1d0fa24d4acb20a8c9ea94a5ca6a3acd23a82abe3d51d699862fc89474a733442692970f54b91269a1cc33d84b92c264b182a328765c8666c7,
  0xcf849fa34d315347fa9261d54485013f5ae61cdeb63f484d6d45484aab2ec71d14d526026ba6267861b3c97848c31824bc0461b3dfa9a854a569332c619267eb,
  0x29a9aa8e4cc151911f0980b2ec6414b18add25254648cd1eba51d2966c26f62933757ccb3345a4c194a022953116a9729cc3adac62035b6593567c14c59ae186,
  0x2751d202317050fb075c87ab4cc194b34335624b8a1c84a1ca4b3d160a20a9734ebe8cc2597332429298a1eab2c25079494134d1d0a18c94733cd390d94c320a,
  0x2d30977f93a61a3a41c4ea6d9a12e94c161225cc37e9feb633cd78be679196bef68b2327fa1247519233096799a9711d21cf6324ff2330933536504fd3faff16,
  0x718f466128ed3cb3a32a09aeafc7d36282b50ff3d8b517a64bf44eb3536bf07eb0536cf292a0909556324663e4f63a42490a3f57163077f88ec26c21eaa4c865,
  0xa7a8b98fc8482a8f4f95d1451c62a82f512ecf2928ca3a7ab5ca6424f520e3bb0c90b5d064951924a5ca8b5f1fa564fd9e9459288cc2505a4d9c1432582a334,
  0x879ba4a8b94741d372bb091121497fc150929d1a2129720a7aafc84a9d72b488fc151dbdd6e432923a9088f903054253647d096593751c5263e8ea2efd065ca6,
  0x5727aa9e7a58c3f6b695c64a7a3c241eeba6687fc254221d972113712f191ff49ada56162ff2753709f19ad719260a5eb60ffa4a8297262a75cc151790c7c295,
  0x13751ca74751711e9b97b3fc5c9fe8ba3225c4bc7525b1937496bab109721
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 153
      (br 127
       (br 77
        (chk 8 3 2 1 5 14 (p512 [
  0xb1e2baa0a4cc7d76b705eb0e02a48aaa12d3928c71429293ad362c34d86bb30e596a7458fb04788a6c851d23a2c6aa99494c16990524d76414aac951d3d542bf,
  0x5b5d98e79105639aed34cc7c568d7b4a0a8faaa32464bc4789936929b055d88aa3af14151f555872529655d652ca41484c057a50c745545935d072512e92c854,
  0x554147cc0480a4ca15dc747e9ea4154f2927a993016181b4a725e0b495dc8425d7a55d6229cd71631525d7635ca7618977c90520aa68975eb4c6992ebb3e55a0,
  0xf52023c4a12d6aeb2ab40af575d9426998e991ae4ba9e2f4f515a35eb73d619
        ]) (by decide +kernel))
        (chk 9 4 2 2 6 18 (p512 [
  0xf4b1fa2f6932a501668fd1e3074e858a9b214a51527b1d162414b13dab68edac9093e20b2553e8f7b083d562a84d2da6415092844260e928fd416aea4ac576bf,
  0x1321202a4c9d8641432643492d293882c8692aba8449ca7a4f0754e2a94a92bd5d8f9534a2d4c5e96e632e429cfe5b98e1134d64b0c29b8735f02a291563b4e3,
  0x55d0561cce61d573054d4bb4c78a021ac3c9838b5ca7b418faec828f58a89c8d722dea3dc547a9ae9c993214b9214f9010c7a1a025ebc4d32025247ac060a406,
  0xda4a6ac6a3a025fcf9596c25854f4f66a26b018ebc441d1d699011f5e2c924e80a6a788c1848adc25019ea93055e853c14ad856d22bdadcb1828f14154d64a5c,
  0x26498b3174d41e0b25a489aac2f115b78c548aa5290a854921463b2e5889720294c5525429295255b25d4305ab8b0c551d4a52724a24a4b93e8f304ad5352984,
  0xf1fc539a67b41b0c53529325a660d0541882992b4e14b0aa4a7ca64a1622c5295fda75b153c5c954f24f3d4988493f51c6393e849629734e0b2108f6987cbc61,
  0x3a84a3f5b51d6b3da7c3f4cd3251620ebf9975fed68b13225267459151173d5251f478f624c8f3f8934744c93c7f639154fd6da61a68f3f50711c9f2dcc71a62,
  0x5755c634591d3ddac4f62a8fa3a82af483925b2a92214c123a0fa3b3a862a65267b20ea493a5256264a2eb60a13d47e8b55ed6c70a627b15265052c6b614ed62,
  0x2c4c935d1d0c11884146293458d621cab9ec8b6488e90a8f917052932958d6c82a72274
        ]) (by decide +kernel))
       )
       (br 101
        (br 139
         (chk 8 3 2 2 4 13 (p512 [
  0xa96f4532294c762a325059088cc24b12fc9d3244e612cf17a25d9a60a2a9f93aec4649ec164e2f441992f922a9387caf4c99c909bfd4d0e3244ba4f452753ed3,
  0x1533526972ce66a8e4eb508f829157c9194a5055e8a305ea0c6190ea352c56aa05f6793aa32028a9ee83568cd454f99cb044d57a9c9058e8535b9264f9394049,
  0x55187c9875350c5c93aa9d6c568c94e94633553619375fbf8cd9cbdc3dd9a20c529094093a2a70941a5c4195aa34389724c7ba75532e447a8d3616c4389d2e5,
  0x2fd27126a9a530923aaacb48ca5a9d1125fa52475559696217ebd11a9f4ea8c4f6324a49754864a5d3a243
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 23 (p512 [
  0xd0f1425f24f884ab6f131d365fd5343892ab70549d7c82a734b5b8569465d860cf545b18f12e44b96f7f4e5f30904b20a5d9529b4bc759e18254bdcb7475871f,
  0x875852eaf827d4687b19159c92d15a874e527097c8bd12cb390920b15c3a7c7ce2c7b26c4db1e3a45496c244568a58e12515095cc14a6919126abaf54db19371,
  0x5b6484e9471508f829e2cd61892a524ba43053d59e27aa527cc311e5ca0acf8cc746390e31c84d6ef609721e134d648d3021c252f6362d455e893204c73c5590,
  0x6bb2714f83d14939eb09948bf2ec831ee7b1a641a1c24e4e84c545285cd3d452960eb763c1433de25d9ea25a47b36328abe451a4a4853e27d095e892c2425e0b,
  0x424d72a996362d5384833c69d1ea7555053d8c8a322d865a541a2c9d1e48490ae4cd1a6334b130ed3070835560e92bd469986177155e8c13dcd3568a7a0cbb32,
  0x2f4f8a89354e4f67127808646027d59e9ea4e2ca3afa324bd33cb5e2d4593d0ca3866d0d0190d5466a2ab731666c65724f4335e254e132524e5cc65022a76349,
  0x916a52d35619923d5362b49b8a99a1924f935326ff2784883c047ab3cc91ef099284859b074256e455212ec9eab7633254729e46c044f4bb4064e6b1ea66afa1,
  0x1e321093afe0f152ab2520f1
         ]) (by decide +kernel))
        )
        (br 91
         (chk 8 5 2 2 5 15 (p512 [
  0x4e3e48930536671154d99a9784bc44762a1e31d19a978084099c8f0f123d369784d84b199a6187ea02978e8c5a5d4b82d143586622a84a5d4b4d94b61b1e3ebb,
  0xcdaa7092b6c335e7b2d1828491d41d09968a5a12f14659b298b89758d1d23b1509b4ba97091173e5154d92661a3c8e8d755ca9a02828f94159a97b191758d821,
  0x7ebe59a6190919aa28678ea6c5ab5c3370649e3c84846612609e2fda9ac2414cd30e8b492c6aca9623b8ba9915b0d5c8498622484986aa98a6ba3462b06928c8,
  0x334a7ad6add7ca29070752ca590556eae56e5a2fd7b52c1f51c5c96c746091dad9193dcc9416971f1f2514
         ]) (by decide +kernel))
         (br 142
          (chk 8 4 2 1 5 14 (p512 [
  0xfa331dc64a5d05678990ceabd7d3e9b0be5194e2c4b61269ab3cb14bb5c4d89726cd75e90556cc958b4d76326c7a8680a329cd6c536aea1e2cadac2c3dad871f,
  0x3cd717e2f78757c895d9051fca34db0c8a9768cb4d7a1fc7ea6dea96c5c5e97d416b659c3f0c916c48ab65f498bdbe54d56d3e50cb956d9f6320a0ce5b498639,
  0x424648f35c90e647ed8cd30fd8ca86ae33d054a433e3282a8a94ac5355857abb13627441a3cc55d939509a62c2913348ca7a51a6caaab69e89366d5c82a3278e,
  0x27b0520a3e505ad85fbc5454fa2c8287f34cfd5f85fd6d7b61c61e0a7ea8516c309ec252182867c24b18ca2a4252520a7ec65
          ]) (by decide +kernel))
          (br 139
           (chk 9 6 4 3 5 18 (p512 [
  0x120315159699769925c3592231a8cc15f9532b72d3c5391451927ccb6fe9ccf42b4971f26b19296d711ea597eb91461e2fd454f5416961fd7e1fd06c33dd9e9b,
  0x2ebb0adc26be6989912b59a98bb57d1e52b0d4614b78c049f3dc2da8cc97a8a9a3e430ce1dd2c4a4cf6b12a2b66713d8626562bb1a63d48929450c5586a36b87,
  0x266be8f1dc3e52e631f29f5d95919a515092962a7bab4b1bf58628a14e2353a5ce2e6a408bb47b0cf91ee205a620ab1b0d769f0fe4a4b92123f6992ea5609391,
  0x9a6bd06797a678fc544189329da633d6b3d296ad97a67cd4a589abf58605a934d57a1fa7ca0c8f27cb5aebb1624e9e21097cb25152457229c9f569594c8fd56c,
  0x366d6badd5e4e2c32763d570932d69733e1266c7c8cb0c5e99a9397f5bb18b3e1c9ea337b56c2b707acd5434ec25ca82a28a2c24cd30e3e8cd8e5a106cf5045a,
  0x55e93546559324d38f844c06ae27cc3186a2a7a9ab3464986c52eab3b3c54d864eac2275355852226b4b505193269250d67c791594af42ceb945494982cdc589,
  0xbe50a0aa314af726afd35d2ca4a5ad18c38f85fb0c3e83876d310559c62a0f0e33d05a5860c06b6698d3464c790963f16ada4c42469ce5fa9ed6456d5f78ac33,
  0x189124893ea31597ba127ed7c26a82c04816099e6489d4a435d134354d461f5432aabf4b505324fe17a9d139848
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 15 (p512 [
  0x355359cc766aeec659c80aaaa6d046197b5da970912eaad268a2f480878e1ec69f0cf57e2a80b5c4891a13a5ebc4b5b5ab26496323d8b4f8f61fa9749c25f31f,
  0x8f051922e4c78c90948484a848ca7b57232bd5160a55cf942652cf93aec17290c04c96194d21c6493e33d76438a516d6b57d877f848c32b65ad5361a6c63ace5,
  0x4b2e4bf25305678ada82d30bda998e94c6466a125ca828ca7ca992954d25589296492515549ca5422cf5323329aba8a27cc310949ca4aaa7b455e892a4c61d5d,
  0xd7a34c94a02a9d2cc958c80a2eaf272f6b58bfd7d42c596b06b3d6b658d16d383a9610693324a5ab680d5e4ec782b0c619555968a4b45e91ecd2e5f2187093e5,
  0xd8b56e0e4264e404b18a32b76390bc5535142c75f34cc990ae4a29ee1ec8b26a8f1eaa769822de269bd5455fc1cb18ad51529325162aa8b52cc95096526a52d2,
  0xc6494b416b69e882d6d263c54b297270f649ad62954f07928b50f6a4c1441d72c9093669fab124e52d2e41536bd8c88f0f145c9d194f94b296bd8abe40bf45a0,
  0x9b1290ed164dab4ad9073d90e8520e41e329295b52e4ec916347a4a24c6b8394b939794daf4336329094b93a7
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 161
       (br 101
        (br 147
         (chk 8 3 2 2 4 15 (p512 [
  0x12ee8a45d22474bb24541496424450545d090ea415e22446584a4d6ac91864f86d2248a913af3f98e2d547304c7b985b58ca2909589928b5f931149bbd6e96ff,
  0xb184bc63ac3080a228316c44a050908b669ef2905b5d98651ae60a63cbb444b0ad4bf31cae93263dacc3a585cd85294843dec294c5c82c4682b11095d952788f,
  0x298a905485e224c9128e2d4bd56602f18eb3c4165278849bc49f23d11b185498266c5478ca6aaa384a4f1b988b41a9690c160220a80c555b0cf2d666c16c256d,
  0x556228bca442526bb0a38284eaa6894256a78c043349151482ad496bc5271d0b98285dc465a9f19d5344f2f60a9295d96882aa49917e8289949ae4b2a7420e0b,
  0x78973052131124a3a9228bbdc56aaa84947
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0x304351a12c133447905047a1e8af541986f724a668cd27c46bb8b89f11e4458e4f8fe87202c311525e8a84ac6514789224fd8e6e63a8e3f4b16a809e2b1a12ff,
  0x9ba1d260aecdd0f0951bdc10f097cb1c28ab93260ac38fd8c1f315444c66189bb0d5a187494b5154260223c9d152c3649631eeb187cc70b722a8f7b98cc3958a,
  0x51e282d74b2cd64a30c870b73d43eb91eb370b9829eb11908b70dc848f11e2424cdb98b9b2c552582992a0bdcc7958324cf2dc96970b7439053e4af91e12315,
  0xa8e0a6497330f8b459053c450a8c8b0a382c0445b26fe19311a3b0c989ea9e9054d537a29472b4262f15860b8520a7893b352629aad25195d56923378a9093c5,
  0x43e99a5c99e334b933f0f2d5d9254151122281202a097695a0b9f21d3c67e02a3b164243c5414b5ea84c0490d1d0e3d4809ea5caf440972a0ac69ea303c70e92,
  0xaa8235adc648cd2d56eb141880b1c213157c8c91eb012b62234e6782c37a5e0a9345a1c5a90116a669e2835b86625c370f6c71261f288a4f0f8b458b9212f132,
  0x970c9479725b10618cbb47e7c3c5054789d8083a9eab51423
         ]) (by decide +kernel))
        )
        (chk 8 4 2 2 4 15 (p512 [
  0xf6d27ed2cb0a96849fb630c352d732129222a9767bc46796e7ba96b56b8a7484f120a5b993091e2b2a2b0707b2e4cf829e24543d09944572973c52661b5e7ebb,
  0xe59e5b8fd22a7ec14c750444bc478a0a6f0671fd12319154f9116388f5b88f262c9142f1418b719cdf4b6185c9871122e61af4b2a2261c6e61d8cf7a78b9da42,
  0x2dc4396e931fccf296d70ff475e264a044fd077ea124a56352de2c71115c88fa
        ]) (by decide +kernel))
       )
       (br 149
        (br 159
         (chk 9 5 3 2 5 19 (p512 [
  0x15f87ab15254644c572bfc548a9e2bd4f49e88abd652455211eaa95658e486c3110b9514a2a9eca2e9e2136f12c5296b813290d952650a231520ab163c75a6c3,
  0x6cfaf929454bd177948b78ad945b99245a2415b29829298cbfc31e0acf0a1555523e87eb1cb7bd88b448c70fc7d64a331122359a588ea92f12e49d33c83a051,
  0x31224f129ab1c543291ec522b3d2c642417d26d75d914bd17278929638f14650222ac73c43c5054698a8aaed63509637a8f15ec745698231c8b8482b58e60c15,
  0xd78cb99c33bc4c919278826b1b1c8b3f8ff152f122ac12b2812da8a8ba143297f8d5af65ec8b22543878eb1c8c8abb0e6731cad11550ade0a2b4b78eaecde2ca,
  0xde2888f12452184878a3ccf0fa81459fa21220b094554533aec4b58d8e11d78aec788889f5028bc3823d3d788c7909118aaec3e992849e2445028b13d5d98f63,
  0x8a531941d11176415114d8fd6b9074bc557a4645c9021ae7eb1d62933d44551ebd25223d9b12e2a7ea0ef9098ac449af62a18f7d7ec450ed3252909055dc9b33,
  0x7d777a8f13f5363e482cc572192850bf550a18ea629b1ee539f2cd588b19ef054444dac47ba0e889118abe54a0b126642ae99b05090ab5631517262bf5ae3c47,
  0xcd22a669313c51d64ae4be2c658c14c5aaa4b863a13054656f21232f17f9212b4b718e1948f31d632dd7c5697a888ff31ec6970f74babe9cc644cbc5ae931321,
  0x17d6e4599e0391523cc727aff33ed7630f211ea398f15484ce58c7d809f246492b1e1208f8499b737b9213e5112631520a8cc256e454989e29b3dc3c4f782a2a,
  0x3f08e99a7d9498eb70b78e8de5f03d2260a8c8a1789053c58e16a8c9f59aff067
         ]) (by decide +kernel))
         (br 99
          (chk 9 4 2 2 5 18 (p512 [
  0x3424f74556e4651f2dc8fc85393c5fe20b154e563486221ec928f63792c8aa1cb1bfc5dac6a3a2a4252158e22405fe41d151edeeb74188b4941d54a84a1da6cb,
  0x8447511a38678f89b7bbf48889318664a3357909ef012ca514c351e0a58e33090bfa22c38296b15119b1a2a7baaa44697535baec478b19525954d01a79014396,
  0x71871518630e96b1c862230d1110961ab42560a78856c14f14d911a7c54829e258e132510561915232c33c6f615b0915b21b1c759e5146789330d11458f27bc,
  0xd6a7bac43d9264555b4c586425153dd63538289b0c94e952c32f62628ab0cd7aba9290ac441d1582a323f5922432945562a119261c7e3a42461a8e849929ccc5,
  0xd594c122b1d3a91150b4e3ec3296628c3a2a6a2530792861a64ad8f87b24c98a8a50a125ec18a2d09948a98094b8fb0c8aa123fcd74550918630dae1bb2883a4,
  0xed554dc45d5e2aa10f15762a2dcd390bd449ab6a69573d59f6326e67a33118e9113d4cd455052427e95f183654260a484c156e33630764322a548fa535151985,
  0x2a678679ac795a50726ea59531550c842355d7a9fa80ce62226469bf48b2dc45509c38fdbdd74849fa6488f699e34508b34eae5bc846795b41ca92de12789fa5,
  0x498da4a4f1928fa1f55acf1454869a23d9a1f5257ac060a11994a034b425251e28cd8dfe4149baa4fd40420dfa2ab4752ca9698d39b8a956c5415b059495535e,
  0x4865220afd4463e295077b8a54a4b110994a631143b245ede2a5a32424a7ad283983214642de96458d320ccd0cf574252622c4d51684ac4a5a9d431526a29552,
  0x29593132b1a2c83c9424dfa35d328710a11f09
          ]) (by decide +kernel))
          (br 93
           (br 144
            (chk 8 4 2 2 4 13 (p512 [
  0x1ac70584897305fa1fe679929314e455a6c35cc44bb9ae45507445862753e29accc143c7165b99245542c3196d3446ae6255d11565942b2d153153c80adec71d,
  0xc4cd1ee9b3fc58b5c678d78f8a6a8b5741d26c35cc142127f8f756d0749dcc5c8b93c515a5b0e0a4159f290a90ad6ba0e5f9924bae45899329498c34fb4c51c6,
  0x2c43050961907306c6fd4944051f6191f16e83a4c83b184999f635cc58ebe45542c3789074
            ]) (by decide +kernel))
            (br 97
             (chk 8 3 2 1 4 16 (p512 [
  0xba2f15aba0e099bec144f879a68fa67892454ea66a531720294c649abfc4c95b1d5e90955c3f6975b2962a5098aa4b053fd4722a2659f1d10966a0aabca542f1,
  0x8e7f9725363ec12f6a7cc5fa26aa6ae5298ac6453a1283b2488aa62f93145632649178393545483bf4649fc64d16123f51580ce48b8a29fb1735c7ec64569056,
  0x4114fa994ea2cc5fa45cd70bc538a2c5d1d4095f475736318230489228fd22c5f8f1827102fb19fb3184905425112caa4a22a783b4c49505a5ac623a82d954f2,
  0x54c98c7ca2cf4988453ca224d53d4451e2e653151493f47f35c509062fbc8932be41c5c7fadec70927a8f8418de938ad34948fea2a2e2a68ec45
             ]) (by decide +kernel))
             (br 169
              (chk 8 3 2 2 5 17 (p512 [
  0xfae4bef727219e63d6b093c6c6ab96308f276ae7ba4d177ea96d7262a39574048f51e32648cd18cff2028b9ae24d1e52dff638485f26d194a62a53c8c97deeb7,
  0x3c8289333c9b8aa5eae2aed5c5412e53cfc7c80a3f110bd1ae3e41a023191f678de2e3246497b171e2ff53d8c18d3e678a7a7b166689710624ec7050b133d264,
  0x3254f4b28b579c888af4f90ce479113244eadc5c8a95c31a5dfa9b0c13e441a9e8e4bbfc4b93f4f23a889053e62a126cb7889b11e5b62ab113d22ab15160a9f3,
  0x3392e25cc6b906782b344bd2c4993e2d2b127d721e4d33e63a33da5988b54c46595b450cd8b99e7cd2de21154fde53122a3186729cc94f91767d2e1245c4562e,
  0x25c
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 16 (p512 [
  0x7d147ea02ff1363351d455091368fa29ae20c8cc25fe935b91d3c435cb7829097ba3c84909475e35f1ae9722e83afc788f120a78a840fcc5363c48f8ea0d9f63,
  0xad32c8f828cb7c866a3a415f2932f8f93dd014769f451266ba0e7ebfd6212223b454e4be15d36930ae4b9073dcbe4069f6b12e838deff6496b22a5091d659834,
  0x4f54d4563af12129ca7a7e91929f0949bfcbca4a29a938f89345e2a3e498ad3059ed157a1198aa125753d4260a932625c9054059a6b882a4d1720ab97bd847e8,
  0x9622c60a12af922acf264fdb998b53d2e936bbdc32d9a848f7456d62851f32d113fc7bc1d2620a84a4c49c5c69a7480a7a9aa0a45c8324e123148bc5482cf662,
  0x11547d26698b99a769829155653134d720cd7ca7c5c9f24551f505191318aa122f4b11bccf0545d1e5b99e9310516ea3c26e669a0d3611517b174b99e93a788c,
  0xf5154463a8316f4bc585e9734515d6b1a6678b722a78a4cd38e8932dd9b5716f4b4d831d1d293c5fe12e464fd3c6ae936bdcc4a525466128a9254559a3fde383,
  0x5c8aa1297a789755c84ac5ae930f133a2e23cf128ec3c56d616b7893a4bbe517a796b122a7a5cbe9f1150938ea5cb7aba964551f10705668339e24bae482b343,
  0x15735c6b98c0ba0e1faab99cc90ae8b8fdab9fc2bafd364
              ]) (by decide +kernel))
             )
            )
           )
           (br 97
            (chk 8 6 3 3 4 15 (p512 [
  0x4c5652304fd15535e524a68eb9909372a67e973152ae7ecf47aa7a60a0f299cc448295a48a8a989053358229c53b05fa54c84a0a8ed162a29c5f1fc9b276431f,
  0xb159ec5c3f62a6288ada4fd359363f53a5a4a5aca4fbf5021815651f09b08fd14bbdaab1551d7227aa4949496d2abc266e4156511e5cd74a92960855e95b09b,
  0x294262a24307415ea212a521294c557a243071e284c547eac484ca5424543d62a62bf45cac70798c744e5fa8487ea127f0ec3fb1e6b5e88ea8b0952652304fd2,
  0xf520e6b945478d720e6bdf4cd5ec544554541d094987122a9955d7e485153c5532922aa29733d0f1266b6839
            ]) (by decide +kernel))
            (br 101
             (chk 9 5 3 3 4 21 (p512 [
  0x733445a4dee45da6106f7126698d34b96f0520b1d1696988334dee25e2b174d8a9c7c4d8b14c4fe304a96786e24d6e19a98a4df2f7b184dcdc8b8f97bb4e9f57,
  0x431541c66a63197c95315b19fa9aaa3e5055aa4ca98aa42d3888588470be9741d7a0f99ba4d5b4853f158e9fe20a2625769b05465ee9314b34d6aa2d4e3f6311,
  0x835b85cdf4cd1268f2aab1699010fe67d4d83a587ba4c325ee69bc4285ef3790847bde4a262a6a4c2e5ee4dcb95497f15406320d3605720f149937adb4eaa3c5,
  0xce62e5a42f527453d47ae7467cc449ab284c64a5c7c12647c168a9ca3261e9717050a62971fd26324b65bd3ea6f70f12e5315a9825cd524dcb9588934053d5e8,
  0x3371313e9422f3154e5f267d3d264a5054844dee66999aa11ea8c8963d492a32f932469c150e8f1a6a799e7ca97314182b90ed356d7352c0f8d3a7a0c2b915b9,
  0x45476aa98af44eac62b879e88493e49a5d478fb4ccdab283a322f4c969e0a2f643c141c525a2939acbe4137453e4cf8a89b33e434719a24250a2cd308669a6ef,
  0x5d7a23af9444c922284a3c8a9e27c9933107f5e93b4b9487f296252f9a2a3a88a0e23af95090598c5483a1321589091721f5315ec549d10998ac43f8b915d3e9,
  0x426e6cf08725c895282750e839fc28e82a4d113f86f7b01f4c67f43a2f4b2b6bd8b92b42b4f1276a69bda4a7a62a69437b49a
             ]) (by decide +kernel))
             (br 88
              (chk 8 5 2 2 5 16 (p512 [
  0x98486b2c621c9f849614c5098ad4e964247128250a62bc98ab2a3efd09b84a0aada291f444c51faa7a223f5364fc24839327ebe6722748ba0a2d49d49a6deebd,
  0x38fd1317ecf54727a7ec56224e488c54abbf4439ae9d4cbe451ea69b91717e2d87f4d84bda5030513a2e6c694be62a13e3aa1c40a3efd41c3290283ab456a0f2,
  0xb2cc6223dc539095051138bf44a88b5397e8512622d4ead4089949440a6cd720e44545a9a1e522b484a62fd1068ea6242a93454fc144d89e97ca1ab87bd24fd8,
  0x4a48ba0f1d20f251354457241e3afd0f23e92a42a2e35d1f29c9b22b175690e2d28cc554b0cd4b90f214c9318392112e52c24
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 16 (p512 [
  0x1abb1d28ea59551ea8ed4c8bcddfa0371fc9f47a6d6a2126ba5c6b87f5ed264fa6ed31119a8ea6224c8ea126b8390529709476221facd222b2cc51d4cafe2abd,
  0x4fab4569825a8fe8f82a6c828992b5268b94f418932131705f053587ea0a872b536970992b5268b87ca4c9b2e7174bca4595724fa7a5ad3dbd83e5276122f31b,
  0x262fd2b52647452982f14f89388a6e3e4dcd7127170ce6bc147888f1bd453c5f23c60a5b1e2424b93c66a988d71e24fb04f51263ea3c7aa65f20993fae4b527c,
  0x536f945e4a0fd4f8f2d73c478a1223c99509ad8a35ccd45c7b91d509095c9ac5c942569e24e82ba2f25465ee9b1e24cafe521421d95a930632fa126ba7c82a12,
  0xe444fd314ad4ba4c22293529124ba7e3e3c443a0e4ca9d2110a29ea53dd0726d26ad09982a0e889ea9c90543a2eb994b245e60a07895d363593a26d73798b842,
  0xd26ea993b11ad8596a698c15374d44fae6a4c5c4cc85ee2129f274813c447aba2b6be8b9fa45e8a3f4f13d672a72aef79e87bd353122e6b8ab90c4f26c5aa254,
  0x225cd63515ea4ec556a234cd4948ec454a4448ad6c935f9493d45a62a7bd348aa9699a38a2aae853d4bf4446099a7b97ea59ea7c22d0e415092243b4f8415af1,
  0x3dc972fc9299a23e3a55e7b0913d5a6227a9114956b1520e8ea2a4f51d92d1435c9d1d911458cd284a494361515822b6f72
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 143
         (chk 8 5 2 2 4 13 (p512 [
  0x32a63d8755f5ae1ae64a72fd2b52e6f1531ecce6385caa7958aa653618d57324b11fa6155731aa6970589f4a92c9823169a4c9ec78b2c51d830d8f66ba6d3eff,
  0xc7b9029b88a7c18c7b1ac9c9e35723d76619ae638a155c9d0de6b176c929482a120c5393d5927b0d60d624c15293dac52e53419d9256905589fc595392258ec,
  0x3f6727f0fea761835ce4c6514b0aab0509d455114db04a9909b0aeab9d36c71719651cf74d9ae29b536484c549849ee7ed4d626188a86f40a6ccb8b865c2447b,
  0x13112e7baf4788b14b98e7bc1444962594f53dd2e5d946d718e5c8d7136c723ec6326aa4c47b9f4c7324538bea988b0c6498312ca6a2b534d8
         ]) (by decide +kernel))
         (br 139
          (chk 5 4 2 1 3 8 0x274f11834960caa86b21d555e8f95cc35df288a764b1512725a8ad55397ca132913e9498737 (by decide +kernel))
          (br 148
           (chk 7 4 2 1 4 12 (p512 [
  0x2ff0a52aa928a563be4c328e2a2eca7056ac5965ed1c2c4bb33b5e0a64c644957aaea5a49531829ea2a4bebd52daa945465312f4cd952f54948ccb5923d67311,
  0xd723c98c9d152726b86b9770992a4ef948414a4cbd4c12b62a9085ce8e6b8a3c255a5a5219cc566e32e9
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 18 (p512 [
  0x4b5c659f29f8bbb982060a7b54cda3e4889f27b30d3217abf8391508299eaefd32c7caf662306fd132c1a84cb196bd9bd1ca3932828c935c41afcc335b1562ff,
  0xab56c418bd4ccc53f1528e55e0a19261a8e93d6d075d88320ac9294d61f46190e6b5eb16221069f30cb49724c9074c54f32c7d8284fe0df3552626ad5b5ece48,
  0x4715352986c5090dce2a55ccb98a9283aec32cbd3d4f98a9155da764e20abd262fd106ae95a618bf25cbb26ec30fa5fa1d7a2736d574ad3f4f91427caf532555,
  0xd047a8f57e98f394c8a12e4f511a3d50950b14a69327aa0ac310950b26420b97e9f2bd106cb1535e93e17b5cdfac315356d3242a7d072fc20d7a4cb5e8ebb8c9,
  0x6f94fc9c7c9093e5427a9532b6aa8bf9bd3483cd57a1ec8b3d5863d68212e41976bd9c8bb3d6623e5092aaa2a6af1315314f98f2e7072f6639536126b312627a,
  0x73dc8f5e95531d62324b11477b93a58c4596244c9458bd1ee464b1bdc47b14d623d5b5157705618bd17a65a2a90a223c478bde4a2ee33050c52c68e7b8992457,
  0x330508f4c49da3c464a9f0961eb5551547828c53dd39a78c53dcbc87e1397ba5ca365917111ee3c45cc6525828a31acbf1727ac14b1d7e23530d68f43c1c4889,
  0xc931e35992c32eec631d77cd863a6ec31d4a4ab68caf421f2eadd7e73112a65ccf18c95311eb0aa7115266222ad7565454c5092c66189b5ec466e4556351ccba,
  0x456a626c4d9aea54e4c9479471ae65c6515065cde2aa48d792e3cf6f910e4d8f94fee61ea8730d2d1eb9513661af66e8c8bb17664a6a7caa76d98841a6c8ca6e,
  0x47c94a499632ecb5ccbd526a7192c62589cc552e3f51526d8e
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
private theorem sub_12 : ClosedState 218 (0x2000000000000000000000000800100000000000000000000000000, 0x20822220007ff400000000000000000000000000) :=
  (br 139
   (br 153
    (br 150
     (br 103
      (chk 8 4 2 2 5 14 (p512 [
  0xb4b86191ac126a488d2408c3205321857afd1fa17753476fa50c145149dba8bd137a3c569af91e23e4fd1157a3060ab751a6c4d9714653d0fd61d1cc965a56f7,
  0x34bf14b41b0cd75d9972b11e5f9050cb55ce6318c318cb74b1962987756a0c7c906a99ae4166261e3ab7115a98fd8eafd763e48d2a4a991e2b8fe20506214c6b,
  0x727a8f551bf43f5464194d1dca9b0e2073642696835d909105a597efd65b0c3391d485354f49517ab5106a5d3576d731e4b85ba5c83a0f3655eb6525075fd8c5,
  0x515
      ]) (by decide +kernel))
      (br 91
       (chk 8 4 3 2 4 15 (p512 [
  0x119a1fa66a2536975dbc4324c551cd64d8af7e8cd4c4334c35060ab95147e987611729591f4268a2d50998d3487b062a52b43d8526ce64f50649a3c8cca596f7,
  0xfb0f182cda2884a3af994895ab660a9afd1870782aec17f5b3593647cd730ccda9666c1cc38285368499b053166283a974d1866b99aa68cdab83996cafd6d36c,
  0x143253dcd9868e895525fa2329526260a9b09334536131543c6198a9ea12668a5d362a87a06a62978b17b0713e8eb2c5ed346591232897518f99ebf4ba93d28d,
  0xf9324c30d6a309f84a423f5e697082abe9a56e0e26e94973091324fa5d0f65c548a890a127321d9a7e8fd425e63f54656d5e932127e90f79b
       ]) (by decide +kernel))
       (br 131
        (chk 8 4 2 2 5 15 (p512 [
  0x15f8bd2bc51b0c64946bf0f54b88e61aed3a2fcf330d37628a320cbb18678976bd8aa7c21d9b84865a7c78b36f564a0a13ea0a1cbb3cd7a13227d5ebb32df34b,
  0x4c66946bb56d3af90f310541b0c20d8630de6f95d84b95ed395e6c788f33247a96a7e97a891eb295d8414fd6986b2ed7e892d58a32cbd56e2b4117a1f481578c,
  0xabc165627596830a34e92620c8728aaf95afc09ccb519935b2c6ad884a749365cdc658cd1464b95e668c92f71a6128a5ca245e942569467aca576057d159a4ab,
  0xbaaf10eabcac3b91e5a4
        ]) (by decide +kernel))
        (chk 9 4 3 2 5 19 (p512 [
  0x6882a253da28973ccd3b0aec535414c6a6b0c5463515584fd5dbc48ca2a4490f2921e4b8cb518cb184977e8a394a9b16df219c4bbcc2ea7d76534fd78a757ac1,
  0x7ad5c94bcd860f14a8cb5951d3ebb29443ca528ca16185b26da626447a7d769d7c8aca8ebb0d34ac95cd5768a94a2851f4d515296ae565fac38287ed65352c6a,
  0xb534cbb2762aad0a53d4fd2653a297354a7363f68221212b794f5fa27afd7aa52bb0f55292b284d3485199aa52334fd78a746994287c558634d570a310269d34,
  0x5dbcc4693287a0a5e9ee2f5763cd05b48ada4cf3314adc14f1528cb2ec30cbb7ecf4f31e684ca43f51d4a96a9d7c894a9309109334f33e52624dee4eb2cf1a68,
  0xe7cad53a33493948a54c4b534c2654669bf50f6289ebe434d86b1a7c2f67ab1a5c5fd366189ea629d2d487a8df208124df2854759a3369b4529298d847aa3329,
  0x75fa13e9b1a687849098a8bf6192b7baf69acb0d732cc37e85ebe44aca526d0f26f095e97e7ab34699093f57e1a6f93f57aa31325299269aa44489f2861269a1,
  0x1d5652930d7b090a1259495057a61bf6c22ed474542fa4c505fa84857bf42fd271d508bb15ef71767b8c4bcda5f2c911f579477b8cd416422bc9d3d62a7eb0c4,
  0x4147451d41499878b0a3335868e9ea5d8c92d4f59887ba249db4866b0c84af62b5309ba998b3f50926d264249d3f5876f1f28cca6ae2d24fa3a0f5ada2aaf619,
  0x5d8f151813aef1a17a8ca57452b695a3e954e8a2a149a1734520447972952767ac3192a08bd23a97505266185e986872a69327aaaab28ec7c64d3ebb7c89330d,
  0x192b9146a5aae9d13647c4dac72bbf92b52eaf4d3262e49b1218e97e933d49f0ce4d91e970851b60af96490525ca312e9f5eaec
        ]) (by decide +kernel))
       )
      )
     )
     (br 101
      (br 135
       (chk 8 4 2 2 4 15 (p512 [
  0x23e519416d217a79c6505ad8adc16620cd7ca829c9867319c66a727e8eb0115eb15c82db34adbf66e2be5256d292b6b14c63a28ea5a86ad95b8eabd754c62ab7,
  0xe5722bd5b4c583294f39b87cd24258bb5515e61d0ca5a6b398a8a285f2bdea7ed64528c31867a9e72760a2b35474c94ea7ca3ad64f6be2bc9b5d939808812356,
  0x4f15e529cc11558bf4892bcce45458bf4af0da8d1ec31053b864be505588fd416922c4fd7a8fd19a54c04bb186a3478fd1d41e65328ceebb176519fab118298c,
  0x2ed2e338591f4ee2c51e9b0e628a84cc4a5478c10dc279dc52a3d363f0f25e9329492c419e67e88122a4e94a7310252a8c8a9829ccdd29578892748a93941abc,
  0x1cc4753a9707acc4fd2d9062fa3c98982
       ]) (by decide +kernel))
       (br 155
        (chk 8 5 2 2 5 15 (p512 [
  0xf1ea8ebf439b0d9e142c32f42fd9efd33421926679fb074ea8c799f2272cd0b2b91831f15e9d7e8932949f10e9493abd5b5318a89d47c3719c9727c7cabe3ad3,
  0xa2d90661c856213efd2d4474f545612c34eabc5893e28443ad4a910e619394492c5aa7244a0c58a325f9269f84884841a3cb958a1c464937c97a9f7e9056088,
  0x4ac127a24ccf8e93e4749f195fa27d1d7aa7442450c756e4153e142c33e4cd5291d4e4b53263e27c5b17e7e8b28f99a5330c508434788f7ea0c2d4cd30e2b1d2,
  0x8ab34287052fd2615343a4e3e2fd9e454528f943a4d9a59c9b1924dd4c9f54c2433d6a4f9
        ]) (by decide +kernel))
        (br 142
         (chk 8 3 2 2 4 14 (p512 [
  0x296357606125f4a119ea689250bf450a9a98d7d924f49c9474e5facf294cd4c6329d23e989f254e2a294930fa50be5314549f4db3e27b4d4064e3e4c92755ed3,
  0xa57e24484ac489418f9534a0a32832e45160a8c8892e5fa66d7c40932a099214d76224831d602975b94d23264d14087054652eb94fabc3f4a54554d8087ed145,
  0x4197e5cc149cc644dd7c4f68abeaa6895d88ca0290ad4952028cb348caa6b0a532717a5b9025a95266a6d2e33e93c14cfa4f1919e9b51c242b519414b622b454,
  0x972ee8a255612c51e4648ca834558546fd0a947926254bf454
         ]) (by decide +kernel))
         (br 152
          (chk 7 3 2 2 4 16 (p512 [
  0x36a7057aa72f707d3dccd829eb2114d8498213f0524f456690918217eae83c15729493ad32121095da14995d44797261b060a1554f56faba0ebac1682415a715,
  0xf8f908f2f54d6499a8ca0a9b5d90513aa9a5c4f92227cb12a526a4aee4e1455daaaa9aaf0520b1951c24a9982a1aae49ca9649535168e1f2b72c45fd1d9a29a5,
  0x2c4668abc16a64
          ]) (by decide +kernel))
          (br 105
           (chk 7 3 2 2 4 14 (p512 [
  0xc92e9b28aaf13d66a12428cda997253602877e84492f8b0d650a1dee4f4a9c25194064e811355ea2a2f4c92bdfa9d202455f21630918f5262af9439924d5e729,
  0x2e9328cfa26505238972954d35a1c4155fa29829093d4064e02e13351275e9367c8fd3e4515272c8d6bd256a543c543b92e4f8975783f19b014383bb34164ee5,
  0x7ea3e9b49ca28bf4d8a511b4d93a4c3f505aa8b13dc7b9
           ]) (by decide +kernel))
           (br 138
            (chk 8 3 2 2 4 12 (p512 [
  0x4e0a8319e2ba5d1e0ea52b3d7219eb14ead47e8a5dc509a28a35c94d4d44996e61ae53e30c82aed622f50529a82d26a62bc57ae575306821865ec255350652bf,
  0xdcb5a82a128e52987532e69614af94b85dabcc12ae7e9274075e4bd4d068f17a41480976f95b9263d527678439cc518435b99f4b17a2bdf23e545a094d24e57d,
  0x40452b3c25adc7c97a52a1caad1c930f92f4a50a57cc2467c9d2eb90e621c752
            ]) (by decide +kernel))
            (br 78
             (chk 7 3 2 2 4 15 (p512 [
  0xf8c94f962bf9abf493a4230e124f50926a80af632cd14a5e90994852ae5613066a295090c35ccd484ca696f521210749963533cccf119a9963277e884d2deab5,
  0x1390b13de3264c245c8a6a1257d14a6c9ea62ecaf41d3e618c91555b42ecea95acc647ba33395e927232f728c5f992a6c1d622c55f27cc3186a
             ]) (by decide +kernel))
             (br 148
              (chk 5 3 1 1 3 9 0xbeadb092f41f61242484a0e7ab0cb766851c257abf26b19 (by decide +kernel))
              (br 71
               (chk 8 4 2 2 5 14 (p512 [
  0xd203398cb044e4c925a962bcb60cc5b4d89b49d9e3246b0fd57e149b28e64b3c16e578ce96873989125d46498f933cb3926c1852b3c97a9c142359e58bd506f7,
  0x25e926a51b493986cf84a0c2d51f406122dcbe19e84bf4cd9386716e2b9e7094d90517680bf55e971454f45da0e12808bba09053e48fa02fd5a90914767a02f,
  0xea5d89f1eab117a79a0a89146a514661b3e124255b15384a946198b58612cf93d2c5d851a1d123e46720a2ecb17cabca50bb8294a8ca8e135f15e619ea2ec932,
  0x872d4c93cc54e0a2c4897ebe48296a7eb3c414b93c9
               ]) (by decide +kernel))
               (chk 9 3 2 2 4 18 (p512 [
  0xb8a32ed7a61b364e29b4b15b3051f204cf2e44b9425cd25fb192aea697955e3341101849677a99a3348c99259d6b093d5723250952d1fa2cf4a2992bace5ef53,
  0x76324b18c84b4056a4654d55d3d8293d669052bcc97aa0433c975d8c92c54d302a48973d82945273558c85da4ccf3e56ab98485d9925899f19273410b98cc24a,
  0xb05eec31fa518bfad8af235f252ac6beb90cdba97227c5cac51f578815053d60861cd630cb92be3e2bef3190b961a8b3d16b39ac8c97a85daf4f933cb7324a51,
  0x680a7c809ee877ca5c58afd5e4d499232a689767a7c8ca1227a5aa32812952ef91f3410e651a32c36084391a12eaf64cf4b52ab192c290d044145fa8cf924446,
  0x12ecb15f87cbf4f56496b4d19a28d6261cd61216482a12b72c5191016254182aa4282c933cbf49ad44657a1cd7ea37b883ad60fc14b5105809768c8c9a090117,
  0x5a3e5f9925069ab0bdd4a3d44d9868fc243060a8cbdd9e19ec32bd412822bca361926f7939cca68c32c5fa67851ac4f914915251afb457e96a66a73711766690,
  0xbdeaf91437c9095a8fd1fa82c7e3233d7ec10af3cd763260228d8625cbf49860c7c4d95ef9848a315a3e6325fb0c4659a5fadc5357a619f29315ac97b9052fe9,
  0xc9578af4dac4c3282449012ed4b8385da0ac9a692728d9efd079809497eb345a55ba08519acb162512146b130d9e415092c54af71fa668fd334b230e862d51a2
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
      (br 77
       (br 121
        (chk 9 4 3 2 5 15 (p512 [
  0xbd6ce63d5724c4b93d54953a6e9485e9eacd1647d12ea49eab94a56235e1faaa590f92ecb23ebd53a1e4c3ae44f9726196eb14a49d4784e6aa5553b374a5430f,
  0x696e26e8caf63a27a84b249cc647c8abd0512d30e2608c658afc69a1c8f96247cb140557a6ab660addfa1a6a53f4bb1fe5cb245ca527fa3ab790a5c4493e7c85,
  0xff3e53a1823f4bd7cb4c69b0cb627227a62d34183e4b1225fa52b4cbe69cc3ad83357a80a24fd2d4334a12c6127e9835b1fa5f5f9fcb3858afdea7c89ab4cbf6,
  0x2f43f63f7b6984eb4c5b2f4bb26eb75a88ead484cd49bbd54234ca10964389cb717d0614eb72f4538be508ec4ecdd7ea314a285fa0eea11d5fe214b52b8fd214,
  0x8b91dd1f55c6e1f27ed2453d5ed62f55f55e5627182274c129a7ca25fa5f0c92d44e464cdaf82f4ba271827ca3aa727da61fb5b1124f2ae375faec35df284885,
  0x1570857e8f98e99ca4a3e4f2ae9a9fa4289d5251f27
        ]) (by decide +kernel))
        (br 81
         (chk 8 5 3 3 4 15 (p512 [
  0xa90a9ba2b39879395ac213154d67213aa12e5fabd69a1c7a91a9aa624e63e11d7cbf460ade0a3f535415578c8fd1fa8d4757e0be1fc674b13960cdcbf619eecf,
  0xceab9313e477192a7052d905284b722abdce66e17a2fce4bb878fd4dd7e7bb0ca4aae8f87cce6de4e66e4e4fd2fef6d31f2225391eb7b788854d6322b4fd8289,
  0x1dd05232788f15aa3e12ec112f0921287cc41ccce84c757a3054582adc306328aa0a4e6be4e4761977ac055f0
         ]) (by decide +kernel))
         (chk 9 5 3 3 6 16 (p512 [
  0x18bb34e62ff608c919e1b827af88a9e2cf56cb633d2ebb478fd15b57ac6679056091d0508cf4db193160c14b5788c124498bc43ca7ab58a8c14a4f190aed6f57,
  0x67829425f8f12ed9e7bb0c2992ed37e8bb20a28662cf2944c576528573f88d2953a22652414790f784ab2b3cd4b94a48ca74cec312a2859e5287760490a0a676,
  0x52561455213c69a1fe47c24298c68917ab57e905464a29faf11e2204cd3c4b2638fa5d76b70c667a2a09ca5d6c54d7b1506357a5ccf19e648bd7a8b1485fe9d0,
  0xa7278b042bc1ccb7492794b16c609cc6e332720e6f9305fa54e2a2d4bd78a0c5bd821995e454f1afd6c829fa5e91f17a8f9ce9641b3cc7aff0f10f5062a2f63a,
  0xdfc4999e1394bb3c9f19e7324d0f7e8f50417ec14cd608ad09e3c50515b373f8cc19c862fc3d868f0f166a3e3f61e20a204737e9e2f920a78a967e8739cc548c,
  0xf4c157e3e6705e962ff14d5e962b93396b298526d6299027faf4a56090c3f672608fd14a7ee3d0e976992b09c69a1e13c555b13aa39fe3e4a1a69159cb04ad61,
  0x3f3960aec18d2e678ff274678ff35d7a324f17aa0c33ca6bf43c4648984aea18c832f44b33a5dfa05fa5d0517a7f2982ecf2be5fa7d8213cc78c13fc58e2e923,
  0x4f9fe5328a3f7e84a496409febd1fea560d243199e47cf5126bd17f5b0673197a971fe5f9722b45d2153ab1b3dfa2de4bb3c9f13e6797e82d343357a33cbda4a,
  0x3fc7f94c3f1ae2987e35e568caf44e9027fb044b8b93fc
         ]) (by decide +kernel))
        )
       )
       (br 105
        (br 171
         (chk 8 3 1 1 5 14 (p512 [
  0xf8f395d35318ee2c2e49d4f55e60a4e2ed5a79849abe0e49c57a0ebb4c6ce415317f8fd1faaf4e4f349c569829396c243555a5317f9e24164e5a5079aaef176b,
  0x2519799e23245b29ab4d6480c9e560c161bc5275d8ff30c20f35618b528ea0d84629f34947dfebb1732b7e83f0bb618c6204ff1fb047f9219893195a97078288,
  0x618fd35ae461a3b2995eac939e6618b198c571f23fe7a970f330d0520dff070ff4bdfd7663cc92525cabc5b2ff2747656475098f90949c3e60a8eaee639b1075,
  0xa98fd4741b986f106e53273070764c60e298d6b9b18b1afe54d76c13ce4e41cc39075cb1e4ea7afd49d5f2b2a6b4a0e23ac8e1c2f935b4a4e9889383bc45e962,
  0x127469626330c79cf5051e661bf43ce0e9ea3e30eb259e4e3cc9f5a4af30edabb10947441e0a7ea3b7f
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x26f34baf4286c694ade4a49d3b972b3abd7630c3f53d7cad22ec61c244bc9d7af3a5e3c306c679893153534ad305fe25a5c23ac5d35197ebcd765187eb0e971f,
  0xe69c8cd4d4fd456ce83a8e97490f35fd7aa48c11595e884af5e25cc1ec63c4f3af9555fcc53ccbfa4eb1a53470cd3fe0e337176f24f6717b498d63f9390ce931,
  0x5da57070d5a2482ad60f151fe21caf8385dbf4a2cf5e641d274cbe4b0a0e05e388f93ca42f32fd075db04163075a56b9aaa617309324f1b88a2dac7ec1df3391,
  0x8f3878c1325e2890c34ae0e299e666cf32b56243d1959e7a2c57d90ce45688514efd44c145e8b97995a83ad446867608b388de69f5d852b34d596ac894e224af,
  0x157a2466ac7390463f526b5838972ab0722a669fa3360e4b2725b5688129443afec313d418b6bd6087e89f6b8bf6b7995922af9182f12a694972182bd22b01b4,
  0x493a8c9e9530fd3d959091fe1dcb99c94b44aec45539a2af6ac93584cac4150933656b58390751abc7ba7a3e49f2987e2e4cd30d4d58efe33412c8730d261aca,
  0xf5fea989f25d3a27de2bb29a4dcb9849359385f9acbb8388cc1d37b58f35acc313da69f3093de734b16b51c5f4f8f12749f5d8bb5ad07a590113e4e9febb4bb0,
  0xc314d630d72f85c9ac534b97f6b1fa40a1224e975cbcc0ec935f849a72594bc1c7e89722abfc1c9f3
         ]) (by decide +kernel))
        )
        (br 121
         (chk 8 3 2 1 5 14 (p512 [
  0x66c7495faec2a50656cc15f8c32c56e30c61a24971464f898a7a9abd51e408f956d31a49e45ea12c11494f55b4c49784982b918626aa1c25317a9429d4a5770f,
  0x4749212619425a91e5b1624e88f5aa24488c9a691f525417fa5c519424bb05fa1e4f92124b9734b668fd27c7ebfc4c8609ccff7ed5c4f8fd29b097f941585454,
  0xad9497cbf494b3433e735f9ae9d13750830eb73727d196b8fd3156e67d7e5b51d2c29d315150724e97649350f94b87ccf53541e96c9186c0a3b195e927466921,
  0x30c60afdfa16a84982fd33466a3a2755b305fabf4b860b0e4f2b1823f4c93f824afcb717a628b72fe56c11ea2fcb75a86192e5b12d82464b57cbf506514b9097,
  0x25c5f92ea31867f97227e427ea82cd16e2dd466bad421d7e61992
         ]) (by decide +kernel))
         (br 93
          (br 95
           (chk 7 4 2 1 4 12 (p512 [
  0xea3066414f533cc62d485418a308564a7d413992b041a15ff9b0792750964962632136bb18b15787133c28562ff112a0abd270713e4091a94842aa6952360ac1,
  0x2b69d2bc970ff8a8b944ac4788aa425059ea3214e92cf2c
           ]) (by decide +kernel))
           (br 135
            (chk 7 4 2 2 5 13 (p512 [
  0x11317c9e3392724f44e9892f090e23f586c1a489e9019ca87815243e6724ae92afa8f534a55eb717218f1614ba49eaf93983f2867714d5e2bca32dd2e59eb69f,
  0xaf2867a95eb113a8a9824c47e304389924aea6af0e26489d0cc713247e3f4b3d0d5f490c17ebd51e2ce47abf4b51b0c8ea127e8fd6b8f
            ]) (by decide +kernel))
            (br 75
             (chk 8 3 2 2 5 16 (p512 [
  0xf56a8340915948af20a8cbf440c547ea0a8a96a834788f91fa2b35150dc47d0966a42ff788f11fa4e4ff78c7c4688d7f90558d195e94354d5f0915e66ac63ab7,
  0x4c8f678f98c88e9729f212cf1b840b04fd11e5cad49caaf1993a8c485837e93d2f74d27b412c48492232a360a4ac7ea12835a84997aff46454d75424c17ea2a2,
  0x40c1420437608bd415217fbc47e9453c60f1929a7c5a8b59c9e23fc409ff0909e9d20a3fdf22bd063b99dfa41482a42ff1faaf1625cc560e931152351d2f53e1,
  0xa0a8f7e8f1608c10812b6868ca92fd2867ec564e10578a1290b06c6cf0727f8af3fdfa3fc7a9fa82b24b183858a4efd2543f5920ce4292246bf4c17f91f52507,
  0x7eb244259278a0c9091249caf4e4ce3f49d424af838f91ea56c9c64abd62630831e28294c78
             ]) (by decide +kernel))
             (br 175
              (chk 8 3 2 2 5 17 (p512 [
  0x5bf57b27c80ce632c10bd3996a535191febd192af13a5a95f150637f9ae897e88fbf521232af5b85eb0c9528a98a6a792967edbc19eb25b88f7fc15192bd835b,
  0xaf6b22b2b29a29aff35d7aa1aaf935bcc452d2b619934c48ad0d6e4f857906479ff931fe57a8a23f4320f26b7286baa7ca09869aa8aa99fe4faf60a3c42f6969,
  0x554047eaaf3d9cbe450d6e2a7572f5434183b4ad435099329cb1bf4d727cab8735e90947f26b7788b127a35cd695adca31ae7fe4d6b1523220a90bc5533fc5ea,
  0x58ad4ba8f5215455793ac9256f1082c763e7885869ac9ab28cc748cd045ed14abcf5fa2e4a293d5f5457eb25412d48e8d78f8c358d7af1a1878c74324b113a8b,
  0x23ea2adc20b094856e
              ]) (by decide +kernel))
              (br 96
               (chk 8 3 2 2 5 17 (p512 [
  0x79eb452127aae67b0509f7e8bd33c9f41c578af55eaa95d1c3e541415fa811fa848bd41e0ab7a5812b4b39bf506282acaf64fbf5399e8405e2bd4145cc866b19,
  0x50d4d8fde61280d14f522a789455e907c29ea50dfb411ea30c9f5e90967cd46796f21a584d4ad2e96ec31869ad8c5e9357ab5f450e63198753418810a5adc81c,
  0x2a9c87cd255794d2ca592a6b85d7a98a59dfa8308d33cf5129b4ad6b3a8ebd0f233d1a4fa86962f4c341cd46196e51aa64ad6750c8acc72611aa2cc59e4240a1,
  0x1450957ca82bd266
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 17 (p512 [
  0x4d1ecf05aa3282a3d4322af18493d2bca764ccf56d077fd2c7f919414991e369508f13b9052eab1bfd1dab93d4141ec2484c748cb5d7a475094151957a0f36b7,
  0x8fbe478c544e456b6c305ac54fd46612426b2d70ad31485a489ed4d6b5e915292c7c251e5bd075392b41d5b4fbfc212acd35074860a8c90966abe963fc8ce4c1,
  0x6a30e614d265186195ef929aff1f319c98bd94d9e55c6b98657d9d8f057d5dfa8aac4b5a8c8cad2a0a2b3d418a99834194e41d3f0967c8aa0a7ea3eab84f692,
  0x56a0c80a82828cf54ca0a0a8f275fa1f28a9fa3f53582a32c30b3a135b50dfa9cb3c82b3e0ed9eada7c7cc1e9620f091faf51077a8f56bbc4a1a0f0511e6bc65,
  0xaf1109514737ec641fa9ab3c937fad47f8f1b18f257c1420ab520ac31cd9f15838ff3e45ec5429c5af11f24f4b58a9e26d143829052d4571f5fa464fd41612cf,
  0x15147f9869515e4eaaf3d20a8c9054655eb17c8912c435c77d79e293448789929d2c549192a4cf50512a4c96319679292f44257f33dfe4ebf4276425e8a92752,
  0xf55a0857f8ee4555f4915e58bd427d5e4b13e0d67a95e6329dff6b0f1424af6495759cab8e68d2e53e1cc963d463678cc3f93e5891e0f4b13254a427896a204f,
  0x3e2c49f186c9ad6cf27a4f60a1cd6af9849192d433d6a78a55210cf649425a8ee8aac53a3c4788a692d1e57be43ca1220a8c9cd1ecf20ab12f6212c3789398ca,
  0x3fc6b3f8c33b89c7f91f932f64fc64409fe275054649f58b3c7e9398ca824156aad1125a84b33d1f3d46787c5b47889539
               ]) (by decide +kernel))
              )
             )
            )
           )
          )
          (chk 9 4 3 2 5 18 (p512 [
  0x855e2249d6089ccf0fd2bd535858263cb0e1e86454d6abd2ca1afe4e11e4189c19d7b391f29a992fd0af23ca7a4adc23d43608bf31ecd398fd57d43578ee1f2b,
  0xdcd74b11e3c93e20a8f4199230ef1234832a4c935a6e5f9431ac5b9828ca0e830a183cdc83841d1483cde0b1520a3fcc99ea32fd2861029bc24fd83afd5e2bc2,
  0x57d5c7e9e28795e41be487a52c115e43d3960bdd6e3e5192e22feea3c4bfc39053c4ff192b9146b17cbf4526724f8fd8f8c9464cd578c9272a3b3457b14fd7ba,
  0xe6a40bf43b94e5f8f54e49ab141b47caf8eea70f8f51ea819bd0d4613e53bc4aac6420d434f87ba754efd324609fa64a3339232aca6a82992adab92950457c7c,
  0x8a3101519fb575ba4e3fafc828609e2839c8ade3d7d4d429cfe7b95e14ef13f4af455053d4cec120a90a1e428f5454ce8910e0bbe686414a147caf0ce6b8a29c,
  0x11947c82c54648ff0ce3eb715e19b6954c13d22a327e0e7b
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 123
     (br 73
      (chk 9 5 3 3 4 17 (p512 [
  0xd983bdb2c5dbec7a925c1ac69b678568515a97226294a3ed317ecd4285a8da378e68f5487334d3a1a6730e65e93a64afccf2152254d430da4c9cd2ecb3ed4b2b,
  0x8f873a1d151914d7a976587311cb52a44db5e6bc9b41aecbd8a9d14b98abec3984de1d7650df7311f215ebb32d0232d7263d8739a5d6e24aa1c9cbf11e287275,
  0x4f0ad5e972731a77b17b5a87321c9b0e7733791541a3c4d93a2d541a191532542bf1f2828b54397e19ab0973053e563310b9535fa489275a8b92a5ea1413e542,
  0x1925e906975d89f3ec9d1a6649763f5f89f2bca7bec47a0c29a5c284f93393ad31151fafd6215ef91f28aaf47cb4e4a2e44b87ebd1f24b85ec9c9b58aecc9568,
  0xa28f05989319cb36862bcaf932b919e51a3c93a0a2a48ac44e65691528e5f5192766c04f152bed630b92057a1f823d43c39a6f9136408e62bcd37c8fb34e2abd,
  0x4f156c547e9e25153a51af45da4f0524e2f5e21748d49e0a49dfab91413f62a292bb2266a4c57382a4490a4e1b45d96f0116f398a8b753d274babc5e9e23c66,
  0x6e505354a55358d3e2a2e6bd4142de5a2dd394a57212d88add294e55f534b85169b534852912965ab21fa82cb6a6c367888ae4cd584f14e662484515537e9e24,
  0x451768347c145ca5280931ab851c14c90c95dad64e54dfa4a6423f6734120a405052d5721474f579054059a4164e789114a54717ab5c9cbeade94929a9ad65ad,
  0x12d311fa7a9cc284f95199a2933149c66a65724c53d2f51f2aef910eb1408439bd
      ]) (by decide +kernel))
      (br 149
       (chk 9 10 6 6 5 19 (p512 [
  0xe8317a319f218f0e5f9f64c4a124aa5067b59961f51f8498b494c132d0e424734faf4143295849d2e6d6b16998b1ccf10b75d8cb69be50615c5baed313ed9e9b,
  0x2954931698c94e8cf2752ecb1acfb529272747aca43196f4307aadc63648b72754b531290f88a96ea6c1ac4659626083e58a82b0656a12815baec5056efb27d5,
  0x2322f8fb890e90ab52b47a8849eb535864ebb678f94f9454a465a1c548a9c9d76f5588f92c52d10247b2d2910539897264a965bd56e7d854d9e096a9a3d6a5b9,
  0x85b478bd6093a6491f23d5e7308f828b12bc4f61e96132cd2bc4eb24e74315329542258a6d343b2c2756a7a9525f8274b58494ef93d4a9d35fa3e55a11e49c5f,
  0xc50d864e3255e8792716ebbabc548af5b8ae97398649cc2d8e7270a92dc9d15ce69714a478890b621515294e6f95babea647ca9295a623c470ce57b3a8fd2c4b,
  0x9cd6eaf1425285b3ecbb12229ad6975e86b0a15e992304cd2f503452742f497a296a53ae42e4be43ac5fa2f4f11f2a1928c92ec5da5c14f09334e69f56b4c52,
  0xc639a2a5f90c33cbda49eac12872593a7c16f535e99216f5360e1e5f88c99231d2e4ea702998256c9e8697097648730c6971f2c14943247318dfa6b4f84794c4,
  0x58c4e4f549cc9264b90f51fa3eb1ab6b7a98ce7333ca197216e1ea8f60af4c921e5f80e1fe0c7c98ce650c730
       ]) (by decide +kernel))
       (br 77
        (chk 7 4 2 1 3 14 (p512 [
  0xc8093e7cdaca4833dfaa6d3ccd29a4191f4b968c319c5c9fab790851b0c18667d268afd9a9112744e99e255455c95efd25acd9c8a7c45399885cadc8f8fbed5b,
  0x871cc1b18614d055dcbba12a6af58230ccb52d5
        ]) (by decide +kernel))
        (br 161
         (chk 9 5 3 2 5 17 (p512 [
  0xfa78cd586731275ea3d460cf9ac54a78c39aa4efd3c49ab367251cb72b53540652196c332481145a496958532b92c23348da2a4e8f1494468b5313a66bc662fb,
  0x2b4515af19389d48448a434554d359e8224a59ad15533c4618c9c0915a49e327052ddc7ea755320460bc58664d3e5babd0618690d14f12e42ce50a8f27089a29,
  0x90d1e82404455215160256c15468718660a62c49315c9f212747e8afd64ce43f4ad1fc8713e414ad3f58630d7aaf186cda29e25342b74d5cc845e972a6d04536,
  0x17294b0e83270977e8f525ca5579252b4c351c30cea44b04a98c931986af828c952d6a3f5814847e92549d615ad2c2068a3051f0541893ad52120a5ac0493992,
  0xa414fd64ddce62c4948cda0aa6b715d5e8f192304a5204b967953ba9862bc8f25cb49ea83a283251f772c46497ec322a0fdac8a97e58d858b19329a587eb2529,
  0x614564a8251bd4ad949533f428ce625bd4be95aa530d02212c92d50f4e81dd8745193292524d4fb3d0bf61a532557a0c5a602649254a4c194525a348ad4c6794,
  0xfa1e3250544982772527aa622fd053351f4c56e2b8812e4c9379314d61e97262408734f531a29310af619f258d161e2d290ae47cca6821b55367a8c6796e7a98,
  0xb716f4d28e878a15bc54c10c9284878fc4f6196ea50c95
         ]) (by decide +kernel))
         (chk 9 4 2 1 4 20 (p512 [
  0x62a9696e7898a14a82b0d29a9ac651abd0619e4fd15313243346f2868a98b2caf1722f4de67d8c648ce2d98d835cc177275e95ea316349d4a21d2757a0d1efb,
  0x8d23ea4d3561b1ae49689f324b120622192cb4b69b5325af14e66209d284ce3b82a8cb809e3154c50e2a53e203153f56e2ee0ac326a9398a14640d160a78a944,
  0x2702ee6ac360e8b1f17a9485ec9d394a4a2972b7a7296a5278b0c7ea72918a8c518658ae4872451258d294b494ae52752d1d4614b1132c446c681132a4949518,
  0x1453c6ea0be52d14f1b1b0735196293354a62a338ee608de43af49aa52b11115c9739691594adc9aa723f6ce205355088712e60a82fd0bb7ed357a505294e563,
  0xa22a43cb52961ade9a19ec31274aae461ac65bad745187530a5d153e4d51f2250e4551f5c9732dd5e93c049abc44b501a6a2a515facd9c8f156c78a0b2d58d29,
  0xec745b088fa8ec9b0c3f69296c9c1fa8093ed35e87367a5c5c95a2c4ad16289618a2912c34fa1c1ac3f62a6999a60dfd865f92e7f094c04c9202649c586af19,
  0x29618c32e60aa5888659fb2d48430e6a5c82bd05398eec325d9727065d064e90a22948579e2bb96d3c1d602a389f1fefe5ed6e15f274b496ade9610f2730da63,
  0x2729a7c8a84158669d149d9ea421ccb90c35da8f054652196893d168233cd314fb1dfd6b9a8aca422244499ecb9aa52c32e42dcc3ad87f678af1874f82cb447d,
  0x64911454d6a714a6497e7f0a5336179cc53659760d65331a5c5087320c52499508cb5c98a299526b4b94e8712e2a46714a3f35ae64b0cec9810e8abbd5cbbdad,
  0x53ab87ec31bc35996bf0509598fb06ae
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 135
      (br 161
       (chk 9 4 2 1 5 19 (p512 [
  0x8b455da3a29f3125cf9262c57adf67af328a90a224551d2b345939279e8b12ecc1446623244f4aaad36b55e8b2714151f173111557cdd96262c52c4cb2ede75b,
  0x2a731922f53e80a2a13b15404af588974556e4163a0e73d455f2bba28af558589fa56673479bb2c7ca62589639b98a2c51d25c445f27adc4939835924a98da41,
  0xaca423e64ebb14549d77830bd5d8ff358085e95ebb222acabe5ed145ea23539e9314e52726a478fe1fd7e5d98f9b8bba989e8efb0af15f47274bb3994620caf2,
  0x2034f4b95f3d4aca72a2cf4f198aec15af144457df2a08bdb3b043c56ba48c388a744d5864fa225896eaf12b6697eb3d4d76504b69e2bb292f93f8fd35c57a9e,
  0xec1ad69f2d6416a65cac47aaa658d7e2a4155f4d45a6b26ba1293905a2b048a98267cd7a9a4e5b5595c68af902761962648b17cae67a2a653282a991e60d6eaf,
  0x23d631ccb915e3fa9c570af398ae3b0e6ab6bca79494e545b4905515f253c293050b97e88d4d351355d6a
       ]) (by decide +kernel))
       (br 173
        (chk 7 3 2 2 4 14 (p512 [
  0xbca95593aa39119bcb4081a2d3d7731628aaaeaa5b34c15a4196852fd9a8ed14176b16685dd3c8762c2652f31ab2bc3f0a65b9cc1f97f0b9935fce7112fea72b,
  0x32a6c9031aed374a6a61fcbb29ed72bd4698c44a0a328ea9e9694e2e466464dd57660ad34598811ab1176a095260bd66345136559473714655e832da38b707d5,
  0x26f5318a49d76a
        ]) (by decide +kernel))
        (br 121
         (chk 7 2 1 1 4 13 (p512 [
  0xdcd5413f8c52d49392ebb53909176c327b414dc4de32f91f662a945167a9b94aaba386093a32e133d4d455cb3aaf099ea6ac5496534b1f298b2626cfd4956363,
  0x4ed329e5b7c95c7f19a8e9450cd5268a9cd3d377c8f90f5418fd3d536929f6b11f2c525258aac306aa32d931fe9e4daee8f6b2824d58a49ca798693b04f95d85,
  0xc528e2
         ]) (by decide +kernel))
         (br 149
          (chk 9 5 3 3 5 19 (p512 [
  0x9aac305397ca963e54b8ad4c17662dfea655eb3459e8ab98b35d3d1af93a9aed6e1fc63186870c35e95e88a542c5866712a1565899b5757d868f0cd5dade52a7,
  0x78fd09b2c6aec335c7ce4c9719aa590e20b57218fd515114e5f2086c335d7a187575594c5783c4665c956a9d5c54efe276ae5790d868f8a9574e4abb4c566ae6,
  0xd5e834bd4d6ebb0b98a53f55e88a3c736183f69eafb0d9607e92e96b1963bfb0cfe1822b49f11903772dc4b51f5f53d7783105515f21cc52905514af7cb0cab4,
  0x4af6195757061c266a8ac448a9f24d59a0fd62ad19a5ea2b2517ecb948b88f994d5d5f53c212acce484bf67a949292e2afcf5822bcc319a58bd54f8a95f0cc57,
  0xcaf0f9379cc9aab22e53d516021628aaaaac88c4d62ad1af69ed5c1fa2b97a5864a633d4550215d154042b90d36183354f48aa042ba6ebec3479154f4b96584d,
  0x6515539e8c180827d7b15b587326ca2a7a5c8c3326a6515a62bf267f2028aaa6255312b88e9f106970730cea6988c6c992eafdfc524cda994513f5380daca62a,
  0x4f96c4d8c65fd5c4ddfc6091227afe495110b93251f0108647ac536c317f61bec58c454833255e5c85cbd4c94d9f68f618de28b6b4f8a5abd5797222446a
          ]) (by decide +kernel))
          (chk 8 3 2 1 4 16 (p512 [
  0x281f1cd5ea3111a58fdb997358cfd54d5e8f22298b2444488be62a7e99254e7a4ba7c4c5f264a941fb6351992ab139115a4a22f93f5462b511176fd47ac4fefb,
  0x5330d768f08ea52658ae8f6197e5197c2c6b2b583f5874549c93aee961fb2d1865bd6416ef99cc76a7afa38a987510e5b20ccf9307ec55313e62258cf126afd4,
  0x4b8b1cdd278aa7afdc1880ce51149c49d7a88888a42b726a9c99a7ea3d874b0a4943154a6724e49ca2b3d4a4fd96d4d7617a529dc3f586b597e8707edcd862b9,
  0x13e24efd26f01b1af62534fb989f2ac25c9f33d9ea6203631874f26e
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 161
       (br 125
        (chk 9 4 2 2 5 16 (p512 [
  0x362a4b86bdcd5a454a551a4c5685e8ec6b51e0c3a9421d482a862a324bd4168abb10a5894da5864c0461bc43047fb3692c0d5478d2eef5b1ae8ea7280ca64eaf,
  0x88af4ad2c4c39a935446724ad392c507155d8ff5d4b4d1521242474fdc0cdeb641407b452e5763fcb13f85dcad374d603152424a5375dd418aa6af1a58ab1453,
  0xb12ce126c3a2a52cb23a60a7241596b98f13e505558fd4a562a119a5a4b93c5450f2977ea523e529514f15687e99abb60af64ea318248460de45869278a2213e,
  0x888cd5e92161860b0cf99c8a4a4278c5662334f13f42ed018a9e2bd2c48aa7a3c66a4554a404f1414a50fa6e2ed6e1873727563211454d5e329a58c14e49cbe4,
  0xd893e53704ba4a9e658e6b920cff4b9154a429315335295daf4a6a824e9fea2a52a127a8a99acb252a6890d2529606ef5b938a91825ba8466af42fcff2778d2c,
  0xd1825ca0282898af4c9a2a52bb1fa5ea0a5585eaed5bb0a529765c9c959354e52b23e2a61c7f66863d5f8ab0ca2c86c2404b19494468b351118acad725165232,
  0xaaf45d8c921ccd3cc977e8fd176cd60830e2ac13c4589818a8fda2a52a499abb22a66a5d7a27a2a526c31fc97b99492f48925c454ffa4b057e23c51e2a3068af,
  0x2c4bf4e5210a17e96ef116e47982216024c6b7452569096126a90a8a98c162b111fa11d55a8b052c4cd8
        ]) (by decide +kernel))
        (br 121
         (chk 7 3 1 1 4 11 (p512 [
  0xec053d0b54f5fb2149529172cda5819b29a5c24fd1fab1d1c9087ed3c73a5cf57ebb16a4f480d2d297aa3a3047caab470cba5a827fa8b3d7e85ca82bb35d9b27,
  0x305290abaee1ad0f5b80b2cb723ebe9353f6aa4868226b3d48460d04cdab8b
         ]) (by decide +kernel))
         (br 101
          (chk 9 4 2 2 5 17 (p512 [
  0xb976c1a09054052b30c2d60262e4256692fd20266a1260a2a444c911a58d8464ca6d6bb13d4a557b89153d4b8bf4b8a528ad9c8a9faa11fecdbb929acd6e9727,
  0x5cb3c474e6b3aae2a4267a304cd80a5c2862a668b127d76af8284bbf4b912ecd12e4a69a98a2a157155342ae2b613fcf3750a4ad266977478a92e52abc6aca3a,
  0x1233c88a3a90c54286228ea435b4f466bd44a52658977095f9750cf51d8228f534756b15404425827e867b04fd426a6454fda2a8c5f9ea848f5b08c15caec23c,
  0x4bbad93726f4d5063f15578a09cca32ec7e8cf3d582306134f182cd19e58a7280b0c82992182635d860b35158f9012dcc9adabe434b1212c59eb4a9a508a5286,
  0xa3d5092c547372b65d8a32ed3e2ed6261cd461e03418a8fd454cf10639aec3f5154398618d7667a8e724f4b50c9ad976f526b050892ed2b82c7c9aa522dd7640,
  0xea0290d06b6af29229f7d516029e9454f64a9b873958cd30d3d3fe3e2d53d17664ca53710639cac275714a501519771f8492547d5b2ec8fdac84b1a9592f2913,
  0x269ea3061cad712c63e2a71551c8aa1335a493551e02928bb086a564894c54178af095f8c10c39a90192c5529a08ab326725050520a6495769908c94d53d28c7,
  0x18b17e57dfa57e42931ea830fd7c9922e6834f0f2295776093a416129ca42514bf2754119ea0b0586183051625ec
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x24fd28a98a85114957a4f5eb0527a534fd494ad829254553d51696b511182893444af4f5fa849054247ebf0c1a3a7b41131ab92530602a38632e56a5fb364ebb,
  0x921f3155c95f4b24a6095e33e0f635f8aba97151154bae5091152dd4c424609f34b51d86f11e2514f1b185896e63a5ad4bf668aabf427afd7ca6229b1588a124,
  0x8aa029e8a29fa737a8ab10a5698d72455aeb514183982c98c1928f930c9aae62a11aab8f8bd26b1547d9e324cf3e652f1a589920a64a9e78ae48391d82abca49,
  0xb30d838709f5f06e97828a29ae84c15631fb1969534a4b5c6bbf48aa7a4553db0c24559124f82ae2b637e8753e612b913a9e84bcf50141e1294b246bafb41135,
  0x41ae84c442dd77b08f91f2f1664b758692abda45693e5a92ecf0b1428af5592eb982c5464945223151822e58faac244c8ab5fe2aa684caae2231f152d55a15ea,
  0x31fabf0bfbb9ac508ecab93abc4f62a7e9153f5ea32460aad725d4c1182fd3d49eb253922af1618f1a788a8ab2028927e8a7ac1482d64809fa64cf55e20af13f,
  0x82a76088092635a7b772ad52731928291f558a714e64a3cbb9ac82a2a609e21ad4e832ae96098f120a789828347c60aaec607e7352cb192cab5f87ea2a5094e8,
  0x2825f9e2bd444cf4544558266d8c52e2a51ca3c042851182a
          ]) (by decide +kernel))
         )
        )
       )
       (br 147
        (br 121
         (chk 8 3 2 1 4 14 (p512 [
  0x9fb3d7d880a94972023c9a6475f3451eab95a9631eb4596b342af3d40480da5113e5a68c82ed2e5190996b346990160885285417ca9ac5a58a4a02c52b5f729,
  0x4b494f934d4e432aa92847be706abebe8ebb2d690a3a92865a4ca3a3957404f95ccb3a8a7cd2ca3cae7a21d4b14ba2d24a0af49ca027cd1ca2945294c117a9d8,
  0x609f261bf4a5a5b0951b147e935609f24464a34c7ec65691a74f16b7c8fd7fa125347ebe4c1b0d2e7a282c1296f91627c8df091f255b4c379463e56311309479,
  0x609a6a390135ed634c69b2634eaf3d125699fab195855bf4182fdb0b5cd3a5a9c5a94e6194530498a027cd1c304b555a8b3d0fb305397ca75a6145a59f6f9222,
  0x126fd296514bd4d5fa7ab045aa3af916aa502d53af91577ca031d699fa4052e2725aa8ef9424fd51ac4
         ]) (by decide +kernel))
         (br 125
          (chk 8 3 2 1 5 14 (p512 [
  0x3534788334d2a5d2499a08afa28c5404bb4bbf422afd40576c15e949314a4cf5f2a30d37c92e3360225d0119a56be56227a56be4fd25d013058a0c162dce5339,
  0xc125d06bd10e4560a2ee7aab176c90af5bd815dac5fa07352d5ec365a3c65941464a17e86995ecb588fd0ee02f4d164fe1668ec11454d5fa53582a1618406d6d,
  0x6ba68c11157eabc2bd8266d2d8627aa3a836f080d25faa589334ca152e8f61b9b2c668a2c549d7ca0a2eec625505404a499a52543151010f31561866c554d498,
  0x2bd9b10561b1eb1dfc5edac334c16192e6493e214c92ad2d2995b2576359c9edced629249a5a53c9bf4828a3c053153ed627c64b03
          ]) (by decide +kernel))
          (br 149
           (chk 9 5 3 3 5 18 (p512 [
  0x7c548092db08fd4568a456a6afad85793f454050919a60a0213ebd8a89fadd4d7656d155acbf678571093f4cd5ea0264a4c274c928526bb18222a83a9b3d2ecb,
  0x5696b05391f280d15a73d0c34794a4b53152498d1482a9298a03618a82f40434e2a5299aaf5891517255a1c9f2c3094040bf699fabd30e2a734988f0c14394b4,
  0xd1e4154e6bb0e96a992e5fb047c839a3e96c18934bab5775b1f266ad650559928a4882a0cab2aeadabdf2fd25b3917a57a8296a4a4568ac133586404f91f25e9,
  0x1fc66444d629d115deae0ea7311d57a3d564457e1928ab0c5391520a9347aaca9afc19d26972321fac324d1eb594d2934b2ef2db095969c972fea71129a39807,
  0xd5325b252027cb16a2aa649a3cbf1869cc259e1fa92da4cf41535157a28c198931515a7150fd4560a6697e45553465310a6f9425a65870747b5aec5358288ac2,
  0xf4cdabb068e153a592e54ec63e557052fcc5ac32d0abc168a968f930d737f1f23e99a222399145b111228b68328a88a4e0a4b8a3d4c3f60a935aa3e2a58d2d52,
  0x7b0c264cd7c882d1492ce535608d314b1626f7e99a3fd592d282d86fe30cb0d2d7b62d53336aef91f2699333115e232b0d2cab618ab30ccd2fd83bf98b63ca9b,
  0xb1156cf1525592a5899a5f9732ac7e9574b2fce71519a7e97e698cd4148f3147701ab8631ac3143b24c4ebba0c43a3aab1fa9ca222b8ce34d472fc763f557575,
  0x445565f8ab3354ec11258a88aabc9fa39011829299b0553ab4b98e63f9791e315b1888b4c3989cce1130525440505a5b349d22a1e43b40582734788f6bc929fa,
  0x12d535014544e92d406ae404b95a85ec55014cc44
           ]) (by decide +kernel))
           (chk 7 4 2 2 4 13 (p512 [
  0xf42482a8ecbd345560284d85973d167ab99630d152d60ed46f94ea0a41499405e24f43158252a2b472aebb55c94405824bad644488a2a51b0cd64950152556a7,
  0x40419b0151eaebb2ae30c973690118d6a30d46465014c901525761018cd1cbb55c448a96153494b24bd5d83360355a3b2c07655aeeae4a4f
           ]) (by decide +kernel))
          )
         )
        )
        (br 121
         (br 75
          (chk 7 3 1 1 4 13 (p512 [
  0x5c2469976ff0bb7fa6f351962c54190a6acd0ff9aaf465a565b976a2858c253550642f59e82c602294b784b36534b02ddfabb34e3e849093d484ab683b36532d,
  0x6aa28abd167afd95851656fd8fb4c80864ab7577eac669aec9ba6a5052b7a99a0ea2fcbb32d3f350fdbc91e7acaccd848fd2153526ef50f59ab2e424ac536429,
  0x4a521b5ac655c57ce643a4ca72
          ]) (by decide +kernel))
          (br 81
           (chk 8 3 1 1 5 15 (p512 [
  0x8c569cf43354d9ec854106195709629772d0d330ccd18aab16e123364335a584259b5b16261aacbb1015159a96a6e8e34e3e0a751e96b59af4dc2494c867357,
  0xfc80becab9b8f5252295297ac04848b57a9fab129e96334669ea88b053127a9492da69352ee7dcf5296093583d2c668b0d8e13475dc8415266d6cadaae1218a6,
  0x8e0cd359761f25bb15561a62dcdd434b94c242e48d335412c51d1ae9ea5a8ea3ef97e92d26b45584224c19ac044b6964d9773d222444a1a5ca613390fd2a5561,
  0x5323d4a741cd423f2dadc7512fd0bd294cd15630e8b35a591d1729b840d2d632249335808124cd0ff379aa5a7cd2e7a2334b4b4988b3cd6221265a4b5f345586,
  0x14b06ba8b4792a3a51e5a4763e09526d76629eb2d18a8fcdc2d9765391f9694113a5f3368b356093d2228f8997aa8b2d4944f866972beb0
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0x8a5a54bf7c8fd928f96694124ac313ad1a9f63b7d1c3e6b2668c33d4f9b1c7ca3ade84853dfa56be451df30928acd1827cbd6973d21229ef511ecda5ca65abb,
  0x729ebf47ed6cf50da928cd58ca4c26b62645553584a8b3d4a582494f583d2c609552b660cf5397ea0e5364a2e509162b52fd9b471eb31908c10c7092dccd136a,
  0x1f4764a51d9b40462a7cc308d80a7a334bf2ae9e30cab2fe8ec10bf27f36618a6a0f4b51da6891829a8bf7a95a1fd9b2927aaaa331d136a787aac347b1cc6122,
  0x928b9bed2b137b18cd95b05fb1f242a39868ea7a1569e93d94b1612335f32d175163af9f3393055b8f949475412734d296a08994a93d265455f956c19a94958d,
  0x6122974d29a98ac64255d11494accd4558c13165698a3b090fda5c854f3d13661a3a2154b2626094b2aeaf3d2b461849a6c58b2d4b9eb344aeae4e66f1d84ca4,
  0xb464cd142262c53f58666cd612534c324a7eac6434724a4ad25335624ad4b514c560945297353e4b1495121834b4651d4ac4de564754a44a62b10f94c4c155b1,
  0xccd4cd1459582cb0cd79ab042ae6e254871266ab399a11a4397f356085e88da6a0e5acd4cd44c2441e6e65c849288ccad255894f4ad454dcc560860cd5254494,
  0x5
           ]) (by decide +kernel))
          )
         )
         (br 125
          (br 81
           (chk 9 4 2 2 5 15 (p512 [
  0xe66eb70c32dd9a78d2c7e87761b4e3e4447ecd4811a605ab51d1320d6671cd0339115a591f7c8fd588f1ada7c4447361a1c7e97eab3f88abf49497b3747d26af,
  0x18c311535ec6aca8a94d2c30c9bc75454a62a4a5e2d37cce488939444ce60cc35b9394f8892943f14a772724e696b72b6a5a7caba78fd30466cdc23a58bf460c,
  0x295c90126a96bf4cb0fdb1aaa3c53780a52b927a9bb369e4b5374d4315153f65b4d6bd2c5ca023345163e65927152e6a498298bc42429a8f541a58b96993afd6,
  0x94932e6b15a289baf4b730d414f4455863c66aa0a7a4de0214265b0cb156d359a30c2ee8a4ec7ccd45427cb134c69b0e3e2c4c390cdca49768099a58ab33522b,
  0x4fe25a4ddbc525318aa5a26296c44f13f6de3f70e27a3a3e09549c54949e2f94847ca5a21dfb639bb4c62a0a9a9fa4152117af10a4cb57680bf448529889967e,
  0xa888bd1fa88b0eb74f51c2254da2a62888fd9a87ecb4a4c54535fa66a2a88945456623f66b5ba38225fb5b4544b987354c69f630de61894dcc7edbd260eec12c,
  0x1fac31f
           ]) (by decide +kernel))
           (br 75
            (chk 8 3 2 2 8 15 (p512 [
  0x3cb78285bbfc9b2be02bb8a8456c6b7305e24742f63ad34ad4b7ea0c8fa4278ab64b4fd28b4f4dc284da48a72f922232c82cb4da489e290a724552d7e99da693,
  0xb57a414bf94533a431132d4a4847c9fb154a52b5fd62d320223e19e43d169753658a99964b6debdbf87eb3d1e732525da42809011966b3047f33c34e3a5784db,
  0x7e99ab72fc7ea963b8cf33885254b10b294c7d6ebb25a6099618233602fd222a695a32c6e10f113688727c9ad3c40c75fb151fa658af4f89f43c
            ]) (by decide +kernel))
            (br 63
             (chk 8 5 3 3 4 13 (p512 [
  0xe8ff56a0c55b06d6af182114679ff530c388911216036324e2a4b42accf306c633a5ac30ce969828324dfa20c9315a3fd45608cd7889aa5a9cd8dfac335d5e8f,
  0xcd6188d3153ec11216793934ca492a9091fb399ab919261a06fefd33aec3686195a4c8c35dc56221e294b0d820f9486227e8a509c7e4dd2b17ca6d31762c4ab7,
  0x494f94b5fdac4991561a3e29dfca995367ab62b667d4d47b79a612169c44fd3046789f33e223b9268fab653b58f133c7ca423e4c320a990ea50ab62b1115a234,
  0x2942b4b62b5269f111528fd2c4c12f8f93f45890f
             ]) (by decide +kernel))
             (br 156
              (chk 8 4 2 1 4 12 (p512 [
  0x334c7f9114d5864d56b2dc61d356228b1fa0c062a2ec9316c5dca48ea53451965bad491252f11635d96a32da678cb5f2244c50c320df24cc0496bc44cc8582af,
  0xfd61962cda4867bf4a9c565b6304460267c985cbf5923f46bc55315891d35c6696b2d25af17c87eae4b517f61c553112d5abe50ed30d358d017e9297884796f6,
  0xf1a3a529e963531fa788a2a0315334fdc98a0c54f11fa8aa5acd479154ac7ed64d73fea74b12b3fe96aca4251cab3e48aaea90b0e3e4854d4d51d322b10c1484
              ]) (by decide +kernel))
              (chk 9 4 2 2 4 17 (p512 [
  0x4d295ba24404f1a6a22a516e3990694b06423c44552969983111e28aa227e91522abb3f50654cf949adc698b75d93acb0913c4fd6191d3c4fd4195349a3e5aaf,
  0x638aade9496f78d368a535450b4aee23354dc5169b292029ea82958d35a9231f30235bc69632c4de0ab130c2ed6361926b713d56d377e858dad7330d9627ac32,
  0x2b4a458dbed24dd694ac889ae4796f635a860c14bf5bd225bc4de0a5fa7a94c4416e80c544ad4f8acd5414dec62236b30da6fd17e60912f1202ad9824dd2b23f,
  0xdfa53c8ec553d4a5f2cb0b98a98a8f9e22e5fa13d8299d8665c935bc9f22b117ce4e5ad326e083b596f49083b5cd5410cd619068fb19493c42f4c320b112dec7,
  0x978a1e8a3c44fcd488a53371452e62a9ba52cb47c30d3e3c6529585fa1cd632e3f93a58b9a0acb5248a94d3f67a8f8f194d2c8899737909534ac8fddc8f97647,
  0x132d8351c29ad64c5967ee1ca38a653d474adfb63438cb080d4d374d4bf889054acbfa6a7cf109327e2a6092b19d8664bf413c529f2cb4ad6309f4ad7afd8a94,
  0xc59b2d22225b4b5b8275fb1113e8fcb48fcc6c627b4f49c844456f338935fc7e9bd363f56f263634184aa4d7e4d53132c19d868ea0a58bf41f2ff294ceb54f91,
  0x3453c416ceac8b79ed4dfa4153d53c47b3ca7c54f10b935c4eb3d4d7ea2b53a58aaa3e35cb9505826151216e20d13494460afd1e24c54b88983152fec65a4a3b,
  0x3c48a8a2c54673c586564ff41a3e56534f19488364d6b29e3f51e78b0e6b4b067a285ba3e962c6899aa7a3fc608fd8fa92c30bda58a4a6b638aade78a6c93a6b,
  0x1532c4f12fc414cf39986a78d7106b188cd45f4b75ecc4525fa256a3c15599a97ea085257b1598d147edbc48a8a7e8b928a6b9feb7
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 149
           (br 75
            (chk 9 4 2 2 6 15 (p512 [
  0x14be2027ea12892ecde2bd3f1f69857aae7eaed7334d8341894a02465456697753cf2284ab19aa57c99255d0157c98a034f8287cd4c695ed0164d2943b4d26cb,
  0x762aef95399e7a29b7d15e5298ccd1362f8ccabac655c662f59a58f277f1fa8a87564c39a7c5fdfa88b2698a4d7a678fb4c4049dabab61923c9bc2faa9a260a4,
  0xa3abd83a4e2a15383a025595a64d140ad46962bd9a9458ec24b49e27cc565224d113e466a3b2941488af6a5c554e55c9aa224daec4c49a42a9c3f5f25e89f26d,
  0x22a96c44809058aadc62a128ac1ec69323a41d92193454e5e24e4735a4c1848bd18afd2d260c271a0a627c4fabed68390755aec7e8b23349f294b1bf8b12ea58,
  0x5fc4d95e8e99b5752c7c8f95793667222066c25fe60d2cab7ea2a26cfd2ae5ab72129c84db3c84c462a4545b99f4b11d3f537570b78aa7aafa9a0c3f4a65f8cd
            ]) (by decide +kernel))
            (br 87
             (br 101
              (chk 7 4 2 1 5 13 (p512 [
  0xf2ed061831f51c5f9472934582a531516a698a5455626493b09a9d5c405fa8a8a5b0e3f39091619064e9a655cd33241ce12c31fa9d8f8c913e55d6f5360d772d,
  0xa9cf4adbd5353350729a36922a3a3e5151fa99062fd771520252d058a80f8e64c93e635d9532134b8fb4c3e53e55a124547e9628aaac404aebf618b
              ]) (by decide +kernel))
              (chk 9 5 2 2 4 21 (p512 [
  0x91862aaa9be4c9a29eafd0c58ac946197ec1057dfad32b4c184a2a5ace454df2668a9b0dea54e8a34eb32d9e9615149e9fb53334414fd5d982849260fb0d6f57,
  0xf48398688a9e5ac547ca2b2528a47dfa8ace56206b4ca22c3222d30c64983718c762c57617d562f4628a735b0cbb18d0a25b5947533073057e0f96997e4d9570,
  0x294f90fda693668f947c8082e65a9aa02bb609019cbc4324ad8388fa02569826346587091864a8c33261329ac8a2a3ad31a682c44a690955519a2961405459ab,
  0x17614a88a0d1f618d349a9c5d9f219d425fb494d63e34d093d68ec5182928bb8ac060a34ca514747ca3a036925a6169b0c3f507698c334c8fa2a5d2953ebd2be,
  0xadc2a6bb4f915425862131117707558f11ea405e2c324ad315669c24f2037618cf1f22a9ab1eb5992a38b6be54d2e5074963a51deabb03e62b4551d7647d8693,
  0xda2a2fdfa5142f63b156990123cc55dd8d261150fb4963d2da28fd8497b8e91d4cb4d570728e84a3e3586698315b191141c82c54cd20a28a55a23058a99b635d,
  0xc4d594f090871865e9af2e30d4f1525a4b612a291d4254b4b6f7470fe516f729698808c288945a3b4c34ec658d2d4e592193395898c9f5d88e88ea8b7594d4ca,
  0x5e95647d8d82bb2128a9094567232478aad120fe219568a8de6e5a47f1acce4e4c12248a9fa672a692c748a982adcdec6c314e525412d32d5f9159b939186a2b,
  0x3243f612a2911b1e5c7ca9e736b1a684892c54f14c9155691151419e8a07f539ce1c5d455c14f18a8cd566723350512658c051f33d8ed60fd455262bd8d1e23c,
  0x16abdc245ea22990b6ad0ba99a9a9499bd8e2a22a4dd53c0bf68a2c7151e294be43f
              ]) (by decide +kernel))
             )
             (br 105
              (br 158
               (chk 7 3 2 1 4 16 (p512 [
  0x33923e27c876598a306725ad312d6b8ce62a9295724ccb0cb7c97261c1465b25fb452fa4968e9bb2627caaa3ecb35e964157d3f47c8f94c4cd4faecbf316af2d,
  0x37572ae8fb2cab9822499666ab54b091f31d15266b267cad3591f2669828acc457ed630c2c5777e97a62be52919aab96a62b02c118ac98486598309988c1aca0,
  0x14b0c31864f956c1aba2a2fc4b1cc8765882982559
               ]) (by decide +kernel))
               (chk 9 4 3 2 5 18 (p512 [
  0xfab9a6ca6464c9b1882d5c86a70a61e253668ce3f433c547893a61956c119a7efe1266b962649fc284935e99224cc92c576324b69f192a7c98fd26c3719d971f,
  0x8a8aca58255c66ca5392ea51c3368f8782c5597310a2d4c849454a4a6c31bcab608a9a8a8ebf69a1870544662262bb26c4309bb193a788865319c9c909514f11,
  0x426ae6589319661a1cd75eb36732917a8a9627c92d0bdc9c560a42484ca59a4a4162495cafb058897b3145ed632fb1182c55294ca72274c51114b60a5fc542f6,
  0xda62aab8326af0945455d4b55613699a8cd8e878a2a18ac32f5094550a2f55b072d2425155098ac1050c55f264b2e8a2135732c55d8a92d643e4cb41e2aacac4,
  0xd3507a287f0fecd2fe5ac30897e884a86d29ba3d5ca797e465414754f588a1445491364faec4389e07c6726e33a1ef6938a9152ecfd80b2c1fc5fa9641e8e65,
  0x51fa2c7053062a92d268a304f90ba932bd66c56736b1fa83a1258cc13e58a20b45444a2ce45eb04f9bc8c119280c1c672922e66aac9614d54d5663a172fd1fa8,
  0x9351e128ea7c445f2a733849d64a2d3ca498a888933e4532c62b632a6b1883d4d47a496988e1eff931824d54f20a3c561b496a53d499a9559bd8e2a2c57519b1,
  0xa22a18ac1ec62d34520e9cac35357ca2ae763c3dfc5397658e3a5ecbb2fd7251c9e17b1532f4b63f3e2934533424cd65daff0e1ae35d26a99071551c5e9f2444,
  0x2a4b1338375f8bd0dc962e43755a1c50a224e545404f9326c651ef6a725a2e5823f4a688ae612dac979b4d1e0ed785b1458ab1449672a294514549de4b129a78,
  0x2124ca8e932ec3e86f2af0233509a4a222ac424b949976bd8a8c9a39fc
               ]) (by decide +kernel))
              )
              (chk 9 5 2 2 5 18 (p512 [
  0x3e0a23d97a5a324550911f4bc38932a71542464ddebf111397ea22a6a963f54b334b18a93967ab457d7a5589f1fc8a99a50a3d86c131eaf9262accdabade3f63,
  0xcf2de0b572ae3a9267f0c623e02558889fa3983e22b113f4733f96f8f61d2c324e6bfad88f0fe6b95f52cce24cc347c145384e64e962db3423c4eb10be99e7fa,
  0x350e6a98ab33c9f478bd838b0dd5862bf0531e7a9aeb55bd2ca9abe5c9052e65a415534b4b9a5b34515352dc8896e9b35e0ab119ebf8a849dfc49a3c30511314,
  0xab88497e78a0b073e4789355251ec1bc8c316ec13e58a1e2bd3f4c54448c9e3799c82dcc1378f42311e4c96e3f68a96a6253582ab153a4d7c478ab57d865353f,
  0xf151f26096da38f933ccd9e9098acb4212c92349939909679155f8ff4fb2c969453fd1f7cad22558261c8cb06126783c936b52ae2ab7a9d2c30ccd42696424fe,
  0x4c54a2a128acb56e304ad1ea929257ca0b5713a11e5fa75f219c33d1455bd582fd1f23f48330c16d1182b051e67c24414bda2a126189f2acc3888aaac38b30e8,
  0x7e3e3e51540505203352027ea2af52735908e3c4ce55d3c82882a02c13e5e28ab343e53d7eab2a7a2a454fd7a90566cb6ae1feb0b0428b057ca3244c245268a8,
  0xf29ca929284e99c509fe88b05fa3f480a7b4919311849014a5093f5ea222634474731484cf65a51c815b509444f529b2d8a884a8a455093148761111448e75b5,
  0x78b345d4f18a882abe8c9453d53b757e95f564bf115a29fb0516ba2c658224af13f67228b7d51d2528e7a98a8add47aa633d20b5913165afc416be5fb365b530,
  0x559492de3a98c148c860aac83829459ebf44d5318a92d326b6f112d4e529
              ]) (by decide +kernel))
             )
            )
           )
           (br 143
            (chk 8 5 2 2 5 13 (p512 [
  0x54665a554c5224c328a84cb484cf5fb571e236a422c4c62c492d4f1617b452ce3f5ff4dab8c90d7519fac31466f1ae33c54d61cca33fc265fe578ff8aa7d9793,
  0x5daf17c6f4dc54518735590504d090fd6689b849bd2e19c2964284982519fb4d11154dfe5e851c272b1510557a5d3ecb24a828409727f94782cf54584884de55,
  0x40b0c9929484aac4b5054461241494aac9b908ab224977ed3461a12579ae2033935c88c24d63
            ]) (by decide +kernel))
            (chk 9 5 3 2 6 19 (p512 [
  0x5c561209d9aa5a1fea9c6537a68bd4de72c115f25789150abab89b33b045262acb22a32e12a30ff51cf15e862c26ae51ee73919a4e937a68c2df5479ccb5f329,
  0x4f3f89ca4a6b51a0f931f23693a5db2c4f88127cbb2757a2f4d73e4cb55ad62b2d060b0d9a3043267a9b9629698abd0cb58850b05864d57acd162618a355b266,
  0x7ed1d973724a282ab83925556ae11345274b96590950482b234d3058a425052ac1acce65957aa9aef9182c59e86bbe53509b2ae7b11414a3d35251415ec1c58d,
  0xaf48aa325366a3c64ac35196f1dcaf2f4528432987f465f20fd496e67f14d7aa3192212d4cd52532f153f8ff1353f5fe5eac553a3c1d564541dc9f0bc5f93f15,
  0x8a6d8cac9af01928cb1fa5e612629ae2ac55bfd2f4d0a731612a50c32f61290b047ea227f87f93a9f2c597159ecd43f867a387e224f98084fcd4f93fe2a4943f,
  0x8dae30d010ed6b4d8b130c83ad7955d8a095b072dea32655617abb09f21dbc35aad97498a855612a2a7290c1cc10839fca7b99093fc80ce4c1a4c5452a034762,
  0x84a0e7f2ed7a88996ab6097307b212fd410bbb3a82c12940f4bf0435597e8d7f8bf42484c058252d568e32c4e6de53dcc7f8761acbb65c1c2196f29d8b3fe722,
  0xc99c9213f451d01a2a9e32642215fa9d0c3484fda294f6baae7b252120f446bc60a424358fe871e29d5e8f1426aa485093f45e9fa972269a444a69e27e93abd0,
  0x60b0cc922a444a5a6957a084269b1150586196b4bf5933d15eaba0e908909faabb0d5628eaf45549789496b8af19a3362abd15e1f22f582a318357a3b0c78a0e,
  0xa4c54f14045262a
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
    (br 143
     (br 159
      (br 135
       (chk 7 3 2 2 5 11 (p512 [
  0x63ed454a59a2ac88a8afd3d55220aab1ed82870de971eaab96a4a56b2835b2d6a3172875151250d5b24225cc9a495b293e5762944a94a4d8b58ea8a892ed56b7,
  0x1375dc8f129a3b3e770de304a95c8b12baaca39f64c95623a8c4d8f53f51ec316bbb8c93e4f5a3aeca3ad
       ]) (by decide +kernel))
       (br 85
        (chk 8 4 2 2 4 16 (p512 [
  0x2bf56f2d0a3d6d9b3b8bb3f86f254a52352e24e6bc14b54b602274698699d4b7acb5c35e0a809f69bc9c49963317ec842dd223d986479825a89cac6b732622f9,
  0x1662c11a635d3d34e6e7d9378189a9fb2780ce450a5634cc524cd72ec819a69887ea07494a4bf7d0772ed866ba860a35ca33f50380843b56bdc14fd9290123a9,
  0xc37e8516831d808a912b51d6b28e0a9bbf55d98c0c4146ba8cfb4ddfa4acbb34e8a514cdb4cd728efd5ac9c7e88930e8a1764ada6a2c14fd9390317a40d3afd3,
  0x12b4c53726f6f28e51d373b8adb5d01439315344c567adcdd6ea32629ba560f698a1dae2d4b5a8d6e9705b9872ba297d514
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 17 (p512 [
  0x7808972ee9ba8f3111e3149d518fe2c60ac34043aa8acf7e9494b49904e3f51e43ae45d88f618c324d4b451414c5a681243371623f4bd5c93a9ba8a52c059afb,
  0xde5ac9320a6f4bb34b9b4e4e0975c8e7052eed3a8e5dd2e93a66d39096f4a44e963017c8732749749e22bb0499d56764d2b938b94ad9b4b84c97a4b496a65232,
  0x5a993730cd4e4ee5be6cb19414156b1378766cb3c04dfab1721bcbe66d3617d6b47a5e0650dab0fe414c9b5dccc6adf9b16aa290566d1e970f5a38a0a6305404,
  0x47ec045aac536975b8f60f62b91e975cd016789495954c0d8649c124fe808f5275ae9b25a9389b3784b23c9b12180a067e95eee9769cac515292d4a982977252,
  0x6429b2ce1aea3c15330249cc754e59e972fab78d7829a79b86bc14a15665a4e4fd414a9908588de82a6cd74bb4eb67b40c304c9948c19bc4b4b5336ee4850344,
  0xdc6bb4e221aed380a8c3985bae4ad9cc8f4496260d5d19f6b34e22137c1d6d2d80a5dfa099a0d6d290cd34d124999eb90c3b594756da71128e99ab6b589767c0,
  0x16128d6e35c877ea5c24c3f1bd462b896d8c969bcd74bb4c4ba52478993245e9937b808c323a96a6a4e55d888d78294735ef6d311e244d3448fe5885bc
        ]) (by decide +kernel))
       )
      )
      (br 81
       (br 78
        (chk 7 3 2 1 4 14 (p512 [
  0xa9a8a699f1d56901528d3294cf35d6b190fd43eb67d94e51c5094f0f5d91943d863f50e16e4e67c4427d278089e55c55eb6d335ca53b8fe81893ab6fd35d0eab,
  0x664c4f95e932bb34d4f0f11a448d73d8a72f4b14d83db4cbb102897d9f25288d224a53e56b0123a1968a5350a30ccf4a8c30eeb294e95172850c326e9a8ed157,
  0x16c43ad47ecdc608fb7c9ea56c42bf5a63f4b94a5761ecb5a
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 21 (p512 [
  0x115f27eb6d34b893bf4a3c0d5b438f520a39a6e96a8f031ea18a52a1cbb3bc3c08ac12ef2d7a9053d663215b84bdac98897112be8975f7465f286b692b4daeab,
  0x47dbe58329262609a61212f9435b1720be92b0e8e7aa6efd2d61cd275c9a6b1c3c306d65aca3a5b31305770324aa53b8c140cfd1278195b87bd4abab649e1e9,
  0x5eb3d368f09099b0356e0a7da1e2ed371051770f66d6cfb9694d1124058a8c87aae6421ee1f5b6991912a52a64c528e7dc9d3121e7dd14069d159b21adad681c,
  0xe5a7cc3d763e56b202b7d8c69cdcad8d39bcb49ba8e2f4c37ea4f4513d7e99b3926e4b8975dccc968cd3f58669c3df60b14b92c770fcd329469a06c325a7ea1c,
  0xd4e46758a7ab918669cdc5a84dadd45968ce2dcc36095b3eda68987a04224972953369851ebf03122998ee5b061b3cf9a3ab66f1332bf033349649cde971ea56,
  0x4d15fa29c9b26622602cd2844ba6e13705669432d17280c9da6414b525c66ae451e5a4657259c60dce6e9b19b6b818f514982de53d1365dac4fb0ee16e61538c,
  0x823f61eb749c58e4e87b0c44982619a6b919a739bbec60ac696a02619ae16f05292fb0fb25d77272c7391f6b5105679ae93cdca699e969119e89f5890516efb4,
  0x53976970855b8f6589e45692e53a1c568995d9a634ccd3e6026f2d5729b28e9395b6184f9865f1638e982a6adc3056ecd1765891d7cc3c49b4d72126cd294669,
  0x4f2bb878f935ca55a93927233947b196b211fab38927b4cd0f69ae44b5211fab969a1f3721e40d0f25d015b99e1630feb6b733c7f9b8b115aa716c224b15b8f6,
  0x266fd43c5d96f25dfa1dca71ee1f5b093aecb77e95b10a58926bb1fa9f21cb71315dab67908513e42926cd5d96e6f82849d2e6189f2c44abd
        ]) (by decide +kernel))
       )
       (br 135
        (chk 9 5 3 3 5 18 (p512 [
  0xaaf4c926a9d2ce274c60c9b3d6cdebb1821e47cb351258add369709b96ca19fd82162fd7d8c13d8304b19b96d470f658e8e999fd3616a2d92eab1629b29d6e87,
  0xf32915b62c814f91e3786f5dc99a7e4e9d5d8c11e47ca449d11e6087ed6c27c878b2f853938f927e86bb176b198239adc5ba95562ecf64143e4313059a13c134,
  0x50d3362d829895b3e498ab690a74e6bb26cf6a712d829fa4744865b05a2a522a44a8f2735c866be4c94889f4e893a870511e913d47a98b26582b90c117eb6b59,
  0x52a4c55b90a755615c1fb8b41529252bba3d6cc32b6152b94a6621bc637ae4c909fa399294c9768e89656c4d60b313e56328ab7bd7276714515eb65be7d360f2,
  0xec1574ada63452b660ca60a4a499cc4c128644a8a98a527313f274a931304ada62f5909292d6ad8a2d8d5b145a7310915dbe4a2a5249cee30c4b484fec10f94c,
  0xdd6b93aaece1fc4093acb07f21aac619cc338e67bc1a7c1872d5d92d3f4f91e43caece660c734f87aaec4b576449cd561e4ad8ce2c6cd39a24b14dadc5ca8a0d,
  0x74636593d484775595b3d8d332c471ec1cd763d9dc5499eae1f231b34a90d39b9025ca2460a742d5f2fb1526983e4af3744a6c32d57274ce7b16b99aecadad65,
  0x1e3b84e97d76339ec1eacd989f215cd30d3668f227d1ca3ac49d338ab324b12627aa8a6083fabaec2be7cee34c6186f30dea7cd1c1f8570fda6559dcfe9b1862,
  0x52963096570e62bd1c39aeeb68f0a3b4e627c8c13e4549eab10bf213f87318a5e93b3128ac115ba2aecf915b448d31fb31305767cae4a53baac618e63f42bb4d,
  0x2635b304648c193ca4999474cd721b66e16254a2499aee0a7a92919c2d59679037a8f275da75f2192bb9f25893acb
        ]) (by decide +kernel))
        (br 150
         (chk 9 3 2 2 5 19 (p512 [
  0xd5658e0731908a6c044bc1449d034853182a0224298c16934523a7aa744c96e405822dd2f29252f966aec5343269a8e8d730d1d5bd653d7e8b521c974f5f319,
  0x2e34d6a5255a25c6b1ccc15bd14a492e5b8aba4e5f698a3d054930e06ab28e6095769ca60a2c33134d7d494a38c35bc0cf99e855c1481ca481d0450a8e5bb0c3,
  0x9a4c51d23acf404935ba5c50d014b90350cfd0cb81a034d1531d23ad39b898a029715f9bc0cd3a284069b214c4f94eccc5b92e9385bd0d5b34c989ea69936970,
  0x29294df47ab273d15fbba6e6b97c609374a60aa18185f1534d30602294cf32c306627a8ab29455b24cb2f942d390860b2c5eb4d210876585e94a93d152969c15,
  0x4b196a60d6e02414b52f6566570349dea3edf2cd28e498a9336423069f19a7713729152aeaae0a34ca18d3958d734d570593d5c9897d27ca917a64a4da66795f,
  0x31a72713590a624069226e5249c986798a51d4d505ea7ec0d427c9292ad6ec116a32d279b9a65353134d271276996e93a29471830349e5228ad349c93a5281b0,
  0x6f0512b619ec4ae8a4ea52cf082b2c9bb1a573124a5b8ce3f8c32ddea49602a5818a3c1482a0325242a169aa449c43937033f60a8089b8cf035be424147a9870,
  0x949924928f25489274a50b05156a6c04a389e29a52c0d364f9053f59265c841ae69d252782a421af05ad8af91d65c0d9e1ae1ce4293c1501529f2b52b2242a4a,
  0x3f4a3cf4a392949c
         ]) (by decide +kernel))
         (br 102
          (chk 9 4 3 2 5 18 (p512 [
  0x2899c15969590560da69f35e4e15a54972692342ec9346adca512669899524b95da7ca68a52572969ac45da522c7055644ed356234cb12753e4cd4552c064297,
  0xb9374cc469f2a2cd42257da49622a495a7cb1a291e9bcc60a3ec6992b3ee9b1d3060216b05404d32029d15a54a3a99069e3c87829feb110165a943fd6758d438,
  0x29c89d26280822d1d33514ff405768f21ca28f9265314794a438cb498479264eac4a52f84150ec324f267f9389b163939fc61a1c61abe21e9b012de42fb2729,
  0x9b8b17e8bb53490a674909f21d834101fe62add8cc1659af3726eba94a58c7ecde628f2aead8bb26d83298293114aa0a5240d3398c163aa128a16f3334e622ee,
  0x4619765babe26f03469a7334dc14103053d56216e9bc14b94d8d3414bf96f21ad816256c9d765bc15f212724c8765890b4e5623d37053e54ab5129989829596a,
  0xae4e1859ab053190aec98a665ca6f5b0ff938d769cad3e1627718303182d323cbdaee306ba56643291475dcc1b1cdc498da1e498c0cd3448fd205820cf0352d1,
  0xb754cc4a5498bb2dc8187958a641b596a92b498869b2e4ea5478a524c6f24e81962c335c44a56b74393149d3326e379a67f28a9a9fe5b8d399a864cc58d33c39,
  0x129145495629ba52a0a252724a7a9fa2a4fd4dd419889935cbd60c0d1d2947c962102b10b75dd6c938f2f91291e537176b9588
          ]) (by decide +kernel))
          (br 96
           (chk 9 4 2 2 5 18 (p512 [
  0x3cdc61c4455cc493a6e7e92733ca75c8d317662d654355d74998a3a548d187114c5fa94d160a15682cc5214445be22fd2d7377a8d71866bc145cd8493cddf33d,
  0x67455760a2bf632653304dc453a82bd6421fe952d4891727fd0d4726345105acaf26268e4c55fa2a92d31965951169cddfb3513713755ec6a1d152188a062e49,
  0x56a6f290ad2355d82d060687172988c3294daaf86d2253359d739389d41451e57277a98a49c679274ad2a5d90e5648199c64889892bea982cc5fb45256535472,
  0x6bf396996349ca5574998b54dad695263059b92b14f2113129ebaa6a7229e4303a0bd48ca0a585864dd9e2864de9b05466661966184f5394d51d130511252a64,
  0x34d9b93749c99a495f24e90d542aaff584105528c97295829615ed354916740d2a276aa90abb370a97f92227d374ab1662fd2b298a9a5550520b4d4ad331112f,
  0x6a9d594c4bd226822266e2b4489726bd0490ca68646499a43311a48911a26cda62aad37a6c0c5c854c14d3a38a6973274ccf9a19272242ae4f11464939274163,
  0x50499a565ad3455d2ba0a8e94d7449e56b392957c99a0a620eaff99c84ac9592a652586ca9896f2b45
           ]) (by decide +kernel))
           (br 78
            (chk 8 4 2 2 4 17 (p512 [
  0x70d74851d7ea269a2d51d52c04b3a7a2b71190a06124889e4a515b52a6321aa86194b2114a56d2b8b0c3ad855cc6067eaa42b7596b99eb59bbd428e9ec6576f9,
  0xecd30ff8897a99c653e34c9092ab921c9b9a8c19ae7559e3a2549f26cb521d6297058a3ab935cb390e90a25fa2b2b393390bf5030fb465fa90dd42c4877ea429,
  0x5e972d729da628ebb4ccd37d87d2e4c533c58903484ee6bb4e6f3111e5366e4f49e92a7daed27888fb8ea241a6c92664232d0e44488c851a40c9092ad32ecf62,
  0x16290a6b5b40d330c381aa43b8ca9aaec4457640d274ce322ed272d4de9b8777db3c46942998a1254ab5d93d264c99427d56450a4b4759c
            ]) (by decide +kernel))
            (br 90
             (chk 7 4 2 2 4 13 (p512 [
  0xe4b188a66fd1497ea4b0314e2f8d77e94292c869ad312e479564d85593f2b4f495a06a48b190a674d26a99d6c51d3d90bd5a6a529a172bbb18f211933aee4ef9,
  0xb9ba99d762ed753d43cd34d73fa24a1a923fe3249df69724e6ba3a7a9453d443585954f6823f66e415550218e7194794e61d5f499e59f03062d1d492c5fa4144,
  0x5b8b127cfb0de7ddd4cebb17a678cf1f6378
             ]) (by decide +kernel))
             (br 75
              (chk 8 3 2 2 5 16 (p512 [
  0xc997871ae65943273c8b11625c997054045b96228b4d3f60a95136658aaad818ad8c92c52a1d51b05698b10cb67963034054a29a3252644aacd72c495addeaa9,
  0x4dfa414a08cf82a030320a98bf522254ad0ad235724d89b368bbbfd3148b4c4a95711b31565a6fd2ba5545cd153d6997da0bd642bb16e3ed2a23561514ff1925,
  0x7fb24cb7e8a57ac845597260c99d3482bfc51572565124fcc5fa4e49f8eac4255a69a846ae4f53ec5c9fe9b2ee4e5fe3d44b2b6ffa693317c2f12af59884b4db,
  0x330b2a6b57ada9a4f8755384f8d7574cd1229ab92b67a22459e02bd32d2afd14d5c97a17a27d03a6c04a74ace4324cb568ad2349f4a855b24da3252235d31264,
  0x93cc55b405
              ]) (by decide +kernel))
              (chk 9 4 2 2 6 18 (p512 [
  0xaa96062672105cafaa2c860a62a72890b1c850324a8d4acc5a6a3a25646c151d575217acc499aceae87529c8d5752a225ea56d6c5149f93a8e2435d7aa95a6a9,
  0xc9415ea32443c1501314629767b28a894dccf4d09097305c38a6a8ab3a8ea0aac46875285fa415377a937928fd62e1cf226f0528b4d5f51db1cc48e8b74dcce7,
  0xc505caed1b191723fa4efbba8cf105988d730cfb999fcf2286a292b4951d5169294c15011458291d5649ce1cf319073829fa242a2c15014494547467bf5013d8,
  0x8fd28a2e4c34a95b4d699ec2c4b906d29da6952169a2c75f3ec828771fca74ab4dfa415eb3190aec65827e0a7db3c4d9f658a2576224a735cfe1ec7321c912e4,
  0x4819274e458e0afd989f33d20a4151929c3ea02d37e90524e5b9f450b3e0695488699eafd2920dad34a90a16e4fa4e7d99dfa92d344f963819f6cf0429eb0533,
  0x9aa2cc53323b398c8d319cab2e5f6951f61277c8cf1bcf933c14fb466c655d336996b133699f7610f5a3d16633d7e9354c4a4d0c16e62d32063f49398889add1,
  0x5ab928a1fed33ecb999830d5d4729e6a9b1fe3fc36a337533898bfcb9262449dda62e5f6272d33d556b11563396751c82939264b933cc4a720629e0a8969858e,
  0x27d6253bf50a504215fa53a43051057ed6d22890a72c60a49d331264695b213d522a52622836740606588cf16e3493e29c9f3799cab34c2ad273b94e5bb0c429,
  0x9ec2457a6294ef59c85894f05132588a72c60a953d6433108da6a7a2acbd09b6b9ec53936b11629f7e87aaacb117a4c5625bcd7829f6fd3f898c0d11082a7d7a,
  0xab3149f284b3af44d972b113e19cd73fc85031278294e99864d724fc153d0819e55650b143f996428ff4fac43998a5ca9dfa4f5673149eace62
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
     (br 135
      (br 83
       (chk 9 4 3 2 4 19 (p512 [
  0xc93aa39e82b74fa3987052071d9491928c51b3e45b044d40d0e7b25290a4a17a4867a5dd149eca66256c28cb1a2a07194a5251257ea0a5ca524a63a7acc6669b,
  0x969e424ab24b4f588b930cc718e61a0a415459894b252b62e54f5d82361c7415c9f39986bf998f52662877d56662c3262b997dadd3c4c5fa90b043994b29f5b5,
  0xbb4ba2c9391e508a5d154fa48c3989471774b1775b9e9093049994b3066251693350c1a5a073d628a5c264a40c45a07338eca45694392854cc490d0d036195b4,
  0xd3c263274e58e5aac48631452a7490a4aad8388710cb72ecaca6a50c1c5d93a2c4a563972770875bc0e6621c93aec7e96a306f62acbecc4f95d90cd39e857192,
  0xa92b0c7ad3c478e605c9c52a1252e4ec5a38a5cc5214945d5095dc743f8b7d0d764196a69c9e7a0d398a0f4716b3d1865a9fc9758aac2c4bba5ad6157272dc55,
  0xcc58a62f53ec798b17ab798ba5a062f68643a3c9c4d5434e9a6a5931242b7d2d330de92a434361898bf4adc7525a78970732bae49f206a5d164f3d272484849f,
  0x1313e54b28c9aa42929bc7f0fea1a064c63a8cccc50c4ec6666a3852d43c5d1d5b4651d8387cd1d1d34cda49521449cc8c89550d7334719a3a3a46547add3
       ]) (by decide +kernel))
       (br 148
        (chk 9 4 2 2 4 16 (p512 [
  0xa65dd6c69a96131114a24a0b4940e7a3e4626ca9baae9c909668ab54a85038e95515653df6bf4dc4e860aacbbadcf4cd107559761775b9e8adc74cda4c165ac5,
  0xdaa596d5cd654cd4b50c264a29eb6dad4b0faad414428c74e95a675822bb099c8bb66a842ada65f8c3415762ecbfa5d5c60a0a88d266a1165dd2c156c134c2ad,
  0x7a4742dcbb9f9a6cd262478d35099608a63b351d2b6660f6cda5c264ab116e5894a234236630905b66a6f030cd98866cc612a152466a4e84d760a176cd29ecea,
  0xd34fd0a56840a14cb4e5f34566831eb6424d3658d320d16574cd22d52335212a5370527e32e6e4e8e24273b1d528adc24a5976234d365a3aa4a06cd4445dc16,
  0xb2d285f29d1574cc9551612575312b68e93f4769232e6f212ba4251d46aa60a4dd4941c4c9094fd064badc6984299775338fa8121241cf9aa8678293f4256f1d,
  0xd334975bab42636b9fab64f54930d6ba58c94249b2de8f110b73260a56c9463861c44cb92a5a0e4aba5a811967566825d969691ecd528bb30c296b65d8a53363,
  0xab0525a60a849b4c9474fc969494c60a84a3499a7e975bb344590552d1e3f98227e6f908e224e91305091f284c755631ea3c1c974f43365af9465324fd0927f1,
  0xab50a450916e5ca14c120e93a629913260cf45b9074b53d4293d4c4b926d32951351bc96c24f9519364b498a
        ]) (by decide +kernel))
        (br 173
         (chk 8 4 2 2 5 15 (p512 [
  0xb6869fce63ac50bba0a321ecc71365dade3a1965897632cd31394dac4c59b94525d8e2ecb15bc771e1962129fcdcb7172bb275371db588eaf7672e25bb1ebf33,
  0x145161266d968e4154753d3faf8639054f54755bd682424fd5153d5042b96e52bec88834ab4fd1564494b11848c74fd4fa4cb49f9432eca9295573119a6396e4,
  0x65a9f314e5098cac4506ee5159f9fa864b464c8490dde8e28f2d4769e4c5091a666a631d1498e8cd0b962622a0a3ba37ac849893f50e3a90ce5633d28a529375,
  0x324325f282acb7517f43c59191eb854253fa2cb4b90b92fd09559324c4be10555d15392d664cc6ee2e499275372115566aba34737575ea15cc695a84c1d31a28,
  0xa7a6256499
         ]) (by decide +kernel))
         (br 63
          (chk 9 4 2 2 5 14 (p512 [
  0x1cc3849f232e4e24f4fa2cd434ca933469be53f9ba4f1d9987c94a19a5f9a7314fca592d1c32eb2b5a7e52a4e4b8d32fcfb32cf59ec746696a3367a69c85629d,
  0xbf4dd145d9a65a8b52ed27a3aad02b11094c57e7a99a45845c264a2ac8b9387dd1c5a9fb25147271567dc767a0ee7da6d7b32c424f5468bd51c9422d87270975,
  0x4f576105669165dd1d972503e59693a0f59444aebbc751e26cc328cb52fcd31961d97e92cf45a9465fd1c334f53c916212889eb475064a34cbb30cc52963a494,
  0xd0e2132d475f73d55b14529ea82a82648cb3ee8e41c9b4fcaec8527176939257e8f59096a4bcf55651ca385b669164c48533587454dc2fb2c26d9a1554c68f45,
  0xb4b296a3bed865f87a8f93f51d6697e50e7abb0f93d6ea8898251cfd92d2c26f09969118ebee8a286bf4157b20aa5c9c41d3f8494b251275d96aa3b4630d060e,
  0x60daa925d93330a39393f296a32d57a64cf493a0e293274b4974f5029f2422878b53e0e61a4e424848ec5edada33ee8a30c8eadf2751da324efb9eaac8e99a19,
  0x5ed552524a98a436b1f69288283d2c4d88156813e2c9b0fd4649d8
          ]) (by decide +kernel))
          (br 158
           (chk 8 3 2 1 4 15 (p512 [
  0xaaac69cdd4510e9ba8ac19384de12ab5164a5ecbda4a6694593945494cd49c374726b335294549e624dd45116558ab49d7651493aed3a66be43ee66a54c63ac5,
  0x3450cfb93d1df24e5210975daac99cdca1d15479f8cd4652114b28cbba3a0b459891d495212743d68e5167eb526284b354ab10fd88a0a9b89d414f560a824d49,
  0x4b08ecccc9a2972aba6d2e2b21ba74a32ac7da869f0c6c113e649354e95697060dce8e5263b454c64ebb20a12784a731d4444149d8e9fad314ba2a727ea8ca2b,
  0x24ea59f36f1f27a9971d172a2aee4d827f757da429ca4b730bfa1a076fa394328d1952d332eea3cc53f25ac12860ee9ebbaad6e283
           ]) (by decide +kernel))
           (br 153
            (br 77
             (chk 7 4 2 2 3 11 (p512 [
  0xab11023385e9625717530c363253f304aebfa38570f9496eaac87cb34cb28e6e5cd1cee3d44d54241992284f54fda65f8d340cf52fcaf474389a94a9bc752e9d,
  0x51982fd2fc3b97e51d3f5b9554bcb52527f1d0978eae4a09f24b94553c8126e7a9533106995cb79ba8b3f8e87b1465da064
             ]) (by decide +kernel))
             (chk 9 5 3 3 4 22 (p512 [
  0x2a0c32cd36391d306435a9528b16a98bec4dcf58e8d323acd219ed621172d0bf7d9170932c5f962f50cd2d5967d91a3d9f249d2d7acd41dcf57c92584c753aa5,
  0x47c5a9e119526dea1e2d4fa2aee5a5648393f5d96347928c353c5eb14b12826297731206515773f8eadc30542819ea9697b8e94749d1d19a9abe5f61a65d509a,
  0x8ea74a0a5a829eac50c35d8bb3d53a890cd6597e19a7ab2d49a293ab1408f52328ecd44d5ea3d63a8c866cd519a4aeca08bb2fd02b15ca7c27976a09823ec565,
  0xabebb23abf58a5c5049d0be6293b6b0f965a827d95e6e25c92c9c475274657a5a96725d275d94b3ed8a25cb52327aa5b07232c11cd166a12e5b1c47ea5a7a931,
  0xcc7a58839823b18a588c126325b5a96c7043b5a8d16514fd4652d7da1c388c7264b90bd6695e4eaf8992728c85d95d1d1ed7a46593354e9413ec7b08e9ea5793,
  0x8a322ee4b4707e8cd04a28c72e6622ee7f1d588628b12ee0ac74c8bb17623007a3a3d86a316a0be619744ea05626288487efb1ed465dafc20ca19067b2823daf,
  0xe4a09834164a18f313e63af558a2c3141de129ca82b131eb563865c9cc319c8b20eb52a49388b6191d65a7461b151e8301c902791ec7db4c3dcdcb93b8ce0bb9,
  0x88d9f475035d996c31cd3a2744951d3c91d4eb0d627b1863d4ae64857152568fc4cc0d1e284ee176c331d8a324649d53a23acb52450d8e81996c320a8ea06a4a,
  0x2b8be9f8b6b1142282cd2ecc317d0958947325094e8a12c4c37cb2c20e2f4978b30d7618731afd2cb2962a0a3a14216c5f2baecb17c8bb9fbec2d952508f9046,
  0x1cc992e5452f49393261a7430cda2f877849fa1734314df295132618a9a28c35cc14172f9
             ]) (by decide +kernel))
            )
            (chk 9 5 2 2 4 16 (p512 [
  0xe5f921494be1465f9529fc9555206ee3d4f9618334f596dce062fc5fb1c61c8525a18f55ed1913a9fa12426323349b99a63cc4a54fe4b4b3ec21e42a7d0d627b,
  0x8a9397b84ab4bbd7642b124a3d4995fa0619a41521b594681d14ee24b6b485031cd6e19b312ac894fc516631909d5499a0cdb3a436ba28899f94b2558a6c4651,
  0xa5d14b9a0991a4955296186cba2cc5098c909335410ca69a12424cd9b8a93268b311ea2dcd345a94b99773f928fd49d594451919b074fca2be6722f783176cd2,
  0xf4b40e8a325733124a3e5094ac651e4d4a498298c9c29f455bdf72d20e3f53b25132b996e52e132151aec1ea6651265b1c82aca5c6aac3a9745988c5b34b8b0a,
  0x5a5919b3a549a95d8893231cb732613211525098e4093249d3142496bd51a4b5f3054589d3e4a1a7ec75142a67e275454fe96a1c94606872724e96b323356724,
  0xb50c849fa5ed2d572504aae71624b7749c7ad3e8a4c493987214fcde2e4bf3ece60bd83d156f1092747617d31398df8ba59253d481a867aa4a0ef2716e63a7f2,
  0x2865fac6ab05fa953f33612fb0ae3059915c48a64f9296518cd28c36a5638cd2634ba2c9c2de123498611ea3414c70d8ae20e4155228d7f6
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 147
       (br 83
        (br 148
         (chk 7 3 2 1 4 13 (p512 [
  0x12842b60a9eb1582424f54eaac8295a15b0528e222ce4cab49ebd4c99089e914c98caec295a66baf65ed095cd4f50d56414ac92f5753c7ad3484be456c65771d,
  0x4653d8298ad34246990163a7a2c4a93054135cf95682a5934d4f5ea294c10ada5c250341d8a8b24288a12a5909535ea62890a13053d58e50d1
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 17 (p512 [
  0xa67ec469a3d49aa4311424c3505832b17a32586a0854ab31110554c2460af512426f7310c1829732f511a283adcdff19a383d69ab2c245da927abfc82d167b4b,
  0x2541998c124a99859ecb115054d7ed147ebfe324d41146658f5799a850152482bd47f98f4126aa2c464248509186c1294828f5699fa84c94828c7808c7679571,
  0x475225727a1934141666ff1827c90948475514ff9e9bd2ebb2c6a4a8a9a87fcd6121ea274ad3f68a92c448398e3f68a7fcd44b9fb418087fb2e3fcc39aa4aacc,
  0xc81a866d828bd5190c3f60bafa394134c82a3a8c91da2be484a42b1cc4829058ca42c19e89ac850520a90aae0e0f590a0b07998c94043599288879325721fb41,
  0x169b05560c9aef474761280b4cfd2025a4c14c60aa0c0c8eaf481a4345212ff95cf488a328291d415f230411260c860aa0aac82a92d324a24ad3464c9908c92a,
  0x2c65823f498a82a694b05242828c131d4b010d398ac68eab282414f9304fd3fe325dcd78e8a296184a0d73bd89723a7aa427ca0224d7340f36d33f482a324652,
  0x241a76b50cae40d0931e4b67cccb48cfa1897014bcac4263a31e865e91d2d5f226b095284aaf76350d054b869c7535909fa12e7ca548ec85354e89aa0a56b4c8,
  0x2b4bd2761260d8480881c053369d16b222c849096390e548c761a0ca297256a4a4cd4d8eb4d620b9c5ac24eb4c69c057310120373639055cac4cf90882c0d434,
  0x7fbf482a3231c8cb3c67bfe66972d663919414c7484d728a63dad06b1961b9dec33d6a2e6cf7f8d35c8d333e8a14a67d1d9b1a733638c14755d808c929b05105,
  0x1471726291d3249f808a599b4c41506d701181b3c6b93aa2945488c7
         ]) (by decide +kernel))
        )
        (br 81
         (br 148
          (chk 8 3 2 1 4 15 (p512 [
  0x598e3f8c5a9e93126c730c7f37dacfb558fb3e66667c744c53d8287da0ea13e65a20e9ec152d266fb8e9053ec7dd9caaa92a120ecd9084c5430588860c1632bb,
  0x99314dd828184c54935b4c8090962b06962038f51d5d16530e5aa6b1434e9af555c443051624ca52c4ad69c6434c80bd50326ea115319b594f7d8c72e64bade3,
  0x7f2e5ea55cc335cd350aac53c5b22d5d2b60a34e7a414ad3153d55ac434c33e0a69cdd3db585648945cdcaea029ec26964050727af5558a17dc8490882cc5376,
  0xa94995a30da64dcf534d436b0c362bec4b4a1619ae22d9f4b0c311a61a068b3e58a314
          ]) (by decide +kernel))
          (br 163
           (chk 8 4 2 2 4 14 (p512 [
  0xcd8542fb18660a82468bd7c94531d2631c639865aa2d9e494619f301106cf4e88d24aa5558c75bca92d45cd147dbf431d4545c94ab588a130cb9425253e57719,
  0x1a61e054d2d680976c72e612414b526a82c0642414fd06b8890684cfc7ea122fa433158aac4e8a4a958e589722bab5e2d614f5f234cab18eb1458d3244c353c9,
  0x82a2377698d320d21a08835cef641484a852d19e6998e2624ea02d333f1711a5a2c84884a3ee662d210b931e126b37aec7e94a618b9186c1296022e576404415,
  0x698889624eb4cb592a7b61111a293a6b8d75c91163e2c20ccf4f4d7b99094448313188cfc
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 18 (p512 [
  0x5a97371a7458c849b4c6997667d84829013eda7451374997a8ca073928a7ca923ec7dcdcbb84a06cd8e8d33ec5269a698a4c766e5c9630940d191ea9bd06433d,
  0xda727c9bbf483937b5ab27ec853547683330bb55aae19e5da4d59a68fb0d730d6252da367d343d4d3459f6a4cd4698feab9b8bb35ca52742ee0ab90a6c24fdb,
  0x52cd392d8612058d569a9ac1440e0b253d47d9a69d0bb4f98641562b919f37908b5cdcbb2ab458c8f50fcc59eb7b14f294bda6bec7d9f28c99e464cf4baee3a4,
  0x88edacfb52da65ae073f23a8ca0627d4b46483c76ce9712d88a322e56af9176cda0c0434e965d937157b59f652ed22ecfb638c14e4f55cd347c8a53ed8f351ea,
  0xd82dac067996cafd88d2c3e63afba286b06b699fa2cf37415576b025e12cf9b97233e8b4b109a5a0abb23afb0fe69a0a27f6b49905429f7219a94b2ed6323a6b,
  0xfe3a90dac4b4d388d2c90b36a588325aa59ad8e6baac3352d8ea22bb3ee7e594ac916fd4b6722ecabded591a6818699863fa1c9f5597624c52c64bb5563a4451,
  0x865a52d6f8ca74b39162d7194b5fa2630590d1441919444888d731ed68b7ecdc8887ec45168e96b16bb9aaa9320c7f558b2a4df61fb4b0fb526c681c765a33c0,
  0x9fc250329e989318c96352e5a4c6d6c70bb2
           ]) (by decide +kernel))
          )
         )
         (br 79
          (chk 9 4 2 2 5 18 (p512 [
  0xd282a68f9415a65353184aec212bba6ad4b5a8a5351d5ab3c275a680a94a08bd5054d82a5ac18c8cd26ea58d3529f7352c434e9a679eb1d14b191827ad06433d,
  0x6b9173741b04d325669a956a0c51ad83352923e5634d3fcb0cc4809629755884aea4ea72d33342eccb3e4898493782d3467da635d6aa526ecf8e8b4a9a98af4a,
  0xa5a5a162499eab599a7612cf0c59b85dcc4a5334256d33ed8a67cdc9d1feb99a8a5bfd55414b9172b117a9d33e9a4dcb5a56b0d2c16337a69765cac2829fe970,
  0xa8a80d2c2f493accce3252d2d4146ba02999271909320e0a8cc845da669ac752e414b5d2c21d83a68b58e8c4ad51d80cdc304bb9989ba2cbb52d6a534bd8cae4,
  0x9335051f6a2a0b9f698a2c05055a8b128b055dbe63a404153317ea0e60d052516a24e8b1d8cccc4dd4b2f6220b95ac45254844d49390a8a41cce0a20d4d11696,
  0xab355652e83aee1220f3516a83a742e69ab11254c6ca495619a93529aa5c14b55c9074eaee424acb94dd07a0865c14bb212fb0d384a9469a0a65976971a6f510,
  0xe49d47483cd45da05969726a2565148facc159a5aa9482a020c169997351525a9a65cd349a96a9d26a8093ac31f6828d33e482cc5123f4d3608ffa58b93fca5a,
  0xe45aa6e7aa5a7f884d2d599a8f5909195be0a66b047c8bd69ad2849fa243351fa5ea0b113ed82890ab3e48ea2284aee861fc9aa8288aec84a2296b4e9695888a,
  0x8ca5abb152ac96acd0b18ea0a8889195911a58bd5252d66b
          ]) (by decide +kernel))
          (br 75
           (br 93
            (chk 8 5 3 3 5 16 (p512 [
  0xead54532e96998fd4f46792656ccd0726480a529e96aff2b30927a98a96486822b4c194a460a2d4fd0f999ac669ae49ca67092c699a7a67a463a424794f65b19,
  0x5aab2729f9f29929afb9487c8f92bd0d013fe665650167846a9a7fbecb5212aac15419ec744a6969e98b8299a3344c99b2920acf8e92988cb47f9221233db589,
  0x9ea639b3347e99b659a9051eb293f47fcf683211fea4845bf5354160234c2e59d56c1653112827f83360a69a075550e7e515f250df619a84c147a880c849d425,
  0xa66ff9ecd45567a829055566b5927a56a66658ab2c5ea4e93134d9b29212a69322f73320eaaca48497266d660a089566669ea074d7e8a1163057a93d4c4379fe,
  0x1f231d626593b3313f40dfe69a933d06faace4b28cda4a625d54927ea5
            ]) (by decide +kernel))
            (chk 9 3 2 2 5 17 (p512 [
  0x69217a8c732e3aa520aad0d32a60634ca9909434fd4b2b613010a9829ea23cad84ac469b065234c41ca58e869a366a4d5ae2f5f30118e59d4b2c5ea60ca53aab,
  0x95d15a665a5a7ec749695258d2d819fb190c72d4cb8e9079ac84b1a9632c8ec1d3f3a8d345c240cb43d962215c69a34f99ab0488a824b5f29fb5e021523ebd44,
  0x9ea02d3958ff080cfc7a93f5a9128b90b1c8393dcb90917b0599b4c1ac43a0d9efda587ca85050bd82899a029ed95398eb4cfd7dac42431d6987eaa4b540d2d0,
  0x44509414873fc7f90f33639052531127a7e9eb090f3196787eb1ef650c8f2ae50d57358973310e0ce692956a4443cc14a914b1d45b3cd7109416ca416ae42505,
  0x5594a6321ea8725484be47cc045cca622196cf34c2666e7dc84848cb2b5a73d2664cb349092133473698cd4859667a963a9d12699a7a41466cf533848a5415f2,
  0xe9fa66c048ca56cf5693550484c74234caac34d0d3598494d8c89ba8acb5ee3acf5acf49999a8088b52c79678bd33d9633c67b24849037e9ea4d56a8d90865bf,
  0x112565b651f298aab334a63231c27f09828b53fcc72af3790cac82a028488b2864212652c142d4ad1260a50c8552cb8eb3c11acf485193e4d7609a620ad320a8,
  0x9491ab2856c147ea9ab52a50e3cd2e1215b2915aae9ea4dc45ad73f7e9372bd944c5434a60a7a89332e6a8d908a53f463a02949970996905296909093e48d829,
  0x829ae4250534d2d568a5c4529415522344860a7eab4b94c84aab57a13f8e90e8b114f92d20d71d416ee43b2d4b011823683e6965160b657e8a6a6a9493765c14,
  0x2642a50952ae4a1064c251169ab432e96aca42
            ]) (by decide +kernel))
           )
           (br 82
            (chk 9 5 2 2 5 19 (p512 [
  0xb1f67ca2280c74f54e884d1c18e47d1e0a669eb5d084c455d92a74639039b8c724333829097ad342568f65cf48c87db1c63a4d038092133cf9998939ec756ab1,
  0x4d34f4f50d35360aa9428c740434cc782a4b213e68a29b210c331e432918f47137474a5973aaabb2951e0a69c24658c341c044ce3a988c39ebec42926f9668f,
  0xb523ad7809012d46289d699f6c324df2cd051eba243334fe9a1a68b28f2b9294d7a96b32c45becd38eb1e120cb23d8f053d423cc784a434d18e4590347c75524,
  0xa5ac053333ccb9b9f6c72530334c3ed8e819a69d8ec841271d948ad1371fd1e7f98e43926c518e65a76125651d1332c32d2f4938e89330e430501bd3747b1e3a,
  0x6a90ab20e0669a452a2449d35c4147f2ae1269ad67b1d2ba22243b1c959969367a0240c4c52661c249ec064a2533d7a89abd519444ab404c34e8cb336264829e,
  0x992a0a11a61c152d13351e0a43c259e31ca934e522d47ca1d3b1927e69a8a15d4cb148933d524ac41b3d4d99a0220a3698a80a66c7266808ab20e062667aca5a,
  0x14f94382348b9499661c24c133d2a80c44aca0a212cf51c8490182b0cf96387cc242f613334f5a6424f94f53a524639570944480be4829a56b2516aa589ead4a,
  0x27050cf63a1c21d8a15ac54cd596398631d3af9105558492a4c70a14590e639536125ace9c4c16292d304a98099695296a19863048534d5aae94b32e8e0ab69b,
  0x46b4cb51fccf18e37906266c72d51e262c71a6c308b23d8e61a358a34cc7285
            ]) (by decide +kernel))
            (br 158
             (chk 8 3 2 2 5 14 (p512 [
  0x51f294cb583190b52ee127a85e8912753955b4ca291e527222cb0982aec4ec65f21a6ab1095d9a7051a661977559f82c60b732322424891eacab49d84ad59f1d,
  0xc32ed3a2449d7cb0557092121f3475054d5e95a3ed291fa8f0fda2a533115a4ca5a4592622c951e46f4eb3d765dc9d176b15d52d5a94d50467976405565a9330,
  0xd319e5e9a6bb27e67ad45a9f636a75620eebb11eab922244b12f5764ebe4929fa9f9f24e8f95d4ff5da534d12b459f2104575d93b3110e315012925e9d51a26a,
  0xf5183414dc3b8cf6497233cbb09321d9e8d5a894a0a5eb04609761769aad4c1468bb61b3c4152d5d93a6499af956893043b0d2a
             ]) (by decide +kernel))
             (br 85
              (chk 9 4 2 2 5 18 (p512 [
  0x166a7ac24369051ead34253f8eabaa6c84629ea40d6182cb5762124ac1c21e128eb149ba62a5a5af50c784a32f94e84b58f09176628c52eeba1770996c158329,
  0x9682b4e12404acacf1d18e69a0298a0f055487c94ba6c2496c75ea41c24ca92aad350e0e44c1463996f590882c0d3929a4151d292771bda6a915a41d3f8ea9a4,
  0x5db042630563aee618955d93a808b5b1501a5898a4ac735ca69fa8958c246b98d3f46ba2531589055dc867f4708d2b5a624d3106d82a6ac52024998b1d0b162a,
  0x1fa11a697f82d65b054d612c56092119322da70524284909aaa334b808a4a56fd495051a66b97261a04829fabd1fa80a925164a8925a31dfa4ecc434d8a5c986,
  0xa15263c1447d1445a125490944a54bd7e8fd212bd928fd424a97aac4638895488f1fb6b52e12c51f6698d32edfe2ecc54c9969d98836c14b0a8b21109828f27f,
  0x99a97ac113a478952f49d96858c46722f52d4756a25a3cc4582f912588a06a7a923d505525255893a414952c4c3628fd4e52d09982c65090995960a7ac846597,
  0x3b9d4752d25a871254756a4752ba2891969b4b3a25a67e8a4d64a5ab2bb848ad3f47ed26424749548490962896bcfc1867aa5b4b23296c16224149d1eb2125b0,
  0xc69af4c7b061095895c6f21ca2c16d74f23b670c35063a82d0d2d1775d90e5661263a434b04c9f4918e9861ccb11f4ee52c8eb1cfe4d5035650e9d2b2589551,
  0x16b0c760ed71d4
              ]) (by decide +kernel))
              (br 165
               (chk 9 3 2 2 4 16 (p512 [
  0x3471555d9a6638ad678cd34c96a9aa92e445a5a679ea64aec8299e5d992cb10a5d6ba568bb7aac6122a42ee1269ab55d1a634e9af5069b0e5aa6b16222b63329,
  0x3c4cac5110c93fe12c311163a8a4258b98aee42534609f23e562d34242627da3c875c9314adfe2ec5dab464aa463976b1a2bf47c8cf63c947e8cf404c3a2cb63,
  0xbb8c8b1485073fcbba0ccc7f9ea61867b1d1e2857618e54a3c96b0d062655531443b0ccb32e5164abb24a5aac5a61f6fd2027ebfd2d099d84b99893f92aee123,
  0x21c5dd7711464f9334fda0c0466845ab2b11373fccfa6a6ac311eb08a4cd5febb848b1404f50a14de0a7fa6ac30b12f8ee55d3529ac73faee4218663b3c67d14,
  0xd865da5b091fa929ea31cfd6193f5dc84848bb7c90961cd45e93230c30d1ebb1065d9525a8c32d5824b67efd888306127ca0e69ab45d986495f29d0d261c866a,
  0x1454b458986a941496a92ad264638872c47d2f46ba2a5b194944a
               ]) (by decide +kernel))
               (br 88
                (chk 9 3 2 2 5 19 (p512 [
  0x4812ccb43509928c8aac15192ddcc8ea0a262cd49b4d772926e7ea9282a8e949651335097a49c75197c8a114963977099f8cb5047f98e8cd1ca097afd4a662fb,
  0x953349d5ca2da6bb18e29ead274a9242475a634dfe48682c71926994782a4ed6c58f50d3504ff20a93639863350f071ea82cc4cf6589fa8705505190c790a068,
  0xf969d1c267054644ce0a64a2466be51e223453fcfe41c4768a92a42a09114052151e7f050f541602c90ee679f3192aa8c8449fe025bb990524280b350928a7d0,
  0x63b590c983d060215ab930c658d632ca6d3e668735da72b0cb5a9520c732d9311424638876588b24ccbb9c1463a627cc6506197052033f24a3fe0a8912541516,
  0xf50ed73f808bd8414736bab9fec710523d96a967a2c20b9b27f734dd8e26f0554882c847c99f1d14f3e6135923a4c507b5d06663f467863996cd828f98cc742d,
  0xa7aa825060a1fb2120ac1c954156662137a6ad4c930c65c147fb4d1234d7b21df234d414dc83222c304e95ac733487698c341b2c41dec66be43fc8720a69b148,
  0x7a8a1849874dc5ee3d595066231f05212c74481f4ee4319c871fc8ec2602930fe1f5521134d26e67c7467c66662a6028f29
                ]) (by decide +kernel))
                (br 78
                 (chk 8 2 1 1 4 13 (p512 [
  0xf2cf5a9115689130cb95157b594ac6461863976cf22430d5a24d6a3f577256499a34e524a5ea26ecf4a622424cb30cd33ee3a2229fbf42edead33ecacc653321,
  0x87018e9ea2f5014cc17b017cc75f6206c7266bd24cf550b34848c53f5867c8ad3e4fd192284cb568f94dd6b09ac8fb2a49966a1c20dfa33d6a33cf94454d4a41,
  0x498bb5e95a31cbb5ac24618bb5ec047cbf45e8f950c449a8fd18e67b2e6e35976116c77d8f969d9c1
                 ]) (by decide +kernel))
                 (chk 9 4 2 1 5 18 (p512 [
  0xd99856a5a8eb1434d76cd143908b6ae9f633d3f8e95741e5a2ec66c1c4b5095db3c67b055a2ec9099643916cf324cd54c142ee0af904b59f1d534cd5dbd652a1,
  0x646198262b3431d0631d7669c868e0ff4de12c31f22d9f63ec82a0e8f7f90963aec7f8c73250629b099bb3c67a6f190c566a4231c577c93216c95cdc9bc659f1,
  0xc15215dbd5529908b2ed4d4c563828c51fe459765366305131829eb21849413f424c41a2d9e3fc64b1577092eeae941265771924a34c959764a98b091771963d,
  0xcfe423049bb3c4a98ebb0fe31e029b8c12ed2941d317f90748c1430e0a4ad0ec533440d86bd880c1ccf95905658829b4cf262fd5dc948393f8098a9999f1d081,
  0x294af6c312126ec56186b22c84a069367cac4b586fb4384165241443c1e028b3ed9aa91197c99e33c8e9f283c165a1a699c759a24ca1c04cd444cf3f45d92667,
  0xc8fe466425ed6b177035cc7fa539b459052e693959bc20b333f462b1d27376790941cbbc14424c91971d4988c997030bb7fc952b468459bd374ab3d1e5ec5b22,
  0x9127d880c142e90599c1c1be0a89112d7202949fd1641c245762ecc59890525a7a9cc9183a4c8b64849a2c3a9fa7f0bb40cfe495014a423d14b64adccb99192,
  0xcf31467996b519ec1848cb4049381a1c618ea4992b21265a4cc767861a54cf24e52122770da7f33d77211769f9fa608fb7c85dbed2a22d2b4fc81c14fb47b346,
  0x5dccc5aa5a60c04809762790932d9e64ca440d8631d053f92634d67415332667c8febd24d762ec8332d01196fd678bb20296c7465b3cc994a548099e608cf8c8,
  0x96a4cc33e5190bb679f24ad2522c27c245dc651e17641b3d234718a126cf5a9a660861b4cfb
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
       (br 159
        (br 144
         (br 93
          (chk 7 6 4 3 4 12 (p512 [
  0xc6184bc145fb4eb630e863fcc31fea1986f542543290b94b9472dcbe3998655c64a5c5b09383b4caf99269a84a3cc5fe0ee07f497fa02c77d8932d4d32863b33,
  0x2c51d2643ea1293292a6a6a8511daf992a6ab2ada975511d39a6b431265ca8a415099890961909555317fd1
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0xfe022ce9bb1309116c7678bf2853118e49a9a94d2563057d84d96eb133c626b2565652e6aa2fe7b09404cca52554d32d535499553d494aab3720b3150bfe3b33,
  0x554c68f0541c31d0982ca4af9053f483d26f641ed74d0bd8c725d430558d05fe30c34d0e6188730cf64256935ca17fd6e6a33c6bace19aa59692b50d947fd243,
  0x82b0c82a52a528e94ac496a0a35d5567d66122dca699a3d982518aca82f5415a687283631466988728d3ac3052bd505698d3415864952d5ba2e0e2ca3d6aaab9,
  0xc146b88d12d4b986c74060a9eb3c88a0a4259eb11012c58e699272995bec404f566a625b54d262cd2aa989158e162c734ccd619054a4949ae4db3c82a52b7252,
  0xa9688d2b54d4b484d6ca5d1eaaa195550cc38e90941662c795946cf159a4a5a20d49424a487b26c936ba62fd0fdb2a6b2d6785a963119e8aca12c794834d2696,
  0x2a02d38eca45b95b52dae474ada96b1aa87ab5c4599a69ac496c06573d262a58304b5606135b5ad2e16e3a96c6b35c2db0450a02ab9265b90560a2c24b4b25e0,
  0x42c16b6163052fe862c50550c1ca190a18eb15086988a994e5eaa6a8b2b6687ac15494dca0a6ed750c506ea849624ea8461cb45895aacb122b4bf4b602cd1ae8,
  0x5511d398931cc875356f438388eb1c5668b83958d32ad4b6bc046b846ad76d4b5261336d2b5622b4d752da64b58211b052fd2d09d8389d509ae96b4dea187050,
  0x5699ad31470916ef51565f883266963f5a6283455853108930dfea145cac3356e4242ded68b0fa849ec9a99aa4d2cb5aac3fd25426962fcab476b7
          ]) (by decide +kernel))
         )
         (br 142
          (chk 8 3 2 2 4 18 (p512 [
  0xf9ead340d2b414cea9a69a06cd808568b78198f2b678a918ea2ab309202d340e6634cbf17e8499b0116e3359b80c0d335d8adafd590f54058ad3287034ce532d,
  0xf4142adab98e7ecae6e26ca7a0242503668972dca15498f2b5f9313d4b59865d8a93f5455f8aac056b03a08d7282ff5bc9769ccc828c730e12424f5446567e85,
  0x5b53d286af3784ca45060633d291570784ce48199e5a99a519570a29c5314a6570328d6eb3850a06b14045aa06cf28d2e4f4a19eaa6a63035d963638aaa9b573,
  0x95858d7e618cf7fcdc2b49315acf63a032b84d6c6044989bc44ad4bcaca35a9760b5a4c145baaa6b9a64059b2b4c6073d0d338aba66866d9cd7809ea2b3031c4,
  0xbf16e28a7f957565530595a630331cfd4dc29eab9b90957d4121345818c52fc45c250350e5653e6a2f4cd7fc04678449a6c5
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 17 (p512 [
  0x28a3b0c9b35d42297295f9475ecac30e12588d34b4589555f947295430916349a69fe257379496b52e6a82c1d9a2672b31ccf0f927aa597b6152657474d5fb25,
  0x5fa6d6aa92ce59482c0ebe9697ebb18ec1ace5d8bb2c529818f528d0569c1e66284b54142fed2458f64d9772916f3708399a6eff06198ec50a5d96524a68eb18,
  0x5a839a5267851d8a479ecc3548b2a8f5d2b5630563c244a5ea88b4e564ac28e8545adc5b90a81a6c51e56bf0837fb1ca3252a689b97f2b638ff0af97f71a3cac,
  0xd84d1d776308b9b8b3c050981a8f6b17e968bb4d5378482dcbb2ad6b09a3a634b8389ead4f5404948ff48a8a27488a6e6bcf50127a51c9eb3cb14056e33dae8b,
  0xaff35d014c5450894a56e0b75d9569492954c16d64148296aab19e80956bbcd88f25280901cfa8c4e8a698a8d156b19ea02b5a5c2606336bb21211eafbd4ff12,
  0xd6082d94954b3cb18189696303698b9992a1c0d764156908541561be9659e9035dc24564a59770318efb8493d69cb440e13452061773d84ce58a275077aca42b,
  0xae61bee7a2125951656e5651cdc5a8c381834ad6576115b84a07451053150ea3a6ec7678d340e020c3a3c244d93db9a024053dcda870331cfb5dcb42b531958a,
  0xc5274b95f88191667c24fd6b8629eb0904bb3e1281cdd833d18a18b615f6623157d5650181b4c98a06958a141cfb0b5849faa3ad8cdad5a318222f472b53c28d,
  0x9d1825aac3034e4505ea3d6965fa070116184d6caea623fcc12a60631cb71fe84d2cbf09d98a12a6ac5017e8c57ad1c55440a4e120d2468ff12d6309112fd5b8,
  0x414
          ]) (by decide +kernel))
         )
        )
        (br 161
         (br 146
          (chk 6 3 1 1 3 13 (p512 [
  0x580939948cd9ec0c6ba9e94931828437f95f959f24a4669ff058eccc16f57e668092955d3421cff99a024a556a52031181a3b370d741666266c795a8f2123abb,
  0x1ea52d41084d3d8f6
          ]) (by decide +kernel))
          (br 144
           (chk 9 4 2 2 4 15 (p512 [
  0x255c55d2e5fae494a749690ec767888bd435e06a5d84bba5264a3b579e82b54160c152d1055058240e9afd0c7624b1848c77aad431cb54197e5c92d4eb368f2b,
  0x297a94d444b15a8a166a1c58b5e0626b014a44a54d4d61296ccdf69d20a5346bac2b120aa7afa0e1772dce661a9b1d3ecc926705808c9504669695de0a64d5e5,
  0x83b1c25d079baad62b50ab4058622cbb176a59cc872c65dc744f9ea8ead61228452cb51d18e31e5258a8ef54059a2ac6592e4592632d568d19653956bb9ec18f,
  0xa519e4058e8194923ac74b452a92b923a809769bc0e660bb4de3a2ee0a64c045ca9aa0ccc96a0a9aaac81b12a0d1e0e31c80a0b073f54e282cd47480a8e35e66,
  0xf815252d9988b4045097ef5202cd1162c59a404a760cccb18c13351d398b74fa5e0e324a5cb5474c46594b2e73e41d4d51d0e6bccc20aab2c4cb94a22a3cde06,
  0x9508c718f352c55918e8488996ca481d1d561729927c4fc04b1668a116e2ee0267a6ea0c74c94455a30c4f97e5092ebb12e32ac60b0719a12d8ec058e4250118,
  0x498e32e8e87162d719a84a524758e4269231ebefb2024ccb14044d602c77e9015a53166911405296089328f31306073718e5d89f5f81cd8e8d474b58c363a132,
  0xc924ca58c14c5739f1622b3059
           ]) (by decide +kernel))
           (chk 8 4 2 1 4 16 (p512 [
  0x5e1263cce6e2065bcccabaed072b64de6680ad481a569b95b2dc81cc54199883a065dc2652bf20e6196e9583f2dd2b998c54cd7655e5220f014152981b365b1d,
  0x7a4c44baaefd12f0999c147e97afb95855e530983855dfe7d8b3bf4f518e7fd36073341e824a55b2b661ac7070fe67967286defd19e808cf7f97e163659aefb5,
  0xad8e6cb16e2dc975d9aebd18e6b8b531df22ca3fe169a3e56ea113eb38d74bbf5f640c7db1caa8c77dd6c3fcfb7ecc453555849eb295f8f93f42626bd5e52aea,
  0x56503848b59ed5c2569cbd5456397606ba6f5784a8b0581ca428e63b144a503c5ab6a5c1d2b4f6122a415263c0d8b095293d6bcb45b94f5ae065d8d729e53e9a,
  0x53d3d4244f54b67a0218305a3c0ca38b551dfa
           ]) (by decide +kernel))
          )
         )
         (br 150
          (br 148
           (chk 6 3 2 2 3 12 (p512 [
  0x98ea4218b0953cd7a5bec62e226594d486968cc0c556e29099681a96cd296a382a4bb618a1a098ef50f517e9d61aca5db360e7d94d0bf84a0b4f40e3a40e3333,
  0x109484c5986424f590a0b5715
           ]) (by decide +kernel))
           (br 93
            (chk 6 3 2 2 4 9 (p512 [
  0x4152cbf1870328ea699251e069d3ec30d093268a638cf2f4c39ac646997e34c69d14bfa3a0a3d4bd41607250bf638cf2debe4baaf1d
            ]) (by decide +kernel))
            (br 98
             (chk 8 3 2 2 4 13 (p512 [
  0x37d8a2c0d5734d050e66ad7f3d511528a93345f60a66ded8f5b20a53e0680b064c4ade0c84d658f65958819f62ff0a18e95d3d45adc254d0c781cc480d06671d,
  0x154c0cfd222a6b4ccf9033db1caca9a4271e21269c1c5660669a94cf95abb4b9b90929a83d1c5369682869cae8f374f557252b2828c34d6aeb195931c849a76,
  0x3988b6ba83474058e56d3d03f90f37699031eccf63953094054b2b0d730cd3af93d5353a4250733d8e14bacd1d4f3f68a595472ca3269a82c1e6651c8294d5a9,
  0x2c61eeb663c249eb16424c34053da5c0c1cda6638aca7a9ad8dae21d86fb1ae43883d2cd72a6c20c321eb660c24d79b88498747404399873d818
             ]) (by decide +kernel))
             (chk 9 4 2 1 4 19 (p512 [
  0x3a3a7ab3c9b8fd2f6ca0575a986568d72cab55ec242b4cd84c84fda6901514af8cb63d3e3b3381a74819861a6fba3abe8299e48511222a3a6eabb3e56506673d,
  0x9aa3b332a44850ec784b3e56202c71ae18ecd3f4bf8eccc536029c8fd406221a71d445654ce433711163a6e67a67477d8a7d35111452fccda68bd88cdd1d0b5a,
  0x6634c88d2ccd484668d330a227d1ea8491d66a3c83b263e469c668a3e69a51e6a514669866b95f535315fa34a2dfe3a1929ac2501097535313d46b1d63ccc16a,
  0x6422fe82cae4a1212691251c24a7c0e3ac799b3c1ecc7848cd19a8f109a5aac63ac68b809653e47ca434b17a61863d2e4335296639963e5a614a6495b0990d36,
  0x69aa22fb29aad890a8e80bec61cad8e1ed470916144696b1bf66e41519090de49a4752144ad4243378e9478cbf48e8acc651da2c0c336b293444bd4959f67aad,
  0x9196a5d54fd35e4a41525165a29ea516f32b26b3390d1c478ad20aa94e497638afad4828f580905a3b1ca6a4a8ed160651d4b1ea5297cc3296879092b5553118,
  0x9a324bb986b4b1d1135de6566bd5c5365641d579b96115535e1290a574d5064a35cbd536322f4d33f6234b18e99899c26962dd266b8d74ae224cca2cac5b60f0,
  0xa69455255b1d28b0566cdc56e3a9287f1f6c74cd552dd7e9b91d4ae0a0c795946b1bed0740c34d03a69f33320f2566d3c8c8cd1f66ebd996484cd0a498f1d909,
  0x8f17e316cec74529eb4d63ac29aa7220a66c76835f28a23d21a6a8228a63d354111da6caebf330ada5683c746bc1434e3a82e4d259095b5f92b0d3a2aaa3ed2b
             ]) (by decide +kernel))
            )
           )
          )
          (br 149
           (br 75
            (chk 9 4 2 2 4 19 (p512 [
  0xb84251e7cd7d5780884cde524253b33668b7242416ee7f983c59f4ada3cfb1054dcd71af09abaf65354981ca42dcd7a6ab6535317fccc5ed33afa6eabb3d8f1d,
  0x975fcae4f9ae484d7afccda64042fd199499f575acaf8bf35cb77e95b5356b332127a87dc8509808d799b4d5224ca54f45893680929c3c247d91efd0be3fdae5,
  0x5b2b6abb3ca28b77ebe6664f53717ad726c94d74829ea32cbf808b94054e2cab958c844a501ab852a0256a4e424153d40607450f5446429d2ae2fd21a6bf426d,
  0x5eb2914e4de073da0c84b4a121794fc147da12a58093331c94b4c94ab30921269c1d6214269ca54d4eb34aea829e93d33eaeb5903484b92ea1975535ca151613,
  0x51f51a32cc715546b4d3b297a9490d3ad98267a0357129abc1c80cdc1a76d27652f5a287f94e60c44678935e652589fef59e8bdc14fd0fd49a9c63982698d31f,
  0xd678d34254d21298909aea9a8d126ad588ab156489368d266ad0b531d1a35d5a8b16aa15389380840dfe6bd7d017e8a5a92808fa1f6b30518f11026cb223afb5,
  0x932a3398257e129b959ad9312aeafc266669a022af45424d73fdfa13f331a6998bfb2af66a28a6bd5d3794c64819a642457d371edfe4da34a4a9652d4d608f2a,
  0x1031fa9bb4c52d031fa4ea9681d86ae7fa9c2af7d4ddfb0115726e47ad6964c4849833d81b3cb4aba2eac134cc78489ca7b5752deb2
            ]) (by decide +kernel))
            (br 144
             (br 78
              (chk 7 3 2 2 5 14 (p512 [
  0x999f292d45aac542f515a7e9596b8b118e81b3d42a6c944a4f581884ca57e0c77aac542a69f6cd19e889ea7e9a6838a94069a4c4819a6b5202cd9e8d340e8b1d,
  0x549834d1337fa12894c42c6aa6b818755839af2911aa527da634c88a075535c889628b5a86
              ]) (by decide +kernel))
              (chk 9 3 2 2 5 18 (p512 [
  0xce45c151a7eb1cab0c73d51aa6ca5424053151467c0d3314953501ababe99a6240e7a4cd42d314a414132a569a4d113a8b55b87eccccf50afc99ab683d063aa7,
  0xea58a7aab6b8a511615f338f233e12a2c1445bd6aa8d35c44a02fd212aca027eab58e133a399f0556431c8198f3334c54ac60b4d1fb3d9894d1ae818ff3314a0,
  0x7a255fa16267a6654883b4d1a4ccd3a68d319ec12127f91d5b051fefd182699595289eb04a923bd48895a33cb77a9fab5aa824e8f030b5415a637ae4569eb291,
  0xae457d5751e0a2beaba8e32c152584aa429b3351e0ac181848adc2851a8b10366ebe43a4cb29472853799a972512582afaf51374990945c758ecf0a5698cf306,
  0xc66d340cab0b34c782a7a28b0926669b350140e3a415eaa514a8399a554a55263aa6881c1469b368a20666c15eaa958ca48295a22d827aa7a8e845adc9351c5f,
  0x523a34ca57a905429aef27d9051778ed74f54e42fd4aa6b346b992659075baa45dcff8399aa68a11f4d753454c74cd52b1d2634c66c24429a69c905424d366c1,
  0xb9698c74dd4134d42cd19a69a9a4dc4db2c7ea2412c7aa498aba4c463bf525a68c756aac3354a7ea0ea690755ad68e2626694ad32b655a9ab59eac43f84299b0,
  0x81c74aabd57251559186669734d23aa5a72ac91d564d77918efb18e5c8c740cfa31df6a580824cf2b9145a69052fcf5528a694b05224f598b1c4c90631e12328,
  0xa06c5c760e609f4c93ec8e8c74990a183497dd3446a3a23b092b28b1053d58f8b304fa4cdf6a517b8297f56e82a69415363a4c5fa19a84a62214cda6c147fa12,
  0xd32fd524c8f560c1457d6d515592b38b14563
              ]) (by decide +kernel))
             )
             (br 142
              (chk 8 3 2 2 4 17 (p512 [
  0x62fcabadca6b4d07819fa5dc56d12fd3e507668c533c55d4a44a0e67a670315b44bf58e4053333c41da663a4c19f0594a02534cfa7a6703099d0519a6bf55345,
  0x2d6e40c4ce06a54c6ba29462a0241d5b3729e9e8d7adccc80a5282c0c80a0afd133849fa3e67a80ae6ae29f0326e4069a98ccc1e4fd4260a4ccb79bd5d8ecd2b,
  0x5255d678a7ccd4952c2431666fd8284cd495759eada0f09133404f655d12fd58884ab23f6625666f5707f678b91fdfaaeccd7ea92122384fd94fd6ba060cba7a,
  0x5d275332024053d3f49ec0eae42484a2ca6c0c52d74d399ad42030967a527eab64049484f67d7503202fd1fa81ad6ae29a84c0e66c72668180c74a49bd56674f,
  0x13d27b3720e7ec0c4a613
              ]) (by decide +kernel))
              (br 140
               (chk 8 5 2 2 4 13 (p512 [
  0x6173450c740d962ecc42e696f916a54a82adccd0158bf499952808ff51c53e06c7177a39fe51d65aa8d32d542a584a7251cd77ec9429cd331e6618ecf9297b35,
  0x12aea3aca2b42b4c2a1266b76396511b3331d162a5032d4568ad52a6347589451ae4dd5c31d175f15a5ed654f0928a514bf60a120c1a3d150119653a6e5fa766,
  0x1475745a8c31ec83608b50faa9252a145b3c4ccf66198e1a5335a88d2b5222b4c153552a711a32d4a33d654cd6ab
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 17 (p512 [
  0x758e14b94ab30944552cf094d74ad14941e664a696cd34c5666f3d26e9ea969d84883a9709548aca93331af3d4056a3fd4da2a96064cc52d4569d1d35275fb25,
  0x4b21d5a5553b0720f775481fe8f335249ad2c4dcb7999a611abfcce0ebba959a574afa8a9990933533a5c1d3d1fe88a8a24c8f51507458f54e8526bea7c2464a,
  0x94df42c68ebd0b1a5a733d12621cc33d6fa30d5a2157b0714741cab27aa72c6964a68a4dd5faea95a60aad1ef75d41d3933d8e52d594d49b97ec74e8c7252889,
  0x8bec2499404bd3f537609095ac0e7b5712969869c05fa818a726e94a6260b1484aae6bbf4988b57ec0e7a57cc79ace4be95f9e9965696b4e54f20a9ad2cfe4a4,
  0x4f50d77ed34819fb371093f60a5f8c380a5349109829772c5fb316393728e5fca4aeb1ccf3f66a2c4ab296aeca4628ab3fd84ad983372627c89b35e6efd1faa6,
  0xdaf816267d1e137b1fa51cfda4a63034d69f5d052ceb474c42c68e8b828c3292bea6ec5405fa2eeb0d1c94a6ea3b04b6afa33d4760aa4a3ad461a626bbf6062c,
  0x9d75608f52dc338bf98ac4af91e9b912a7c05fac7129818d70b1528cf7a97b09162fd109638ff8190394b068e42440e8e7aa6acf3f50107b80a068490967d2d3,
  0x14713db0a522d66ec52fa568ab2e56aa7131b09ea3d5012c66eaf9614c4bbd7d4efd25254851dfe55da582283475a862bfdfa808989825ad1d379ec0c2
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 155
            (br 129
             (chk 8 4 2 2 4 15 (p512 [
  0x22e707155b6da6425753124e0a3042950784c955a24b4b3067a4f525574699315a53988d2d336289d17782a02a541c5097e2cf339883d9974b26d4a83c959b29,
  0xc04849fa53632534a5a23251072180826f1665abf093fc509927fc8460c66669d1962230160a4a3f5010ff254ce9b3d2228294d9e94d29b3d55b1434e964ea7,
  0x9b57e9a7fc2482c64839fe82c8499a9a4454d828a2cc507908ff415092f483ac29ca6321a5d1ca698250455869c2456aa6974d28a2ceaac269aa592945574fd9,
  0xb4d2c
             ]) (by decide +kernel))
             (chk 9 6 3 3 5 16 (p512 [
  0x969d11c4ea860e4e42aa6bbd509add5caecce3ad30ad2361280b04295358487f3056999858c250516ca5add2e1eab10d365a748091c5f9f441562a183b365321,
  0x55bd4cd80996a3866935475eb013e87ad1e6219759999474cc52d1655bd5430709ad2d3384a02fb4e84259eadc150127535186458f5426b641667071524997d1,
  0x18628d6eb166c1e8e23a974cc699335294b1a75b5a47ab5d2eb1266cf0cb34e3a88899c75fe55bee7a27afd23a809ea88b4c4f5552aafd405098eccc4063acd0,
  0x5fe7dcd6023fc8e9ff3328c4ce96519eac126a889117f90523aff23a475feb53066651bf49a95a8e84060a84a67491fb117db1d9e262fd26b0117e84ccc828a5,
  0x669b15f6fd1fe19b053f68241eb2424b1a12ff0d37fcc63a4cc568f524d9a5a983593fc7a9125258b1564cd560e116559f6c74cd4b1d29655d4baaaf25554b42,
  0x783a671907b62a7a9282a6629c94d4e531aec766622297a5889595112d699d342d61258d8ecf2669d0cb596669c9331a6bd27365ae9095054db3ac467ab65966,
  0x22c4ab24d2f6320f870b5dc6af297f86396f4f2c6a6e04a695a5371ebd09716a9b5ebfe671d0bd9a85ea5cb530452a4ab1698a328a58a9652d4947c045be6b4,
  0x80b0b4b5582c49f28f63b5a66d37fc94b1ab631ec0a035b2225e8b123c97406c73d4a5a62acac983ab9575599e65d6c53d6b30eaf29839834f49edac56e7a83a,
  0x55c4d4a34e5a663b15071a69cbd4ac94231e335552869b33659010bf8099f35a58
             ]) (by decide +kernel))
            )
            (br 142
             (chk 8 5 2 2 5 15 (p512 [
  0x181d9cb28cb1031eca3564d3416aa7dc043c9557f8b2bfebf31a6a6aa08bb1625db4d413ec699f67aa7280ad46b8cb7d97934cfb5fa748194635da6a0ae67b21,
  0xf93d1fa7acc6830312e6b84f6c69722d9627b612b57a56d8e31cf95096553d4116e67a9ecb285fa2ec5d97b2ee1294c1420d96bf1fa7a9191fa82afe9e9ea733,
  0xa285e996b9a7adc977ebec55e7a3fd4f29d3da68cd53e629498b22c4e6aec3a9ecb29e82cc63262d5f30c63d3c4a497678a7bf4cd98aec4ba0a29efd336629b5,
  0x4169e2bb57a0cc53915fa6a7a56d3dab8a524b055e95517e5ed3543091464b8cd6b88b20ca335cb74654214b4f122b6adc97658679f2bb35c975e8cd2f44e572,
  0xaa9a61a6bf
             ]) (by decide +kernel))
             (br 146
              (chk 8 5 2 2 4 14 (p512 [
  0xf69aae97d7a9075556a8d05dc248b20e0aa5b342edfeb399a1968334e1280ab58e32440519a38a159c6698db0d1e970740c64865d94b135ca15a8d780d353b21,
  0x1e970920a20cbf40c32e0e67b1d45849fa6bc642be6994c8290534e9aafdad16334d32be5fd1c425035fa9cb75d8bb103a6d7caf8b182d1d361870535d010850,
  0xb3ca564c0ebe2c661b56678c718e94a0b5581abecb0b3b2e06b58d69b09f41d12649071dd9e0d650bfcf6bb5f8276624c59b29534b2b06514b2ac3474d50ea7c,
  0x53e529a98e35cb14f5fe3fc7f89581a0ca699a31d9651692292cd5d5fed3aa9475954d2f4a39365ea0ca696c20e9a9ea9f03828bfded4f0d35daf453d8e9e858,
  0x30d4b14d
              ]) (by decide +kernel))
              (chk 9 5 3 2 4 22 (p512 [
  0xd50583cd4a4a12fb948934c4a6bec326aa9ec0d192b241c9a9424a56261a634b4f57e14b354a4c309f4769bd49e9357d84c9424f94794962f58393d81b353b21,
  0x911dd5f23298a860ac77d94920ea4b3503107334d3a4ab76d67c30e0f5942483a1256c819a667d2539286da1764cc1c9724c84ac59a10566c1cfaf55347a8a3b,
  0x81a620c3a0c1c1874183db53146bd4a084192e98c2507292564bb83a2e0a9ab358e212b735ca120aa0d24283671016698251adca0a1e0a213659aae411684d9c,
  0xa33415c8cb1cc203552aa93aba065a55b2b467d1ca084e54d36921545dd2542ff1591ce966990752d06c318d10ac3abf6520ecba695757d4703b4690abb3ecc4,
  0xe3d6b2b11fe83a92a39471b5ea9ea947f9765a8ff7ea7ac920a594669f60f350fa84a7a6ba622150961830e630583d3417653d25fe8183fd2e609acb6cf5077a,
  0xeb55a5e2c5dac363105a6cc68e3d48096a848c14259b0719b3d9a8f52b6b4c142260aa6d5d471ea58c1ca6cf6822635757cff20f4920e7fa63470fd26267c168,
  0x67c498ecf82cd4101338d324e0e438afcc4c15393140f1a0bbaba0f3144813e8d7e94a66a258d41d430519b3d19a7ead69a2930520b6519e414a49eb65aa8809,
  0x21ed3095a9315653d51c2298663a9ca3af2bb608b5304aeb1ca2acf5f19747a78a4a629ed64acd143069698d1ca3d05fb0341c0a335a747d23e8a5c9652e5f61,
  0x32ca2dfcb396563d64a497b4714fb29622cf5fa2945614d728b31185b2b068ea0bf4136aca8ebb848c74c433d5a52867ab51b455484398b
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
    (br 127
     (br 153
      (br 125
       (chk 9 3 2 2 6 16 (p512 [
  0x560ce42bd8e8497a78863939292d4f9524a5a7af12ea5255e1a57acd15e6054933506c721233537212af20a49a86ca24ccdabd7b1d5b82dd5e33cf950c558343,
  0xbca5d962a47d9a605652125535c2be7a90c74a694d514909954f8ead48aaea95a4214d8ec25014ad215786315d5792e938f94da4b356e193265f25b89966a431,
  0x50a58a91a66a7a45505a7c86920c74b95e4795f5d526bb1ec7ca029b2deb18bb2be7aa586324d9b090c64253158d13218fadc848c933cb19ea4253469cdcc72,
  0x14f5a99a6bc245f9e2a12c26299a176419265acf4cd4baf4a99123357a4f50584abe3a22a84a24b49920b98ea2de2414d74f4a53361365909756441fcf4bf177,
  0x62c15015297a5799e5d99b1f1098297eba8b527d651f25d93eb2a255e52ccd15a5da5c499365aabd7a2bcf135c668b2c24f11fababd2ab294194f2fd4245575,
  0x82a6e27d5e2524c99a5793f7f23e9263c4795ecd26d7b1520b21
       ]) (by decide +kernel))
       (br 77
        (br 129
         (chk 8 3 2 1 4 14 (p512 [
  0x9e2cadd6a9316e632da3c639250eec32bd5aa591e7e94b15aaf25d6e7b16a5c87eadca18f91f4942eaec51cce54a260a2af050b553976b713aa590853add7ec1,
  0x9641562a12fe2a20b15294a5a574d177319094d54ca698e5ddd482897a6abe3e1b51502eb5256bf20c0b97e58a5e3ab7126455ae61858adcbb4b8bb1055d9520,
  0xbd24cd7296c931678976c31873fab91526e9fbf48a94b255688a91617e64d5d5257bf4538fe6b8c92fd521e58e57c95326727eab9629e97e534a5a0a35d62b52,
  0x5b2fc61b0e419766397f8b0d77ed2ca792e325aea38
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0x70b67f176c39fa548fd4953ac961a6e4f54b484f12421134d4c6ae5351d9b9554dc589ed2efd20a90b04a6858dfc8f8aa3aa120a41521988c78a921a6c95a71f,
  0xf58288927542c32ae8290567aec509575dadd83210319266b96cce4958e1fa5698d4e18e8295e330b58aa0a63d2d6e2f50519282b3c5e9055b9fa634b8b7296c,
  0x3db3dfa405094548a932a5135829477e86bd5d491fa78a0aa156b0c9a85398f054c91533d5abb9283352c55e0a848a09e35f498b53c505508c957aed6e2747a8,
  0x4edad156998e324cf30577311825b8fd2de3a2ecd38aa857f2523a9a8abc750923a55da78314e3bc142aea3d357661b244c5a664a6e2ecd382ac4a39ae55d86,
  0xe63a8e64982bb176a107f285e27e893698a1424d33f5771d8284555a13d157e9574dc84a2aad22a99c1a7ad31327eafeab8fd64aec2ee13055894d1865dc551d,
  0x5109a7893152f51a6bd98afc12eb1c1cddfa1e28290515f4116a82a735f2d93d41506324af285054baed6f1d1765b8f517669c24fd1f3156b863cc48f34c16d6,
  0xe8c334cf952443a84cf2e469afc55d861a97269c1582990939e8f2504b1829575956a4f4509827e917054dd865fadc1e3791e2d79e8d3324618bb34cbcaf6630,
  0xc334e0a2ed7ec10b97e9821a6c11a6fd285867b13d4157a52858bf4c12ae9f20acf5d8339e4b1415868f1a61472fcb93c4ce53aec82a9e98b4c47cdc5e962877,
  0x202d32d4a58bf4159e52cbf4f85fa0abd698d72fe2b60a5e97e676194f4dc5ea833158bf4699862d6f93c8a54393110a508f2
         ]) (by decide +kernel))
        )
        (br 129
         (chk 9 4 3 2 5 19 (p512 [
  0x90bc9eb1d98a6e95a4e90ac44aed73f7e8a695b6b16ea5c549347e8624e53a2afd22af59c82be3e8a91e2eeae4c5fb053c495a868a9fa90adc4b97ea1a958341,
  0x3caf3586b2d8c11863f1eca6a52b75ac29b5551e0a1629cd956a5fc55174b12147c8344a7e62d217889ec54a6926459773108b41a564751554d76b70fab6a3ac,
  0x90a4e6bdac47458b26c2bb4552e49c8aa6248515a6abefd2d6c120a8a8abd3430cbf1d455fa11abb4ad8267316a1a56b75fa2c27f5f51d4d49e573723e47882a,
  0xd1cb717614384a432b5b96babc14448739f8b130cb6c9af85733c33c637e95a671628f0666b976a72bc1dc3bd7e0a788afafecbdaf3eb7418cf2dd094142aecf,
  0x2bb41c14958fd11d107255b9fb0524a5d49d57c4eb3dfa78a13215db24498937e98220ca73045385718c3e95e8329dfa6099d765bafc1ad2b828ad1868f29490,
  0x618a3324cbdcac6b2ae639214a56f5f15ebd8a4abdfa971093c461cc69aa3b057657d4753caf16ec72ae639fa3f57a13dafa7e5d3379f5b8b731d3251cb755d6,
  0x5d9872917617725c394d4a67f1d47c61867c753a5b94a94c8433cb52b442576b78e85baed7b3d09731c4fd6a6684864aa1d7c973dadc9fbf44996e7eb0e5
         ]) (by decide +kernel))
         (br 143
          (chk 9 5 3 3 5 18 (p512 [
  0x7089ab8d72b75723d2e2f4b198aed3729a56d31828cdab7574dd1f4b7e85d8f682a6e8f27c4858a3593aa503b8fec335af582293311ed1526aa49e38b5ee4ad3,
  0x47c24674badd6a2425aadcf11272dcf1829f2c1a08a2b2e93c2539474212fd82a7ab71fa4f6bf2505bc14c54969aa0c8592bb0bd4b9093d9e23c50520a589ecd,
  0x415828e94592adc8e9f29f29220b537ea3abd19aadce4485056795f5ecd5e249ca714d84a4216de20534b94e6bc26964253d484b14ebf48290249ab482909a58,
  0x52d1221290c9d5f29cb709ea63094864e5394b5ba34314675ed124254d4fa5dfa30eaf98b4d29b452433508d315fa5ecc5822c4a6d7e4a20afd2651d2bf25242,
  0xcf67324e3fa4a8916e2da7c61c7b18e60d5501a58c1496be8d18ead8c72bc4f96e9652cf6a10f62da9657ca97e863a4a7ed354190b245baa61214f612af3dcdc,
  0x4ac1f94b4796e31
          ]) (by decide +kernel))
          (br 144
           (br 160
            (chk 7 3 2 1 5 13 (p512 [
  0xeac6d61fa609ed49536f6525055b53da5b4c93a72234a7254f134d5b8382b56d82a53074e562234d34759241507608f10a1215555255782a3a8d5b858bf67abb,
  0xae7e8a8f19ebf48ace4938a94195778c1c8ea2a2d707829eac71074ae0ac118a9babeaba522448ab054a2859220aafa7afd5890528430e0ec73240f6af5953d7,
  0x2bc4
            ]) (by decide +kernel))
            (br 91
             (chk 7 3 2 2 4 12 (p512 [
  0x6ad9053c50641696c72722a51d4a4b119278a4aa1182cdb46bfd5ebea490518a122bd94e0a930fa47522a14b8c129a60da49518434b255e18357524ababe96bb,
  0x1794c449bf5090f14996282949bcb34c11821a5922b6775a54242696af25
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 18 (p512 [
  0x2a02849093f5421a55f2564aec2358a4e84493aa120a853d4838f582cd450abc7a8f2a76187f1a650c148d157829ea7eb3d763d46994e4166aa3a6e83b0d3ec1,
  0x694d456d260a51d355fc94a38549a47d1c484a15fab55887eb4c3f55d829074966a4163ab14f885284316aa829555f54b57d0942883d9557524939fc6950bf48,
  0x828853d662fd083a74a178ce415a696260a9ac959e1a6c6d55274fd4f20a5fd1caaa0b35135a3d2cb2a0a95a622ca5fd569e9e909a5bf469dfa94ce43aa1251d,
  0x8ea52cd95b24b15af893ad2af35da62926995f2bcd37e95757d6949e4b4d053c1c569523fda5062d9a73f829094e6962748d1ea829428320b4b2133526a6ba3a,
  0xecd126afb1c939059290556dab49e0eaf95947115415164fa9f575ae9626256c7447535a682caf53c6b7079496b56cd755ebed352c7a9628ecdcada3ac99cb0c,
  0x554251c7f1164a8ff4d3dc96d629a5bd5da39a4d7069838f6230d24a9ac698a4d5469d360eafd6c3492b6bbd92952483a4e3f8a4c157d57dfaa913e1ecfe41e4,
  0x8e57a4ea7d344049fa6afc829eb3783822c8e3254744ca457916ad882a0d018ad34a4ac29e95f2c44f6aaafabc3da9cba4fbf4578b1358af2393e51d4d988fd2,
  0x4aa50995790527c298d241d1dadabcf64590712e4593efd50b24a6a8e1ed4928562535922c5493d4bf7e9079cd2c19a8b2beae0673da6357698d7af95532f291,
  0x13512657c15091074c60a9ac9494ce43da7a2caafd6d2613284c753550bf428e41dacf6ad8f14255a14d2b4f64cdae
             ]) (by decide +kernel))
            )
           )
           (br 93
            (chk 9 3 2 2 4 19 (p512 [
  0x2ad55a12f074c494a82a6b4cbf29a2f42f69335669318297f0960880b34534992c59a9ea6b691828394d98c144fafc14db2c260acf0a1849f24490983b264b27,
  0xa5fb3cb98eca4a498a5e95b5245fa0b4d52c56e9682cd62aa089eb0c8297a4ecc4f952495a6225c5fa0b65aaa96a4c24aaa831d7e85e9630725658e0ea6c148,
  0x3368ea787ed25d44eafd9e30cf12fca4a0ecf608abc156e30ccf186c15c8f59c8cd19aa124c64afc5f9f278c544e9626496b3057e82c264a1e282aaf254e4f52,
  0x57be539aa9076499e8290598bf4b2aa715588629af9b1398ebd4454bd2c569425aed323ac914922e13059e8fd3c484ac51514241926cf5fc945f8d33c4bf17e,
  0x6be5b88aa651d0598aa3a35d0784af49f69869d345b833eaa8b5d6ca5ec24638b731cc98497a7ecc47ac0463a6a14d29cc7d7a0cd384d260a2f4ad0b70515ec9,
  0xf16a54c143ecd44e9fab167afc789391ae24df22fe9b2b0d35056282cc5fa335053f4639627ed5c3f56242656a105aef298bc5559ea0abd1059eabd6f1d33642,
  0xb8fd14783d8d5716e0ab116e9a8b78299a16f4b414678af075e8bd415419e9532e447b345ecf4aba8f054f94120a9aa83071414c5527cbf562b513a153417e94,
  0x57d477ed4c9ada57b0507912683c1586b910620cf24fd09212a1076a982b3c3160a12652531829f35734c78d3dfa3f6733d17a80a822e53d4c5fa41c50a5d5a6,
  0x83da553147a9a0eb4af4a3a7cb4ad683d2c98a92b4bc4afa92698a731ea633557b4884d34265492169b695b90751c
            ]) (by decide +kernel))
            (br 105
             (chk 9 5 2 2 4 15 (p512 [
  0x67b10eaba0a9ea9a5ad012f43d4b9a3a925955a263492856228f6510680962875ec1c52586589ea51cb12e57afd107589865adea2c4f9a4858c1d6b5ece62b4b,
  0x9f92ac49883f55e419324fb147eac64abf1499b9ea4de4a4752556cf6d625cc70d23f93cbf09d7e98e7a8bf4f4589865fc1c5fb1e2b5b0aeab83ea95ea3b94d1,
  0x6e638a4acb0712ead588f14154a23d3e4f44deae649eafd31e3a11d35906af27ca50fda4a3a525012964b05262578a3a02af2cafd4e4ad8a862835dd542af2ea,
  0xee7acf493c147e94a971154759a82a7d1e404a92b684a4a50afc8a927051124993aa50ae5d4cd43925456521fb914c94924e0ab183a2c1acbf5791e67cbf4f6,
  0xa026bc609fb5b3065267a82dae2a4143b92650ab492bf6122b62fd3135e2a850a5609faf52984ccc49fa9449eb620ac7b5c5461aca186c1ad9fb091f909454a5,
  0x5a53d4142c4af5060e6b9fa20ecd31d3d9cc54829eb1d049bf4ad58
             ]) (by decide +kernel))
             (chk 9 5 3 2 4 17 (p512 [
  0x50cd57b14cf14d92a0e2fd49788f92b65f942c7abb572f749668cf0fe3bb355d60a2e6e56cad86731d16c1286adab4828f1525164acbf3248b7e8f156c269727,
  0x18aaabb575957e41c5bbd8fd23a424bd66bc5412d6b2afe54c839ac8bd7c14848cdb28a9398c528483a9aa09ac66a2d5ebf9594d13266c54989094c6aafdad90,
  0xcd0fd839322451d2662aaf5f9ec4e8bd2b47b22cb73c98e53c53582568af284ad5bd5ca6b1e0a1ec609e2284f5a6a8e8b20a60abe6e2dd7f4b143324f12cb874,
  0x56e3f4596c2568b3d422eb65baf8f15ac4f454afa3a18a5d22484cae0aaf41892a4c8290555d4984abc5863a4149cd5d498488f8ae7e6e0cf3396efd1528a96e,
  0x9338cf3bbf47e8991dc8566adc475156695e33d1d7ec257e8b23a5b8fe12535d52fd22ac11265f96219b15494c18285799ab17eadc608c19b8cd2bcf119a6d30,
  0x4bc4678fe425074559a284f56095f051e2808c99ca4b3d19e9e962424f12dc3bc159a42656426f7831618e8a1a02ababd4984e7e6e09d335e3074749285899ea,
  0xacc927a5fbf4649e2324f141b1c3398e7f92cac6493d16f0525647b2aae27b090cd7a942f111533cba1fccfb28cd425130516ea399e4160e2bcc72de3b2b4188,
  0x2028eafc1f2fd5785797efd359372fc5f9
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
      (br 161
       (br 143
        (chk 8 3 2 2 5 17 (p512 [
  0xcf49ca52c72828e95a6390567ac55619e9cd7ca516f2bd6e2dd09274af9e962ab49c0c5696ebb96249d3d4e47edf48a929504a2cae0a9eadc7eb1c7eac55697,
  0x54c72be960e7473793924431abc3d86ca69826f9b8a2a9b090ad94a9ac10913151584a52af5245bd574494f4116e67aa433e0aa6a834b0b74a60a1e49d7894da,
  0x21278c9c8e43aac1cd125887366873c1cdc56d15ab8cd11258c14f19bd2d5e3e5410cd8a9fa454fd0dce74b2c58ecb18e31cf62949d2c447578b62734755d1e4,
  0x1090ab3264e63d8c7c99a84d2c4f8da30e96218875589f2acc34498216355e962da3c932ace65dc78d8c
        ]) (by decide +kernel))
        (br 129
         (chk 8 5 3 3 5 15 (p512 [
  0x3d042c5ab65c264f3d149678af3053d8884ebc4fd525414e467ab4263655cc836795f114264f470ab33c66b5c60a3b3182c5427329a3898d1cc5adcbf55a9737,
  0x464e2beb725caf33cb09e2afcad4b20a931e28896155d6752d6eab9fca4a6ad21af0923b31222515695baa494a56af19e2dd0955a56f152e7e33c53597294e45,
  0x2d4a99594d5164e53663052aa8295541596263052c67e2a4f595c745ad658ea72a594baf8cb0a9678cb33d5b1d15260c
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 20 (p512 [
  0x865745b3cd58c92f5e224ca4c54a56691d678cd60ca64e26b4b0849fd5e245693c67f2947478d8c78963668a2c558219a829e31d1e34111548ad32965c9df737,
  0x5f050cebf28acd1994989348907550334fe5fc749149ab7631094c6b60fecd49a7c22cc327d261e4b5ad8a158ab4b195278915608ab2fc78b0ce647571534871,
  0x986c72aaa6d14639568b09f2f4aba6ad62ac17dc9c28267c9d3f8e8bf88c1c9aa82a9a4a5544d62a44963092b6b8ce6521325594792c56c62b715a58b12ac849,
  0x65e93f15a6a2482cc4475052c76f24e121acc76685a98c5aa4d16a50fe53439a97154755e0ec0329658a858e2acbd2c4639265a9441cd8e57a9596ad17f40455,
  0xe3269298856dfa63c4509a6a82415112931594d2d9624c4aaac9f19ac32f4579e21324a96a499cd5631d095889d5e9b4253918e8b52648525295274bd8a82755,
  0xfe49c14bf19a60a940ff732560a5fac463a3a3f92631d62ab8a81a5538295678c56022c59b5fca520b85574535e31d9e94d1e266982a683fc155b1594d046098,
  0x2fd9e3739aac2c7674a8a2aa76f0e69327ab5d1e0a31c0dd1d455bd7e58cc915f055284748ec946e732d251622a4bf59e0e64450955c14cd25267afd83732620,
  0x9822bce62dd545099a64acf6994afc4247aaa45b24a2dad60a113091678ea9b159e841d8c5b2aa788fec3578a3a5278d558e212f1304829dc10c7f8a884cf602,
  0x935ab3c336aa454b106319d5e3b90f6f2c69333e0baf11249905528b55e82c90a6721c82aaa529cd9e4c5091fa84d55625348a95ef12d3319e84f63b5751c67,
  0x24e12c74f4fd18e31c586528b58e1235dfa16b3d7dcfc5b94e63d2c1e2af3f67a4f57e4151d23b3d33ec62bcc73350133d16426961058ad1ca520a93
         ]) (by decide +kernel))
        )
       )
       (br 159
        (br 125
         (chk 6 4 3 2 2 13 (p512 [
  0x4d30c322a94c260a2b521a5e342be433d1a690a6266ce4a5d344a48d88a022936b1ec16d062ca9edf5865cd26a3c1612669e29ccac5552142484e05494e58327,
  0x186a9c2
         ]) (by decide +kernel))
         (br 169
          (chk 6 3 1 1 4 14 (p512 [
  0x4c547176a6a0f274dc6997734ee661c9ea5c2f8ae4de6c27b0510ac5284d35556f92dcc4f577b5d3d7629e5dc14cdc58b74de9703
          ]) (by decide +kernel))
          (br 129
           (br 165
            (chk 6 2 1 1 4 10 (p512 [
  0xc361c9eadc58c6423311b4a2a48ca461a2b37167a3967326221fb119c87ea2a1fb114e9eb471157ed04b4ca51e283114e56f31
            ]) (by decide +kernel))
            (br 102
             (chk 6 3 2 2 2 10 (p512 [
  0x6d0ce7f1dcaf29c8c8a734cd7929ec789ea3c5194249394a2a2332945582bb0837e82d33761977259491d9ecac3c478d367a424f521e529b824527054f656b7
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 17 (p512 [
  0xb9e888a2aa092960952a7256cf1419593693438528663495e5bca733cb51da2c829155a8da25264a630588a72bb186c5a6c94a7a2a4b527b4592a727ecad62b7,
  0x12ab8b9d5d495495d8885f19e714dd82a2ca498ac71582860cc31ecf592dcc1575f4cad39b18a4c88eb0f25b99ae9888eae69960ecf6b29288a9a7e82bb166f2,
  0x444f59caef56514b2ad6af9874ddae2d4d756c2451d372d6131122339186fd95cf4cdaaa8ca6e42515253192527acc6d6b1855e6c8b60c84a232b4c56b0af24e,
  0xca394eabb98ab1ddac4e52549c92d9cf520a25c889e2cf47d8d06119abb2f2549ee6bb08f929fa9ba6f3615229c5391e4de6d56c30998ea4e949198884cc7515,
  0xe8fc2927b78b553dae16aab9095765298c162224a495e269c7515444f59c861e2331495fa12e7130cd3252a3d5c33d4729ee641d8d930ce478f66995e6b86f34,
  0xc741765aaf449d767d2a60b1118695bf51e26292c544c68e9599efd4c892bf44560abb56861898d1d657edacbb62c9b5d672b10a75d909b193218ac3568b3b0,
  0x25310ab93a9295bf460a9298d5c604a54651d95d368f050a72a6d62a4ce0bbaec15378483691b053d83f141928abd1e636b62d2b7e882a2a8cca54116584a32a,
  0x946484ab41dde29931a126bb55d4584c44338e22d867488b89c5314deae55e82c1948a4d5d314753758e2a26212329c5915a7dad73b79735548ca825acac54d,
  0x215093057647556455fa8f0b9a0884bc5194de52506cb571fa848bb4185390eaac9537b99eca695529a56c9545888a98e8cda565dc96924466217657bc45daaf,
  0xa28a721d561acfd1f4c3458bb33dac
             ]) (by decide +kernel))
            )
           )
           (chk 9 5 3 3 6 19 (p512 [
  0x38ce4142b6bb22e0b09478c72ec19e0a8b1ae22e424a88c78dced6cf0ce6490547539789273c5fa314223093f51e832ad5e325114e44155efd5b91d66cf5872b,
  0xea7e839abcbb3c58a1fa638ab57b2463a4319588c13d697471764991e5951620ef14e50924a7e85d8cd1d061fb1929a8cade961211ff1662a132949e6ecd0ab6,
  0x24e233db1878c1cd72dc2a622b5c9c55aeaa5abc5a64a0f52247aa9a88ebd8ea135cc5908c911182b1d373c6121770560850c851d18e929eb1157ca4475e2949,
  0x9191294060a8cc856e08d534ab829e32149d0983dcd2606af14243c64266a12222932ad61adb1484a0278888c24f149b3c10a499af09484cd92a7216ab72ad6b,
  0x20e5b90594844c141ee0a649493ec448ec1c41cfb554661213233a03257885560e84a327d4959a00924ab15bc8490c6527156f10f182c1c556123353d93a226b,
  0xb21106119113d68f3120eb5a9a9ea5226290911c9cd44862329adcdcad9658aa8211f5d2f4808b531d212a60a2ecc7485939aaac6391ec38893d4dcb2c1e9b27,
  0x1152f51115e50a222b67b3f5924448d524a4c04b9bf56251d5520c54992c52c54
           ]) (by decide +kernel))
          )
         )
        )
        (br 129
         (br 155
          (chk 9 4 2 2 4 18 (p512 [
  0x757c993d5092ce6bc44bdca4b296532e3e94af4a4aa616d8ac469690cc45b62a90b067261d8335cc31058fa52cb11935e2a62dec2ef4b94a3f7318a8ccae9b47,
  0xf4252a0a2254b2cfd8a8588cb4447a45d2e6295d851e22b690a9245198ad8ca088f88ded2bd3859e2a8f88ad8511a9a52cb1154147eb2e237b18a52caf2623e8,
  0x2c6f695aad1e2947aa2a82b0caf35cb72d2a69699ea9f2b20cf6931152f4ab2851f7e9115955517aa0c7d290d361e973122a82b06c24f44462a8f932a093158b,
  0x2532b47c95e2f079711fb397e2fc6baa4d3058a0ac32feae5bca48a8bd2de4a7ec7ef61dc59e7256add6320d564582bd0958d2eb795857a948f8ad35ef695a6c,
  0xd8a846d363ecb0d3558c632c65c14f1445868f3f9291fb1f14a48b2c92a9b2b9ee0c1dd56c59a61d490a1d296595758c294c128291326a6cb2a6b8a438b8f857,
  0xf1557982994dc7c649ae19d8635f164859645a566283b1937311a6185bb5d714497158a6c7ea0aaaae2b1b2e3e4ac379566991623e8aa6ccf5729a29a19c86a,
  0x29aface3046495b4da58bc1bd9655ee6306979b58d565346f30ca6a82304fd6b8fd64a2435e2ab10f6558cb8487b57865c24fd2acde23ccb619fc1fcd72c5a63,
  0x762d83f8a54554b2b4f631abc5a9fa5052948a3c9c9925b87b588fe870c9619fa9d65843b2cb70ea488ec2c67248894d2d733291525cfe7d2525359248aa4549,
  0x4f5255291198ca4618
          ]) (by decide +kernel))
          (br 147
           (chk 9 4 2 1 5 18 (p512 [
  0xd1417ecae622f52958d1d4ae725fd5726447cac61879274af1196199ed6fd20a7e8464eab517e55aa59e3d65218cbd5db2c7a8ab7ea573916b25e1278ab69b3d,
  0x1498a8a2ea45bf5092d492916a3aa632a4b3c7e97257a5c618cf65a95628f24a233052d68fa42cb292959574acb0d1cb1dc5971d1eab9ca59e4b9573d4a0aaef,
  0x889fa4c6ca5a531a09298ed1c5594a789474ae6259e834d1765054723ea3b2e635315559e322fecb95967b988fb2d11a9d160a2f447e8295b042759695a959a4,
  0x94ce46099632d73262a6dd45db06ae9591147c459966194ac117731a3931242f53c5392e2c10a54c48ebd4f165a734794d04558f5476d6b98cb33ea6b19315a4,
  0x95528e537237517b2d57716b97aadac69dceae196ab2ab6b34d73b38872bd1f262197194c5fa7aa22bba9d147a9575563e12a64d3511476425a51f51cd358955,
  0x31e2264692cb4d829eb219885291f94d747e9eb3158d1c8e8f147c4763e464f1a3b2e5654c88bf4cb3d6634905793a58b2d56338b4cc5a6414a5b9905222a556,
  0x1a523353097a9c7d2b4a42f6cb0cdaac660aa69ea0be45aacbb05dd34de33d066718620d764163ecb958659e34d17b6511942556529ea2f59b43a34419975
           ]) (by decide +kernel))
           (br 149
            (chk 9 4 2 1 4 16 (p512 [
  0x79527e99a7aac44c4cf65858bf4cf8c95a84867ad4a988a3e964650506747cc57e9f433d964d95652cc57e9217ae6c829ea1570550412274cf23d61a5aa58347,
  0x695511a485764595ea696b050b56799a1f69a66c7d78b2cf515657832b24cd2f512fdae8a9232989212bde34d3d48c906324cda6bf68a2bc54b3c7e9ea9d18e5,
  0xa305ea32d5d98a96a2d3c6585a562fd82992b2882c44f54f59e4753d52898bf4ad1e28299ecb2ca6595535d7519ac57ea7b690bb19dfa568fd64ccd6595f7ba,
  0xd546b8a97ed353916e6ba13699ed7c4170ebb8d71965854d47cf6485eacf23ea711653a3e669ea7eac4afa3e61b156e1971f33d1e33c659af1f4467b4b0ad32e,
  0x19e14b190b7182fd9099b494f5393d69b1f504628a6d8c8b5760a485ea19f053d65220a484fdaed35618f854c14f5b491f4a4b19c95d4e4609eab0a731fa0890,
  0x305454e4cb
            ]) (by decide +kernel))
            (chk 9 4 3 2 5 17 (p512 [
  0xaa134d29b29a5ce455c69a3aa2cc5778283d4c9abcc515928d74c52528e988cd92aeca7609311dc92d4d7352c5bcf44c8af5b97960bd69a11d236ce90bd67341,
  0x8755dac9eacf63183091822d7674f49ed8dfa2c655acb15535a62434d64d7c21d9659cfd98982f1a38b13243f562ba993651554553230d7a2aca72a4b5304b77,
  0x2acb15d4d7245fa32e5232cfd244d75ed1c5e4c35adaf4d29ac914a30dae64ade634b0c9a692923aa6dad63253212c6ce16ecb1fa78dad299e8cf4853113a29c,
  0x753038c14f1478ff6333d1c3786f2acaf156ad2468e8765cf4335961525a9e3051478285bad45baa59ecb21234d057e909136d75bd367a608cb3f47ead694b5c,
  0x357485450fda2c656331030ea6a399ec7aec5390eab82847926bb2ad15928fd147559635bd7705a68294cf2eca90b6b1478f64d8ab2d4bb3356f571e21fcaf1a,
  0xd65d1c4760a90919324b3a438714dc3a12cda4349b59450b92a5a9295256992e60c16a65e42ae0b212ab45152cd9755ee42c118e559053f6424668acba387ea9,
  0xbbb2c5df36305775854
            ]) (by decide +kernel))
           )
          )
         )
         (br 147
          (br 125
           (chk 8 4 2 2 4 17 (p512 [
  0x924d762d49f4846698e90b0c90d8ca088ab0d766988fb0d1234d8b050f15e94a828bfa56af1b4f161d15834d1629e93d34d2e6588fbe4c1404439964cac59b39,
  0x250926e21c84b36e661cf6b6931094fa8e789a72f44c97af134d3a19a78b0cfe15c9f30c8749869a24c724c448af61ac7098f88ea74bd0c752913099484f9930,
  0xad101ada3ea5578579ccb115e7f47b0c9b8f19aa821fca92bd86ab08f6193e2d55634cbb5e884a036352d4a1876b98a0c34c7f2ee2a4a5312d254d153716980d,
  0x871fc3fa3c4f9452d66a9489f8fa128e8896490952884a2a8705b4862a9f2ec4fa022ecb635a3ed6d320a1fc1fe2a
           ]) (by decide +kernel))
           (br 149
            (chk 9 5 3 3 4 17 (p512 [
  0x9dad4b61b1c47a3e47d015d83f9cccf119335011f57a67aeea666d650cb54c7d011e247dfa2c3093f5974b2028f847c7d01a5a6ecd20a47e8232d4ba6c8586c1,
  0x1280a3ecb5284990647bf5074bb34262b14990658c6299e9383aa651c5bb595b4c51f2028faaca990147d26a565892a95311e21ae03070830fd07558de51541b,
  0xc4dc65c0441d39ada9a176c547c8fa840a47cfa891194197e3c60e9cbe586126cb18b0720c8cbe562296bb30d4d1628fbe5252a7075e862c054d4f480917072,
  0x509010ce9e90124e12bb14752d053c48eaf458a69facb4e4849fa5dc1c3c4cbbc9fa32c939899c4260a569fa8b15e5d9fb2520e2accf4161233de23f63ea154b,
  0x54959252d555fa3282c2484a8e634bd476023167af110755a0a3150178976895790510982a42931f45fa0e2ad05849e2af0fa2c58352d5e424cf788af3c6429d,
  0x7a86e626a78b3d1f23f011318f99e8095d3f6134b1064045da4e1257ac457976bfa9b2c5e9566587352d213f849be50724a23e325599280c257617f1941c3f87,
  0xe482c9482a736ba9c244f525aa935a58cf224a102e935ad7622449b3de223dfa156529ce3e3c50919e7e852a0c9327a789fa8f3ade482a4a7e9e35514a24d476,
  0x8f41c2bc97298b115d1e83a4c4f975498bfb5d4ca98b152df2a6a0d3d20e7c88f3e488a8f4b135a593daad8d06465074989733cf94
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 15 (p512 [
  0xa484c12944ed6d3e30c8123511186af41c972c57661482cd423c7331e231511ea5222970fa849e24ed3425c631cd77075589d30480a7c5da3406eb65dac516ad,
  0xc6456a6cb4f865d15410b588c5450622f511eab9113b92ebd2ae9d4f55623cc32bd4732ca507ec922a548ab51d82f50b55dc246599223ccb5588984a7e9b1f14,
  0xdcc5a2862a156a90c453e41483a22bd29a4853238879485820fb154a50188aacb59015ae229f2e66f4baec6192e18701186bb8884493a8f658abc4414b47504,
  0x99623c8650dcc3a86391eab9d4d78ba3aac66a2a848a10f2ab8880fe9b154060e1eb15274bd29aa098c36a0a58a4311579965f9574848a96182a9a53612cb0bd,
  0xd626b1154046b31ad622a9d187016089f2345ae2ab13d436a254d14d8aa76224060e8b165629626589721d3e222b0907c1c04d61d4a123280b048ab36b1c4460,
  0x1225063244493a1b438bd0f15ec553e4c50110d634709144507628911d53a0a29d404af20241d2251e8a871826f5e88f28e834143bb0586404b3a1cc1c1cadb2,
  0x9f13f9f15e17b154f90c5281b4790
            ]) (by decide +kernel))
           )
          )
          (br 155
           (chk 9 5 3 2 5 18 (p512 [
  0x845362b39618f50672c4974862251ccb9cc5442591574f58ad35a71f57d2c4a501909212525e9ea88c049497a7eac41ed0190b16b6444cd4f4a6962a9bf63f57,
  0x2ae0e88c049ca22b1ad80fe7b7ac44c920eb1a033590909534a695a29a9ed1d525fa031115b4862a4859b3994b4c9099a4153510e19d8641ca4fe95bec514914,
  0xa948a9fab130cf6454fd29a98b24649e2992f41ecf5609567ea54cd4795327cf129a5ebf4cd65c7da6242b122253511a3858b2cce5bb0c2d2a2d962a41d81668,
  0xa4251c2657a1625e88b5f987474187ed1d5b4fc449ad262a41c7b62cc448509535968c88ad1cc90ad8aa7a5ec2501888c2a4315242cd9cca44d8c62e4a909f88,
  0x32acca9564b97efd8a8a38fe7b3ed8b1109155a024553d658c545432d62fd0abb4adb07c9cd46597a446021f2a110d115888725c88c0465b269ca22b1adc64a2,
  0x512984a2321658a692a94a6290c55822c447b0ca3dad5309e23b3d59ccd3f9154c6a68fe1c524b59ea42808c38fd8e72d30b788a3e293536099a156fd3244b8c,
  0x13d18a9cbc4cb22a558c1484f120278ce51161906fb3f458e2ab38f621258a3f634a67a25c7b9091d2c5292625553dae9611f27d2a6c71512a988953363f4
           ]) (by decide +kernel))
           (br 149
            (chk 9 4 2 2 5 19 (p512 [
  0xec843d642789218091f9e94183ce6c61452d59b194144d49ab0d3d88c2431d06619ea4151130d4d5bc842ed0158e43071ea4651f7887db34f131d86a9ce696af,
  0x733ee424c5fa8323e7a9fac363d2c9cab67ea8e4984664a65ddd070c154e3e9ebf45d9554058a6594d182fd8f91d445f6415013248398b1da297fa08fd3c51f9,
  0x27dfa8fa42cb2a646586a7929c39190bbcf4c153e228fa32fd187418fd4f6a7093e888a3efd54adc84880ddd83b1a23075d83311f65aac7e94a5bd4c29b0128f,
  0x6c39cc7d8f63177306129c8516326740466bc47ea22a988fce5113f4a9539296b9cc3392e1866729ca98487ed1c978ca0c3f68e3f6ee47cd723d77b1e4d210b1,
  0x62be7898a7dc8519446924768232d099a8cd3ee7301061a9e65c169a41cc3424cb3c63a8cd6c55bf4ad95b33c60bf64241460bf455b2e8a1e2fd9a8f5334b12b,
  0xb5ca98ceb78f892c2519484b7272a291d90992a0a7b011e260aa4bf5388ec85091925352578b3c90a827ea12c58391120ac324c499525368a9cc848eac2629f,
  0x4a3e478c967aa7ab709465216b93d11d24ca99eaa680888aaa8ecf5014e435d4ebe23b01a7c24ad9826788099e60d7cce405094e4c14bc856e2229327230ed69,
  0xcb2dd73089295965b8fd47ee7454e4809168293924d11848b17eb0c24e22609394470e2
            ]) (by decide +kernel))
            (chk 9 6 3 3 4 16 (p512 [
  0x234d21282b108731d3a1555a16ec334e9a30e834b0c3a5af611ed3b1d1c30ece5ec6396269d8e8f1d0c713363619a61f284b0cb1a588f42449ac4f1a3b3672fb,
  0x46254582cd64242460ab6a3c4433d6a2d74759c878aa4221d96335155bcf4a386d4245ea8e1a74784c452118ea3d360b31a587ca828e96b3d484cd2a669cd5e,
  0x73412baadade65a9a59cb72ce5b9976f177479e893524bda935398834d6aa287f15c8765d8cae8d34760b3105baecd3b186587f5dd8e8f3d8a8d30c7a6cc5635,
  0x88890c44af9ea8a904bd167615fa80a42990c38aabe9a94884a2a4b98cc36688ad7c5ea7a454897e99b474a563390cb9e8f590865a63574f5e2444c32c5213c6,
  0x549534b394d50a64535477ea2ac1292315fa8a9093f48aa64f3111fa8ab2d3e5e4cb13efd454bec8563311ea7e8afb29316497d59c84a2aaf9e4618abad98321,
  0x653efd14744a2a5eb2e9b3d20a888a1a3afa4152932c6ba9511222c9212a3a52658fd88a37121826589b78c14f54547abf6a609135dfa84aac8f2128aa25863c,
  0xb11471dd11ad87766d154d3d427e227e92e6b94759d574845593a4b8abc85322
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 142
      (br 131
       (br 149
        (br 102
         (chk 7 3 2 1 3 13 (p512 [
  0x1414cb2be43292bec708ac16ae20ad3938aaa9ec75311e4158ea3cb423cc72beb6a3cdc20abb2d6af618c32be8e9f0c728e5dabc9faf60a5f8cb30d4796a06b7,
  0x121554525a693ac68f2aaada8f4510969a7ea2a0a2b50
         ]) (by decide +kernel))
         (br 91
          (chk 7 3 2 2 5 14 (p512 [
  0xe2ad6b14181ac75f51d76a920618f032ed6bb1aa697050c558ea39451625faa60645503187095dcfc40cab56cbbb59091265da5d372788b1ccbb25cab35aa6af,
  0x2ad45252a2b0e20d5fb1aeca1884a6f0156ec68a93713761dad53a290350c286a6c055b90a2aacd7e5ac706e24c6b25b154a4b1d6d8
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 17 (p512 [
  0x15156199f271717e90193d5e8a1092a52653a8a1fa935d62a67b0ec75318617ea19874749c205478285a9230596c5450e4eafc25761375064282b0c41d1d5e9f,
  0x5ac30bf6192631eb64b5374162b6312149a0641537c1c9d52cf2ea0af619a7057ea1230cafac9012028aa0ad31fa4162a4555962b0ccf93905202c32827c9413,
  0x2d14281b0c2fe0663ad449a4e6188f40d092fccb50932485034255abb4886392b2d1929b849ad57e31cbb325630924ef94e85fc0c4dd8e8190355c24ebea3aee,
  0x8bb7c973454dd5f4707125ab92b48f818968f25ac84b1212498da81903206849b706c36392931d6349c1e62a18f214565ac325a28f058a98eb9145b1987095d9,
  0x962d32ad4ec3818539cd7340c849622ab295154ec3bd864956d317c559214254194955a2b0e7e156cd911aad5c484c222ad382a832922a40541bf8c22ecfd82,
  0x14b44694e5c97d654b964a23211723f5f222cbb5492963afd575f0934054511e5fa0a55aa4e63d430cb9b0a8afd20b1502faad729a9872d5d817d5653b245889,
  0x6415772963838a4d7e212c7212bb13f8297e4893a5dc5434e2a5d92950c854e24c2e912a722d3720a7a8ad84a5a7ea345f94eb95493f22a1378a95281b0e7eb,
  0xa6285273d58e6f0659be528a94556e4f55129a2a42226b7410a95f95e56d8f371158288d4a482962b95d85dac5054b49ba872127e2860a9ba5b1520a7aa6e486,
  0x8acfc9fd6c56c9322ca93d5
          ]) (by decide +kernel))
         )
        )
        (chk 8 4 2 1 4 15 (p512 [
  0xf45fd4e02c912d7a87acc447aab5f157538ab0c849a630c7ecc6d62c4a2a53095dd1ca9901152c9c5855c24849524495ec3b58acc24a333432652b15dade7f03,
  0x5224c49ae529d5a1f4730e2c32159d279690144494b375543ea6444b792939a9e96e2c969939baf8af4a42dd1157e6e8eab2622bd312532764dae864055f2be3,
  0x220b3a4265aad572fe8b0101467127602c33253955d4cb9a724e6c629539a9b06cf0de679564e51128acfa9a4e4e28b6324e5ce5a20241cb4bf4a6becf1922be,
  0x25ab7aa69892d54dea54cfd64a
        ]) (by decide +kernel))
       )
       (br 156
        (br 153
         (chk 9 4 2 2 4 15 (p512 [
  0x39f657c4331e422e4d758b26064248b4de4e2c45d8b17db170349c7d8fb5b99293cf42e606ad95b5add6321f68a96ebb32c4267abad8c8cb5d031fa9bb0e3ecf,
  0xaf87a2abd22a2561e43caf4c8b143e52cb7cadc9b9fa8485cac521659612c42de7a65c2453ebe1969d4248b5189092eafd84c74a8cb3ec659f75f9ebc4275e26,
  0x9893178a828cb0e06bd2628c8fd4561e534fd4663e3c51923e81d345eac731648a6ae36b454af8b8d0d770f1265363efb1437d8a12be1e78a6487ca427aa7c24,
  0x56e52c92be4de8e7a8f54dd3d8a8814dcb93c6629a8a18cb989eaf954c224f9454a3a3a6ac34f8c313761d6c9726f4d938acc3c6b8d769a829b9f35f4663e142,
  0x1b295f7a93765a530f18e18f5f87c7d8615e7ac3c50bec7db2c9ba3e28d274f61ec34fbe49888787ac3d86f925c619628ccc6be4dd3d30d1f1f68fa6303a6937,
  0x27b4d084b4ebe8cc7c78c9c4c8a7669629ec3c51c26dea65d7c5cdc61e4650343e3f312124dc262a
         ]) (by decide +kernel))
         (chk 9 5 3 2 5 18 (p512 [
  0x31e28ca2b8b0a3968bba55e24f51f8caee7e4b44f5465deb2648cb08fd0d4f65a4a954f451d7a61a8f0e2a76728d472133d8c8934445eace88a8d5996c0e4ecf,
  0x8f2f6a3336abacebdaaee619d97472b61e30320658cf163d9c3d89eb10f93c6c73da3bec7e8c39859e86baec6732c9d51bc52d81a2261d0e3e3c53d5d47ed0c8,
  0x51dfa88d643f57294947426b2baac478afa3c55a464f15ba233d172a99494661254cb97a94742622a39fc0c50e228a9639096316e58525536b35f0a335ef6186,
  0xcc4506d64491998a2b571095ccf555ece4b44b56ef12c662c950e3e3c49697a6193d78d1d5325e4e2ae5a972b7176ab2fb1125284acaafa8ec31764498a84986,
  0xf55be42d529849452d462bf63f4d1e331648cd5349eab4cb43cf13f51921e2652935e48ab5f28cd1e4efb1ea2b2192a1aede34798894dac893d49e98ea2c54b0,
  0x6ec512a47c9351ab6534728e59ede4446199a991765aaac3c56fafd1c44515afaa73d13e6199a9eb161f437c890bf49e8c52c68e3166e8f8c32882de1ec527b1,
  0xc72b4beb34f16191529ac734ebe34c2accdbdd6cb724ea73714232ca29e29f186b7af863d9c49cf427ad357e2a87ac45198e87b166e5cc618f14dec75f5363e1,
  0x9c2d6624b9474de9a2a763b3a4258ca9ac73743e122935f1151dcfdb1d1c44a2a1467b6997b34d5f373c45ba8f0f23e78cc58657c61ac749087c7c93518acb4c,
  0xc3186ada2a31df262dea78d1cada8f3d21eba99aab9e215661c3d632ae87986a31461bb1df22dcc321f754f62b1f0c9a39864bc
         ]) (by decide +kernel))
        )
        (br 91
         (br 153
          (br 135
           (chk 7 3 1 1 3 13 (p512 [
  0x2ac596a99f656d6b193533c57651458a3f3f454a0a9f3161937454fb2c6c98bb2c6b2bacc498cfe8efd2d626c8fdad86225435d8b140cbb1fa78b0c78b266325,
  0x50f16bd6cc3187a29e28f98ecb10957857acac33dab613182c546195e84ac5961e2c3514af5ddac788b18297a2f503219152ecf1c9a1347106af93147c2055f8,
  0x31cc902caf5f2fb40d0
           ]) (by decide +kernel))
           (br 143
            (chk 8 3 2 2 5 18 (p512 [
  0x4963b5931afa4d9659c9fbe53d50c84a357654c7340d9e33caf11e2f98e408fd31aec81a1266a0a40dfb67063a69ad36425433f4b599f035188a99f4d3f5f697,
  0x69bafbecb19361574d9aebb40c1759ebe9bb3c6b99ea1ab61096397305465862ee063e509495034d9093366e26d6329ab1bf5617da8c3d90516b63e0a64a246,
  0xc7adb0c4f431c66b5c242fc957681a6ca197a4c8fdad90117b093f69a3f662cb115638cd2c424e0ac765cdc64ac6454c9a69fa534adb2465be431d77630f98aa,
  0x4547b2125794d7c8a980e63b347d192af35cd6b3aec414fd3588297cfd958a0b1cc9466d622a64abc
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 17 (p512 [
  0x9faaf16a90865205017e8b12af1584b2c49581849fa55ea64fd5f9eaeca2a8eabac2426aa5364217cc33257303121424a6dfcb982856a06c32ecb564b1e576b,
  0xf622cfb78a134781865a07092120ba068290524b0994aec24d0382b1e56cf1962aa5ca8a4267f434954d31d5e32c4c596bf57d8632c82a9a65abcd7648cd2129,
  0x522527ec242f5af6111e27a6c948cb3f6beb3d4c0cd1e78d1d76095a3cb543638b11061891250a6c374b88b1094953da6a7e16686d71762cebb6b8f6658e7531,
  0x92b9fd7e062023f60a81d349892d2f48498e81c14c9a68f131e867b7d87b2bebb25ac726e63a2a170f6bf1613c4fd2f916fb2bc05ebe7dc0d9747162126fd50d,
  0xd3c5016469af97d87da7af911e5caae30d9a5fbf4334cb4a5257cc26575308e9b97e9694231cbe325192fe7e33494ac35f5d8325779b4ac7e9054054302ec9a6,
  0x3250f95787cabd061927cabcf62ed26404a6b1c2be6eb0bf45dc26563c545324c381b2c5facebd8bf57d965d8a697e9b32d316489ea065fd35312128aa524f52,
  0xed151934363cac948e6589fa618fb5bd453c45d97b3ecc5aa92995b2495b0c78cf69a286becacfd9fc0c9e9fa7c9653f576a68aecad451e25f8bb4ad934d81a6,
  0x4994309a6884d35157ed948a9f23269a33450d937cc24255f29b5d86324cc551af41facd9ba869494d2e5373f58629b6555d763243f55ec31f694aeec2405612,
  0x84d3444b24f9109829755147b7c929484f1192
            ]) (by decide +kernel))
           )
          )
          (br 149
           (br 99
            (chk 8 5 2 2 4 13 (p512 [
  0x6cd16226d765aec640c96d0d9e40cb1d34a3d0d92324cf09164a8282936bb32d2616133e8e8ac0d3f58e22454829ec98a2b4315e7da5aa394224e074d4458721,
  0xe903206cf4fcc38482533f41a6ec332d03a287ea07058aac4425298a92d9894a157b5d353f56d01b18b19034569b5f22a2be9aa1bec3da62ada52a3c6484cdd8,
  0x125acafa62a2b3cab9065db1425d15a6a6267a4e06534a4a831f495294048a9155da1292a5280dad86176259ec831cc5da6cafa3c1455d3f32447d47aba7f057,
  0x912a52d44450e7f092be33e
            ]) (by decide +kernel))
            (chk 9 5 3 2 4 17 (p512 [
  0x8a06244f257d4796a12ab5d8c30c9af8a3a2b0358ec240d09a2aac58ebea3aaeb914532e0a64977326af295795b55e6e414326be67d0d112bea6a22c33f67f21,
  0x6d1511696ac64da1361071abd15565dd6124d4719e65a9b2922aaba0232e52b0ae4556af45548b95145ca529329c94b0d9a51c0af758199a84ca56320a325fa8,
  0x524552951494d1d1f578a6a03454b467a9a96c54a2894c164a88c257614d949730322a849094568abb1fa9babd8630ca6c54b5a8efd22b292e457cdd9b3f1652,
  0xd3761c56c61fb1516322aa6d7e0a61c7cbea529e9295cc5360a9eaae8e4f81abc4560a9e9055ad4da2a8e41493156a38e74504bbb9ae55905b8ca47e97e55ae5,
  0x42fe929494798ae4a29963f54555529a692998b0d9b030cba18cd2ed864550512d8a9fac335866a8b1f56c829f657c41bed2d5d8b53ec65977056696154d2d57,
  0x368f455a85c85cc54ca4cc15594f467afc33e7a98a8247ec36304996232c14c930c67afeae50e3f450f2415595054dafa8f2d54896c551f0b6aeca44554da3d1,
  0x259b6325a848be97c45a13291477e9228f05f30ccb45829472c299405419e9295891f2b2952628a9e43130548a7a13d314d8accb4abd1d6b47d8484ad680a3e5,
  0x19f0523266aa6968f95348328ac382bf4a286756e0a2033d0fbb5abf058a97d32e33c7d4f848afc165a5155b404a2aa69ec547cc
            ]) (by decide +kernel))
           )
           (br 159
            (chk 8 5 3 2 5 15 (p512 [
  0xb54d1161878d0d8b1fb532c6a9aed9e2acf54468f3125215f4324b89534991063c5aeb1dbcafac66bae6d6a39533476b1e294d358635d631575f51d9e426233d,
  0x1951dbcb3a86aba8ea6e257620b6b1527315982abc55ece84c945f9474d55ca451880dcf16405fa406225ce521aec9153c5ca4a9c7e4a9b23e7a94364aa68883,
  0xd959e62c14bf20a849093f501bb95ea355c9461b465899a16c83b78a35c8c930d4714982ab36f0af4994e64ae516186415192c50fcadaccd24a57c5b20e8a415,
  0x14d224c52227ea0cbaa0b430c9a9ade8fe2c51b1662e86566225656359d43336aabb1862f4998084abc5536794140553516d62bcb7884
            ]) (by decide +kernel))
            (chk 9 6 4 3 4 16 (p512 [
  0x3a1f2d0cb8aa227e8fd87abca39317ea6e43e22a311254cf60a3849ecf59494eaba4a3d557a09639e87941428e9b2d8a8734143eea72d98c0c398c957d0d871f,
  0xae2bd7ba3aacab8f69b0c599c79245e28498e1cc5f1e556cf2629eab69b963425f258d310be4dcb5fa15f5b1372aec74788bed462445dc54fd2127ec3c2c74d6,
  0x57945162baa0b093c4cd43e4a69c8495f5731e522af632af7728a88992af9e89f25c93037398bb51d5743ec657c165acba195750d151ae3c8d78488ad0e5abb2,
  0xa7aa0a624c4794254d3245366363abc960622aa3c14cf2ee9720a58d9e8ae7c67867a2aa0a5b7725b4782947534cf9eaac198cf4b5152af3d559052c52e930e6,
  0xe33e93311579e884d5c25a54b12af3d6789ec15015054a51ca3a92648cf632c32d98b2c67ab28299a324529eaa93365219b5351c96abb6398957334f59ed3464,
  0xaa529ba7b538a8b195e639625dd1d6b1561aef9a191151d46fbadc3c1223c5364faecb1b1c47b344d91533d115d9fa3f61e9728a96a4ea6415492c2b5aaa68d9,
  0xed5328688c0e7a496520fb589053ed315ad762199653d0c5769eab9625d8fd50e06bd8a7d0d037d87ca074351d1c3f5437d8f1336a2c0c7ebee8e5ad4f632227,
  0x30d5b186a9ac622a94a2488a86c528a22e2a53e122fa38a9a236350d9ec705ebec82ac4a7315f281861937033ec31e067dac45dd56c59893151c7ca6258b
            ]) (by decide +kernel))
           )
          )
         )
         (br 146
          (br 79
           (chk 7 4 2 1 3 13 (p512 [
  0x615a66cac3e4ad95b4c6b28e21264ac69a67b2d4b270fd939275d9093f55e2c293d346589b9b9a6c32c62ec9b84b3e671f159324829fa7894751b0e6655aef0f,
  0xbabc5d996d3067b2cd32ecaf15aa584889294cf80bc44cd7fa3bf45f857be65667919534cf0bf679f3335d882c24f11e2244f599901a1b3d9625645d1c9928da,
  0xa75d99b33176b
           ]) (by decide +kernel))
           (br 103
            (chk 8 3 2 2 5 14 (p512 [
  0x892acb212ada286591e56c2423e0af10b2a7b2735e06b524e32d6a4e90556aec30e7e2d66e2657e2fd7733549274fc5960abb0a544499bbc0cbba8e81bc58f2b,
  0x5f8fd5d37137829628c97178c9c8cd1d962a6bb32d373317e6354724e6b97f330cb2ae0a4ebc57657c6b94748aec809ea52a06cb212ad5a884aecf113a5da865,
  0x27175426b254d264f4a32869378891265931f5d891294a49e222d1fa2a7b271dd970329e8f90335ebe4268e20c64a0b2720b4760d1fc5853d7e41abe57d533b9,
  0x80a2327232b9856c14f1a1b06106a9c9d4627f5357d1e16aa759c78a0254e7e9ec9c2b48f8289ea864ebc52b1fcd94f59c8c9e288b5c6391ea190560d19b2a7b,
  0xbb0f1
            ]) (by decide +kernel))
            (chk 9 4 2 2 6 17 (p512 [
  0x245d936f98fd348f864c2457e068fd5c78c9d47a6b2c5fca3afe518fd3c50345dacbfa9ea39469b18e6ba8e51d46bb878669fb6b2ee3e0f1a3c3d1f65cc58733,
  0xbebfa7b2b16511f2b849ea7ed1cb5c7c82a7a4f5e2c08fd2a7374164e1764dc263ef92027a93f2d7092d6bf819472eca9c15039385acd33d8d34dcafa8cad4dc,
  0xcd103618f9324bbb1c5769acd2fe52f152cac8ca0a399e23c482aee7e4169a4154d22c82912bb32e4e20a78ca455613813d45d9365aebe5fc0c2ca56c24fd3c6,
  0xd86cd18a514f1a3a863c4b6cdd470ad84a075f618c94dcb8a52f1335af3d9f8b512681861c9c9d2d5f22225695263b0e7f090a9619a6406074527e41482cfd86,
  0xdfa1e2aeb0c4168e7cc9c3c4ad3e60345a6869884aed015597b4708d2b57fb5b0c949452a58630c84aeb454a68eb10fd3c467a38f194afca6884a0b6b07184d1,
  0x7ad7a99735b53d176b5b5d67afcfc649eaa997558c669fb3f27eaed4e3ea7cc58703082d5cb12ec58547939e33d1a7298490932cf1a282ee0b5720b2712758b0,
  0xf8506aeaec7e6259d7743d3f2fcbdaf9571532ae0aa0863d7e8b1f53c224ad28eae6b8949bc55c3d418f894c14539aef19e99b62c3c4732ed6594a8357283272,
  0x28d755dc30e1278d8c58e0a88861c254731d4b271870f2868f85760b1fa68528f66b15ebb28cbf9
            ]) (by decide +kernel))
           )
          )
          (br 79
           (br 135
            (chk 7 4 2 2 4 13 (p512 [
  0x62ecfd2fc4454ac927ac3a9bec4d9164c4715d8bb4548aa55961dd4664e0a4159231a8fbe44d94f316192e4dea615ec593acb31665aec8aa624557645b0e8733,
  0x18b924ec36690556d5f1f2ec136d32ec8aa8b5f17699a382f62a5dd1d8615f69d1c2ee8ec38485ca1347051c568ec322497325fa4855f098bf44e3d8c39bd1e8,
  0x3f4af9bd1c3f8a90dcaf30e8f150975
            ]) (by decide +kernel))
            (br 147
             (chk 8 3 2 1 4 15 (p512 [
  0xeb4c50a02648c351e0aaf528d33f449c147e8a5829094ab24a1aad2e21247a4c4a9524ebc480a0a22abf20cab12b2d4dd057ed0c8293725e128c883a3ccd9ecb,
  0xd94151cb3c447e9334ade25099a28c7ed347da668e414a12fc849e282a26a6c325617284a4e0ab10af2855328d8669a0aab8a94326e40c1451d868b11e425624,
  0x20e6655b26f96188ca3ea1897bdaed9efd2a64257eac8cf9087ec84bf61c447ca425696a47b4c8f8a919b21829f67a953849e23349994766c14fb4442aea709a,
  0x4159a7db0c454f9b085749915a988aa8f053e666415157d88297f2b1e266a0a7db262fe66510bfa3a3e
             ]) (by decide +kernel))
             (br 143
              (chk 8 5 2 2 5 17 (p512 [
  0x255b454f957b164cd375733852d8c3fac66199f3313351d0c789a61fa8aac4c39996333533a1abe6e564a54442bca58292a7eb2412cbbb1b3c255a6a1aad2ecb,
  0x8454d59849fb3725da630d6725d5e162d30c32ecfb9e9572d563091a67cbf6571112b9987cd5cb1c444bccca35dd0c4d95ea1ac67d8af176a1d8c678cf95a863,
  0xcf19e977d8f935cc329c9795a54455867c853b0cf916c9795b3409d2acfb31d4d7615698d3515275a634c99b24f949ac4b3a6e12ebb3ee66a313d4c4ce4bade2,
  0x7d9fca71a62e6ae4ccee4cd4ebb1f623d769993367ad429d7669a444cc5a9ad76a90eea3a6e6babc257575d8ab69a5c30ccf5d8c334d36565674dc
              ]) (by decide +kernel))
              (chk 9 5 3 2 4 17 (p512 [
  0xca655e22b0522b552848a8a545613110f24ca22fd083619a6484b12742af15829fa7cd5469952a120a97658cb30e8667ccc445a6658d322337618cba3abd5b2b,
  0x5b456a620e8ecb176ad8cb3f6a6a3c4419e8e095335539ba8f1540596c3162ac89d6497a6193728e9bb0c978aab634d2d3f464c8622254cd28e61bf49e9fb117,
  0x17669a85facd4c8d317a5590164d4c529052b7093f5922b249cdc24e9ebb6791555b2c3d62a8495332da7114b92128f052f425d475d9a7150bba3be4ad9094cd,
  0x61f267d84fd84d548a9e24895267a8667376584b6ae485a71513a455a64592d09b33aeca98289b19261aecd3909472a4d358bf47c8d360cfe3e5059bb2c82935,
  0xd0907d2feea4551e96a42d388882d4c54d763fccc52b4c3e576698d34cd833f8bf1e252a2ad326634d1e9b17ec333d1c7c8f954e2a534fd19a69a3c7c867829a,
  0x7558b9204d329d6227454cfb5d916698b947c55862845735cc334d9229e6729c58a2b7522ac1a0a53aeca29e2829425fb0d371a6ab7c91524261aa68092d8ad5,
  0xce5f9ecb3dfc8f35c06ecf4b882d35619bb2ea6177193c496a0a5ed34a0c545ecc45e992a10be464a62fd463e4cf4890552b2c7e909679e2ada3ccc34cbba38a,
  0xfd22a2c55bac851613119e8b1b252da9847a8ec7aa7154b52161b4c3dace418bd6b94323e6e20c5f107636585aa32fd568d72eebe0cf9ba
              ]) (by decide +kernel))
             )
            )
           )
           (br 103
            (br 153
             (chk 9 3 2 2 5 18 (p512 [
  0x89dc3b915a6ac38b0678ad8c5d47b1075f3ec5d9de9f03105af97e9bcae8e40d0509729aa39ba9e9595758a6b0926f2912664aaf190ce51a321fa675fd1e4ecb,
  0xf564a1212c5c9fa4ad4df6095a29fa9a9ce3e1e3454f53697b381fb832552e78d3c4babea9d8c26c9d1e2a1d8d2f1f1262595f3e4996245fd35e32b9b9052fc7,
  0x5f8f861a0c84d7cc18a5618f115e9f032bf1f0f9426a632452d3e06498b8a9a9e92a9a94d4d6a6af9cc52a6a9b8fa5c398f6a9abe619deae4c55316c8347c3f4,
  0x8978faec8b51947084c651e6b91954d2e53c84c7cb6425435faee4e26e35c9747d5251d76fb30d36fd1834849520c52a0a5188684ac303a78f15ec58612819fb,
  0xc1dcd7af92f1f28e4999347e1254df22074390ab576172425225fd4357d099092a1dc84a4c8f1269745bec45b0c17e4697495818fb8f96251cd784aed5202e58,
  0x2ed1f564b50934d576f908aa2c950ad4dd26588d7127534bad5f6619532864797a4aa74992c451cc94e92a274c358c0
             ]) (by decide +kernel))
             (chk 9 6 4 3 6 16 (p512 [
  0x32921e33d41503b9884a0b6153549b1ab60aaa0d6b099b88ab3296d8496d145fe8e861d4330bb3c4ce8320a58aac405e2bfa38f120a84aec82a1297a9cad9727,
  0xf11e233d8c78a227aa74245fb373a95912d27549b2a52414a58ad84b112d8894a1982bcb74777b382ca068abc4a5445423c478986bf0dc7887f15cc649ddd174,
  0xb09925dcb1202a5a2d4c888bb3c44891d062449d55d574729ea4d8c2aeae2f28fbc6c33d2c655d9f5d65a54e6e0baa2b2dbbd8478aef63c395320290dd69e12e,
  0xaae4b736a1d1ca29193a942bb28e287575da2e2228c8332464d0ca530696c44a1a7a28d43a3aaea692188aed5a4b480c0cc72425f8bf9698b8ca6f119597329a,
  0x57e90105c8fa1d8d7b7d9469f9973713a4581751cbba1851d05a1aecce25a5f864d9d5522c4b7361755d0d3f4c98b2ec5d9169520ab1479452f76722d4662cb9,
  0x48a3c0cc788c855b2b286948aca54b1a873125b1123ead28f365f484c4576252a4c0d2131caaa3216a5dc242fd2d849eab9be89b30cf563c46573f28e30d5b06,
  0x25471e22942d4a5be8eaab03b25ac6abafc55a56ee1e2c3a3c0d9614782d5d090426ee972534382a224150958c0c84ab282b1c2a4b5819762c7034b60a51d968,
  0x7a0de731295dd2d818a551a5c0def1b1d1d9661d0c11f612e612529095a8bf4b44bc0d2116347c257618a3251947ac5213d458a658e26caf8531ec934852f574,
  0x65ace4b84d51e4da62fd63d8ccaa9223c33d9d93a381aeae7559ca9d345f5a982d26622a4a32ec55c5ba98a9c249516aa539896970b1549774765c0c2eca396a,
  0x142
             ]) (by decide +kernel))
            )
            (br 136
             (br 73
              (chk 8 2 1 1 5 15 (p512 [
  0xe4c95d8fd455974708f69b0e560a31d68ed37dc7ca1961233274c4b0a4e52c8567a38a349ca72d65d8bb93a865653d95d1d7a55d3f2fd2711693a7e7dd1d8703,
  0xc2fd5e48490ab4b523da62c47f2fd96505192c3211f3592fd762c46494a9932d8f47175485922ed595e941c1dde57270a193a7a18ecb55c84a2b5f27a649093,
  0xbd96ad30ad58ccb699769f987099e87c9a7574fc7ea7eab1fa69b0d7e56c314995d997473ec455faad8953169ac390cac2f68e618ada2ab11099b98e29ab1a9b,
  0x14503acf62aadd1d2d48553176618b19f71527eb19870912a34e7e57cfb8a8abd1e13751574fe8eb2d656209fb0d47
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 17 (p512 [
  0xb11327282a9873595094ae8e9ecfe062243ee5693a6f1514d84cf4959f655d3f256f549d378a884cad039e95c9388ab1d6127e9bbd450c265629b2ba1d1e42c3,
  0x8f4b5479babc4fd311a69bc549fa6f0958b1e56454fd15634d190c72b9414668e8b1fa84a86aca85620f960e8efd34d7f2b9385656728edf31119ab8abd868f2,
  0x4af1525b535794718e9954cddf626f152a4566ba54ac4426aebf4b4b1aae233577ea5abb17669941b5941bea6f3f232b588ca5b575ed3fa39154254e2f6a9c25,
  0x40d7e24ecb2ecd314b032069751af451e1e4556b16f4d62a9693125a997ca134718ea28b17e88ad1e62a08779ec7c147bdcf62a96ab2398a2a5a8ad1d8e13d42,
  0x90f658fd2b5a61725724f0129c98d4d0957e062067da024ae3e1f2fb40d1922562bb0ee47b2d2a2aad33ed03079a4ad458df623da634e0661d97091f69bd167a,
  0xe40cd33d8d347cfd3117615f374acbb848abcadfa47d3787a4e23da627f094552d05d9af0f9aa62959639bbecae96280b2c4267aac996d3afbe44c48aa132b5d,
  0x25a5d5214b4bfa3a7b2b1132728669a131f0aebeea60d79bbed1f49cbba184bc847954cb169d6c5895795ab617681cac81c3eb
              ]) (by decide +kernel))
             )
             (br 86
              (chk 9 4 2 2 5 16 (p512 [
  0x24a99272da1aad9630c3d816e0a96c5501ab841b0e66bb0619f7475dd26cd2d418a836693a51c58e0b4316382d25352cb2d5dbf455c57992c33f92e55b2e56f9,
  0x8d42094c9d465ad1d5343e5a2ec415762b36b87a4e12b0fa3b0e662b226e3250c5726e3e418bb4d64ec37e8fb1dca6845c3e8623e7f1de66c3212a69152ae87c,
  0x5a83dc0c1cd4296b0d8f2ba1884b1cd3202a512a2d49382a5c2965625c9b296129687f4b68e28d871565aaca3a6e5a8879e3274dd7a2d463ac487849a534793a,
  0x73540c814cb0e2a192730552764e87d946bd8652dcc30e4ea9a1f2d12e4fe4eb191f5dd8f0304e96a9a9f85368ea9c553f8292e24235d3f8292ebb1869d788bb,
  0x37d80df6b54c152116de22a4a397cfb4187f1e25710650d1c4ccd4a557c5596c31f6af8699cc58a023d9472032139cacb59f8c7049ae6567dd1c8292b40d720e,
  0xecf14e84ccf75f51e424143c64e27202829054044ea520a7ba686f3c54f15e6392a22daf5f9fcae863ecaf15e8fa6e4acaf4251f99882a0257b354b4d137ab89,
  0x6228f272e642998a945575213355b2bb470cd51d4639a944050958d8e22b6593cdc5ea5a90c3c596d6303092d71587850d7d0f5050111543ebebb8fccc138b1b,
  0xbba19fa9fac45789b295967e890962d39fb248fa0620d4f959215551f2d7493690517a80a92b921e82aa499a93412c44cd6b51d525c9632118e47a0a4a9e2809,
  0xd31a65d997151a73f0b98a9213b8aba66cb29c668f6
              ]) (by decide +kernel))
              (br 101
               (chk 9 5 3 3 5 18 (p512 [
  0x7466a25e2524b92fdfac32862968f77939993c4b124e49df6c93e4699277d9fcc71575198e25a4f430fe49e0a638c77caac1fcfd93b0cafccc9e946afa5e3e93,
  0x2d8a88f82992bb1fa25896d1d0955b1c82a5e562545597a6396a2f4c7668a69dd127a8d31a6c72acbd52882bf4f164d1c5857a9487f63e128282a6c29aa12a9a,
  0x93784d343abf66647e075393b0c1ec7f0fe3397c4c5fa1fe2b4f999566188f14a6489623c332fd36a7d1c31f373f9011867cd5c1a6b130cfe671f247a3ccc3c5,
  0xa893f8bd534ee224f11567dd6c3ecab849e3154795c9484cd2143d294ec55e281941485fb4713a8085763d478a8ab404fda49594145fa84c7d8e562ea82c5478,
  0x6335332c68eabc3c4e8549fcbf66878a0b1508accec30957cac58858a94ae1f30f55cafccc43df65766c7e6e0fa47f27151628aab6672b6771fa809e24d46697,
  0x7a2c1fabf40d0f578af43d1e2fc7ec3d033fccc2f5e258a8a948909628aa6303958bf0b187a06a90fd87a8c878c981abe661d5297d99e8e51cb14c4ee50c15e6,
  0x5d031bcc39f298d7e56879430fb40ccd4e9fc404e63f44a88e8acae068792b43e86af0bf43c81a3e7ea1e735790f3248a912af11f4ccb4fea906f3f95e3f4f18,
  0x4ea035f4bc7c529124ac564a595d153715eac94b43bb8b140414e3e50eb777648b9204f5202a51e28cd342955b3ec1ceb70f28512c9a3c9caf91e3f85ad5b5f9,
  0x5355231d5b18f4734d4343e2a4a4fd4ecdc7ea7a4a8a52349aa9aa1be49d2558e1f2c743c578ae8798f4334e6e455010826f1924ea5440d126993b3d28c95a06,
  0x699933158a2b4726240cbe508954b95b16280d1cada5e0a1fdf32b25234c89
               ]) (by decide +kernel))
               (br 124
                (chk 7 4 2 2 4 14 (p512 [
  0x995f17783a387f538cd4d49d93ac42fea64255360e8e4198f15e4e28f4549cbf2744e976f153abe56c305d9a64b4d3bbd4c4d4938aafc4b9a6618d353ac656ab,
  0x3029c4d91f4725af46b97a98a5a47a84af13682887d4d615089d64c7c4651f3250513ab643c5745c9e6629c4794e4c93662aec62afc5ad268fb34a1a745e96b4,
  0x8288f2bd066b97f2b10555d6216a5ec151ed
                ]) (by decide +kernel))
                (br 85
                 (chk 8 4 2 2 4 16 (p512 [
  0x70c74caec49a9c314b5a6a7ec90996296b5f18e2e68e206b1379924c478d1cc94c8e2143153167ec3908a750d1522a51cc5116c33247e990c95d8a79f9ed7f2b,
  0x6619f67b0fb6ba258a34d274b840e87475397b2bd651129fb245dc9d3711f618af41a064482ea6ac34cb1c82a4e639a65ea5c618c92e92e4489b5aa9d6234cd,
  0x29e2ac39fc0c5392e12d364897b1cd864142ee0a7b96a42d30de3f8c729298c5449cc7a6992bb093d34c95da268e14d31d768ad5d6349c84ac67da26a6524a9a,
  0x2f639d1cd787cc4455531ed8e24282a25933720a52461a025e9932d8fa8225ac331d6315396ac61f67361c7d43988c310f6198f4750e2a24e538f154c51dae8e,
  0x26458a0aa0847a3e50b0e2b4725c2a6bb8f9872d0a4c3d278a92f350c36392e
                 ]) (by decide +kernel))
                 (chk 9 4 2 1 4 16 (p512 [
  0xfc69d7c1b47b78973332424e9a6bb53903454f51528caa65f5734f5896162cac5c88f28d622bf334ad4e23cc709363aa49d20699a9c63a66a9a06a339c7e62c3,
  0x5d9989968c5acbbb79e333a3abe2ee870f0524a1b7c54bb4b68e6bbec5f972548818e6a4aa4f52f4fe55d331f65c849b1d3321335762670310333afd3a175472,
  0x97f499585ccaca33ee42242a4a3e50d1c2ba3e63a4ca0a42282fb43ed64aea66d93863b34952e5022e579524c4aca5ca42a49ee6a998a98f15d4714fb5cfc206,
  0xb2290a74810fe4592631d9a7a8bf43cfb3d9411424d92ac73c60a50562a92aa2beb12f448bc6c282905a494d41642b920a16282d85495ca3c47e025e4a99f65c,
  0x6c50b1516071f95a8654c5cafc424a7abc7d03999032d6a71dc819194865662a934726662d6c53a8681a9295c7c9092b84a82256b5d263e2432b47d626d9f851,
  0xc98a2a2a72b2428cae4625a9022fd122ed1e23df6b118a3ed7e4acc590a0a3ec588b5828f580d351211650a42d39fb2451df6163030836395e819f70128eabaa,
  0x92d329c6995ec51a65194e81c543391522ae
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
      (br 143
       (br 148
        (br 161
         (chk 7 5 2 2 4 14 (p512 [
  0x1ad85caa4f1679450a17b95667ab5823c4a5156c10b981b3c4268a9ac457a10961b04a5c44cf9293721c5165a84d6c56a56c16682deaef72ec55a8c92b1df2cb,
  0x5ad7514569eb272e5765146ba58bb93af51eb2755b3c19e9f99b055b9821213056ea3c1484be478b3d762ed4b27e6698f2161857b0c829e2a9b3e8b2b28a848f,
  0xc12b4b584baecab9f982b72a693146272a3486b24b43d52182a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 19 (p512 [
  0xf98a7ab0e423265495a2a54305176615594c58215a58c2552514c117731275e3255348496f2d28ebb8d63d53d469ab5ec5eb266b96ce4788bb828f192b2d46cf,
  0x8b3917acb0bb32e0649cacfb78939534f104ace522a28f1628bb7aa0b039685dc14c520a55b2c968cb82a3280ab64e21260a5acb3154d4e4f50ab88a06658cba,
  0xaed4b9292e65c24294bb2ac55ab25da632512ecb82a02c11627aa747a98e7dce4628ad0ce4bb2c4f53184c960a80aa6062ec416ba4e8bb9ea972513d10eb77a9,
  0xd31186c1848a3c158f2b3dd6f1115a655274d672bba62a68cb055b0e72187574e5973d10930eaf31535353d656f90bb24ccb82905514c10bb61b1e560ab28a9f,
  0xca53041d4a117669957a9aae12878bbcfc29c87296eeadd64aba973114b4fe1e90b0587054d439a964c461a15a64fd4b5d90590bd6563041474b84c149885dcf,
  0xda38bd486be24a7a993094058618e212a32ecc734d2126e7bddc08d5aada628761abe1b4ab31c87a3c145d93f56c1dd46d32ed862b660c24c755b15f630d3134,
  0x314f6b24dd4ac115a3998e2b6eaa90f552cc5cc4a5296cbb5abe1ae5d97cc760adcbba7e7aa620ed591593794ac111aa9619574fd6eab81c9420ac742482a02a,
  0x930f742606b798855b4eb64050914a8099295b0c26662adadc24d9a4058347b0b2c30559afa7e424a3cc53f5595711f3f22464a949fab4b5cf449ab252922cd1,
  0x95d6415b037ba5680a9535061de53717751cbf59424c781adca38bb51d6f2a60625ca131d472a6565acbb5baac256c351d532ac95956c1bb88917ac3334a3986,
  0x103296
         ]) (by decide +kernel))
        )
        (br 154
         (chk 9 4 3 2 5 17 (p512 [
  0x3cc4c32223f70648b1c5ad6354d8e789769ccfdf613151527829493ee7abb0c182b1c9898263a4ef19592d49d19159af92e2a7494668a1969793c147ebee66cf,
  0x2265b1c2631163831e0a7c9ccc3658c347d8c4c5050f67725dfa788f9105a3c0452ab49163a8c6392e202c725e227caed56156a3c3d1518a64c4672fb0975d8a,
  0xd4e8a90c44f915a7e87323d5e3dd534c6228799a43df2cb618a2972a498f31176878fd9f864c14c3232a3a2c44f90a530e6228ca524cc3a296393b2e8e30c1ee,
  0x8446e664c144b6e6f92f264b4e4e1f288c15ea324afa2aee8f2b17a262fd20ad798b11a294518e7bcc53f0c990a8a3de927b27e4fdfaae9052fab3d6d370ee62,
  0x4c8f39ad68782b1c5dca290e586d64da3cc782b3586304cd31c63a4e889f2cb162a4a32649450c793b2d2632cfd55855993273f4b0cf44564eb188986d313a8a,
  0x38938a7154e622afb4c7e9a634cfda9a8a565535154e5143daad0eaf0ad21cd78296307f879a6d722aa716b82c9ea62ae4c5fa69c16c22be8ac13063f50f4541,
  0x275654556897244af4f582bb14a21ca52864e21d275798e20b27889f2cb3063f67a14358a7abb7cd7d564544b60afd4e51122a9eab2a722a6946bbf6a6a2c9c5,
  0x626b99212f5721c5290f276586999acb568bb32d19608bd3248aa1e2585c828fd64aea4c4f558aec3f64ecb88905087b04fd82a3c9890f6b98e274af454b5889,
  0x3dea7111fa3f582929494556252592526b6163566be65c3d19193afa3280b2429da6878afdbd533d572334399eac1638cb5ad5b9394d54cfda2c1587330d3989,
  0x11526e4dca5404c14868a4855dacb0c54e8aab29278d1c87a722447321c51b0d3921f5966be490986
         ]) (by decide +kernel))
         (br 103
          (br 129
           (chk 9 4 2 2 4 18 (p512 [
  0x4a44c92a693cb412d8384a633f04b5d95b3d55c946596ebe9655e553b095396a4a4b589235271ea3d51a3daac2aeeeb929aafd145cac64254d5f24ab1b5e9343,
  0x55b2d4327569594846b96efd48a8c23d8609396d227aab28f24d762c6c7a58afd4c23cb63793f4cf16d5aec56696b5a67552aa5a97693ab5462948f3c596524a,
  0x56a34b125a1cc8f549834d529860b923c62b516a52b042d57240ab50ecb1fa1317ed2de217cd70cefd30c6b9ea35cc34ab0576658cb0871ccab65ae70935cc98,
  0xb055b4d2123d9ae06b5caacbb10e39bec5d95a53b0dfa9309693927ab8b7398399ecab54c5aa045b8b74ba341ac734b8f6950bb4aec63983193a3d720e69723c,
  0xa56b0c5b94e29e4e61a4556fd16e4b90e7e83f2ec1ce1252adcc93f556304d7326a615639c24a53f68a177092942acbb468da54e32c13f51e2ac7335c2958655,
  0x13d48428e48aad194c4bb9ea435911e5b99c15a5dd4d839eaa4588f60b6b94796e1628f1aea7618bb2a453c9d3112
           ]) (by decide +kernel))
           (chk 9 5 3 3 5 17 (p512 [
  0x5d4bb58c75eebe31cb72c5361639ba4e10f3749e9a284f192849cdc9f3c6af0915a43a6d96a30ba7e97654d3793826eaf59296afc958e22a3b8e6c152b0e0b33,
  0xa9c2559a6949a1d142858290bd45ed534b88f2f648a5cc598ea5dad875db07270ad7e925534b15d8cb30463c96be1faa68a67b1ccfb31f069b14b939ea24e7aa,
  0x2c5f715a68b72ae102c13c50e3f4b939b2cc7092b1d67b1aec6597618ebb3eea64dc46b1e9a12639b2c3b92ebb31c5db057216acb52cc42e2a927d9657d762f2,
  0xc25157e84dd2e4a24a569fa5a8a5a6e87097499cccb09658bb304cb465867d94b4f4791472d0ad969922e56acb18e3d65ac3296fb12da58bb305862d4c16593d,
  0x6a594b2c64fd4bc1c1490bd6229cb0d8f2b05dd5f0db272a74582963a5c546bbc5761769707578a43271277eb0ca50c182893986491d5fb113e5974313135c58,
  0x151520b31b5b1d86272bb54cc349cfc889f631849c9ba5b2c526229c9732dccb2a62dccb829327dcf5218a89778a4c559f27aa12415094464ec35d888a6ca6b5,
  0x6296bf6a630d394dc3998616afd5354998c14f9183244b782cb6c619cf9446f6c70c732d311363f58e31c16a649a5c88936559f20cafda98a59fa3f6a616390c,
  0x20b9f30d1111e0be659ccceb396f632b2399213f531889f22
           ]) (by decide +kernel))
          )
          (br 136
           (br 161
            (chk 8 5 3 3 4 14 (p512 [
  0x7eeea9d167a54cc70c739aa6b727c6366ea9887cddeec31823e58e3dcc7908f731d462acb75aa947b93743cb52acb8aeec922a9f848c380abc2aebea9d164acb,
  0xa6a1558a6ac70521e90c254b2ef59959532dd2714d84a1e15ec6c24f743e2ac39b94730ca5c56720fdb0e1c7ea735f15753a290f2bebb96b57ec216f5da9c245,
  0x57532ae53557472a658caf7a9aea3adc558a98798e4f521212bba9b051f2c921f3f5d9052fb0f5dd8fb190fa0a96c311552d0f61aa64990f31c39d4cc328e63a,
  0x3d4c735c93a1e534abbe5
            ]) (by decide +kernel))
            (br 149
             (chk 9 4 2 2 4 19 (p512 [
  0x1a1357a98af2ae498c12bd091e6a6bb21e57b2d562af0916a3f509478af55aecaba5c61cfcaf98721b083cd4c7a9f653531566a682b0c32e629fa2a61a4d8eb7,
  0x524157693ae4b59f2658a5a93153e53d7e9054f515abd845ca8e584b9b594765c85869f0936598612e1956a87d2c5c9262d50f182b97c8c33ed8b631ea9886b6,
  0xa74d7a9972182531ed56bd294f93985d8a169b27611a6262a0c155935ccb9384baeca735ec62ec64a2b630bd4c6b4988a93149cc17e9153f92708f9ec561f531,
  0x992a394e49cd725d5625c8f16d0232c25d562bd3abd196c93c8ab274cb58d4c55a02bbabe47880c14fd6493123c9d5ed85a61a66bd4c478fb43c314ced321e69,
  0x49d49fa12a182b1e8e3ecd313d69bf44f50569d5c8a90569b1d862825899219da665d1c6998e50b0c425927da7642930c915e7aa129d12e53aad766b87eac493,
  0xc8be41527565436157b0c5253d7e92755e1255e2a60c4b95eab9fabdaf8339963f51542484aa73d3a942d30cefb1277ea7e3ed058a8aac9d3f84aec3246586d6,
  0xae43909428d37aa741fca72129bab87f29c5fb58fc8794b4d97651ed67b2d62ecf6a124ecb54858d474390943d4e3f50593d4c565013f502c188fb5b1c55cfd7,
  0x8ad5ea614e438f9a387b23d47b5ae48c887a5898d5d0faed4f1640559484ab9fb5351c486b2bbb0850d1c9fa9a2ee0b5913949e2b016396b21d470c143a8eab0,
  0x9a48d47aec51d8efb18f98a82509a7638c7af88287334ea727a3b2c11ea721eee2c6a5c3c414fd479ae2f90f53aeca3a4ed324e31437404577e8f94c61243d4b,
  0x5f50f1613aa1ebe87f3250551c7f5714e0b53aa1f2725e0a19297414a79ea3c1cc7cb5cafaf82fd4e8e29d472d6ab9525ed4c7e35c5f2ae733d882
             ]) (by decide +kernel))
             (chk 9 5 3 3 5 15 (p512 [
  0xe8a998e5dbf4a56187ebdd264dcbd8b12eebf4b0855c96a52d6d46b71864550f0937ecdda65bc4fa12b124d46096fd136675d8d32ed2e11e55aed0f5baf662fb,
  0x2d6a651ac60a3f421cf77e94a0ae7bbf53ac38aa7c5d8a31fad3a389b92ed319261bdd3e930ca2ec32b074782abe60c4f976c357e2a2ecc75653da9aac27cbb7,
  0xeee2f68ec30b3a12c3a3aae7e2dcd32ab1508f6199230cb756a8f0552d167a1ee318a943bf463885142957e88f4eaeca527ac909d328d35149b9ef5307b84b24,
  0xc7ea1e34c87af6ee3da7c7ca1e5b8b74dc822dd36c3478a697a8ab0ca3aed3a2bd0f1874725ca9a8eb755c2428cbb84abe5cc2d70b492a6a630cbd415821535c,
  0x2a7cc3a5d166e0579fa967b03da8d6f5f296425125667f4715a62963af9562768e58cc3a2c567227efd43c43c9f619262dcc31fa878c33e4fe5bd4d021a65ba4,
  0xf5fb314fd7c3260ab18af1dc9dbba2a31c2dcb5abf05aa85ec54fd43d47a48c32dc8aa7c8a8d34fd54fd27ec914747a6c24699565b947619613134764d5fb186,
  0x1c1187323d36d1937205969f26e55d274c4ee55d275389f4c52eab84d4c90a12ada6255ca30b184a027ea5d7a4145e992454fd9cc242ac2d60b5328cb1849ee2,
  0x5404b3aeb1556d5e9f06706b61956c110155ad60a4c5ea09c63d1ca711e1f901a3b0c57a624d9865392780a7e2a1869f7b8d18ab7acf426d3f317e93d4dc5ed,
  0x4798e6588f1dd09282aaabe4a50c9ccd91e58a9c47aae15b093f6b23f4473e884d5ca35492559e02c327a5ed71454fd98a4e618891ec80a64a5b0862c25019b9,
  0x1972b49b1368f28c8a9ea98b1c8091a6498f3706923479
             ]) (by decide +kernel))
            )
           )
           (br 124
            (br 161
             (chk 8 5 2 2 5 14 (p512 [
  0xb5b8c13349ba7b591ee1eead284ab405464dd9b4d1829cd05860c925ab77b85bab58e12d7709a9b2c3d4618d7275d8969e25d98eb0d254d4e53d20282d659747,
  0xaea62729faaed655d592c64e0fed729c534fd82a8296ab53926687adc5347ed860aa08acc9d0f606a6c1027a993acd61cac2d4bb16b4d16aa0a0acd2bea6aef6,
  0x5acd719280850c56822e60a2fe64b0b095050f2128295b9ba1f5958ebec308ab5d09558d7159aba
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 16 (p512 [
  0xd618618c393c55f645541584f19c83188156496aaf091fb31a99052a70920b31b0822b195cb34bb49adc15e8918d31a9926ab0cda5956878fe60b0c57d1d972b,
  0x4c8293d8aa1e84aad6e20426cd77ea4e8e3d441495a995649855a7b535855efd073829491573d0955d93afd16b939ea5bd36a62b33d506c2c11faa98fd8793ac,
  0x914731c9d61c9e9a05198ec32de13151372bf6184866a9b094567b475044558658cb59b9e32d9cbec35c933048fa996b2b26ba628487ea6c84a02ac9cc9347d,
  0x33449deca5976a322b339e93d4ccc315e4f8c755a665554708131d8655ab32d4cd8259d474dc51d2c8a8ad456a7335b82a68f4dd6f3328e9f93fc6a66baa8e7b,
  0xf0f5553916ac9126b118e536128ca1ebb98839cdd0f1614de12b18a991e44d7d4660a845694ac9618af58d0926e57d7c334c19b972c34fb2c2be8ac24f19ba66,
  0xe58f095b95f136b5bc44e972c34faec82a9a4050fc19054f6d6a994917a80d4d395350fb1863d7c2b5e240d4ca9d34d59725c4f72b6a67329a4316b4ba4e122b,
  0x6cfd4784dc94b7638fd4c41ad5e8f4eb247e8c7102aca850f0c784a7287b26be17a82bf49cc3c40515a998f63066bc60a8caa731092a3c81a988ab4e8fa69254,
  0x16e2dab74b1ea5655a31d227b2124551e7ea6c4da0a456730f05655a456735b3d94b4e49f358b72b4588d644a8cc1212a9a7536a12be9b87b5
             ]) (by decide +kernel))
            )
            (br 85
             (br 161
              (chk 7 4 2 1 5 16 (p512 [
  0xbc0d5e535ae24f099fd4c534f55045361377819ae65adc0cd5e46a1e219464853d4b51553411cad2864e5bcad764546d535032942555e5291539a1d9655daf47,
  0x1182525fb4d5042be2a146c12bd0ecb1fa2af155344952d0c17ad364f035d9251825293e1e2a32d473439094bc9c8ad5cabcdd9613e23aec8718649ce651b2cb,
  0x5ec
              ]) (by decide +kernel))
              (chk 9 5 3 2 6 16 (p512 [
  0xa98265abc22a5d32dfa5696731d3760dac31cad2d4bb1125db06124c5012ec8499257b1d67a2d4c81909234b1638c12e57747a690314d84a35410f698d1d6efb,
  0x5eb5a13035bb2c57864c0cc7a98c740e8e28ebb0e6608f6325596195e4db1ca995e59d5928d8651c8aab4c963a1ca2a6e9f8cb1eceab3a5dfa28c4759d3721c4,
  0x4c657476387d0e7591098aab42f56ac918eb09e260927212939cea640d861f4c954cc357cad0e2b4648332542ca4e73958a651a068924f01073438de934b9631,
  0xe993d93715a37a6e771578496aa721d1e06f5664e63aed0f316ad51d4c98aaea5ade072513e47857a126193e7521260a8656818ad3266e163034ac578b1818af,
  0xf572629ea7e80a8293d36a628d7f55d630c1a0a4e9ea7e2af21304c92b69a1467e9748954dac304fd5da1e5684c6b2a4aecad426ae4c4acb050926c62ab4bb8d,
  0xeb193113d8492b296634d3f47e937a69362aa90aeb4d3f6ca172fd2622ed8e9fd351aa0d1e06b726216aabc9c9b478a931d461625aaa428cb593ace539fa8f2d,
  0xb9032067559c568639d656ada976b22ab5a0629480cac56c0cea2945dc0d6bb3d4c23c7b59da6518be579032067759ca75dd1c5d95a2d6c331d5395a869ac127,
  0x7b1475d986a32a6939868f81947176a930e561bca08df773028cad663cad4b10f27e8a9bc98dde063d53d464accc5155ae575321e5d98e206c5235524ae5b47a,
  0x94e4398f312973f8193122a98aec84b4e57472ae6497d24e98dae56a5857c0c84a8ad326367a39271a696a073111a64d1509a9d34a394627b534fd470b926e62,
  0x29c39cc54b2629f8c345458d2d5dcc49fa6287819271a693d6c6398669cc6575327eb384d
              ]) (by decide +kernel))
             )
             (br 161
              (chk 8 6 3 3 4 15 (p512 [
  0x1aed8251537a685da8e2a4ac3d976a2c55262c6bb2ee9fbc4b1aee9fae425d7278a4ed70329a569825b85da8c1be2a9b94a93818bd55c24e6e456c36349d9747,
  0xc190a935f1715664f772bebbd066e5153725a9bd6c5c5158499b6b1125297156ce6172f74dd86b5ddd6e1717b9930951464c9c25eae939579ba7ea6cb2560d75,
  0x333f41ed5a2950f564b7608bedad52b91272bee74514a5150f55e2aa6d4d872b05d24cc9438519523791eb9b58a2a7a64bdc8f49eee0a3a6c95211465793e648,
  0x5ad4515b515854deb2b18aca828a91e7b08796d825f4b751ae4bbb5b0c849825bad658c
              ]) (by decide +kernel))
              (br 146
               (chk 8 4 2 2 5 14 (p512 [
  0x394d305764dcf181d7e66a3adc536ae78864962409e331306662c74d14b98a7b6b29a9babed5a7b335b8f1a38449833321e73485414c4439313066e81a3d86cb,
  0xac34d03a9a6ebb8d327e5d6384f31d0143a3d36c3112528f678d1c159a0a7b7362c93b58bba9b414f47aa9b3f5d8bbaae55d37a6d7d362ec4dd8e5dd350307b6,
  0xa749c7b06f57d761acbb48c0ec254c98a9a48563412972d0bb404c9a590f5af1733101526be64b4d8e40d735ae6e34c3d94a809742b34b3d95960a635f0a17bd,
  0x534c10a5d5d27136a5a62c947b4cd7206aaa022bcd33d96749c49cde49c0d7662c6b21f33b58
               ]) (by decide +kernel))
               (br 163
                (chk 8 5 3 3 4 15 (p512 [
  0x62bc9b15f2b04798c5348697273eda62c4fb21d460afa28a92c4bb0e65d963632ef2d9894a58cb0a6f311759895f45a6c0d6e13e63936d360c8724efb58d26cb,
  0xd398a7d62fd28a2a49f314b5498d315e90c0cfb1a69f21d620accad3163851d2d5fa289b9bc0c515025c89b202a363bed6e27d631365d98f0318f2b60d34379f,
  0x78aeca72bcd72c6b73253e4242ec959cd9a3dd4c369422fa343eca2aca7c4acfb9f93ec92069b9f6b7498a288998a7f032428485f5a85ccc52144a4c9085bbec,
  0xcda5b4ca30bb31cf181adc5151512b4d9f65ddde0619a6b8a92e5494494f031772b468bccc52b28a
                ]) (by decide +kernel))
                (br 79
                 (chk 8 4 2 2 5 14 (p512 [
  0x28932e4a564a5c334b1a5ca399cdc34d3156eb25ed61588973f4a934d924cca35356152c9c2054a7ea2a2b4a564ab2afa98cd14a24dfab924e43a3c44abd86cb,
  0x366e45495a6643cd34da6e514239a733a6b044f475608b724d2721e2afd182ab90e9ba8d1ec314d55c5da6caf998beac63894d4c5621c4a564d5d7719a28d725,
  0x4998296a62d31261468124efa225a6b135c84a4e6b912a4b25fb531825b90f99a922bc5baaf5f198969fab721d2721e5bcac7e8a928d6f335c89b19a16efb60d,
  0x1572bd4d4ac233155192628c93988f71ee5dccc5ca6ea3a6bec5daee52893564a4932f123c
                 ]) (by decide +kernel))
                 (br 91
                  (chk 9 4 2 2 4 13 (p512 [
  0x9312bb8b923d8658c24ada9695a6745a69552af4b14b6319295d342c50f998b2b1d6195d7c878b924d52c3988a956cafa6e95a66abd1495957b598687cc682cb,
  0xe498ab737263452c684a8aa30ba28d72629159b9594c6964c51525d4b5da076b99d342e54595a6e4cca298630ec35958eb68a899d252d30c95a6e998b94dd875,
  0xb1a7a5dd7d364852d0b53de6296d2ca594681cddf62636b57ca556433692a0a627a8cd455413d531b5b1c1f6a5d7d86b915e7dd165619a2ed2b56d87590c761a,
  0x4dd654f4619f73329303a29030fb99a079b29640e669fa6e9edac49a065da66262fb40cd7b59ec99a5a4cd779f9031cd3398b0eb2fd18ebbabe9b8a3a582c66e,
  0xb3d3debe9b13d57de2bb2629e861a069eddd31accac30cbb52eb24c5094ad03566bf3312b98acab1aba11561ac72b40e9228d039b909454b1a2a4acfb98e3e7a,
  0x1733ddac22
                  ]) (by decide +kernel))
                  (chk 9 7 4 4 5 14 (p512 [
  0x6146fb4cc49c9d720a37dddd53478569cc4d8dea291ec11824b53380a8d0e14af721c3250eaba3d5e30499aab4d0c15569a8755c194ba52abc5355ec943e6ecb,
  0x8b4d52844a6cd3cccaf2023dc8ac0666818896bd366e1ec8aa027316b29e56819bc53a5656856a9d4a06dacaec36a9cde4b6034d1455364e5dd4efd47b04a992,
  0x4cbec21ca32eccc7e92b24eabd04af90e8acccba98b1ed64554b4fc26ca76991ab90af95d14568ea1dc7b5398f3fa020ff931ee9b132a7235724cc53cac99c06,
  0x2e4a343c50932538d34cd0fc2a067398a3c43d46bf94b638c70f637c668a14e40d2b87aceb931eae2bc95ae50314e8092d59d729ea8b5fa69032569e904a3264,
  0xe935ac1853d3d9327bd6662b912b2be9a21caf1339fc25490f737b1f31a993312699cc4bf9934dafd146294ec184398f5320664a574d3d84394eb1a4e938a8a1,
  0x95c851517653cc434e5693262a9cb417d0fac9623ed335669a127278a9491334aeb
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
       (br 148
        (br 146
         (br 85
          (chk 8 3 2 2 5 17 (p512 [
  0x4e1305818a5c251512b52e12b128ca5be5a7370b752cc784884afe2a35ca5a228aaeca3abc88b1d8655cc7658f555ca98abc25458899e8acfca9a6282cde0743,
  0x8287619ae17e9ea7f2b84a8e40c7f5bccb0c921ccb95a976b0d32ee5681d4c81add4782c3ca390f454d76390f4558218f0918263d55961624f559a9c242a67f2,
  0x5d95a9ca846799233d5a5ed145e8a9b0d77318183c60661867da55733654b0cc7629051449316ebf17eb150c2481a1283d1430e12d795861b3d1141d038acfc1,
  0xa385ba977d2b67a414439424ec254f61b0455d4b848c3296f52b51967d14788a28393d13d84b259f392227c849952d3588bb176cf4457f1505dc1441d8657b14,
  0x11133c9e8f957a8e67d2c67c0c3e696bb09abe4cf41c9eb2e128cbc4818a3b3d07849ae41d117aaa428a025f8d3
          ]) (by decide +kernel))
          (br 103
           (chk 8 3 2 2 4 16 (p512 [
  0x9618bf3d4f12129c94778a8c4d57a20a84af515519054554a41482a12a156b0452a0a4255aa96588cb5cc30b18ca121870982cac8ca0a39a9f0729e4dafd7733,
  0xa4bf459092db652c6bea9887455192aab395a8aa329cd2d464acf714b4fe567bc143c60b074547a9423de0e8a92b41e0b370a320e9d789077bafc3de0a8a9e31,
  0x2fccb3c613455488709fc260ac30b1274ad84a2abb20a78c658f2b05fbc478a935f81882b0d8e20ac342577070f129652eaa9fb1ccb95cdc5f8f613a46b04f72,
  0x2c32fcb7afc0c20a78c26063f9ee4dcfd8214252deb090f58aa0af128e52daf19206a3b244dafd764142ae2f2c612426b30326c4f612cb109829ae4155abb202,
  0xf72a4f13248297e64a2cd48a38095a9c9934b1538297e64aec0a32b4a92ee0b6b52e12a2c45150f1a6abaa9a8b191865f9963c5197b861a1252539b5878a3
           ]) (by decide +kernel))
           (chk 9 8 6 5 5 20 (p512 [
  0xc294d31765620709042b0e12a541d5a176b75e9051a620e5494b2b40c699075490aad057cfe573d0b24695aa194a9d618c74ad0f21f075bc242133f81d1622c9,
  0x2c2b9265195e45cdd4313187d2c30cbb137acc3c5790a5da1ea12fe1230cbb1865dc25154058228e36c1450c548cab5532b21e6395e414a6ab5522f62acb88ad,
  0x54cac2cf5f9f93f3e4bb569969bd0c589032b2a7cacab8bf4b618f94c50f658b4d554b2d2838aaa1ec1b2d6443d866590f9bcc6d63368e4fd315dcce0a212a9e,
  0xdb18ac64bf9596b5642b4bb52e133f464a59273719a8c94a60909af8a70d6a58e653c2466c3d865cccd212f55d9473e5072859640d1932c5dad283d549fa0ea1,
  0x70d78193f52e5663aa428e49abcc795a76122b48192b4ec24a5c558337888f1414bf51c2b4a9aee7a90e2edaf0584a2a222af4cd7f2ba1b0c8ca0e9b976a183d,
  0xe2aed343ca1579768518e5da7432d3abf8490913a8ab144fe128aa8484b5d5229d152b484a7a9d535832b29629681b4c959ee5e858b4d0515aa136abc40e56c,
  0x6b12b84a1f5f9a89ac1d5f26a43b055d26b09ac93f4c5371ea9bd4c9b9ea4de3287d7d4b338284150e0d72ee13059fa0f0307aa3443ab49ea7e34ca143d5e6d2,
  0xa5caca586b86f53cad033892b0ca16c9b539ee6f43c3c56657192929fc1caaaa6af8deac8d77b931498c535c849f283a4e57372ae4c66e21e0e8c8cd43d091eb,
  0x1426b8d720ea15ebdd159981a99d0110969a32b115a305a73d0cb8a8cba5afe562b4a9a4d4b294588876095a2ae9fa3cd79eaaa18e7334d3da995f27a7ad5ccb,
  0x8cc1482c1c83847c54f17c91588cac4ae2a88a12828d3232f941562bb22a3d5f241e0acb0a6b4cf1
           ]) (by decide +kernel))
          )
         )
         (br 161
          (br 124
           (chk 7 5 2 2 4 16 (p512 [
  0x9f4b7d8c15f9eeb7186a793f4ccbd142c17d96d53de2ad959375553917a4395752d4f568fb5bcad562a70930d451862ed33a7933a3cac67a8ea59e2f765c5507,
  0x31f661ccc51e9251d760bb61a84b9294bf0afd3d9e6189fb0e4ead18e0bdb2d7d4799adc5ea66182c39393fb68b7a2a8df67b8b92f43360a7db0c335764b8bd2,
  0x1691824f54db5a8ec
           ]) (by decide +kernel))
           (br 85
            (chk 8 3 2 2 5 14 (p512 [
  0xd14781cb416b45a12bb306569bab498a7f078285b95b2b41c83bc496a56f54dd9e28ec19383d68f032d62f60a679613c4fb3d68f27081b3eee63903a3cad9715,
  0xb21678ad3049e867ab4c18297a7ae6c2b60a64a236ba38b10ad829eb1133c82c85960c560997097dc9c819f628f2b2ed7e7a92b2dc2bcf195a6e15f2b4dd82b,
  0x2c5789fd4d47828a9cdcc741c9ed1c83d165b031861f6c32de2216d3c67e2b4b7aba8f2b2073727f0782839c1c8188d82a8288cadeb211052fe22a6a8a7a87aa,
  0x15931c9e8a9abcaccb5
            ]) (by decide +kernel))
            (chk 9 6 3 3 4 17 (p512 [
  0x5bd45d572619e27a8789eb47998f79bb2e2a41d110bd4f60a96aec20e0a7a8f1416423c45e883829eb472ce50aee2acb20a8a9051554571aa6c8567b5cce4ecf,
  0x2b28b0382ab64218651a0630ca35696152e5ac11862468a98aa49f890ab68a5e8bd98aec5b8596d695c1cf73ed864152d176b728daef116b5d8bb176bf818bb9,
  0x8e7a8a7aec9ca9e4f68f8910f7713a63976b11e32b0b5a6e5fcce0e26e5dbdd2b3060a28d8ac325a2b2a92c60a176f58198eb91ea99a2240e0ad7061ccd07173,
  0x8bb21281da4c7b2961314a920614ac2af589152066497f57a3add531538a8af31d472feaa17784983059f8bb6be96c395c446b8ad5152d82896a8a9bc15077b9,
  0x9565317da96b781a4e2965b98e81c25593d4415ee639154142b60aa908382b040fead8293aaf61c9d961767d993031768187db0434abcc762881aecfbb094b65,
  0xe4acc120e99aeca7b2c4ad6251a8228258c0cf77d89bcc5965dc556f470a5a845195ebd31451a42a9aee60c15016194b5b93715e20a64d7e7e28e90a0a35edf0,
  0xebb13750606d720624c6b29cbbb28afc0cbbb599617e65b345dab5872b18a35c4ca0c97668972ed5ab18aadc3dcbd2ee2a0a37bac4bb14a66c84f1325962be0,
  0x9fa661cd4f56996f115a3eae6432b2d2aca9e40e6e9fa0e2ef031f681dac40cc129cbbaf9cc81ad661ae65625d6b4ad5b65903206a2a9e65a8261a0f5513f81a,
  0x15a64a2acbbb85298355404c9a9c9cb2927998bb913271f71565852bed3360cdc8a91543c1cca98a9994b1794f41c6ba0e931bd0e4cc53abc35ccebb1165dddc,
  0xcb30456d96b995b22a64ab4c1438c128cde1b4a522a38a42c1
            ]) (by decide +kernel))
           )
          )
          (br 103
           (br 153
            (chk 8 5 2 2 4 14 (p512 [
  0xaa3907416062d8c1584849ea9108a8cb2484a06ad17b3929a4557a24582548453d59220f054d55a9cdac8aa07476590720a90b245354b7aa0abf19683c657727,
  0xe8e1825260ec3087a4a8e17646d55969cbd54d29b351e315b5c84818819873153e0a7c9030bd82cc54f658789eec31767b915295e2bf16251d873783c6462a2,
  0xa93c56e3e4c320abb40cf11e2f5a38c32c49bc1d03b5b2c8382b4c558c25f67ace495a067d8f58a861cae0a454f51ea3d5e260b2ca797e414f595aec41e5a82c,
  0x25a5fc24f526ea9ad62d6c741882caca340d82c325a828f14160e40d073d57ebb1766b9e25f89560bec829575d841e0a95b054a55d079a8
            ]) (by decide +kernel))
            (chk 9 5 2 2 4 18 (p512 [
  0x651cdc658bfaaa423054527ea2aec9f9235d8293941c5363283af505969090c1aba7f055681965aab4158a4657b28e82882d9c8b101b3afeae3c6428cdae7b27,
  0xa13c58ac390cac30505212829fed63c5092d650a5b056394d4e463a978f1e282d3d31a9832e9e7abdd191ee88dcd3f222c310922283c1483909aaa72f561b1e5,
  0x95af935cb78aa034d18654c463218e8711a65a0af528a8a9eab91e23060a8a9ead720e11b5753d5f4fe0a9e89d32d057a8526ba9fc149d13af5508a4a7f05568,
  0x843c14bba8ec5619054548aaed26a912a2ed035684a88330d5b054d5f624d0364b1e2218682c54aca628ac0c619058a9e226deebd10326e62a791561b2c0c15e,
  0xd032065dc1c2ec83a9a06c1162a9add7e3d4a5c240ff096bc0c4260aa3b0c9ea8e284ab455764b88730e7e0f64198705297157d9051ed7ec118a4146d55e1280,
  0x2e0a55cf135df27d905b2dcc9c92e2ecfbb9b37537b85d986672a44c50930eaea7b2c61a9a2a6f765bc4fb1f339a59031aebb25cc7206a6bed62424789f35330,
  0xf44255b054055219305109619af735dc440d78cc14c5aca2a315578482f60aa31194ed5e62c118b3905ea06c1ab82b58245a1357658719f851d9705196609033,
  0x22b19115b5a964
            ]) (by decide +kernel))
           )
           (br 136
            (br 91
             (chk 8 3 2 2 5 15 (p512 [
  0x54ec382a9a5f48d4fcbb91aa54c430e1eab884d5d0faec167a21e35c2484ce41af0354cf6af0a3c0e0ac15ecacbe8974c4485773f55c5da0a55b1e122ae2af5,
  0x8ac122a82b1e6efb05dda4c77d9565f90318e81a4c8195d5b6ca8d2929fa9e98ac42ecd7177311768d8196d31cfb32ca92ed634718e5787323d0326d76ad8a93,
  0x5317a829574784a0337145b99091777721353457173f046cc545bbabe1613062a56953472d33f84d2c314c156e5a8aa9628f05153bda96adabc4151235d5f54d,
  0xcb30d31182bd9732f777157
             ]) (by decide +kernel))
             (br 149
              (chk 9 4 2 2 4 17 (p512 [
  0x66a8aaad82bd2fa83926554be9164ed2c2858e57916a96194b30d961874b31ca3cfd762ac31cd361d2e2a18e2fa5489299698d32ed475593734d42c357e42f5,
  0x1483ab4cb10f61a14971a62067b2755614f0f45586af12e4794e8390f61875a3aee122ecc34fc52e13354567221d0110e808fb4b2f29bd644266b3d176a3a024,
  0xa9aae7a2749888d448bf3d94b3d1769e9125793b356187d27e30e964b85795b6d8a9372ae426d18624d5a51cc32b67aa9109a9b060a80b142ad47b4a7e4ba9e4,
  0xc9f9828d15b4994ea58493f2eec3acd767a2d315304439152bc972ed262acfa30d5309169a9919182528942ae42b49b587592ee454a760926a9d3d5b051562ca,
  0x251c84a1f5354aad2a4c4d729e8d304ac9826ba1230cab29e6098d53368c32a4fb5d528abd1d4b09ac311624d5657c6d34d628d13f49a1ea594ea509356cc13e,
  0xc426aea394926f0326ea961869a430958881a434713f84a4287b0c4fe1254ac6ba14faeac453d3527e87d751abe8bb3eb0cab89756eba2065d92e7d2fe2a51e4,
  0x32d5726e5d52654ac457af
              ]) (by decide +kernel))
              (chk 9 5 3 3 4 17 (p512 [
  0x94b5cc55982c0e1e414b3c0443a8e306028b11e50aee4e2a5312b25c8c554c049bc245e8d2f50cb8d3a3b073757e1287887a8ec10ea64c266211705a2c0d574b,
  0xc32124593b4763a0228f0528ec3548a3c1482af582ab9bbecaca6210ebb996ad325594053107bb26b3ab68751c9ca861280977a794732662fb9b945176c54542,
  0xd4c38ab68760d7782a0210b0908aa8ed6a993af710f84a9eaf1124eb057a2b68a90f4e487aaa851469d57c25010519cc9d84a02a962b0c414bd27441a1ec3848,
  0x55cfc2ae122ee6a30d6b62a2a54cc91535ea62c34545d9614f6a6304bb2b4c95ccb390598c258630c5dd1c9755c0e7e0d351af4c915a54ca151d617b88acfcbd,
  0x35f55cdc34cbb525694655fb596b2ecc91194c6d65da6f7702d9eed68727ab997e83a6f096182a4c1a99093068f05145af99d21337466a72d262262bb2fe1315,
  0x21e630518ac318230662515474665b270c78484e4db09126bbe2c64af219309a9a8ecb28e8b61882a7b09454479462ba4c31e12988aaa9b09bd99747272a399
              ]) (by decide +kernel))
             )
            )
            (br 124
             (chk 9 4 2 1 4 15 (p512 [
  0xdb0f3ee2a7aade732b0b3d353926e4f58b0f465f62fc50861d160b072025ece41f4bf60c545fa0b19105878af43cd38ab2c17f538a8bb87ade564049cbee4eab,
  0x849ef153ea02af21361196514973eca12fe2b4d0715dd53a2c1c8294580853a0283285862fdf6c15b857becd328a21d354dd9a5f55fa58c59ec3c54c3eb167a2,
  0xf58a9e28393d115cdc244546f33d1433d3c2bd4b5d62b4d0c13c44794d3e95aaf8a96b87b2c4c60a10ebbd144cf573166977076189891643d865ae9e45612cd0,
  0xb1ca5c3e2a8c907514a7a730f4544b60f090f7838a7bdcb14253987a2acb10551e0ebb0a395fa7d362a82a8a32e72fb0cd65976b0aaea6cc666b729a28b55284,
  0xd0f658a7bec2ec9ba852d7da6626f3365c3c9aa664259a5ec9e72232214cb9aa5acd3d45d9351e269d159a62a627aa134713722d5b8ca1e8783b0c51c58aa684,
  0x20b0749c2ed1965bec28f014249aa8f33938a396b7dc9c4de2b33a6a1e53c98cc
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 16 (p512 [
  0x4d21a387d1870fa9853976c356aac22ca79fa1e334bdd26665ac90949456beadb0c81242a3ccd76565452b298ccc99b0d963dd7d2b461977154989355ade5707,
  0x1543d164859760c5ea2a8757847c0453a435922b316084c8c73e9836d0a7a2996ad335523d44795e9332576c30bb22b49aba6e29c4557ad327e8b192bbb58bb3,
  0x49292b3af63bab298b2c64a42bb282789774728d6e1a656ac4cb484335156388ab1c66a442b62a85698cd18b7b1a6891a687a628ad7e7e294a114acd19a2b68b,
  0x658af3d4c95d8bb554bfa4cc91314198eacab7490eecb3d4989ea65ab7531166588ad25554fd273d66a3c59232c5bccb56e927acd4c9a9a1d8656c8b11941ab7,
  0x34740c43aee81aa6c322aaa9924568e15f1516249d5547325f737186a594730d6e2ac5b265495e8a11655a425591828aa8ea190caec2cb1162627b952b93d4f1,
  0x4c853199a4e4dc5ae06499872b1869595e7b96d4c6bf335b8cd485151ee63cac66a2a9095e99a8226e1eb7a39370ad3fab72b49c30e1257ac463a4d562e6a5a4,
  0xac12c0e8e21e8a97f2b40c8ccfea640e6eab2324b556909314dd3d0bb37b0e07270f72b298d7d4f52861cacf70f74ad865ddad6ea3ccc57e6ebb881abe67958b,
  0x4a1c5319fc0c809768ca2a126425ed214651552853c3e6b2b2be56e573713da588ca636b9fa6e1ee53c0c90a6ec31165dd1e56b72062a429e568ca1f7761869c,
  0x1
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 154
         (br 153
          (chk 9 4 2 2 5 19 (p512 [
  0x1cafa96c795b0c3d716618a3c5463c2656bb05d8491a908a351d214f8a34856232c3c545a5b0ec131d864ad15212b948492b1d455dc9c5da128ca4263bed9f05,
  0x4a83b1c455554265620e92cad5b2ed7a5352541c8ae758165aae2fc659ef81b5b07276183de4ab7a8b092e45cc846092e84c5431d19928cb908a322cc78388b4,
  0xd7e42f116b83a9ecb8cb54e5a5a4a4d6ccb5aca6abeb5a9e2a23e334517a4547e8c18aa32a795ace4ad1932c69dae0eb915aa691595a1e28457a02a4c3ca6cae,
  0x34558c84a4b275d87ec551954df69fa384651533d5c7ec3c7ea2b072fe41cfd538cb256658cb87d7d0720e65d4c87ad683d264a968a4d3d6321d0f41e2a29c65,
  0xa495458388acad5593aec294bd50e2a8caa6fb12b7eaae9292522c7b3f5e2334b946421d7ea5c1c3c5458aa4b0f24280a2b27659251932b1533c61e95a42f523,
  0xbb6755e93157e927464fd608cb2d4f12d2c15364a405194560e41c7b2123f62aa7a332b1fa7ba8a9b257270cea872b41e2a5e5693264241d6351632cb29a649e,
  0xc939e2a599696d4e2a3dd6f3c55328ea5aa7074064b4d1864ac7bb2cc30e63c596939ea61c1e4a2ec2d69696cae2a2e5158c89c996ad465f6cf12e1764e7d80,
  0x96997434e5190f14664a43e5af72328aa1e4055b538a529ccb7887a9fa655cac32bafb0c7894fa3aa67d8b0bed27161669f6baa969f19a3369e3c68a52cd393b,
  0x878cad458a9635163253d154264ebb29265a86fb4fd1c87a2a419070eb0f659194d961959554ae961772721f2b4945ca8b192874b22a878fd43d07939ea99b58,
  0x8aa4a2cf15495623d4bb1078ca128aa4ed32c2fbc1887c9c95a73154648cc948ca4a1d4c1cae2acb20e57d4587
          ]) (by decide +kernel))
          (br 125
           (chk 9 6 3 3 4 16 (p512 [
  0xe8cf31c9faadfa5249f65c166219e7ecb433dee8ab2c5de0a25b6350cd720ac36787ec549755c464337084a955e669fa3f433662a2da54d4268e43c87d1df327,
  0x532f34b1ee27602bd18ebbc1452d938495b30367b4b16223c4cd43c82bdd96c31eea18c30ae9f9f2b511e84b1e22cf9689d2f47b9865ea7cd719e52d726bbf45,
  0xa594ba1b3c7ebdd5a22ad70c7628c7a5c44f79ccac5583f98667d8c33cfac9a9f4b88858d6d849731122ab1aad0f0a6b4ccb888b92d4937c90555d1c3e5018a9,
  0x5763f8f91fa63d2e8ec320230e5a40543b1a8ea5d3ca798e212b9a5b3e222ed4b3f487855c56124154ba7c4454e1ea5855aecb588be4849fa27e967cd1ca7909,
  0x58b4668e40462d87471927f9f85a9772da9aac51450d958ab0c456a6ab96a62f931e4b83db0d47a49562fc6b85870ed3a3a1e9f1ae22aaecf4c7afa8eab0d74f,
  0x80c54968c545531439494257b4513142545a387ec54fe45576b91ee5da335321225b71212bd6190926519a984c5fa5ad1c975ca7c22b5f5d8fe4c
           ]) (by decide +kernel))
           (br 149
            (br 103
             (chk 8 3 2 1 4 14 (p512 [
  0x260a5865b1593884c9496a0a58e131163aec2b50949e2a494ad5a8f150d63182bf25e0a10649961bca3c24d5384a841ecb18a9578ccc44956aa9a62f950d96f7,
  0xbb1652d4792a0e8c841e97057890953c53c9b4c573570c3829f2a799c42586a7d1c4c5870716a5953953df225b5f3c54fb18ada5b5e2a25b53414888b9404f94,
  0x1150d65ea22223153c48545b0484a3283a4a41482c2622c71112d61208b09106618c345b0454e12971831193b2c6
             ]) (by decide +kernel))
             (br 163
              (chk 9 5 3 3 5 18 (p512 [
  0xd7c99223cbd3251917e96a86f95d90732d252ec45a0e2fcc75d927495a6b1324aba4b1910992a0e465316595a6b95e29a47c1519232c928a78a0e9f5dbe526f7,
  0xab5ad4c162b53f4c384cdc32e4e988f554d869bb1e220f135f1562d3731896d3115789227e8fd445723f68a8091944478d7eae3c596c354df34b136589492852,
  0x1965864d4d76117694251922b2d2328ac055615a8a986d327c115a696a2a5d811eab30e1296b4c849eaaf22a84aecfe4c50924eab22ac37e8bb196839763f662,
  0x515989ea96c452514d82c66ae505832fcf52227a8fd4ca4a569823d48aa64af15aab27d625e85f64c1488892a4e0aa097e2229330e5af993aec7e8f1928b941d,
  0x488a2a9eaad822f49ebe54d9287e97e84dd5832223052d4469a92a0284be5865a48a9013d5a615efd31ec31165c9c1154d13b5d8a88cc168a3047cd15310bf41,
  0x8da52da9ac20f978c264a414b18c864c24bf51458aac9f1ea7c9e2b0a8ac332d5e196182d3559930530d8f571f2a0822d1e56ad48a96298b1e0a31d7e21288be,
  0x2293a9bc454d2a688b2c849ea1628ac26235d0cb2bd1982d14808fd0fd5
              ]) (by decide +kernel))
              (br 97
               (chk 9 4 3 2 5 21 (p512 [
  0x10af8297e87d5c55e1255d0f98a9c2f5825595a1bc937c8ab88b5e2a34caf22a62be48adac49a02b5d864e314cb454c0a2b110f13fc14cd0793c4fe80b066f3d,
  0xabb88b14a99e23f469d5df217f0910157d82f1177530bb29dfa0f52acc63ed5cfd60996f9878aea977729c3e6127ea6243dae30309beac3578890543cf14251,
  0x7cabcadb4c579a64454eadd4c41da75f20e9b93a40b357f1521e22b093355a928ab404968f12af318ac1d2582852eb67f43c8aac29b94b2fd0a25abf4eb4cbea,
  0xb1d6223269585315c483a1258c5d2943a535194255a4c469a0f53464fa8f19142542a7b1c87a4e63cdc4155e49a5a8c8c1698a74df1643ca7a1be59a14e4de22,
  0x6424a74c6bf5715e7cb5e414afbba2263d0c9bb2e49eb649ea6cba5893a0f1108ea7c154b20e405fa84abc249054e5116b9fa414d3838d793aec87a6e41cfd82,
  0xf17256eeea9abf57638d728b5b1093fabc87aaeaf85c9fc9345b1e6e54d2708790163d4e4e84c455f11157cfa80bf4afce43e53a56e9a1fa889f38b67488cc6a,
  0xbb535354528ad303f6eeada66a658545a6aee4e29c43e0eaba33531976b21c7c87c8d63ad4ef250c9c3fb06498d353d3d5f24eabc255e56c9394dafab6730f74,
  0xc4ada9a5897efd4245855b8290f7c95320e9b916adc44a53e6f32716b57d0743da6ab8b91ae17af49517ab5a63071636ba0ead5d85d92afd2945daf443ab54e2,
  0x444304fe4e49cbe54e4142be792460a58c1cc75dc3c2ec55d770787b
               ]) (by decide +kernel))
               (chk 8 4 2 2 4 14 (p512 [
  0xe4888c193abd771511141e0a5890510982c559621288c14f90d749a3d775b1762ee9629cb1296bb32c7c9965dc96121fa60aee1e2d54355c2eeaf318acf55753,
  0x1e3e64e78a9c7e92747a86cb0f5609051fab988a32bb4247c888a9e9382a9615e42507051f24049398f7982a4d962f449c7388a8660c24a197e2ea93a5ca782a,
  0xc1183255d8ad26e3393723d0549af480b24315698297f5b12e1a693af4c93f8bdb4b2c12e53c166243dea2d4fd53d0f8485ec548297f5b93aee221eb11565191,
  0xae61e1e2d352c849e2b0aee7aad82c5aea7d0c830b584a9ed38abe4455fa928fd649622c5016ac55d2769a4d5b6590f17a93c5484cf43c4978aa32cb232938ba,
  0xbb34cbed2cbf56c456fab0cf47a94d9eab6c9096
               ]) (by decide +kernel))
              )
             )
            )
            (chk 7 5 2 2 4 15 (p512 [
  0x755c4488a9e115849eb479b91193c1c2423362a4ed8e6e0cf1553caf5c8afbdc28ec14b5317ba7a80c443fbe45e8f782a5a7cc55864f4afc04f90c7a3c555743,
  0x934778aa72518a5d8f74dd5392a2af92026397656d49a28f79b8a39eec328a5155ec5a12bb0a5a3b2d3e31cb297653aaeb4949496e6b3d4ca4a034528a84d6d3,
  0xf532c65c842ad967aa7b4d4541
            ]) (by decide +kernel))
           )
          )
         )
         (br 160
          (br 153
           (chk 9 4 2 2 5 16 (p512 [
  0x3d162a5657f4545d67a8aa04a396e4d902c1abe57eea45565b5d14658cb37137aca625e5377e8cd58d319e8c3186c193d5c69840b0cd32d6bb2d6a77ec1e32f9,
  0xa2bf6629eb0e4e3d52b3f6723d4b92ec608cd52e723c543b1b0cfb1fa218bb55c31d9a82d0e8e30d4ba9c9c65a8626ca3b5df6b7139b5a0228f6154ca6ce5f69,
  0x5dadc5c85caeccba2d1c27cbd6586994f1514ab131d875383c6461ab21768526e0a32ebe3f6a6186c73f45da922dc7aa627bae6867ed1c5667b53969432eab58,
  0x56430d767ba3c8128e40a0661ac6a6136932dd039b8bd30d3f4dc27d4793881d1cc34dd53989eeadb2c9b8a72ed6e3dd272ed86c1ab93713749a1c988b94dd86,
  0xc52d6e43a2ac71263dd6e7aae46698a7ba57370c74de564ddef5f618cd40c5ba8ec711565a0e57d865bae563210b2c54c12dd3fa39864feeac4857aded617a93,
  0x63f47ea9a9f1962d3472e4bb83abe51d4d7d96b53606b72f228cd35c9fabd26e4fcadaab5383abe4c55b7eb0e8b152d27dac6959271462e95a81a1cb1adcd3ae,
  0xb8cb3ec9e97ab91377da6c5e976529f669c9c9baa62629bd4e4ecd4f9371e25c9692e60e8198e197072ec9fa9943afcc49b98e24d0e1fa66a4ca552cbba9c9d8,
  0x4ea99a63f55f61a7c619964ddfaa1abe514fd40cc318ebb3165ab712755d96839fa58d272c693ac47b5e87dcdcbb1962befb9b907638a3a1f0341cfb57d73315,
  0x10e29559a9c1cfd26e315e263903438fda9c9c7eaa72d17650e
           ]) (by decide +kernel))
           (br 125
            (chk 8 4 2 2 4 15 (p512 [
  0xdc3ea73f13f5a539888ab2225ad4558c7f8a96b7bc16422dc2dcc71ae63aadfa28eb5b34bd27d9635cc6d8e87053c66224c5de0a9f8f9c0dad0f4e4c94864f37,
  0x1cf73148f2c3470fead893c568eab7e898cacc90bb3f6622c52d87a56c318ead88aa0b311fb2ba385eb5d15afaae222028ac448ace5f222222afda39ef311f2a,
  0xa1a95592aa7ba8721bb89f2842e4c7659fab10ad32ed25caac4555658c668e1466698e528a28ff6b60c55390bd4f460ac263c5505a1d1d197c993271273dd863,
  0xc94842a70fa79faa2a0a2c46085db1d533165a17731a5c468e1faaf860c3d47a98d751d57113c67a90898d1def2b2c2638c723c873dd42b398550d7b46446596,
  0x514bd2aca3af29ec648aa8a516969b35cf90fe629a50e2bb3de9e177311152e4bda7c045d8c38a9634c6865c672f9a3cb4
            ]) (by decide +kernel))
            (br 161
             (chk 8 3 2 2 4 15 (p512 [
  0x32f283d4c5d94e9ea622edeeb98798b3de420c15d962fd20b0325a57d53b492752cc37ea065a6b301296a9a8e87cf62251cbeaa62f5539eaca54def0f495f32b,
  0x562cef731d4a4bc06232717680849e5a92c05565b93d27a96ae419715484f1a3925a9aac2ec4457653a4252aae8f27058596a9cc4d78a9ef3782c0c20e5da7ac,
  0x52982aba385cd1c5ced6c30afa3926ab176a3ac451982a5a988320a5eae4c705cad3058aaac7b898d85fac32b22ecfd59e2a63882b0c977bd4c6197a5a8fd31d,
  0xc548acb492a6258c15564f44555b5b8b155c14c990d1c485e24f9862c482a5ab9262c78882ed9ac727cc32adf35f041aeeaea031543ed66145ea1eb93c48a9fa,
  0x1831e23d4f190bdd012629badcf91725b8e6a78fd2e4c788863c44f1324c3929f245461dbcbb1ee88b1e5a16e63
             ]) (by decide +kernel))
             (br 149
              (chk 9 4 2 2 4 16 (p512 [
  0xfc3dceb5329d377ea2280c668ef92a68296e9b9592956992992584bb3d55f0a72b75d52ea70f0d7a98b73145dac2d7af8d3a3cb482a9b034de220c37acde433d,
  0x4cbb879e24446999a20b5330d2d26ea2b351f0f12d699796199b2719a335114161ec5808bb07ec3d315dd4d2527dee54cc33d44065a584bf7ec4505093aec7d2,
  0xab69fb4d6af5808a9976f530c4dd86a91522d4a541c909fb3f242a9305a63056131d3f485763f5011a6c74865b47082a96fdb090f9b8f5a98c390d6d8b112965,
  0xa9efd495524144960b53584adac298bf47ec0c98a06c75d85494a2e4a5a98b4a5a8f40ca5a3c9c3f576818972972d416f34f14d4fc971874b7e84bbf487aeca5,
  0x14e5585db0d6e30d45a992d49ccbaca96c3c9698654e1ebfe744b5862a72d2f61ec592a3216f194b69b0118656d5e69863bf55d9095d262fd49493bd56a49c98,
  0x3a4d615ba064fc789fb2116e92c1d7626ea993fbfa4244a0efd5845267e83c956347083c868e1aeab205622b70f5e9074955306eb0adc4b61ebd5d8fd4dd86c5,
  0x4fd4f40c58a0f530938c88
              ]) (by decide +kernel))
              (chk 8 4 2 1 5 16 (p512 [
  0xc55616e34cbb5eadb315242ed1598a5afd4852747126335196196e9097baf8d77b85ca93153dd61a3cdcbdaaeaf925a99e253cd7163259b855e334793cf60b03,
  0x7665c9c5dd8617252c479736b619113f44b94eaba9cc67e90c545bd454b444561a5967b5cfe62908a298e17a7e94eb79fcc5212624c64e2de7ebb0b93d66290a,
  0x61aee4ba0f272dd4b12735e4aa7cfe5a2ad2730d2d12a49e7e58d1d1517731e1e5baa69b8b730cd74dc5b98693ac4bba3cc496a6f3d7e888cc5250f192a5ab71,
  0xa0b2541df24544597664be45262b0105db0ccb479195250140a7c4c519a39862bcc3808bb7caac57602a3a9af588c9c155619ae5a57b1524e6bab2b5928a34f4,
  0x3254f1155d94e57515a38ab0b12ad75a3b2d254f87bb051561892d1e422ae7bc642d652b0cab8a
              ]) (by decide +kernel))
             )
            )
           )
          )
          (br 153
           (br 124
            (br 140
             (chk 9 5 3 3 5 18 (p512 [
  0xc5872b9293126e9ea96b5ac6c32aa3c662accaeaf5f157988b12e305618a3aec78b0e3c66ec38395351ca293a4996229f478aaee4e2e4a996253eaf15959f6cf,
  0x8e53a64af68ab1aec555fb314fdac172a9bdd2b29d0a28af74ad6ba59655896b4ac6b9455bd4d055d8a15e42bd6ebb21e9b91e95ac5962d64d8fd509aec31373,
  0x996bda28d7a4aaa3074598b0e8e4acaaa7aa3b35051fa928fd82987451652c5fa9ea4a186f72ee0b590bd55dfa87cc56e0aa942fd19657c957b4535c95c9c047,
  0xa972720ebcd8c5beaa4b6cb31abd1c335fa92a2a9e8fd51493c556243d360f77ea4b4535c83cc5270beb1a62cb322aea4e3f4cb3c50741aec9385e5fa838fdb2,
  0x5a2d54a111a35835d5495a1e8f669051029f57bf5252cab890f52f263c5456bd3783afe56545928a31aec6c3132a2a0a58c21eaab12edfb31659255bd790d3a4,
  0x928cb710a5897266d6e62c8349a970719aa2a62acad32b2fe5191528afd2b4a349c9c7ea0e57a4e5cac65fd2564893d2ca2b07075fca5acf252653a9f5d9f610,
  0x59f6b712b478f6519714942e57a51bddfa22d4b4ad7f04e4d8f7254fa0e60c5c85c8f7c9e2e1e9b4ac2c5935ea5b4b24e56656215154d96760e972519b07618b,
  0x8755c81a5bf4a59e25d98f64c95a3e4e51c9415d2baba4acb20264a6e4dd9707136ad85ebf45e9330765896af4995d8f72c50f30cd74dc595fa8ad5c5da97259,
  0x15c204c95d90e4e8874ad367b9273dd5758887ace
             ]) (by decide +kernel))
             (br 147
              (chk 8 5 3 3 5 14 (p512 [
  0xf51cd78a3a9a0f0f08a99287d1c4f4b4158652c5161e4554543e96829721fb0f2fd1d3e4255950d071fac918531d6792a7a50d3d8aa0f0567aeca4a8a56a72fb,
  0xa7c15065650531e4b87d4c82a4a5e492a7ed61828b67cde56192a3a565352b3f51e51c953d50c958b8dad47a6a0a0cbe3d1f2b16ea715256a1c3e96c31a654d8,
  0x13e8a9e210d829cd1c828cf1ac698c93c4d3a6a1e82dac82d6d162d6a3ab2f122a92a0e82b4d0f109456d263e0a11535da4
              ]) (by decide +kernel))
              (br 146
               (chk 8 3 2 2 4 14 (p512 [
  0x941496a1239bdc5a95a4c60af118532d53849ee69d2e9b0714562a9a292f12bd2d0b55b9aea3aec52b4e9613ad31a6b55893d26e9ed4d4f51c1956a69ac59715,
  0xbbbda8c634bd3f66e698ad78b2c989ea3d4af5d9a74ba392b1e22c4f195b0ca313751884cdcc7589a680b2c10e7aa8d9f4ba986593a2f49d2b469a6e8f556b30,
  0x8657ca596267d1d0513ea75d953414c128a3242733ea682aed6e54cac93757ea7556754365cac7e98e2feaf1a64ae5a788f75ed2b9bb0ca28d3969e282aec34c,
  0x65bc537297590bd26e6e315e24b4bd26e969e29f27278a4da74711a1574b5e2ad2f58665d349ba9678aa614e8f15a51d5f53b044f5e29d26e4dd47a595f9cabd,
  0x4f586
               ]) (by decide +kernel))
               (chk 9 4 2 1 5 15 (p512 [
  0xed014f450ce4a2d7466c3df62aea3a1ecd28a84a5b3d28acda5b4b25a7dd3e56b713d6596e6084096f4d5c8930b584cdd4f29eaba5cbb2c347176b795b3ea715,
  0xbb3047aa9f47658bb42505176a5ae56b2b679451727aa8acb3ed3914ab5a8e52d577e96353cfd4e55a33482abd9651ca3a8cad3f61ec3149405762ed39a7ac62,
  0xa0345a3bee9a2b46096f4d32c22d6e2c54ba3b5ca7ac653d09212b5a3abeb92bea394d57d734514f5169aaf9056182c5734d213054b57620b474f453a05e22ae,
  0xb176b1962e4f14dcd326e78b2e9f47172b1adc9f9375b85bda4b93d68f452862c2b4d969e3c6c6a2858d556116f8b0c72ed6e5689327d974f29e5b9e2b0d8c66,
  0x6f505cc159b7ed3c35cc77d8c743c7ad252b6598162cc743d695daaf2d0cd52ca5beec287d149b8a4d3d813d6d251899274ad126cb7dce68e3d5633c4b1a0a78,
  0x1dee7dadc838f53f68a17c3bd3caf4e9432de5cc1d8641d6e63aee8e0d75d9eec3a9cb47ea7a95a5aab9793f4295e29bcad8626cfb35c2ddf661aaf090bd879a,
  0x4c49e9e35f0995c6725153d7e8d7af8fd514acaeca2bed6f5314351596638f73f4bb31d86304d3196514989169d7ea02a1b0ca1883d15433
               ]) (by decide +kernel))
              )
             )
            )
            (br 91
             (chk 9 6 3 3 5 15 (p512 [
  0x240c7dc557b43c57d078cd64305633263283a1f472b6a3d34a3cb68a1363d898d7d3f61a124262b4d46430ccd40e428ad5d0f2569fa9657d4bb5a8e87c958ebb,
  0x867eac4304f69fa394329f4d26253d4b2df4d50c915c8ace34a33158f5f9095f1dd472ca8aa8e58ae632fb192b1907a6909a390f8a95f51d159689740d4b26e4,
  0xa2a4a9089bc852522a83a4b19a785c98f15063b34b9c6c652543e62b110641d1641d0f17247c55fa335e29f65d1c594b140440ef680d34fdaf9433f4b1a122e6,
  0x972b165b3c3a9128c9369ba1e515371264db24f1262ab9fa3f63287a36ca535453f453612af29aaba6d624644b41c5cb3ca6a0e788898a99e7b26e8c9193f50f,
  0x2c79297b22a2bc6561cdc2e957af92281919486b2b92123dcc5ac915a291531662c795dac518e652d2b0e68b468a3589030ad398be3e9214c51aa92d48c9099b,
  0x154b26eb2b94de3230cf740c6193181dbcafa0630d03788c32b303426deb94dcaca06ab9eec790884a62c31ee81a134d2b287cdc84a1eac94d81959425963166,
  0xaa864f696bd94ba68c33deb2455195ee8b0328a78921aba4a3dc818f1a194321a692d2b321466b651461b24c724a908eeb198b2c50e06514a2c0e9a3f55f2065,
  0x78c84a7c3c648af87a5a2fd2c609012c4a6e658e2ab255366f2b28a9592b31d15a6a875b0c1a
             ]) (by decide +kernel))
             (br 103
              (chk 9 5 3 3 4 17 (p512 [
  0xdd67a5a8e58ae632fb106908b12e55a24a90972ad27d863c4f71ee2e6428ad5c7bc946081f494836394ec314b63982bb9592d2a62f572988978aa5a90bf5f69b,
  0x475ac9325f172124215b254192ec793aec4dd4728f431faa7a8b495c937147a7ac6c121e122c4a1cdd6f534c72862faf74dcb15c98f83908a3a3c4695b450c23,
  0x6b3254928f09107b5b0c51e1353186126c33d65683b1e4a534a5a8ed1acf254ac51dad849871927a192fd8ca0eb928e81d14a2a8e51e6284c544992ec187a997,
  0xe54a959624e57531062f50395e0ca7aae53516c761c9ca490341c73988c741d8684864a5681e2c7ea0ec3426323d439ad640ebe1ccc3a592eb916baca96c7909,
  0x89f2c439d2c8aa42a53d68e31c65c2495b0611665dad1b5905f459974714f84aaeb3d4e0640cfd3c478c254b2b690a5622d074d083297591ee5f90642a4c419e,
  0xcab4a5a0e9f61854d3760b0d4f11681996a9c965719098c84f5424d2425215892152ca5426b23f4bd1093f5262d54b15107aaa56abc64b7b0a16b09294bb25a9,
  0x825a91681d1ca395a51d534de562e60ea565c54a3ad652e4a68c937e8f740c55d9255e070926213e64cc6ae27cc983ae59641c8357c515ee294aaa4ea642555a,
  0xc32924c6aea1c0c65a8603329eaf5f4dcbf61cacb15cc8422d4348582a688b7e898cad0712b22e0e81a4ca6a868390745aa6a5618c3534549725a94d95a12931,
  0xb0e56c70f79894a3f428d7178d355961c1c16aa36596341d2b0f74fa8d8628d4a2bf092ca732b2f120e7bb0e6e52c93116b18a741cad95b0d8e27cad55445aaa,
  0x28d6b4ac258f15493751b0c54d4a5693e4acad5a9373c52b548f751b2c818a9
              ]) (by decide +kernel))
              (br 163
               (chk 8 5 2 2 6 15 (p512 [
  0x4d2543d7b27658569fa2857b15197197d8a9c9483c8483c646991578ade41d7f5d68abd15e4d9632be0e4561eb122afb0c9494bd4498258d4d3d5212fc9d769f,
  0xc4bd22b455dc1ca69fa26c7b22b451faf15e96234cbd3c43c62a90a1c58cdc5c90217eb97e9155e9e22bd930725a588b929478af62b0f08ad2cbf43cd3589193,
  0x3b9fa92b4c3da7ebb56ac44fe4a0a72edfab2cc4a54963255c2e662a1aaeb11eca78aaf43d88b494a2abe560d34dd7b1546478a42f50772fd7239a9596324f53,
  0x2e5093dc8519127929975319a92866ae5370fd266631919a1d887448d393c55964648cb2df63ed2551a0625721524fb24f1915e484eefd29a9fc9576116cd3f4,
  0x1252629f95a
               ]) (by decide +kernel))
               (chk 9 5 3 3 5 19 (p512 [
  0xc69a9f90f406a621e9b24f1e5343dd4aa117680d544decb3f2fea9ad3672cb31af9531ac809532b2022946dafb1e9332563251012c4f6989265aca160a1d8ec3,
  0x7e4fd31aba9a49460b2e062329ec94cb536562b696abab5c86875f9b8a6a1e43ea6c7a6e3f2a6c788d5552d15f90a6296a96ae485033dcc7c9e9ac1262425274,
  0x19a609464747851b2c60a3cee335073dc41ca36690a5d324c1062a84adb28f77a92751915484a6c95074993d64bc4658862bd2664a3c549012e992b943dac98a,
  0x9a58eecba9c9d1e212499e31509f28c4f572624da5687a329fc94808f71fd275352552b045262a2c4f765919adc1c419362574d3dc92126cb16cca2128cb2d5e,
  0x3cad5ba9c1c14f535aeae9fa8a54d671634b8196b83c6411de267d5b52ccb0cb78a8b4d4389f21c43dac92982a69760f9accb96b12e56465a75da0c5ed6c174c,
  0x48429637d1772b5bd151ef0f24367afd0c9594e2fc3d9965d3250e4fc1d72244bb15352a7f2b13614b53172acaa72b53a5b0f2d6a6860ab4fd53c548aab22bcc,
  0x1543d0912ba69fa87a4b4ba9b0727788f710f539ec9390f7b94ec124f1513e27e2a9393f2631914b15af919456d757155af9578aa124256b93d3424e428aa1e6,
  0x648ad28ca9c3ca9c1d4b2510a4fd6743851b2d2529b0317f2b12b929faa7afc84838a7043b4ea70749a1e14ec141d4b1521e4850929665a074d438cb14aa7a9b,
  0xc250f58c942e8b18c992404f192c1c498c6afd0f839924269a262fd535019387bc6515af94341c424f540d0e3f8bb988ad32d2b2d6b8c1d2627f5741d3122485,
  0x1574dd278a94447ac44557681564c922a649310bb15aba9a45440ab264bf45954d98d5e4ecb22a938bb7eb0496a9a988a54c5375e895
               ]) (by decide +kernel))
              )
             )
            )
           )
           (br 125
            (br 147
             (chk 8 4 3 2 4 13 (p512 [
  0xab0539a6919146b0a8a63c546985196b09514b98aa7cc50c78a847976278792d454b543cb94f85a4f143e7abd28443ede78cb55b4309ea1ec36698a80ce68ef9,
  0x1a1130945562fd22a58b2d561195198a2ad06fd083529facb4f96917e4facb0940422452b14b1559725a45cb1f858adbe87470256bcd96d7152de0ca8cb036b8,
  0x7a989212f68665a33772321057259d199e98a465218a96526fa511f3d0b956ec263aab214c47bc66d74d119b29615885cac48d659094649ea3281909466ee465,
  0x23c809675c98f214c5192
             ]) (by decide +kernel))
             (br 155
              (chk 9 6 3 3 5 17 (p512 [
  0xcd388c85260c3818d75ac44b19fc486be93c19ee13d4b98f1124c82d4c82ad6c3678819f34d1775656e52d2d5493a35cc36094b4056b6992d5654b63c468f2b,
  0x6e578a308d61c44cb6394522355302910c37bb25015c8cf4046388733d871155dae0b212c60f6c32aea6d588296f4d54ca6ad29f9a6212acb4d0361c4416ebbc,
  0x63884a0c9b24cc39fc459f2d09367ad62c6b728650e7ecf6b8c52beb5926cf2de125ad8631c498b0b2d875f2ac498c75b8c952d96292f71837bd6686cf14a609,
  0x649a02aba9b0620747bb87bb5cc714355d4cbdaeec362c460a14ba9a869731c286ad7ba7e52d4fa694f63c14849fa2624ed0d4b2d480986a3e0dee2736326343,
  0xb126b7212ab9c94ba6a8753186a9939668cd51d4d4454ba7911a2c05f227c595533de8f432eea394754e9f4d19927e2a32dee5ed01304c727e2d62a80af43fab,
  0xb5e861aa70331d4b28a5798e9ec0435d45a3986c52029eab2935b8a5a9f4d29a4e67a658892759a1ed4321ea5e3ccb4f8cd3c4c75b93949d1ca5a7aa794f58d4,
  0x2e9e54ca9a8f4b4f61253d451ee2350e55c258a0f769c250132c6288ada50fa994d58e02c3142454c54054630c56e12a3d39961eec332e874729aa193d566a6a,
  0xf4336be514a5dad610b17eb343f5ae3f4cdb1d0e8e0a96795658bf431ca340d06cbaa8972a64ba0ca35e9536a58928ea9d0d2254c106a9bf59e61bdd3f0513d5,
  0x2d44128cb120651e96bd2c652d876d0bd33e967b87ba974754d366bb
              ]) (by decide +kernel))
              (br 159
               (chk 9 4 2 2 5 16 (p512 [
  0xe6230d090c384a032d55c461e40d011ae5f90355a12fd10316a7ecf6c26394b6188f1a684b0cc927aa5a0a64c0e6240cc3acc442ed862b32d27b6188be65747,
  0xd7111ec9ec3e42ab030eab4546450d4cac99f4b27b63888cf2ac21d1ebf99230ccf456c6519194f575b58c933e9711989151762a6baaf4999e959426aa296234,
  0x3c60a222ed592fcc35de1e3f4bb98ebb0ad8a8a6a1281c15012233db5b3c8a8b1aead7566235f95831d9e87858bf6be81c442ed2f5398825d827ed349e91561e,
  0x94d425f2ad14d7b890ac284c46ca59482cc539484619053c5ae3068b4d8a82ecd74ba07113dd219edac84a422b481a62b1c44889f34d8aa0213a78b5e7b5f95b,
  0xa78b5e7b2b0b9286a59ed5988aa631715143b286b9767528519b5c46621428ca06455f34d29e18eaaa937d20663af690d86ca24e022ee7b1108f35c24ae60a84,
  0x51537ba2b7788c3c8a92d16b6b9775dc54a9cf4b2ad70f889f33148450d72638b92071952460be69a4c59958453d7263d342bd0e415215ddae2229a9314a5893,
  0x1097b96146555bbc4405ec250e5dbdd1
               ]) (by decide +kernel))
               (chk 9 5 2 2 5 20 (p512 [
  0x12acd752d18f7b69c4488888c570ef91197e86993e5d98e67cc4818d343c26221777315396c45f24c4fd585730c36393d2fd59b08c7a9c44a2a12f95bd2e8f2b,
  0xa7430275de8aa48b728a812aed640d69206595fa60d169b190a122d624254f2d6ba35d312bab125b5920aa6a62acd845f88f969595cf177b638bf22cbb93d22e,
  0x92f5387cf42ac9735ea643cb0c54cd2c25591143e7ab7af8b72c51152c2ad6f01a7ce5f210f03262a797aa9871aed245b8d340e9ea2d34588bbc0d6a5d903aea,
  0x8b2ac2ab27469880add7649d4ebf3d8882bea5d84a7d4e93154c42a6bb34cb1d7c5bd162a78a974d29a888a9adcd7878d753c9743e97430d3293692462a25aa2,
  0x4d6350d392aebe5ded62e4a1b1d63092c6fd8a85bce48acb602172b750c5ba8701314639ae40e0ab1882b1e036b0fe19d4363976cf61861c056365ea74f115bb,
  0xe42531176638aec0d634e54b8489cae42b58eb0c2463cc5635b884aeab7a98d718e5fc255630cb735e1f15404a598a18e55c0c96d8e0a52cb72d6ab156c73062,
  0xa99e29a292d742572a9c56864843f5ae5b98f1598884aeea9a628f9e863d24b1d4cf713e3dd635b881a5acf989872ad034b68b4d1ee8196348481d7e2aa9d0e9,
  0x6584cc42debe96c842f45d8c76193d55c045d957151855d85baed6a8a9632c70122a5eaec3358ea9adc8a9765aa7e864c45aa2b719cd1e5af9163186b1bf5538,
  0x2ed155cd1c638b79e97e30d5b7b8bd5d8f75bd452e4bd04adc58d5ec5cadc4c9725daf68eafc569630ab5b0caba18a3d2d3d0ab31cb926e8eafc55622dcbb2f5,
  0xfd0c37ba7b711692e5ee9eaf44267aab186bf1692249b5dc60d1602ac8853149e9eea528b5b848b72f45b986f7
               ]) (by decide +kernel))
              )
             )
            )
            (br 161
             (br 149
              (br 163
               (chk 8 3 2 2 5 15 (p512 [
  0x4cf72eea61565eae5e315494182992c8b5559e32165c142fcb4c248ab04cd7889697f154150719e2de5a82a4af71694994d8a884a2261d4e5b275d866bdd96f9,
  0x4e454cd2ddaeb1b0892aade22ac64cc4cf29315a9911131abd9455ca6c84236432755ddc88a925c8af55ac415b7790bc60626296c9c4c59a5795655caf5ca922,
  0xf481d7caba7b2d0fd5d87ec9d5fb0aa663afc98a2a93915678fd4259235c9399a93588d72bccd262492ca24caf4f856aacc65769b2722a524c95cbdc2e4cd2b6,
  0x3f5834
               ]) (by decide +kernel))
               (br 124
                (chk 8 4 2 2 5 15 (p512 [
  0x6bc67a16f050d2275ea5ea5b0f0ab9693d0a7829bd4b87b060245424e5bc3cf15d97f5320a5ea5b4d66b0c7babe92a2a19ef7a98b2ae563a68bbd2cc3c3e22cb,
  0x60c14b12fdfa4154ba2d3405ea6c15765fd4e2a16e92c1511040ce545a9c3c84a8a444b717cb419ea6a2bf457e1287882aeea6a690f88b042152d318fa2eea6a,
  0xe64f50543c914c56142556a28b0c16d6b712717284c14b18aa7a1030f6b8f70b566a627aa7a7335d6e25ab4a4a7ac9d9f5316b2dcc10bfbbad71114f49d7624e,
  0xabae4f541c9eb5c35d4f8aa0f4d0a7a4eb935c5a5455c9af4d244b1982a2923058aa0ecf0
                ]) (by decide +kernel))
                (chk 9 5 2 2 4 16 (p512 [
  0x5c56a61ae61aeccb2d7034850f121406beb5a06ab0d733ebe15e6baad6b1aecf5d94b658d75f4b72b35761d848792d26296bf4bf3246ba2b0f4257665d4e7b11,
  0x95dd7c5ca9219e47aecb961abf6b29682a4eacc04808ccad5572be82a9aa4c062a2eec37e85d98655cb61365b08ac92ebb3f4aba1e09950c9d5f43d7630cab6,
  0x7a986cf6392d17e2ae90e2cf56789697e58a4c35e0abbaf921316176b1952ab61abf05b5c542d696105beb3c9cd7e5a2befd4b69b015c92740cfd162678d73f5,
  0x20284c942da9a7bab576069558fe5d97d296ae679ef1549597530a7aed652dccf7a8829fb156b8575054fd76b1a436b3f5864241fb83b5b0c60ed62debf0106d,
  0x62349f5cbdc93a06a496b24ecb40dee32cc380d34658b98ad7e4249cf792b3c1bca54064e9282f878ab9e2bac548aa4ef711e4b4f5535864091524f015599ec1,
  0xf53d6e2e48488ba4ac6c3af849de265a4ca7162af95f2bf6361a4ebb8088f584b929e83a434d7b8c51864069a65c55259edacb48cb30e02a4898aed03af95d19,
  0x2d642c54d5d93e15eb132d720cc8390e53d4e2bd0f2ed8f5f487dfe2a2ec872aebba4aa7176d79ebc4498b187a024550141ca75dae5875f2e6b2a92596c62433,
  0x58c485499fa9e93c55251e29eaca9
                ]) (by decide +kernel))
               )
              )
              (chk 9 6 3 3 4 17 (p512 [
  0xa88ad4e6225b533c53187a4f3d242b98de1bc8b49852d352d29abb9e2cdc8428d8256c25563c43b9765b92178927a9aae1e3149305bb2b318a9eecb9bd1e0b03,
  0xbb93cb44b64e9896f0f25a9899737a3857e4a98c245c8b95d9452e43c6d72193a4acf54cab2129882ee5b5f5b8bd54c21d72a4cb59f153365595315384cb6228,
  0x1e9b97e27a5dc2501af8b957d4b6485a97a93ae496a9649d56a512d14b9692d98cfd72fd678bb52ca597707157254853717664a6e65d4c54cf75657665c056e0,
  0x4bb8a91112651c04c97b896c053167d4c2e57a2e69a98878ae420973479e29317e479069f8aa4a0cf5fa2ccd3c642878af3c480c3c7895e52c55574782c9c9ea,
  0xe2f57f2da985b56c45602418c9406b6870da4186590861bdd7a5a4b90b9889e34d8ab3c325ee172f7889318a83dcfd514da455071167ddc2ad755a4b4d1496c0,
  0x54935c986fd08ad1697012ce8094b15c648b52ec73a5915aaae4c37e8431cd8b7b87ed965b77679593d4c914a5e9870f11a61b232da39591ef37186648f7456c,
  0xf7186b19b882e34b15c98f1126e63be66258cb1abc2c9cc2c9dcb7202c725a379628ac15574726e4de2a80915ad8f713ebf32501bbb1e52c55c5464aaaa59375,
  0x2d4956e4f9254842d4f57bb1c90ae44b602ab88d7c2d54f8a95f908c79689f22a4553f374f5258294f10b6f1eb3729eb19eec77c9372c4b91159ba9e9f1257a8,
  0x4c52502bcaf254e5ef113e47887d1ee56e929088d30d73
              ]) (by decide +kernel))
             )
             (br 149
              (br 163
               (br 124
                (br 101
                 (chk 6 3 2 2 3 15 (p512 [
  0x1a3ca12be8a2c4bb98bf45e68b01126f1119414afa284fa973705c8b9b0e1d4b495a6ab94b34d5f451e21f5274faa81f4bf57d1543151867ac1c7e94b4b5a711,
  0x1310b7abad657d147b8499726
                 ]) (by decide +kernel))
                 (br 77
                  (chk 7 3 2 2 4 11 (p512 [
  0xa19cbf16b3f4b4aaa5b459283397e24cbf8aa5b4522a2dccfa5d4e32bb08123dfa1ce4a1cc5e8b5929728f49849bf4b70bd27cb711f4da2c6434d1e6bc9576f7,
  0x923284d14b928a5a8498af4fd154f7e9015a44551f4b0fdb0cfe225ac988e667049bf62a8f8c84f62a8f1153f51e9d92b4c19ea6b08a9cb4fd1116996e932fe2,
  0xc
                  ]) (by decide +kernel))
                  (chk 9 5 2 2 4 16 (p512 [
  0xfac469986af14b405865f99e45482b3c618e24ea7d76c10f76c6e633d833df02acc949f8af53d311fac35dade323c4b1564f752c67478a96a1554ca3faee0f45,
  0xfd4990533b274f53ed30aaa7afd499825f85cbc45fd2d55b08f584aec3dd5eb28c5285555eda45f97682ade2a34ca597e9d1ee52de241a7c5da9c23d7620d864,
  0xc8ab222a82aaa98bf4566af254991567c64a59ee4c63233d02b7a9aec5d962aa9863c57e52c5eb4ca58ca5eaeec234c58aeeb20fb4b0cea5afd3717aa5847986,
  0x883afd2624c5fc56c3111865ad1e52cc178c657225b2713234c2e5fc442c5050b97f250676999216284a2ad3358699e26722a84dc696c314b297093c4d792b3c,
  0xe2a82981304ad8495583893a4b7308aa0ec327e9ad31fac90c984ad47e911454fda591519349536d25aa7416b258499aa7ab298bc6c224c9f1a6c11870941c69,
  0x13572d49ec448ca228abf4d68f2223d511429e3074991524a2f4b53c99a4551145a3c4b122ab8a7bf48f8a9158cbc42d51eb584799c7625cdd3ed329625aa7b5,
  0x7f156094f30242697117e9158ca0e1e29393d404b11d9175717f3f06623cf122eaf4b4de4a11e7f5a457c065a12c8722278a4aa708e494d6af22a4153792a222,
  0x7eac909668bf24a5f9cea64947e98315b0c9c4595e446d2212f13f98d4888cbc4cd7e8a99ac92aa6b097e45c9eae19aaf3056f4b27a52d3d10a4c9fe2a44452a,
  0x6492578aa7093d4425077899a19ef18c84f4b192a23093d55f3f079aba9a31519265
                  ]) (by decide +kernel))
                 )
                )
                (br 136
                 (br 169
                  (chk 8 4 2 2 4 13 (p512 [
  0x11423f5574b6188aaad01658c355d6ec724a968a5a7b093f57a4b56e49e0a09550a32c31eaab232b7609592fd05466b6424bd564414d35e986f52dc84b2662bb,
  0xf52e57b150b569ac59624a60c250161c9c3a99282a2a9290521d3e838990d28f41d561fc34cc9ab9592c5425bc245bbf5862d4fd34c7eac596af15692992156b,
  0xc9c14c9a634b32642531a5bf49884ecc4f530e97150acadb09a5c947e9eab6ab26b85ac564a8cd7450a4a4162a80cb43aa4a11eb511e6d5e901649790
                  ]) (by decide +kernel))
                  (chk 9 5 2 2 5 19 (p512 [
  0x58bdc265a7eaf5a64b45565ab48838a523d16b734cab30d8a4f563090d3c254b96ad35919661d3e064b490a5b0352c58b4ccf2f634cab425217aa0680b0d8f37,
  0x152d4fd54c2449612c6a9b591927ead2acdb43f443c55a63f5522fd05638cb0b146c0d6b31a5d8456d694861214b093d45f8b5c84bfbd887a5b0c424bf40559a,
  0x8288ab0d7e18727a6d5458a135f2122130553516509fa4849323ca96bb4c2f49f22a9fe6e0a34d835fcc6d22e50134d052424855eb49fa4e8675a8c334d7e315,
  0xd5b0915740cd398a42a6857afd7520b0334e7efd22a11b21829fa45434e0b57484fd9ed76aa455871098aa0e98d5c4f4bb848fd98cfebe1af9b32c27d26bb0ab,
  0x547a0e426b280aad7722a4551e9f6987ea628ac9d21659095b493ac49f19331127b99a6bf242c8d65761a681c9d4f4542ac3133c5dcfc22c867a27b57105c0cf,
  0x652d80b0c2ac5cdfa84a62c964d264854b3d50961aec426e661b3c4ca028a884a5b731ea84b0d76b7c5b1c2c55631ccf4c4d7cd921ac849d16b69ae92ac4bd11,
  0x48908f6ab32482ac5ae49c57e92b6c2492c06b21fb191965bcb69e415090ab82a9696c0c49b4c7eb0e6220ac920aab0ab828932edac6723c909313d509588fd4,
  0xb1162c911abd5588f41d86d318622a80b0c47a123db25162af265bcb47ea928092d484fdbc8d32bd8a19582abf4920a4159e609fb7906099e87494c98297f6d8,
  0x30482a32af858c1519326e61928b61aec248fd3d5921d57a20e8aa036520e
                  ]) (by decide +kernel))
                 )
                 (chk 9 5 3 3 5 17 (p512 [
  0x53d526c2d3169b0aeaabd2c6695ebc8f70cfaba4b4b50860bf6aa3dc3def264d5e63196588a99f193c5091578cde47eb2525182f55d869cc4cd2bc7ec960f53,
  0x1422a98bf4ad0de6599c4c7170735d2667ae42bcf5839aeab0da678be6bb1d76b1075558262cdb4af4752c42f49f2ae2a60c65fa2f64a10193aac306aa7b866e,
  0x909a6af2e65e458483669733181adc69a4e90a7c5e97293a422e662ab113097e9013d493172485312a556d383893dcc6394a83b4e4a4c42bc57a3c658ca1290d,
  0xd264dd14d78ca42087b4aaf31404a288324d272ad8e334d35a93119a2950657d16af1928a0fa66a4d8e9b90324cd355c85961a6872e693a0622da7190cb5cc84,
  0xe6233d010892ec56eb3735b9554c493405565859f651268a8ab6999ec1a7e4215583dccd323e4a4c45299a1ee80ddcfd5950613eb72ad5f4522a67cde32cb04d,
  0xa970929a1834d3f6423f64f0320e96952306429392746b4eee3c453aacc90c92ddfa3c64a3de0e2f4b749507b2a4d3ebb33224caf78942a49031565960683a1,
  0x1ad3558f6678a69fa5c95f194245694db9a0721a28a2d35250da348f6831565bc0d8e24b0929b4924e3684ca4d595599e31d6f21b0890bd51549cb733c66d24c,
  0x9895f1549557071065851945454d5d562623daca93aac8d325fa4253129a7ec84a2a6f1914533d7fa681451253c55fb7733226ccd28b194de9a7ea356f030609,
  0x44a7c2329f7ea4abd2ae485ea5e849c5449c65fa1ea84a3460a7e4aab11a2e4c52bc
                 ]) (by decide +kernel))
                )
               )
               (br 169
                (br 103
                 (chk 7 3 2 2 4 13 (p512 [
  0xe3de9a17661d15371ee50d358292c64a7a7a172cebdc4d9577a86b23d72bb1eac38aa0e2ac9c8935ae2abb41e4e3dc49e2a6589b35e9a929e2bb24e78b0e32f9,
  0x4b55714b63a0e24c4997e7888f60952f7127498b6298de976590926c4255a5eb05771505ed253d84c94849e
                 ]) (by decide +kernel))
                 (br 91
                  (chk 7 4 3 2 5 14 (p512 [
  0x15dc64296f58a93d406bea782ee969ec555f252b63048ab1d0961a1e21218aae3cad50f10f3248a9ac794ca033d1013e67a84d644ca1e43c8f7c8c9b0ac57711,
  0xbcf4bf4dc62eae25abb2956a5fa6f4b1824b4a79ea80a8a2f6b20d73995f3d52d57393f5770f41c5c95e334af8aa022bd86558f72c47bab255d148aa1eafd2d3,
  0xcebdca
                  ]) (by decide +kernel))
                  (br 123
                   (chk 4 4 2 1 3 7 0x2ec47a622594d25abd2c5315dbf507 (by decide +kernel))
                   (br 158
                    (chk 8 3 2 2 5 15 (p512 [
  0xb57cdcad992538a756e0a15d62a2a539528f5586b90ef930482888b0431612a2ce5f2a761857a3c82b267c9578718a41a5c1ec8f7c88891e40be49755b5d770f,
  0x25be612d792d7c15680c552d324c36ac1eb15b196a7eaae93122ab8b111e9355be55b69a0a454315ea495871110e5e56321d56f96ac559927c884c452561a4d5,
  0x9645430ccec518ad796c44619fa0abdf556c13f4a57c92d0c947ad4fd2ae2f5093aaeccb10934ccb4b8bb2fd4e0f984a5a4387ed36baae2244455da65d99ac50,
  0x618c36bc14ab1865f95e848bb4b8c3538a71e2bb17653aadf3150c3bba6264dfa35cc3454bf5d8bb187094555e30c7d3d4558c37ab1426cd34253e61cc6
                    ]) (by decide +kernel))
                    (chk 9 4 2 2 6 17 (p512 [
  0x23f51122a7ea8ac52328ac0483afc20f052c515698829628f5daadf21fa96a23052224450583ac43f5454e6eaac8bfd260abb0f54148f4245ae4ebb88a7e1f5b,
  0xfa28a5c54acc9e7220a87a3e5aab7cc045a5315855d5554d4dc98a0ea6a962a5363216a64a0ad31927aa0abb1758a9262c505699592fd055daac5661282b0e2,
  0xca987a4b1526f076194ac5888c1182bb0f588a0f0f1832711e3364e87cdc839ea65a1f452969387ac554587ce421d3749d1f2d20a20f117a915938d324e6e49d,
  0x6282adeaac93ed30febb16b416929c9372c2b9294c7939ab2eeb28f03f59282bd42b258bd50587b0e921576196b4b9cde4494bca4b27619597ae74aca0a5d82e,
  0xcbb0d632d26969830519669976b117665afd56f919632ca722a60aed1e494d624e5e8bd60c5519126cb26f2561832e8aa4de4a2a3d0f29f1926f255583fcdd49,
  0x452d5f478ab93721cff972ae9ba0a9357a1e334f55d8bf2b4c133466ce5454154e08629d25370671f6963156266a3d6b157c7ad6204a560a4b45938d31273c9f,
  0xc3cd90f54a9e961a65da7cc314f4c5265dbf57e41482a62ab0af274a984a1e34d4b639397eb0ca48c32a69634cb531d26cb0c32fe92828619534b2fe62bb58c4,
  0x4ba4eb5aad8224d96bb19655cbd17aab95731a48c3a6893aac7e98ec3a78d34c498a12bb04daec6b4faf44b52543c7d93a6e1eabb17d82e5eae49d96c31054f8,
  0x28a98b1e0e3359634c93b2c65c1d3e41c2d4a92964e2958e1a52ecb55a4ca6a62262a4b0e0ea728a9886e63855c9733a4cabdf53e25cc75590915296b0c5d204,
  0x3a8b108f6998f07305864f8cb1a632cde52a5a54aac21cd3b5b1e4c54ac33fe5c9398e698791e22fabca9
                    ]) (by decide +kernel))
                   )
                  )
                 )
                )
                (br 103
                 (br 175
                  (chk 7 4 2 1 4 11 (p512 [
  0x9564414b588ae49d2acf181cfc5950110390a2b4d165b1a2b076187aa62a5c1d15425195d8c30569637d6190940d77659287b2ac2f8b74d89b4994f81aee22c7,
  0x7b2d326124454956488858c467ab9829e3030ab5854f15732d73053c606464b0952789572af595dc15874b0789578ab060a2eed720c9689299e0ac35d888aaf0,
  0x35c7888ad253d82b0c9ea227c841c45560c18aa1290c15e3630692
                  ]) (by decide +kernel))
                  (chk 9 5 3 3 5 17 (p512 [
  0x8a0f4d4245f8ab96a3311498bb0bb88c2531232555313d69a88a4d961e255b04415118a882c5511464f16b8f183aec8389520a56956889fd82585095dc9d86f9,
  0x1541455509b2a033f22b31c18ab856d967e98c1501b582147b61c1490c2430e964067f8396aed8f1116e4e89d4d9e2489274449b536e64945c96126cf52e62a7,
  0x9576b8a8c37aae4aba9629b659885adae7f61c58b11738a884a9b2761b066e1ec83242ab1217a9035685592a56c145588750cde2a2ad0380b0c30d154060a5a9,
  0x52cad18b0122a5c93f49c5ca0284cb55a4553a5652d3249d5eaec41d7252835c69819276527e122e602b5b083ec0c9faaf15404a4a1224cc329f8318660d345a,
  0xe334d1215d60a2d44fa4cc305ad260b6b848b54050524cc3296a7e0c619834d12f6b8a8c34c42edae83c2484a62a7c545baf62dcd732e5bc267e83e0d564b4c9,
  0x8e5ddad870714298a8a53f06cb1574b586818a1658c72e60ead18e6b972b7908b2b1cf14049b98659693079297324e6bc0c49f0641a06bb0a9818c1638c15db0,
  0xb9771ef3755463d26ca809575f46bcde7b2529230c619a7639ef2d18649ab6430724e20e62bc449c058630cf135d275257635e062ac565034b556c32ecb91311,
  0x5ecb54b461a6293aab21176819032f6324064e9e8b9d15374c53db58a2c64b9a4ea4a429ea636b65d5c9
                  ]) (by decide +kernel))
                 )
                 (br 175
                  (chk 9 7 4 4 7 17 (p512 [
  0xfb3169b068193f32cbb20a6497255b5d315bd86220d3b18c12de0ad73d4a587aaaefa81c4521a6835e07110fd8a91535c84b4c9f3d4cb88a4c4fd4d69d6e6f3d,
  0x370f2c64fa6287bf4cb08798ccb78c9586163031f2486128784bb04872026294e13d0e8f132b12ae4b5f365698b7658b181aac6b8f955c1597c8c51e4cad6d71,
  0x444b79697ebb7cc543d6f65aa324fc5ae7ea5a025ca6e639552ab492974d41e2a4c54d40632c3828a5a425894b41d218a94b80b4cb788d6c65881c54cb2e6c23,
  0xcdc5ca9d6e176698d3a597eb12122c4bf152d7498c70b184c0d635d93eb78888f16ba4a5a3c4b909fbf55f832ee57aae9ca9e9ac314fa696e1a7612e60233505,
  0x48f31f2e3f4a4a7f6b5d85093ed721c98a92c7045a1599a4c1d374993f2ea5f9ecbf972c129307539314245249090f3161a1281b1c12e5fbf50749b2eb929a83,
  0x87aec5d834b1662c8519a49219bb0ca68fd2ec5eab258a6eab7ac44618b987be43058e8383db1460ae
                  ]) (by decide +kernel))
                  (br 97
                   (br 181
                    (chk 8 5 2 2 5 15 (p512 [
  0x19fd6c82884c1622aca8a10917657d8623055a5599f865a2a92a8b059387aa4e3060b4d0bd97f5762aaa2129f9fd574848ad6c8aa4397698d74850160c466f3d,
  0xd3a28d39bd35f234cacc45799cc04455723148aae60a31469cde224441f337a6a6315131828fd88b141f315a693788b4c5160a88aee4e2ac90a6e2d3614dd8b1,
  0x72045b4caf43a9ecdc16c210ec7242c134e6f1124e9ba4a5254f4deeeb494f55d194846294f8aa334922b37a6882c54c140c293058acdcfd8885dab34951453c,
  0x96eb95fe0a2dd0555c829a7376693f3052593be45493f82a4260d211096669298c1498a1ed363882a433f5543e97a2ecc166ca9c5aac98a7290854c3cd3c59e5,
  0x78d3d07514b2996abc9c53e928cdfc14a6f0957e95a5ba4c6244996b91495ca3337176699570fabb
                    ]) (by decide +kernel))
                    (chk 9 4 2 2 4 15 (p512 [
  0xc84887982ab929962ca992f44ca7e21357acd86221e282a2261cbf3c5059f90593c5521a68c51a61a709306b311024df280a0a8f32c6596e88a0a6d8ad366f3d,
  0x857f6989f5f90720abb17b9bac2a7c445dac77f2324de23272ae9ba5aa4b1e9a415112c29b87ca0e88d5e9a3e511acde60220a93a4264d3482847b4e6f1162d6,
  0x4b452d251ec720b611263d96e5658b4788f2dca91ed8b37888acd154b21e5899a5160a21e969ba3c456223567f6088ad359a7d19a2ecd38aa1ec57cc04a59375,
  0x20a414a13f6224b54a8f41c82b2c82a23579387f1a657a9c5bbe47ec4429e0a7cc9d7f4d14983a3292865c552129eabd2453d2d37a683d559c5ce4be96e5294d,
  0x60a304d31a67ea0a2869ec72da529a7618889d2a5110a724d1ed320a889118394ebb2925ba5a889eac75c8d3584294b7a28d3a7c151114f5160a3f632b1bf979,
  0x17320a96d2ca7aae53f32bea0ca5b4c69869db5ea82cdc2b60ab90d39fa924166f611729b9a6bf0f1aba6e698b729f454b
                    ]) (by decide +kernel))
                   )
                   (chk 6 4 2 1 3 11 (p512 [
  0x15753d3f27f032f23dd0f5dc055b26f3d11511ef74993f23290bdd3d81890ad33f4f48d495190f64fcbf075d847bdc4162a15f19585ee27b1541aedf34d
                   ]) (by decide +kernel))
                  )
                 )
                )
               )
              )
              (br 129
               (br 136
                (br 158
                 (chk 8 4 2 2 5 13 (p512 [
  0x614743c16d60b5b0aa6b72fcc3a58c3173051a3a59a65da0b4587cc44260a2c70598a722accc9872d465592c731cd9614944b5474f4e5190b0ac4c3a3cc696cf,
  0x6aa7d2e7f2d2daaa8c3106b753ea652cb757e7e424808ad53d577b52d8251579186d78c95f28a61aad4b929533dd194955565cdc619fb211065b9a320b535db0,
  0x14b84909212c3a9abe2ad45213535bcfc61ab28a9591868295330d6e16a51c2482ac6d1d6736bb33e2fd
                 ]) (by decide +kernel))
                 (chk 9 4 2 2 4 16 (p512 [
  0xa98a26d8e7b855a9682c54b19892d58dae15652cab96c251961e6c4c5fa6185260a528b531d6e61cc62a7bb2c2b4b1829fa22b053f55616e55ded2661c868f37,
  0x4e0222a2bca382b2dee53da723c414b18aadc456128cb0c7e92d4c4c3b39532c51982aac47992639395cc2c47b63cb929663150b97ec656e1ee62a032d61d2ca,
  0x2636b61d3e973f15535e12b29794954f15ac30ad82a4ea64948490568d214d916b7af85295a5ea6c558d70bf4ddef075f0bd9391561d4c57972317592fd3645a,
  0xe82c9501b9e2c5d501a98a4a4b1540736ab4d9612d219e61c56aa64c953909cd56a6878ba909a9d545a9a761a3961187537bcc44b4f798a13590ab586125c915,
  0x67216758737475dc43dfa2f59e674b0a8afda3aca28b15236136b0bb106b5d1cc3829057bd4e624244b55347adc6196e30ea69316151d535b987ab12580a6216,
  0x7405472aa20ac392aec4659ea38d3414c3232cf47a0e232cf55482d1d46ab938b730c9395984e6c6b8b749612618b9426a6b18f782aee5a54c54e021650955cb,
  0x3920a8ca032d55d4c30e69ad36b32e0b6110621f75416622acc380849957053154b45a3c9c3261242586a98f734d535149d202af5d8c1ad7094550155854a12f,
  0x5959f6b0629fac380d4c1fa5d603195559f57a29732d6cda8c20d9ebb32c11eab2f612b48ab68c837e8b1a32bb21e67b2c4c6b282aae5aa4dbc24dfa829963f5,
  0x51a8b01414618ab5196eac861da5595d56232c9b294d1ade0b3148419759c58c162b4798d2c415632d74f524b190561bde622caaab3c202c3a9cb6725c480901
                 ]) (by decide +kernel))
                )
                (chk 8 4 2 2 5 15 (p512 [
  0xcaac8ad7e7a304b9b5d6329acb1968b11955d1565d4dee0b754d96bdc54c131465858a2a55d2c4c4c9589ee60b2e43610515094c69632d5649ac4f78cd368f37,
  0x8f4922b31878ab9963c561678ab60cb134665b0e9b6b07546d1c678c132c5888d2c506cf5585968efda2987192af0f93cf424d2d53549466a626ebe24c7ea4a8,
  0x54d9f2529a5ad4da3c667e4c42e59e61c650f067a7f19a3bf68b2715f3365acbb2b69af12acab9af530cf295aeb3c664a2c31528e1736b116ab8cbf52d988a9a,
  0x8c919296b58b952445c650efd43d2d5368f3f0cb53c969ee48440b0461b2cc1aa6f7a6b3c5d85d9979b4185da9f4d2aa5cbf4cb1fab1558b154d27479881576b,
  0x9b2448d55d210f690a5ab798d1c5586d478a92c6be29a469c6a61766b875568bb2b69af17b89755cbb4b62a4c61e09755e2b31
                ]) (by decide +kernel))
               )
               (chk 8 5 2 2 4 14 (p512 [
  0xc8cb5dab6af1ef3719d5762a5dd5328ebd829f331156404f9a285597a7cd1d4622cbb5acb53f110a793893c06220e7052b298a329692d3d59337a39f23e6bf07,
  0x95763068359c31e8e8b3dcabaee5a2ec96a127a9534fcc9988b18cd1c5948d82a2a7ad6c5c8556a64968f5d2b68a9b8bcd1ccb96c05563e4525677c9ee82b0c7,
  0x3da688b0de585314668e48915808a3c5505458379614fa3ca9d5d76c32b222abba9b06ab92be492aaa8289d8088f55492b24a3c04179eead459494c5052c284c,
  0x65a348ca1256a2ab122a32e32809194064b5312d4f6ae2bd5954e4ac30c517b19486ae14a2962a90d1d962a68ca4252d1e4a9f0c3809568495351d0542461957,
  0xcb24a8cd94b8a42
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
  (br 137
     (br 121
      sub_9
      sub_10
     )
     (br 151
      sub_11
      sub_12
     )
    )

end OMA.W315_119_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 :=
  OMA.W315_119_H3_R1_H4.closed_to_goal
    OMA.W315_119_H3_R1_H4.init_r_bits
    OMA.W315_119_H3_R1_H4.init_b_bits
    OMA.W315_119_H3_R1_H4.main_closed
