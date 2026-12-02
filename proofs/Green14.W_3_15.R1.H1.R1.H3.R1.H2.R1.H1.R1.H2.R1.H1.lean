import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H2_R1_H1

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 153 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp hr153_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr106 | hr119 | hr153 | hr217
    · dsimp only at hr106; subst hr106; exact hr106_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr153; subst hr153; exact hr153_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb120
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb120; subst hb120; exact hb120_hyp

private def rootR : Nat := 0x2000000000000000200000000800400000000000000000000000000
private def rootB : Nat := 0x17ff000000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 153 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem a_sub_0 : ClosedState 218 (0x2000000000000000200008000800400080000000000000000000000, 0x217ff000000202000000000000000000) :=
  (br 129
   (chk 8 4 3 2 4 13 (p512 [
  0x52c494963051ae9d94a58c2c314b19ca5285a2441c8d8212e9197f0114a5f996b114a4ba256a4053927291a3294b053a434d721a32c36b10c382a7441c2d528b,
  0x2a1cd12588589853b29ac841c8ca6ca45351548e03596b9394a458c34fd4663acb1a2346525c87eb4486c1c9dc6562276b18084ac054b276b19192927301858c,
  0x1051824490552c7ea0a8f959ec378e70b16c9ca522742aabcaf9cdfa29a5f964a3c2e021ec9cc148f42c455073a89ec069aaf139829cc80a
   ]) (by decide +kernel))
   (br 101
    (chk 9 3 2 2 5 19 (p512 [
  0xf66212357e7e72b58095d45c98c151d464af8fa16a8598868aaa98bf519478af22daf019e8a90426b8a998b243e9ef294e48b917190b14a59a5a94d9cc061b3b,
  0xc846942b922f193248f93a578cd8cce48ca0e62d048c93b297e96d4c491a2e8d8fd948b4d34fda0b34164d194d145159b191ee56e0a224f747cb1acce483a463,
  0xf74750b3343e5ee80d3d8e20ac762919455051a31d334474b93360a80d3c41b5d623f41e4b25ec0480a63190af219aeb14eca4688ada5ab998a3e2d73141e829,
  0xd72cacc4c90b934512a7ce4449628bc65fa11957ac4c586c7457892aa5424951e988cd2bc9708b809ee4060e7921a80ab5153a8ad2549714261a623f5aea9448,
  0x90106e61cc5150698099325b194f262b51f2cd187410cd14e03472026890198b1eba4e5313f5018b8c586844a9e833e5af2316a4e55e2a57266825b4f344a12f,
  0x89013e4faaf3d861cc47b95e3c92a9eab2f918e9ec047cc651e29ef719a890b9988b950c144098f014bc2c596625c8cd514f929b415789517280d3498a4b5f61,
  0xd55317318b8a09312f5f286a2ef7262c52765a3364a4c4f92c633470c57c94a2bcd712a48b3468bdc4894d528f750901588f95489d060a9244e6cd2942c9426,
  0x7b93a334af259cc224c57c94ba08c5a6943afa02c315eb49f319a287ba2a4b19ad71ee66b0e623f4cd14d6196dc6d7c6f18a7bd6e5b170cd808cd51572315f23,
  0x3145c8734498abda68a2abcaca8a98b0c2cb4f3dad661cac4e96aad95e334b52be8625731a6cb49895e9cc960b5f27a64a324e50156c7bbe47ca94ada967cc54,
  0x1e4f7262314f75ed348093756d6d554ae9f34da287cc7d15143012729dac8b533423d865cd8e63050d73f51262839a24c558d7a2a4950d798a0289
    ]) (by decide +kernel))
    (chk 8 4 2 2 5 14 (p512 [
  0xba0c9d578472fe5a63caf1f244cb6567b2863dc63a62630c1afa82a9d2cf61ed634c656262a1a8a898c7959ec431313d912568c795dae0a1ee463dcfd4663b1f,
  0x650da58919433f50d3abdd1529ea2a52c50b69db2abc2d57e8b91e22475315064a53f89959534aeaaaa3a9af94a5198594d5044484ef941cfd95cb4305525687,
  0x8aa9a8350c4b44c85cac1c4bf858c12dc150d256fd1ee8ea261ef1350c834fed623c3a98a8350e16227054
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_1 : ClosedState 218 (0x2000000000000000200000200800400080000000000000000000000, 0x1081017ff000000000000000000000000000) :=
  (br 156
   (chk 8 4 3 2 5 15 (p512 [
  0x4a242bda2c51474dd5ec3ac69a62c6ba3a34462474ff45e1d9e22515254c54ebf42bd453fe9229321306aa3fd81292b192a7a3447fcdc4dd549ba3e654f5fb23,
  0xfb978c5a3c4c4950d48bfc9e94b564ff4490d4dae48693a44aab3b60c14a0a1a588892c56a284c32d4d1163415789315ec52c516344a147cc94a48b23a39a3e6,
  0x265569a4bca9946655a56a16994b054d455f74113647d214f5ff3716221cb967a2a55cff4ec61cac8aa6e422b49b225924355515a95a268eb25374f69a554a58,
  0x1574bcff5a458c844d9fe224a11635f555693dd8257d55a6b2429a64ca68e3263a152a9ca5ae1ae97b054d9d843a87293249b2b572fb08d54d69609
   ]) (by decide +kernel))
   (chk 9 4 3 2 5 17 (p512 [
  0x8d722d5533d8e92325c589ee9b44c60afc60b26919f451d62548d764ad4a69674951648ca3a3a7fac49327537050b5869726289b44ece35e7a50505a4bf67721,
  0x985899232536898b5325417ebfd596b8b094a67c35153f5132c2414aac3486c4d9221b6121aad5492b415a34d16b86a56aad0434555578cb22657a174d86d0c4,
  0xb96684d986b9344c520dfa2c4cf162a324c5899755e1652ef69b192aa83dac49bded0b4d90533e57957f97b5ad2b22d151fa49a2b410c16497e5855551d37298,
  0x989a8ad18a8f760889a8b15305624ad454ee7f29828a10d74753d1ae8ea4da31510748cff44d924751541da295a7ab17ed044e9498a8b4cae9a9187d12667aae,
  0xd9feb13debab4b04b4aa44752f48ebab4ad444d3b94a3e91cb5921e4a922cfb1f65ea9a9fc7c26e3aa29824b52b4fe3e891522d2b59595a2a68eb13dc8685248,
  0x5495232be2268e524cf1169695e87569931325a2bb15578aad151554c7460a468ea2696ceda3292c29795a9697e9daaa29afb6b8cd8e93b5ac97c8c97a461239,
  0x2e6b2c195aa49da2626e8aa46cd2bd365f915474a4d150d2a6e244d6560ac60a26ea4d1c58426d167db261aa4ced45115608c164942d728b2b18b1d7e8a1a934,
  0x3a2e4c34546199a8e973970b95798e66ab4b89922e5423eca360afc5149733d228a8cd1871360cac8a8c997a4a4ed13275829b12661942182b94489fd1515125,
  0x234fb48844b256209144b04b1182c9126518fb324f6a12beabafc3a926648c958a6e26324c148c20c9760bec4fd9226cb1608b12e55e8b1164999aa99d8c92a6,
  0x16b51cff51491a26a6cb55911fb5aae4fd0b56cf45352f899ff2527b3b12d30cff5153d4ee0a44d3d97bf462912648a9
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_2 : ClosedState 218 (0x2000000000000000200000000800400080200000000000000000000, 0x82217ff000000000000000000000000000) :=
  (br 137
   (chk 8 4 2 2 5 12 (p512 [
  0xf9094b3e58e3f6371911696a963d831c591d8d9ee293474b48327d824c4c12424c5fa609ee484f73ad1c7ba7caba5a7e9ef1d5c9471824e94290bf51b42e32bf,
  0x59173fcf952e42b518250a523060a2844da963da0c6f7e8fd1fa609aea15ccb4549f25c93f1ae4fbe582045c0a5a56d4b4e87c3d9178b7e829d6518c9333df21,
  0x2734b172cd2ae5e96d17b31a38bd4fb0457ca38f645d2c3e2964b1124da967b41bf426d5f4199a378d13e44d9ee831ee6fa08fd3fccda
   ]) (by decide +kernel))
   (br 140
    (chk 7 3 2 2 4 14 (p512 [
  0xb1fa66a6e42c304d92a52497d8d4faa8b1bc8fd8fb3457a3f4580a62335454c4a548caf17a3e52f66d6d3e21a9fc8d376bc6c8588a99ac346c44a5e0241a3ac7,
  0xd59a434abb367315474688c655d3f8f90d968a15790118c9f2a59a0b2a7c8d1713ec13e491a3f0111dadad64da9c937e89d1830b1ec8b5ac4fa468b8cd53e035,
  0x9ea9eacd5d2d0a6930ea5c8bd1
    ]) (by decide +kernel))
    (br 142
     (chk 7 4 2 2 4 12 (p512 [
  0xe1fa25cf780afcb5302d18daf44c5018296b1f1726893150e165645c9a33147dfb2d1a24e468ad4b09a27ea855e2e57b0d12e636fd969050fda6a0b5b2d63f23,
  0x4f4d113d3460b0b46c2d636618b53fc5fc6d2620d5e46c85c158e56c50a6c94c2c86a03417bd5c5c9e
     ]) (by decide +kernel))
     (chk 9 4 3 2 5 16 (p512 [
  0x1d129e9ac1b5827ca6d6a3442d4a1b09a23460a4e4d7a59ac19b012fa965393f3dcde9b145ad93929b01179ee4657d0d1fa869fe2d53e6bcb43f662b1cde371f,
  0x525c9177e98207f49918acac6cd514ffa09175050b55c2d536bd9bc0419a59c68de4bd17ada869f5fc6c245f28685498f159b8fd58c52c8935a7c6399b018281,
  0x49d54ad8a125d36fd434b18f74550d1bd2e9f13750b5e5a3f4cd2cb3927cd728a7c9fa6696d6bcdc8099a7b9317c8fdb2c8c609a24fcb56a345311a25cd550d2,
  0x8b917908cd3dc7e87e9f29b29d9a5d5febd09b3e92a7cabc2da526380ce6b1d50d4d96d7a9707e63a1a7e8c73f5fe26d721fa86a45013fd5e26daea19189b50c,
  0x5ee24a9ecb52333226cbf6195e4959a262cd0cd4d8cd3057e755cc147f98e415552d652cc68e33498c16730d90855d9a9b344a4c8cbf80c2c2627cb0616a0962,
  0xd48e724c5293a9293e4892c449a9cbf17e2f52d48ae59a48d051d4829234154262ce4d1639291420de91ce586515235794527298c8d295cc1468931515f286cb,
  0xfe967b9232854b09d7e99a7bcb4a2abc98d5eb62bc4f9ac6ba434ba194b296c13347e96a668eb2d20b573dd37171057c9311a298a468e3445096aaf21a9ba0ab,
  0xa1404c74b5362fd3d20253a6e420cd9b97f15414c792bfc949fa2860256c6b27231d15a4a844fcb4a5abe0a31c62cb4fd14d7e98ea118aaf86c8c6695e514cd3,
  0xbf4fc9b4c54f27296854ded5b98c349b9393e4d71af43a5880afcd745835d82
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_3 : ClosedState 218 (0x2000000000000000200000020800400080000000000000000000000, 0x82017ff000000200000000000000000000) :=
  (br 141
   (chk 7 3 2 2 4 14 (p512 [
  0xe3fd2f48ca0a470d44c2449f4765e9bbf65a8b19a5c93ecb196c0a2663d2d26ea61fb5f2a652404b91924063a5cbf44bab68c99ecd978977f8a72751f26df293,
  0xd83fe934f4dd1f0d5d3d1f66be4afc34c689b1c669ee86a5e7fa2a48d2f7e92b12cf91629160b561ef4f5be529719e9484f69f234bd6f31a2632a6325ef944df,
  0x1234bd1311347ebe2cb5fa7bdc3
   ]) (by decide +kernel))
   (br 99
    (chk 7 4 3 2 4 11 (p512 [
  0xa18313464cd8691f273051f27fa1e029b10e3250121a2b602cd08794c4d0612a65c145260264c35162025299a96c3441c4c98c7ccb8cd82c8cafa8e50c7536f7,
  0xcd262a28674b69e5312254866be5053165a245828318a14ad19688ec8d9648d5a8b19a274cd5691333672293391d60
    ]) (by decide +kernel))
    (chk 9 5 2 2 5 17 (p512 [
  0xcca491a7640482aa480ad6ba162a994c75fa54c80bdc4de3afd11d435fa2d0f76693a8510d4659a0b9a7acef78eac4535ee8a905276cd3e51b1f1f28fbfd2697,
  0xb86293a9ca5b3b45427e32a0a1a21a8c93b3b14d8fa769b53e0220b5d2367323272809016ad5d299012152d48d16162306029cabacd41cbc4ecbd26f2b609529,
  0x4eb2c65a2c5ea863498cb08cba1982832462053617ac1418c71f668b38cd4be46a7c149c9530d13b48c5869f5d808a994c749886acc16696a832c29ca6e031f7,
  0x2cf419474a6278b02e6033b4b4c98ea461931d5a9014e8c98595c29ab631891d1d3689a3d16f70ff5ea72409313fcc63fc4f8eb2d459294150629e8e922bd202,
  0xa404c1668b527c34262c134495c7d2982a1a8e9234351d144608bf318092942d13292b52029d33868c150d27a153610142a3a53ca3a9a67c348749882c8d0d1a,
  0xe4cf4f20a80aa71f172648f23456a339010f6c94ed343891343662669a2cf4982d49e668a19c9314a54b14339c58cd52c2e4d1a393d1f05091abf1f4759b0123,
  0x9e53d9a43a26b549bf4678f633487278ce2a47ea9513080a1b3d4ac80ab4956696d0625a33aa5393341f4cd278ce7b113948b09fa4f4945b32e3b5f2527ea0a2,
  0x522544de9e6baa491ad5962be8f00633d6a6099e7610b3b32c32ca689aa433e7665ad42263254a749e14c5c982a526c54a74c5968678f64f26e194c933aa49d1,
  0xf92751923269162434b1b2a5a9314f91b2c8ca82464b648cf95a94d1524ebe46b9224f98b0d96b048c9135053182a
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_4 : ClosedState 218 (0x2000000000000000200000000800400080000000000000000000000, 0x82217ff000000200000000000000000000) :=
  (br 137
   (chk 8 4 3 2 4 15 (p512 [
  0xb22d6a217158c88322d2114b50a3eb513f85a5f2d86850a748382831a848ca1b213dc67a56648cc7c9054659e3a8f97b9191d642834d810af9338aec3a6d26c7,
  0x47b046b1d62a1fac92353a85047a1b151fefd589eeaf4d8829facd3dc8a86d2fdfa7bd7d268b19a116ff4bc935f91d3dcaf8692f1554ac675f7cc6c485ee1066,
  0x7b8c18ac34c3a3a2c5fefd4dabc262f76496a2d46296aaf2161a2bccd828b92d482b151518a4aa75fa3449d1a57e4b45abdd150bf41572648fd3dd6a608d121a,
  0x2d4a9278b97e9f29330e314750b25f19c5a99a8a92b21683bf929304cd308d11fb0519a7ec64b59e9ac314cd3dd067b618a589f8c992331ee8316a60c143e52d,
  0x8323a69c7c99c4f6496a6b0a15251f475296497e7b25a8b8c1242b513d2d8692b52d1f7ca6c2d536858bf
   ]) (by decide +kernel))
   (br 141
    (chk 9 5 3 3 5 18 (p512 [
  0x62b58099225d3726e3a162a957c9d4f8b94c4cd19aa7c058d33a96c7466fd918af11233526912b4afa5e2c4af8c8b52a69b91c044593619926668a98ec358ecb,
  0x191f52d94b342d59a648b933c55c4f5fb0e3392f534ed377ea163361b1d4984d96a98b0f014344c4478087586a5c2e4898088b4e9623319a09e8bb184ba2c66a,
  0x449227b9170b54d90e8bd4dfa3361abf25623e80bdc465fa8ba56cd22f2fa99693f51f9d91f86d7ce6282f71fa42ae432eb53dc738594d454f94365e7e8fd117,
  0x26b22dfa19a5ad761a979d89d2c406d3b458b6cd4f90147c7b88f8d6270f5fa8aa1b2d0de2e51d7eb24949394048b4ad9b191164e9011f290cb4869f31966e1c,
  0x96a869f2136b53266e3e49b968f94c5212c632474c51f3376392f7ba4c54902336c64748eae4afa2ecd3589d12d7b92eb51fad14d8b51aeb1b34f745864a3219,
  0xa465375e94d54e5af90bf4585b35c6f39857c046bca4cf19a4aa5ebd918cf192f9968ab8ae4b942439bb04b193b48d3725ea99a2a125ebd21b1c91bdc5f97aab,
  0x2bcbf17a57c653708648c8d5717a5fa6e91923578bd489214c65b0d13
    ]) (by decide +kernel))
    (br 145
     (chk 9 4 2 2 5 18 (p512 [
  0xbd924c4c9565f2325fa3f63b2d4044e62e2b7077ea165260a4164a56d63809254f52d8eabc8b8af405a2448512be7ec14f6416962722d4875b52cc74dc7d86f7,
  0x5eb49054a60286ac498a3ac51a2cf90b1c9ea62a49624c51d2e542688b92bccd2732919abd7c92927a5cc152109d98a4a234b920e97a4b6582a851d3f441ca14,
  0x4e98aaf61c843368a7fa3a2d49b0a11d6730525a8fcbd8620a7c8f9a2a9ecd10580c75962036954d621a261c2c4599b52c9695e469421ac2d362a4a1235969d2,
  0x56b3b12233c97275533120a808b9578cf4bc742bd7226caf9369dd8c8c96aaf58880a34974eb3596404a91013e53a85b342765ac122a2d4a125475808c912afd,
  0x45792f1d4e89d334a94b485594c527aaca0a12b8147c6767a8f9acc5808954153aaf29d86fd1165781d50a5796b2d668a918a4189eb14574b89e1f53a5485556,
  0x6d4f66a3b154595916466ce4acd0464a73294f55e12e8b27b416288b61d632bc28572a9ac45aac6bf19ace8b958cb1d36773d808949394a6768cabc8b20254a9,
  0x9d164165286b2c7c95286a5a2055ec317a5c9fe3395e6b882a1b2d202af47d86c109ca25725292d244a55a99a14a48aa432498d76764669e4f4cd4d8cd94ac42,
  0x8b2bcb122e4047124454abd1a1f81fa3d175
     ]) (by decide +kernel))
     (br 126
      (chk 9 5 2 2 4 17 (p512 [
  0x2a032b1a29ccc42a54a98c64415eeb98e91d5144da571926283a570521a8b857cae0a45d654be335f04eb24b97bafc869368ca0e5fcb44a98a4c5177bd2e52c3,
  0xad89e923fe7a29e574118a45521a49159ece44998a58d397bcc44588fd7d3a8b94f19828c5a6d1f20ca094b4b2421f53a8a98a8086d41d268b9785f9930115e6,
  0xcb4ac3253d2fe8af70c5305192fe8a7fa2c8a95bb19fed78b8a4a2e8f96b45e7ac91369f10627b5f6589531656af18a2a4b9838c52e4d17c8d1a49828b0afaa8,
  0x2d625ea667a757e41452ad4cd0b954a2e5a99e8b2eaacabe331d282868af2849318ca78c8435ee499ccc1969532fe9d12c6130e935a864d6d2b1418aa2dfe0aa,
  0x95f5ae568b8d18f9050f78092995a9a972259219b312b254a429cd04a6a0ac9193555a85c95f0547e5a18aaf2748b19298c7c4a5415360b2b9b8891eeb90d2b5,
  0xbc64b1416ea5154f4ed31294d741cc95488b4e501464a29eea78fb5f11662a2f375795357d191ee5495f452dad7233319583991aaf16280a948ccc53b291365c,
  0x5657c6521829012be2e22d2b6bd044f48d8caba2251941cc5a08c927e5a43464bdc83a9b2da589b5744e98b5522f3923e47d17baa5b4b15b8fd7e0b3b22e4048,
  0x8ba5e561f31715c8b88645dee830d90d3153120a8388d8ba0cd70896693a5155e439176b8ced6224c533c3dd9a314b157c14f61cc82b34d749a2c3dd9a466622,
  0x4722aa299b4d13e7b87d23e8cd14b5578588b2b92259b0508299296955014655e55481244b166c5c4562ed712e8ca1a26ccd1728fbde0b310d7334f957e2e51c,
  0x4648ad148ad3c435ef
      ]) (by decide +kernel))
      (br 99
       (chk 9 4 2 1 5 14 (p512 [
  0xd505b5a3214a7ceac829428cda6be12cde2d37941d1f9bc04499827b8c1456be8592f3de9e6689d455fe4b4cd98a348386b1268d7f8549d50124e628ec358721,
  0xee4da5f054063a58c569228ea5c398f9404a1214cb4ba6c33596629fe938595b5a4254f6459369d131a5c2c1eebe20f6b9ba4c4e483358aaa33694d8a156be42,
  0x524ad61996284cb42c97216c12c6528090b30e3226f6b57e730595c5449963588937c907949634144ec1e5e58d2d1429b126629eea3be6621ef054a67619a4b9,
  0xa6c9c92e3aa4c68c7616216b526c306167f8509848d4e90b3448341d270508d1d46f9c9222355a87112464cd20c7b566023fe724163b1f1fe52e0a80abf2f618,
  0xb1d61d0442d5e6188fa3ac3648c315b0b41d297c90b4c4cb86cb4949011ad0d66a623e44755e4edac4e90ea2a972f8f87c962cd2bc1fef93455a3a90d143059c,
  0xd474a79a331af8b289bb591fadd7c4febf2f618cb85c14988c19c93929e98c36528fa5647d2b5a90d21b1f64d2c26d9a476722bb013e56a2d701435071424da0,
  0x11d2ca8fc348e90
       ]) (by decide +kernel))
       (br 144
        (chk 8 5 3 3 5 14 (p512 [
  0x951c929a2868d11a286ae4a5548c3294cb4ecc4828ae4bc86d1d874f29e648b92bc9b86cec30c9b2e6631d9694d41456d3d86c742be1aac9828bb0d073e682f7,
  0xe697262579318e92e20c6f25ce69b1a25c85355e4da5c5cafe76a794731501535318eb2cad9964956752616b584287c7323ec1988a6cc53f8e929a7b0e0a324f,
  0x2b60a5fa746932d0d45448c04428f91b6169793f7fa4c1a5928289eb2632275964a982af61b34474f67ca2e43501ad91d23a86a5cf945d316589d2bda71cc018,
  0x9fe5553fc3abc7304714e7e2b56a3ea5c80897536aa96ca5261834d90eb124c8c89dc144dad562af16245a5e20ab124c97b58b152d8c45cb43897e4ba759610a,
  0xaf2325fa04d1050c055e4eb0c4b84899283ab905277190d67d27b171627cad46ba755e3e49d4152920a86a147ca5caf96836a2abf1f29f
        ]) (by decide +kernel))
        (br 123
         (chk 9 4 2 2 5 17 (p512 [
  0x2d5a9cc1460a9296864b34c198c3452d5f4c60b250cb43592a5a5a7cc5e5212b314a44c4f69f9130d19a5a844922cd29b458282d51241522cda0c0498ae63ac3,
  0x7a5068a668baa8b5f98c14415019895e9ead44c44fab64d95b5f4be0b2d4363e4c4af21657ca7a560a2a54b5abe4b1a725ab04a1a9e39a730192868972988bf5,
  0x9b2631d96929344b524a98d1c86a6339a5c2c9c852672ada9a60c1541a2865a9250d04439224fa724dc1501988f90a3a151285ac33196987216cb57d2d869012,
  0xe2d7e24af9277312569290d2c73b98a3a9bcd931244b13449300d1621a92cc5591f22bd9295a5c86972bf252b09294355e3e50d5ca4c51ece435292bd724eda2,
  0x268942734d866952cb378a14351d4a447a533112f4fd67949634c53b59e2e2e63a9b2d24756a3ea4d2e3344a48641a6c949a293252a48cd524b5498d150d2941,
  0xd2d4c0ce464cc480a62405314ba3c4e95233d31afca60a2450115706f4d66a730526252afc326029894ab5a0894a62b996c744a93a3e5314985f26249e2c4697,
  0x69054356a64cbc56a5e504c1cc498cec19a54d353d98a5ef98b8a3cc61b2d1927c854cc61b2925b0719a262f983a524e53b86844b353980c945a95d2d61a112c,
  0x499c8b99ec149c9414e60b3b2ae25c969d90527626d06b52a68264cc429b014f4f9828afc154b326631f13982901a699e2a4b523ca3d04c998c348f9396693a8,
  0x1411
         ]) (by decide +kernel))
         (chk 7 5 2 2 4 13 (p512 [
  0xc32d123490124ca2c15f2949414c6322055ec3142449fe20c7d408d73e505112274d12e4ff7ca0b2d459055788927411f054493a7ca14688a11426b80abd86c1,
  0x3cac96858a83492f602948897cc5c524bd46529094dad8f45d173182c1c5aa0249c34b08ea4e90d17a40be53658526588828b1aba5a9345843632b13e48157c2,
  0xf94c5011f4b52027caa6af2c28091926e8fc1501b587b55c7ca02afa
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_0 : ClosedState 218 (0x2000000000000002200000000800400000000000000000000000000, 0x82017ff008080000000000000000000000) :=
  (br 95
   (chk 9 5 2 2 4 18 (p512 [
  0xf82db4d4ecd1fe16c6b3d89b6980467b80bcd134a54ec1ab9132164faaecb25a89b060e14aabb2d233048e8abaa64fa6c5380b4e2e3d483a1ab199ecb42def1b,
  0x2f80a1acd1fe4652f69b05f72712f2bf2179a1645854d6349c2d9a24c8148c97a460b6875c90144a330d44da64340eccb26d2f212d48089b90a26a70b53ce027,
  0x4852ea6a47050978e8910b321829237f9ec29b492e64280c3482a327a901a2a1a43549505193db0423287b5aae8699e4165f29698416d3194a44fbdd0d11d495,
  0xe9b6360b17698abd74294c24352e404b9abb4d9348d0b29a989692e5058ea6a94892c16168b90d67b2def210af808af48e5224ccf7b814c8bb2d2e32e4701101,
  0xe9b899573fc32c7fa2c7d4b8bf94cf34bd4f0d11929ece7fc0414f6717260cbde6136977fc1429d5d82a323051952e274719660a626692e1969f18c76c689713,
  0xb14d4c63a83a2ecba0bdca68cf404872474728e13b674bc1480c75e624c49a2c79a5e9710d52a7e2c2f332cfe45d1e162bc25caf8ca4d4e202cb8b82bd4e7aa2,
  0x9689c1d570b98ea2ed30f5528d19284bc2e2ecb988c944cb0a1a83882da61667b2c4365a2e52d69a275720aabb04b0abea5dae524a4127574fe3a89b4d1748cf,
  0x3d50d2e44fe1b1925e44eae4168f291059291724c1ee3a8bd5d230a6a4682b34f6fb0296d31d43526cb8091342c9190642d1d48d1366a5a7b2
   ]) (by decide +kernel))
   (br 125
    (chk 9 6 4 3 5 18 (p512 [
  0xb8d33de0aa91393f60282a7469ace7b8fe5347b9a6a548d1e126f74652eb52aab4a461168f25d638cb359628eadbdcfd2b68e8cdaaa9691c344b9fa4fc65af27,
  0x9a7994aa727e324bd292a4a5be4c123c3e9f2608c52852252a7cad982272b0d6cc125d1ea70c19c92e7f94b4d8689356d3553494a963a16256a9b3911956dfa7,
  0x8eb3c9f34d4717a8e9ee91cc460d046999e1269b33e33297e8f751e0a4c50b434a39a7192327bb459649492d1c97415f32d09cd6ca7808ad3348729423c7ca1d,
  0xc960a2631f4a4a7c2c334b960d47989fc2f8ce858fed733c8fa168689ccbc3dc74b4ca602415a29721aa5ab64bccac163eb191d52e8e8f65bdc4a65e7b8305ae,
  0x5aecb2268e90b54d5b0d380a1b4713f1f4795b19c4a61acfc98fd2d45854b948fd4e60257e830d47ca7c2e5e27c7b4bc51d1e97c748ea632919ab4a729498297,
  0xd52cfe2cf290ce9f8cd49c65136785649cc1529c29059fc6427ccf29f0a9ac75a747091c0486ca4bac752e1a71943469adea5232cd10533c768e16a4bc644aca,
  0xa62b291bcd1d45c644bd238cce42c6329ca3b2967d9c6099233ccd27c79ad44fb0466975306b2334c152a5e3227e2614b1312e45936b50f2cd8eb5c306528e91,
  0x2b72f5bd1d57c8ca3a79ca51312f274464a15c94b5b2328fcfd2e23eadbcd4e44d3e1a2474bfc8d3f4d8f629d5b4fd
    ]) (by decide +kernel))
    (br 101
     (br 145
      (chk 8 3 2 2 5 15 (p512 [
  0xd3453e5d4af24211f69484414f645ce602d31173455e5ebf53a20acd34c133012bac47ea756b270fd4e98a61549a795d8b9aeafc6c4588bae4bd4b87f25d6acf,
  0xbc840fd161fa58a2cc534d5e09caf4b880b4c7f1628299aa919a62a5c669626296f59eb2af3d84667301434828f3584af80b345498a9ca025fc6b59cc9d655ef,
  0x2bec31913b398bbf42b4f62e49d23afd2c64eb360220afd6283dabc46501574f5589194ea7c5796a2627ea02b16999e8e18357c05ae28ece92ad313d4b4d6cd8,
  0xd1e5795e8e3128fa3b014145c8a1588af33d1c66868aa6b24d92f073d8cd414950fa7f0b15495e0af8ca1b01274af471ea2be02629194c4f54ec1d3e19341404,
  0x45c9d086a34ae1fcaf07f34
      ]) (by decide +kernel))
      (br 175
       (chk 7 4 2 2 4 10 (p512 [
  0x520a7ea4dee4854b1f290a630515f19668f3574f769c7c2b71f4949333dee127054344f90e86b4cad9f2cd33e432f2d24b48094186a5c474399e3352165eaf1b,
  0x1052c331202d70e64953156e1a87252cf15e56d92a58af15ec952dae2d45c9370
       ]) (by decide +kernel))
       (chk 9 4 3 2 6 18 (p512 [
  0x4e6b5202a6b4e4e41cf933c67c653121b2910d7bc94b88f64eb365a414f947d4d24e4f62e8ca1a8fa62d3162fd2626798b2d2027e927698974bde667ad6434b,
  0x24f941c3dd725aa5c41a3c828bd69a7ccf16a828d7ba8f6162d34f99f1f09d33d6a45d164c5a7194a5fa41d4d04eb250e67bdc838f782a82a6b34828fd7999e5,
  0xb48aab14f71ee62d1c817c8f9155195a54a415411f280cf519449052d4f731482a24bd98a1e2ed3080e0d075ac8ba5e9ca529297186e3c5aa0e8bd1d4f4399e2,
  0xd21335352652e938d8948f78ea3e972422b70147d4d4b91f4494da0c148c97a4869b0d232a5938fd41444c052113a5894b690af6297af9105589475ecc4bf8f7,
  0x74bc938c8ad434f59692d4fb363697121798bd16a7f12d86a3e57282a78fc96a1dee47d2d12e47bdc870adc8529a09f2aa8f796c365e8c823c8749c168e0c24b,
  0xb364219e7a98b174a4f315397a9e8b94f8e96141ee2f723a20a86c2d1790b365a47d634b54f23e3249f4655e2bcbd4653a4751733d195abf47ca3a8b95720e8,
  0x2e3f61a50482a82fd336ba2bd4139ad64e56d316544d8f76920a8e9ea7c8f68bd044e88b2bc9d16a57a34f58c862a0a8cabcb5a0bf43584db1b4a23493d8e32a,
  0x7b12685a2f691ae5e8af21ab54163e15e3a63e2f417b882a7b75274ac9078c89d82abc5790159d5b45c7b82bdc56d59808a150480abc43d8e32cd1e64659a7ba,
  0x647a4c87b48f907f35d6b31584cac365a2c52f47c7b21e823e59ef7129406321f268c14ba95eaeb5e3e0ea62a0aaf5d4892747c99282a7ccf8b91f26c93474,
  0x435414141f2af4b4cf8b8579531783bf4
       ]) (by decide +kernel))
      )
     )
     (br 133
      (chk 6 2 1 1 3 9 0x52c9788b2bd069b24c4652643a5c136f93d65af712d43c6c96a362af1b21a8c95a35d1d7b9ea8dcb536cf (by decide +kernel))
      (br 103
       (chk 9 4 2 2 5 17 (p512 [
  0xe2ce8ba5eafa325b05499cb72146d4e21af746c9f89eb791e1f2991f51d7b96b2de7fa5287a38f94bd1b539694b43f1f32f8bb4c13d0e29e8e3e62e54c653713,
  0x609725346d3641b16f927b212431f24627b557ca428ecc4c5a5a294b9304bd2c3237e866a7c837cc662ed31eeaaa328d8f751d525a8f78ea5e14c7c99a5696e2,
  0x3e65af71394852e9fc7c4849f45827f2179a2d2f2311d4e6b67c9394a4c1aa92991c9e1a24e459e641a5c8726dfe0fe9725226c5719e327fad38b8d886a5ab38,
  0x2b4c512e7fb348ca36669f2b5ab898bfe8e83cb41ec9b8f88b9197a1a4f55bd4b097aca7f555c45f64697ce54e438a7a3aae2bf21337574b456d3997aa63daae,
  0xc8b0bd3d89b4591f16c7b22d1b2f52648cc12f51aa912e47a3e9188b51dae8e89347d4ab57ea0f1912f418f683d2c2529196ac13e61a8e8f946e321fe57e36c1,
  0x4a52ea3bf4ff41d1b2721574d8f69749
       ]) (by decide +kernel))
       (br 105
        (br 139
         (chk 9 3 2 2 5 15 (p512 [
  0x7ad6bf94c2ab0d4f54e4e9414f49ed56029b8da1c4169a8e91d509058f90526cf99687cd853d7b8cb94c5a99a909721a54e2f4b54ea6c4db164492386ac63731,
  0x929eaaa80d34b7da4ce0b8429526705729a9c3e4a623896274f940536136535390c589060422aa2cbd26ca697bf860ad27b8a77ca04aaa944e4f929d37539785,
  0xa713eababe7af9246509062955e29d1f172c594a8b4b91349c4493af913631a946089d5297c4aa5c4d91f2f4a7234fc6449f2eb38aa97a4494b97a6ad2405052,
  0x1fe9b33a372304bab6429e96b29aa2dfd672c355167bfcf60289da452e1a27c3167385a489d1eeb3aaa2354e9f4d9235043dd367fce521b085295262a14aaaf4,
  0xa5a22444bf51d414aaa0ac19c93d47d49416422437f46c4fac29eb045c9367fa26034d23e348fd25cff14e85458b6415010dca53fd3630480a2c5b090c06c38b,
  0xc199b014f49086326cff3390d97d2c9ca43052367fafe82a43410b0d74ff86
         ]) (by decide +kernel))
         (br 147
          (chk 8 6 3 3 5 13 (p512 [
  0x520b1f15748e023d6431d162528f52955a23b0147d2f3e543194f89f10d8cbe41f8ae9ca3e7f89195c7d86919439ed5e4a47c88ece5171948c9ea3290c154f5b,
  0xfe404c5829197c862ae28c9ee1a9f23e5fd67829f286a9c778b21a7b9055a4629263b7f8534395522458c142c61a82c6449c751648cf9484909014f4865890b0,
  0x2d8f6ad0b695578c528290a974d8fa7c2b4c5499164789308f9192e8b1194796c8c9e6f94f91f24aaa92556c150d538a53e459c62bfcf615d053fd2697246609,
  0x25d05458f94144312d0ea70b63d921439190f7230f64392a978093d47dfe52d232734d86abc8ca3a4753a2560a304c54849cc7490c348ca426295586d9dea584,
  0x52412c6444c344589d3d8b92b4890eecef50aa4e94a850bfbfc573dc7c
          ]) (by decide +kernel))
          (br 163
           (chk 7 3 2 2 5 15 (p512 [
  0xea6e0b130c182860c153e116a71ec20a67bfa7caf918fd3347ec8e4296c642c48f274f74d890c4c90a728c8f747c8c908854848ab1cc446626a54f88f27d271d,
  0xfa9c3ce467b85cbfd0e314875789b3dcf52b5234f94927d4f2113998a423155e538ae99aa5c8531525555a53e5555f0574d93ea58af62963217f890be65214e4,
  0xb109f47bdc4
           ]) (by decide +kernel))
           (chk 9 4 3 2 5 16 (p512 [
  0xcecb9363dc063e9f918c5ae4c90a7419362d49b2e64257d7d4b4bd92c3453ad64785392c7b1925aab50629c9f2d78b15c8f4dc7427d1e979054be82afc7d26f7,
  0x539791347a9d0e4e4a6c844bc80a3e3e96c15353e48fa727c94a9aa5f2518a4296a5ec4c9092e58a022fa47cc497a3e9721aa52aa4a5ec753e23c47a0a9b10a2,
  0xa9a147caa42b8b12aac11f3191d89d225369709f24c762d83f15c152b52b912528ce9304e9f4d8273e49d89a9e37571a7316584b19095b62c8357d36a7c35131,
  0x15f4fe02628ad1e658a2c9b82a5dfe434ff44c3e62644e329e85353f134a682fd2525382dd6d698c886936977fc865e162808ec5f1f2af24c58a5e534f5406da,
  0xc9c9f2bfa1c4b886b05693e4a5539699493a29d5912e2dd6e3f2f9092f25f555c482c8c9396d9c908f925b055b539628a53e50553856a7caf13196a424156313,
  0xb1815063250652f31137ca7e5e17229b045898aa5c141d8952e6023f58b0d10d79a6c5090d09d0557c82a7de6a70c1295e69f8506b660901416b29fbcd2f1f44,
  0xcf1657d198994f91c6c459364e8b122c7d1624ec65053d84b1ed3e3cc2e5e67b26e3e26c8b57c4aa0aafc7c479e620a671fe469f539054e45289b82cc5354389,
  0xbcaf9294765ef316262a0244d2350913315ea9f24c26c26e1a50cbc4b79a269f927210d21d8b64292f57c1f2b52b83f33a4c3f652798a0b25f2874d9415ad7d3,
  0x4
           ]) (by decide +kernel))
          )
         )
        )
        (chk 7 5 3 3 5 15 (p512 [
  0xb2bebe4a44ba631908b8c8fe9fa59198e857c7d1d0974d92d4984dc8d1d47e0247dff21117276689f25e9f94c5a6aeb19fe40480ad47d43a6c5fe9e7fc8e36f3,
  0x8c9fe8f95e1414a61ac915e3e4af29c8094e4ea6d8298c644ecb52e24c5b0c18c9fe8
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_1 : ClosedState 218 (0x2000000000000000200100000800408000000000000000000000000, 0x20800000017ff000080000000000000000000000) :=
  (br 156
   (chk 8 3 2 2 4 17 (p512 [
  0xc5ea4640a6290855efa91a069d1e4a7c8461a3a8b509032848b23b9934e8e2851340d2651582256a11054e99b217a881bd4cd4c50b4761a2b68b4ae4e4d636cf,
  0x2d576690b41449e0acd7a845aaf4786cc48790b204b156d2e53e631d1671a4cd46c90d8dae9388b47465a3a7b1970b11d4c4f69b22a93b348aa4e49d4ec382c8,
  0xf435151eb052a77548490c4e16c111b43deaa7a0b5b10fa5a56a0a1a2daa2d2d218aab624c992a47ab060a4147aa26a2ac65966ec185b0c549426587d49d7a2,
  0x26af526e486af0b16d29f476ba82858568af509534582885d1e271504186845d1d417a89523695a9d5e14e6ba8a57d2d1b9a8d7203
   ]) (by decide +kernel))
   (br 103
    (chk 8 3 1 1 4 16 (p512 [
  0x14d861936a13d5168324e57ca1908c340d5f16b0bab898d7c43917597981ec8381b04cd4b466cc42b4c12c56582c85eb2b0932759a20b6940e4ea2a5a2b5eb1d,
  0x5ab64b49d07d3757c974d8b16990b91c847ca271b0c38a95725d378587b30e96ada367dbcc82a0666a0e3350540d0d25ca77d89728e92aae83c5469a0e89a472,
  0x33461c14d31234b503619f74f5140ee06f509b50a0a96a071316294a8e7cc9c30d138
    ]) (by decide +kernel))
    (br 144
     (chk 8 3 2 1 4 16 (p512 [
  0x18dd7c8694b56c86ab685d951b578a3a2a79c3466c16922624cc350511651a36cd5890130c61a6279c15151866ba2aad15582b353a2b665a1a98d8498c6ebf23,
  0xb9e67a889c2c7ac0e8e10f0b668a5c2c66696f313b7161cd482856dea93ac4435ae4adea56d2b61a9de7410c0bce96404beac6a7a624959b05506568f9577c94,
  0x6219b312ae96961d1d8d9b1e692afe8e4369255da341d31a596552e270b28e51c3d68e32505526176553c96ad53a20b0b499052cb0b56c85a0a86d2d4ec31326,
  0x15af51ea7c98d3e55a96a1a3e495a2681b34f34b465c3527472ae96a
     ]) (by decide +kernel))
     (br 145
      (chk 7 3 2 1 4 12 (p512 [
  0xa34d422b71522d5e6b99a818295a67d8fd03518f3116454f701435961ecbdd8587271f24053132eea4053135d8f9b9596054535e7e146af15ebd202cb26ebf1b,
  0x515f09d1bd974742ec2cd0cb335064d946d7202ba9ae2028fd859a82b0c5e95a8e99a2167953e1a32d1d15ecd26e85a8d6245492b344db0d1d24b054ea8b0321,
  0x10
      ]) (by decide +kernel))
      (br 175
       (chk 7 3 1 1 3 13 (p512 [
  0x5c552da38cb3ed03a287a9870fa0dfc5ea5656e3e454a0a5665bcd1d25e07610c394a6a8e8c14fdea7ca0b250989e7058a8f3252b6a624ade715a5997572831b,
  0x30d1d3d48093560c0c2fe6b1518281a2b412027a9f24560a5d52d32f062629
       ]) (by decide +kernel))
       (chk 9 3 2 1 4 18 (p512 [
  0x4ab0da50fb3aae4567f37065c4eb39aed21f2aba262a87d2e164ad0b21634d466690b69cbe9f2f32b60a4ac9b8090b51e1b150c180a1a4151d95a26adc9d4ec3,
  0x4e819252d68ea9851a0b6d49c64b34455824568e9a902bd3589596d2f68ea0bcd53125a29832944d2c9b8f98aa6e0251d8714286895cfd45c3c5444a7e95c3c2,
  0x4595a4a856c5495ab727a9c153a43d8b4ac26e0a87a569a9058e883d6d2b9492b43e2b53498f955e3e49d0f11f292b0c9ea75b2522752a2af158295b4559b2b2,
  0x30e26e2644d2b35e164152742de71522acc86bc2d83032b295cb6af470877991354cf343df21935324e49cd74b25abd8a379a2c89a6c45a4a89a06f5159324d6,
  0xe2cb3153ec30d4162a32d0544c30495abd1535d7a1af152955af39396d53d273d5451077f1ea868d724d0b8ad86062068ad647cd2d7f0fb7cc965a20a6099b69,
  0x535caf1015158266a5a829f23462b251e6ac993611e7071ae44cd78ad5e970b32618246bd4a527f25a299a2dad714524a933cd7a2b30b5690b66be4305aea795,
  0xce82d651d080c0ccdb4969b0a0ac0a2a83d4c5a515b0a0e8dd266e093ac9752bea71b21b619f86f0a360a5a8aa274914960a368acdc8a91346cde9bcfeae21ef,
  0x8a24e98c55ae5d5eb4117e96a8a5152e5152dada631d11b87a0e2de3d6ea21cf592c3d072b2a9c6c96ade8ac0e8a227674357f54cb49aeaca2aa2c0d1ba4840e,
  0xf529e7ca4e10d52ab3156b91b40dea5d58151456a2a60d6493adaacdc55e284d11ea9d10f1596ca4a4887a765a1678aa36876b8c1404b0982afa2cd48a8cb46e,
  0x32d9b69c
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_2 : ClosedState 218 (0x2000000000000000200100000800400000800000000000000000000, 0x20000000017ff008080000000000000000000000) :=
  (br 97
   (chk 9 3 2 2 5 16 (p512 [
  0x69a74b10744ca5d5d9b0b1f28a9828296b57efab08cd85cae42af1f23e5eab2887252cd47457a5246bf5061e6339ed13a5857a3f6b11f171f32995883336170f,
  0x26adb34a3a0243486a0d8269c56962a5392947c9fb2709d508fab18fd34ef234e3f151153259a3e9fac195834542c18593920a9ca6a246c9234bf3ceb67b1616,
  0x3d9274150d9c8d356d6c56d170fc4c669826995b53d130fa6c60a270b90a8c8ea7221b1d93a2a1525d4e4a3b4e9cc545fc9caf9e6919232fe2a48e4f5b3d880a,
  0x52c35e3e9b8089b20a8eab71f0f65ed364e6b72313626ccf170c0c75173e4c10f91e6bc4dfa0cd1828f1cd3b4b2463da3a56a975b44e4e1bcabb361622e39d2c,
  0x38288fa760327126428cd7c9eaa995835bf53d26c7e9ea4da74634c6b04d64d9728521a284f5a9aa4979234bd1f1fa5b4c50982698cd2b4d3828669a71347df2,
  0xb48c7b50a3e2b6958f686a862ac119a9c9078a82a5e75719e4229513455073e64e3353925e899268fc84a4a3f154d93928e9898251e928fc544ec84ab99a2149,
  0x24c3da75630294d74
   ]) (by decide +kernel))
   (br 105
    (chk 9 4 2 2 5 22 (p512 [
  0xaa63214d9054ac95b3ca59f69f939a748d5f1f24e20f1345ac64d8b5bf490880d1513a5a8692bd92723a9b16d5e475490b9a4bf50f958a2aa6a5a569b2be3f17,
  0x52e2bd579c879bd61e12b4b94a80d5c45bd4fb93c74c3aae4fa4697a5627ec3ab6a5c8d572731d1828ecbc4bd9a98879c150db3c54b790d406af1b2c6828b97,
  0x563d5310fd97d3e3660d0524293d1e27570f92951595857202a3aae3b2aea7c6c51a1a41cb29b077277991b91abc5c95eab9239f8f33d4af528f5678612fcaf6,
  0x96b651faf510d525527ac85369313a4999ad19975956bad8addae7215c8320e9b12753ccd97a6b5b06b939374b9094f52c67c1dfa3f52724e9fd1c82d4c90b3e,
  0xc7990f2b26283d6c4865e4be531ba795b4ac94a5f490761eb05959f6ad20a4be933d149595a32cafb1ae5ea9c364e4bc80c6c435527e8ce5aae42c4bf8aa727e,
  0x18f989d25423cc4da56fd2b40fc844dc6dea19a44ca542d244beb632656f593a7c9588dac6a2b3495916b7d94449fa6788b5f992f51727a9493d51666a950e43,
  0xde3e90699136508cf2d9168708520c8779a1ea510f404909427520d3a86a057e4850f44c79a46829130d10f86ae55223cbf0bf9093af333d5af522a8d87cc4c9,
  0xcd9784dc8d2b4b880c8cf320286ce51321e428794f54c6d06b03a047990e89e5e364ac35a56cd434f39388733c439424799efd0b63aa4249e7287c35722e4a10,
  0x3ccd5d3c43b3495a0286c9d1308f192b9868f37e89c88367a4679c35010f397bf692a1066db49d918
    ]) (by decide +kernel))
    (chk 9 4 3 2 4 18 (p512 [
  0x989b85d5c1bde624d9f1f5a8a7bcca329f5741d230aed757c6c479267a9168b818720d5e4bb04f67d8fb5abcd5345d1316a7d8cd7aa2b0b16549a168ba8d7f0f,
  0x851f0e64dd5c91c1c918894b93f7d867a5cfb48d461f65b25d16d75484594650b5cbf44c7da5e9a9f2cd1413e65efd08a94f4bcbd237ed9445a9e5f8cd3e5468,
  0x435425e8fd404f93ee3ec10de608cd67aaf0b51850993011ead733c22c9728daea28bf25d137a9f244d9ec108b25d3d798d77d92333cd751bf53a1f686af466a,
  0x7d8f51cc93858cf25c67a2c3d47a97b934b8f5459f23d4bd85a269b25e54d635e867a2d428fbed821263dafc50b3cf90ea4bd878099e6b962fd17e9c8f348ccf,
  0x93d4359e5f98725cb91bc60a634b2832b25e29691a8ec17a9265ab3c26c7b7aafdfa136acb5d311ae1bccfabb36162bca38cf2fe2ea31af0b89c8435c97d251f,
  0xb849a5f4745d1d5fc4d46fd0cf21ed68b8d74788b20acf161a5849a2d9e9595efd798a30a379a5efd126cd24644c978c2b513ec17e92324d9abf7dc9c86af695,
  0x1f4d92633d3d334934fdae26d7e47e46977d87ca6c7a95eb5936bf16ad71ea5c8f74b10a5092657a2c9799a60949475655fa3efb27e4e91e7a9263ec635ad4b6,
  0x859e6bd51b048b91633c95b5c0465e9f2cf6096a4bdae9b14b55c939790e25c9367a2c51495936b922f3d5fabde635d451ae5aa4c79a5e6092f5f8d767d24475,
  0x9593e27d4241602bf13695a9e17a68b3c631013e57a42a6dae55ca15f83d9ae4dbcd1357835bcd2927e871368995ebf1f6cf458cd35c4cbed131475fabc6bc7c,
  0x8726c4ad7b0b13b132465e9813e6162bca389b5c4355a
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_3 : ClosedState 218 (0x2000000000000000200100000800400000000000000000000000000, 0x20000000017ff008080800000000000000000000) :=
  (br 103
   (br 75
    (chk 9 4 3 2 5 20 (p512 [
  0x21ce0a528fb1f665b5c498fb40d162e4f62e4d7659cc98ca481ac43ed625ca5232d4666a6dfa7a853e527abf5a608f35dfa69a1aa9196a309d39ad494b364f1d,
  0xad9b27056be6368288307379aa69c99b0557c49de651cbdfa4bca525e52c9da628ccd25e20d2b4395b93b4cd19484be4e8fa56d332dea414a32d53581a4c5096,
  0xe640d163ccb634cc19594f1170345596115408de8b5a8cb16b29996f32b4979fb394adea1ea7eb2c32e5e8b6b879924a10f327dfa86a2d2b529051428b3e447c,
  0x97a5697243a9e3dc34f917256c15a685996f52166096a28d4f051b06b2fd6b83d94b42d462fcb1458d795b05ea35ca7c3408ca145bd46ba8d4a3ccf5a2c0c9c9,
  0x4e69491f2f4262bd47d3645c6d820b928cbdacb05f208dd663e7d97a205a32f1963057b297e8fd2e4cb11f4553179a1650b0642d70a5cbd8226c90cbd394a460,
  0x65890d2049b5c8fb1836555e62334b921a669068594628d36c1256989728dca5423ec5561a90b3531969233ed974f0cb197294bde6142cd27c79cc61aa52362e,
  0xbe0ea7cc7ca1b38fd34e6e4a6aef32163f652434fd257153ed828398a6c3ed177ea365a8f34e48fb066217e56a8c8b66828c8f916c198bcccd19a832b5367313,
  0x30479b4c47de6659a73113e958ad519167db3469a3e6095a2c482c7d2d28490982454ad828b17ed659a3f48d2
    ]) (by decide +kernel))
    (br 147
     (chk 8 3 2 1 6 12 (p512 [
  0x7a9f28d525a91f2311d5aafe06cb10551c5ea7cbf117ab9eaa9e3d5b1f2508b97aa2f6b698bf8185b0b258b4c43a2c164b969be56a13e4398c7aa2d032fd832b,
  0x9d2cb0a723f4d3618934e49f3e469a727c93ea3b592f2844be72b88f58eb4d1615b6556571a5d6c234b14589d11e4e96252a2d6a234a9224952fd464f51d51c1,
  0x44cc340d59161a395af9155a3a8b290f57e9861eafd22e29b4cc3b5a06d1a2c6b99a528461f2d34f97ed1965524f531ed38
     ]) (by decide +kernel))
     (br 129
      (chk 8 3 2 1 4 15 (p512 [
  0x5ad68eaa4b5256c328e7e4a4669ae799874b1872b3ed824ac519834f14b4a546a799a8ea424a51d869ead7196959f68710e1d90647ac5174714720d1694a1b07,
  0x2cfd21a85a34f521666a848694b32e52a9a3a85a0daf57123474875a90d4747d97c86a85523ecc3668b51f6a910eb106743c1443bd53a19368a42fd3d65a2849,
  0x2c596a3418f51967ac8c28d9695c753e23d2b4995f2bf2919a9ec750b458fb4ae7ed7052cbf79d3c37a9629656c320a7aae582090d651d508c353d73055491d4,
  0x10b4148992143490b34b5aaab422c7641bcc27ce49e8e657d1316a94a1ca9618fd24258942cb518
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 16 (p512 [
  0x89fb172b233a2f0b26e8590e6bd3c7a8f53e62e85c4d47211f623ea322d8222c9f28dfa27e0e7c9a626269ae46693f0710b3f70ed7ab8f9334989af233f66f1b,
  0xb93d59a5655253e1b2d26e8bc7c839052aeb5c1cf5a3a3e26c8753e5e41e6a93698fd30451d5b52dfb591e6ab8a5bf4cd34ccb97a6b1f26e6b997230c332cf59,
  0xad49d334c17d87aa04c18bbf5ae8b0cd5092619b15959159187ab362e3f4933d5e64c45665a5fb361648c91ad4d745d96294ad1073cd318698d7ca849aa2e978,
  0x4a57da0e27d86fd335262348691e7dae4b11724ead48ba8c919064fa942c62e7dc759614a5c9629c8c134ca52b90efd7a93128485b34609ea4992924d1d4bc65,
  0xc8b90eb165a8c4f906335822e5f2698f327cabcc61a16a5cc1c98c5c5668e9bc545496a5f9721529b30cb6fd13750879d1d1798c365a2fc6741c33a0f2d09f47,
  0x30fd4141bbce3e698832b4c189a1c7c8d313c8e8ddfa6bc5d363e43054b26c7a668877e97f470d39b87ec153543c7cf64dcad55e1623ad71027cc5c40a629bc8,
  0x94ad4e8b9172fd4356a254b94a498c35532d256047258f74f30cce1652d0b2829ea3edfb474dd0e0a127c544dab67b83a4c414cd899e628e82c4d1f3cd237e92,
  0xdc7da6217a86a1d377ca851f1994e5362545f9e49d4f96a5c85162e9b8f848e8e52e5ec17a8952944dae44f936f947bf43ec3d8f6968a85297b4b368669fabd2,
  0x4dc1c5497287304a3972f920e98c347cc
      ]) (by decide +kernel))
     )
    )
   )
   (br 95
    (br 139
     (chk 8 3 2 2 4 17 (p512 [
  0x7202d319669932cd4e8af24ed325d621ea93bf6832128a334aba15a614296b4c415a651c4c699e72b4e89b34d62c142c2d5966994b79a1a34dfa15e4fb2eb70f,
  0xc72351851a249734d236687eb0cd35a89ea8a5160a89b3465ab6fd12e69a0a91abc65bd47ead53a27ca2b4d1358c9c44e0e4b94a7acb47a97d6692725da620f5,
  0x37d145cb26b1113578e6a5a747a8f558839abc8b4ec8c8099a335ea8ea5c514d14e92ea30b969946918a148d9a8ea244e89d2c55e698cd3d64627546a51862
     ]) (by decide +kernel))
     (br 147
      (chk 8 4 2 2 5 15 (p512 [
  0xe2849d21b150b14993b2169855d493d58758e0245682cd2caa48bd3392efd126d122a4ec854655cbd4147daa6fd34d0d21a7eac56a1a74944d5728c69bd5832f,
  0x96fd9185153afd5a50117b5fdfa23c8d87470cd7d8a548d8606496602cd20266bf53e5145859723a3886a947e9628799c975ac7444d422850d659f61162db2d2,
  0xd32c596ada7c7aa062f4f5132819f65cd854614281a2cfb5684c9a282c04829a69d13a69af4529eab14fc8c669a655e2a55d254f84ab34af2d629a1e52334d31,
  0x1bd375048a92b1eca337d4cb59966495b2ae699fa5c9936b37ca4214
      ]) (by decide +kernel))
      (br 151
       (chk 7 3 2 2 4 13 (p512 [
  0x615a4fb34fd243015c93d292aabf6261a2fd8ead4274b9a48a320ad342d1b7a85cc34fd9692d3d626c11a634d1d4b8d3a38d30fd4359a7a9e6978d89f99e2757,
  0xfc6c619fa898fd4e94747444a95615065244d622271521a8ea0b293d572d30bd52d494b5fa484d33f494a2a6693685d9d2ea31f615944c049f508404cf4741d8,
  0x42d150cb8ac1c4362a486167da5c9f9f64
       ]) (by decide +kernel))
       (br 142
        (chk 7 2 1 1 3 11 (p512 [
  0x14fdfa86a4a3d4b4a7a571facd9bc3d030f37e90f6693e27d4648c9f6984ebf50f21e246d17ee6413e7380963695aa5c9b92e6893125c4492ea1324f54ea172d,
  0xaf2c4892748b202b7aae731f64dd9a246b92955e570b
        ]) (by decide +kernel))
        (br 145
         (chk 8 4 2 2 5 13 (p512 [
  0xf69d1c90851bd4c91e664a8468af53a1a6cb2f4f5236c158cc4ac94540c909fb674ea1641c5785799d3a2bbf4339363f696d3a385ea0f0334d152428ad866ec3,
  0xed5e0f645b4d03142b5202af5687eb049d206cd19b2164cdc659fa7d83f5967b17f2e4c14d996f3578405729099d4653d050f31966f4d967a7bf4829e7211369,
  0x7b0f6c9abf6128c5893a4dbcc27dfa0de4fc0485d8d4527a82a759b0722a92af2b3925274b1162a2ae5e62ce9d2c458a02b3ae44fb36c61a6519
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 15 (p512 [
  0x1713abbf4acaaa9ba9e2bf55abacb21828d30c32942c6986999a9394a16a1252c92522861664b049496a60ac485c161a43d0b3241ee1682b0442d1b79ac5eb31,
  0xca7aa7d834709d305a62f5462c4c3a08abb4ca32ae60946f31465cb0e521a74717260bccb6982799475712a2557268962604a325d8f5e8c334c27d2f2b0c324d,
  0x3f70296b0d0d32686ad283bcc8ac2e1e2af0540496a0b2109b3ed26fd28caca170f10f50a567d9078296a9ab4e7e515492852d3d42bd815252d8a841bd61f0b2,
  0x9bc2c4855e28df624e2630cb583861a2685c1c8721624ca14062a217012754aaf28d9a53c794847dbf44ac61c1dfb293d4798b9335138393f056996b3eccb1fa,
  0x1828c186b3430636b3d3c1ed0e336cef54b850b2c809852f495509713eb3425549345423eb04b5879c0d8296a2b6723646e9f0d28c2b92e5161e96a368aa1ab5,
  0x6d6b3cc7ea5b5983845c1e1f679488a883a2ca340d9b051694559a969eb299bb0c1f8ce2d4c18793f19b151ed1622acd46c969828b434678392b207051965e92,
  0x6ea57a96540caf3d460e025891b7ad5c5c6b6b4cde9ef30d3809578a855e2a7ec06824848940481857d4e0f15828fd34c6695e20b7f61cbfb0f6ba2a270714a5,
  0x304a325681b34f50d343d03b387d9ba0e60883ace87105aca6b8f2cf5f578fd43c69a5b6920a21f354ea028db0494929a4a
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
    (br 105
     (br 139
      (chk 7 5 2 2 5 12 (p512 [
  0x399612abc9b13632d2a41c7e6095e8782a74a28bed16468ea631f20e8e89d2c5239391f969632e5314b4809628b19a5ca632b608b12851d21a80a3b274b65297,
  0x6d7a3e47cd1523247275795729665cf43f69265d156d4fa3b0126a7e90a262f99687ea6aa12557a405963e483a1ca348c8ea6ca557891b2d312b4f94f8bd32c8,
  0x6650f47486cc45e8872f55f8f21b4912198a0e7ed5c5152750927659632
      ]) (by decide +kernel))
      (br 151
       (chk 8 3 2 2 5 14 (p512 [
  0xeb053b291fa32c7986f4eaae9b27c934b9871f25212f8f55d1f2924560a7eaaf4f23e5cd659a1721f54c4a692ab97252c364e23efd5863a4145e9857ea7e26b1,
  0x2a65a7c60a5e429d14a4b4cba395a4b8f33241f69b32e8ebd13601b0c41a3a1529b49ca35c89b5692761a3c54a3a22b275697a97498f917a56a8482a2a969427,
  0x504fd1722da364daf4b39f32d2f250b2c2964e56d276196148572931f23d5053f4a32367992e7d91e9b608f54544392efd5093d3d50745505939a746c7a9
       ]) (by decide +kernel))
       (br 163
        (chk 9 3 2 2 5 16 (p512 [
  0x69d489808873ed3a1f3251f6989ea2f583391fa2b4cb93d5e0a1ecf5414a58e8fd4147c982509362b513010cd2959657982b120a9d11552ccb1ea4333af6469f,
  0x3251b2e02414f53e4c3272569e682c54fd41d3a324a12b4aca4a1f4a34d927a5c042f4b21fa80a6652b120e58d154853665bcc8ab0d5f2321e658a3485266086,
  0x560cf2b41d35908bf90f5a8fd43cfb4521ef510547a1e50895285f3272424e962a57985d595392027ea272b24e8aa034b61abc669468289b2d4a32b31549cb19,
  0xbcc594fb44df27993119a9382c54a5a2a3e59b2d4d93149c93b0c43a4c4ec4d4617293c545aa745ca0ab790593887335369365a3c1ee8a87a4e4553f2af59296,
  0xd96a31ea518670cd2e62a7ca7e8390719b154fcfba9a6c5ca8d27052560f53f57a45a84ad4e866be4fd41e024b4fd404a5a26b92b62a4041f0d4b920aaca4c9c,
  0x4f50fcfb262969eaf344c49883aa4b52fe93bcd3a224933d45cbf6522e4949729aaf602c3256185072d48530690ade93a2d26cb1497e93a9691326d863ed2649,
  0x83ca
        ]) (by decide +kernel))
        (chk 9 3 2 2 5 18 (p512 [
  0xa30715139305fa8aac46199a2b51258c04bd08930537476028a96297296528aaa3b0121ab1b085ea82bea7b019cc9c5794a4491e4155a1ea7b32cfd4aa753f23,
  0xc52e3f43d88eaf0273d8c9478af071bc6694a2b4bd1bdea4551b948839bca11eb8f22b1f60a5c09c6f15af54b8fa5194a15c2728465bcd5e0df014154b61c9d3,
  0x9e68695cf651ac55e284952b46f142bd146c105e92aa3378ae4a55e6b0792b8ad2a5313044aa049937a2449eb61d86f8d91617a9b6087e99aa111b37af4af94a,
  0xc89648931eb4f808f524d15305874066b2943b0c4e4ad8a8de838c34e479b2c6192a51cdc61a9307809071292f66e242992164e7b296c331e2b8a5a85866b04c,
  0xcd38f9b59e6af0f31da9645a7e4e1ec9b96c82a1eb5a4c9b992879670afaca560a9d2d6524f514993a1e7abe6a63d4b92f505a0c0410b0779cd44e90f4ad2624,
  0x2c54f31154d9424ea143cf1eaf839014555313a96c7443d4b2bca66e2844a4ae6b1726686f41c670fcd694d4d1d09ed05294749d35876f314a2d75b3c916899e,
  0xfd64a7450cb4a49012754296b06521270d43c4e9ea2e60345087a1d724f9eaabd3e6a4ad370b15c97b310a9aca7b0f0fd9bcb47a94b278ebcc4860226d6b13a8,
  0x822753d52e6252dea2c51f1f24361e4391f60ae4809264f6429c8a32e47cad68aaf1827ea42f5a094f32c21f4552d4f55d7257bf42e50d8aab4579f6938af568,
  0x21cab95e92c9c7ea1e93c753525c5c86f1643f80a422f5
        ]) (by decide +kernel))
       )
      )
     )
     (br 97
      (br 73
       (chk 8 3 1 1 4 15 (p512 [
  0xd07b5903958f66f32f0e4a55340e6f2717ab89327ea6a3f56b59c8b13b13a3895daea60d79894afd4363a4ac9599692b3435ccd65a56fd9493140466be6170f,
  0x1d077e9012042dabe81b462aaf08766e8e22747668a50decd20e163f50328cb5abc9f82840e6f151eebe28ccd97c84518ea668cd8ea063350394843c4d7b1ec4,
  0x21c869f280a2c324b9438ce6b89ccdca7c35018a8f6146d727c6752a0f03159948f683a0a41c5719697a0e8719697b5d1644c2db5d4641bf44dd4a838acd
       ]) (by decide +kernel))
       (br 133
        (chk 8 3 2 1 4 13 (p512 [
  0x5a1d9b211f24c53d43a96116c14a8f932d463e531668f59f8f38a8f32d58f2bccd0a33cd82f54946090352ed70114f60a2b394e88f0b541a5687254cd28d130f,
  0xb937abcfc55e0a53d026888f2a4a128c689469d20e5651e57c1451c6e9fc35822849b875869f28766c5446a7a8696751c86ad291d3e0641c41a97574ac51e2a9,
  0x2d42f68eaf26e5aa3c9e9ea86852e8ea79d55e5645e946f54349bc151ec113d6ba8a304cd9493213ac17aa1aa50a4d654bb395e26af54368ea7a1c5668e9
        ]) (by decide +kernel))
        (br 143
         (chk 8 3 2 2 3 13 (p512 [
  0x12564ded651537a9993054e8cd8ec9c91a2e48cf94090e414cd6487ec5c8ecdc90a069523b273590f3f4abc54809a2a526f3f22e3da97230f9a99e68ec9d3aaf,
  0x5c7ea964db5c9190548e2a45e429fcdd3aa3152608e66b8cb5193752d2b32d3a35e030f0cd829e6a0882a8b533cd41359030de3051e7316b829e6a3448fd3353,
  0x12320ac2a469f1ec8aa1c4dcfc4ac876b9cc6b93c9faae6b88f20a8727e060cbc3a7c6f23c60a2e6bcdc6099a8780897e1d4b0877ec5d3f5
         ]) (by decide +kernel))
         (br 148
          (chk 7 4 2 2 4 13 (p512 [
  0xead327669235643d52735a94b90cd5297257db51d7e8c149cfd135608fd919f2a14154613b693f575505554d61e10781a927cb34c120660c9c5198257bf68b01,
  0x84c10d6b2912456b264a1c64abe0a30296a85ea4b61e10554a842f50ec11832f15257a469506f48d8252932a31461cd4f37a4652cc5fa9d169aca4e1eb254748,
  0x2633710f49cde51a1c81b5c9699a2
          ]) (by decide +kernel))
          (chk 9 5 3 3 6 16 (p512 [
  0x5ad51226f45183654e8b533445a7553839654b4b5a57537e9473e420d162d9963e55e5acf532e6a9d7985ece43048b41a5665a623f6729d8b83d89598bf63b0f,
  0xa095f235092349cc3b5d1719657a94875abf426c8f468af11c1a51e57a75427cb34059a49f2cd4793e11a8f27cf560903081d65825d2050e8951c046695a28c6,
  0x284cb919234ea3a256c2455e621c8b9ac9d4f506fd57897a4ea10a1ac8fa3a90ebd2ae26e8ea093749cb0acea3a664648e3b030af609234553252917514cdc54,
  0xe7ea84f52470345a3c2d64e81a1d9a285613249d2aeb5a0e48c8b3dc843048e2becb52cbd919698ec0c5691a8290e668919f29aa84d14f4bd359233353b15095,
  0xd7a27432d2711daba4e6b9e891cf64243c0ca590ea092791a3a294b9659174bd1d24e7527542fd18252c8781af56a16a44a84f517a8ec0c22ea159d1727031a2,
  0x54f92553f211153799259d27818a308d2ed64f93253640d2a48c833251e28d3ec182a747e89b29e938eaa1819ea40c479033d5163cc37399ad4a4542853e43c0,
  0xfd5091256ad5f2292f948c91c0ccd12356ab279c543f67e7c957525598adc45e93e13ea92d4997ecc4a49963259a818c911a7e9928aa064e646a9206955792b4,
  0x608a12555e246a15188d4cbf41eca57ea07137a8a322c7d152830af8391e15f21418f2cd14210ea126d3d254a545883242a12555e11e57d1cd760d46fd096a62,
  0x295718b8819845aa8e3a4551741ca522a52a8d273174b978753248b97aaf27cafa0e2bd3c57a66462a4305468f2bc57a0d2a09b2f6467990ea122e81a4618553,
  0x14b35c83a4f2f206f31468189bc0c8b2b460a8d1e0b199eae83d65234fc145ebe4988876089b519075f55f
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 101
       (br 135
        (chk 7 3 2 1 4 11 (p512 [
  0xe1f2acd3d3d9bc2d5f2062e56a65d2749925858fd202f94d54b40d3e42ca313a4fd2d5f471ea2d56219a399fa4b9528f28cde2d4d72bd478598b2bd393f53f17,
  0x13e4bd654b21a7ac0c4550758abc93a6a8ead43346696a6f24da
        ]) (by decide +kernel))
        (br 78
         (chk 8 4 3 2 5 13 (p512 [
  0xb19a3ca7c4dd9a6bc550781ab444a6a52a067e858b342c6469897afd4f88d17b15294ad49a8c41c57a4e3f21d1d79a1621e0a3cc9320b1541d310a593c8dfab5,
  0x8aaf798cd858b1092475a245532af0af2bb345792166a7c5e87b5799b27918af0f32655e5ec060f03059224b12a4ba9a8579ec9f918f540424c55261ea4d99a7,
  0xaf2c422d625ec045888727c9380c6c4f8919849945d5f2108621c9f5792645c9c7a88b589ae6481740448d1d4f90ed157bf42
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0x349faba5d378d8994154712d4ba370b9087aa523c9f72f51e4e11a11e4fc14bd8a90594ae48dac458e8ecd0a145a367c92e8eaa647ad48e8c3a5afba3a8dfa93,
  0x5fcb945a068f378f32c4a526d0efd5a90335ccd20a7ca027dab4b923693a5a4153e8b9177ea06336168751a242f5721c4a1859014f9374b5464ad1610b7c9ea4,
  0x8d9f68b8f345ccd40c7b2069f5c90356c7c1bd2e416070b24e3edfa47cfb20a8f819ae8dac55222c48d2e45c6d27136828974151696c0c9ea0a588918e68ba5c,
  0x4b86126d2d8189b58897202415794c4fd3d5625ca7c7b458938ae3ed726ba2ca51cc4faf481cb45ca5d1e41427d9a4dbf482c0c3f5e63da624fae41ed9aad206,
  0xb2328e3790ea5588af294a322a16a97988a3809d457ac43a8b11d4955793620b158182955e8dac5468766c2c40498ae4f50de8b9324fab48fa6c20d0e8593ea1,
  0xf5278ea7c51d0e93cbc93893c8dfb175190d4745794a8f12320d5e4dbf419d17479bc979fa79a06875aac44755e519454344f47b57aeb233a945434579ae5196,
  0x3eaf13652882c8cf56681ed425713f07578798de3353e5714a6747a2cada0e2bf2356d17172063cd1757a1dfa15e66a7d2f8d852bf44706fa390220cad3d6463,
  0x45a3b0d242f5548a14349ba4a9ca3c40d1e6f20e4960240e3a24e8b829054d47e24b237aa7c1b45b0fcf54fcbc24e9f45c5c8b91681a1d9a0ce49d1e79123475,
  0x4f8f905532a831743abc46d2e4faf48b882ae4bd4fa8c2e62aa2a0e27a4550ef35a86ba3ab5284bd246a37e88745c7b06f46a7d9a7520e8a9059ea3a2bd150ea,
  0x1e490a848193245d2f438a1378fd12e6f21d1eb527a8e9fa2e466a3b0322efd
         ]) (by decide +kernel))
        )
       )
       (chk 9 4 2 2 5 17 (p512 [
  0xc6d629b13725e0625ca5336160f2f34588abec8b2bc4b9418a993033353e25a9faf4d13244690b7ca7eaf4d894ae497879d1c51d2f7e99a875cbed4620e1e93,
  0xaecd11d5f4fbaca9216a7dc967a146cd7ada450ce440efe3ed3e305e697819a3ec14fc79a16af86c546690b10351a753d8090b3ce1b212165794612e7db35256,
  0x92e4b67ac12bcbd79bf44dd394f5fa958cd85c84252c1809fa304fd3ee5e0976095f0191c6c5288751959324875a90b66857578a9a92c12f5ea305fb034e851a,
  0x52f27df6fd0b51165eb2621d42c17993e406462d4a5858fb10e94b051f2d5531b0ce2848b4acc92f5e622d3e14245b04c933617034482c851bce02c12bcb5051,
  0x78191f8dad41e6c1819169f216af1fa8ba8c40cf52d4a36097a57a5c5e850c553f5a9462d59a758085ec2c7d96a51885458bd80b04454f547c50a5d825e9152f,
  0xa8b15a65e40646a344e3616a8abce562471523b030892869296a068b0c18190aa31e697847c0cbd809f29d7da7c8a85a9bc5ea1d9a086bda2d2322aab8459bc8,
  0xf5372d8a52d3591cd314b95e2464bc0d1f096a06c179a264b51f40dfa5b5185ad727a8d12e4eaf30f340d8264a7489a066497289458895053527460972fd0d69,
  0xb12249fbee363e6268f9231324b91a8f88d3a88325d6246d3a3d45b11683142fb44b04b192f80a3e58ae49783b8d9162e5f68779845a26c13350f48e2ea31593,
  0x34f038588340516f30
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_4 : ClosedState 218 (0x2000000000000000201000200800400000000000000000000000000, 0x20001000017ff000080000000000000000000000) :=
  (br 77
   (chk 9 4 2 2 5 19 (p512 [
  0x9a1c7fc2d7e32c43abe1bc87acbccb4a7a3cd0e31bfc869ff0b6b896b2cbf06a9d17e5c8a539ad41f4b579a9e859feaf8e9234547fa469d20aa5ace6bc2d8e97,
  0xbd7e59c5fd2d57c58c330448d354be027aa3450aaa334c380ace8ada44d51550ae6b252c4c98723a784ed3d2f24d8e89c1c4049d7a87d292508b558bfc9789d7,
  0x59794151cb3a6f592bf1d91bdc809153060a968931a25ac54c1418b3c2d5f24c52a2a8ecbd7e272afb0e6e43451c0485bdc23a8ac3501b49fc46a7646c709d2,
  0x45466ac446a746b8b137d3cf565a1c1fef3608c5bcd1530c799fea59b93d57c3051543cbcc329f0bb3864f16672be46bf1864754d4050b5290542cbf60865cb5,
  0xa60a8546d7202798fe51c518c1a0bfc7e9eb290f59cac3236b95e2846728d3d275691fb1565cdc8a8de275159bace3d826f6f13ed2c9bcd3d0a3a0de67fa8dae,
  0x1abc8a8c958a7cae2d46711533a7d8747182404fd2745a54f8093ac16484b29e8ec34b4a97015a8b1097011961d602b50ce7aa86463fd233cd1d9e8af57cff1f,
  0x3fc14a3304519233cd5e2a53e1ea66c8c2849d2347abcd0b9
   ]) (by decide +kernel))
   (br 145
    (chk 9 5 2 2 5 19 (p512 [
  0x52453e59dab1ae236034f0ff53d2f3d27231e5f492b22fcaf7ac1e961ecc3bd8638c322d23014561635c6b51c49cce9b9ae3f59e2c53ecb2cf7b0c780c2d469d,
  0xf6c7196d7a586730cd7196476ce6ba5e174f16a6697957c3248d3d987673343d986a1578af116c333d7e1272ce555798e569ecd71a2cf4b85799a7b664549631,
  0xfd41463b162a564c720a669326f588a347555152c52859e0d4833f4cd19e82ae449e0a5fac43f542c918a8aa0a7a962a94f84f987016b9012cb6719f0710d41c,
  0xb3c9bafe51d37b7a96679629f65a8c6b96a6698a29aaf3d61a4e66e25e7a566967f967bdd7c9aa9a2b27b1bd32534fe25c8298e549543d5526f30d8a0de9930c,
  0xa5e7f883c045f907579866bbd4b7bfec241cc7a4a7a0f6cb35cc333ccca838bb3d2c31e5ea38d7b39161eec310d67a0e1628e8ea4e51daec32c44761a7a9679e,
  0xc60c7b30d5e4f95921a41eb361a68b1a0dbc678a4e4e4e8e8c9c9edf3d30660d3e619593d4aca8ec54570f37155bf9eeb3a7a28eb3a9301ac9ff0b5ec2df5983,
  0x6b0ae9f07b27d5f8321aaa9866b86be0d8b0bf7aa0b590f54b95f27a4886ac6821eb499cd9
    ]) (by decide +kernel))
    (br 133
     (chk 7 3 1 1 3 10 (p512 [
  0xa50e5b1d2b2a6a4a68868afc8ea5ed219697334c30af4bafc82b26aa12ebf33c6b90e52b0e974f0933258e6b90e29ebf4b52e29f4b5554228c3b1ae5fa0d6aff,
  0x5bd674acabb35472d2aaa9b0114795967a194750cc92fea
     ]) (by decide +kernel))
     (br 95
      (chk 8 3 2 2 5 13 (p512 [
  0x10c145946f51462d916d1bfcc3a592724e61ad4f514a3fb359620261de4cb0cc93a78cf41c9728c4058266a0f4b32c65a0241e96b55c90713a404f35ab2ef72f,
  0x5cacc9cf767cac6195f2d2ab8c3afd65132ae61acf6b94957435fe0ff79ac682304b10ff53d2e83bf4c54550130e6b4b1273fd416092e305075a881345496790,
  0x24dd3550458da5ea1e76b1e6a54558624420e0b6b3cd9e1ccf320c971e6cf4563a334f34fb2c9baae67caad5e3a11d31d2f5f4dd4f7f90726f014549bc15862,
  0x28c4196a4fb3cc319f072
      ]) (by decide +kernel))
      (br 75
       (chk 8 5 3 3 4 13 (p512 [
  0x78d6c13432da59753dcc11bd2d3da8c0b179c16566587b24c79b24cb4df0e4ac689ed6b1a250a8d8235d1d3d44192665c153a434f51e6cb29233d077acae5ac7,
  0xd88b25647ba9ee22cf73459622d824184aac4c52b53a1723fe0a86aa445a56c19694f3fc2e59645c145260a86cb4a4cad6acf1ea60e5a4147ba1c6f27e5e33c6,
  0xc923a52a02839ea9d20b1522a4e9153dc9d439054f9eb2f07f2c50113a57b24a09973729a49cb5e6d708b1
       ]) (by decide +kernel))
       (chk 9 6 4 3 5 19 (p512 [
  0x8a0a9d8a93d284a58b93cd1d9ec34d1529471474d6b315476021a2d70ff5ed2b6b9f4688cf40696203273fccf95a8430d1695937809eeb9608a599693cbe0eb5,
  0x56be28c52af64ae96c37fcdc29ec314f61a3b2d65868b5d4731e9618e93bcccb958c324c33d2b32d0e6ba2cc70cb328cb5c8ff68abc5c9fa8290552da3991376,
  0x621a34950e2a60845c34839fab147d924ae5a20ef50c360c14c97bd04295ea938b1a094b32d9230e0a41c52dea32d0164a0b591974fa38a1ca4b4a9ebdb049cc,
  0xb5ecdc569a16b41a8caf12b434f56198e3dd5e296f551a846793a4c8b1b4aca1eacf315272beb22bcb148a5449c873dd86b915e2bd1651cf3518cf41b4583051,
  0xbac88b7fd247f98e618c78eb462a49ccd0876895a9595ec30c54995e18a56cacd1b599631696c723a6691d79ac46388b32caaa5acdcac7fd2d5247562cf0b6ac,
  0x358663a5582c91274754652da350c07b49b1d57afa964fcac7b93e93b2d524a539196419bc8b3449c9169f346c75888716bafa4cafa969f09f45b357231c1732,
  0x1c932bd864f95552ca5c358e31ccd53d4b24aa58d1aaa93010cd20c6698f552574b808c753e1b4d5289f24e97b1cfd10e4fb0e0e53d7b4ac4acd6a79ee4ea844,
  0x2bc61ae461aa4a599652c3497bf454d3495a1a25e8b6286731d3ac1023a
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_5 : ClosedState 218 (0x2000000000000000201000000800400000000000000000000000000, 0x20001002017ff000080000000000000000000000) :=
  (br 90
   (br 133
    (chk 8 3 2 2 4 15 (p512 [
  0xf2bd1d4b94928659463aa68e64cc4d7435134765a1a3313e646f721ab2a92226a4c34f95958e202c324a98d960a29a67c34989f36591931434f912f86c6e5ac1,
  0x7e9b33c61bce9619a6ba3a55549b490d468a6c1d1b98a6c4db2e4619b633fc80afc82cac65ab41d4ae43a6d2ec7136508cb41926cd8a6a933153d0a476ba2e4b,
  0x31aaa4a28f7986a7b2d17e414bf454a522b6743aae41480afd2e2e54e9328653a9a22d5a65901958ad1432dcd8a4c04d119a8ec152d5f829a5e838a541dfe989,
  0x5715e2bd929cc04f918618651b3d425f8c19fcb121d964fc61d3d2b4955f050cf3fcc3ab9432fcd744d4f57d2c2c47f658d72cb4f579019ec8c565655c8ad565,
  0x32d
    ]) (by decide +kernel))
    (br 141
     (chk 8 3 1 1 4 15 (p512 [
  0x32469ea5e49b2e031d05f6094a6399a25cd327a66936a529aafb3ccb8e93d5f4a7ac50120267b2cafcb4a7a7ea791941534bf29a9cc74a6d3c55e9e5fac65f0d,
  0x9e7fa5f4f0f98ba47316696524b019c92345cff54b4c2e52b324d70af69a82f97fc4c9b8a1699954d867b465a45ccf658cf32cd15c8b4d553d262d319a7b932a,
  0x26978f98bb2c988d71aea1345310b9344caa0a7dfa4c465c8d594be0240480cbccf57cf7a789d4048094ebf33cf97fa8c989fe3a923809017c95741cf9203591,
  0x25ccf2fc7f8c2a111f679aeb92b29ba4624cff5f98f0119ef9028a0264bf4f9919
     ]) (by decide +kernel))
     (br 137
      (chk 7 3 2 1 4 12 (p512 [
  0x3a85a633c535189d24ca329caf47c4c5253eb1d363dcc718f4b18f4156be433da66495735e964f4b5ac49329e8228e8f0d0a99889b689155c84dab7572861b1d,
  0x455169591f29d36b922a539329c952a13449389d3460e9e94a3357267c5c95a0ea08a71fa4acfa3f54d8
      ]) (by decide +kernel))
      (br 142
       (chk 8 3 2 2 4 13 (p512 [
  0xecb13f699611acf3ad834cc745d54588c34bccf7b98e69a95961938129c535924ca94adcfc65a5d5e27266b4c48d3d808f758b2c69996af4dc345c9a23460b2d,
  0x89ae173014164627254ac49ea0a9912380a94349329d798cd25e409327f10152bdc3f50564a758626c80a0b2724e2630595d1c80a0ac319282cbd261155cbf59,
  0x975f9a234e7a1eebf1fe97b4c4f517619e6979aeb64dd3d20a4049d508f749b0c66a7e52952d34d9012b2bcac29eaaaf313a6790a2027e99d2657b0e57570d65,
  0x1e68b1a69b13750e0268bf5052024fc
       ]) (by decide +kernel))
       (br 134
        (chk 8 3 2 2 4 14 (p512 [
  0x3cc465a627fac60a9b115618c735ca58d6d330c619e749578b1162429fa34cde61b3469a033112327172cf658a93043c9724cc042949ba4ac5422e4a132e5b23,
  0xb145d5d2d79d2c455fe4bc8abfdae1264560e6391fa690eff2822c5fea7cbda629a28dff1f53c7bcb58651d2f25ed7658d39891f0c78094eff12d61d3c61a9aa,
  0x67a2b2f93883dae62cb122b49074b58f5a6c6a782b64f2f53ca7d7e0a4fd4d798cda08c37fd6ca792730d5f35ccb18283c165e4bca72c69a30e821fec3a381fc,
  0xc30d397a8e79d249785cde59e9ecb4988a158c50b4eaf6b052da50797a3e1e661cbdae51c80986
        ]) (by decide +kernel))
        (br 77
         (chk 8 4 3 2 5 14 (p512 [
  0xca6ecd2627c9827ba8e4a186808c7231972f1a69f12361cdc969a6ffa788acc4cd19b2f0f762d379899a97b2c43abe97a4a80b0cf311f69901618a936bfd2705,
  0x8c5c29c53a2aa9326b2588af10a65af27d2b25ad594be969fc7c669fea1809a245d2d1ee8093ac324621d624eb2c69a5a50996c798863982ff1ee8f94265cc4a,
  0x48de697c04f929d9a4b496b06f90eb231525c8aad95f34d98c1c55549699155ed861a280a8dae17e57bf45c91f55e027cb4c28e3ec34b5fe2e4cb2af3d29af99,
  0xa9e7fc05257c92f50523246659e697c04499968fbe44e93748e027ca8c7c91ac761c541e9658a9524049d618d3799152a4809f242b0caf32c21dfa80ae69e2c4,
  0x4d4ff26ab926a97a8c1fc9924d72989a29797d3f53d28f49182699e498a64658a769ae602172cd3fc48
         ]) (by decide +kernel))
         (br 149
          (chk 7 4 2 2 4 13 (p512 [
  0x5a1e0f47316969a27ea02ff0cb24af98aa0e7f92d334ad2b25c89fa849f988cd50e4b0567860c148395af920eff4e9972ba66dacaba6f5f2ae65a0f473fe02c3,
  0x160a585f280c9c455724b492c9c83262d332e0acf1276797e1b4cf2632d27eaf69849bdd01334af65849eb2c72fcd714950b4cb0a9eac9f2a19aecb197318a86,
  0x6390f053e53735c6
          ]) (by decide +kernel))
          (chk 9 3 2 2 4 16 (p512 [
  0x292726aaaa62cb34d258385110c9756a8461a2e7f9a31f80833d43272e493a02ac8af5cb4c8fa5a4198ec310166b2c34e0f3117241ccf658cb618cb56d3df34b,
  0x62b8a734f8288318e8b1065fb0c6b24683b4cafa5e61c5c962cd10ec710ed39392f57e9e20b2398b2c2fcd7aba924bc2bc9d3165a143f55d275491867fc5d7e8,
  0x41d3d5797e2fcde51ac46b9869d1315cb3e46cb0f348ca6cf5495ca626885ccb51f149c3983278b92d19e8bb2e0e197313fc2e49bbfde698b448f8d1939fead1,
  0x8b866c1507067d950183cc412269c1e8eafd3c61c55177c8cd524b93445260a64c044550166be65e5253d15d1b4d14b95e699463349935c259ae6f30cfd3fc04,
  0xf0749ccd20e29b0793bcd5f1fa202bf22a83a8287b5abec320268a5c7e8ad455395cb3e0a34d41294cf1866795abf28282a5c6497e688a32fc8397e8730e0331,
  0x251580a845ca2e2a4cd829fb2d698c359549123a4aaf010532b6c2f90a13790a3ccd3568a668c14285a65ac835f95aa192735d31adc5d468b09ac1d6957e0217,
  0x8e49d177bab4939054559e4dd261cd3a274935694161d234dd730716b142917e923334f780afd863f54915a98c14358ad406b70729a4e89d2931541d3f7e9175,
  0x9c93139509ae202b99e86f838fd15e8a92666c057ec314e97a4e4b60a4063e26b0183b4c345498289b92f2720aff6390741480a2ad7bd8b5ae47c8f980905285,
  0x9e9a2d72
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 145
    (br 99
     (chk 8 3 2 2 5 15 (p512 [
  0x92252a8d62534acc751b0af3d937054e8a535d0141480a0a7b6284c9626887b25d4b014dd0d8a898ac651d1caccbc51905a4a5367858ad132d74c498b15f2cb,
  0x318694f3fe2aa1a484149b694a45099246905c79d42b61a68a8e8eb3c8e9f2f7152989f29d9690723ad31fe85c6d5e9b142245323d91d49c93c345797f052368,
  0x8a336b634c8db3e1a4c5f21bcff858a352c989f286d6c8361cb48399a6b90d3e5fe414f998885c04a930c5497f051ff151861fe3fd52c3828cf46d633347f42d,
  0x5790d988a4ab4af28d8657cc36990d41d0120a8397e28d5f86893ab25369986af3dd2c5195f0b1221a74f58e923344c563b2a84d726e9f9aea7abe1a7cc6c679,
  0x82a1a8a9eea4a843de0eaf292d31862b4d1314c0be45398b0d579ec3fd27a4841dfe83
     ]) (by decide +kernel))
     (br 123
      (chk 7 3 2 2 4 13 (p512 [
  0xdb3a929b9018394d2930525aa693e538a6e0517070c983a032f11717ad8b1d25374051713a54c1d36c314d5f99e13ebf33d2fb1abf1b129618b3a8f3182a3b0b,
  0x29250c9e0e82d6d2d15b1ecbf33d2e279055488ea5cbf96917475429b13
      ]) (by decide +kernel))
      (br 96
       (chk 9 5 3 3 4 17 (p512 [
  0x9a0af55188512750992a73d88b9aea31ee5a42c68869c153f7a90aa74b4d7293279784d9068b101275169f09b69a9e0e22c4055b5091aa314e216a766c1d5ec3,
  0xae67c6d4229f0546d0d35c29bfc8b9358db142fe2e6ba765a11751de6bf49d5ea322a0b70d46cf9968cf35d4246c7b3fd5e4e451e1a80afd470b29243480d246,
  0x54972c596b4c5f9394053f53da6116cf09b53a6e4898a4fb4e1a1e69b25d3726ebf8d89749ccf8b9ae20a7ab3c1ed9a5262abf2922361a8b9ead314e45c975f9,
  0x15f4592a54e3cada4ea7a9c3189d35a363dafc3fa2a2647b2c93a54a6c4da2e4c94e45d155246a9ca7d423f5052845fbcd471329f21aa90cf5493e52a7458d2e,
  0xacdb183369250967aca5ca3a96334fdb19fe62bf13210267d3c9c9329b107a588327538f61e64da8f4b1e70d46d4a2651b2953e25435932a73144da7d5222d1b,
  0xf8d9498aa6c5094e27ca72987aa5c8d1532d20a7aa2a8da85363f515132b122aa741b3c4da961ed3752c12ed6b351b4d8f6f5c591b0fe4b95e3eb36b22149713,
  0x4548093a7c93727b632b33
       ]) (by decide +kernel))
       (br 84
        (chk 8 4 2 2 6 16 (p512 [
  0xb4f63786f62a5ccf4e8c310541d295c99a41c8d6190d41de645bd486a2e2b6a5c34f983a36a1538b115c9d30ccf12e629fe8699ead19e9b29c8699a3ca853ed3,
  0x354609f4895ec527427e0e8b94b5393ac350bf44b8a330d9e32d62284b12bd3632c257167fabc94a7ecf8293d7c8aa89956a724e5618ea5dea1d4ad26c951f22,
  0x154e87f20e29f02566caaf14ef561845a36b92545c922976789d33c4ba2e30d9e1ed3acb3ce5a26268964c94351b25c30d9f2d3d486abd3618a3160acb30c53a,
  0x32c7b29e62c30c367a160c3578af05d560a7a8cf2bcd79f8cf30cd749c9d3d4a794818729b0a5f0d8aa8464897294af12f650f2f56284b9fcb18a89f29a829ed,
  0x42d5e7aa6ca311a2684385897235154e86f58b2ccf0a78685919e53c360a4a91a55446a9dea
        ]) (by decide +kernel))
        (br 97
         (chk 8 4 3 2 4 12 (p512 [
  0x724efd33469be4d1ad9151fc93b1427a747cb3537658690af2729c58527adb4c5093264b34f622c938559ed6caca543d8ea4e92a53b3493b4cb0a9e7fc2e0eaf,
  0x68a1324854b4f952b349ca8e96a2e978838a37ac057e26d076787cbd4a14fb4c475177a8c91ea7c9929d1f33f66883be451ae4a58b6a169a9c5f8a6c05a67e92,
  0x5647ac043fa0a50ae48091aa5093ac6a13d602275815552d0fe2fcf6a695c40517075
         ]) (by decide +kernel))
         (br 81
          (chk 8 3 2 2 4 18 (p512 [
  0xd3f85c92a97628a111d6225c98a6e4b99b6326e2cf014552f4f0d34560aca9872555b34e2f274f8b1678698ce7ecdc69c9c93c5d5ecb0fa6593204b58c0542d7,
  0x2e49d5ed34c94b2bcad9ea45b4c7e99b1b22e6692e9b508a10f6565357ac045086f69a36a75c85f28479a2e96c6caf68afc5792e8099f0b17e202339fab919aa,
  0x7262ac45262e3f4ff18cce19c4726d1757917538489eca72c4ad2049b2552ea108b26d1b08ba4b4cfd58b3c7e95e0f6af699594a6363cc30a4e4bbd50d314939,
  0x26409bcba9d3709753d9d27c78b6b90ff359178d93729eb63347b4dabc5ccb4538ff0cb65525
          ]) (by decide +kernel))
          (br 133
           (chk 5 3 2 1 4 10 0x2e45b35c3dabcb29015f9aea112e51d3d2025ca1a82d55293f93a1bd62cb (by decide +kernel))
           (br 78
            (chk 7 3 2 2 4 12 (p512 [
  0xcbd5a62b4bf2449f15e8390650ac59acb080abcbf294cf6681ed9a5fabca52c45f91a67a85a62bc5091a6495e570cd579a27b33d961f264bcc8294e7ab4d5a9b,
  0x5f014b55a22d1b2bd7e255624bc8b8c2af2527aa5c12a614ba2f1b0af2fc8149e02ad1e66299ea750b4c45cd193a3a346fa508be943014747ea44a504fd9c8b4,
  0x509ae5fb348088b8ae6b14bb39ed5e02b9ed
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 18 (p512 [
  0xa5939b8d332d2e8bb362a474ff086ae452ccd1ad727c9bc9f7ab4d4e11a9741c45ac441e1a52c974c45b9689945d1550962d332cd1678b10de972844bb2dae9b,
  0x6f5ca7a2e67246d172724bc050d22f05aea52d322e4c91d41d0d5091b21b4725246f27071eb1765b3562564f33fc9b8a4c5d3753d7232e3ad30bf659a64365e4,
  0x4dc9766d8c82a522bc971166f27da61fdad2c59366d3c4bb5e2acb117669552b47f8cd3e932af12e27f0e2be72a1698cd3f44b19a5097256c1c40a5d964e4970,
  0x9f47f33a3fa2e4aa7caf8ad378ad9f55e4047c9b4fd4f9278bb4d8a678912b4458eca4bcccf19a5c8af7ea7c4166e9ec74336935928e9b9371163598b2769927,
  0xebf0997aa3a66ab4fe2823da144f2949524e1ed5e49d314fb4c45906154f6294838deaeae482ce483a64f54fb34d713e0f48ba0efd20e93c35a666a45620b22f,
  0x9a2c669623f893d6efe7b067d3d5f4e66e53a2f1b4fb4c8d88ed64fd33466a7d5e41c57a0abf50866abd4a28483b349915e14cd34a59a7eae426434eb2a13d8d,
  0x164a87b22ccd314cf7a867d6d4b94a5c838a798c31a647d4ba2f1b12735a3641d9e2d8a5d262ea75084ba2c4752e82b1457916c93e65a2ce938ffbd8a13d65e7,
  0x729d170d62ce568fa9918a9120e93d64f619b3587d314da3d47d316b2409ed2e53d6c839073fc57298c525c953594f4b5791733d5f1073d87b3ce96af0f68b9,
  0x14701dae51b2949545846d3f809ed7e2bdaecd048b160212f46cbf3599f4f041a5907809f32753822d4e67ae54a2e4ad315
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 160
     (br 99
      (chk 8 3 2 2 4 16 (p512 [
  0x62b70d8dcbc688f51eaf920b1f1a315498f50833d93695983053254e136609a6509ea83a9c97a0e7aa4e1a23b0d3449ca3af51594748ebd6d63d4d1afd6deec3,
  0x58869eaff46c2b61a7a9f2a77991f8ad7cc395fa196335d2dad91f0f52fdfeacd6d271f2455fe93a2da62c4f91028fb3482c9cd765849bfd635641aea949b2d3,
  0xa12d70d474f5539492b45091649c351f3d5a61d4d34d9054347aac44daa546ff066aa69218254bfe1a68c54aa824deb07455e6628a7314f57fbe42d30d7fa366,
  0x86a948e9ea868a68a16695b054750d17f1b5890d1ecc141c94bd4d753bcc54a92b2a725f9922b4
      ]) (by decide +kernel))
      (br 123
       (chk 7 3 2 2 5 12 (p512 [
  0x761907698a4b4ca32be2613e93b4cd795d1cb3a3e414f5475968d8c3adc5c82a2e4771a30ce62e47b519a60f58ea2ea510ac1ae8634b860d1d1722e734de4ebf,
  0x527f0d41c0fc1469e7a86a3a68b248eae23e6724359337182659056891d9e88fc14f90f68e9970d4dd7c6b907ac94d416c6938cb24ec935e872f1f2838f52b30,
  0xf
       ]) (by decide +kernel))
       (br 96
        (chk 7 3 1 1 3 13 (p512 [
  0xb9139cb4caf35d4ef50ff8693d6b90a7aac426cf52d2b17fac6ac99a3347f9ea86a852d698a5a2ec546c79a2e7fa9d464164e4b4f522e3f9629b13e8ba8e26bf,
  0x628c9a6d54649a73d1073fc9b256c918a93cdd4234e5afd14247cd353a7a30e0f0d32e8a95949d2d69c1449d631fe4fcbd476989592f66a4e4
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 23 (p512 [
  0xaac4d1828a744cff2531d252898d3538fecd226186af46cf32854ec93147f86a172ff44da6b186886c544561aa721a7f9131cd1b5383994b3449a2a53b4546bf,
  0xcd1332c8fa272d66b5c0e679bfe7a46868a2ac3938c5285594a5a64a59a44c69a9cd1314659e69fac5ea4547f29c475274552653b4c659274ad7b27ccb475a68,
  0x471f31710526cf58bb2c50893dad5b26da6c39b91d44cb89e71f3f46891d4f44ba7aa969b165aa30c5529428a92e26d2932cc5578509a289b14c3518869628ab,
  0x7e853bd5f21fe8e8a57aa2eb93f48b99649a2af91968faa67a2c4931f2c33cc9f84dbfd593d6924554b4fe3e47eb6d33f4a4b460a47cfd2d63e4f55c8b162bfd,
  0xb2b11789ab282a4f4921a52cc52860e66a7e4354a89861c4d077cbd46351db58c92e5e68bcf4aca7e8aa4e89c7da6a72c644d4e25ca74d862a5d1d44ca57a8cb,
  0xa52e25e0aad2b67ecf47ecac4561a829553f69acb3d562cd2b69587ca451d54850c34f96687f2bc869ea50b360a22f1b52c9b24e4761ab3a4cada843f56349ea,
  0xb97a8f59ea2aa4b14b193b4c509a63f489c35362e67a0cb30ca17aa3b0543493c4c4f52726da682c548da6e3e4f53fd8689949658cb93c7d2625f0d21b0547c4,
  0x62a3ec3ac883b1462972508c91869ec5516ffb18fd12e82d544d84dbfeae65c344bcf63a25e9726f1f21a4ad4a659223695ec50ffaea52f97a8f54151f4ac5c8,
  0x3253624c64986a10b12a5262c4c950e2c1fcaf5c98a2a49f2bf1705569a152ca95ac64bf468d1fa5e567a0b2cf52b7cb14b112b2b58aa15252d47d0d89841cad,
  0x554c522a95a7a83c9cf5041abec94158a3462a12b64a0a68a7e83b14a4c5552c30aaa93652b70d57915618379270d3e447d26c3
        ]) (by decide +kernel))
       )
      )
     )
     (br 150
      (br 92
       (chk 8 3 2 2 5 18 (p512 [
  0xb4b92b22669a1a829ea57a8d8a28e16c12260f5aa893989424a46186b4d9e6584d8f6899fe51c351d35c94a3a8290d49b2c82a1acf8590d3fc8da26cf4f63ecd,
  0x8aff1ef476984b8f9509a6f712eacac2c5978ad4754712e98b162e4351d46d1323a89c5e52a318b8288ed9d2e414f95793144d1d51c2c69895b4d1b5490a3992,
  0x8ea0b174b83e50e67c1d134351d1f289a1b2945c57841d177b56e7e659714765295c155212f2f5253129e4ae0e51e5ecfa5b4c7f8c362a8e23a7ca8ec37b852d,
  0x23a9590d50d1c86cbd264762e2631d23427e0e359ea3d536a161a26f707bb2e2e7fabc5689b2795e3e50d48a0a4150d20e4d916ff1227f8ff3e505aea3b2f1fa,
  0x47d0541c95d1c7ac5c498fe102c550b0d133064d8afafb05434f9
       ]) (by decide +kernel))
       (br 96
        (chk 8 3 2 2 5 13 (p512 [
  0xc960a9d0995f9466196567a5232f314960a7c965296c32bc14d36459869499f0d20ef963897c36370b1fa3f5134363685a0a0f541696994a4415ea86aa5a6c5,
  0x91497a94d4f4d328dfa12e69bd4f912a7e9a2a91ea679fa5fa860e1fea11eabf142c327a519f31b1f2d328f318b917192fd4a6261529512f58d4654bd45197e5,
  0x255050a57a9a29720aa1226668f552942bf105508f535c3da851b51889bd4a15f9d453d473fe1a829f21430541cfd3ad947ccf4a49a286a272
        ]) (by decide +kernel))
        (br 104
         (chk 7 2 1 1 3 10 (p512 [
  0x465986234cf26dfa1eec33d546142f52529898aa92b58e1ee51b0d5f0507abdcaf659e61296599e8dbd58e9727e0f6c533d5228d7e314af4b8316570563a171d,
  0x4bcf7252679eea144c8ba267b85362e79b0d5257bf
         ]) (by decide +kernel))
         (chk 9 5 3 3 4 19 (p512 [
  0x84639646293b499f90d9489299a595249764b4e0aad1426282627f1d497b2a5e94c2c1853a4c617054759a2b4a529e89a3aaf7b8a14c4123313fe170d44d8ebf,
  0x7d978c73de8e30d136a58194b261a494c953d1d186f52525a4a36199e2bccb7c96964b345a5ea30d0b31479a1661ca49d548f342d9213af342d2ec71fe66a3a1,
  0x5997a2e12f694fdfe3fd1789849b2c85b248388d33d4314325858ff3d54f324974eb1c85bdca7cf5f22849fa9e5e6fb2f013290cb8399f4727ea5866d3c62d2d,
  0xa5c8ba3685a95ee44cff18b9f9fe94c1497c35a62bcff122a3c3425bd58e186bfa92a934caf4f4b29fa579fe6991394c342d9ee6591f5a55e7ec1592c52524a5,
  0xb26dea6b869a0f2f51d2933d0b52e1aa920e858f5295366bbe586c714667a7a41c8ba95472859625f1f2163651cff958a3898a330c1eac342d2ba3902a1216c7,
  0x690794b2cd70ea1bc752530525e1a8e9f29919e829f22846992a509d6f251d0b3e5054aeca33c6f2653b2554848a950518198a3e41c928f32b509314d8f34ad4,
  0x2e9f9fe89a530d474f985847616cb0f9a3a0a8e885c1d6164b0deeaf28e85a0a29639c944dd5492c2df24a50b1c424da685a8c8721a7aa5c3590b5192ea110b2,
  0x4c3dccd284fd648e28e9ea19a69a54f5285f2a520a6b936648cd26cd7948973fc899fed3142fd1964d9a67ec142ce4d942d335dea9ebe47e8c266a0ac94e8529,
  0xa314694907325051fd3d4e99efd13e64ab665a26415ea324cb56cd7a79179e89f21a7a8d794a8536f714226a3a25279a5ef54151744d0e3e5054f9074dcf786b,
  0x4db3c934ac71254f913ef50f94a9ea659fc33d42
         ]) (by decide +kernel))
        )
       )
      )
      (br 155
       (br 139
        (chk 6 3 1 1 4 11 (p512 [
  0x4c946caeab67a821caf58c159acb196cf1462bccd65a2abd8a332e36bf20a20a839eaa12928fb2427e02bf66b0c8a8a489f4d8b6ff46d6357a624c5965c63ed3,
  0x3d4fd2e
        ]) (by decide +kernel))
        (chk 9 5 3 3 5 18 (p512 [
  0xf90d475ee8ab0c7fbcc5c99aac9e661cad7e2fc3cd367f1fe94abc595fe79d2c15e7ba74ad7aaa45949ca92a1292c57fa5698c547e96933dea7ba5665c75a747,
  0x46930b93d5525784e9fd9b070ce21dee57cac95b1c3359641c65bf5363058e51bce0a20e8eb0c41d96fd1071ae43a4d96b5a56f720a7bb1d921228515e66c1c7,
  0xb5b26d2e67d7da6f513f2d64fcf75b0fa9b69a565fabe3aff1f21f279b0ccb3f60e1e6f558d31868869867ab34fd7f89cb2d014ad153fe3a13a9b03d9ea7f549,
  0xccf9ebdc2fd9a24d9e618c333cfd7aa2a65b4d3e3dd0d0ff154fd5f1d0cd58eaa9f857b05862aa7943461b35152a4344853f4b2aedac2a49769a6c5f90131418,
  0x996938bf34d8b56c69bf5152570515f86bd482a7aa7b06137057ea2acb678a932cabb06b5c15012b6659ee86c9c8298f2b6188db3c61a568d931434fd65b3455,
  0xd47b9eaad618f7659559586098f053e50d0cd82a1a8ab0ccb508fd3357e49ca4c1d1569dad9e4348ab4c576b2a794f86a2ac3afca4698b9264d4ac4f586a7295,
  0xcb2b7a98132c65c355793a2a32c698cd60466d55436515a5f92e519961832730c95ce4cb63c14fd1a663c35e655441d39aca4e31f5963c14fd434ab8c7838853,
  0x5cbf596cf2c608ba1a7ef7454cd1437ba2a9cd6cf35ec63957b1cad8626266a56adb0cab9facf658668f59cb26c33f69f5f27e639824fcc1334cb378cd405392,
  0x4058e7e883a757ef309d28d1f3d5822cabc8ea7ea2d7231d5a4ad7e146a131d1f0c7568305223dd9539668f7ae963306576b0ad63883a6d9a31e5783618ad20c,
  0xcd55d3f1ee9b30449b1c66996bf1016698e6488397ecd48a56aea1c5189b4e89d658ad32ca3
        ]) (by decide +kernel))
       )
       (br 165
        (br 133
         (chk 6 2 1 1 4 11 (p512 [
  0x22a638aac1d4fb28abb0d4757a93594c415d5e50850a9d17619053350121b130f9aba2683abc85132ff4c58ec929e11320eaf66d9549165525fe98b1e1abf
         ]) (by decide +kernel))
         (br 95
          (chk 8 5 2 2 4 18 (p512 [
  0xf1151ea93e1e029d0f332d2780abd9a27cf36097b32da7170d632c659173f50d43bd4bc83fb08a3abab62dbfde665d470cd8398ecb50ed628452992cd34d872f,
  0xb94c46b86a0ef34ac8b0f5596aa9893ed3226436aa98a8c868cd34d3189a56c3a394f3d4a7a2a8093eb90e7699abfc66873938fd958cd3f59e79ca433f0e1fcc,
  0x1310af66dea989311a64555ecd3068f07060a7aaf869fa1a661c0442bf6ae31c264
          ]) (by decide +kernel))
          (br 99
           (chk 8 4 3 2 5 16 (p512 [
  0x4bd51522b1f11f8095582ce47ac347fd3c4cabc83a568fa9e7ccc5a6594c795ef94347fa1ac989a6c6990713a58bd458cc4438f64bc9c5796762d8f93b4de6cb,
  0xfe83abc979871f868c31870d89b24928abb0e18347564d14a6ca9c957596bef382a26594be95e8fa275741da72b2025650d01f60ab655ebea6bfd2b82841d825,
  0x753d5e59452abcf518a3daa61a1072a4ad7acbcaf20a7aa0329a486314ac30f54360a7b8fb4c29ad114c6534c4b91f3dab60a15eff15e7b8388b404b1045bcd,
  0xaca4e53662c1106cbace83abc46a9a2ab1f4bdea25effa788356cf50f67ca2d5ac329e41eca80892b0489aa456a0289d3c7f96b898f656a03397a915294929ed,
  0xa320e688419438b14d5a8b127929fe9ca743450759f16
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x1dfe939ac9b0a4d956b7fbf4f910e4e8876290d5c8ff618c5434a79ff7921ac320e62aa516173074dbd44fab27a8b143a9ecb18619518f0e977f996acc7e5ed3,
  0x7ca4ad282c5d962bcafa4f29054ab6ca101abbfd2757d34cb20a79abe9f86862d3d7fa2f4d56482a2f5f1574ba4e5c54d262ff57e0a5349b8ba8ccb8f88341c4,
  0x5e2f2a797d2aeff59ebf0527215b6583a03352be93a5679a03292d662e0e4d672b2d1dea44ca7d656524ebda9f29a492724e405054e8873f86b1fd2e49d3ef35,
  0xbf4a7898ff839133e5253fd0726b7d2b6ca1e462a4a50a7449e2f0129f051feb2856d556753e0a29ec5899ec7c883bccc31ad5fabcac405057f8f94fa6c92c55,
  0x5820a749c4bac8f54adfecd57b0c6894230ccb56450be507c384da568fb0d1360886bcc4ea4e4f460a9f0544cf91e70d578a54293d2b4af8fb0d9ac909f13e4e,
  0x749e2e2c58b314939e49d7eb2c53a2e93895936a97e87fa2c8b94ea3202678a71441cd427aaa4f94eb370ecc88b28c9b2aa92a1b652aa4da571f19a8514e8bbd,
  0x16222d7256b34fd306564acd1c98cac4bb1694ad6a3c9de62754f9788
           ]) (by decide +kernel))
          )
         )
        )
        (br 95
         (br 133
          (chk 7 4 2 2 5 14 (p512 [
  0x6a3a2854d32e62b90c5a6c53cfc97b2a86c9668565554caca64cc4346cb3f0cb4cacb4d14749638cf1875d2745cace4ad96cd4569e334214decdafa64a858305,
  0x26af22cc29e92e2d33f33d736532c50992868911ed970123a1ee622bcff16360592429221d2351386b1c8e8cfae9314b8d11929d2bf1632d2916532c67d8eaa8,
  0x1
          ]) (by decide +kernel))
          (br 139
           (chk 7 3 2 1 5 14 (p512 [
  0x692e83a853ebd92733d96143abafe51c753d3fd13afbf428d2e678a49730133d9a3cc4d9139aa7d7b60bd419b312749733d9615b83d3483b258619ecb30d4705,
  0xf70f7699a3afd5c27da7491315ad2769b2ca49570cb5eed6adae210d7bb1d36aa325694a4aad1ebe325499eb3426d5b7988b33d86334a
           ]) (by decide +kernel))
           (br 151
            (chk 7 4 2 2 4 13 (p512 [
  0xcac5a62af7922a689630534d8ecb28625d96bd95b9fd7ca78cd31c43066a5c9f80849a457231d82a319a7ab2eaa3d45c982436beb4a5ca789157d727fb35a71b,
  0x2a6c41d0d49eaa43569455425a5492b727475622d2aad6d0d20b7b0f3669268aa6c8ea2a869ad72d320a28563116c96688ad6c9b69b0c94922b19555c820a4cb,
  0x1470519aad897454fd8
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 18 (p512 [
  0x2a0dfe28486a9452602cd142a4b06624350741440656ad9164c486a0aaf9395b3fb3443505afbdd8623a86abcf71fa42a6e2618682d7c358fe57deeaf3cd96c9,
  0xd1aabce6a41c3360ef313a48b0ccf21a8aa0a8384065759475e64158667da44b9a6416568dd7e52cb29292861496027e8abc06c60af53a1b4d51c51dfa9b21a4,
  0x28cc72bd273349fa39869912b3dd07498d32bde66199eb917263943666575f82867a4cf32aa4f9e66191527cf333d6268a647b8cd4c93e7998667ae63a404d30,
  0x489554f482a8cafbdda249c488f30722a3c922a11e6f5226454a7699ee3de0a5acff93a8d72c314d19a63a1b5583825d9a7b9a2a10f5588d1262b134d24a18d3,
  0x44549749e020c46310a9b4154eb97fa8c82ade57e2a3f505938ff4752921a8ad7c252a4dec9f669fa8e93686d544c59a3da2b055093157c66a92579fb5529305,
  0x36579ed22b914f53a7ec169c1468a0a23a3dccf27da76b5ee8e21a9fda4fd16357c86bdd55e646c4f89748942d3236cd1ea21b4d4d56519a9398aaf3d6aa82b0,
  0xac589ecc125683252a49cd0d638a73ccff27cad20e9f8a7d1d4e4f95a9128e949fea49273fd4957ac4838f310d2e3f89b4ad5e2bca71ac9b7a84d92e35bd4af1,
  0x9f4750153cada363ceb246d4f5cd7c5c9ef699a96753d6529a79c343dd4f80a2a3ce1b690cfb5a375f94b4c67a02204f56083fd26b92aafd14ec157860b34fe4,
  0x405821827e93eafa036b22aafdee8e22b4720e8a91c7fa9a8ad94a6a7cb5a630d7990d1554cbfc66a4f47127436aeb10a74ba4ea79ee25d277aae63a5e559236,
  0x3044f3344368f2921a4b9572aecd25221af6c18d85269b1b958275014db060e14d86c6c304f75b4ad8ef309957c50ae602
            ]) (by decide +kernel))
           )
          )
         )
         (br 175
          (chk 9 4 3 2 6 20 (p512 [
  0x38d91f2724e4aae56ca554a157979272f5336c1a9ab1d951f2b74f61c151b12e2a4c112e932be0a8da2a8fb4e565349b3cc9ca3aa7cbc829e61f2f597b4d96c7,
  0x6f3db0c9b47c8fb241eef59f90d2631fa683abde9e45b4ca693f7a90da789c9a2a7c14d398d96b63444fdfe86a5e4050d5687d33c93435014d87fbd4f94069ed,
  0xa625d0133e363f43cd5e4da5c618b121da68d8b14159b3135c66a8ef58bb2c55cf79cace9f8f914ad126d0d6493f55c2ab579ca1aa68f5bfbfda655de64fc538,
  0x21cb14e95e25caf26258a3a57b4494d3dfa09d798d69751d9a2af0112ea92b686abcada3e4b8f925e0a86bf5922bc4d9058fa5c1f30595d1d0d1264f90ea7cbd,
  0xd0d32e3f6565688fe1f0aadd344759bcb867a9f0aadcfc3fca712f65c395f4f15f1769c6c4595e95886aae8b6190d45d36d7056a3acf3988ea9e652ff57518cf,
  0x622c6f0a75790e8fb35921e70544caea5347053c15134f8f52be735712661a5229de7650a7a6c7c55c574753697698335ead319968c29d9b795fe0b5767cac3f,
  0x9ec364dec19e97bd5ee4995e3dd13b394d8f8a783d9366f61bdccd3fca1c7c9f9eea6a9f6582857acf652cf1f11f6193f4f6cecbb4d9215ec98bd6c3054e7e91,
  0x5553d8644cf724caaa7aa38f75755551eca44d5e19e57d1d177f94f5ff1e9b2c25686b49a7a8b27b1f6996111f2852e53bcc9323f2f29a899268b5ac25313b2a,
  0x22680bd4f313eaf25e932b8c35fd0d7f88314cc093eaf19b4b9ee27e2757186933d8ad24d16d30afab88b15eabbdc9eb34f64d8284934f6ab5769b24989ea8f9,
  0x11f2ae33466ab47bb44f6334f74d83bb3b0c2799a4b913ab95e
          ]) (by decide +kernel))
          (br 130
           (br 77
            (chk 9 5 3 3 5 20 (p512 [
  0xf3d480a3eb91e6c9568d33d5624c4f513a97a3ed36088b2048519a3eb2ca785863578d33dc732bc67b2e2e474979578fb4d2b29caf7f88fb3c429970b3fd8e97,
  0xfea9b596b4af5e6583e68e9315260a3ecf05da3a7ea78af404cfb5ab6ff20eab861aa6b665cbc549831569a16c704ad1668872f34759e4bcd61e697b4d4e474c,
  0x9bf0e41a843367ef561880b34a91529d6985ae62b18b9324867c999acd363ec119a334839ae8e2e5fe8b9174f90742c3d51d79a168bac4f708d79a7596af11f1,
  0xac4c91a6b93f8834f8cf28cc366c830de41ccb6990b51e2d0e30c61a14932d697c7d4e34ccb30c659cc6189f47da78b8bb34b394e83883aaea1859312e41467b,
  0x515331c58e6f73f59e46a74699fa2a48566c7ab4d1512a68942fd618d33f467c74f51a6ad30d963d47b21c3794e8b8a70ed0ec30fecb5ca8c429425fc20d9650,
  0xd2787b4acf341c16d4e3b162ff2d25cbd4cb54848b3d01324b13e48eb2c7cbd6ba2cf4923a2e662cb8a867d652f15721d3453cfe3ed31866988faa4b1162524f,
  0xcb30c1bca1c39068b19697926398cb41bdc245312c59e2c4c93d94d3e45c94ef
            ]) (by decide +kernel))
            (br 86
             (chk 8 4 2 2 6 14 (p512 [
  0xa15e13b012c4a73e95b50bcd8e29a8eb1dfe2d645b4c34c8347d3a6794ec761cac1bc836194d5e63a41cf90b641b0ccf66a2a32d8e0cd379e64ab2c66b1d2f0b,
  0xa941c832e88749a759622c3f93a2765ecb3fc4fc3ad35e6c7197171e6cf4bb3425d9e3d493bccaf1eaa7a2a57d1c8a99e9f69869926af25ca712ecf0cf54a7d9,
  0x5b34d161497aa3af36596b47c8eb2c3aa2d2ec707a498fe41d9b20ed6ad907455a614683638a1a4f6b56c8395e1bb4cf610745cde2e927870fed314269abc838,
  0x22e7e40432cfb4959d1f8a8530c997a2ecb1723e8ba62a2d1f4b8cf1fe79a5c79a8c9f107979fe25eb59bdea8b1e63cd72cbadb4c34caf418a61beb619b61a0d,
  0xa92c44a552b90977ac74af272938549bd96cd91f41b0c469ee32c458f6a98399e
             ]) (by decide +kernel))
             (br 99
              (chk 8 4 3 2 6 14 (p512 [
  0x6a4d520993ea1ad357b2c45986476570b075588931fe7bad894a3ab112a50aa6562a4a722c53dad2b1526792b1f48b539fe932571f6989341e1627462bd59697,
  0x4e9347da75b046a4d5212aababcabe6ca7418a3a4c4595e9529e57a9da621cd3126929ea24c49a0ccf509a2a916baba9e12667dada63da9d872b126799a61a66,
  0x15ef51269510627ef529d2a68b0c609626195e0ec83cb8d3b38d31a6a72bcc3838c368a2c12a3ea8ca7a4ea70d61867b4a8fa4594f30d
              ]) (by decide +kernel))
              (chk 9 3 2 2 6 19 (p512 [
  0x2a846698797a2ef561866cfd5d53c9fa732f08b53d1c9ca7f0d698c334c61b44958f556d2b619474316b2ab2baccfe3e3cd1f096b49a223f592d6f5d7a0d5ec1,
  0xa453d2b3fd26b1196958cb54a7c3cd72a7a8c43a4ea7a5645835b4f2f3cd264ae3ea7adb4c13e1bc9750906cd3f5e64c5550a727e0e6888395895cc50d20c5bb,
  0xf3122554c547c338d27aa3ea75c962cf0933d4afa3a7c29aa4a9cb9ab98d27ef52bed6c39583152e29f2741d2b1ac6794d7fa5eb92ae7aa54f34992b8f8f365a,
  0x67faa4a7b5bd516065474cd58a4c971e6a90b11f50d83abcc6a5e7a9e69f45d9641c33562af32cc5aaa8f88eabc94a5d6232d3a15ecb10eb95487c88745ae54e,
  0x60d2af41a85861164f952af0d68725622e83a2cc337e1c6056b2028bb195e97142175061752e9d65b345792a5c84baa4af7a82e527c5c1c30c9727d5253825f1,
  0x7eaa20d62cb57820d5257c1c4195f2b17d418af4bb2c32e62f34e85c95e4bb2c65b0c679874f51bf43d427d1695ae4a941de63d4858b7874ac104f5548b695b3,
  0x564750b51ae4af1a31765a5c53d2b2d695a0c45ab65b61893a0e8b9ef87658658cb4ac799bca7459ef87039b3cf745d4f6594e975c88d16ca49a23f87f526fa4,
  0x474f51eac333c579693458667df43d54610ea96193e30ccb679073d54e30cb92bcb195ed142d2b2de1c0b6855ad1761e6c2
              ]) (by decide +kernel))
             )
            )
           )
           (br 105
            (chk 9 5 3 3 5 17 (p512 [
  0x258629a79d94569872929a94b15922b4cb196a112650a2a7fa6d722ca62a2d1b14f3deca9b60c365e236af32c4c62a32d61a68abd55679e8285ff4da4c062f69,
  0x4980a3a68cd193654c1deb7b1ee4560e058ec29b66a63077993ecb29a5852965a922af132c3157c913475eb2ba3866c1c6598aa794f41cad939fe6694f2ca62d,
  0xc1d135796741d861ff1341cc35c8cd60bd66a4345561a7c9e680d5c8692744eae95d356715b58567435e667cfd4f9488ea0ef511d7a9f355089bd5ff4923b311,
  0x1eacf8e92b58d5949c285f2436aea4b3c2655e49cb65853d1830d54bfc5554fb2aae20f574560231d3f49d1d3ce1ac3a68aaa9b076149caaf61226abcf4cb09e,
  0x4c123665cbc6487e60bce9a53cada9ab94fc50b263a25f4960cf32af3925e899e74d127a4a9e578f553ecac394c340b97fc0443501aba7e4fd0db8ab2f31fe99,
  0xfae4a97a947c0864d5c62bd4a94fc749a82749749e02499795895af302b526a97acbcfd83a3a8d898a4e5cc04fd8bb2cad99e3067246e7e32493d254fb28b932,
  0x3f57a9e5ae368fb348fce69a0ff7aa0f5b5ae6a2f6f346e525268f010fda4ac2569f2524f93f5462f6ff44c9f46d5e8fc5ca79610a766abb4f7e8ff49c89ab69,
  0x67b3494a5e970af66e060e142b924cae9069eab6c57fbe47c8f34bd6244d9e29d268f94d5ac98d5d9753c5894f074b8a7d1ca7a6b1bae9573fe72fd18127d4f1,
  0x15714262b049392f549ff070b99ac4c53e0e2b573292d63368eaca5251c9f57867a34a39f5424f557186
            ]) (by decide +kernel))
            (chk 7 3 2 1 4 12 (p512 [
  0x7b0cad20e809e6c5a0c9aa5df2c709b4f60245df23fe1a435073e58e3e5272bc41c5c80c7cc391f80c35860b66393ac389b048ba3aada0e7c8f345c8bc7552cb,
  0xc5f28e885a9ca126e02c307c92eaf7987ca2c869fc9e8809a47f41ab6af05b57916cd61bf4458b1499074184d916a147d2e21af3106a7b0c86d251f1e6af808a,
  0x55d5f01434ff13d7ca6286c2d1310b57a3e498579173d4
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
private theorem b_sub_6 : ClosedState 218 (0x2000000000000000210000000800400000000000000000000000000, 0x20011000017ff000080000000000000000000000) :=
  (br 150
   (chk 9 5 3 3 5 19 (p512 [
  0xd1fa246cd35c799aecf86d2420ac38aa36d11fa86a1eaa95e2931568ac2b912e6787dc351b6b9a2c5a7846da30750cfd1934915ec55568a35d0f32464c1626c1,
  0xe8639ee8bc4d0b1a3051eab0b32fd29ea1cfe3ac915b42d9aabace9792f51cc943d1b7e9a210785cdd61554fb52515ac84db1e9baf2389b14490756cd73ed9f0,
  0xe855e41d5b48d8ea125e5250db8b4e0a11aac9ee50e8aa79aeaf0acd6ccb578f72bda6c31355154f5093648c9357ae43dd0565936093286c2f526d4553d86a97,
  0xc7bb347b98aa969bd44d90fada17130f72bcc569d3e1a31c879e6af15eb90cdb6a1b710f748d0f5795920f2343d1354b4456d7e4d97233552658c54e90732c25,
  0xc8bb2c1d57f66e168b84a95ac3898bcc2d4b50aa5ee18ea1aaa66c2d138d8c546c97c4da61124da44afa96a998354ec25ee825a50727ec1a0f6119661d05ee2b,
  0x8a1564f743d524dcc344d5ac718e79c8c819ee87a8e31646af82b44a1a7e66a26a6a0e9194b44d8a12e91a7f0b44d5218615ac32fd8e4b94354d5f0b22e85d2,
  0x17475ee4758af51477aa8b23a0ae45f96150d2315e41afe1642e3a2470b7ba2e898973de3643c7bb0cb92962bd8f453d5f243c61996ac90f7baa449887234855,
  0x4f15aa7c35153e5ae51d5944c7ec3cd72468a93744e1e6ba845495a35dfa8ad84a29493f6b234e6a43cf94750543542476c371618a4d1c15aa589c34f923a699,
  0x45543a3945878bf43e2634d23454a2c3d135090b50ccad25472868ebf4f95550d11da198aa4aaa555f22fe1aa1b888f26b5534c549a681c748bbf515b088bd85,
  0x8392b551e656da6a3a82f535d4f066afccf7a8cf45d37
   ]) (by decide +kernel))
   (br 126
    (br 145
     (chk 8 4 2 1 5 17 (p512 [
  0x22f880993275b46495259eb22bccd32596bdc1ec22bccd2a72729aa0c1d0d0bf83a1ac0acac94e6b60cb3260ef5594c1a788d5050543c28ca92f93acb3d662c3,
  0x1aaf20b274dc4055f4f7984bb4ca9378974dd462b61ecbf58a6ef551459d734f1074368e80cc43da7536cb16265a0653cfb3cd0312251b2e8e1e6b99cb3ccba8,
  0x61115b0b069e28cf32c4699f620f012c4debd98afc1725e962cd5084ba2ca1578b14a88f2bc2ba0e33a2c972554a097458cf2753c58abd5249cf52bd3a2c4bf2,
  0x45d7a3cd3145d429b26e8387ac052e5954f4f1eaa794f7991b53a2eaf0fa22d4b1074da976116745e035b1a656de73711b80a8dea28efb93a8a664f5172649eb,
  0xbd236868a3a726f
     ]) (by decide +kernel))
     (br 100
      (chk 8 3 2 1 4 18 (p512 [
  0xa505619f9278387b41d621229b9631741d1b7a8c520e87b0c97b5c8db05423d4af2c252eb683b2c296f7336c28394b93b0c2c4c37a9f69b0afd85867dd3e1aa9,
  0xda5e30e2f072c2698cb24e9babcd321ea78083db0cc526eaf5089749caf40d629d11b45d27a4869a9cc32fd1635c8694245b0d1b57830e4f0d81b045792e5869,
  0x6695f0f2831b798afa9445d7eaf34d8626cc329e8da3ad397d6c7b9a6c5a6ea79f64dd2b21b6587a0a30e3a4749b34d053ee5e282f33ee373f1a619695c3d868,
  0x30dee5f8f35cc04a117e61a9e46e925266acd29226a9ba1a36ae4c3808a4b0e8211e50b355ed31e6498a79b535435a666ac457c753c8c3475176999b61057c5c,
  0x314f7434
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 17 (p512 [
  0xe98287cc44550f98a7e8391d2550f15eabb4c9bb2de640c53d52539631d41d9e6065e32d653dcb29ee50f429326260d6586b9b6851a44d32f665e0448be69305,
  0xb62bca983b2c69cbd63410a39834f5c986ac8589577989361dd4548f357cc38794f45465b0ccf5ed14476ae30cbaaa5965d58359988cb2254f30c65865a6e9b8,
  0x959074ad1b98d15f246d0f21e51d57315e73116179a06989872715e98d158224eaf22e3cd17abaca28c9945d534355ed321a3cd27a69ea4350f152f328e6245e,
  0xb1e49d26bf1373d4995fa948199689518799eabf35cbd21ec30614e5274d2944bd273f41d4e5153f17a2f4c34ca4c43d2230d42a5578d312b619e70f46c61c9c,
  0x457b2cc1b4e2e22f611f2609074e4d78aa2e8d67cdc9b88ed1d176992e0734724c9713fa389525c97cfd220f69579b357e0c2488dabf528b09ead332c61a5ea3,
  0x7a4f0d7d8f330c79d3c43531799312e586bf87d2c2e5f641d1565a1e578b15f84395f0f2927cc55a6262d31a658c750343c43da6cb07b32e1e8ea56bf7985fbd,
  0xbebefb2c295b0e6096228cad97258b2c5cb0e2e28c61a2cf73061a5150d81851de6afcac53e5f0d404ae895ae4c3a4c5da64c450ac4c11523047d46b3c1aef3a,
  0x8ab5c5f8a1434c7d9d7260835d0e46ae4c1b2bcc86a3a404b13053f5fcbc244bd40d722453143481b051acfc388735c33ade87b2d03048a628d5c982cf2ca81c,
  0x45cc3bacac95a8e262c322d1bc09e649ca2cae0629e62a84f3b28c32b698d354726279d3ca7ab651e6256e1a8d0d78b92b61d7d970f29e2a56579aa6524a4afc,
  0x16b32c67c6d1722e
      ]) (by decide +kernel))
     )
    )
    (br 105
     (br 87
      (chk 7 3 1 1 4 13 (p512 [
  0xa6390153ca755d0f79c6c336568391b80a3a86a2717031618f30ed1314580a8e6ba58b39a5455644e9621427b25d32f321c80c5d962b2571238092386b0eb727,
  0x5854128ccd143132923156256c14ad93656a7289c34419f28691e43463c8c5893a3354531e46cb5ac9cb0cf63e6570f28
      ]) (by decide +kernel))
      (br 147
       (chk 8 4 2 2 4 14 (p512 [
  0xc2859a12f01314bf5c96220282ae43f14ab1798f51315ca928f0cd454f6bfa38b0a829321ab197a2e2730d12e8694a8ac5d0e414829eb4521c569ea82ce592cb,
  0x16556d6bdb287c8b3dd61a8ac8e9265d4d4deae4351d2dea2a73237a886da54b2d63d6ce5556945a978597d6cb0a9253d0543d1d7993951505272933cd1d97be,
  0x1751c6495b0d10dabc054221b2344c89d15ea2268ba1a912468bc047aa02b8a8ea319e2470d454d60fd8f899ed7b4b19e918de48e9aa2a96454cf19e7ca844d7,
  0x4550f0d689a5ea11072b6aa506ce4366f570cf86a26f51e66794c202abb0d262fc4895a47b3d57898a67b21a79ac289a2a20b132030dab9
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 17 (p512 [
  0xe196a4949aad154f6695f8989cc4e5e25c50a4ac129ea2ae51d0a38b850a6d4f4b864c5d0e55d4ecd8090730e839bc53d8e53aaef34bd137a94f335134e62b1b,
  0x5f49a46518cdb297f4f45d9f65c3c42a264b85ee0264c1c67c4c5ec945c95b0d668ad11d4359ea6a46b9406720bd66c8d1d4e8ad12339272b094238ae552f521,
  0x7ccad1d5e94923b311413352697a46b1147a7a5666be50d65c5444d86adb1e21df68ba56434cd126324c11268bb58c918a98abef995b0c53e1a5ec8eca48c3e5,
  0x19ab1504aea160a1425050520ac1989f24bd861622d946931f2a15cbcc5c52625d377ccac7cce6ca30266a8a5154f418c58295b4729691a2eb2a0b390a153d13,
  0x1965060a5e88f4149bdac67a2f2b14749a2ea6b2c33e1a809014ba9abd668974168a22e3d99f0d9cc745054b14b48cb950d3c9379a2644cf351ccd0cd79d3df2,
  0x986c4c14b92a62a4d1e260a750b2539868a7c36023349897b0d2160ac31f2525674d851536bd82c8c51a624ae9a9a8869f34b48e92524c590f316590d5157b17,
  0x25ecd12f4da9633d7298c34a3ad2af93
       ]) (by decide +kernel))
      )
     )
     (br 125
      (chk 8 3 1 1 4 14 (p512 [
  0x3455961ee930a17992740e46c70f758b2c5057263ab45e9923258e9b19260891af4a163a9c449134c6c2a795d2e63a7995acf8686baf441646658a352b1df2a9,
  0xcd0b29513a49058188abcc936b90b1728294d9ca1af7658f743d031ef0545451e1a82a06c15fa8c10ab94989cae5ee60939305365548ea2725292f3638f742d2,
  0xae5047cd1d2b202f72028ac6c98a267ba4e52df2808a2c05158da86924051349d2f81858c5463c4d0f16d91ab22c4a198a8a31e269b5eb0489893c8d7a799273,
  0xcf12744d1649d137c91d828f91f30b48d05a28d72ca89c2c658d791a16b11aea79c853c4ca5679652f5031137cc5481ce536c707ba1ea5869053dd1b5c8bf939,
  0x4e50520abf35c
      ]) (by decide +kernel))
      (br 100
       (chk 9 4 2 2 6 22 (p512 [
  0x1a0f5917e85c6d362251322644e065d6cb0f0a72be9653c893dbdc116a140d87271e689a6e1a2bd272ae53d577ba1e42f02c31168995992aab031624ea6e0ac1,
  0xd456b1cf72bc42cf743d52cb868b182887b351bad8282f761c4ca09430da6858c14f720682c964739123578aaa8b1b40c93cd5e622ef740c57c2c40d5f0f6186,
  0xea4fcd3ad697bdc98ab6335e70f21eadc4c6399a5393b2382863c0d1324e8192740d869192365c1552206af3dc50d415553f81b3480a7eadc163b4511d336165,
  0xb05adb0e4e555411e642eaaafbd52544d1d8db3418f03878c38b8af3de362168dab49b25685c0caad259a40d1321644e0693a3626d724c53f48e9250d499ab35,
  0xa30cc08752a25f5d495435855586c7436ae291963058191342cf3202868899ed2679c0cada9630c53942932b60b658790f22cd7117032fc52a0a5ae8615f0d2e,
  0x1a16b5c34aaabea0883c8d4b5071642c80a82c324683afc41ec280a836db492310b26d5a54b0c91a0ebf31d4dc0bd4405369593f48e175929a3da0f13186a0aa,
  0x58c3a795a5090b25e0a91bdd1b18e2fcaf9b92f44cb29434bc669bd2cb694b86abb0b0a17aa036b14b48d433529aabc74a5ad62e26f859318e90797a47056189,
  0x105604525868
       ]) (by decide +kernel))
       (br 145
        (chk 9 4 2 2 4 17 (p512 [
  0x8d7a08f5e9ed628a9529d66883d148690facb5c3e68a6ba6d311051f30f3d8ae808df4f20a4b91a5f8b3c15e7276394f0972fe0258a2a7c94653d8e6f33e36cb,
  0xa292c150d5485cc5482a1eb114252c04535426183d9872741cfe4057e2252e8b10d29287a4e86a860243d0514241a1e7b42d622a47b13c95a0abc3d92249e922,
  0xb6122524bd50c1c93a8c82b45152e57ec31ae54d3f53e9242d7a19abd35e4a28d0b3dc14679c059abf7aa2a3dccd4c54f7cc6c858b13460a86925809074e4589,
  0xa9ec12ce85c1c5e537c098339829011396b99b0331d1517f28dee66a021ef013e60e8ba2a40e1aa115a809553d50151672baa0e8ac1536235052968691a82c56,
  0xd4523692335ea43c66a0e63dbc306929fd9c66a1f4f858f91e5153d43e61e142cd869ec40d8263844b04c73c94d3e4f566a3c81a2a3350350a8e963dc7bb3468,
  0xe64f0515585ab70d518d71e70531c6ba96f74db3c22c2e58f33cbe57c2d468386b455e6456b628e82c543d54579828e02cd37c0d36bf1f249ca3c050d579273d,
  0xdbcc2f4cdb3a9f0b29e7cd6c5243b93815e9eaf21e4b8af41a2e96818a38de81d2c5351945101669ae98c2d3619aafadb1c3d5154350342d16206b10b17aa9e4,
  0x10d15e21b1540d461f3154
        ]) (by decide +kernel))
        (br 155
         (chk 9 4 2 2 4 15 (p512 [
  0xbc0c61c9de6c115e20f57525ee7994959cf78195b938b4c2ca6a0f0f3cd272b3035c92728eb910331d0749c162a1e70f45482c0d27608f721681a2eb949deabf,
  0x2b275b48aa9281d1c202f740d1535a947ba4f592b222d4aa39071f3654190195c3c8aa4e2065ece481d76b3056190f8b9272630d2b220d86a3c159e31c415866,
  0x341ccd53c57a063b17a7c8a7be6ca831f281cad8642ca7876c335c61c5d4629ecd40d2719a81b0de62730535c8690d6bb0c859867cabc9d65c3c4d90143dae2,
  0xb347cce58e51ca79f35d1727cce59620e7cb347cce58615ecb30c61a622d72b4e50732d26a3b1e2a4749c8f966a2a63b0cf3938cd45607050639f28aa0a93859,
  0xc3d669a9f94a30e1a5660e8ac0c2e6168190d2e5ea809694c58643432e1a5cb3d03404f99c94f41c86a62f93d4d154bdc27266c351531d86819e727272ac84d,
  0x1312e4f9
         ]) (by decide +kernel))
         (br 160
          (chk 8 3 1 1 3 16 (p512 [
  0x393f66dac66a5e86a2aa581905474f545ca38a5535868da06137475cb35eebf20e958a3b0cd741e1a49d0344c4ae1e86b0e0a455131bc3de268795e81c357ec1,
  0x358f605478b8c718621cc36395e4c59b6b19a83a1b4779c3c79887a27473ce2a8d89397b473cc8aa629fc34f528e979864c64e5ade701668c72bc66cad8f22c6,
  0x879fc0c989554c4f566a07271867aa7218698a4e3af708b32d8e594669ee868d140506c590d3e4c762c8345dac9ca634b10d7baaa2259acb10181aca7ccad863,
  0x5696552da31341c57a26b118697b348e9435262a618
          ]) (by decide +kernel))
          (br 175
           (chk 7 3 1 1 4 13 (p512 [
  0x5986f718e66c5440e268ed1481b060a18ecd516aabf1964348929ebdd9460a0a4c4b930702346cb132ca7c9af2b0a5579396bb2d861867ba1acb8bc3c80a1f1b,
  0x65822d71d7ba062072b3dc40d2b45552b940526c30a78a86087b3050e95c0ccd6795f132d224acf4c5ee2b4f54c458c0e1acb22643489a1b17304cf7b9478a86,
  0x22d4b4ac7aa3ac72bc5
           ]) (by decide +kernel))
           (br 135
            (chk 8 4 2 2 4 16 (p512 [
  0x729a98bce1a4950d057c1c7b99aa580b0c66a4e63a4c92d3ca794d7b8f766cc45ac83d568a33531a7be68e2bc6f1f28089637a5c95a3cb5a8e5ae9aa5bde2ecb,
  0x28c3146798a144cbd3dd2c5c9828b86afc3dcde6887bae52630ed62bcf714f6b8c74bc2e0219af330d2b29a7988bb5a962e4c352cc47994a9a935b2d3df2296f,
  0x68860a9df36545e56c30f907ecd494a947515498a30ce438de8b16541c2d2b54d868bb5c62ab61cc619475949e0630c5d51d7a0f6f324a839e6931e78f1e7478,
  0x3360e534f944c496d70757886b04d120ea5e2c80c2e061827bcc457a2c7ca1a7b21b4b2623da1a5ad1641cd13e62a3e55b8b14b535557cc4eca29ac3a7f6b0de,
  0x8b2b42355e2bd2745a376540c12651b3449abd0f0b0af79917470a12a58263a1616c7bcb8a931d0b568a9
            ]) (by decide +kernel))
            (chk 9 4 2 2 4 15 (p512 [
  0x54766bdc3348a689ee9391349d3f81b060a1eac7101a2d9d0d44c4c59a3349719b4d8b98267a16f7196262adc05133059b27131798f35895a51ca55cc5696bf,
  0xc61a0e8198327808cf24e31cd698660c9ed283b361a23a65a4c2bd26b1564a4b34565454388ad158e66c0c5c4435970166866b2d0363c9c95ad28e8b5ab30b4,
  0xf22b52f80aaa3343dd9b015acf9344978d181d552e1bd27434f54c48aa5e67d1d2556696cb24e68962574c15bc97945ac982b58a2d249552b34a489741e8a60c,
  0x4550345ab6a590322cf3454f722679b054652c8abcd03638554b2d1543b5e1c44d1537d2d872720618b15799571458aa4ef3a587b8b6936192eaf262454f7689,
  0xd46498b5c347ca8aad2b27a8f586ce498a031d61bdc3e9168eaba1eec730e8a4fc455a2c094266b3d721eacd2e467c4c9b588cf30c5bd674fd8633d9b5960c0c,
  0x289ae456913a3ac4c3051e2691a48a352d0b30c9768843a269322679a8d62c713a2342e6b2c313ac726268d954251c8928ed15eb04378f5aca3a5658e5395931,
  0x26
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
private theorem b_sub_7 : ClosedState 218 (0x2000000000000000200000000800400000000000000000000000000, 0x20111000017ff000080000000000000000000000) :=
  (br 156
   (br 129
    (chk 9 5 3 3 5 16 (p512 [
  0x5a4e0c795ae30f26d2f49d3a4be2652c9d42e468ab0e0a246899554954216b3d5c913c093d496e2224b51bcf34191548d4721d2745c1445a170d0b982bed9ec1,
  0x168a90d7fcdc42c8b11fac9427a9ac448ae5553a45a6d2780c8c44b24ac90f7aa2a26e85d6487bd64664a1a7fc95864bcf322b2b3ec519f662d3c7ba6c4950d8,
  0x2bc2d160f380acf154ac48e031f0a13254b48e164f9ff254d92b162579ec8590b8792791a8c93bec7a8b53261644cc997a469b638a3a5f015050b11585c3c86a,
  0x9ea9b29a8ea4a7eb0c92b5d9252d7526cf728c379e626d875949cc6963054758f2312f25e47d13a5aaab523eaac8dfacf1e6578ff142f324a6b3ed464544ebfc,
  0x919489588f25182263e9d43d3742eb2d75a93d9385aa6caf4541fa92a035f5788ea6de64de1693b2cc58fd274a9469253f542c36890551c7acdc7ea0b271377e,
  0x7e1ba15892723e86bcc4ebfee24dd6d3d5553f6820a35a97a5791d65a5e61bf5a21ea61c2d2f3ee034d18651c8f8cb28d3e85b5c9bb0d5e1874b59dee4dcaf85,
  0x12f3fd0f1615050586c7487cac4be4f01344499869795f1872f54d47286a2d053743e027da0b151264e8c33d912224ad15d5
    ]) (by decide +kernel))
    (br 96
     (br 130
      (chk 8 4 2 2 5 16 (p512 [
  0xa49d13879ee1e70f63d573de9e13a53ad685c3c87c4e5648d2f4352b4db1c9e88918644a8480a7b815e84f587013149eae461cc6ae55c9598663a8466ae6cb15,
  0x5ea7c473cc8c92a2f4b24f6b0a12f64a98a5e8bc2cb29672ce7991a5e86a2e9b7bb0c539232468bad61eb4b5948595a9c92a468bc2e1e2554b246f553deeaf21,
  0x85594bd699e621a989429b0bd26e2e929ea26e46d33edeecf2264ad2344c8691416e9689a1695af56553864a84b597245cae6e8b90f07395ab669af48bd5e4e0,
  0x11343495bdcb38f6b188b28c7b938adcf4cd4ae1e68d0f8992714653c3c87c4d3a25e7fc9e1af5189489fe49d0f23d0e15d7ac8d174daf40a7436ae
      ]) (by decide +kernel))
      (chk 9 5 3 3 4 20 (p512 [
  0xa50621dae28d435391f107233ccf74b09ec055e495ea8b1ea9e9812caa7ab2f5929f24062e4f62b0b0f5b5c4c939ae14264abc675393d3358f85a2e8fcad870f,
  0x23aca833710d4da8a97c5da71b22e7d851e62f54351514d3cdea6bc2c3460323638f52b27ca2a5ca3e3d64ef354c51c5d23698f545527117a189f1eeaf1ea68a,
  0x85d644d94628c8b6b9eb2f44d8e5e4c921b8f47cc7a3e9ec0497ad2919fef51ea89a3e21af544c7ca2a9b97b1c86a2a4bd135269e3d6be3ce3e47d3d80a9c919,
  0x98efb8690d48c40656d33de2f2726e4dd1f649f62fa5366f492bd1f808285373728dea4bd5b54d170a12be02a3918a125cd73dc7b9f33748d9e3e50b0fb48e02,
  0xd0b3ecf58990b3e43e50d58d36334f99592b98b4ca5c8e2ef7062a8292be4fb899fe4bd554dc4bc67aa5163ddac7fa5eaa93747d55b5af6c315555ed7130ff69,
  0xd7cc8c615a247cc730d3730ac7879bfe3ed33ee1b4126e7c83469a7ac8cf91364dcd361c363e9587c87aaa4df0b06b2353785c8cd321669c3486bee4a2d695b4,
  0xaf5ab0cfbcf8cd1731747ecf371a22c67fb52a129cb12d6924d4c35791fac89b52cd12b763167ada3f595e84f57db1bcd0b0d151b1c4db4c3457a9eb0c8f95ec,
  0xfe3354d508ffa587f8c77cd363e8594d336cafb0d17fa1614280a1a3e4cfabb1effa98d1496ca28b65a390d62cb0d162e11f7dbe480c5e7a0a37f8ff17a9ea8c,
  0x53d8621cb1638a4c2e630d29a9a8b0b0c9b7cc4c1ed2b495123fc7fc5c31dfe53a2eb3cd69245d2f8f92bb2898b2e92a6c7b22e7fe3c9a8cd86c7d65afb4c799,
  0x524c71315e95ec347ca295e7f90b4d9a2f9216a49468f8d7
      ]) (by decide +kernel))
     )
     (br 145
      (br 99
       (chk 8 4 3 2 5 14 (p512 [
  0xdc94b3a4f4922a61abf3757861ab31543e3e2b30b4dd310df1b2176365be4b39ee98931454ffaf9e63fc7fabd5947cc349ccb80a3ad121e798b126e0a8fa3ac9,
  0xf996a49ae6183cb0cfb7ba164bc7fd7e369b0cd8a885b0d5a414cd216f72ca9bc6d364c5251fea117559e9397314938ff5eab4b1a0a8095f8da6f1e5556122a8,
  0xf41fa3eb50a36bac693b2cb18adb2d1f6ba4e7fe5cb1a928f95e3ec97c6c797f90f93ab435ccb525598aa17610a3579125a48b10556d6c5792a833da16c30fb7,
  0x264f30f685a
       ]) (by decide +kernel))
       (chk 9 6 4 3 5 19 (p512 [
  0x9cdc43d96ad90f3f53a67c9c51b5d6a584c51f23e59a688832d61e565ef4b1f249d1f7e99a52d2745e02405a2cb0cb669ef0b0f78f9a68e9fa53ace93d6d5ec3,
  0xc54f462b2d733109b3f8de4551f4fa1e4184d9163d91ed35c819a96a3334d35388d3359627c8b93e9b29d43017e87ea6c8b58d4543d3121e3e64a8ba93472c66,
  0x4e99b1f297177b8287028ed6ccb93841d2c8ba4e1ea8fc04c94e9eecd34e1e21e7fa345393ea111754972c92b2aabe47c9927a862aa5973d0cb8285397b0f688,
  0x1274551d659e67fbf51b68b3c28c7f22e9bc7e0245d3711ebd13e53a845097a62be505699a2080af4a14dc151d1424297a28cc985a3a79296a3b44518790e6d1,
  0x653a748b8b179abc4495e569f6f98aa3a859ea42e1e09f4b9492bcf55193745caf4dc06362f4a320d0f162fb7b8526c71542d2721651c3d6ad709b4f4cb828b9,
  0xe53687a0b318b898942c9334aa98a1fab9334f5316630f15e569625c95b5559a5a8be8d29ad555951d5b87c043353d808809fb814fc5e4ecb1855245c9e45894,
  0x3f015148fbf51a7a96357e36414cd2c715474f50f93155f0fb3880abcd119b1523a5661f315268e2c4c5141669a28ec550b22b1b9b9053e47ebcc9ea0ab93343,
  0x2cb794eaf89ea93018b95325cf51eaa7cb8c2d666f1b18a5c8f558e0a8e89b52d053fd1d7ea2e878a9ab2bd1eab2c3d499383d67aff5647aa7aaca6e37310566,
  0x13d3d57a57a93013253527b1d93d6c8faaa2f71fac8adbddea25d377f9672849ebf4f77c89ec5d0564a6c147177f8669fe9d7c9171eb013fcf97e8f53e52f7bd,
  0x669ff493d50f1637b887abd0518b4b86e1ed5ecdb38af334a2c54ff4766e
       ]) (by decide +kernel))
      )
      (br 99
       (chk 9 4 2 2 4 17 (p512 [
  0x5b0c7a92e7cc2c7abce1e08b879f6f94bd1f3fc458ff4bda67dc344cc74aba9e7a89750c164e42cff2c426292bce1f5926ef71417cc4c898b15061a8ecbe36c9,
  0x3ca78994d8a6d2656604f54ae1e7ba1a43e4ec31963ce2a7bcbc95a9a4bb02c7c2e0305098be48996b8ec3586434998591f9787acc52b828478a1c7505494f69,
  0x537c8a930e3a564a9d34972b32b3444395ea9be51d456170f0a9262a728455eb74f226ad3ee4e53dee30d3615ab8c4d458a826ca12b4fb7f94995c55253dc7ac,
  0xb2e922b54d1aecb1a4855249bc6d27b28a0a9aa591b236ad2a5277cbfe3efb2621eccb07dc9caf51a9666a2af322aa29ea1e69698a4e2aa98d94f545b0c52d87,
  0xb1b79a3a0c335d3146dee8abe5011868dad6173707cad4a98a89d3de1642cff14e859ff350b17fa17531524696a939ef4721a8d9fe858a5ad5f268a8486a167c,
  0xaafa3698aaa2c4ff808459a687534979ff01226d119632cd38facb1b20327a089d2ae8fc34b8d25251fe69a923fea701196d1a5ad49399e8a92745682a9a8e1e,
  0x1eb1b49c8da2a25d315896ba5bfc4d64a22c9b11a6294e45937133ce2a435015064e57ccf3fd1307aaf4a9c0cbe36f921a2062
       ]) (by decide +kernel))
       (br 103
        (chk 8 3 1 1 4 14 (p512 [
  0x33ec7dc4d6ad10bd859023166224c8baf5a634c4164a9d1054eab444ca7a6e1a4351b44cd392aa5423d4fb68962122ab94289c7434e0b173028699b0b34572f7,
  0xc465ad5fa3f51b5f49928c8d84d946593d52a91095316cac08c5abaa47a882aab4955cf561a9c9889149ad5a6435174dc2a5364de57151fe89c6d42f922645cf,
  0x127051f685a2ca7a569ea1ad309b829057fa7a8f96355d1f8e8ff47626fd089b4cfd829e64accd8bc9c525a69bc6c187319389129d6a8d8914c5f65c45ec
        ]) (by decide +kernel))
        (br 105
         (br 139
          (chk 8 4 2 2 6 14 (p512 [
  0xb324404be9f161bea2a976590130c5aa6cc926ec509b4ae027ca6ea10b4c6d2bbaace629f2bd136aaa56b5b2c7b82386ae692415612d73d25665bdeae3de3f31,
  0x818aa6a7f91763283278096b13650bfd2712a50996af32493b15f21018f9423f51b57d1437c747ca1a80c9d4e9727aa287fc0487abf758dac2334b92367b93a9,
  0x5ea02b1a4ec5a489b1135a99261a0a406ab49539615ac93942aaac679caeae2d4628d68aabd96f91fa2c541ae8f74348db48ad23eb9102af1365e9164f636ff0,
  0x5d5422934b293054f68a3157559ec64d48b15e9f65c544049d4d9551424dd84285368da350f1364f54d7fa8f8f5e8f721aaac05612043fe2a7b87d2153a64a84,
  0x89a8a7f972fd10b0511fa29ff0111b5ea3e47ca49e53617d5a0d289
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 20 (p512 [
  0x5cf598b263b47113505fa8da0a44cf749d0546eb61ee5364f0d0b1829fe7ec7421d4f86c6d2e2f4c528229d6a5e95518b417ec4c56f0265c5414f87c0c6df32f,
  0x49baa96ff43ca79fe92a927d8a72059af90ff5e866c14babfe92b2cc62a161494bd50a83150fb5a6921faf9508f95ecc6263ed414145ad8b53e630f9387ab425,
  0xf9468a69f701202a6a3eb2d2d319b88eac48926e9ebe4163574dd73317e94108fada6a7da9b0d13b1d9387aa7aa0c04c93e636ff1922c65ad25353027d8b49f7,
  0x43d2b2569bc54adc7ebe405372271532480c9c8a9931fa090d4055b4549392786a2a89be66ac30f3ab9313dc7b9fa971425ca62c364c7463d1f809f213a66c04,
  0xf27a0bcc8a9272ab0f456d649d5b2031513755e567b96b43e4ef9a9829e1ea5a6f3127b1522a93c3452d4298d4c86a1ef312755ed6a9c14415573ce568fc069a,
  0x931b4572ea721b570cb98a9e8fc9e9a2bc57a5c66dd48099a7a99292d9c86d5c7ca3f2721a2ce8ac7d2b49d0d80ae4579f286d2e6a15980c552b19a9bc6c7aa3,
  0x32d2b49487c549b25692b24658b3c053116553d7e2a92a1a56457ac75f20226e3e9594f3d67aa5cdc7a959415925a959415155ca960c57aa
          ]) (by decide +kernel))
         )
         (br 97
          (chk 9 4 2 2 4 14 (p512 [
  0xd192319fb3124f5b1528ba4eb98285663ef9068d85f244b2449e0305a0851d1f86a1ef904ea253164c741437121eb2a2a628ea9b0b21a8e96b32d1da9c9e6ef7,
  0xc94053b316692b64caf0cb4ae1e8e95386b366f27086be62e9790b988b59971d4bc2bd9717af84f69b1f2631d2630b2172528665a9a98c5e1e58cacc950f49d4,
  0x47d2b5154f7c9af011058aae4c089eb1e8b3349d65895be6ca4763f315ac3c9896b54e5645886a7a82a82f956c51c8b87cc5fa4155b20aa0be48296aadc0420a,
  0xb45014e8d73d4688cb3d55280a76624f51f1ea9e9415793af90aa47d066052b4960a4ae166062f010bd47d17808a93250528df3316688588b86ae2f922ea3a6a,
  0x5c0531c3c54203618ad04c95a88f18a5a9fc50abc97a1c31593170a17ca62a722f4182bf47c8c9345523d48ab2c8bcad015792b0a97cc5501458f922e2bd3d7c,
  0x52c438a36115eb1c350522e57957828bd2d48b2bc8bb0e3fd0557a866e63c5ead45797aa1a08a12bd4f0123a86886abc5793a6694f1715e53a3f2b7c813a4
          ]) (by decide +kernel))
          (chk 9 4 2 1 4 18 (p512 [
  0x7bcd53262a385651731504b18ac141f7052d5124d9ee51d5b455a2415931d13a4f4f768a025c5414749e9eed14052e5acb521e43b462a1057ba2aaf7cc5dfacb,
  0x9a7babe506a71721e9f0b980a3a7a9f24046550e7cbed9b2f8d8cd16350a6e8793147d0d1f315549630a1a3a3e7cc548acad275a887ad5154e89711a9ebe5015,
  0x992b92a6b198bde2e10d64c5d5b4c44752e98a4c7b21a434f34bc87a8f1780b344c51f56e023ce1eb59386b92e5669f0f29a8ea2a566dea1cdc5aa1c5055d4d5,
  0xa9e6bc3d6a08b5ac053d47d0b0938089d8e9f2f7978b935caf29b3d15e8ee3c5d516514f94c68e9a8c7c0480962af8793acd082a1d5e25cf96686f8e847a1e68,
  0xca3a568b276624f51f4ac4ae170117b31878606631d3e50f24a495525199a4ba9a8e9052e525344a7cae630b47dee14750602f354d0b4c466879c551d24e8e9b,
  0xc9ee7ed25f645452cfb68992fd5ac4c8f9ea42d171fefb2b69bd060210baccdcfb9890154d0b7bc6c98a4a8ea2a809f68bc3c14758bcdf63edf2858fb20ab94d,
  0x729b3d564978af2262ec909b8ba3aaca2b4122a3e52b4570f4b0b5324af8f91793a3a2bd638ab34534f9938b9172fd2d62a3f6ca8ebec7c89b3edee5ac2c3f45,
  0x11
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
   (br 160
    (br 129
     (chk 9 4 2 1 4 18 (p512 [
  0xd1e6619ae3d962cd0af4b61ac7066b5d2747602534f358ad59219b4b0a6bee3a83c05ee0d158bf553232ba969ae8a9fa6397e7b83cc91afcc786ac52d3dd92c1,
  0x2b4d6b8b515393a0f7526f3f2bd7e2bcfd5ec65a2ba715ebd3347e99b4d6189b435350f64dabc8e99d8e224b10bf619627fabc4f6027fad48ab1da2162bdbf52,
  0xfc5162a15980c565e86c1c8388b2d49728e4e15c3f28ea5a7c839e64c9ed5e51cf541d364fca3acea5dd42d4af659f654c3cd1d374fd362e4cb3ec9951d848ea,
  0xd65459ac0444d01869ea474b123b014b95547c5fa2622deec321af30cd7a9fa80cbc96bfe9ac90fd3258697868a3b8b1eed630c58bd496986c93f501958bf7dc,
  0x42ae8ab0ebe4997ab5b49533ee9a474af14658a7a21caf27a57cbe4ba2eb2a2c542269a4f51d5162a95afd377994347d0d9785ccf4b12fc5eabe21c792fde697,
  0x11d799864765a23af3408b57f8bf7a91d7ed344997e55cc76196ba2a5e17eff21e5f95ec34bdfb1525ea513e16d5351d6a3ed7e55d4545
     ]) (by decide +kernel))
     (br 142
      (chk 9 4 2 2 4 20 (p512 [
  0x7af743d96b586a5a47d4344cff7a8f744ccb2a67ba26d32d4cd0c343d8a50aa465862a02a56192e2a4cd7fd6c30dea969967dc8c69a2631501ab91396cfdfac9,
  0xa343d7e4158ef322a162fd79b2c45d4663c4d6ad112a7b927618fb30d278f91b186669a7172656a1ef172644d8abb4cc3579264c89b8fb348f93658449a95a62,
  0x295a266589a91b3ce4649a6489073455174ca4ec315ed7122cb518af55c3d87b53a468ab0c51b2c57ac5521798aa44bc99630d47548c387c1462bd58e4b5010,
  0xa9a46d15669ee5291b49c61b1e8fa9af71e6c744b2e8a4fcf517a5a9234ac9b618f56b8c35645ea8cfb247275fa642d6ae7aa24308933cd275a946cb7ec048aa,
  0x37bd6c31ccd28c61bdd3695a4f1f14249d1f1eec344af48aa6247d3d45c49bdc34e2a91c9d1e2375daa838c5c9952b2d6a5e434cc78ad853f5d4619134d22aad,
  0x96a1bcc9f93f4723f232369fa257a55cc7c6d1f4a96b4c5433ccaba3e952aed7aed659a4dccd12ec5aceb096b9eda48d9ee265a7311314de367bcfc6393d8d8c,
  0xae22e919bd0561f1e2f4659234d95ef72ae65c9ed2574a6d5d15d4865bdd278f87da5ca16bae417b1547ca393ef75cde41b6ea5c87316240a24a78fb1e0d7399,
  0xd30d1366595e3ec9b5196232d7e236bada5594488b2849fa8e4911f4fe4623d5d5ad96b92b62993679698509e75710217a58a046d7bb2c7bad6939e420b5d456,
  0x96b2c5d2564557e3cd1769b3465975a6bdc2568f65a26455a6b50f723662b2ca12f6
      ]) (by decide +kernel))
      (br 130
       (br 99
        (chk 7 3 2 1 3 13 (p512 [
  0xb12713878d13de5a23f2b14f1393880d6d494c45e49980983591a287a4c98a4f378ab0c93848a64285867db44c14c62a66bfc8aa4e5152780947404cb689ef2f,
  0x8a937134ac89a2b2709b899ee69d5c1825aa2ccb9390149caf8aa5686bcc5a99a62c2660260cac8
        ]) (by decide +kernel))
        (br 101
         (chk 8 3 2 2 4 15 (p512 [
  0xde3e8ab0c8ad1c8fcaeb21014c527892628bda417f31b4a574713150e0268931b4d648795980a633d93ad4126c38a9624d88149e2e55495a2a8bb0d31335f2fd,
  0x8950cf92e517011725fcc42874724e02b166c548790f45e5ad112d87a5621ed11e697ad701a2883c3cf745e624bc2ae8f34663174343ce2a8b95f0fa38a2c7c3,
  0xf9597ecd302accb49888b9374730c61d6563515ee62be44995e47d1758931508a3c5d1f878aaa8b3193c0496a7a8b8a3a2eb928eaf809f258c3c91e9397a368,
  0x8b9
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0x122e5aeaec107f2bdfa6190f51c9b51b4626bf19a89879d1e628f8a72cf49536027b847e627cbcd2f93866cc54d50cd13f44b6629eb046999a60c4cf75fa1afb,
  0xf2ac8f97ad1602c31fa93a2e3465e2aa80b4c698d36098655d7b809a3154d8c3b58f314262a7e27aff989a31545eb645c87c04c13449b49cf3958d343ca3c54b,
  0x165b59e6b1b055b98c56b220e8bd24a6c7c2f45395a7f4bc2d9ea509e5121fd2f23c8b23e49be47948b349ea0e45d27458ad4f69615a3d56e5620eabc5536b52,
  0xd822e4d12ca439fea73148ac7e62045634f5f32721ef7b580c168a636b87aab1f0a5a9e1e96c4cafa3e96cac596562d87bb45318f9314ad5589c9c43d4e938d3,
  0x2abcc10fe57a9dfad1335fe256a719d0732e4fe3e62cc4d115a66a8a4f43cc438debd4f5125cb0662245a3151f2b6a7a59ef64acc11e71543cba2856afd27a3f,
  0xf7a83369b1fa291f54c8ad1d1793c044c97244a0eada7a5564e3045c8c158a0226d6a8b98bfc47e5647d3622a7bb46be20e5e22a7bb44f9d082262a53b041fc4,
  0x1493a2a3149b29eb2c122a4551f519364551f53ae443d275ca3eb17992709b29de64fc547ec4e8e4ad578bcc44f62a614a723e45e2a9b2c6ad21e8bcad9a1e71,
  0x117434979478ac4d453d455caf89a8a7aa9c52e7b2714741ca78b9e649cac3
         ]) (by decide +kernel))
        )
       )
       (br 122
        (chk 9 5 2 2 4 19 (p512 [
  0x22bc8ba1ef747cc730487a3ef321ecb68cb46489f3dd86519a647cc1c9cc77c93f13f61937815a47b9ff4b182f9868cd52c7b91f7fa5ec324c9b25697b465b13,
  0xf38bb34fd11748e1e7f98e43d17bc8a6c3d92c198d1469a1e6b90d45d1222eaf31cd332c8bcbc509224b8cb7b835c8d2b69b1457cf3698f387a2e7fc7d924adf,
  0xa6519e634cba9e70f60c7c4c5233dd1f69845c04c712b87b4d9a7e84c62f01246a4bf50765c9c2fdfa3ce4645e1e2e63e34c892f4f93dc48d3f3ccb13de1e3dc,
  0x2c4cb12ec58683f69660b0d5b162518af2c59acb87864d6d4b11280b34c126c43d4666a62cb7bc5c202c366853b0cc11639abf466bde2f2b12b87aea8090143d,
  0xa87a0e5f98a57a9da651c2fe1a4350f4ca9c52d4ec561bf43053652d0761bdc80852b248920eb143480b15facb12e5f98b17e28caf61a9ccb2c66a2bc57b0c8b,
  0x14b3cc699869a94b62962c119287857c1c52e0ec529
        ]) (by decide +kernel))
        (br 137
         (chk 9 4 2 2 5 15 (p512 [
  0x49ee9b86d1c839f22fd4e2fc55e96434fd45b25477b8fd93883d2d0d22ca5be495cc5a63dca69f2968f97bb4c689627bafd3656c61916adbe54b26a7cb454717,
  0xb5616960b9a4b4d4b4d94924df652463bee871529634e92a2cc4618d324df659e962b4d14d90f21ea798af5f22d47e9f3314bc7ca5e63becb5aaf4b1f63f6626,
  0xf74556a1f2d714e458f951bf51b1f2d37f8c535c1868b3ecbf7e85fa9e36c909aa2ad72fdfad197d7ca48c3689924fd15978a72b43dd27a4e0cc557c2d692b38,
  0x9628a864dc5558387f6bbf6aeff1f65a8ab98ad335df21fa8d93266e0c265fa3f5530d1528fcb5932f0d329cf722aaf326ca35d315ad7a326ae0c13dc3e3e192,
  0x20e95aaa59d71c0a92abb4c336624c69a4c4eac92625e895c9d5741c834fad456d157e85aa36f98f898a1ac71f6d7292869fa35ecb5b9f91522a6bc346995e49,
  0xbd47caf2aa790ad47ce23069aa1
         ]) (by decide +kernel))
         (br 147
          (chk 8 5 2 2 5 19 (p512 [
  0xb8f995aab014c5a6455312fd232c2aa83554f3ac7aaed316b0f262f705fa8f01a490191a9afd65c5c34ccd07159df6b5bce2a0d643d3d4c69630656c33edf31f,
  0xe923808b13250165c3c7e8f38787fb0cf640464a028ab4cfda5953958c74bd2329afd65c1c14ec94587c89ac06ce2f4c3aaf15a1d2c4d4bfa4cad8663c55e92c,
  0x5353466cdc29cb930d23a4ad73d7cb4c799532145794c5797b3d7cb0448d86658f91f775196af63851bed82d12d61a64896b45336629a8c148e7a4f52327af37,
  0x45848de67d85a93ef365d246591b713cb344c84c8d55e44aeac7197531f616a7da2d8e08b63a8586f90af5e9237ca62b927a10a53297710f259eb361a4b1e19a,
  0x17a61ad465c8c5ecbc29235
          ]) (by decide +kernel))
          (br 150
           (chk 8 4 2 2 5 15 (p512 [
  0xfd3254a844ad865f8af25dae46eb21531746e8ac962bf463897b2c98a1e83b0dee498c326261c8cd71872f45c46d467da1e45d8630d5e22e83b0e46c57ea2ad1,
  0xcb5190761cc4535a6518a6a364d5a98e41d87457b88ba8683bdc305ae83a1f591a6ff09b4b8af6b9825c9fe619a7639ebe420f0f21e86ad51b9895964a8a3fc2,
  0x233ce62b18c522dfec915756d43669fe22e7d8ad32cbd44926cd15a2b59a2b696ff1f68dd669215af31868dbfd1743435d2b87cc63e12b8b90729a9b6984db4c,
  0x8bde54763cff1a66b9865e5e67f9fc528f36bb146b8cb30cd313ea3bdc83a36c58b91b91ae487869986f726d
           ]) (by decide +kernel))
           (br 126
            (chk 8 3 2 2 4 16 (p512 [
  0x361ac94055e988d1165799a6af19abd1a3315f9155ec869073469b6521a41cc598a02bd6190127a80a6258b34d126a66a02af32464a2ea510183a2a8bb0d9723,
  0xccd31a664d2464a6a186f92c4d18aa852ba5bfc9ea1a7fa2a524379f65097b1b1a3156b8acc0464bfd455f9573445eec6a2c5d872f26a7c8f95e907315614f43,
  0x2a405173366b4527a798b3ab7634f53517e80d162e98b0c32d1b3ce6230d5b0c3406f2b0d166b2b1a6648d11f268c5430da335ba868c54a74c4b52a4b13267a3,
  0xc143c5e8d13057e2244ad64224c980afd9a4f4c519aa112abd6b8d757c6c9e8cd27e366bbe414b493257e34466a6e64bcc3254d86db5af171e6345592a468be6,
  0x17e6b98b4917a
            ]) (by decide +kernel))
            (br 123
             (chk 6 3 2 1 3 9 (p512 [
  0xa62992f64648e8ef92c67c90d47d458090183cbc4bcd3868c334c8dd5c619f31f18669a843e443a3c47aa6ba434a523d9acb988438cd80901a6ac28fcc68b17,
  0x57441e933d4d440480cc50d6188
             ]) (by decide +kernel))
             (br 141
              (chk 8 7 4 4 4 15 (p512 [
  0xa8b1a7b1551602cd97b2c658b155c64b2c79996bd98a5e23eab9428943c68b1c3456a8a8f3579427da2c3ecf216a89488ff63a6c61d0f8b96331d5797b2e02d7,
  0xe6af9f24dcc61a23f01524869f22fd464db365ec70c9404f91727cb345750d80a2ab522a14b3180d162e10fc38f99bd8c989012c59a9b28a40480ac59a9f9188,
  0x7fcd5f260d174f4bd3e4499f253a7a5b59f55e021e689404a93e53e4f5929b22e91e2e1ad3192292a1a62ff1fecd8aa8a334989154059b2315a9199aff7c9231,
  0xa9b1e4c512a343c8a9922952327a4fd6b66bce630d3ecbdaba3351f14e8b9ff3119b598a93163d499e9313fe8a5148ba02a297acd3155915966ab69bc54a4a8a,
  0x13d27a9892b5730e
              ]) (by decide +kernel))
              (chk 9 5 3 3 5 18 (p512 [
  0xf53161aa71f7c853b133128e5398ef926253a1b074042d662262b1b36034d918b1b2e9b952a5b0e5635cf928653656799a6adaf48086734e62404cd6bb2e2f0f,
  0xab1747c41e9229e3e5751f7fa2ed317e838a55d5fec780cc4285f626ef9a2a621fe63bed82d118756cc15966212ecb1a280d149ed6463b5c9ba62454af554d14,
  0xd25f6d718e91b0c3063e30449b35f7431f62c723304d32bd9a61cf6b2594c522f01a2be42fde60b78732c9356da62fca3becab94955d37172aeff608cb186798,
  0x452b57231e6fb1f743658d33fd4348d86cd1f6335a65789b2d58617afb284c334d4e1f6d762b06c634caf47c4595e48cfb6394969c041cd96ad1423352f658b0,
  0x48fa2eb8b352f31d97451866994d2b47dc7d4318e919a6cdba9571f6d723ea396151aaea1e2e96978d33ee7a4f52f07f2be4645c8b56cfb0fa7da3449a9da61e,
  0x4d738f66d8c5e8f21f65face9ed2441b0e8fa24b955de617acb2fe5e47d2323ed341c97a46c76191f079a4c8cfb0fb22d12c76bd641e6a6ae5596998e11f8bae,
  0x29865f99a2bb6f5ed435ae3e57aae52434d421867957b3461b1e9626445b365f8b27a5fc91186b79a67945cadd5c3ee92524093ed16b897acb1965e92345e923,
  0x2f7752b72f1752259a1658f4927e63d5c6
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
    (br 152
     (br 99
      (br 145
       (chk 7 2 1 1 5 13 (p512 [
  0xc0536f731641e9241cd1ab6bd3d8bd435f61e70165c9ca4aea2a4f7335f28e842d3e0231e5fa8c119ed7a08b2d6026f6594932ca7abf0d15f51be480bdd371b,
  0x74f952827602cb52d0b1f2a36689742dae344a28ec45a0ca5d350761c3c619a2699822843dc7e021868b56d0b7c905474f9585462841ee0a60d1d1f35d1d0f65,
  0xf31ed255554720ac9474f91924b4cb197014
       ]) (by decide +kernel))
       (chk 9 5 3 3 4 19 (p512 [
  0x3947054c9122656230e6e55d3f4dd475f90b18737082db62a7ba656a46d0b2d28acdd9a2fcac861d7e5b0f3fc313578ac15a230d1b2031f3d42a49a44cb5931d,
  0x4d158d879c151b4550d153a4a3e5d6370113a8d962c969880a271b7c90115d80a64bac6ca9324f91478699254a367ccb56a2754b54ca5a9a79a8ed393bfc5185,
  0xf320a7996562e1e69d1c1ee3f53939013ec8d3e460c34799ae4fd374dc2e36c912d57d4ba3947828525f65fd1d53292c3809a21934d0b164dd4af8c9bac05254,
  0x82ba4d1f21d8679dac9298613a58bcd2ba69f75f07aa0b0b96a267dd1e1e2a72d3e51360d6b51cf312a30cf93ccfb548f9aec3da60d182a0e86d3452d6b5661e,
  0xe4e10f5ed1ca59ee87b3487d750b89959334cf04bc3ca126d525e88726e9b5ac2c85d4e36f92263e4404f71f619057d92d25ac1d3479a0a7c8aec952dacc2c6b,
  0x98de998291553496c16be5a54d24f0542e030d149a295241ca5a1a6bbdc08937bd4f7275075490b5e8c342cd15ac3e5a28d0f8f861a2c61b3443a1a82b4ca6be,
  0x99566032b87a2629b2d0f658d464db04a2ababa8cd4deb25aaa7018d89d234bd31483b462b0b1714b4bda38b52cb1546dae5254312d2fd4b8ad1d4d7990f3cc7,
  0x3dccf4b5150bd8a9ea455526facb045b62a14f15a48b6c5532132438df5357d6b0161c14828c1a39ae5a4990a17aa0ac120ad128e82844946f560cb4b58f5608,
  0xb697e69d6434d12a4da496c3cd103034966a8b018da4e92a0e68d344c8d38a9136889d10f5ea9b27494cd79889c54699ea93ad244d527bb059e22a930d2
       ]) (by decide +kernel))
      )
      (br 90
       (br 124
        (chk 8 3 2 2 4 14 (p512 [
  0xe20a898b91f95895a9f0b57d2328a959a28f2168fa467f87810ca352bdc4b94acd8d843d1d176983dd870f4351b48dfa28e95a2ef72468bc7c669177bc0536cb,
  0x474b512a7d2c96c3c8791e96c2c8795296ab221e8fa5cad42c31467eb44809fa2152233489b297a48d179695d4e82795244d2383946f71237b93afd61a6c52a3,
  0x80a849353a7c44cff50a748ba1a27e36a5853c4d179591752d1b51866a6f1b7d8f785b3c1a687a26ba56d0b52e5a1a72d9592b7e96153c4295b405ee275fa8b1,
  0x8f1654b5845251b8b90f49a9c7b840d24
        ]) (by decide +kernel))
        (br 100
         (chk 7 2 1 1 4 12 (p512 [
  0xa51449da6b6da5965b53dab9458fc04698619aef7968f711e87c14d348c9ec2d970d12d47da66b91f809694350b40597250a56998621a82bdd0f6595d8fa5b1d,
  0x224969814b8f74fae4d13348b93a9b1458fa9c85a0
         ]) (by decide +kernel))
         (br 128
          (chk 8 3 2 2 4 16 (p512 [
  0x2455728587b88e38a84a56595321f6b17aa4a0b2317aff42e960a289244c12e5590a160a6491bf42859a49bdd3648d4965c469ee3dd463f4f75ca6c69cae3ec3,
  0xfc8c5fa1e66c2c4c89b4792b3dd0d8e88b20c8f1a69b1ccd71ee5f893932a4dad552e5a6878b85caba4cc3e162d23f4a55ca924c9be46cb24648c49a2c5fcad1,
  0x6bab89b28ca722692285325ca3f170da55d731d13e7d9153edfe8d89f3fc44af63a1bca380ba48215eb4e2ebf26e3fdf6d70d34cab26b8b494b1ba48a5a92d38,
  0x264a497b472e4519155753247d72ff1
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 18 (p512 [
  0x73fca39ff13ab94d2d31748c4fa27571a622f1546dae1625933ca74faf44549fb1a8485882b3d3e45c89c6cfd6bcb4918b6c2cff2e62a7baaf4713296c3d830d,
  0x1c91917698d32460b2fcdf3d658a4c5ccf3fd0b21723237532367da7c7ea1e42d0f8ad1e5a29b47525712470fa590545c3aa2b471869f475360a567c74d727d4,
  0x87c4c7e9eeab9153fc9f6052569a6c51b0a20f0f27c8793f4f5088ad8d362b25cc543f5428fc9e5636b0d83051155092334cfb42d054288ac3d1d1d448a1ea6c,
  0x4a77b99a45461698cf2fca768c7442d024ca4651d5f4983f952cb15f9fa272d618a3265a6538d15fc3d722fd273fc7f92d47ca35c8ff92b4c51c2c5e97e4b656,
  0x2b4d0b26d234719a5acfb47ccb67831b4e2e19ed3899fe3de172b1fa1fe2a47cfd958eac319e28cc258ca147e2a47d139e94745d1f7b99a9f102b893d3429e96,
  0xd236a5b05a633df614658b3d962a4cb47c87b0587232b63fcc29e91332d5227ccfa487d996cf2feb225624d7e4f94653a6dee32e1e34c9b45c67c2c8a9577b8b,
  0x48a26cf1ae9f066c5513678d728cbf4f869c5586b91a69bb322feae33c894f65a226892e45ea5b4718753609a2ff25a43d2
          ]) (by decide +kernel))
         )
        )
       )
       (br 95
        (br 100
         (chk 6 3 2 1 3 11 (p512 [
  0x78e9ea86a2e22d178992d3d44b93af352e1e11649c2cfb181809eaf38d842b0cf51872345e4ecd0a54fe369687fa1682a85164192d334a13ed1312e8bc2d36c1,
  0x1971742d234b48295
         ]) (by decide +kernel))
         (br 96
          (chk 8 4 2 2 6 15 (p512 [
  0xd11b7f93d5e5012c4fd4d87b1064e997a843da679c1c4153a62a1686a1f4721e8d9eb17968f709b9ef5d3363693bd5451a667e370d22eb3a8f2d28e86c969323,
  0xcd0b519364dc11955b8e0c69c9cf721b15a4893a3653542d31463d54d8dd56ae26ca394b0d414434ff8da0a878a14162aa322a43e1ab996c5c2650f869a25a55,
  0x66c2d493fe4a21aff93bd4aba6e2bef333d424557254c79c3479c6cacc3e161f679a570542dfe3f5134150b26f0fa68624b93ee1a68c54f53f43ede70fa3cb43,
  0x828ff8991541c89a969b91b80bfd25a48f343eca51c69127a3957a9bfc5cc161a4548da2b0d43c8092e8aa967bd2616a10d228c4d947378593ea99557f8ae932,
  0x3fd1542c45536535477991522dff0d236535477990589d5c8a94d54dfe
          ]) (by decide +kernel))
          (chk 9 4 2 2 6 18 (p512 [
  0x78c352d970f17a8799645d0d8dc2c3e91d525fa86bdd4612e8ea15810cab897a87b347b9468ab4c8e905475ee508a6c8d1d51bf427d47669fa6991587c365ab9,
  0x9612ef313e79d1caac5eaf0166923292fd24e12347542beaf5fb012a6619a659d3755cd38e9e67fc546591b18d2766c5c7ea2e1e7058aa034529a91a2e58d1bc,
  0x28e50c551b86c2c6593e4d87bb2c852861b1720e3d9e618e1a7e997231155556b6591b3f515abc74878fe27b1546d23c09232468ebf430abb5522e4f936c0dad,
  0xa1a4351d23a5f58d42b3d5c95a37497e8b2a92ac9970521e509fe3fd163fd1c3194b174762a2874734ccb4350f27c24e8eaf93f1323662d5f51e2af30bd8aa26,
  0x246e92fd11b2e232c6f69c5cfda4d1546225230a19187f20acb5252344b35452ae414a75169317246a3986a4aae997bc0449a928082346d1310191a368eb2c8e,
  0x4f595e94d2b6292b35da49691e6619feae0fea124ccb43d4a896694926d3f26e9394e46d2349d4222ecb0635094a659fc9544b3412230e3c25e463793ef54c91,
  0xa73d4fd475e48ba8e3ccff45d362840761905acd247ea3acb8a85f62e82d24f5a28a529c86a9a54d1549ca58ba466060aa12ba409fa604630a240b029d4fcc79,
  0x49a8e85236a3bcc449322454e4bc746791b4ba4e4151b53c8c25a997a8969fa8da1f2328f0b20a3d65b1751bdc5884bc7430c9b7ac8d3246e9248d122
          ]) (by decide +kernel))
         )
        )
        (br 101
         (chk 9 5 3 3 6 16 (p512 [
  0xbc7c7e9929d2ba8d946335453f5374fac6462f5053dc9f20282915589ee4ea6c3360226c8924448912a35c95551c5f6036b5ea1c86a0a405054f90151c9e2ed3,
  0x2b5c89b23cc51696146d2350e54ae5e64fc568e25ac92ae126975cbcc5e972478c94fd1e3a58d1b4144741ca2c9c49d076692741c93a0f815c99262c0480a5a9,
  0x2e2947f6190f096938a69ec3452be6ba163054eb248a992548f931443ae426d2f5f2c480a5a87a0e95a1a2f50f92a4f4d798c53dc7e864cb4c2c9e0a7cc3c117,
  0x29a58cd78da56b985893a4b4719a68c2d6241433e0a519426692e1469342d1e4b4fb2854ab98e8b95146892b4750d5c98b2d3168598a61c3c66a1eb18bbdc3da,
  0x90548c48c815ea253a1f74923e85be443d2d85a2e3ec4fa34a142e46b92027dac636cd050a8d724dd4d43c61a1a92d1d5230c8790f6199eb9828d120a87c94c5,
  0xa2f4f980883a9af322b472032323a86a4e8b91d3eca29f6f345e2a8b1814362b2d2569190f96aab0b5c88912342cfe51ae4064914492b26c83a2e7d9bd728b58,
  0x3eb9346473d136b11064b94730d728088726c5092e43986b98284fa1f1f2a71b7c8612a437cdc6285e9534f4dd3e971864bc9c9392ecf91a8c23e51af4a5969f,
  0x5559ca18eae487a3e8dbe42255947d727cc8c3791a455a211a9f838b1a5a45b165612a974484599f0714327618d130c9d22d370521e12e9f30d0749d0f82862a,
  0x869
         ]) (by decide +kernel))
         (br 100
          (chk 9 3 2 2 4 15 (p512 [
  0xe658c051730eba53454b0e8af58f8c31d4894365a44c4b507405a630e1f231ea8dc2e4a21c43de64f9278fa9d2d0f74393e3dd5729679bd4a2c7d4ec326e0ac1,
  0x5c798f348d866bc3c246a769c6c48d1761c2c7fa1669a6dea45c79c6d273dc61c2cb126e69a6c93a023590f4488da4ea73dda6a18691b1a6618c3959374d08a1,
  0x8fa2e89bdc34d1695c3c42d0525c7444dee87c34858a96988bbdc31a2f0f7c8d3244cd24d0b86a958610d509368ea0ad35ccb42954229cb13de9a1ef4dab861c,
  0x45c62d260224e2e69b1f5ad49828a97a90141485cfc3d6d6d32928fa4a809055250147d9b271268fa024054a7a972f761d143fd17475052e2a2a7da61eb053e4,
  0x286a8486a6da62268e9ec8bd0c91c1c7a90a29e16a5a3e52d1f95c3c86a0a5852642a3f2761850d748d0fe91926a720286a6c42d26d727d72cd14262952498ff,
  0x54d3d7a9f293a3e8bb0cfb2367ba2e4f61e49d1743d8658b4c2169326d4e4f94748d17434476d
          ]) (by decide +kernel))
          (br 105
           (br 139
            (chk 7 3 2 2 6 13 (p512 [
  0x55292d2aeb59573de930540480c7d732b1f21f3554dcbab076f1f286d4e92304f919aa49017ca3a5254d4761a9b04fd26027ca1d7a524ff4f42e54a7fa6eaf1b,
  0x8ef3584a58a9ee5253741486cb4f9202f7c59014148097349b5a6c4058218a60a16928f91f25af9475155495544d632af6b19a89d1d7a334abc051f588cd274c,
  0xb4a0a8955d0f0c12e60eb0dec275f25ca3e8ea1a2
            ]) (by decide +kernel))
            (br 145
             (chk 8 3 2 1 5 14 (p512 [
  0x77b97916c539431f09f1ee3e83bdd629b0911e7874b9493d47999f594f54e25d3e3d47e9f280c1c2460eaca5d3625c4b99ecfd3c564fe4ba6c5e98a58a7e6f1b,
  0xeb054364e14693c05864147b2f51f4f8b4c9e8f4b0912e60e4b9074753a8f88e8ae83b3c5ea3e4bc04619829d1824063e7ca9dfa2e4f930d1d14e5cc04b1a030,
  0x464750135b0c7ebfc7b92d82a1b492b210aa325c40586b1d35617b830e7afdb384147b4fd364e3d50d3cd1f4750f53d6c79879cb69e809ee2c2f5116970bd315,
  0x59c60a0258972359436328e41c
             ]) (by decide +kernel))
             (chk 9 4 3 2 5 19 (p512 [
  0x3938f3404b93e47c94ea793efb1ea49913414f76b87d1c8a92630cbd25c4fe3f154c99a4dc9bdecf74f4a79ee3f4f7669535712e8290543d8a8acb466c35731d,
  0x82e1c334c33fee369808a799ab3c14ff5ca6f4919ab3983651832d8a8f7454c11ef571577ea84668f941460d25577eaf626414509fe92af47d866d5ccf82a2b1,
  0x1b20c5260e9288fa1b4b93a7a8dc06a62e49ec6d074348327b01a69551fa7aa0ac14047d93649d1f55493c06969ed4d3eff0c14da963e4a57b962809615a41fe,
  0xe9edf6feb592b47eaf5f11f95aaa3f51543587538290544cafb0cfd06694243c6d057ea4e83bcc3ce3e7ca5b0f23e14e9b53c878d91f61c069ab911555d2e47d,
  0x7b353d4992d44cfd43eb2bd7c82263e1a4a7af4c519ab18dbcc1f2cd52d4e5e9e6c380d349598658ca48a7256cf8fa1ef321e4550f5edad2d29e958bd47de629,
  0xa9572f50b6b6089755d1f40426d7a8fa035358c14565125ecfd8793d86879a1af50c5bac7d2d828fd13695b0c7a97d2855d2cb715552d61aa4a9abe2a489b588,
  0x3d8a0b649b3515264c514666af602495154b47ea0449515379fb5323e1fa892265b4a8f72a679a4a4aaa45ea7d363f57553879aab1f41d257ad644d952495277,
  0x2571b434c510186b0c498f54e93226c87cb54554889d644da8c992a57a4
             ]) (by decide +kernel))
            )
           )
           (br 97
            (chk 9 6 4 3 5 16 (p512 [
  0xba0b5b938a91ac5494685584b0bd45654e1325cb051e235474b12723ca746a3b5b1ee7a92759cf7ad90143696a120e3dd072f60a5091f33602234a14ea6dfb23,
  0x70cd809452028ee04d1829052bb7f404336027b20a7c8e6a39284cc2ec24142a4a54da7c4da9e0e14b53b04f741c434f5609a22f6c1a6a0e838788520b4b21a7,
  0x92a028ac2c828f596d3485c5e1e3043054654a8420c42d4b20d12a160c3cf914553543276687ac2c1f30b415522959b2512d57e0a87c7c5160b2720a80c75ef3,
  0xa2b0ba5c3c08526d4b50cb68ea990d12d47efa03f25bdab75f07b28d858fd4e0a51d4d20a8790f60c9513859472870f4162e146a14063af728e27d0182905105,
  0x63d6d680b051620d0114e92a2e142851bd257aa02c185882d34839ae93849cdf0542b04cd19b1f9596b2d79725647e4f59079a9f2e6bd347c9a27ad1c23d4360,
  0xd04fbfd2b5490e8b2f618a9e44f2ea329b077e94b09d8f86f52eb2304b1a5715a9bf428c995088b809f2cd93c148f9ea3d53f668a1a9aa749d821e72d09541a2,
  0x1072e489a1a6088ec4d0d51bf44494e459131532b0f3ab9013ccfea71730745d8229c9f1a2ff44c29e3e89b04c
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 17 (p512 [
  0x610d2d66d35e6284cf858b18bc6e6e106cd3048b1431757e1e304fb149809172b34f2c5827b95929219b4f45c97869ea3027ab3542c13dd371b21b2743e46d7,
  0xb91b0c1142fd404bd8ad1c968a75c97a80c2c51a36ff1475ca031d28ef919a18315436927bacab17d8ff49c3354b8aa4efb3dcb5860a6def0b2ae3ec5cb3480b,
  0x5304b94f9054ad1d14a11f054348ec6d7258bec475f7134d8d11831b3e5135183f63afb49bdc46d137e99a7ba2a7c8fd5c81fec12f4b98dbf50d3e459d370b4,
  0x52e3e2850523efd1fe91c6cafa7eb0ae4f953882ae5232f47ea2a25e9eb09f2cd0971635558dfa27d0586b066e434538cec10cd459626097afda3bec8e9fa869,
  0x74b93ea7a4f05435fa8587ed6460a86373725a8689bb045392e5498a29c7aa2c8312e46a6d8247d72fd1727ec9de685c8c50c8ea46fd46e9e565553f67e46cfd,
  0x48aa2e49d4711f2f5fa669ec7ea2e9b51c4c609a23057aa4c2c59d7a3cd470c534553053d41ff1b4ba26fd608959a250c6df22368ea267ea6d732d20a11d22da,
  0x9b1fc8b49d151f28ea8c4ad073f445c9d72cd0a955d425e89b57cac973150a34db363e86b0
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 150
      (br 124
       (chk 9 4 2 2 5 16 (p512 [
  0xcc55823fd974ad3d3348aa1a5c8a18b84dc5d258391b4548da4b4524b639591722a86a2ec19eb3c5651b9288bace954967a9db8883c8d0f13db8a4b4553deed3,
  0x6d073d4919978aa368ba754252c4f9e71b2372b21ac68a3a4a7b1709a2549b4ad1b14652d65497a891a55179e8309530746e4a9d0f3868a35091e4ad724953da,
  0x19f4b61bf47ecf5fe45d6746d432b2afaa641d798bcf430c7bcf62eacd2446d9a5e4fd67d547bc947fa1e3de4a21ec368b1e8b711074d9ea3d49b4e8baa8aaca,
  0x33cfb41d0b46d72435895e53d0a34f5ae66b04a9a1a4f5ae509a2ac8d162507bcc3c8f8f324d0d33daefd2a6a199e60c6ec619aaba97494942869131d9a57c6c,
  0x5619152350f3edaea30c3929a2414a3878f58db1d3ac10a324ac18aa1e42d070c12b693153f50f6199a33c87a3779aa90b0f7929077eb0ccd9e855e3ea6b0d47,
  0xecf41f6b98d97959e2a4567a7a91b92d64acda59e4549e9eab4b3c7a9a2345fa92a2a2853d33692294a9b4b0c619598a99a8da6c43dae66bec7f9ea1367aa84b,
  0x3c7ac6c41587152d58ed11e6639863ccc730eb20b263d24b1cf4d113d29b5961c3c97c6c9e94d8792ba4a3675858cd19b471fea7d4c95a97350b966c6c3abf4b,
  0xfaa119e2972547d0f6192e12eaca9292e0465d2e8a20ec3a7897d1457c6d1f061b2e1e798bd32e462be37597e89bad2a49f633e8ab95a9071132347c4292e44c,
  0x16a66d2573072b2828b1a867fd259a5661e292cd2be3641d0543deead25e66a1ef519725eff1eab4c3d072d25a5ea5655f1b638d75146ba8b25435ee554ff35d,
  0x1726bd247f95e6ba8a928cd3ded2514f719ac73fc7b9177eb5f2e9b0ff869694a92543596
       ]) (by decide +kernel))
       (chk 8 3 1 1 4 15 (p512 [
  0x3bf4c360c5cc199e60a362cebec0d1b838d746c7bc1e9a8b8ad51c31986324ada69e70382c8c5f992a98c92fd1bac943a684f5eaa7bdcb531e0b252a68997315,
  0x7863d7f0b1e689a172f217537ac6c6b8cb30ca35c54d4e8971868f35d47678cf9e8c328d8a415133d4a91eb4d20a7aa8ecf07e9ea8765a5dee41c205467997ea,
  0x1451036795326e7b98f5958d8657c14d718e336d7978c985c4c3edae5f8a34f5e65
       ]) (by decide +kernel))
      )
      (br 142
       (br 105
        (chk 8 4 2 2 4 16 (p512 [
  0xd24679c7c5fa2eaf23679a46a121a935394d26e5192a7bc8dea970c25ed2e638af53c79915c09ea50a6c8b9192ba38f728a5ae04f5b48c74549712e8abfee33f,
  0xe543150cd4563e27b15798bd8daae0f3a5334617e95729eb491f32d57a6a8a9a8bd22d26b929a4dd5353e464fd644588bd5caf6694d45dfac90f22bdfa99ae94,
  0x4dd4f2fa8450af56b2316923e79ac8bcabd1f2d48f9977d22d32414939fa8b93dceb2c5868a9ba9b1f29d721ed690a7a69273c9274cad75926a185692f6ba53a,
  0xa299b1b19a51cf357dfa4dcc78dd7450aaaf514614247a8c9f29eba2c4a6bdd0a11ef749c5395e5ea6c8b46c63e4ecb668af1ee9b22d1b0decb1968f9fa99172,
  0x30c3250a30bf4
        ]) (by decide +kernel))
        (br 90
         (chk 8 4 2 2 4 16 (p512 [
  0x329ef35c42e5e75528a31b26062074f26e8f5ac24dee66cf47ba07255eda48587ba3681a8481d557e8f91b22dae1e685cdd051035fae6e22467b9af0346ed33f,
  0x36be4c8c30c2cb55d1224d2e47d03132fd1facb91b2466a2a22acd2aa4555e49b0c63c6d0bab8cd3dcb8a94c5dac4baaa9194a8da2ab918649b25962fc930c72,
  0x91bf4cdaa8f740ca5a29533cd1f4147e90b3de068f91fae94242c9f47d5f2319a7bd6eb23cc995e479a471f55c8f98657cdc5564703b095d25cfd296e2b90fd3,
  0x9f6859538f90342d1f57c8c4dcfb8fd6c91a2a63c14f3591ee29ea3c0d1b91849245052c44f857a5d4791c0e2a123aa937556b2b8afc9bb5dfa992467e85d485,
  0x46de619b3d51d3713a85d3cbac7e461d5815c4a9a8691c7c53e469baf6b6246f74560a2fc45
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 19 (p512 [
  0x73259a1f651aaacb19aaab0dfa2fcc918eaaa2e64b2e36082d35268b992cb196af302ae857cf74d828a12451f9bb0dee18e659ec4f92f5f98efb1e69fd560745,
  0x9192653a4572554819e42f503aca4532bf0bf32eb2891033c8fb48846c89bac8d176592f6ba5c3cd7e7dcdd46fd0fbac8c3159b8b2d1f1868119d829f654e3f2,
  0xc914224e7b5fc8d3757853becaf1f73722e285f657a06bf0a1555f62fb5991b2d9a49c56ccb91abeaf0a564b358632c06faad1d96fb13a5f4794893f2b2819e4,
  0x6af25ebfa6c0d923dd1b5542aa918dd5c93c0c7910364a467db5d1f29a7d969536aa2ba8b46e4648cfb29aaaa7a7de251ecb5cb342fccb7dab22069345c81a2e,
  0x7bdd279b892c6d27aaafc2b4c22b4f22f4cb07f61984794487d98ebd47c3f8f2c348c16b256c3f12650d5d1f14a8fc9d0b3ecbd94a9f9234fcc615ac32c4d724,
  0x39ef371e6488ea1ec9381a3e4d832b2d5a5391b3dc50a3648a257afb1235797a7d846d2abd47d8e11caf225969729e32d0bb38f76049117abe90350a24797d85,
  0x5a25cfb6bac4aaa0a31cc355606910a5a7a7e24a5fc0cf71ee819ae45596fb1f7050c37bcde9a4945fab665bec65aae979ea26d24951f5355b15d65a174f15e9,
  0x1af4f51c5f85ec8eea40e5e28589057c16f34d4c8a313a1bd4751c8c4894f51d4d4cc1481a3f2f1422bd7d28532bfacb1c48ca7a6e7dd3481a6f551
         ]) (by decide +kernel))
        )
       )
       (br 146
        (br 100
         (chk 7 4 2 1 3 15 (p512 [
  0x75ada43d62625e85c060630473344f90d17aaa63687d149794d4be0e0f723ae92fa2a1648d0b1a691a175d5161e186819eb695764e1e685d643fe9b455c636cd,
  0x723e819a960a7e1032bd835918ad4b2a36f923668a074923627489c6caf42c5352f42e068d9f640e4e69c05826893d35d1343491a5eac9a30341456996406072,
  0x9b859f6d73fcc334d2
         ]) (by decide +kernel))
         (br 104
          (chk 7 4 2 2 4 13 (p512 [
  0x552cb585a3e89905818f58d8b51af4b1af231825ac0c7ac6ed21465ac8e2b490cb8aa364551b4044fa5e79d2d6a2ceaa91b4beb244c057e11b639eef991a1f45,
  0x39c1587592b2bd91da417ec7b4c548fa4e46d153fc932072732c829fe5fa26d2b510548e9693889c2d464d9275a8c75c56952ca509163ad62a565378dbe43d50,
  0x47d3e5fc8d0510f2952fac9fe2548d2246b8
          ]) (by decide +kernel))
          (br 124
           (chk 9 4 2 2 4 17 (p512 [
  0x8d8f4909b4ad4280986cb8a861d1c41e4e27a9265a02d322685abe4ad0142e96b510761c8def452c6af9454049198ec17a8ff4ac9f1a650d8efb2d62648def1b,
  0xa544e5683b4c6991689a56f70c37b9f6ad12b2c2fb414af699eea793ad4a592b51e9a9794b5652f203538389bdc42249ba39e62269b57e0448d2b5094b48d824,
  0x6194f7fc54f591b04ac94752e2652e5e0c33ff02392a4c09ff016992b1944ea6c7f91f2bd361d13a8d608c4c2d0147c2a6baa5d3ca5a57137b94b3ec45512a78,
  0x6972712b41e8e257154d9fe4aaf489aba82bd5a6454a78d77bc2ca39fe83b4c85c166e28426d7a8f8d347e7a28f1349e963fc9f35d47157d8aca96c30a37d8a1,
  0x94f3fe5e08f618c2518c328d3aa10c20fea1aca7c809961049b32d8150abc4acc350a942658a61a02a70566ca6932d2f50aa5a7152964da16184a9293153fc40,
  0x5a54b43442c6ba0a86a278150bdc938ff14a9d56456a2ccb7d95991
           ]) (by decide +kernel))
           (br 162
            (chk 6 3 1 1 3 9 (p512 [
  0xc730cbf22a5f8a2b130283d1c8da7abcbfc7995531cc12f220715acad6967dcbc7a8bcab2f528ecba68875293722c9bd360619a63bd487b2e370b
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 18 (p512 [
  0x7c8d53206aba4e43a37595c479982b89578dc2c58a4e60c1482a5e858acb4c91b344359af746c69ab3275e885d657149e0640cf71eec320b27102a565a26d2b5,
  0x9651cc734cf7619ff231233f18757cffa38a9bfd4753e462975997c55323fc81a9448e0631d578a92f2bac09e6408f729d7b2366850cf3a5a1f1593d6512103a,
  0x919277f891c0d7e8907bc8cfb31d278188298e895ecbed2c125ea99470cd30c59aea6a4097c579b64624682a4f5d60836ae31552885d64ff11b3dd36518a346d,
  0xafc8297a8710f3edae4354f5f9032bca7d750d20657d7c7ac16463dd5f2bd054f8a120ef734d271ea7f619277f9e41bd8619ac342e0a2c6a7bd440d7a51b0cc7,
  0x92f8a82f6aa9eacf7b2e30b0f30506f9b9f61371f2deafa9f1b919233ee0a93d7481a3e2857b151865f8c38acbeb240c7b28d0b2bc2449b828a5af56391b0c91,
  0x3b4cc77f86b99a31d7d40ccb44da45e8c78fa060f2cd31daf5927a9928e9b9474dd9a819ae3358ec3918acb3435ca7ac8991364ca858f2397c545097d415ea7f,
  0xb3b0b694f64685c1c2f70e2f5ef2f1078787948c170359095a68576168294aa141da5acde45099a136cd7d881d7e96142fb52d89a38fb5e42bd07c0a3e4f6a6a,
  0x7d88f3cd12bd918b5c2d0511b85a247993618c7b8ae793d9125890b8190f46d9654d4b8fc8eba2ab1b1ee52e1e4f5558dc8c658c32fd1252a470b26e19644a84,
  0x34d2751886b0cfb1867d9a70f14b275390355cc0aaf633fc81c9d7e43cb5c1c85a9483ac72365a241ee161230542e0e2070b528fb979033d48120669a54819ee,
  0x42ca5a5f4d053e4636d36ba1ecff296e229b7140ac456a44a690355d5a5c4a5a5f4d5858e2c536246d34f8c355d4a18f03
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 154
         (br 100
          (chk 8 4 2 1 4 16 (p512 [
  0xab4e4e07ad2d865fc5c95c3d0ba28aa8f55296a14359c6a9c47d0d61aba79c046690e2375f7bd94ae869d6d2bb0cf44a90a41cf350a748dc2c4ea7a80a6df2c1,
  0xf283ad27b9c50bb0b3427c8957dea34c978f91f958d31323cb0e46117a58f6c37b886a850b5848b1371f4ae061ea918d7ba90d478790f18681a1e8b1e67b1427,
  0xb69f848d8665913c2b44f52562ca9d89da47ed850b405f244d1b202799f75b3036948e920f7689f493917ada7f015ad148691b4da0e7a88fc34afa3e97c4c898,
  0x89a0e3ed3f10748e4e6bb2cd310748d4ac31e643d1791a1647e7f5d80ad2524b4c3493996d10897e93a44da3612b7017cad457d4b8ba5e6051f3ed0f4e87ec5e,
  0xa72bc52d27619966b90f57d6349c5299686a3ef308abc8459e6c3235789e9ee58a9f234ad1769c043cd5fb2889b467a53d133dda615961b45494ebe465a36
          ]) (by decide +kernel))
          (br 124
           (chk 9 3 2 1 5 16 (p512 [
  0xd8aa8a389a218f152c2879a6b5508b0a850116ac70d35cb344e89ea8e7fc5513699ae2e59b2746e92584808ad8db1d2743e3e18e5859a3cccd69c5466c6d96fb,
  0xe4899495ae2a66abda659479ace7bd2480a175703ca267bb0d426891544d36c71e64062a89aaa5255786b4c8aa8e95aaacf12343e8ac099a344cfa7b2d6b4b17,
  0xa79fa66922b9043ae4cd8a9eeb569b2c18ec14be2a42dee7e85692b7a8cd3dd5ec321653d55579eac728aa7ab295b2e1e0c5455427a8f551b048a8c5c091580a,
  0x14944c91275ea8395987b063624e8793d44ec369404509eaabd7cb0d5656d32568a915346d279915ac96125e4cb1c8aa0e62c3c7aabf1b23efd9188ac04c5142,
  0xe66c6c4dc2d1f6398723115a4a7a4f58287abe4550f57cf6aa879abf230f353692afc5513ad83c9133cd4260a0315107799634c8a7bcd073df17234d96919b55,
  0x2641ef598fa16b4a4e29cfd2d4cd95b0c20caaa2d8679a1619b0b8db1c3053693a161f
           ]) (by decide +kernel))
           (chk 9 4 2 2 6 21 (p512 [
  0x4eb3c569253d590f3bad245e96aaf3d69641c3ccbd8ac9c87bd59620ef530c6394ea7c543063e61bdd372314bc5961115a5aab4922ab99394943d5fa2c5da701,
  0x99579592f5734b1f75f1277d975565274ac7d0d356a5abe2eafb52d8e53e8e83907434a3a96adbed5593bfd0f0978f96a86a2ac78bd1eaa7bf4acac2c13d9162,
  0x4f56a51851b1e46a3c545e887638658f363c564697c9c79a5e6b94d6590d25f0342d0f47d6ab905ea965121532a4bfc63a5e859497fd15f6564a326c24f49508,
  0x47aa4e44b06064550322f0fa2afc0ff038a903b884494ef349eb245e1e15b8ba3efd43d3faa8c7d3c7f29c2dac6add84c0a1e85d64aa8faaca849fc7e46b55c8,
  0xf5fa6396acb42e4759878c1116578c360c5c8189eab225ca151bf59628446a1e81b05872324e3ce46878f348caf3d4cb0a525deb17519573f4f542d8212357bf,
  0xc8d4c7d6742d3dacd744f6926384cdf4a1819ee1967ebcd03939897f9610a355582639eeae9fabd1eeacd7d86b591835e2e246a7a06fd1aeb5456f299083d3c2,
  0x2a40c53a2efd0a7d350349d827ea8586112fd658bcab2fd40d7ea30f6859791963fd36a18ab1c30d36ad88fd65faf709eb04c759cf71fa81a9e8a8c77f9af794,
  0x30461c9ca38b8b6c561a85a841eaf31fac38ba1767127264c38bd557e25c32cbfacbf48a8a14d91540d275fa16454a52bc4545d1e65e4a9faa161b0409f79b06,
  0xa3f2f7dbf43fef216d97d3d5bac94f41e921eeb6d262e1177ea0e8a945b8d2559939272b4cb31c61a8b173fe5630c65c34c540d0b292468ab98f4f56d4630e4e,
  0x12e4caca454aa93e79a8479a2b6719679ad6962b689a9693
           ]) (by decide +kernel))
          )
         )
         (br 158
          (br 100
           (chk 8 4 2 1 4 16 (p512 [
  0x6e2e799f245e9a97893bf6468b091abdfa9f65c0444e9a4ba2e448cb1974b16a57a15ee1ee917c861c5d2317153596618d7274af8dbf4246fd2d5967ac3e02d1,
  0x57a2e3693bcc4fbec7ba1ec36b897c9c4dd2f79a171b4986baaa57c6d272aa8ba4ed319a57b0d2b42eae1ee8d8cc490b54b9f34514d41e2e91bf42d4d314a4bd,
  0xd2d56122e919649f6991741449e2e91c350ba495d23693b4caeb0c3dcfd2c323618cd3052769d9c5cd0dea5a50b59c58bec49d1b59d5e7da92d3428b68c1274,
  0xaf334348c315a8166d844d9f649d0f619a62bdee85b048b8c332c89bdc595a67dc9ec248aa4a49fa548851eb595c4af60997050597985fa0ea6c5cacc8d8612f,
  0x2a6
           ]) (by decide +kernel))
           (br 128
            (chk 9 4 2 2 5 18 (p512 [
  0x64b5658b0d6eb323065d872e571b0d2d6f55efb1718155e2f6b938ada96bd24ca5abc9bbec7d8ad2c2b99b8b583a3ca595b43555919f7272d27d932a4c6dfed3,
  0x61d9def492b226f1543ca6c1eb6a5abc456ce334fd83b2e4628aacb0cf33ee56554b95b4f52d25261b238d8cb296af30c7cb03558b82b90db098f20af52be962,
  0xc9d5dacb342f5ae93a0e49d1b10725cb9beab28b2f59a87ad4a695f534f3acbf646cb2b2a68c3879f629d5516945c3caec147b8f3155a6d6561ad94fa5af4618,
  0x571a2c5ebe159c0a1aa2cbd053e50b7d8d707add4a7cbd07beb12a688da1a81df42fd4a5697a3ca24b13e6923d4b6c542457ac4c9ec2181a69e7492044baf48a,
  0xe61dc45a502a296b0b879e6172669ee4554341ed6a9879ad6aa9ad0d5f8fd878b6c3e9b17a59177c84ba1a5661eb54560a15966c9d1b45503978b49ae2cef758,
  0x53e523878b52cea7a1f234be1622cb8ad4b10c0abac143cf791bd445d4f5bd37456fa2259a7baf5570c12f6bead4f79192e87abe36d724eaca067e96f169a2a4,
  0x1f0b16a82903aa90386a6e46c317a5654940cb393f59eb29babf6129e9ba7f4d919237fa5e2f4a6969526c72354d270cd91cbc97bfe1a3045ea4e57986b58b8f,
  0x87c14ff42d6a49c93c155f4565e2d281c3c7fa1682a1eb5083bd61e2e56b43958b520cb3adef51bc30486abe2a7b9ea1eb597ed6c454713fcf55b6c27ed2cbda,
  0x5c448d0bbeae2cda7c3414f673de468594940e5efb1597d8fb97ad682a2f2708ad25f6aaa4eff143829f27f94914a87bd5053fe2e525595ae4e2955f2f493a2e,
  0x3dc5491c0c81c2c8a91751ad652e06859aca28fd574cd2b221d175796f5c57b8155e3642c93879595a4acb3485ae607552e2454b5
            ]) (by decide +kernel))
            (chk 8 4 2 1 5 15 (p512 [
  0x96bd2b61acd7d90f49d1724f0d32c2e57d5a6922563cccf6864f69525ea21e7ba46518f786a55155eb0467460ad2c5226923054d29a91d8c8abce1aaad85a6f9,
  0xd27a92345506d1878c3454305498aa1e7b9a3236b826d2bac90a7a97ab4b0445d86f71ee2271f2f582a96791715e8ab45230fd8ad859622ad70ad65982136679,
  0xa79fab944d6b053044f8d1304bab587eb45263f6462bea5acaa4bf44f9597ea2a7ab04de2d65eeb2a4bf48ba3ef74188f97a831e49592b2b286a55063cb04aca,
  0x14b08b44dfa454fd47c95afc48e2acb578ac8cb3eec6fd28b0323e6599e7bcad520f35c52b81a2e8a915
            ]) (by decide +kernel))
           )
          )
          (br 138
           (br 172
            (chk 9 5 2 2 6 18 (p512 [
  0xc169a1f6b489b2fcb920e4d9f448972a1a9aad82bccb49f247d272936b828a4c152b47cfda9b0c8f8a1c7e0a819f35f103b0d1e8a48d8f4fcf92be5fd165f01,
  0xc761c8c668f2518cd698cba9f0f6185395a334c743beca329f0f52e8ef90bf568450f349509025c8a4c1c8fa92a70ad2e59b4769881136c35a58e19b1f11aaf6,
  0x91b0e0a2e4b6da4a79ae63d96286928fbecb0ab6699f74b23e2fc97142a731e925255b5e8fb5a44d9966f28c28d8257a7dae2bb1f5c8c597e2bd24a735c50ad2,
  0x46c5b4fa3ec7dad4a328563668a15764e28cc71a765c9d5af32c2991828daeabd17ac391851b0251da7c2adaf354ca39a679a7d2315321ca766aba5a95328d8e,
  0x285dc69614228582f391d246095a2d460ae59a7e84d2f4fd1fac529295a868a182bd8cf8fbecd35269b612e26985296319b6d625435aa7e50bcc9fa385ab3563,
  0x6040c95240982abd34a194fa6aa62b4a114371829531053f4fb4898
            ]) (by decide +kernel))
            (br 162
             (chk 8 4 2 2 5 18 (p512 [
  0xbcc365da48f926415a279ae48b95b32d5ea5be503a690514af9664b947d03af83d9873714b20ab8e3e56b3905a7b2d03a38a798ecb31e81a3eb094f5fd2e5f01,
  0xbca4da4606d652a1ecb0ff63e96b1afcb08fda5ac6c3b888f97f14927da76b1faa565a371720ebfa367da3eff1968dbe482a3ec716932d1f82a9643dfac3a982,
  0x6899b652969799acbb094b31c66905b19e6a5882bf4cdb8c5c79c8c7e882bf4cd95a3753a4be42055e50afa27c8749c698a5e1d9a6f21ea56589399b491fe7ca,
  0x31ccb40d5eb1c1430e0a5f9831748c2f6e22870f12ba6a2e1fb6753f0b71688af26ed1314f31fa5a8bd
             ]) (by decide +kernel))
             (br 164
              (chk 9 4 2 2 5 18 (p512 [
  0x6ab4b3aeb4728f650afb18c735d46829855d505a794f586caf37c85e98ef918e31c63bfcb98296a60d35a22c634c51b36ea58d5bcfc0429e66c06eb535963723,
  0xaf5095d5a60ac707daa74f50b3e82a2f5b097b18a79a750ac4a36bb2c31d5ba7a6e196adb26a12b59abf1690fa66a8483ba8cb284af29e0a40d7ec3a69855d46,
  0xd655d8b3e4b698b2fd37619f70120263e5620f01698d165c9ea62ae89a9ef940cf385d2c24f615a96db3967a9b4abaa0a19a9b046bce9e2065eb35f6bdb5cc18,
  0xd2b5d50122666e0ed22e66e4decf471fe59e6e40567b48ff4dd2751d4c4acff66a4f1719a40c15f2d30d35a58d6164eb69376b869bfcd77c8c132da235cd1656,
  0x9cdc144496259c95c5cc395e32e9ab8d1ec65e52ba7da467dfeb3cdd9a22c53a2e8917a30ea6dd543690ff66cdd862ea83da5894de4e0ca6094ecd2571319a27,
  0x38991269e7f8ff63a070518f0b26f1768afc79a0e22c54d425894d2f68efbc396b5fd4d0fb752f383b48a6decfb5ae6e284b529c3cac6539fe125122b4a70928,
  0x2e0651cf90ad26e8e33cfb68c4c535e625cfb68bfc7c90166d5341a6ec363c1431e8e0b77118ea391666927877f8fb0915089d22d3f44b360a414ff9b860c04c,
  0xd1a3889be61631c4359ecd32d0ba9bec8993651854a0ca3618c3658c330f1358df211347d5a9128e3ec97a78a715ea113a3cd4d1761c059a44c49aa4a30b6c33,
  0x66a1645d0bb3ad41fe65c059a3e4b120268da6ea27e263ccc132cc39fe638f6cd161a787fd36d37559c22d725e9466588f2d465e1d37638a333582f9051b05f2,
  0xff59cd124ef90a7a4e45f3ef9
              ]) (by decide +kernel))
              (chk 8 4 2 1 5 14 (p512 [
  0x8c0c31ccd82d5cb4d869e2e4cd28cc74dcfb0895861a688b97ddb4bcaaf4f29f0f6b8668933feb6f911fc397b91b3e97d84a7a8632e5653d9d605a6abda6c701,
  0x2f8114b66ac2a1da51f14b335a660a349799a8395a56d7ea15e8c71127c9052258263b0d1bab8bf4bccd30e97da5712f21f2336692361b2c5a4cb334fb919e6b,
  0xd8faca568639a7134df021fb4b3ec89b4d73610e21a9691f651ad49756982cd2b69b8f96693748d46828f9112b09a2c109bbc8b9336c2d33023e54282b1e3e2,
  0x49d0521e9be044bf020fad1bcda43ed
              ]) (by decide +kernel))
             )
            )
           )
           (chk 8 7 4 4 4 15 (p512 [
  0xd2cb97df460cd332e96aadc4a59236588ba4769698cb48cfd40c306c2d3ba92faad4c658f94bdf6aad1e4e48d1715a2b6c94dcd3619f655d2f30d7ecd7fc04a9,
  0xf65353f46e469b1978d971a5a246a4337531b4dac27bd8dae3cc7999a61df54d1fa2165e7b8a9c8cfd5753766c6e9e1a68183ab34b13895548d033ecb4a46bf2,
  0x2f53e96fd153a5a468996548c62d2da6304c57dc9c539ee939273f513448ad44d42224ba91291b88f73ed235a6c253d82b516946d5b8ba8e919173dca6a2e8d9,
  0xc747c811135765e66b0434e2e8d8d38991ba78c923f651a6c560bdc53a0e3fd63698a9e04ff9ba9e18634cd789c5d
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
  (br 91
(br 135
   (br 81
    (chk 9 4 2 2 5 19 (p512 [
  0xc6d656ebe8b8287d916c52d68d916a7142af95f8fa245ea2a4ec641127b22c3f3d7c8b92bf4f182a3afca590ead95b21d17051ee86a3657d0ea6be47ca765313,
  0xcfb42e3a3e4c38bc648d95e2031b52cc394857c6d1530e3a52df22070d18b1d3e5f63e51b91b5caf97a5ad5b8c972869314e54d2744e95f8b23ec5d2d5b0d14,
  0xc8da1622c5cd0c7b61b462a648cf71b398c3a5afc8f9031124aa5af92fc81a3696ca4b1668859f2a1344cd5791b216af3ec7dc0d1f252a3a172d5c90b3e5863,
  0x9728751df6531fab19263e59a2a51d2e460a3a5cc2d235e8f708d4b46d238f90b2e5f6a729e1d4c53355e509313365a3463a1a25ae3aaf3360647c7cb351d7da,
  0x4c51d1cc8b1ed1b2374f1314044c5a36b52e0a8d9318ea2e1a2892973d7cd0c86a2ea7a527ca3b5b25a1f285ae4c543bec9697a3dca53350e1f48939a9e42c68
    ]) (by decide +kernel))
    (br 73
     (chk 8 4 3 2 4 14 (p512 [
  0x1662c0c1416b316050a2ca1df21927c9aecd0af15e7b25c8966a145912e57986b5808f92aa7cd64f720305638c72bcb525c2e59641a568a8af53d3b94c15630b,
  0xba524acc747cad16c5495a57a2c8fa25863188f96afba9831d292159a61b2c8744cfba3be49f84acc50a2c929262c0a14595c848b34f727aaa8336ca23e5a94a,
  0x950fd3d8a742aa5722c439b35ae1ecacabe6bcad5e3f45c82f7eb2ca78d8a0a8ea6a0f03898cb41cfd20f2b19645a2695c6481a56b90b220f0363c05872919a6,
  0x2e6d6c340c659423ed9a6185f93b31105258a72b4fd5a98e89186819ec81a5d921b4b10db3f27e891969ba5cba8665fc36331d081ced62404b12d69dc0ca7668,
  0x3f458d4f4ee0254b34c926210c89809724c4aaa0f01
     ]) (by decide +kernel))
     (br 125
      (chk 7 3 2 1 4 13 (p512 [
  0x34b8894ee168b1a22da1a21b4b2c4f744c8eb1c2d8a72c4f77eaa65217a50b04b585889b1c33a9c609aec57c9164eca99ef1d21ccd3e4588752c59a8ec2d2e83,
  0x13d3b29e47e769735c9f40ca7a06898c132ebe4c56913a63c767616a54a522985a982852a45386a033bad91d14d0
      ]) (by decide +kernel))
      a_sub_0
     )
    )
   )
   (br 129
    (br 128
     (br 157
      (chk 8 3 2 2 6 14 (p512 [
  0x69d42fc86a0cad4589b7da247b88f27ead2e5163246b95a833eac59a3ec8e91d3ed223da2d3a162649130d08b3dd0b1d13f4d942fd2bb250aea3c1c90ce56b23,
  0x8bf25e32a6c846691d5a91d535f621683a3acd2e59290a832f063b3ade48448ac53657492de4ae9fac928f4d1372160821a83a6c908aa9f459f61f793535075,
  0x1067dd7d551fa5785ea0d9b1941c22d9a52afc579254e5829f93f29b254a6ab0b16755d6a3dcaf5ad4a19a57897295168326e7e4f4f7a6c746
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 20 (p512 [
  0x49f7298c8a1ac2b4a7e95c74afc65922cf198595f23a8ca56cd454972327da8caac2c8ea2a8ca16b55f93f5366e2d6b0a3f3f4548fcbc95a5297d3497c1e8345,
  0xf4c324cfb246a32327ea423ec91964bd4650bb6a3a2754a9b948fb4649bc2d1d23a85a251505a99337858c3af90c3242350ed73f45b5c2bea6a6e3a5a6522beb,
  0x4d4545793a33c8d96083c3c8c677d90b49891d1d462f4fb2c4cd2d4af32c8ad1d3f54ca994754d9a9ea7f6d28e1d6b30b22b1d0ce870e6a9a7e8ea8d36464892,
  0x97ab52aa8ca742e6ab219e857b24fba188b11695a6c958be1cc5b5c50b57d36b50bf17d9a554c94656a9d1198593691ad6af232aa91948e16b5a82a39fc7421d,
  0x6fb095c855e6399a7db24ab9fa7d99b550896695751afe9a5c4cd4a4bd2c32308fa25295559ab4d346695f15a08435555f95f54df657b348a84acfbafda52331,
  0x51828785a8232d4162c5f992a6a1e5e26cc641d3720f2546491abefd1fa3f4cda6afe524644de9b2950656c31967d89b5e94a8a9595852515f47c7ee1c58bdd3,
  0xa8fb5fd3413a892e536bd1165349d3a97acb0cb5ee4647e82495927dcbcb3aaa9296723ccb496322874d90ca4aaa86465239e8bfa6c2c65862ef675a6860a467,
  0x62d3f4d8fb51abe75112293157d9929098b3ec7b4
      ]) (by decide +kernel))
     )
     (br 140
      (chk 9 4 3 2 5 19 (p512 [
  0x6a730d85852a5296a84d131afd67864cfd2d25a41946cf19e7d92e938f945172668af334a964bf4abc348288b67ce4b8da5625c45ec8ccf162b899f053353b1d,
  0xc5fa2bc33562c110d58a173f2828915960a760a1069ca2c336ce295052e4af45882b049ea0ab521a82a42cd4dac452a0a66a76473b11238ad2868b9272a13446,
  0x6096b5159a514cd5655f474ec146094a4990b504baac65260d29506470d0b54e4a564d361a5576153964d1624c60a82589528b3ee5220c9b324a124d4109b64a,
  0x90651c4c669cc4fe26669828711655d256692e1f7475196a9b22a33541aca8ac3448aaa84cd174918a16accf959935927aa2a529f9824ad6b26eb3130a18aa7e,
  0xfcac8354cfcc904fa8ac38a99e28cc789a8459ed6afa5d2628c51a4c9b0e2439828b4fc284868993933d234fe8e6249fdad756893fa0d1562514338bf1728f45,
  0x74ae8a1364eb5cc930eb2152cd4ad632944c66a8ea28c119aa332cb91728b6794530ca0a42b90f27da3eacaa47da2c1e4b98999a45b3c44d5e518733f4a35c88,
  0x3252155458937325725793b4530c3ed462cf4
      ]) (by decide +kernel))
      a_sub_1
     )
    )
    (br 81
     (br 125
      (chk 9 5 2 2 5 15 (p512 [
  0x5fa96b349892d66ae64619b3927c3393f1b246a0a36536c701415fe4dd67119a2a7aa6d8c3f6de82a6eb3a6c2c6fd68a335f172ff8e8f746d5b3176752e5f1f,
  0x129114948e9ec1c04a7abf0d8db1cb292e305393f62652898c8d132725eca5015c85ac063a51ca3a3ab996bdcb193daaa32a091b27df29c8fd202a50c1275363,
  0x3fa781ed9b4919af97f89f2c64f8d18eaf6be1af9727243a528088526d975ed3c89b2f5f97c6c8994a6682754da4a8672246a0bfccd19a98af6021d65a4b63a1,
  0x13a4492658c649c95b8ca461f978551e49d8e8c1515010acd24a5a3cc5392928a91549a1ad729f1d9482e65289b15190373089e9d96bf4a48752757a25a5ea52,
  0x344a90c6869a36529a1af29869f32d0a726dfe89af429d824e858dd526434a6be51996b345089f454915e965525191398aa325fa384c6024e919b2af6464e501,
  0x123
      ]) (by decide +kernel))
      a_sub_2
     )
     (br 125
      a_sub_3
      a_sub_4
     )
    )
   )
  )
(br 157
   (br 129
    (br 103
     (chk 7 3 2 2 4 13 (p512 [
  0x6294b10478ee32d1aa441876b5458b51063463a94c652623c4a8c190a728324c8cc4d3efd2ba96a5e3347b21e322527b4be7227e8f1234a48747d1c97d9dfafb,
  0x3290a84b166a2c4fc4f98e2552ec12429499a63a850648448507191135cafd2611d48d7e2fc971de2c31529528cd2d56225d0750a0d1630a839cc341624b608f,
  0x4b58263957184bf51cc71f632831214659a63a4c5f9553cc41a7cbf4e5822
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0x43f359267dc9d7e9f1ea8ca1a3dcaf3d50d4994123291933010f76096a66c35364bd0d25280919436cea5a1d2325e9f459252532d04db352d94a830d639fb07,
  0x824d93b2108d41afed19324da4e17b01b4c648ccb5e6484f525c449f64bd363a52d4f23c5791e9b9196b066c760226ca12e45cad4cd3dc4da964225e33571823,
  0xac8f380d344063a33cfeae21a92a16296d2c133443642a08aaa6d8225ed2c71e620b2147575b49414869b5712986a3a4a493abcfc4e831b054d45c9e5ebf080a,
  0xa6cce12615c5a8fa9b24d2e294c920282a5292a336943857216879fbcece7b89f89d24d8ef33ded610e679384353d90bcc25de63cd8a7b9263ce036920a55682,
  0xd4b91387d352625df60c63db04af1a24e87b60a0c608c14e88f5a9a29713afb4d82189662a0c4ea6c5898268bec3ec7db15064dc3646c716264c9749a161fe85,
  0xbc3455d825a54b48e027acf64212ef3097799fe9d19a6491943583297ea6c3052e6286093a973586491f4d3043d63286a16973d8b12f47acb454a94449052752,
  0xcd80da53f8c8cd42c4ba7ef53262ae8325cfb9fc3652404275829cc64ff918c90ce7da94971673dd064bcfc5e99b238e88ca4a7bb0455de6498f355c9701246a,
  0x1013f68e4b0909a28357d4a4ba4c20de6af8c649a2c21e9655d3f2961a3cc9eab285e4c69e16b09495552528eb54e4
     ]) (by decide +kernel))
    )
    (br 135
     (br 133
      (chk 7 4 2 1 3 12 (p512 [
  0x4c15192fc58bd424e370107b80a0aaf668579eef9139a3a4c8cbcd6acb0ad66a967a8595e6b7e2c9368c8b14d7ba969c91935ca766be662b68f9345293060ac7,
  0x15c416634729ea39e6415ee4056a933ec3dd26d729e53e9a9c8b92b44
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0x99ee4a4f37d89d1751f3dcfb418f32fd12873d83b12a62a1c2c57e539ec8b10e2fcf619c7badb4c2733156d078ca0a23e96b3486bddf2cb19a8ca531b44d26c7,
  0x3b798f3b59ee8da2d0e56c689f2cb46c2baea12243828c11f48b345ea3344593147bd44a983054e8c12c482abc7a92a529f74b14a57afd4ef30ae15ca5588bf6,
  0xcb4995e91a2ed70e618c7aa9c2ba5cbf4187a95c3f1311fb2cfb4589d32f5541c52a7266a53310af3d4af4fa588f12c2bcf5465e621a58a3df68346ca682f9f6,
  0xab6b59397b10794a5a2f2508fe5f95ef74f58c98a7acbc7d6b17294ad35f7b8a6a8f55464aa9194f72ed33362ecb06733425ca1989922c56956e5219abd22df2,
  0xae26715c83b353e41c80a329f3cd5e19af54057f4fa394d41c7ead2a6dad7f0cd8ca036315e515a641d1966cf51f2021a666ca5264e519232cd4fd6c3ce0ea6,
  0xb3d8af152b8a7c932029aae2cd126b5a790720e7ca5218af92530db88d327d2380d5458a96828b1415a60fe8ca3cc5a7d0766849b357e4752d5acc48ea5a1a68,
  0x722e2528bb053f1ea829ef5bb58cd5169a45c931ec873dcb4d1c29582b1988c793e7b0aed18b132ea73dd1d07798a396a66bcdf6bf13a1fb1e23696ad56b4996,
  0x7eab31957d1c4363262c82a9dea20a7aa1d23272474b1566d69f1f256abeb63e5193ec5a5f34d56e7b273165549385320d3e8de5ed614c8313d5556329a1eff1,
  0x41a4c8e91e589e648d1dafa9e9f11e33a4654c8f5ad3ea7bdcaaa9e5acf38c88f3ee2623e3a09f31919014b47dcc54f13196c14c08f58cc7480c8d3e15b015c4,
  0x15c2b9179f08f3cdf65791d464cd
      ]) (by decide +kernel))
     )
     (br 99
      (chk 9 5 3 3 5 20 (p512 [
  0x1caaa829b89a32f932c7cae24fd57304bcc8539a094f305398ca5b0d699210c97c97e9b0a5539162fd2624d96698d34d99f0daf98b17586a0f4f58d5f32e471b,
  0x32a1315261ec8c86324c539a28e9eeae6b7984765a8ca4d963fc346167f96290a329311d19c4c90885aaac91e71949a270d5f89b07b26d8264bfca71394c6422,
  0x5359632e970d6990d24a86a5e435fed33357e2ab0520a869a7adb4c56d67525073db2e4622c8ebcc2c61a8720a11f0d2330545996cd7dc9c326324596a46464a,
  0xdf32f1a68c8cd82c7c2bd628e936628b1869f32365c848e8a952d9623b053ccff11979d2e421e647925464765359647eb70514d82a327c88f0ff5692a7bad8a5,
  0x9672ce9b68d1314e5787bc14a549a26bf0e63d86b5247b4984354a82c64bf79a5e16534a53e412a832b60a872ce1ec972330d5fc2c42cb5549a25350b528f742,
  0xc9ec8283dbfd5fbf833a6e5f1f13115b26ebea0c35ee89c75a619e294d718305799f32f15b138c83b162346624ea3222c7b2b6b11167f99acf869197cbcc9b91,
  0xa5a5aa533e1b2f474f979821df29499e671fe4bcc192a92136ff98c1497a2618267ce54b25d1621c9333ca95ad370d1ea579263d5ee17eb12a4c51929cbde1a7,
  0xf50831eda67db263a2b49b136d3344f991bdc498a59ea832fcce324b552c3057e5aa9ccf12e60a4a989314e8609ec98a929753c145894e6092956ca75347fb04,
  0x42cfb34e7226c21d69505a6f924cf54b6264e52d41d0b44cc911332526bf0877c8ad3249c95a8b29e1ad314a4799682bee523ecad3249c90565c35138f931434,
  0x4acc60a8e9193e5ea9d434304f94c61a7ab3c4a61a89b14a592d41d0b34df252cbf41d0d152aebe662
      ]) (by decide +kernel))
      b_sub_0
     )
    )
   )
   (br 140
    (br 99
     (br 151
      (chk 8 3 2 1 5 13 (p512 [
  0x251d4190892c050742eb22248724e9e5653522c45be50b434bfab2a7c8486c6dae4b52119a404b1379175b7aa3a2028ea5cd322a829eaf308f809ea86a1e4ecb,
  0x5d7f44d864745a57a86d2c6bdecd7271013ccf9909214058256d659c89b4e4509f25497e224b180a8d9a55c798d691a8c798de8b6b8f9454b11929333e271b20,
  0x9d2af6353dae5e50d21a80d6c14b4b20d3626da71f7a88b41cacc2d9b21061bce9e3054f7ca2623e2a626a5bd4f96994f13a83be4f590cb4798adb4d13479655,
  0x105272a0c4d5935cad91335e1642d67798f342d87572266ba9eab84dc4caca26c335a16bd09dac9a71f2b632b659189dac8
      ]) (by decide +kernel))
      b_sub_1
     )
     (br 83
      b_sub_2
      b_sub_3
     )
    )
    (br 144
     (br 129
      b_sub_4
      b_sub_5
     )
     (br 148
      b_sub_6
      b_sub_7
     )
    )
   )
  )
)

end OMA.W315_119_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.W315_119_H2_R1_H1.closed_to_goal
    OMA.W315_119_H2_R1_H1.init_r_bits
    OMA.W315_119_H2_R1_H1.init_b_bits
    OMA.W315_119_H2_R1_H1.main_closed
