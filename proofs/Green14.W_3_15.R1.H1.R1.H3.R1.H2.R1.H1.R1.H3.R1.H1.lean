import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H1`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H3_R1_H1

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 145 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hr104_hyp hr145_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr104 | hr119 | hr145 | hr217
    · dsimp only at hr104; subst hr104; exact hr104_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr145; subst hr145; exact hr145_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp

private def rootR : Nat := 0x2000000000000000002000000800100000000000000000000000000
private def rootB : Nat := 0x7ff400000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 145 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem a_sub_0 : ClosedState 218 (0x2000000000000000002200000800100002000000000000000000000, 0x420007ff400010000000000000000000000) :=
  (br 83
   (chk 8 3 1 1 4 15 (p512 [
  0xb0cfc3cf6064f622272b711d9ebcc34e7b117a9351e2f5504c194c84929fa1fb01a5a522070190b1c12280bd4fd224e61f29d4584053aa53f49126c80ca58ebf,
  0xf4f122d3e254358791ad6b3d4a56e40483a06954f44da7c53e02889faf369d2c4b8977f9422729da2301698d33c45a9a69587b5c474609fe64cee02789495093,
  0x80b4c33e02b52f4c5116b712a6291d80a223146b0819a5163c8d6b55b8cbc3d031e7013c5a622e9f1e6d308f4c46b5aaddfb3d16a496a63
   ]) (by decide +kernel))
   (br 103
    (chk 7 3 1 1 4 17 (p512 [
  0x38fd405464057f59ad8f135d173f53f20260a067edb67b53101101b6d4d8b290fd4b4c73289bad89e9ec444d52249c4aa9648936fd809013f4b52025aa45e29f,
  0x766b994ff0952d6be9da6e912773f10753cf11fa63a665a65d6e4214f81a76f19e88b56d3d5f881bf4484f180a94d751c7453d279fa929ca5a534c9a59270e66,
  0x16b0126afd1e28093b22c9ba
    ]) (by decide +kernel))
    (br 148
     (chk 7 3 2 2 4 13 (p512 [
  0x9548f11ae78a8c4f5ff21152bf628d33c4799ed533e53af520235d46404a392ab47c99244835bc48940dea146c19293921eb7628971ec8b92a51d4cf92fd3abd,
  0x9d25af12bcff3e480a1e819e2aca8caea5a24aaeb05f2bf1ff3d0b764a03214444a946254f12fd03488d32bcf39087b1a77754c3697e751ae8
     ]) (by decide +kernel))
     (chk 9 4 3 2 6 22 (p512 [
  0xf9215244ca5abfc1da65f84363cd6b64e4d34843256a9aa3a69c3c8ec0c9aa3a9091d81bfc9a94127cad7f9f681bc49d8cba76b1c45217aa62939417fbf67ac5,
  0x5a88a548392e3fd0f6b88f5b896a227e9e6d31fa9c9e66badcd74b15e3fd2a4c91610225a4e96bd4af3fd823cc433fd8ebf1397a9014745bbf5923d4437fc847,
  0xbd2f249df6fd5fa74a189bbd4afb78b731c92b5ca54a84b546f53fcd731e9624ac109557bf45794b2d5f88b294d727eff908f53ccbd2dc799ae35d6e6b23a3f6,
  0x2228baf4d71a6f323a92a2e7eb246b53ea9a3a799e98e16a659931d53435a96422d45e993551927fb1c8eb5d2a3e48b9e75513ecb1e6c718ed751845a06f5494,
  0xa929699e97ec111d7fa0664c84d62d49ecb4f1484aea516a7e9ea12e4335e9627afd4e52a5f8b53d4a30bd476b6d70aefb1466bd2c52afd13970f97aa5a1ae4a,
  0x94488ea4e6bbcc5a9fac9359494f53f5344f95ac990857bf49143cf12246b1e2d7112c74a91d254fb5f95c0db1d9096a3c454a2247d6d1219279cb448946f125,
  0x8c17adc324bdadb5c9ea6e4f4a335a3dea2f432edf43928f911e234f9ad90c3c4b91167a8e8c9909f26b11d6b9f63ecd75ba5435de634df2a35aa24568f3474c,
  0x210c19ea42b75a8b72975550ca0a763c5ae2fca35ba8783928b508f7a891184f15e8972f5923250745cacbe56ad31a341d2e25c5b28de2b74a9ac6b83ca5c632,
  0x5a645c3f6f06b96e7ca64bd3eabc4767a519f25fc9c1e26d3f67a234b7518ff90a5c9097e838bf7ca45ea444f335c7992d3d4bd2293e8ecf47c9e66ba8c3263b,
  0x7d3ec7aa932126ec11fab54e47e9ea8e897a589b1e2b74a879c76425f91d3d43c5395e98e88a55212feb64316e938c11fa755e86094678a064e
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_1 : ClosedState 218 (0x2000000000000000002200000800100000020000000000000000000, 0x87ff480002000000000000000000000) :=
  (br 99
   (chk 6 5 3 3 1 10 (p512 [
  0x1311018aa3a669ec3a9010a5496031d23afd3da52c919a216cd1331d8092f28d1142e2a21664c04eab72025f92a2bd2f32c2fe2a99be63a929faff
   ]) (by decide +kernel))
   (br 133
    (chk 8 5 3 3 5 13 (p512 [
  0x5224a119280c0cc15f89f0b72fd9a5199c775e903334669e26716a9f1f27a91251b2c2bafd5e5251d4449cad35b12260847af56a64c05ae1bc5e992d732d3b37,
  0xa6399ac8797e97cc5ea17ecd304af7c8bc93f43dea1ddf2b7518f510f7a94f8ecc5e2a70f5819823343e942892c4ce16acd3053e1d4588cd40cea67264a3658f,
  0xb5668cd2d546b116a2d6d290992a0a660ea92adcc919ab1879fe9794b1625b8bd6096b0f4bdead716e2c52f6b8a0a1ed73fe4a4846bb363a0ea5ec3d2f17e35c,
  0x1f487bd47aa5e52bc59a29466a2a35bc5115a9d448a1e2bd7a528295e27ccc59a11d7899c9894247af4889d56a8929e9f8f540cf916b1144a8c1d56a494f93d4,
  0xf115e60ccd211827891eb512181a1e
    ]) (by decide +kernel))
    (br 138
     (chk 8 4 2 2 5 14 (p512 [
  0x35287b1ea2de3a56bf47cb4d6215c60d6c6b29d3f110c129c4b18d111ed7a17b113fd6e2dcff8e866962d34f9173fca35294b32b3f3052f444a345dea3ede2d7,
  0xfcfb5b8a33ed2e34d4e40cc396e9729dfe40480d242553e18c6f5a8f950b2c4fafc174a57cade2eb1137698c64bca7b045a9d42e4af7e9828929d6e2b45bc0cd,
  0x17448f953adc9b86728d6e8194e3e4ff658b729c60d9a78be63a29d5aa522e45da62fdf62fcd63e4bf1f2a10bd8bb4c5fbed1253a7c7d866a927ad54ce146b52,
  0x1372fc37c5c4b97e6b12e7f97e2b66f8ba243592e318f69d22ea71fe3e4ff2fc7ca8cd613caf12e5799c6691e52d5ef9202b1947
     ]) (by decide +kernel))
     (br 83
      (chk 8 5 2 2 4 13 (p512 [
  0xf16a5e8b79fa5ec980933404f17f8f52f4af3fe2e3261e16297887ad4a927f394867af588b5c6b99a3242bdff03335ea888cd34c66e45f24fc7ca8caf34de329,
  0x7ac055b4f5e6d30f57e9e2b7bc9ac8b92a8e8b53356e325a622ebf2dccd4c86099a5aa5e7fadcd37e8c9788afb2f0f45c43c957aafc3e4fd51a76b799cc44f52,
  0xd31a71d3347993d819015057a5151d888d357bf469a225797eadbe4495fa7c8f38b8a7ab699a2ef3698c127a80a8d6e4449ebd4f945c29e
      ]) (by decide +kernel))
      (br 78
       (chk 7 4 2 2 5 11 (p512 [
  0x99feb13264a17af33263a284359bd291ec1ede651a1eb17a87b78b5c9ea669b86f5f8ee6586f15c7fb2c78b4c2b8c7338b8ad92e21947010af3317a7aca5aea5,
  0x770bd3bbcc7e86692a7b5e837bf5290e30158a5c1a6b11bcc979afccb19632d5e4797e2b66f5e87fbf50f334a48ae5f9bc6358c5c588c99687
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 18 (p512 [
  0xc8d799b348ea0245d96999116ba8c56e7a998792854640606af7a8799f2a2a428c90140ca17ab365234cfd1a67b2668b835c0c9f6b8cd69bcc32dfa80bfd52b1,
  0x1966c9492bfe0216acd0c0996a4cdda619aaf524a4ad56e3f62f337c8752b495262b505ca97557ea7301888614cca5b2c8e88b326030343c4845c9499eadde67,
  0x88a8c7faa481afd12a526e9d935265fe648c95793726ebd32c669973b2429da6f179986b35c8e9a65faf48eb247ec5c9c899ced73525e634d935506b6b9391e5,
  0x10c6997e7da266e3cc3d9123706b64a22af6ba7c3e4a94b8fb788f53364225c8e9e6b7182bf0ce5faa42fcd7609e2a31527c93b8bb34d606b35de67c996cd1e6,
  0x56e43d922dd1710a895e84a90ab734c5b8f6369d47d91e92a25fa4955a991961ace6878f31f6c12decdc3865cec9ea42f517a7cb3447c962e1a67d3ec5b97e57,
  0x505bcccaf6ba54c5c9512bd0cb0f6d34b9251a6474ff5b92a891fa819a66b5a9255686b35cfb4747eafc78a5a6bd2c5ac855e0bf7aa4a7554b245fa2e6b8c13c,
  0xa98f61c4bde6d70a37c87b1cc8f609fa78adc69982a5bfcbf0a9a833d669fa3f64b173592d3f51d10d170c6398914751e6b2fc536728ba5215ed745cb7358baf,
  0xb4a665cbe5e6205113e5466b04a4fd359128d799f325282488cd4b90328ccd449594bd03889e232dfe7cc743786f8b93335de61bcfb5f821b35033c65e35cfb4,
  0x12966a347ac44ff16a7a8b52e4bf256227f87a92acd7ca24669fa1ea8d3043f682b52729fa82
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_2 : ClosedState 218 (0x2000000000000000002200002800100000000000000000000000000, 0x7ff400002020200000000000000000) :=
  (br 83
   (chk 8 4 2 1 5 14 (p512 [
  0x1207297a89135c3069eb70d73d69f258085bb04d320294ae499a529149df2a30815f86e87901494fd1fa46b148eb5d8e3f4d73d4bf2f5463fc7eb1c732e5527b,
  0xd9cc7ca2e6b8d7978fd28503a78511ea9a9fac1324bf1fab90fd2fdea6f4c95b4a5333e5175294b2e4a5589ac8189ec3d72938c10735b92f235333d17b331aeb,
  0xd714d2740c49c5380a7aadd2c81cbc4890113c8e9ea534b8a53792c4a97e27c5331429cf45c9924fc84bf242a51
   ]) (by decide +kernel))
   (chk 9 5 3 2 5 16 (p512 [
  0xba4e49dae0b6431ae22a312e122bd3d5ae359ed3a294d734697ab66b96c2767f9ae43698d63f57e7b1112b6f92f5a6879fa1f4971e4fb43d6ea3588fd4959e9f,
  0x4cbf448a799c97152895b88bb34732fc8099a9e96c35c6eb797e4e4d32fe2e2fe1e34e4ea306e239ae7b0ee1dc92398d6b76296f0a6ad98c87a4e9796c698bd9,
  0x7da2287a0663b14cf948fd0ee889fa5f284d740c56daef519a7e9421fa5f7ad3d62b72b6cf97ec18ae998b62fcd71a65f90cf625e9749cbf358c11ec2557a54b,
  0xcf0fd1facd3599e112678cd484b67dcdc469225e92da0a934f19e35cfe025253f2247a892c51facf2031d9e84b59a609ac80a5a8e9fac533e6614f62cd6cd202,
  0xe2f8cd3f503358c72b74535cb53d4c61ead73da8d624045f49c949bc5895c324995c95a3fe6652945295623d65256c57639ecbf4ea5c9f92e6098e93927495fa,
  0xea4a7eb1c7aa064cd0163a3d62a30d32b4bd18ea53d85298b56da6a332451afcd628d125bc5ea922e4ffa294a6b1218e97731dfa7c8c72fcf9a29ecb53d431da,
  0x728ca22222c72fdf29d529112fd1743cada66f917e63bf4609fa5e97e17e7717d8a3f45b44c04938f64cd8e3d5ae5fa7532474445038ea4a235031ddead71338,
  0x25b0143c4ecf7332029986b3151ead9013143d85f375f85f43c66be4669825f81c59a92cb58a17ec72d493c0d13012023d4c1949
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_3 : ClosedState 218 (0x2000000000000000002200000800100000080000000000000000000, 0x27ff400002020000000000000000000) :=
  (br 105
   (chk 8 4 2 2 4 14 (p512 [
  0x92d59215ccd0b64bbfdfa15ccd222a522a4555f99c5c0bc5729a5c0cd6595d5ea7d6c25c9df2b10c62590f528b64493b1623b4bc56d5f53d151d9cc9996df2a7,
  0xccc514fb7a671711262a5c2bcaf5b0ae16cafadc9c01caf16d8a0af2747a75f23c4bc9421d54f8eaaaf91f2a48af1152c542188acce2e32c8aa4b412931d7f8a,
  0x277cb1449cb64ce2e2be22266794bc80a555b6487fbd54a4dc92a3a49c57478fa3dc04b7a9eadccdf29d2b605f5b9393314d2e4ccf13f62e1ea57d6e222bf834,
  0xa4c5d110bd669825a91792be417ad723ca9305ea92a2488a5e4b52a27a216b64310a7ea6e8bccc4a946f15e87a90c574450f5285f95c61ca7330875b2b62ba5f,
  0x46539272
   ]) (by decide +kernel))
   (chk 9 4 2 1 4 21 (p512 [
  0xd51b3c7894f3c47894e0e9ba1e5783d4bef743c2f5eabf33c8e97f07039bd4cfc3d3ca793287abc788f1a798257b2c33ce62dccf4469e3c59632cb557cdd470b,
  0xaa53dd2e25c3c4a92f666fd44460c043c4ce4bc544f4d645a0e2f60222cc131a4490a95962237d49445aba9e983274749a852b065a6597af1034afe3a6097af,
  0x7d9e27bbe47e9ee3d51d5aa1f11519411233d48492bc433602a092252ccd3c62af927a8a983111e25899a484c13360224ef1294cd9ebfd96af35c172737b9371,
  0xac45c961214e6454b732cc15e8c17cbd443cc17c95f31439b050f5b90165a9622a317e2fcf71ee730e67e9ee22d4f5fc45467f9eca7202629627b83e9ac45a1e,
  0xd7e938bd25a5eb34629ef3117aa4c7439bd417c8980ac63f562cb03b97ab97b9013d5154e90145512182f53358abf1ee3dcbd3f4ef277c8255fa5a9ac7ca745b,
  0x854a97808a7a76f12c466962f90bf17998b71428b9f2cd3c4669e29d19a9b96f2664e8b22e1f6ee939333a8f9445124453a978ab2c5b98a4e9627b8fd4053753,
  0x2121a44fd112234a5334d629aa445d9a7893983a743364e60848b34f12deb67eb068b29283982459e21ea5b22caf0f0f9669821f26b22c5e94c33325ea2fc6b4,
  0x4718cff03f9396ebf19a1
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_4 : ClosedState 218 (0x2000000000000000002200000800100000000000000000000000000, 0x27ff4000020a0000000000000000000) :=
  (br 105
   (chk 9 5 2 2 5 17 (p512 [
  0x92853b0de4549ed253b3d86f2069d9edfaff0f619b354744294315a489d4dd7a18e7b9dbe46494a5186320233993492f4d71715e5287cabc69294d73dc452eb1,
  0xe54ea518a7e8c62587ea14cd22a7e87d1dd029d2a466a2aa513731df288a2a993d8cd3f4978ee6f3254e45c578998d75f4bcf61dca73783e9be4ef95187ec0d4,
  0x7ca07111150f6318c190bd464be52e5dc5ec1cad57bfc7c947176286323a7cabcbf32c9b9ae3e4cd4852e638bd519ec4b947171e27c89728e2a6f4e8ac8de97b,
  0x82b97a8f107579fe7ea066b9ac789f2954e8af2a43aa770127650a76427b1fa40456b14c7174b83b1ae5c96a6b18a9753b245e9150954ba6e6b91e7cb2464915,
  0xe974de235b137afa5e18735cd6977fa2f3326624b0126635cffad91735cf444883a6ec52b4f721579964049e9ad4b0af3595c9e9424a8a15495a0eb3d254a980,
  0x889ecff080c5c7b5186f3347b35ca78c637a8c4891d3d62aa14b8d73e4afa96ff45d5e6b0a13584b9ad5e6597e0f6af28c4c53a5797f274ddf21a
   ]) (by decide +kernel))
   (br 125
    (chk 8 7 4 4 5 15 (p512 [
  0x74787b0cf4ceaa9aae422a65b1ca9192af8ea4f012722fe2af9057c556e3790acd0b5c1a420ea4cb1cb766bfd1623a6bc04938af266c78ea6a56be48baf546b1,
  0xcd5495a4055e06b65c04cf31bfd6e8b0c514f359ef015b893b344056e8918e9d24e3363a56b15f20cd809aeb70f98096e6f2629395ef78ba8c5b9fa3fc67c0cc,
  0x6b063c84f75c982cf2fcde1acf9324cf115528c766d2431cc92babdfe1e266a625c8cf1ac47023c04f9528dcc74f40c404c519a90d7c0beb74f3dc66af23a454,
  0xce938c73d4be026784bd9e57adcbd1ae068f14f679f25ba5c3199e818534b98e5f8c957a743f4f73e58e31c4063a18e4ba34817ea2ab909b98f1d45602a5678,
  0x3fc7fa7a48a72244a9
    ]) (by decide +kernel))
    (br 87
     (chk 8 3 2 2 5 15 (p512 [
  0x1d375eafcd73d82157b0129a8597b1d35c3d53d809228e91d7c9aef117a7e9ae22d6a3e5e30f091115f243c917a9ae4cd218ea856e1ee1e30135cd6b712e2ea3,
  0xb5294c98086b12a509928195d62ff45845cc95894b5b42c87813af99b9badc4b0fd335623253a404285fa3bc5d273598c7fa1703478214d681c052ecb1ec1454,
  0x4fd63b9adc475017f8c62c47aa649140d6e45d0b12d4860299a16b5528b5324af9f252c0478c54358951e4c95898caac0c5b8
     ]) (by decide +kernel))
     (br 99
      (chk 6 5 2 2 4 11 (p512 [
  0x3379154048a8b72fe027ed6dfe888b74452e05f52a16f94453347b2c29d0b1ec88ae44e8f6217291ed1a4ba95f22959e0ec444774f2842d9fa0ed2e5097d6ea3,
  0x119122c4948ea4
      ]) (by decide +kernel))
      (br 81
       (chk 9 5 2 2 6 16 (p512 [
  0xf378cd222b1c75391733de028e9fa5f5b8969391d67ac43151560a062ee4cb05ea06ba9a97030b54be2a13252a22c52d65a27e96a4f038e93f4e52d92c059ed7,
  0x992da9c334b652b14428b93b8b63b8790327e2956a2f59b010e65397240d212f59efd27a87a6e17aa540ca167bc48786701e2a4b6664b602f98eadc3f4370be8,
  0x2f8c52a59a1ac891134f5ca96023c44dd7a94867889f256d113e4bef50737aac68c8a71ade25a8a73142f5ea8a96b017c85ea5a738bb36720ee892fc224f6214,
  0xa16678f733d7b5bb1844c2c4bc449b9ecf90d625c8d2d6227c97c16cd62f437a181baf5297c949315438bb341aeaa2f5e23c8a69ac894bae45e9f2888f70ec6b,
  0x1f2cb18c4a5165097a17a206bf2f51a4bbf4f18eb3c8e8f126e46c9d258090132ccf4750b444f15e81ae028e9966f7ca94398539ee735e9ec7c90b6299e22a7b,
  0x4043dec6808e6f9
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 16 (p512 [
  0x4223ab5284866b48849d3b2de5a6b52b3c5f8fd0b65cb3d7a889f233c348cd2e4866b19a1ba2d6e284a92b4cd4c82facf3e4b735903335170152c547ea752ecb,
  0x273fd524045894ab52859b171325293b0b7175893a85c3d1e14a6b3e43e59a489115495a1d54a0f12f86e6b19a06b7135325fa1013f51ab5264ad8e97a0755a9,
  0xaa5e3155b8375bc4f19760d292c6adcbdfeb7abe5be768b0ae5fc3c4ae8bad835c75034bc3c55260c0415d524753afd67c9c2c46f2ddfa7c8ce81a173712a509,
  0x1524899e528b1668b5324cf444fd3c46f4f1927c892aa4a58099e1eb0133d035a867cf5faff2e665ede9b901294cd31cec33d115480c6677e99a7d50d6a11da1,
  0x592474c927afd7f8cf3fc7a922a933485bdc5b992334cafc6488f528fa5c8178f57fe2d735b9152425a8ff3ebd4b95fac47c8b19fe2a49d938ee49e6efd6791d,
  0xc839fa4853d8e842d3e161026b2448d32478a965ea733ebb9ee4dccea5abe57c3b9d8cd0dc97cf50bb1811a5e67e2dfeb708a972fd8ea520b58eb3d0b5b8f527,
  0x474812648e92f4f51d80a2aa513d8ebf
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_0 : ClosedState 218 (0x200000000000000000a000000800120000000000000000000000000, 0x2400007ff480000000000000000000000000) :=
  (br 148
   (chk 7 4 3 2 5 13 (p512 [
  0x94d328d0a34caf51d32cd4f60a2bca313d5355e4ec0deab114380866ac60aad1a61ad2e3054a4c95a4451751860cd49eb3464bc488a2ef54e8ff26a82b4d62bd,
  0x28c699e2a9192798f140e7af512254b346698e27a96b34d63aa9425aa5808ab3cdea9d2869cac21a6a91991
   ]) (by decide +kernel))
   (br 153
    (chk 8 3 2 2 4 12 (p512 [
  0x4d629f4162ebd0ca54a42324b0a3cb97e832c1457992fd0f16095f35808aaa8ad79222ceced654d4d62e98bf4cd4e93d4dc3c5054595f01132a697a87a763ac3,
  0x9150572564cd1a71d4ec05e69f0cd3c53d8095a34c8ca75923344e8fc977982fa742c5a64b8c94e96c1eacd4e9ac64d6287a8d3e2b2a0c0458bcc5c8f54e8a33,
  0xc923a21d728f08f58b1ccc8c748a9602244b116266a3b01202988874bbd53af31a64044ebc45153a226824b922fd122a7a7283c3d92142cd34c3f582669a69d0,
  0x19a81b32654c4d325f010a5579a625d0334d2127af1808af2453ac914d58cc73328b478
    ]) (by decide +kernel))
    (chk 9 5 2 2 5 18 (p512 [
  0xfea29b49998c1482af482c74a09e6262d33fe0a5ea024063b031e67fac227caf585477ea3acd101484a0c3dfa3cd054c547819172bc9f6690f5e8bd51bd67ab1,
  0x8734c8293b31a2af47e97a4659a19abd26586192af30d571d19a818b5336822d57af5a3919242ff1fe9b93a5aa2d0f28c51e2e4594687d043ce8a5c8b580a1e1,
  0xaf2ded39d866c846b978c3324c6a5e7ec84b08fdadd766a0b1af4f3b7ab6fd9c8b18d6242aea8acd40f32574ad33466cc50169c141458679bf45190fa5955829,
  0x94687af4305fa3261ec39aa744667a56505909495a65a0ea4856a66dbe1e25f4714996d053d818cd3cd474450563a94159aaa32fdb791d5bd21a18cd3f48e9fa,
  0xe3bb0c829fa88a7d1751af4799112d4917e99a7a919161518b93d69697c444e5fb595e963334bd18e7e9d47f9e6f51fe79992b58e9494e441edef31a68eb244b,
  0x331d56ff17255946304a343e0a2bc9120aa96690f4153556b0c21d221d53e4c95a1ad6a27c2daacf18784f5a6ab2b60656c78a7cad0d33c55b35aad2e17d6711,
  0x91121d4975a95d05f1d51a83a226b22283a2496a42b0982639960a282ac85b27cc7a78c7a1dbc3a98f477991d56aac1d53e4c92126475ad8d61ac3051a5a95ad,
  0x45dbd3eb931c11eaf7ea1e10aaf2d512c
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_1 : ClosedState 218 (0x200000000000000000a000000800100002000000000000000000000, 0x20002000007ff420000000000000000000000000) :=
  (br 103
   (chk 8 3 2 1 4 14 (p512 [
  0x74889e20b3d4c5072869ca9a45ec241d839ad6c16cc9405227aa234b7e850d7b44546c18a8b79014c522fd5a8c13151d32ac1bf4a1c558e2856760d9341e072d,
  0x9e5a922f111123c54d75188b14c789828f049b3a8d2ef511d516b28288fa3ac64f6ce594b10c751a0f1703062b062a7a84fa0e9cd351d788f551d0781a841eb0,
  0x28c22d46c314b5aae4a190552b1c29c977ea02286c363b05071326094d13afd838a1a0efd14e83b04a1a2a9d4589aa4298c1d390
   ]) (by decide +kernel))
   (br 138
    (chk 8 4 3 2 6 11 (p512 [
  0x77c90141456e86fd202a1b0586297432f6c34158e1867cd0d3729610d46c718eb511d7ca0ad35893f404af4dc2924ec05469bb4c1ada6b5326a190657b057b11,
  0x9f2b53ac3518af22d1efd0ff3e58a5a9433e5ea29b053e4f5968c52744a519829fe7c93447a86618af375094729c8cbf54d1ead35eb0452da65f8add2c51afcd,
  0x274789fe82a84bd1215798e2855a2bcf54c96f51c3f2bc51d5ec717362962464
    ]) (by decide +kernel))
    (br 83
     (chk 7 2 1 1 4 16 (p512 [
  0x615b7ca02d335d3a56cc360c3c828c1619e7031428190160bf4315fa81afc5ec9884b474060a8e9fa4d52918b5b504c1b174f11180d2e0e44451d01c5c7686c7,
  0x9218ec449ea9a52c9d486224463a89bd48ea9a888f54a549ad89d536970723a2dec57aa844e97a23c4ea03072b5a66bbc4414f541d1d1077ca0b5b6992e7898,
  0x4744056a9
     ]) (by decide +kernel))
     (br 88
      (chk 8 4 2 2 5 13 (p512 [
  0xca1af62723f4af5197cbf23eb623a6398694c1c69bcc8f2b851b1cf32fcd3a383ccd33891e575ac3c8397328d076397e3cd1d3d483ca4a3c59477d9473ed1f03,
  0x149ca0aaea5311adb4c57af641c43abd43ad83f5218ea6a57c05292bb1c8e83ccea45c460a9c8adabca915e459b457afdfa10e6195efd20aa19e643638af7ad1,
  0x28aaf22c57917011fea0cf41ac9957afc41d393ccd62a535948f34f54d444a2e5e964047ca8aa7c1d4d4
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 18 (p512 [
  0x1a7279d1c579af618fd5f95d4b51d69843b0c7eafd7b11808f950d213c45154660ce4a6c1d1107cc1d434465a28e6abd1e66b97ef5202aca8a4ca227cab6529d,
  0xe29907cd2cd62b98e31e06f323a2da86ad8772bab496aba41e6aaca061acc35eb047f98643c957ca7aac95b1ad7b3923a40cca5e9173257e63bf46497a47559a,
  0xc91f2bf31d4d1867fa64adaf5fa34cfd51d3d8e8c13fc7eafcd71827e9e63e6973d1e7477a94b3ccc73d42c8fd3e4bfb092d3d6975b888ff3e4909f2a36742b9,
  0xab2bd242a9a1e8bab27dcd6722bc132af304ea8786b5ec9aa735bb38c99e8af908a350e96c31468394764848912af4fd7abf3cdfb0126a4b5927f878a7b357c8,
  0xa9b9eac1889692d27ad2cc7155a5c3d0309691690e2da681bce8e474c5414d71870f18a2bcf18eb1c839ae864f4486ba9e9aef525ac525aad12a6b911968f59e,
  0x64b490b1257639495a478cd45fcb43598e4b6b69bb0eb4a934f146c4aa65fd043c65a2c32dad97e6395b4b839052b262d5b40cd6b51ea8e8a0b4d0f96aa452e5,
  0x95532066b96aba9093e25a82ab463b05e28e8f315c5195e1462d1bcdac32268e9865951135afdfa0752850335a2629ab6d315e60afdeb470506de9be2c5315da,
  0xe43250f8392d56896b4d053c55d5495d5364225aae8f335c14829f2aea6f3560ca42b8d3799433cd8217af93d47ca26d39c8ff40ca35049ba06bf7ecf4a696a5,
  0x2669e27e5b0712d83a861a6f13e4aead0f5484a11ae0a8b9f2c11527e96a4152115afdb08d327c6ba5983110ca2bcf53262644d1d4861e575591e26b5e85988c,
  0x2c71d4b5311136195c909ac34e6a3f47ec84f1bc8a3
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_2 : ClosedState 218 (0x200000000000000000a000000800100000000000000000000000000, 0x20002000007ff420002000000000000000000000) :=
  (br 125
   (chk 9 4 2 2 5 16 (p512 [
  0xa8fd454f958d0cae5248f14979a8e668b0af7b98a404b3b0c8b224b1325723258e0ce298a321cdac32068b4e8a5608c319266946618bc6b1870319251cce5ebf,
  0xb17ea068e9b462a24c119a8ba3a60be6722528ab0c51ccc224e64395d8e17ac12b5aeaf1827e905519494b41f8eea325a649e743a3919474f94b4c91fa3fe3a8,
  0x7ca8d869f2422d94645d1d809294de0a315151ee8cd143ea3aa2a74359428f28a7b93a476426d7e8a326e94c14519fb0113ea69e289608a0bf4ff4b51d085264,
  0xc1650c7740c37475183bcb51e182f314979a8e66c70bd608c530505519e61227e9ac2b4fd9ea429d314a91492986b04d6364cce978c92dbdc304d61ad1db38f1,
  0xd39ab47b862ab60a0bdf2a320b2f0f782c0d0e2549d19a968eea312f10338a8e02508a340d3a3f5626b15d1ec302c52e5751e8622af94a50514a5698a0fc7740,
  0x2c4509729bbcc7b8d68191d16235e0a8ea84f93b84ecb4339b466ac6298751429
   ]) (by decide +kernel))
   (br 165
    (chk 9 3 2 1 5 17 (p512 [
  0xe10769bd451d3169947405137e894a82d32c5eb111a67ea8498c3c4584617294bd462b1a9ea645cac5a66b5381f885539f212d2e07e96a8c51a7d9a6b31daef3,
  0x5854882b3562294b1232268debd4e9ad2e4b45560258e2d1329266a0333638b64449691e445131ea89d14c7518ff0694bd6a56a0ca34bbf59e28422d225cb3d3,
  0xb1ec2fd1437b931263531eeadd85fa50df234c51ca553808cf63cb440686cb9015250f2d8bbd0d16525434a6b65c56356cc7a7c55871107e0fc8093a4c9dcb13,
  0x6999f0706b6797e908898b580a1c83946324e628d8e31549147134fa2da634c8b1167baa4c743d211316bd4135864d6d65a28c52a4831ee404d645a748f28e80,
  0xc7c94658c1462bfcd6504a99e27fc641ae2a28cd316ccd829febd52408b3dcc7336cb054d602a0a932d61cbc266ff3dcf907fa1d5e5193558c047f96280a2cc9,
  0x34f94fc82a2e737b8f74599eada18add0c7fa0b192864c48ad94a19065b7eaf4828ff22d82af22a569ee226bd505fb2da6b0c969ea5eb4c4f8c94b60a4cdfe35,
  0x39935163210127c80e05467b9ac89a03615e94723c9ea02ad9ef619684520315485130d64559e87a2ca0880aab154c57a44cc95550196bf43c5013f4c753882b,
  0x2f49f43c27cd6c135c589ae67ab46
    ]) (by decide +kernel))
    (br 173
     (br 53
      (chk 9 3 2 2 5 18 (p512 [
  0x328a7bc448e94688a5a25b07446028aa9ad323a8a87f8f288ce49120ea7a331d7ea8483a2a4f515485fe4b62e4e63af16190701f58ab3be672a3b0c69b5e26af,
  0x214d54611b0586cf0a7829052642f622f929220b69a995d94d9d861f28b99ea322e7ba7c679a69789b5c4047caf4a50f95e96311438a2c650128c9999a7bc1d4,
  0x118086f44505539015194514e8ec1d2f1a622b112850e47a2c34cee8a99aa3618d35fac47e8731e27bc1cb09ef2f04978916509ee3dca111e8b1fa8c7e9ee5e9,
  0xf0537a8e3ac312e29d5d445862f4bf9468ba22c3a3c4c23c232a4bd2748294222a913991696b04439ef2f05b485ef1117a548f10ce88a2c7e3b99aa361a7c1dd,
  0x52fa38b0a8f2d4a5498888f29c2f54e96946f91fa34e031120288c6672132772925ea9c399423ba3c485a647c44a38fd1e32f51ec29a8284ee1faf43f4cd34ef,
  0xa7444ff0fc41c991f8ee1e2a11bca54b8914e4770fd46bd302968bd828fd25b4f41d49b192d19a305f28ba8c96aa422c8f83a5ea58085957a96bf
      ]) (by decide +kernel))
      (chk 8 4 2 2 5 20 (p512 [
  0x8c158630c7c986f716f4eb147aca623131131228abe48a932a6c748a9fa60c4480962ff6193eaf0b63c5428890528a4e90afd5f83054242bc5114791d525fecf,
  0xad30d382a42195fbaf1fac110121d7e6091e314f94f9ef1588b0c294c99795a82a0e20f495886994a4f9eaf929cbf5187710e9498aa11f218ea17eb2441c2fb,
  0xa12c60a1630528e94dcd498c8a13f5057f9211a67fa8ea113a62a8f2d8e90520a78d0c31e0a7fcbc9684669b053e5428f2fc274b18ca3afd8a8c528afd23a516,
  0x7c8ad21cff64cbc7fc1c25e83d25f264a0ab1097648a5588f54bca4a8af92c53f112864e5fa5698a1129797ef759d3129e1da52c518a8f078a9e9b90cf762a52,
  0x18264ce41f9494b4a5
      ]) (by decide +kernel))
     )
     (chk 7 5 2 2 3 14 (p512 [
  0xa515338396f5194797bdc3f4c120efe3f5114785fc446b535464f56197c54446629ea327f832ae4ff20a7ea0f0f5243f5422d65acd63bcc5bcbfa72a33ce7f13,
  0x526b518f12933397b1497a924fc88d1d33329224cd293c542525fe9d1617ea0a8785118e66c06823f5feb12229f911a29fe1ac294d6a121483525e220d8ecf1f,
  0x4e4fd4b51152431d3294d1c9989523acd4451e51c47a
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_3 : ClosedState 218 (0x2000000000000000002040000800100002000000000000000000000, 0xc2000007ff400000000000000000000000000) :=
  (br 81
   (chk 9 4 3 2 5 18 (p512 [
  0xd4889140445ac629ea59fc7431d231367adc7a8a0d6c8fb1df2484b3962f928e9fc149fa3ec721ea7ad6223149d2bc639e31f51e866790523a7cbc4cf4fd6ed7,
  0x3a63a647aa8b031f20b4c743e2643cfd31e3a4760626f1145cf97aa25063170f40c6b18e2c22bd8e81d9d3d889f31d044b1e3a7aa2f4f80885a94693e4fd4e47,
  0x1245d451f2f52944163e65c75a62c49f13f81c759e19ea534d8e31c63c14b3b3d0f89a5c3e9165782797e7325c7b44860a94952167ca2c3d682a11f27ec7489a,
  0x525e20f1ada86431f6a19ad1f578b5295392457213e41abc6995eb95899e52ccb10f5b1e26b2971f202cf7a94b1a74d1ac60c45431e2cfa7c5c818829fab93d5,
  0xcfd578ad5ca821f282986c72e63a28ed310650a3ec7898c716a5cc45430c32e622a1c069e43d0311deab10a122c2fd3c569fa54a731d1fb1363b3c6089d7ea0a,
  0x9ddd6742c7e9857cb1e26052985f2c78eb146b2024f4bbacf133d672106c77e8f92954f13743bd62209cc3d6f7ca3ec72f63a40c56d868731e169d15a4454d50,
  0x1f24fa3a87b0c6388731cf988a94fd1a663a5434e0241ad46987abf44f97751ca6d32950e6386
   ]) (by decide +kernel))
   (br 161
    (chk 9 3 2 1 4 17 (p512 [
  0xebfc5ca434f8094f2dc53d9e5bc74af3fd134b863917134746399e655fe8ebf5019c8f916ea7c2ca2a9e61d675e8b750a9d1f878c716a29de2ad0af78addaf3f,
  0xd5053e4fd3fcc719e5bc4cafa59ae296c7414af2f4638c788a0a8bade1e53c5793b0f31d96971e28885b94ec131e563fcc72beaa18ef9444ccc85fa625494845,
  0x3dbe48b97e6baf48b97acb4e88716a608a92d4dea5adc61a167cb1c30d8e9d59c5ba9c2854e5b98ebf4587e96aaf0c53d5fa5aa2c45d969d196ad58c3c89867b,
  0xc735b93547d4b5160aaf5a87316e7eabcb50b6c15489142d1118685abd8e2728999647ad45b1eac11822d98ec5969171fb1d29439c445f98e6b863982871e495,
  0x57e39857c75459093919ea3ab685c76ce3e62659d132d84e91657bfc67a0d2b2027cd3c7ec4cd7a5b1c5c91761a266588fadc1f4a59e8895eb049aa3efd57821,
  0x10b4ad17554aac142d50f011965bbc4d71294e9163e
    ]) (by decide +kernel))
    (br 101
     (chk 9 3 2 2 5 18 (p512 [
  0xd8e8c30af61c5cc787869a1de29d0f21f29096e8bbd469c7503358f90c1a28f97aad48290f5c9ea951eabd21e8197a90a0b1d4481e69e8fc0c9b6791d33d3a97,
  0x2d4f14b579222f20dfe1ec834e49ca22a7c3c3fd62d38e89596b1c5489ecf14d7fa222bc9ca7a9aa42ff7e90b1a68189f23cdc819a67fa1d177a857404c718ef,
  0x3e68aa7b4cfd8b895a8e88a72af5bd2c34e2e5b8af254835a8a29eb17206b73a869c5d622544ae2eb10ae5b9113ebd51d7e857adcb128f179cc3c829f2528875,
  0x93f4912af10d66d28e7fadf1714a5744b4c7f8fd0877e9112fcc2955787a8af37548af3fd4f8b81e6066992a8710f175aac42068fbfcf5b3882abe8e2248f94d,
  0x11f7e84d94c96a0d6a2dd377a94a891053e56a52c045a83da22af083a3a1c475419ea42f511d889fefd448a797f1180c0c47ad23f44c9ae7a9082f51c2bc8a27,
  0xb5
     ]) (by decide +kernel))
     (br 91
      (chk 9 3 2 2 5 18 (p512 [
  0x658f111e22bcf1808fa54d3488afe3a08182a225fc765a17e43b148f22248a1e7eaee7d7a867bd4ff13f7ec749ec2c629ea4394ef99c8fb31487bd49ccb6268b,
  0x5e638987e95f054449f8aa829fa952063f5e2549e4314cf4a8d73944cb19033ca7f218ea5c888a525488b155e4050313257bf5fe172afa78a92bc90857bf6c22,
  0x1152e9e4e48fcfcc15252d89b1c7e8f92f67a62a428294a6795a18f0133ca09f3637f94d1e2b93fe9e52c62a0281a5a870f957a5a67a5488a53217a91f1ac8f9,
  0x982af1062185f9d48339c0d12484f112afd3587367aa4828610fb57a549fc15fe19e85cfd2d3c47e9f3058e87da72889faaf1fa57a22a2cfe424b4af20b3f23b,
  0x9493e56a3054b29679255058f8f51eaaf2d51d44dfa0af5e9faf535c8091f56d5e3d5833d2032144e730f1ea609e287a223f4c5cfd0f40e023f5391fa3ea9687,
  0x262dfa4f4c162d138fcfc9096a414f948506488d778d2c859397f852bd50512a8290190c756a3d4959f63f5222850689095448d23cb150157c0c4743e8f2c157,
  0x2827da0a314f53fe7afd0fd414ff4750b9e8c54052b4d0f94750b9ece43ed2b404c5415fa859114150b60c84bb86b4d945485e
      ]) (by decide +kernel))
      (chk 8 4 2 2 5 14 (p512 [
  0x94c5358bd314ad3c8752b52a97222608f9415723e5ea58e3aa76980daf930c4b8f25ac15a654c45ae3fc3f4c153a2c3c8829eb63819e226dfa1836345a5d9e8f,
  0xa4af1053fdfa80b1cb398682b4e07a70a72794510efd21f11182bbc1460d2c789fa4f61f17578b78fa1e4ff8087a94a80c44b23d4ff4fa1c889113f5f2571122,
  0x2546180b1e22d71864168a5264210ebd47ca0a56c71e27ca3b3f1fef57e8fd2a6809216095ad335c4ea3e96b1e7217a8fbe50150447cad7ca1642d8339879052,
  0x35a1c6f07fd9c6b4380fe8e87a1c6fc5947a5b4c4585757852cfd0f60afc7e98a1f6c32de9bbe50b8894f2172b4a6064854742e72c7206398ff638c745a9c2bc,
  0x51c81aee53e8e
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_4 : ClosedState 218 (0x2000000000000000002040000800120000000000000000000000000, 0x82000007ff400002000000000000000000000) :=
  (br 75
   (chk 8 4 2 2 4 15 (p512 [
  0x45e94a10ec1a5a062d44fb04358adc3c0cf1a7860d9d874dc2e5454dd8278cbc9f7a8b953ca7ac696cce3acf13e555825a8cd3d62e1830317afd23a7abc59e9d,
  0xa8c72e4af21f1712b438ea2e4753c53f05081d155f11222f522282ca4414eb1d5b8999363c9a6cd21e819a62d56e8f5e816d726391ecd4448511e5b982bd4ca2,
  0x17a9f2c6b713e5bc745ea6481a941ed7a58d6e8f16af123a7a9fa476a62dccd639e27507d5c9421e26b3ecbf4
   ]) (by decide +kernel))
   (br 99
    (chk 8 3 2 2 4 15 (p512 [
  0xac672ff10344a0245869c0c8b26b0f17288a924ddf3451f266a9b39588a4ac27cac4894054a1f2b142c2be0a44a1642e5ab799c749ca3a21dfa9494b52a169d,
  0x9a7e90143d4a892c292a86568fa3353250ac5f23f4ad0a55f96ab988d3c47e965b9a6ae9558584c906af15a92b0e2b6968b58845a94b753499448f94a47ea528,
  0x668cd5ba72f90c8a22465faaf24294a9288a2d2f173618295d3346694aa310ea17cac416e142af4acd3a3d342c9727dab7611a72f588265
    ]) (by decide +kernel))
    (br 78
     (chk 7 3 2 2 5 13 (p512 [
  0xc88b28e8ecf162ff43888af451b3e6efd26669a0294843ccc43b4d0f5e93721c51b3c43af532f105fb04cd519420ae2f529a3b0e1e3f44faf511295a63d66717,
  0x5444d308769a66818b59caf42f5a71d266818bd69ca4858bd42ccf0f0f51f71d6190334c2f5a6ff43c0458a06518b1475863d867cccaf4f9212b85d272bd2229,
  0xb
     ]) (by decide +kernel))
     (br 135
      (chk 7 3 2 2 4 13 (p512 [
  0x78fd4f9461d5167d28a4156f1f1865e96e1bcb58ba3d1234d433f53307966adc519a71758869af4992de72b91122be8614382ae24ca25015ba4af116e9ca4b29,
  0x7ccf5250f282adcadc5ca19f24453947d25a397761e2eb116e4f97a958f542e8630cbd2dc5
      ]) (by decide +kernel))
      (br 81
       (chk 7 4 2 2 4 12 (p512 [
  0x347ac4588cd254bd2c53e6b16a45a5a948789338ea5267a39053f66ecf10e4f8f50c34497a2bd62b933c609ea8fa58f909ebe4bd43986b133c2f4cf5abd66717,
  0x29ea8713e4150b30e8e15e5cb34f52d50ef90af34d9a819ea106af9491d334af13943b4c2bd0efb5c94b13943abc33a2ca5a6e578446c7453d50efd28eb39170,
  0x1a4a53d48
       ]) (by decide +kernel))
       (br 69
        (chk 8 4 2 2 4 14 (p512 [
  0x4c9fc1a52f57c8c32650507d7c8f930d63371e24060a7c8f14cade3b3308f5294211f47608b1adc57548a9948fd4dc829e21d49fa7ae4a39faf514a5ac7666cf,
  0x6b15d11b39f6a958c0c958591f451d2a5aafd623fc2c6de5695d3ed3078adcb1a7a8a11eb130cf17e8b95165e2c34f0cd47a9e5cac43888f19e6e334b55ba243,
  0xb558a1c949124e5f27a8b5788b12e4f143d2c619470b52b85e21adc2de0a80a95122e4ff0fd47c743f51e415724ddfe15cff43abc2ba7a9fe8f5b90eb526e51c,
  0x30c994495c06a4a9c9ea3ec6b0ea31d6d057e85aa25e2b7053e0ab7b39862c5434716e618bf284
        ]) (by decide +kernel))
        (br 103
         (chk 4 3 1 1 1 9 0x23c4f0529fe5c95a6713d0ec10b6a9 (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x760a80c0cf15b894972f9475050c385b044860aa6bf45f94d5560b0313e4da522e47ace4d5a7d12d39b93951ca517ad31723e50520c9f57a52b108361bd62f33,
  0xd3b1be55e81955858af24a85a0297a941ea8742d5e3f435a1c3f55ef942d7234d0594ac420a67475a6bd0cd47a06c3a38f94143cae5294947ca0a1e572fd1474,
  0x5e3fcc341482c7c588ad3f63e88ade0619c4a56278d145a94af51864e50558a023349f2dd723e5059490578abc23290a534582c0e8f4b1e2949724be0a252a78,
  0x264bf21e2e23c7c9729f20a7a89f78adc27d83244d68714abb85e14a4c93eff2e62f0116a585393288b9ad1e286525c9672df1769ac4c38b1256a55a8f948c7d,
  0xbeb68fce5a6899b8c33e4d31f27aac42bd03a79362bcd38f9f64fae43e4994050b30d5ef119a54858c14f530d0b10530d6e4cb0685c755e405a68fa3d8c80aee,
  0xf5b96f1f27f89f4e6de5c5a74e6b6af04c936f92bb4c9c892bf4b5579a71f20a08690987054f81e5f261a228294d0e30c5b479062731f5be061e27ca229f058a,
  0x3f5feafada5ecd0ae3c55e859a74fb38b142c7a952674ac3d6168fcbc4fa3a9c9252cf1f44a163064ca3f7729a7e91e7ca2367ada561ad614952d28421ae69ea,
  0x721a6f5446522d451cd3829ea19dfe891ea1a3a3c14f53fd5eb14045b85b94282d1d2b579a71d47c0c2e4f1578cd40e5e3050b2072f14d3f55f5b125b7a3e858,
  0xc9f33d3e8e27c994e4bd172a7ac66f6f1115868a7e8bf7a8892c4bf20a2247ad4d5eb71624c95a82aaa877f8c32025a9d42950e5793689095a8e8726d5e3cac5,
  0x2d42be3ec59374721c7f9ac51c6b54cce21e028f0571323d67b5b53ece1364fa3e35bfc96d3d298b8a527c4f5f24a56345058a028726
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_5 : ClosedState 218 (0x2000000000000000002040000800100000000000000000000000000, 0x82000007ff420002000000000000000000000) :=
  (br 103
   (chk 9 4 2 2 5 16 (p512 [
  0x88399ff0354adc5b911525729cb1c27497285e225cf12858e81a663a40c9f4e421d3685d3c525329c9014e4a4cfd4b88903285624e652f518e3c61681c75468b,
  0xc4a54a4265eec32227e92ba7a167a9623d652b98192b4e49f27e7e96e99911859628193f4f7d88327460986f5186588b585c0c9c922a17f825e067abf4f12727,
  0x4cdf74f1229fa16ff0f77da3c88942445394be5a4ec758e9b078ccc917aa0a1fa4cbd43047ea2345a3a6f3f25f331827e833c14fda7b1c7e9377aa3d8616aa6a,
  0xa3a52bc41f9e26195a8ec2c51e0a7a8f54ec4d4623f671e28e9eeb72662d8b716ca639a3c304b63065e5ba963f547134b8832e4f1292979fb13226809e27e96e,
  0x2aabd45549f7a9869bd3c31cf118f435ba731d27260a971185a8cbe9ae21cb642c030b69d2a65e27c4e96cb10a1305eb0b478f544d6e2847ea7450a3c3ca524c,
  0xc65685cbd8e20a3c58f0b20e66c3252b39296ba8a272fd3d6264158629cd7102508fd47b0c415831315329147809faf13593f27278925b8afa2849f2969a58a5,
  0xbd0e5151342caf8532a4e64ed0c5e95393202a193a54cbd3e25f052fc6f2747313a858bf97a1c7e9f650a3e064450129ca527485a974327e8ea968f10e1e8a13,
  0x18e609eeb71fe6085ab5e223fe727e86bcfcf7a1a5c2d96f1323a8991ea1a7c63d4328642ca92bb1e674
   ]) (by decide +kernel))
   (br 161
    (chk 9 5 2 2 5 17 (p512 [
  0x14697c8ff3c51d43e1642e565bc3bada2d863ed4b10aa51ec3f48ba58768e9473dd3f7d88929c53c75e2c31133edf21f35b8eadc48a72c68998ea2266c2d46c7,
  0xdcfd5885bbfcf94187bbec2b4fb858fbad90b3ece60ad4391ea1a5be45094e484e629d0ba58f70f74b23d4af10877d83da9cf739888a851fa592b3c4fba6bf45,
  0x35c5d474b2b642d467da5642c82861a16169aa8e1e25f0b3f4a31ee45946fb9f8bb91657b0cc11868bc3d2ba5afc3fede7ba22254cd222f73e56e1f27fa276f3,
  0xddd87514a694553e2e7fa9c7b9af5b42de261d3f3dc908c17c9faaaa8490bc4b2a227ac3ede4e45396e82a0278b0d1359c588f1618c53c4cd7cb5c39a3e3f4f1,
  0xe415aec37dcfca29655251147d0b3dd5e42cf745890b0441a56f52d2274f59cbdc7b9828b50845d057b9055cd7e1e21e5c9524ebdc4fa2c515ef777e90135c6b,
  0xaae6162dd1d2f48b2bc1bc857894f1bc9f2c57229f473dd870b51c3c8ea1e3d69eae9492df5d61d775855525290d3c5b8b75dd5e4850f45cad866b89bade515e,
  0xc51761bd4a386b22d425a9ae2ba9ca8c505e27a8f114241a1c9fb7b0cd785c4c3ed49619163e48b44c88bee7295d142768aa78fd8f9163dc2b60a7a97a60bc4a,
  0x1052458254b0c20afb61a8c1470b3
    ]) (by decide +kernel))
    (br 151
     (br 94
      (chk 8 3 2 2 5 15 (p512 [
  0xda963d4d74393f116994e0752b48727c7b4aef69fb4ca735e26972825051113e4dac5a64e84e9ac61a9c9bc2d4628cb719c35c0e7e28c95936d31ec9fc4d2ebf,
  0x88c5232ad4043c55a47c2d3915a80c44358789e6169f26f1d6191114ea7c2cc544d6ea31113fcb94d91d35c7b1ae3e4f74b0f17f9f29b119be99a10e6b7ccacb,
  0x6c9993216dfe26d62629e26152d07d3a1ecf526cf11724eb0c7a9af0b7ba7c3050530a78a0a66bdd86a719a1feb5404cd4160689adc4fa3a4d8673de0a23c9f8,
  0x13aa142d05216f110a4b53a3a9054491d4de0685a3c8319a8285aa1c409fed71f243a745aac5a62755f10569986cd3c46b8b588bd44ad3943987457ba
      ]) (by decide +kernel))
      (br 88
       (chk 7 3 1 1 4 13 (p512 [
  0xec31364e51d3e50519a69a3e9b509417ac4c508b57aa22335f30b133829f2132a0a4a8eb4e2230dea4448eb0cc781869be4c3233051f31d508ad2dcb931e16a3,
  0x1a0a8889bc15112a56e4ad8e23b053fd7f032227f921444ff82881943053d51d6685b34c8b3dd524e4ff4453a2030557c51cfa54a032b1435b2d24162280a2d8,
  0x465a72c6c88d788a430523a6b8f61ae50a1f064cbe4c
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 21 (p512 [
  0x7147999ee8b20a3f6232b61867898bf2dcb19ea26ed716af54dbde160f64595a88a952e1eb5b52d2d2028f86b8e89941622c3117131ee3156e5f91e9bc2d469f,
  0x112dd862fd0334cc37a8f966a943e6731304eb1d376188fa2681a6c2da068b5bc75469913a9295a4d88907c5f94a5ac452d7c88f8f153a6c0f93d28ab94de0af,
  0x11618cd31c638cd31d1253c0c285363c4cd7b8756390320e5635b0c3586b23d8623e0630d8a8b25c31517135b880c45473350b19a9120a29c5396e1681adc31d,
  0x8a751d39898ff5cd2da7b1c2e74f44e0a7faca56d2b8fcd469a06508a147c90c0d4e40ca147c50ce58e34e6f1d1215e539699ee284bf7ea024845cbf501caa0b,
  0x8d3304832fca29725fbf5011694798e5cc1587110bf7aa5a31cd344d1f4d89095ad317e69a6ca77f9370f778c2c53a0645a6e7bc145397e45899bd617412068f,
  0xec317214ec78c905485354b5e2173417a8d73d435e5a3a9eaa57c856a3290c14829ee538f72da06b7226819eaa551c2c639461aea2a1da64f451bd54f35d1d5b,
  0xc71eaf1b090290ae447dfa1fa7550ce63a2e53da0878a845c88fc649698e53ae4d2b4901c4c151d9a8d731cd31ee3dd1f4ccc780a435b2fc629ee42a2c63c0d0,
  0x6b71ea8090163a06147194ccc734c7ba84f11013dd7254cb47b98f692327b9121ee69b9c8463a6f03828c70c7404f1bc979142ad312b73a8f12dd4aa925aaa8,
  0x67504a0cb4505ea8fc4c23cad69901202ad2fc80b17254dbfc47d4623a9b0c72e6570528e
       ]) (by decide +kernel))
      )
     )
     (br 146
      (chk 9 5 2 2 5 17 (p512 [
  0x18d781a6c3d54b1ee9b619035ba2e22186668ded30f14e8504b69b608fd26d294469e8f92d09b7ca229d4a5a74b8b8bf2d49c95aa116e43d39508a147bd616a3,
  0xc8c1b2a874a5ae292bda2869a1cb77a858b4cf111f7b8c3448bd62d4f4115ebf23e5a9a6a54d8a12bc4c98b13142f5458c318687bd54f40c5e96218f41294bf6,
  0x8654c5e9fe2256eb530c7ba06bf2829c8cd948cd304694c952a14d8f71ee5798e3dcc15b91ea128ebf0af5097e5a85abdc8b6089d2d4bf63a6df30b17a8f96d9,
  0xa75629b0f12d25bbde96314bf19cc12dd1622d8e57c19eff2b1ec1edeea3d2da627d3954ca38b651e3f4b16f2b4d826e7ea9dedff1316e222609115b91ea143d,
  0x252d3a63c7c4383cbd6228b8793c487b5d1f9e99a8f61854b5e0654c48a02bf4f5fe152c33e4d307b5fd5369a7e3d45ab4cc3c5bfc6195e35d5a47a06514f588,
  0xf2669f18ec37fa2c969ae35d4a5788f13d47932f52bc7b04e942877aac64fc444ec5d7a3343f57e669ac5f8f57b97f1ed3a66a8488b1645d114ae7aa596ed714,
  0x74a2a9ec715e5097e698af29e578f11eadcb62bc971728223cb720cbf2c2a17a8c7a7c458681d2c4794f12c7a98b3d1fabf142f704fa85eaa78c795c4586818b,
  0xd4a39453355e5faf46983e51e7eb4cf12230f9e94d4a59ac340c7a9ae31c9f4794f5149499c3d88757a3d7a23ca527c789eeaf20225aa6c10f60d735b4d1e2da,
  0x2d2d73
      ]) (by decide +kernel))
      (br 136
       (br 78
        (chk 8 3 2 2 5 18 (p512 [
  0xd5183dd86f585a7c474f969a163ecd326d8626c7b8f74f6fec3338fd2f5291fa8eb4c9f3d91e3ec94b4e47b0d0b6393d3f50331c61d3c6198e4c93f1d3d546b1,
  0xdd8617e41b0c419e47e9834f0f661c757a991ee458f6256d33ec69abc5f99c1d9167bbf83ca967bb4d1e58d4b34d0f17e43a1e8b145475a67d97ef9186698f6b,
  0x69194bf6196a2fe1620d01518f5182c3186c7a793da293d0f647b0d2142e3aa52d22170f2aafd0f2a34b428cbf4a4ca45cf2a7d2c1e48b7e87b21137b48833cb,
  0x1fc752915e438a787abf9ecfd23d865f880b0c631ec83518f521e41a7ac31367dafe8a2aa61ce49c9f345c088730d0b1f23d9874515f4f5c8d32fc638eaf47c9,
  0x52cf514b4f5f234ca12fc7c912518925d205ea875343ed0e8b8bfbf98b52d7f3d88717e8151d3c9ea42
        ]) (by decide +kernel))
        (br 79
         (chk 8 3 2 2 5 17 (p512 [
  0x795e9b7ac2c515f60f79bbed4b23d8a1457bbec7b0f67dbe5120b95bbdc8f20a2f5053c97ec33587bbec6b52d623dc40b4caa98ac31a68f4582fdee60bd616a3,
  0xb4a52928eaa5865aae4414132f75ea0a61a6c1e57a7b52da6548837da3c34e8a9b972970f75793d474b1698f71ac60adc69a3caf61a2c5a9ae43c2e56a2dcc38,
  0xd31f6c30f653e4c42adc304f734d8630e3a07b4da96d33ec3e5057da96339a63dabe8a8109b699ee34cf63f56f3715e2
         ]) (by decide +kernel))
         (br 99
          (chk 6 2 1 1 4 10 (p512 [
  0x2a541457a1695ac4b397e28efb2572147d6e859871d09cb0e3e9b8a5ac4a48b12bca756906c38289b52cc33edf34507cd045bd1d034fdf63ecb7c158640e974f,
  0x96a0
          ]) (by decide +kernel))
          (br 75
           (chk 7 4 2 1 3 15 (p512 [
  0xea9eaf3d4b55b9ae7c9a61ecb70f658a3a811a65b9f6b95e8f723afb3d4d734d1e2dcd311ed73d47d9a71d52a6c2fcb74d87cb5d452fd1d7d82f6b67b26da6a3,
  0x1ee6babc1455a4f6bd1eb2bbf94b47b4c4ddf640e3aa79ea2dc40e3afb10ed33d5623e50153cf510ed352a2c1f68
           ]) (by decide +kernel))
           (br 69
            (chk 7 3 2 2 4 13 (p512 [
  0x5478890fe3ac31ee879fa43ca92c4c1858bf23da6224c51fab7172b1a78fd1fa958e8c32bcd356a647d8b57a972172f91eda63dc47a849bb4d8614ed340e3aa5,
  0xaa1ef514557853b4caf2fc955c8b99490f7a90b3d4fb2a51eb110e5b8ad40a9a4f4ad0a1305eb4d2b67bc166e10a4a95b4d293055c89cbd52b53e524dd4d252f,
  0x1052571d20a7c84f68f038e95b3069efb42c5
            ]) (by decide +kernel))
            (br 95
             (chk 7 3 2 1 4 11 (p512 [
  0xe40d0b4a4619eb0120d474f1479b90fa48a1556f61467b30eb62ab3d506967dd149b90317ad33c96a26d6e315372067ea245b8f685a9d4630c5bcdd452c5531d,
  0x30cd326c358b17e8fd5eae434e7a9f9725a90120d468128f2928e15f0330726304f630d6
             ]) (by decide +kernel))
             (br 82
              (chk 7 5 2 2 4 12 (p512 [
  0xb69a8c609374ada63dc7b9f25eb4dea819f615ea4b0e0a30536a120a3488926e6bc2dea40d0b8e8fb4768a45d72b50a369851bee022dc36d160a1eab74156aa9,
  0x30430cb77b90f242fb40d828308f10a8910eb15798252c8bcad4ed306b91e8511e7b21da67da6c449725694f476027c8f54743ddf6d7418578ca5c9ec1fa6d4
              ]) (by decide +kernel))
              (chk 9 4 2 2 5 18 (p512 [
  0x198abd6984ae9690b0c579a65ea6c20e6ea3509052079320643c9b40f267b202a31f6252c32e582b7a78a71a66185cbf642af0c37e8a769a8c51a1661aa63a99,
  0xad6ba04569ae8e8d329e7ad2c9b42cf22b4657dae48190361a168f2baa79eb29518a316e8f34c5160b2954ac415e8f61972214628ce3ea1c94a42af23c52d5e5,
  0xb3af63aa311d5b9451ec7ea0a8f1ef371eb296184aadd362847b2b41fac3508af4dd145ec75a61aeb714ed30f56ba6d6a20b0334c7a8a13ed86699393e63a2d4,
  0xd14f51375a94294c2d6e3dc47902c32e481a9c29ca18786b315a65b906f55e90135c808893c9423f58ac3043e829f9e586a71830ba78a2c0c7d98c40b0c69a06,
  0x66510a44ae50e1a4f91ee5d1e49493943e8a7a99453912b93d887bd5054f44da1687479011426092af514e7abf5020fa5ca52c12d45a881d2d5b87835bed4b41,
  0x65495b82860a3d0623c6292aaf2a47aca54256c6ba0c5caa4af2d46b96b0b4d89eb26a591e82a144dab5a6a70893395b2e5295390f578fb42c569e5010ad7da1,
  0x6c34da542bc7eadc4de8a7a9378fbdc828c12147b9edea8911224a3d860c13de9682b0d7a30caf253214145e9ea61a5230e6ef726e3d69690c2d36a109295a1,
  0xa0a891d51d47ad482a0d7a304a92b42e5ea569e440a0d869b085abd1d3dd6e3f4f748495a170f29f0504b35cd22eaa441ab5862d44150b578814196ab7152205,
  0xc316e62d151d2a485889414f94787babc4043d3a9ee60c0d0b3c8c122482ad506414f721c8287a
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 156
        (br 94
         (chk 7 3 2 2 5 14 (p512 [
  0xf0ff4f95ad340e02c123a3e47cad4a13de164b8ff2e62680adc3d5135086b1457ba669d6996e2027cb4c3f697458b9130f2555425abd6161fa7ab0cb742e3aa3,
  0x99ec7b8872569f2c5a68c8309e433a74915095b44d5e29caf41b0c22e7fb4dfa80ab4d710f61a2623da625b3d524994e89f3e49710b8793751e66c3112d77a90,
  0xa5a26974dca29fe8ea26f912b669fec9c5c8
         ]) (by decide +kernel))
         (chk 9 6 3 3 6 20 (p512 [
  0xd52d2bd16a3266fb7c88b2b4c1106698b745b0c224b1698d357a6c99bedfe1865bbd4a11867fa6c618b534df35b3ee3a43d1d21e7d8a74df2a4dd6e6bbe6169f,
  0xb8c7e96bd8d343e56c30f73f6c6fb8b8652841d57dc0ae7714a616b12024c8af16ac11fa4dc8f50a1ec344c34d82579ae56a74305a63591f4b44e8e6afa5887b,
  0xa850356d7c4d96e3f63ea495a81a6456ca5fe44c991a6508af285f6a3142ad132b094d514585367dc7d73508d344cfb57bf5038e8a314251a6d2b0fd508a6a82,
  0x28c451167da1c94a74998c35692a6296ed75092b26cafa84334c761adca5a7aa3a28cd34ca98c29e88cd951f2bd0efd1f65aa0647c699868cd95fa9a83d9f27d,
  0x52d1fe669f2f59484dbf4c3226f90fd7d8cd4b9429911f7d89961b141acd74dab6a72270b8eadc57a3e614cdb8a5230c4eabc5bac2d7b185ba531335cb7a8eda,
  0xd52c538cd44e54f78589e99b33318fd35d3d14ead27e21cad63dc6261f6f91fa4aa1653bfd010a17c9fea692ef521e137532e6963d4f93151618ef951c4d322b,
  0x452d0b87922990c74fd3a62bedf227af915e509fa7aa663a1f6b69ea4ce560226cfb14b3edf280a04998ba8c4ae8a638c53dd4219b3331c31f228745df625ac,
  0x44d42a72e447a568b9f6af9a8a714e63c4e3afd2528789d3f4cd1811127d34eb68789d315168713745ab7291a6508cd52ebe94ccc898a229c411b4c5ca93794d,
  0x7aa3e5094531ca14b4fb57be4274a17ccd457ca462a3e8e9ae18e9d315f63dc21d2989a969d3154231aff80ab4275fe1a66391ea12269ea56af7c840932a10ff,
  0x69a4287bd427513
         ]) (by decide +kernel))
        )
        (br 126
         (chk 9 5 3 3 4 20 (p512 [
  0xe63a992fe3fe06b2942a913d2bd33196187a8d3448cd584f529680b0ed3175e85fa445e9425cd554f6f6c5a6c4d89f50a2c89889b0c9fb99136557fb2d85f341,
  0xf84ada65151d6193ef916557c95a275352df230e4369508a7187015ecd440c9929d3623240cd3438d340d337145d62204ff4d480ac6a79e24f4b1315fe55489d,
  0xf93c66e4aca3b0c4ac6b1d5a7452d228b05539fe4ec648ec06aa26e99c5c4ae9689bc44fc669abd2564aed290a024f878d6c4adf290a029914e79618c33c5018,
  0x20aaf3d4829f23e61e51d5f2b23e3d6f73304cb4e571d61a7c489124e95a7a9e22c2f98b87b64cb75f8f909bbfc64fb5c666464f95c44657f2b3ee7e13695b26,
  0x27ca2e40d5a8794d8eae48ca3c8e9f29d1215a519aa89b22d5aff23b0158a648e95e1ec7fc7d1d2bd622dc5796ef91f234d5e7a9ff3d898b92cb212fdf663cfb,
  0xea764253cf51731d59602b123a3ee0a8b9f24148f87fc64f182a033d14e7893d8b9ff4d1173fe9b2109d8ca42a6a033324220aa799a8f1d6194f4749bbe453e4,
  0x4dabf12b49697c8a7b127ccad4757d37b2d1430cb7569065791f7ccf454e569b8af409454791f5cd36325a45955a9ebfd1d28e9e91d7a8ff57a9ab9173171fe8,
  0x909733f8e8f51058ba9a8eb2f5b1458fa9e819eaa6d2c9091f7ca2e82a6e66c32564ad862d2311e430cd395a669ba868a30c66c7e7a4ccb4d3cff15a5bd1f0f2,
  0x53c654f44c9fbc4998819fea92e64280c75171469ebe420cafa297120c9fabd4e5a5e2594b9908b088b43e56c9d144f48f2de56af1059ec7df2484829e3452aa
         ]) (by decide +kernel))
         (chk 9 4 2 1 5 17 (p512 [
  0xd54935cc557ab48295e14b0b4168e4f8c556a84b8a8eb1851972a58290553e2f2d0b53d4b94f95a27d017f8f78baf4504f54f53f5794250501969795ec75e2b7,
  0x922545268e7d2931daeac49fbdca4b148e90a8f9417fa5a1f6af4b46f61a07016389f98e51a94c514952a6ea39aeaf1465abd47d9ae6d16a62cf4629ae11ea29,
  0x998af3dd4690b0c47c0e0221414d45464668ba8cb04f757861bfc90d16062027ba26b996c145193e7f9495a92e80bd4404a9578d223d414054581c75163ec4ce,
  0xa8a959eea78c9494fd454ac57ae64211eb525d13155474b985a8c51a06c310b7b885ad5ae25c992e6aa8ea974128e4ad2e2a543297a8c11fe27d5360cccf715e,
  0xd4709254ab652c305393ea37896a233533ec6996a99dfc8f7f87bb0c4ce93013d62ebd12b3ed63579373fe067b93d1fe5c9473ed13a2a6c44e8ac32ba7ba8c51,
  0xc633450b953ef33313f626325cc860a18e5193af11015852dbcac689c149093eff4c89695e673dd2112a53d3252a8c579328f8b8a49194c8a59abc502274a33d,
  0x5254b11647d8b0513ef5117011ea8099a90889946f18588c9739323c336327894a4aa8c6
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_6 : ClosedState 218 (0x2000000000000000002008000800100000000000000000000000000, 0x82400027ff400000000000000000000000000) :=
  (br 101
   (br 75
    (chk 7 4 2 1 5 11 (p512 [
  0x9b389dd6c57a187916e3340ca347a242fdfa5a9110c94751121a7c3caad7a9d1fa9d8578f25ebe44f56757982fd0ce474af5593f114484db245e9e4cd4ea871f,
  0xc12bc63afca527a8ba0acd1565699a639e43e4c956e0e7e96f15d3315666a665
    ]) (by decide +kernel))
    (br 143
     (chk 7 3 2 2 4 13 (p512 [
  0x75dd472735b18f338e83c9ec632c6764ac6395e894045e85b479524fc449896288a1680c96c650d254049ea8afd96adc669457e9e209578a2280a7d0b3398e9d,
  0x29869d855b1d032be16324bd192859f28f13eaf222a1a8aa519233495579a65731d1221655b1c09b4f95e6731dfb4515f2958d1c2d4f1668b5494cd2c68a5fcc,
  0x14aaf589ec51a0a58aac8
     ]) (by decide +kernel))
     (br 148
      (chk 6 3 1 1 3 11 (p512 [
  0x2bca7d9c750b9335a6579927cac49d0c125aaec16031120a406b2988aac05828888593acd4c6ba275e2a2c942f5f2216adb35353c4c9446b23367739
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 19 (p512 [
  0xe5fb314747ec94969fa9292578c056e59c4068ec78584ab24f50754ed925e9477cac501080a354657880bf4cd4fc5d0b216c70f6a09f263a167893b80ade7333,
  0xf11e26751d1cc74ec2c5c8f545c4f8eea3a62b95893d1358ba8f014c53a3c4d79353a9f55531c8289f334c35c98eb115e9d83863c14808ad2d5e24c68ac99282,
  0x5190528d695c98e8f1a34d4c757982f1448ab31c8ec444c50163c95622dc5b95a5ea54a398ecd15e608b731d3228d21255563357a8926a80ac6720f15e8f1578,
  0x8c92750192d1c34e8e274d3b7828c812ae8afd475f2be8cd80cf672b12224148ead4cd14731d5ef1ae8b71dc54c4492857c95115a982ab19a80b1c5b98ea127a,
  0x5a1c967a2a549415212ba53e8a63a620f588a434531ccdc4d1c554d3a2a4252ca94153122e5bdbdfb3d0a2b255f43ad93b56c989434c6cea590750df2a496580,
  0xe9ea2f2b1b1e3aa2cee8e4447c99a19af98bd1469a060a3479a71120ad1cc5fb471527aa422dccd28c3c93a833275f7e85ad1cb7336876f28abe947b387eaad4,
  0x829da8657b78c71867a8ab31e4a908c73d63b410a334dfa5ea4a47864e0afd445554757240d4b2a5562e55550d25444a54758e23a8baf4c94ecc4aa8afa1a0e7,
  0x5117618ae5b9f2649e430ca52ac86a347a241465f8463ddbe229a8d31564fa8c5bd8656d3f175e85ca76fd2d4bf485929d192639f20fda0d3cc3335432873b2,
  0x3e59b392de2bde2668a38aeab56d4926c82bc4789563c47895d3f673e93515ca52d45796e3529e9d8c34ecc254aac5b98626592f1a18cd4458e45ca18f12ac87,
  0x2bd56b531c4f925a3ab6f13f4194831fb552c93d18f4ba18852d51e790f99eb34619f2
      ]) (by decide +kernel))
     )
    )
   )
   (br 133
    (br 81
     (chk 8 3 2 1 4 17 (p512 [
  0xeb04a7d7446a9e41c0511948c723c808876096a5305e62a028355c945b8c14f52d4748e96abd8887ba74b731e4a33461c45313e65226ab92753e23ac72dd56bf,
  0x2c7bd0d1f5553d0f17c9625ecc44c957596198e47d434850108a3c586f516e63cc59a524c30bd30d4e4ebc63b391ea5886298658c158e21cf53dc7931d3a15e5,
  0xf114e43a744ea2cab23d8663b045587bc1482c754f61ab45ca525585cbdd2da1860bd53657444cb47ab1496ca56e63a3b111492ad01a9b2e5c9e23c49b2e6625,
  0x7b20a98a924c53daea96908898ebc48eb1c29879448ee588cd53ae43c9f24c8c72d54b44aaca9a8290a5a316623dcc557844a96
     ]) (by decide +kernel))
     (br 69
      (chk 8 3 2 2 4 14 (p512 [
  0xca231d13925a9cdbd6a9498e297770eb6f31f03255b8af20a8eb1cf14c861b1cb52e55a4b4969eb114e47ac94af1117aa0a92afcc730d8210320d5eb71dd1eab,
  0xc56e275391124eb04f16189fadea3add1181a3c3a9322bc4eb05353149eab51d788753c4991827bc151d5c91d63d0c638f51727131c7aa5b111497ace47a8e29,
  0x305114e48e8f59cae482896c16628eb1c26662f125a948f156d294ce72928bf4a45bbc4ce16ab729dfc88a567b0f5475052
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 16 (p512 [
  0xe986414c39fac696b1c78a3a6ba755a5b498cb52110e29d864b58e52c5b57d0c2f5497aa624c4f53ca433917a638c75398a4e87a93b595265a16ef59cc9582ab,
  0x5b054758e264c4932af31c63ce5e24b453a542bd7d7a93978cf498d2c624e70520a78a23210c74494a3d50557703255a84194781986af16c4e55e54bc51e35c8,
  0x30c7b6095a9d92880c946395f3915af10b730ca931d0e2de0a890d75e8bd928f588bdc5699230c79474c99287cb1e229d0b75a952b147a6c3d49caa5115b9312,
  0x1aeb5256aca3f354c5822b71f4c4f58e8bd35c994042fd3a7b96a55572f5476221ee57aba54ca43a94ec7102638ea589352ff598f8af15ea72c6ab0125af50f6,
  0x5056390515a43a0a1d99c1e4ce6392c4ea0d823c478a0c8e9e2a1a229492d5e8f2a65c9e28f8b93c5317a8949726396a89968d72f5013c55a25b592147ca5af5,
  0x92b53a5644ebd51a4d4f55094b1f3594c511474b93d54e2b32941898b042dcad4394f3d1eb1d4d5e24045660290a3af127f29578f71715bbc478982b94fce447,
  0x3880a4a994e896c465214d1d78ab47a8bd13f7899b590bebc4b9b4a434f0a08c70da1edf4ba1905274a720c82ca64a29c88a4a8357843ae467204f14fb044c8b,
  0xf72bcb931c2a4af7898e31ede732634b0f79698e90c44445014c84b69305638f71ee80b351194c94a18993e5056
      ]) (by decide +kernel))
     )
    )
    (br 69
     (br 88
      (chk 8 4 3 2 4 13 (p512 [
  0xe41cd3558ab5190347ad413257558a747aa469965556221f24cc9b9cd1542326063e5ea3f4f592851b4cbf5a883b4cbf2ac206fd3d68e9eb0c618ce47b263a9d,
  0xcbf81abc5c8f68387b41e0641e4220e41d8e2150232572fd1f2c59cb4c8888720b132c74b1729b2068f7e9011ea8eae64241482d1c809eb2155a8c829058198,
  0x10588bf5214ac3168683a024b90190aac3f50a294fd3da5612efd55936256fd484a3b
      ]) (by decide +kernel))
      (chk 9 4 2 2 6 18 (p512 [
  0x99929f5f90131e81d1c44cf1569214cb242792a3d9464058e4f58628652f90c73f5f264afd5627ac52e489b1c27caba398ec30fd62a66c90c930d8a99afe3a9d,
  0x9261c454a25264b0e062529b0c143a5231cc352be5464e41ea56a591ec325c34cc37ca8d3223c7bd2c914ac51b4ca74f9031fa4a499888a13d5f2c318c88a266,
  0x9f4d8f55cd462e462b250502f1d07aad56e83aac7b1051367acc56e69a1c182b782992a581a9c3d93625462be4f51824ac4452dfac70ae8f618c53d5433243d9,
  0x16a8f4d87e912c30a51fb137cd6d46f71923d51e83894b1cd310e90a3a5c9216990563c442956a20eb969907639dc4798ea111e16ac523d6ef518ebf55860adc,
  0x8f6493e5f8f5414c5266afa0f8720e2bca90fd7f19c814a5064a57e690fda38fd899ea952263f4f53e98a3f441aa4bf2beafa1d2d864c5131729c8c3888a77f,
  0x5c218af6f3c556f524450ede9992b52d33a7b0c909036198ea5628c31ea9c89f888c97e95bb39f4698ab30e8e14ac34ed03218ae8f09a2e8fa6394761d0d1301,
  0x1469be47a94a3e5072de3a14af98990d475b18e0d8f152c836188330e07330de6397e0fac9818c91f264ae49f699213f4f120aa92667ca0aaf24b03618b740c1,
  0xc73c461a8df34716e24aa5107a39a4c38294727b397c93130e232910e898a544d823d5e23f44341cf13e55e44c83c158e0e25b90d7e41c8398e4f91e5769855c,
  0xf94456eb3aad031392fd037a94a899865ed3b2bdbc7aade818c7524f108d3c55681ade0a27c5a93181adcbf50d920fda5d1454bc58630c
      ]) (by decide +kernel))
     )
     (br 161
      (chk 9 4 2 1 4 15 (p512 [
  0x723e80862ade4352d1f4b8c52db04519114165ad71314752d7ca8e78a02c718e52d3dd191f52cc13f6222de2eaf146474af63ac42bc21bf4c76289d58afd575b,
  0xde9697e731fa78a72445058f8b9808c758a8c969ea82c868eab23e2e4b614b0523f1d5785751c6f9682dc7ca76b97e3f4d18e71f63cec6b8f7304bf25b053d94,
  0x3995e89853dfd5f4b5aeb71ae2b4c32dce621cacaf9f23c56b4b2b23e6bec1ade1597ca8d624e5592bcd744e965665657d135bcb18eb1e3e4e583414bf23e82a,
  0x4c728b655563e125b2a22595114c756f7404a2c7cf76f61d2c6b8f12d54e167889e2a7a58c762d9312d5b98f6f52c6b85ccfc6ba7502a78084e95e9f8a35ab5c,
  0x4fd18253d5e31e23010837a8bd3d45babce221c9f11892d957926292a7b933d9171bcaf27c7bb3bdc4968a95a7a4e5731f141438834f8c12223396ef74054e61,
  0xfd3c4b9c046698ea2c7c4163e26288c1
      ]) (by decide +kernel))
      (br 85
       (br 81
        (chk 8 3 2 1 6 16 (p512 [
  0xb25c7e96caf23c35e7a948beb618f314046bab64fc463e30d1711163a3f0518701a38c356d172b64e96fc3a2e5abe45ac06721527ec145aa8b111ae61d2e4ab1,
  0x463e3d4fd23e479af052b65ba8f171225abe60289043a0e7ed6df256e2e56d4731e221dcbf0a6c335e0226ac5273174465235cc5a967ebe429ab7118fa74a594,
  0x943e62688a4251d1716f6fa58d74751f17b11adce462c7ea0e3e6722de3b5b21817c14f130e8e16af916e2f2b77cbf421cb782c94829827e8af20a5935d6e7cc,
  0xc7e6257be51723ea9262a0c747c98699296164a2d2d1da38a590eb630efd8fc442b6f92bc862a4991322fa39054d6530716f51cb540e0a3f63a415172d503a5c,
  0x9e
        ]) (by decide +kernel))
        (br 71
         (chk 8 3 2 1 4 15 (p512 [
  0x9829055a8aea06f50fd2d6b281a1ca48631da03051fa4890380a55a60ad48982d33c4b6a71472d46157952b112a306ada5252a558a27912404c53c9116b96297,
  0x2478a72c520a21d2c3bb4c43b0e3e3154b27a7ea1c10d1f52d8a95adabc2de0a0b78fc149590695628bd30e03032ce23ef13056e445ae2de56e028fb4d125b06,
  0x18a7910e5ca5210d0147d354eede610d709e879e9014ace421d07a38aea910e4a888cf58a21ca5a54791e24da24a5b168e05129a
         ]) (by decide +kernel))
         (chk 9 5 2 2 5 16 (p512 [
  0x28f95ea7478ab67ca0aaf9486110357a0a98d1c4fc0420ad32bcf32115e2be8e6392594a7464a0a2bd8eb51a6a3aa5622551d44caa889b04951e4af62add2f07,
  0x1c34cbf39a2663882b1cd352d6c305a678a1c3993e21c5f1dc398ee2fa3abc609321dc2c932731bcc72baa58a5ed0329e7c94582b4c4ee032d25a82aa4295136,
  0x648f588c7c29c8d82ca4574c529dae95c064ab72b65f9065c84ebd4b5416aa9d9052d4fd2ce1df5e891117aa7457cecfa27215ca739bd4a506f1dda678983473,
  0x4fd1cc972027aaa50e26280bf51d3c82bd7f7e952534ac447aa7a3e54b3c92a1325ecf58a3d60289ce47ca0a60a9e3e18257896abc73a3b1478a9218e31a24a7,
  0x462a0b215a93d016abe7a80a3a89b146091d44d8b3118257a26a17e88715e96d6c9ea62639834744c9f8c560a52a71ea35e7a90c06724f53105798a250118a51,
  0xee3a9d18247cfd4448096c7763a9c829925791f4c4f5405114e905325014449d206f554ac64a7b09ebd5050874bc05823c84c96d4e3d55218b3d14e98d7480cb,
  0xfd588b980b4c142c37ebc55a47d0107d808973f4a1538a77a8a725eff111ea3d5f339608c941443dfd1152c47cf5b3aaa6bc04405fa5e9e2406223f4f11e288d,
  0x8e2b94e0d780a3e3bb4efe28eb119218f47405627d284639675549ee253a34c95b1c4e63a82d1d623c54e1867d8092fa77e92940413653d652b405fba709eb4e,
  0xf91fa56a735d2a4988c12b58a8fd148b967addbc3c49cced5ad70f5305315258f5388fa9e56c327e35ea694ade29e572518a4c982bf18e18f053d6
         ]) (by decide +kernel))
        )
       )
       (br 81
        (chk 8 4 2 2 4 13 (p512 [
  0xac1e0a35c87888f720a6bac4a50594e9052d5620fd4a8707eaf4a57c9bd362f51d14e2ddee628d72dcc7aea8217a5bb36533928294c1c60a7a9692d83c16275b,
  0x5498294c445393b2513a788f339808a1414829329fbf4a958a6d865bd4711f9fb1260bf48f98a47d4726d5e9f89fb0cb77ec150789d2c8398e7b8af0d8de6b8a,
  0x82ca48fade8f6190181c445b93f1eca7a62b12f64a2dc4d95ea753e2221cb72229486fcba9c1ccf237c7c7ca5292a2218e7ec1494c454e4e5110dea719a9d8f8,
  0x509e2202a39ef49505a698be43e586699e280a9e159bc9124eccc4eac4a3bde62fd13a7a9e218e47b0c619ee63adc47ac60b2505c98ea713282a245cac443a74,
  0x3c4
        ]) (by decide +kernel))
        (br 137
         (chk 7 3 2 2 4 14 (p512 [
  0x5a96c331c4e9622c8c730cf18f8f13e542ad26ac107cc7ca7bd8fd23e58be696b79c92916e588c72dd931f4c482ade7ba842bd6e6396219c57add934b4ae4a9b,
  0x1eb67b1922b4fd2fc38878993253f54e5f95f8b15eb73d89631e579ee56c30c734c5b8a9c9a9e3e25d3116e81588c318658dfd3a4eca298f357b8810a7a2b249,
  0x56ca70b66f27d3b15e9c9ee6b97e12957c
         ]) (by decide +kernel))
         (br 77
          (chk 9 4 2 2 5 17 (p512 [
  0xe1af01186f11534ac94a026b99c8f61c5c23cad61c74152c37a993111177b97e444c9819a6a54e8a920a2dd5e9488f5496b0334c23c7b9ed865fa5669a756325,
  0x2e3e17a88b0cd30c780a5269d540ae63b0cbd338f1414bd2d4cd5b863b04cd2bcf6d71a65fd8630d7a304c33dcb55bc7c3d8fda2a520f64cd2941b0cc978cc54,
  0x628f17a7a95e6b8c930d034494545c5b8f182843dfc7b2dd12c37b8c720444a3c2d4af44b24b39866b9457baf42da06b720a0e6b718ed3449ef7b20a2250161d,
  0xf263b0d0540c27e229c9f20fd8651e0689808f1214d322ec140c1928761a968197afd1296998e30c873cc453a10e4fc4427b113f57a52be5ee3f45be2261c0d,
  0xed316e8115329588bd3045e9ee5296217a872befe7b1013dc0c3d82ba1495ca97a5162e2d280a1c95c5dea3f50196a3ac34ec4481982192d37e8d38887ea1ccd,
  0xbdfcf62053e35c7517a648872dc5bcf60a8ea9e061534b204d313129c894b58e9e9315cbdc31dae3ec042de961ecb75388131d131f14b29c90952b982ca58615,
  0xcaa1d923d63a21cbf8ba7586182a734cf93dc8297a9e9ea8f98e4b496c15eec3135475869d08eb4d7230d3ab198bf49ea02324bd3388fa24f71297ba9421d127,
  0xca5962a791f9593d8285e8ce508b114cdf7f27aa79f28290153f4e7b698f5162404b14098f551ee589f4a14ac5feb21ed2b52cf79ca031f2568f8bf0cebf91f,
  0xa127cad14e5895b0313a1651f5391f4b4f55b8bd568f940478a02ad25ab78b9921e2ad2f4f58eb
          ]) (by decide +kernel))
          (chk 9 6 4 3 6 17 (p512 [
  0xf11538f75f85f2fc3e92550a0c530f5a2c7d5e139afc7c8fcaca08e2831ee29a3eaf5b8cd31d0328e8f9923264aaf10281c451e7b11f53857a9cd73d92e96c3,
  0xbc830f54958333222578539cc878f839a7f2e2847d4c4829f27eccc78a2241652a741adc22292bdc7111b1e2993111c5694e3e4a55d2f650bc4fd0a6c928ea79,
  0x57a3c965ecafabd0305e5fcce5f95f3d53cafc04f6444d32bc638fd398afb1c5725a3c515fa35ca2dce7e3d4fdaf9ec31cfd334e64e43f60a9e9ccf6b78f93d1,
  0x5ee539f21ef459da3a5b16fa38f910f11ad9ed1e9f0ceb9b1e20cd32aacd963732be62a2f8f9e8739489ed8d2953e063145172f8f2bc8325257ac7070c19e98a,
  0x9bc2c4c953c5c21d925f95e29ca92bcbd0ed1f3b1475fd5e1d883ac47ea0e52a3c9ea422649105a6ba751f5e91f52866c1d62afad9ec29ce62bc873dcf632432,
  0x812e6fea70fd4951e5e9625b05b3e56263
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
private theorem b_sub_7 : ClosedState 218 (0x2000000000000000202000000800100000000000000000000000000, 0x82480007ff400000000000000000000000000) :=
  (br 133
   (br 101
    (chk 7 6 4 3 5 15 (p512 [
  0x8d1c5893a8733e06334f12b50520acf17294ac642a31629493a3d47ad35612dc7aa5a82d1ca9ce606af2024de3a9290123af13a905474809618ea6321589f2c7,
  0x4a97c055543d9c829ea4e5833709e272f59ba745b962b897a82d1c3899e17a3bc04335eb392b45e99e3b8f533a7e0e4f5052b461c766e274c3a38c37c88f1dc7,
  0x16196a5e2
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 18 (p512 [
  0x8a02c583959252af2330316f53d074e5e3310a541c9f82ae44149aa64a57894d4a53a5c880d35394db0c669312e52982ac44d986cf0f14b50331d395bc754721,
  0x2c96e5d8e31cacaab2d20a4b56e538f17b94f8192d3c50563ab463a0a4659a99979194f54919b019c93526263a3294c15822c7495554f1818289196b3425f2d7,
  0xa5b3dea27b31564f57c851e4b074bd1917a7a94d97a927f96183bc6c630535474cd2dccfa964dd9e5ba8cc7b7ce44b49f45881a2d524155e51dee142a4bc56a2,
  0xccf29f05818cf30dee8b0f53dd597895953d6e5a97ea35c83165a8cbc496946f910f0563cbc928b2c750752cacd1de24dd2f32440c7ba5f7f52e8ec317a83936,
  0xc9354da8d03a7b0cb4ab28c93d4654f5bb35e22dd037f82f47aab32d61bc43d40fc058659d7f0319b193e53a13ac31554058703334fb1ec968f5678f5618b769,
  0x1ace9ad044b525a3d35ee2a4b528f2d0b93b84fd3d4716e314f2509dd866382471f3114d9ef151c1c1ef2d7a9f24b46790151cb3a964da8c9eaa5ea8c89126a8,
  0x4f9ab0c7ba6ecf20a969054b53e0b26193e3acc68e4152d5689ec0ca14b63a3345ec756ab778d3482a6a2930521cd65358e0d65e9eb674dc43a4a7a8f55ed1cb,
  0x8e9ea969b91919a6b9eb5d20b2da3bdc53d476baaa8e88eadc92b045896ea918a63afe024b498a4b4982896a93474fc26f25a3a7ef57b882949969794c67a4f5,
  0x2026b98e53ca7c046bbd55e1ed3acd16e31d0111657a3d362fccf27546b51421aeb730e0256a0ac11597aa0a4058f2d1f2948ad35d
    ]) (by decide +kernel))
   )
   (br 101
    (br 99
     (chk 6 3 2 2 4 14 (p512 [
  0x24aaf042a9b314ede65355a524ada3a3a53d1d97c84f92069aa4a4765a59c28d9a8e932b1829f3011627cc7c819725363a9d
     ]) (by decide +kernel))
     (br 142
      (chk 8 3 2 2 4 16 (p512 [
  0x628458b250581830ec3013e65a3253790abc33c4a861c0d525a90320678b0d4667232809eaafa38cf1fb19193011e64f47e97ec98099f674b8b1a6d532be6e9d,
  0x6b134cce242b133e6e30ccf4decea3136b1882e1c9b20a4dcb53b25f6367864d852d58c7ea06b720a819fa51e1e021fa90c059a69a5c2a5398c912808814058,
  0x5a3d4a53c51e254a51e681c05721011ef0e27add9a3c5453e4478469db3c4dbcd6a8b06b172b133b4c53cad58c908372d59f0545cdc69a02618bd27c82ac2cf2,
  0x57ccf59d471672dd864a9
      ]) (by decide +kernel))
      (br 78
       (chk 7 4 2 1 5 12 (p512 [
  0x204a818b2b120e1f9eca2a769f5796d13951af478cd44868e8390746571a7a8ac961bf4234af2a4be8a334cbed653d9cd1456d925ecedfa3cc30e6a5ebf5eb17,
  0x189dcb52140d9261c0452962295296798621c2950e2ba5c9f16a2f52978b3e0ef517a2c5355c9ea146f5206b909b40e625cac49c97335678b534d0712f3b5159,
  0x10740cb525a81a4a619f6c90cd908b98
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0x29e630d9e58cc4cbd160630c61a0a78b3c6b0ad7eac4678cf7e9a658a7c4b9033c6b301518f91fa80a6ec3119225fb45119225017ed8c9c9172dd6280ced5f1f,
  0x3434e0e665ea34e6b215892d182619e283c14f567ca43f62e34c5b1e6cd0d364a6c624f97ec5c7e8f14b59a52c042da6e1e30598a768bb3d2e2a480a0acd25c8,
  0x49521466723f68ef120e8c858bd4657ecdc7ea8e4ba064dc9b296324e62e8f51b3c5fa0a908a93ce060a382b0de217b05564f525a82b0c79c9481a959a415393,
  0xaa60614ab9182b194f4c65a2ff2f40cad3cc98bf70e3c5315bc141f6b92970f19098a9eb97e9f67acdc9d9eb174b883bd49ca321f68afd0b8c1d194f898a6af5,
  0x24144da04b964a02af81ac4549374f8f5a38a92d60e7da32136a92d4c31524fc1c469626496b197e88f0b9529428b09ea7cb4a3882a84ad6188b5fb042957247,
  0x6a0a5cb0c7c91e7a9729f5190519a428d32bc85255fa45e7a3366a335ea2b49f30d46b99089b23c8ca0a870879b93c6728c98946548c953c9b17235a1f0e8b24,
  0x698634d924c60a808af2d6324c457cb1d1d3b57c6501479312bc669a71941c4e4ad69a55722e4bf19a04b911668a2e53d9d9017aabe2e415012831720a8b86c4,
  0x2dcd66996ab926c45b0d92f119261a5a81851bf52d1fa819f6891d57217a2f59b0526cc378a04b3887535251ecc312e97adde254cf18c8a0a5d5328e2e81a3c6,
  0x9916a4c93ec93e451af481b0c7eadca5276484fda79052f4a52d4ada4282a9e969aece7d90781a247a9d459c7d8385c9866b5b9354f57a2d4
       ]) (by decide +kernel))
      )
     )
    )
    (br 142
     (br 81
      (chk 8 3 2 1 4 15 (p512 [
  0x2fb1ae7e8af47d6e4bd8e07efd25ad759c5cadcc7799f247d4531563162c729c7ecde0a515815953726e9d1fa61a029cbc6335b18645863b0c29d869b82a06cf,
  0x2f507e979375fbcc80be49b9a65fa8e47d8f0520a1c5371ae021e682c0cbd53866c0ca12d562b7c5a6c4056e90880a24c52fc90b1c2e4cd40cc75bac60a789f,
  0xc34b4f925a7aa6f05464af1213e5624e9e624a66d1c3bcdc53d9d861a6c33e5ae2cec363850b0d3759d1f172f35b878a33030954d65e92c046b97a5be
      ]) (by decide +kernel))
      (chk 9 5 3 3 6 17 (p512 [
  0x3ec2589fe4b539638fd40481b247ea023f592829647fac49cb1d06fb25a9d9014b50345bcc3c5375a92d6690540c7ec055e40d8e9b15e314a12beb681b0e42b7,
  0xa162fd40606af20640e0267b1d3618f0322cbda0281abd8625f033ccc329a799fa5aa0a186a92bcb53cccd35c042660282b147d8a6c15672fe62cf968c6a6e3,
  0x8294a5156a3ede2638373c6c650441c0e7f3b20a31501819f2af4583f55e41482c0cf145becf61dc2c4628085fc159b0320281a0a3f4f11e281c056a3c59a972,
  0xef69b92866a42ad3f423d3a45c0c51ccd7ec667218b47f0e9f9a6ada9cbda3269a0747242d725a07781a438b4d92d47eb6c797b0ca09032027ed8c82a06af7d8,
  0xe9b89dbcd4e40d7e4653efd207251fe78a6478b1d1623e56a5a78bf4c74db3c1ed5b2bd4e6348092159ef69ba39673c4f519a548f57898e4fe0659c7abc4c740,
  0x3929033e67223e96b4c1ed930397b1c26cffbf8d340c4b8bd28537374ec9db1cfb0c79fac767798f340c53d5b809f721173199793f92afc7e9053ccfd7d8c39f,
  0xfcec2bc9d24b014d91615f3b26c459368f2db2f4fd1c40de617292cecff698bd13b013e53715a40cf12b56a5ebfc57a7d36d720a25afb4ee42819f20a5819ecf,
  0x31613a7b4ddec7aa3ea78f34f88f5795b13eadbd5161727fac458a744ebc450c8537370b91e29f2bd361e75bcba9c4
      ]) (by decide +kernel))
     )
     (br 125
      (chk 8 3 2 2 4 15 (p512 [
  0x1a5c80a72c7274465facf1595355f4bd6ef74dc7c17eb9486320fd2e46b5bbdc173895942e5ee9f5ba249b9e6c51313cd293f4a3ae56eb11455bcbe0a789f2a3,
  0x14909e6cd10567962819033dd9b3116240cf31167bd1c918c91940c64a6cf390ae56e0918299227cc9404b1459e6b9098a6e329d5fbf441458993033c4809628,
  0x4058e595724fc858305233391fe6b99e1215160a64ae4ff45903514d73fc5fb35372f0b15b88d5953b2deafd358e8cbccf91625e92d214608bd8ca6d7281882d,
  0xc92067b9314856a18e8d27e5a2bc41cc52d668515ef31163
      ]) (by decide +kernel))
      (br 173
       (chk 9 5 3 2 5 18 (p512 [
  0x269d8480b06de2147b93a428c9b09ac6793aa129ea0a8ac55498ec309d4b946314f6f313a2caf33e47c9eda66396e4588531cbfbe517618c345d5ecd96a7707,
  0xf5285a67b79857af4c90c97aa8a192f5359168714a50856d8d711ec9ac0546405821ec8b33d3a3c44e99e85587022745195e399ec8b13a67a14699e3350c9aca,
  0x31e525247cce55515e9f9ab348ba9eb38aad254f283391eea0a7dea29f052aaa7bd47bd254229ea0bd66a2deff1fa9d1927b22d5f21618414f57fa52d32dc172,
  0x856af4f5405fa31ea331c7aaa5ee3e4a9a8afd3fd5e2f464a8afd3d4ff4e9ec9a90127dea5958a28b051eac57b8f533d057e8ff57a2c3fdfa4e5491455ed5632,
  0xc2f60aad528f5284870f57eabcc710e2f490a84af7f9ad924143d6029c93ea31394057a8292f53d67416ca7a845eb36f595459abf49a959b3ac2bfa8af714697,
  0xca7ab088d47d1956959808877aa8c6497eaf7e84ea5afd29c2e4b1afdfa6ba8de7170af7e867405f21ae0a3c4829ee87057ce68aa79ea0fe0a7b5e905485551e,
  0xb3b2eb9798a7acebd28aaf47d877f7e8989454c457a765392ec9699865153b67bf67217a2dcc7a7b0c58e0acd97c648092d405ee578f11057ba6d823d496adc8,
  0xc31924b572a9e0461db434e925b66aff58c25b496396f4f1fe29ef13de933d97c1469869879a62d333d725158634d9b1f14fb8abc2b29ed9da65bcec326cea78,
  0xbdc9689647d3160b1c79cdc51a6e6391f18f2d32f4961ade9a09b7ea9aa311f23ec161898b0dfaf71864ed4969879a8d6e3f5ef972929489dcf5537ed9efe1e2,
  0x7a9674b5e67fb4c4b4f97b92d7eb0c2ddfa7ca8c4a54bb3a6e079a466278c7c564c9485a73b7e87adbd5f2be7e
       ]) (by decide +kernel))
       (br 157
        (chk 8 4 2 2 4 18 (p512 [
  0xa324cbc152d3de4a2cef383afc305360b6f52ce5b8fd8c85fbd4f183a2e06cf1a634c22c8334de63cd1ea704b798f369b144c495465e681ac507829193cdf2c7,
  0x62b11e29c9e6948f641429dfab94a4f1405372118226c79a4ab1828b5162af64c6606b71e7071677a8a7252aad9d4714e4fcd32e6cf89829038c898a5af340e9,
  0x3dce5724c64278c645293e29cb61557ea1d371704ba6d1923e06789f27f8f38fa2ed7262464a7315014fc4fd628fa5dfa1ee9b0a4cfd1620d8a7ba34336529ea,
  0x25cf165cf70f63e5a7789e615af13cc2c662a29e2fdc484789b2be8e7bae545a68f3242fd28ef128f45bfc14ff1455799a3cc3db24304a743dfc
        ]) (by decide +kernel))
        (br 77
         (chk 9 4 2 1 5 16 (p512 [
  0xf25a2fcaf7e8c378a759224a82b04af3f47893152e9e9f94f16f4b5ee426b8a5b04af8fa9c789fa3f642a7a749c97e6b845bf5254fcd72fd6a2dd3957ac5ff03,
  0x4af74a45c8e62f6b721d7e5798647de25558ea70ce51e625688f6197eb1828594c4af172b116a2dd5e2c67f1916230dfa53e5b211fa30cd731e5a2de7e2dd5f1,
  0x51bdd861ea5b9fefd1452fdfa7ca5acd28a7fa423e65a0f9ac94efd4847cd9d2f8b79c5c8fa0223dae8c89d4657e28a7acdca091f7ad9c6bd3f1625e5254d56a,
  0x9ee3dcfd809fe28aa9bf52f8cd2d871f12d439fe20aff339313fd452e7163f480af505518a72c4464f5405fa5ba724d5214f5491eb671fb1fa5a8cc594b51d6e,
  0xa53b1d8705232c5931404ff4656e15c3f29b8b4b4988b1829ea7b8f7809ec31e0aff2ce538a73dcd73fd4b808fd3c6329f6995318e3dcc7b3c14ff4056f0d37e,
  0x84cf90a5b8b798a14b428ccdbdadd4b0592968f4c456a85e234dff252ce407165a6962cf7f4054b5557234dfe52d1f2f1a65b8bd7b94efd24aa68b74bd01a4a5,
  0x634f1ea099ec35e8c927d5efd17a5289923d92494f72c47eabd2f1923f3d8c77f8fd4bc6097af10f97ba3cff4f8ff4b44c68a7fbf458b344c4f929d7a2ced32,
  0x619e2bd2bc1923a93e58be4a798363e62f31
         ]) (by decide +kernel))
         (chk 9 5 3 3 5 18 (p512 [
  0xa88bd560251e4a0f5359071740cb799305cb851c5c7c8b95c60a90cc6ce4bc27eaa4650364a026b16e83a787b16e4e5195399b588c9808f74f93a6b8fbf5874b,
  0x40e0a47dfec135882b1d068f125828f94862e81a8c4f51f829f23264a27b053e4aac9506b70cf47c6b81a3257d552ab4f5160a30f0547dff2f20a17b474be327,
  0x45c8b4e99a3d9177f8c91471741c7b28a818fb1917a96cc572bf7e84960a8bbdc3dd4d82a2c5b23241482bc64a23eb8aab053fd827b16751d1629d1f465030a7,
  0x2e41ad7a146bd5c9ea870588f76f4151f45d2eff1eaa72ce968519ac8b29e0e809658cd3c45cff4191913a609fe3cd2f4b8b151c0d16cf2ca50a5a414ff81adc,
  0x658c1d3959d468b81b3cb392f514c93fc51da67b19e8b0f66499f6783a2ebf7a85e98a63841d2e98a1cd77b905494a3405179683c5170545d3e57b4df22f51f,
  0x959225e649ed7ad37885392e8753c57bfc4b9fe3d95ec918a538f325d927f8975e92157c14579ff1f0afa8e068bb5c30eb38d759ce38b3cca3ace8394f59d2e1,
  0xff116b11ed2f81adc2bda61e6b734f0e8b9313352d25ad32bc81a5a6695e3cd4e7b63a524bcd34b4af29f035cc860a41d2f28c669feb731cd713e47c7b22c6bc,
  0xaff02e716f327c2c5465b1923ce6b596b92d464798bd5cb269e525fe27c41e8a98a1c3ce9a9294f97cb4ff04bbcd254bd16519eecf0f3819ee10ef745b1c294,
  0x61a8e27248a1c7b8acd1ee294a0a4b6dec37c8a3a5ab794cb731de60f731cfd41b0d9e09f61c14f3b3c1c5256253571619e6486de3f44ff1667b0cd31379fd26,
  0x192b2abd4912d668b78bef34bc78d8da65c4cf1ef8d4bcb16192f0b7d352fc5b0cf3638d331ca727e699ac83519552ca419ef4d9bc141ac5569aa2dbd49
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_8 : ClosedState 218 (0x2000000000000000002000000800100000000000000000000000000, 0x2082480007ff400000000000000000000000000) :=
  (br 159
   (br 81
    (br 144
     (chk 8 4 2 1 4 14 (p512 [
  0x218a9ed1dfa0d79695f05808c344e16ab0ab5b94279896bf4d73dca522a6a3ddea404359164dbf4d7c3937a796f4dc5baac8e9fa8090e898cac721645bdcb6cf,
  0x5f05405722e5ea42d3ab119a21461cb451cf65bc4461abc57963358291134deaa520a9ea0220ac74e511276171d0aac168e2529eac501a58bf7dbcc698b1a398,
  0x35cad26ea1a530546450d230b20a629ee8c8fd31e2620e162bd4f80adc82a6e1867dc1482c2d8e149569
     ]) (by decide +kernel))
     (chk 9 5 3 3 5 18 (p512 [
  0x35f4b3e1c82856c7e265fd2c2363f8b10e89bdd36274c11ea8e9ac2baa19c95af731e1647488a32c362c6190f032f685a8af7458fd294c725a88c4cc335d56cf,
  0xd4858fd48a0a1f37b5150b18b0556b0c4b58e69a94b398a4a5199ca02b745bdc7aada35d06a79861eaaca3c7aca4d62dc92a3c619014664a1996e5b7e889adc3,
  0x17d8628ad829eac313961ac61612256b0d0120230cb1828d344df29b15a899eb0b1727cd154a0a17ace54744c24a94984a748885972f53f6729b4056e217133,
  0x6189b1732f30455c457f0b1ea438de44505152d7618f9898d73d4a29ae7ab0c61c0c619ea6b96226e20932c3888f481aff160cec3062df45f0be712fd8658c15,
  0xc6b2fd570312e21ccd30c61ac501a38b39424e8ce80c44f38f8fd4bc315056197f1181bec53901245025c91d16a50bd5054bd114191d2530512d1925e9c9ad11,
  0xdf1f4b6973d2969e8f39c91f47479e1e228ca745e9e6c5c0556fd0d67a8fd29294c163e2de022d26296e6192953b1705444bb8f34e98b4f29a7ac7e960b78ee2,
  0x2e7a0f55ed1d79c460229c971e6b731c10e7161e2c6294d898f9669ea0c556b0cac8ce80ac4e34b8f9132263595eb9ac44b897474b156912489e71f1114668a2,
  0xa3a230518a55932889118ec044460b2914992a3a79c7c898506aa22ee71944c89d2d6259d111f48f23288952b0a6e8b062c4d6353e2296d
     ]) (by decide +kernel))
    )
    (br 121
     (chk 9 3 2 2 4 17 (p512 [
  0x698f014e89b27a3da02fd2ac44e8e1eda33ee0a21602c70997a8d23ecfd4058e4d8cd548c74f49d4056a475568b58831d29a39838ec04808b67e9429dac5a721,
  0x71f4f63a282a588b62b1d3d09b4bb3c67c7e273914a6393725ac7276cd8e888a2d3b27aff4dc194b5829fa4c9424766a4753b16a5bc4d06c7678596268ebf46,
  0x446cf3b69c7c5bd1f82a2247c33ebb9f404f51ae4f4a94b458b360b690cd34e3e62a7688d1607290c56996e968f5818b786999e974ddea63bf4accb6224ec7aa,
  0x13db093aa0a8af5888c5256a091152d8ac733e274710116d6e44d563d851d414056e67cae060ef7b35c6b91d3f6f681aac1fac3a6ef6156968cd2bddc6f95a5c,
  0x635e22b7b165b3d27652c6b26cbd84f58a3a9de64bd889114ad6f4ed0130488a9669e5659d3b4ad014ba2e06cf18e7c8b97ea92818d716f9da8b030b1a2a56fd,
  0x66d84c735c69a6e153612c5595c937a0a5a4dc4da776f2766b8ebf45c9ae5563b030b12ac8b16aa2b4e224746b66c88d2e0635d1120
     ]) (by decide +kernel))
     (br 151
      (chk 8 5 2 2 5 15 (p512 [
  0xe52e064146497b4918e5ec9461a969591944482c0d3747137837b8d1bdd6703f62ace53a2ca397e32513444f93f54e324f907def2b9e9054f4a49ee9ec0d62d3,
  0xd4fd12d454748590b54876b9b162234795b0c8367813b1161d15f642cb5444993046090b5b99242c614d82629d0b61ae44c90188a169d5fc0c6497a44d8622c7,
  0xfd5f97f4e48761bec4390b7fac2a2972474c594e87216ff408f12d25ac049e8a2a3ca13fe9305444a3c753652d69514488f14468f2b49435a8e8896985cf5862,
  0xd1c25af166c2d8e4454950d474644b53dac9eb0b28e31d116b947232c750a6ca3a163f539638fdc5a2deec31e244cf15148b1723f5013c52e45a6d9e096ae516,
  0x284f12ce908b5335ee3b8a125b13324ff639136797f0b28e6682dd9a7abc616111a3a1687216b76298b223476794952d2b1a733d6296
      ]) (by decide +kernel))
      (br 161
       (chk 8 5 2 2 4 17 (p512 [
  0x5405fafb11641592589e242c54bdc47539859295bd3d29d5af16187735c4b5498592d5255af130556324d78885cb3d6f1597ba9695b0c9ea22ab7e8cf4adeb21,
  0xb8a747cc70c722e26285ff4b12b638c757e2c67c05faab0ad31d35859054448891e4ba0c6499e5fa2dee22c2d841bdd8657845bdd73113c42ae7a7b8a96195f0,
  0x63b253957d2c539ae639598e91f31dfb2b20a28ab71de5a1dccf5096729e8994544f164051d2454541adc82b5d5e4751342d8e474b4969c8c14ff0c756cad134,
  0x293594892d63bdc4947aca494ae6d23358e16e9c95a92a26524ad45da496a4ac7788f722c41916f93c47bc15fa3253931c7ba7a5f91622d9e4f6eefd888b8b3e,
  0x22cbea936923a9ab1c7a9062dd92
       ]) (by decide +kernel))
       (br 133
        (chk 8 4 2 2 4 15 (p512 [
  0xbb1460af4609e27ca44c70f91b4f56198e2855acd9cbdc8ea0a3c48b3dd0596919508c518e4ac15192aa66c055e4048298f653dd49608b7604a15251d9ca2321,
  0x67288845a9c525ea55855d1cad788f54b5194067288add6a15b1d465291367fd2d5919f0148c0c94a6a829ea15a95cb53d4648cc156e193694b6222dcc11865,
  0xb531556122af31d863d52d15696986af31cb0cd5822dc668c357a44b531c23ca1b293b1d56ce46695251e562da0251cbf22cab3fcc316e8096d822a4c517a62b,
  0xf53fc2db0caf11ec71ec2a4b62272d25b1d63850a0a62b1d5e15e62cf5414656ab719a19a5adc5192555e458
        ]) (by decide +kernel))
        (br 103
         (chk 8 4 3 2 5 14 (p512 [
  0x2ac2889822c725444c130d1f051394d63a3c88eadc8ec94c382bc52108ead4b720248a55725953b7f986fd4594b297251ff391fefd0fd475fe4894b2144d8eab,
  0x942daa68a0ec7320dfe1e41b9fea71dd1e304ff20a608f2b74e42960a31672f1192569659d96211f1f2c48cc163a2de264edfefd0bfd9cc53edfb214b8912949,
  0x244fd47b04a908326c82d25f6f720688a2d877f0b93c6762c5ea3c529253197f87ed14b93c63ab709b0439365b7d89b7abdefe63905106c15bc4c398bf256762,
  0x8a958a9c2c5727fbed160913f4d63ece6c116d3c5f6c70f1529628b61888c14f10a6fd116928c77eb0d368f2c629e765f888b5c7e87520ad77ba6c81a228b7d8,
  0x3fc359112fdf6c34ac7aaf6414ff7d94581a2c6b9fe6388cced873dc8293b8e
         ]) (by decide +kernel))
         (br 143
          (chk 9 5 2 2 5 17 (p512 [
  0x308c986fd4960a8f818448f70544d390c988a263c51362a02fd20a5c92b8ea030320a80882abd137eb1c516062bd6519282d142bb014ac75fa89a5c8ea9d6eab,
  0x8e9b95c1871947a7280a9c1bc5747a5da607356c65016389ec1513474538a759d93254e44955ad714a8eb1de23154d4948ec045fcfb52cf7139687ea8b05474d,
  0x7b9ecc331c3dca7bd8f70c7cdae2a3d9d53a5add37130f6829f215b1115e64d1328a4ea26af26cf63349d47bf4f961bec3292b16d624e93b1cd7b52d37095b0e,
  0x9eda65552d40c40c13b7adc29d36958d6233054451f630a964bd5874b09b69d923c57a25c4bac4a737cec3f4f625da61d8962d82b8fd15d5e7b9d888897969e2,
  0xb0c7b9451612dcf6fd23d871110513a8092ac91eeb13ddec7e846ca9926ba722c5a67c882c0c2c563829f2fd23339618b1476232b14d3f4b13256e04d9dc6f7a,
  0x8e94e7b962b70fd5eb4c5650508ca75b8a2bf4f161da6c93e45160a464b729cf73e5fa14f0563
          ]) (by decide +kernel))
          (br 123
           (chk 8 3 2 2 4 16 (p512 [
  0x516c7ea0a62cf488a7260d249e925a4c66968187a86b6098e415113ed9cac90560a8423c7d2858b82c0c88c4d362e4c716a4452582c0e761452532582c0e56b7,
  0xf043af5f61111c4a547a6c8b25c3f0ad2c5034d9eda65f8a10ae5b1dc7b0ce2da078b0b9c65615250e3f57efb1491eef68b61dfc829675498e07eb0ace3dc4d0,
  0x2227e90c469b1869d8cd2fd16fb193033de4c4150e2b87ec147a9ae3dc44414de9718b4ad4e3db243e64a1f29b1367b88a95a617a3dc4420c45ac46f82b1df68,
  0x886c31f2774d844e4a31c4f88b0cfb459058183b9aeaea5cc71fa928ad3c6264e478c14458eef92a694c4488b1e96c306f65d13698c335cc718689be4ee19c1f,
  0x69ac4fd29a7eb0c30cf57e97ec916989a8a4b5fa30e72f9186a728a3367696b1c21c41522888877d9ad862227a
           ]) (by decide +kernel))
           (br 163
            (chk 9 4 2 2 5 19 (p512 [
  0xc586c51a634d875c89514d3ab17ea022227e9ee0a2c234cc769c4598e53add924452d69d86fd1e2609fa88a521ed630555c848288291ec75fc58c0dfa44de2fb,
  0x2920b4595a96b7296c3818699fb1d35c92a7a34d03a9941a28b763b1482ca65a27a29e2681b249694e35ca4d9553928b922d45a69018ec1482ca5e2ab2223243,
  0x635151d6998e2d4a908653a0ad316ec79d8c310eb12dcc75090105e775e854c449d88f54ac48ec045dd629ea03391012c47169cf69d5794b14e5ea3cb29058e9,
  0x81834e0b4b15e61a072b53880c753a0fd6497ad362bc4698d362d4bb38cd52c9b34d420f69d54cc76292b9e83d895bf586c578c4c61a3a5c96a6091321ca723d,
  0xd3a4448192b57b0c82986186af0a6d3a2971416a6811a6618d330ebac3ae4b9a7634cbf88880d663a9d58bf44ae2230c3e98a809ec8ea5262cb5a666b1c47592,
  0xda3a8f5aa8a08e936b747c1464c069a2d4f59cc0c27af54ee224ac88b168a0f681a6cc32bea630c95c0c6483ca7ac91bda7015c89b2f4a729695a3a8cb0c33af,
  0x14d28a26d1e404f93d987112231d058cee0a12d9
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 16 (p512 [
  0x62305b48ada29ea5fc6b96e6b40466d6726ca9c0d86458f569a9c4056e5693b5ecb73590153aac14e4eb353d7fc64669874d78a7228a81c465a14e69c164329,
  0x55e0d7f61e8aa7a2711226f517efb14e585453fd8a415ae0d782c6511a588f52d561af117dc0c668649feaf7e9117ac85633d14e808c917aa594b66952a989db,
  0x5260a8891d182f140539446562dcceaab2b55a8b031367a82ddfe88c0c97192d3a585fb15554465644488d2d7b55bf444556619a721538a7a26f940461a27730,
  0xc0cfb11140d561faabbd8a59054751ebfb4ca2afc57adcd78312d1eb054851d44ef64444458681adc2fa58bf1adf76f6282da8ac32ac971561170547a8ad3125,
  0xc63adc4b53b8ebf53990aac3346b2ad3b3fedefb1ae2b9fa5bdf6256b7819371e2a5a3d7f65c8e956336976f69913097478f65fb4c69882cb51195aac35d2eb3,
  0xf9596ba6e23031255b95260905474699ae4149d57a07257891d2fca7aee6bb4cc713bb7a3af19689abc5039c85f98a5b91f1d1626397e29cb0aceb79dc45fa31,
  0x13fc909a315ede3c4a5dbcd67b1115c9fe1369da3c88a96276ce9b9ecffb7af41a7649edfab12b2538f613b5b9a6fd8c87b0f62e51d5ba2d4b05bbf6b2a58b75,
  0x105464f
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
    (br 157
     (chk 9 3 1 1 5 17 (p512 [
  0x61f41af111bcaf4daf4c733d1e2bcb3a8f4d16a2cb4757c5aa5656a42b182a6c98905c5888c0571b3b2e485450b182c468e446be8b5b9119c82fd6a4eb3e0f03,
  0x8357d9764d9f59dfa8b7dadc09fb0962334c7053c5135b9112c57e2959e2beb3adccf19e7320a5b18a7e8cf899294854582dbd074341c5898248488af496b272,
  0xfa31d9e8b9e2485392ca5946d3a9625b09e1b94923cf15791133c1f69ca0a3cb65344c4158e789974ae8a2ceb1adeaf334b68312d2a5210c7516df4d82a72789,
  0x60a80a5cc7d384457a9f47ca928a609fa9ca3f5b4782a622c935cbf2f5f618242889514fd8293ad387324aa5226969faa17c8d3be50558b4cfb4d9ec5a8c72e5,
  0xa9b050bd4d94e5152d3e47ca0a9b1f24da2d3f111113f57a6ba0a5798e162cf458fd25a7ec451741bec649f2b792178a6e334d7192949e3134b97e63864abe3f,
  0x14a4b57a335317e
     ]) (by decide +kernel))
     (br 77
      (br 103
       (chk 7 4 2 1 3 13 (p512 [
  0xec30ee3c481019394861657df620a7ea62c363888bd48cbf53a4b8d720a7e92e7754cbc788de4e896c057a4883d672912b616a31825b9461465696f5b7ea9713,
  0xc128abd3f4b28973f662b71fa3f6629c88b96a3c27c912de9663a4213aa6bd6de5be6f0b173b78a
       ]) (by decide +kernel))
       (br 151
        (chk 8 5 3 3 5 18 (p512 [
  0xb3e4ae2d45a8a3cb47d82a0288c0c45bed1eb725a66a8a40452d2d6ba8b0520a8ca02cd20a3aa02fd6182e6ca80c15253f47ca227ea244460a5164a7e9d56ec7,
  0xe46bad469a7622bd15fa29e2216a4a06f1206889fab9988fa3c478a6501187113e63e2b52b28aa5bc49ca8a7eae4a2a97470f5515e2405732dc58b90f54b5e30,
  0x80c7c80a3e7dcb5724454d4eb0c5159a42cf93353a4e51e4146f1fac33d572b108f9497a9aed330c4b68a66a32b98289bb5cf528cb58594504393ef569a3c69a,
  0x52c888b529d3e8cb4c7aa8a09f5487d374f4b4a8ac1122a328a6bab44c60a7ac2d19789595148940d49202f5152
        ]) (by decide +kernel))
        (br 91
         (chk 8 4 2 1 4 15 (p512 [
  0xfcc4a5c4cad406232d09f62cada281f42c8195e8fa44ada5a0252d1342e8e2b4c74054766d0b52e5a52cf942c7eb1c7cbc4b3c6443a165e9eaa19c90b45e5725,
  0x147527cad8892946498a22f540e72444f57e9675c46398248b0d038fd2c4ad47858b918f494860a7892956a024c463b0d0144dfa1eab795a5ec2d179c9452724,
  0x4788a1612e50c452957d2b7a831e22fd42d5a5bc51c4d035e866bed2b8bce4989ea22e8298ec3ad83d6f7114168e9594785c84859313d4af4f60a465294c5e24,
  0x1054445a8ea2d53e56861c4413efb989870515af1a691726266a2f4722e8fc4c568f945e8ec37ed143f62644c5195f
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 20 (p512 [
  0xf35c81a02698ee579ae9d51ac4284b58592d4e62216ca3445395889cda52d7c8fd13e3d88727c997a9731119a4b5391facd5e8fd5c89f2f56af969898c958e8f,
  0x8af92f42f586ad51a945c8b9274668bf4e99c668cd2bd7299bf890bd50526e30d3afd19a993d8338f6fd07b4097281b347ea4a699ae9d56882bf4f520241a04a,
  0x60b344b64af91e24452536af41f2c73c69696a42adc987893a5fcb40fd2c2765a1af293c6976924a3e453b0cbfbfd1482c845de0a445f2c73d88d2430151c5aa,
  0x398bd28a8b92296abec308d6197ab917e73338f10bfa2be4f6242ad3047ea43370f93397a57ae7269f099669ea6b8bf42cd77c92d10a56a8f456190528e6d31c,
  0x43d896a450136932fd12d52e8e80c941edfb2b5f9253f4635792d0f633903690449ee733719b85a75aebd08b5f88ba173925725788911ae5f9a6f9408fb3c50b,
  0x53d9132b45ca2687888ad2e45c902a31ec495015188d284ce05f698dea319ca1308853a9dc9aa0a11a78ab5015199aa714228e023a880a34751bd4e9d618f51d,
  0x3a96fd0f1568f5204ad1a64191a63a76223f475125afbc60a28d7e1f2828eea340c88d2d4e1aef515a5fbe4f1415427b11362cf55185c99c7ea725343875334f,
  0x81a8f165345153a82a8e6e4b44e8ad29dfca3a38a71f2f1222c7a76972527a988a763939a286d4e89ea629cae49ca5a9dbf89d2e65309d534da4ca8c4454793a,
  0x10122ef518e9b9728f945bfc142148fa9efe508c17ace4516fe485455188d2053a4dc63a8d7f82c4456a06a29454894e414
         ]) (by decide +kernel))
        )
       )
      )
      (br 69
       (br 129
        (chk 7 3 1 1 4 12 (p512 [
  0x899b699785f256af47867a3d0710643add6b4b0669cd0697a563345b25f210af7aa0a914c8af4795a88c2c51c5c8b757d160a6292f66bec20e169c95a809eaa3,
  0x97c150133d6f4710519a7a91157a0d6e4e47
        ]) (by decide +kernel))
        (chk 9 5 2 2 5 20 (p512 [
  0xe8e3c55b45528c32e498d1d0144c98a263d60321316a18872f6f94168f4527a22643becf97ea4a42deb395b93905b196b651d012057e2045b1523f35b0d9ea3,
  0xeb0b10a9c89962a163155af92024895a56e4298a8b05619055fd011f285a6292ce44193e272f9416b7452a56220a9290598a267aa02c30f551e0a88c84698c73,
  0x2d324638a3b1cb964bf62623c90b249590ea3a5eb715e27d7e2bd6e27d9efd232f11fa13db8a5643c1443bf56eada2bec5f90144c4fa024a95a628874ed6c27d,
  0x84fcc60a27d0192c445a89c9931318711335faa15887ea7c4f8c94e98a5147d44c62a84ee51c8ec310188a9282ac55ad320a31cfd2fc7ecb4888c73c65ab7989,
  0x23d505406b632522a96185ab247c9529729cc352862d153715c2fd529925e64e6e39a961ed2f3d4c34ec444158a8f4f85ac1ca2c15194043150e3e9722e4c3a2,
  0x13d44654533c448891a509ed3afd2825c931489057e9a74159a13188a72fd33505223016395b26e7ac2c8cbf5010a1678f6cac453b2f16a5494e3d87aae483a2,
  0x60e21c96942f94055a0da8d2845494ac5202ad888cd3d42d8925f11ac71bcf69d14257922335024b4af06741d6232a848299e956392d5c911549132545f90ea,
  0x8ab704fc85ea92a5a52e0a4155252d8f1110526ec52c47a4d6320f41eb164218a3d465252865098af9446260cd28688a84b1b8c168aad2321b521524789f3394,
  0x68e80a0aaf3687cce58e19b4731c4e5f282d6e8b071524f86d31e9a9284191294a45692e4c7968af15e912fb292e4c79c8a1993053164217e62be4f5464b8c16,
  0xf520a7a9053d901a1d2c89a0b2d20a7a9055792d142cd20aaf4883e
        ]) (by decide +kernel))
       )
       (br 81
        (chk 9 4 2 2 5 17 (p512 [
  0x120eb7bc498be42dcc398d1c5e96e1325eadccf4c519788c57cce53e3c505186788bd96c4ccf40d5a4c454e22f52f525b1935152a52d4524a6d1e6305446430b,
  0xf6a0bf482cd462a6b392630358bec2dcb930e62ae8bd1222baadaa76f4bca9a92ada457a2441e331ad8b9a1dbd2f5b84edbd2f4dd86f517af99c905173074951,
  0x3c68a51e5a9f13a509128725a7e9e2948813f4f1a2adc399520fcd61ad2280afcb19633c68a96abca298a0c6a8711329229aa82fd3c52d61ce62e25ea1b5c808,
  0x543457e8b948496a6ea192d98a06c31224194229241a7c5cd1cd62949113ec344d1481a5a35250d6e9f2b68aaf0a15254d90a5e96b5e0a3f462ab50122231549,
  0xe4eb0cb718a274f1899ae3f662f99c89f22657a229a98af909127cc57cd1d0520aada29ec96895314af8855cadc89af43145cadcbf4f95a11ac39c841ce4ad2f,
  0x65092e579a63f4c54051f1865bc4c50abdf241d1144d9f3909d222f52ba2e4be7cc15863c5054fb5c5e91128e6ba2359223313d5868983c53782b0d13908bca6,
  0x11141d474f90580b0c78c4c41622489a6839053f49ea269fa3d1441448c054778941245475c8914ea26405a72109f29d8
        ]) (by decide +kernel))
        (br 129
         (chk 6 3 1 1 4 12 (p512 [
  0x764a6ea3cac6398a66a8a445052dc88a5e5e8ad66bec4bcd65bc2d0e5f882a22a29ed0b52d5e22282a165bd2d731ed4ec30975b8976b9454f52d5792f2c59a83,
  0x22241d925397e6b05b2f65e20ea
         ]) (by decide +kernel))
         (br 133
          (chk 7 3 2 1 5 12 (p512 [
  0x267d295a43c506a0856932f12e522a910e0da997aa222b4bd7ca7478a0ac705bbd6861cd43838c741cf5a3abe5a4b4b72b4ac9aea4ac69a8c158e9b0544642c3,
  0x7a43054440fe865b943638b73c4c7a3892da4f11313d4c7b8d0ede1e2bd525113d65e17b353146297a15a62c954264be5111724ea6ebb9254a4bd504a736bd67,
  0x5b2bccf2626
          ]) (by decide +kernel))
          (br 125
           (chk 8 5 3 3 4 14 (p512 [
  0xf315130c188a6a829e20c131dfa5b89ab4b50ad5bb34968b54b4cd82a944b62e30cb70ad304e63356e9ad0cafa6f4d828568f471193392571926f417eabe8a83,
  0x1482b049127410e4ba75fa63c4c3c4ad1fb1361abcbd92d808cf60b5c61b34b616ec335c78dfc88a626bce4cdb185252d5fc67619af0510257a62fd334e64149,
  0x871922b4c982888d0c7b275faaf3989f0f12153f7f4bc4e95e13bd8c141438a82872829aa6233535829e37fb1d14195fa8295351c6f9687891eb733cd64c45bc,
  0xfd8fa5ea3a1c78a7c788fd26b39a9abeb24149f274cd3c6632d142274ad13a78dfd0e3b86495a4e9ec6b21d5e41478a0aaf2149d4f8c5414f10cf3155a4f93a,
  0x35d4d5053d0b931e0b49182639faa0a84639fa16e26b1abc57cd49a857a74c789a6213aacbf456cd58a1e28766ce463a0a4e4258531ecc72bcb6fd8999a
           ]) (by decide +kernel))
           (br 97
            (br 165
             (chk 9 5 3 3 5 16 (p512 [
  0x2bc55e4b262b19310f6872dd8ea286bcb5315c82b5ae4d6c7051fb19648d758c3f6b298c659e2e5012ba7aa0a9ce549caf66389d4fb3c699723d5014eaf6232f,
  0x846092266a62336734514e3da02c713e53982828a7304a935ae5fb431053342499a6d246d20cd82a4aad4468a2a4c17e8c110560ae53e3257e5a4399eb451258,
  0x968713260a7a9297c856ca53d252c09eb17444b09eb1fc385e4b7051727ca7c82b26df712c2446deafce445e225e4c982dde8a10ebc8e25fc4cf54048b97e38d,
  0x98a263d46bc144396ef90f53395b0110136894ac3053de4c6055e6b91198d9c7c9671925b7a882bd6636f1f217a510dcb71ede2b797377b4911404cd639053d4,
  0x341a694718311948c518efd19a7e95a31d92a3d365a3e416d8e66bf48995e88b144c9523f4c188bd67223278abc45ed265e8a63d8c7ea263da333992adc416b2,
  0xec1513202828e6bd9fa63d9d4e5f8286d32927464a0a9131d5e274a72bcc78f9ec415318f9ea3f451d8254cc420d8254cf622304cd1ec6496ca99fa5ccf47a9e,
  0x30460a0a88dec789829118e89abebb9253f44d38b1e18e7
             ]) (by decide +kernel))
             (chk 8 4 2 2 7 14 (p512 [
  0x3d147893a63c854e5f9071ea88a261594e98f673e65a44e423e4754668ac90e640afc445ea5699a4e4817e9e2a15794719c5091248bc457982810b629b1d6e7b,
  0xde731f9410b6f108720542294a178d156eaf0c94043f542ad2f411a5f7e99a7aac53a5159766ca2a436f2437b9b88cc7ca2a5b05639354f4fd31c3e672649396,
  0x53538fd2fa4fc453b2f28a9c84948582415525c45499b393254e29cc9284828dea943adc4e9171b43242f11a1982788f14b52125a9aa429d22345838f141c516,
  0x17a9d5c952142bd2a4ce22e82af488942649ce861529d2060e87033b25fa6093ea1a0e1fb073d5190677e9eb119c8f1274a4d0cb990a9c5c843272c14f89ce2d,
  0x1ea66a0ac10509cd7b10d23072822745ba1c84
             ]) (by decide +kernel))
            )
            (chk 8 4 2 2 4 14 (p512 [
  0xdc89a0e88a857a548c944d5a9714ac713ebfa59ec2f51f2fca727cbf93944cd74f98e5b95921515052fc7ea2282a5c7e8cd3f52e3f49f40a52638a55fd2cf6b1,
  0x2e2859220b2f4ddf29f31e565b09d8894a5495a4e452c451e4b49197a42226ad1ae1de0a898d744e22bd4b8d76389f5f880a228f1aea295a5494c78c4c63c9f1,
  0x21c9710e27cc621d927cdfd2f0478b58388f9792f7eb250e3785ca1c4789918d42bd1110d92b83848af4de8ba952e1bd7e6b1172
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
    )
    (br 129
     (br 81
      (br 133
       (chk 7 4 2 1 4 13 (p512 [
  0x4ae96765a4a88a720c73c65abda7b4d17a61ce496c468f1d27a2fd7a3c480cdd860d6b390ec3a58c14bd414f64233521242568ada5b0d623d43388135a9d9f4f,
  0x6cbc9ecdc5366e23f2fa5a435914d7a95920a65a463e419259b8aebd463aef4b4de5f550b72f65e4149792d65cc50688a03472b4316628084dc7d772b3537ace,
  0xcb2831f0679
       ]) (by decide +kernel))
       (chk 9 4 2 2 6 18 (p512 [
  0x35e90129cd73d4f33c63e10a80b0cf333423cd7619e66b1e71f588ab17e1bd56a5b0c4e4ab4a60e53bd418a8e8e95652bc41954b6183eb2d0e53a2c58b5d9e9d,
  0x38cb0b78e9ae3ed8a4756226d4f058fabc09996a7b01a394e2b4c509580acaa298afd88a5231cfd073838a56b9aca7798a3c04a71251734f2bb1d80c4429e02f,
  0x43d2cc5aacb7679291054d97e67d2d4e8b1862e6ab52d8a2ad4b23a6b8c762c14bd142c31785de8ea5b0c20f1d61a0a6bb1447480d1d866bac4d64a4bd28ec35,
  0x2ba9cb5d319295d485371ae8ecf435ebb1f7aac4628c530ccb0c34397255ac45e314c5c75053ccd64159717c78a53070f12ca6250a1c3c69ea38404fa48942cb,
  0xac33cd3616f054441a52f6797e6b10e359ec829e666af48092a66b0c9498b0b78fa534b4860a4a45e9874b88a6d82a723a989524de424749b5a8ab4dc80b5d8a,
  0x887aaf5119ccc447c759608af523498a0a7ab0caf8f5a596131d872d20a969470dec74158617cc37a9e440480a5cc796a8e9ed3d56cf1054459e5e96e1258620,
  0xe52d4c5470c3788f2304a93389e9e6c5c151ed70694bc9250a5cd61fa78af5054e451de34f20e43d1496a529e894c1eaa202bd4a5219cbd47a98651cc347a527,
  0x30dae79629ac6b9e616e2deb761c74af956f331ca5b5c6b855cb5e661b045b90e799561af053cd1a79448ab2524b556a5c14f362c7c20f0eb396753d8b6b9861,
  0x638f24156f51529222c11e45ba0c5ec51e66594b1dede6b91d2f4f3a38b92debf11e5c9af116089912a7ab0cb53c85fa97073ec97186d71074157ec10bf8ea0a,
  0x30cf316ac10d7799862ae3a2f0d730df62acb7
       ]) (by decide +kernel))
      )
      (br 133
       (br 69
        (chk 8 4 2 1 4 15 (p512 [
  0x11fea9338a799c8f1ea5ccbd9ea71220663ed1d3728eb1d5441a564e66ec52df4b5ba9eaf256a59054dd01a68968b726505b4a445ba0a7ad34ce3d50597a22bf,
  0x519e5bc67368cf5490506d82a023eadccf16ea919e9d4882452d8289b2c5ea8e9feb75aa3c78a0a979feb38399374759c3e23af11eac128e94b349e3c5291e2c,
  0x1a51a828f54c9732f6687d203ad0fa9125641a24b154adc97843cbd675b93acf078a5e9bc143992a5890ef51319bb3478a229ca571d23a16331475eaaabfd6eb,
  0x4dc789725a66f2f1224dcce7720a3c4f5628c212b05315124dd4b2527f8c526cb1b4d34
        ]) (by decide +kernel))
        (chk 9 5 3 2 5 18 (p512 [
  0x96ab7ab24b15a8f119638a3e9bae2a6a52f54945b8f54068ebbd2cb12f64e92233a5b2f5e8f1568792bc5696ec34bd8a16eb089156521096b578d1e3a4b62339,
  0x31828f196b1c24521278ce5f98e9d4dcbc476ce978b3cb44768ea7ad6ba53e97110af96855b0569a685ba4652468af4e9925a44694b07d5729325521ea78adc1,
  0x3c4f5a0a1c548f14158219d0e0f5414cec1479ac4158e4b61931495012032d0cb2dcb982c842c56e9b8832c49f9f1871b94e3fcf125664adc9e5fad429653983,
  0x4048ecf68e25747a788290565d3c4d9ff4b2027896f6b4f14c55618e8295e892c49d658ab30c9d60d1e9b212429692d51cf661d063d5054b51e5f87752d21202,
  0x68f2d1974d855a5263a6ece8c898b1c41586418f535cad555376747a9e3fcf52d263a528c9e29b0ec6090120ac71e2b54d90613c5bd1d568fa6d2c23b3155549,
  0x2505310a7afeb1d26570523a82bc69ab514db08c7262a0a032516ebfd34a08f520263d053d928c3c75632c769a694950482d356b67a98c35a47898a4eb1c63ad,
  0x7aaa4e8d79e9ea4de6240480d3c4de3294cf4f52b33160a93251314064a63a3220325474c766852c75e229f37524f182d3480a9eaa89bc04ad9e855d3e624ae9,
  0x8ebd4829814c67b691053363ac714f5
        ]) (by decide +kernel))
       )
       (br 143
        (br 87
         (chk 7 4 2 2 4 13 (p512 [
  0x31255298e7e9ec3d91e8eb143da744e5fa4788e7aac5feab24a538b0b2e8a52d220cd96c76029c8b77a8cd51c7d858b26b22ae8e95ce44aa032d1629ccf5fac3,
  0x6f05649053f57a3253a808639ed4e274b5067958f7052f43f56e9c87b69bfd629b0f13d50e19695afefd5892923b4929aa523ac5071a2a9292a52b1828659ac7,
  0x1ec7f8a53d8b53f53a24a871ec9cab2fd58a02cb1fe3d86e7d87f9
         ]) (by decide +kernel))
         (br 75
          (chk 8 4 2 2 6 14 (p512 [
  0xa52c63d9c948c479c054e272c1a96fd4049cb5cb758a6c35905259452950e143053f4bd20a5a8699530525ab52f68ab920a19eb92465b1d44898a3afd4ea02cb,
  0xe44b716959bc47e8d6e4ada363aac8e91da6a72fb0c13792f1fa791827ea55123260210164cbc8f6389babe80bccad6b84a8f2799827fa256e2dcd752c6b92e0,
  0x3f4b1cbcd61fabd0fd5cbce56d31394b53dafac63cca5a6eff4794b0ecf63fca759d9e0867fa5480a1c789
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 19 (p512 [
  0x75e65b9872f2c630cb797d2c5b8d32a5fa5ace47996e41541608c94745b99b0530d129125e192673368e4bd863356f451674e54b3d87b30c80a949997b1d36a7,
  0x19e67a8fd5dc87a2813c8f3596ec3b1834c4f359871ec3596e5e5bb0e9624448a3c6996eb51e69d30e80ade07d6f2de9633d019cb0495b1d5616b53252b1cac2,
  0x61a1c1f8de77122670a52d4b1317017995ad74d826e3ac31f61ec8f6199e11e8758bf58e28ef33fc30cff32cf6c71bccf0b798ecb7f8a9619e2809ea8755a746,
  0x83ca332b325fa808677aaa49294d3c9a626e5e16d6eb5a594b1562accb19cd3639015a830f0e4d9e552fd9cac42787faf4439628ebf443c049b90ec34796f09e,
  0x4791feab34c1e51e699417fa6d6a18f192929eac3050ff30dfa15263c1662a4de525256f504dbf4ee338ded3a284ae6280b1c23e0a0a54793705b19a6cd29a92,
  0xb98e8f29ab396e63aae5a2dc5ecf42ade29528ecda28ab2dc5bcbc618d7809e2959c8c7256b71872fa5b149894d4dd8e9e89b23c618fd479376334d9a5251940,
  0x56c705b56a1ca961b3c2788e0264f3c4c34386b30cee26d6e4747fbf58e3d4c38c363a554b8082460a4ab1c4f67aac4f6e620b37c5855b1cd70f6b7958c37d85,
  0x989e2cd1a6809e2915282460a7ab0cf329629b05a2a943dbf5522f418d0e3fdae9b0f282add6a16a791fa9590cd30fd47536ff19ac363a242ce6b16e5b47848a,
  0xcd0b766ab49925f4b16f391a630cc954861a454a08747bcd6a6b0e63c4469e23c9cc7f8e6c11e61ccf36098619da6b94d8d730c489e7051a69cbf492a0ab7508,
  0x2e4b523a
          ]) (by decide +kernel))
         )
        )
        (br 78
         (chk 9 4 3 2 5 17 (p512 [
  0xb13b8c88eddc3a8f25a9668e3fe7a809f40f8592567a8088f33d0163ae4a6a7a27b47a2967284599cabdfa5743b91e2a57e2d5aef323aff28a7fca42cb3deab1,
  0x87471e33d97822d0e4cae45f95647b0c215f6a5cbe22cf01464ab5ae8a5336429c847d941ad0e20ebf255522858e47b0c2ba8e92a02474975a8c32fd01495529,
  0x524e53b27698a5af105cad63a4c982f50f17a9fa52cf4529ea2accb8ed1c1cc8b29e3a3c54ac3139315eb299093917e474bd5abd49cafe29e3af12566399621d,
  0x8889cd658e28ef3a2ca47aa7a78858596f13f52a3f4618c32fcce8711d7aa54468a718759438fd4e4f14ad1e0e4e430e964ad1d3d24a3c8bd4abc63212af1466,
  0x93d0bf4be3a554bd5ccb45e8af2e56b5d0954bc53b15faae9252958ec30c3acce603111e63c6327a9070cf013d5223d41ec5f7a83dbd54a56956f3314c9908d3,
  0x952c0464b2eb78f3ae861bf4f5a3a7a14ba6a772d565390f35395e4c50114ec961d1e0e11b072b4fd0c37e861c1d2f80b253d3fe42c51326184bc8fa3b0d8a5e,
  0x3a751728523b2512b32e427e93d79bd4ad4c91d334fd4b4968cb5a92a35d1d92b24aeb0ca6ce57a29a4cc85251522aa8ed654d908a966bcc4c9965e96a4b64ac,
  0x12109148586f13f44f4ad574b792d7aa3481495864ed37256839e6b515a95137619ae8ec94474a5d56425365a4764b2f648c323ab92bc61a
         ]) (by decide +kernel))
         (br 83
          (br 69
           (chk 8 4 2 2 5 18 (p512 [
  0xf2de42514b3cf4b3d25478293b13b90a8aa56289db4d5b290c54a459c8fa5a76ff4056ecd2bc60a0a7e85551d5bd9d4f4be7a0d6cf326022cea5add0794956bf,
  0x3acf34de33d07eae53b25eb9907672c8c11627aa3a2c5a6b935858ced1d1829cadcd347c04a289ddbc4f1924e5218e8f673107b7a45ea3c478c84915154ac50c,
  0x9da56a9a3b3ca28b21ae969593b1ccff47a5e3f4b19fe8f20b315b897c14fd22282a5ecf608b9242f5149515e647a5e8ec15a652482da47eb3cd354846d2ca3a,
  0x8f26282a3ad32a43f67659e729592b979052df4d3f58211e97ad4f14b9053c55220ef5256a7c14cda571d08f97b04
           ]) (by decide +kernel))
           (chk 9 4 3 2 4 20 (p512 [
  0x75394467a2fe032f359471218285cc168ef30c7aea9620b679299ac194a6c478bdd1d774a4ff53c27a909ae8e7b0ff51cd74b619069d9930bd324c76b9ed36af,
  0xc72f334a5a76d78092116a63a8a5049930c5aac4c798bf4cd0b1909aef52a6a2945989ae0ced335d6305a394732f3b62cd70ea64de262de67f99c3c92e7b12b4,
  0x6b58de64ac8ca0aa0b04183052792e67a3d0731d560d76753cc734cb61fac72dcf73b20a9088296696789aea992152e9e4ad4b7f83c63b314ad115565e5053b2,
  0x53da64187f96f4b4ad4f5596c628c563956668b499b2b2ae7a54c31cd730e8f2b1562ad6ea79fe9787e906c71ade74b0a580a523ce7b2124a7ace5827b04f304,
  0xe791ea4145fcc494bfce6c15b9452034f4aca2d1c2636f7a9734b838c320a4c6ce838dc1f1ea222c31ea61a1e8e4f3fd1e29f071eb294f48f33d2eab202b196e,
  0x9d5229f052f4fd60965252a2d1e0e51c8f41d9ac31828335cac2032b31e8e3d4871fec70873fcd2c127a80a44486ce63ad6964f4c72029ed749ed169e2564f1f,
  0x6a828f10f2f20a88880c468e668c17f8ff4450597b0c60a0c1eac129e296a7e1cc6d379866da7473fd4f6185169e39bcc8709531505368a399d222fd0a0cf429,
  0x2cea28755c8c12d54552bcc4
           ]) (by decide +kernel))
          )
          (br 88
           (chk 9 5 3 3 5 18 (p512 [
  0x520ef524282d1652af20e92ac60d65ccfb63b0c5a90247a6c3388563ae4619363d8c3a0aa68e28af32a4cf2d490bfe7a243194dd3d57857ced3d1ae79c960339,
  0xba1617ab0d05558ab4ed2b638b7325732113d4ae0a535ea83d2c8c952b0831cab2f6f3053251123341315fa839ea19688a84f590d168e324658d732e42485530,
  0x6a8b17aa0a962e4c74ed3764888d2d374844456e47ceede222b7474476ce6b9ac7e87ac756e9bdbe7a0fd88cf45a9ea66d0447511b0d24b08478f7119da6f4d2,
  0x8b630cae30cd68f081a38d62b9868703edbd6e43bfc82a0261b4d9a1ea50d1479aac828cb336c267833d31b1c1511a2945a59568f232989213d5414ad1d9ebfd,
  0x24095687a394726d01254813fcd6254573142e68f0512a5698b019094525669895b0e0e79aac4767a41652ff1ea4d8559f51da2a3d5214b451363cae482ca47e,
  0xccb9ea7e862d7d2f1ea5499b379e87eb2d3b14f829e6cd098cbef27aa9eb529e829eabc98aa9a3931474c7223291533d05098e469e485a392efd69d14808ab2b,
  0xbe521a654d9c25dfa23d523ccd7669ac7eb3c6b8d3799961e6cf5bad67a31485172c70c32ad8e9e9eb2107934cce63986cd2525598ea9106699363d556b5a3d2,
  0xb734c9b0c53c91d5a8c7549eaaba3947948f329efd1fa66ae5290f232d6a32cd354aae7b2112197a76535414ec5cbd4cd15630d69336de95a5e4ed9f25809215,
  0xd56791fed39ead4619721869daac9b6989ba9269a53053cd9a26c4d9967934c7aaad6b470aa7a9fa1a6629ea97a6f491e669cec979fa9dd360231c65863a1ec6,
  0xa0c049ba8212f674de7ad31369ea52cd0f51573b50537809114644d
           ]) (by decide +kernel))
           (br 183
            (chk 9 5 3 3 7 15 (p512 [
  0x3e620ea45d1d86c128e80a3a18643d1cb71c88ec9461bf52259d1d29789c183ea62b77faa67a23a7f9215951d1164fb3adc59c27bed6f470837d9e647b1e76cf,
  0xfb21d862a5974728f29989070f54c51a61d2c83a534529e41d4f21e62948f54758747458774752532d1108d475164951196a94c7ac696ab4559217a9532c7475,
  0x989fe35ca4d18c341cd747a58c32ce9ba762de8e35c151d2223f5115bc867ac505abd4b2d14658f531d868ed1c61a8aa39f65fd3e5a32cc5d3cfb14f7da9652c,
  0xa99215166e485454b531c58af28e8330c60888d1d292b8af359edf64854557d4f15e5fbed1616f1d484cda8b293ec5b87dadcab2bd4f41d1c6b9d8cd1dcc74ec,
  0xd3253c5bced29277376489ec7587211297a8891ed4741d4a1ea6b4c98e4b496bd52951d3b648f34444450ecb20e649e6bf5e83f69f1161d2c20f2d4c505a3947,
  0xa8913b8e8b516b3b304b9888fd46592618c962c57a224cb2c4eecebf1417e9418eb0cd616a92cecc313ba7c75135d1795ecea475563d5594745fced4a4a51d31,
  0x87b399b4f0cdb3d1d3b2773d13b92907165474ec7d17afba7a7
            ]) (by decide +kernel))
            (br 103
             (chk 9 4 2 2 5 17 (p512 [
  0x1cf35c882a22b9404a3c775aa945848916a521cad20a52ca5eb5e23c50543aa443b1d8610e3c531444a2c756a972a6515535aa945c986ad091428f1b0aa67b2f,
  0xc5256085cc165a1736707aa1c814b91d4796e02a385abc4c70b75a942f5296a29e2a5419054451d58c78a9404a648e8b9528c13f4814cc0421d6f4711d5291d0,
  0x5c9659cc742363a948c4bcd11829053cd115281dadcf343a5c5ba9eb38b725e7a94bfd52242f54144e6020d64394267a38fd51d4bb3aa5868b262838bf23d113,
  0x8ce5ba328288ca0b673ff1232f368d1722e4ffafa9e53d194053d78c752e595194453b20a96a563f4ae4152946ae42df0e2fcce28e838dc6752945101b0a8f2d,
  0x11dd6e8d27a112b790c754a508910d6a518a7ea645bbfc2ae76a795c414f11a56e414fd5c9054a5fe8d609213f464a5679ad47a992f104f3d539b395c7e9ea78,
  0xe29787106cb83d4ca38c74ac1ce5a9583882a94b92b47d95a7320a51e56c74797e0fd5499c4f31c730cb2dab50ec308348ace1f5fe61d1e4460e21d214b44f50,
  0xea25e764784f31e8e4e5119ec74f2ab27ab39019c9faa78970974a50e25e3b670ce4b8b725ece4b69f87658bf4648e83e4bd9cb0a0a3bd3d5631c63aac54b2e8,
  0xa69e292cec7e9e282ae65a61ca2a733d09f4728ec720282a8e2958e255054b84497439a55055497f2d8e9673fd4741c82c847a9fa5714f828ff7ea3712305471,
  0xc14c76084f14ac11877a88f8ea5c27bfd9619c5169e9731c5b98e19cc7a3a3df68320a8894a7fa9e414bf13b9e97e8d06b9e97f5d29a88a0e65c843d67b39608,
  0x16516c4f046a94a160833d9cb68f0333d60a29e8d11af5438c11244f565a7bc48f4a45494223b4f21c8e8cd7247e1cd69708ed14c7968a3
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 15 (p512 [
  0xb4b55888c746915cc94596115644922592148ea54cd16f4b61abe8e15ac306bd2da65f8bf35c79d2f2e0d727adc44696afa3c143ff06a3c8455a4282c767ac5,
  0xab2f8f53eccdb1add4f35c669e629b053cd5647b1c17d6e2ad8e6b8d78711e3d68a66a527883daa4d71162f2dccdc3b0c2550520b7720a3db1c32542592767aa,
  0xd34fd4468f5d8ea241dc7f8f697698d741d863cd7e1172f4ec64d746bc845e84bd253b55907789ac32642888d741d67256a2a97772cea5e24d729c188f0ee2b8,
  0xaf65906445ae7dd1c7aa427da766b84865a7eabc79b5cfba39ad9241c4896e6189b63cbc3ef06bf0b5a4972cd27aa6b2e294b52dd9235d9761c845053b648b0,
  0x132cd752e1c29642a589492af5334a5618fd474f13257aaf1a66b84db255eb5a39ac23d4bc1a8e234ab2645a9eaa5908bd0d6a3cec5ee7ad7889863d4593ecd7,
  0x4a569e9726ba95e63d51d12d3f69f4120f2b20f3b6485c99278a5ca5afe5e2f43e99a52d4ac30f35c8b9242a561a6c21d8625473559ae474fb35cf34d8fb2452,
  0xa775d19a88a3a334912aafd1fac74a8c3adcd72acc725e95b0c61b264230cf54a53d446964853b44673470d37e9825a81de3aab1494f6beb3a5c671ea5ea649,
  0x58cc912b79992a
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
     (br 144
      (br 133
       (chk 8 5 3 3 5 14 (p512 [
  0x894a89b1458507ada721e2828c55bcb6df1d63a2230cb74a483a7214262d35395b8a3d35395593920ea1a72b7a5bc4bb8f15b96288a0a474b144505a3b1d5ea3,
  0x92a0c1c4ca3a4768e83ce6c64b50550c63a0b07a5a222e4ff25a51e0a8cb1d1160abc94a025352f16f474044060a9ed2451e0a94932a178880cb42c59a98c145,
  0x4d19e3a96e53cbc33e5e60a6e0aa125a669362ae0a2ade2273013c54725a8290edecb4449ca8ea189a91262a2c5b78a328294f51cb0adea394f51d974d12d31e,
  0x1074aec7052de11330cef6f55880ac74d20f4b202476df43b3862adcc14168e414a4a6e5f2d0ad8ea529a8a7474ad4c94b15bb3a8f
       ]) (by decide +kernel))
       (br 87
        (chk 9 4 2 2 5 16 (p512 [
  0x1ac4809fe41cf56998f29618a127a34d8a12ab161bf52988a7420264c150e58cadac72b31d431ec5260288d2d8645845ec63d90141696c3518b1c1dfe28d36a7,
  0x3a3d6523258b0718aad2c62ad8a63bf5fe50c7b284a5474f511d3a93234cfd7a94b3f4c70fb28c7f9cd3264d6e6a3c4c752c0483869cf4fb405fa3f5ea19d015,
  0x9843f4c74aaa55705a3895c1cb91fe9ea8e5cbf47f9734b7aac478a7a4ec9d93bb1b0ed32fdfa226fd4065a41c7e9e2d38e88e8eb014a58e19a9cc04f51ea536,
  0x1724e54d8c8cb28da73d7e87fa569bb34d3828cd1a6106cdb7c165219b1d2c6659a6324b5558c95cbf4958c74dd113f52baea8652e5231d2b4a5a6276c0bf463,
  0x161c169611d55c158e20282adc324d629a7b27d1d559635a56f61c1c58c8bcf59282bf5fec520e638cd1378ec1d397f8c5106cd618559476331c648975597301,
  0x34ab0c7ea0a23b010fb6195717157115b8a3c151151878d6d2b83820f5b4eef67b0ae4de564f907b19875dc4492259a3b0c3268f05698f541d111072dcc15590,
  0xd91d31d6aa58c75289f6987ebed5ac90698b31d45d328298220a949d4c1668f53348396e6594ba1dbc8e9eb475289f265052955a4ac892c66b18eb70d6a318f4,
  0x334c70b5658952d5a65b98251d8eab11d416c64e46998e9523ab55588bb2d073c4ab26ac752bfc9
        ]) (by decide +kernel))
        (br 81
         (chk 9 3 2 2 5 15 (p512 [
  0x194e658f74733c4460a9ea6ab920a628c3658c550972ab1862162250a75fa29462a5cb516363a1431cd34a60a67b2e021724ebccc310130cf3559014ebf5eab1,
  0x4d11a58f53347aa024460ac32227988d22488b160aab1113d58679a95a72918e69a22334c7514a5865a858e55cc54325e88cde8e53c88996d335e52474a56782,
  0x4b4290544c4cbcc4e91d61b4dea1053f6963db0cf35082e5a663b0c639365ca662220a89bc4b94456ea719e799567d9962e622898c33042b4cb57e8679c149cc,
  0x8c345d2c414fd61a265296f52e5aab20a80a6d8ecf1ea31e3a34cb4cb5e652d1d3f58a10744dfa638f1528f53c5334b67833d6134cc762bf6229d0c561822e0b,
  0x556284458fd5593d371ae809561ad472947aaae2ea2d2d86147a5b0cb75153720ac788b148392e5b8c3628f52d435d5665a8f05186a51ea83996997889118682,
  0x4b60aab22e66b0c524cb8eb1c83905a3b4c415561fa66c5c7b61869234a3b0c4692a99699ac1a66b1ea2dcd75b2934723a7aa8
         ]) (by decide +kernel))
         (br 78
          (chk 8 4 2 2 5 13 (p512 [
  0x64ee2620d4320ea3cb59e3fd8a58c7fa569a9facb23a41d932d30e02c70ab1ee5261d86272c51925aac43d88730cab26d9e62b1c2fde6559964f5a663a5dfb11,
  0xff4cb143253d4ec9ea704f65a76474cb4ee72b17e88993b2853d7fa2ec5167799e264a2f2909f2ade61624b53b7993b64d6cee264c965c04799ea50a9d2ed318,
  0x41d966bbcc464bf7995623596fd03fe3ac51e689ca49e0e256b143fcc9839972978a320b53b8b56589ab2f0e378083c63a618dc4393e9d8
          ]) (by decide +kernel))
          (br 105
           (chk 9 4 2 2 6 21 (p512 [
  0x1e0e95828c16695a2226b20bab273a728a9bb06a3997c3c1d8a3d505324548a4d9e0a8bbcc315ea508c953f0e88c1d4e3341e64cd75072b4da668cd65c156329,
  0xa93b5160a5487ecdd45276c7186b0a96a2d6d8b11202314f140676202bdc75ea5065a4648bacf01659132966198a9bbd6233d156c38ff2e4c313261964bba8e5,
  0x82987873d84bbfc324c351cf183a865ec520a475312a4cd16a4a8b91e99afd26a95c0596628cd15747508a70b1b1e0a8ba2680d1c9b8cba3afe62d6e76b118e5,
  0x990c3297354e5ea35e76a71fe1fe773d5fa9c87f83ef51863fc55a5dea6492d23af53c5435b14561d1e0e3242ac8b2fc9e1dd2e3f4f150d6c82d1c828f583d2c,
  0xa7635c9735c7443982304fd3d55651d3656b0c2351d5a8f34ed2a56b248ea9630e8e2b9172a5129f30e4b8f11644146b1b92eab0d62baa51a19c35cb53b4a95a,
  0x3fc4b865a5a95d2d4931eb69d8c7a3c147a
           ]) (by decide +kernel))
           (chk 8 4 2 2 4 19 (p512 [
  0x12929da5a5262265d2c4156253a5acd949054444165280a0c2959e7fa236323a414fd508a588880a9513968789faa152467cb452c469614b1d23b11b1aad8ac7,
  0xc94c5134accfa58831ec95886196c63cb2c8eaae0a3cc9cd2603475894b1fa55a2d6328620d439d845d954726cab26b6f8294978b3c42c054e336adb3ca74ecb,
  0x7d8fb44d064bc4051d52a2d8607348a76b1c751329683b0d562ad134bd372d679631171133220c429fa8b2aecb0515a8e99a165432a49965c041e719476c6898,
  0x3a8a58fbada8e8d2b461a9aa3c4441d8f22cff4c6caa3a8415b0520e79a029cd26c688c75350b944eca61a5ea1bf422ca5ac698add437ecec4054a2ce7ec7511,
  0x3cd3d0c39fe97b3c7b7995f1b446c0596b90cf1a56e33d96ab0ff22ea530eb1ac5e64db34669fa53d4d25aa4d9c619e76f8e92b51d1d
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 87
       (br 150
        (chk 9 4 2 2 4 17 (p512 [
  0x3bf58a18f133ecf54047a8c758d017eb0c7ebe53b1f10e31587638b7a596330f4b055b158e5dc8763ec76f2577f83949146525866598f395fca4a574d50e8f0b,
  0x98c97e892c14f50a2b2d43828ab64d2cc70ab92a9464882d1cc792a7232e2ed316382a268e94345e72809f2fd448a1c14c92029c9ead33ec5598641517405a66,
  0xc064a45e7240622d3a59010aba3c155b63b1482a7244d3a808c5639052d2a289d658f9516b65dc899f35bbdc1c44e0e7a8f562a033913b80c45a729122495396,
  0xe82bf7e85a56f89b24b3c44a4a721ad930116f829ae89a2f3d10a22f3d21592214b3a76814757a53e0b476996745cb70c989a035b60ca29874728a2f54641482,
  0xc5ac45a60bd5a92b1141dfa8926aa4a8e4ed1d648b52f48eb4e222d4cd475112232531df29d0778ba0a45d567d8f12c2bba02ab29e8e8c955547aca7a82b0c2a,
  0xe6497e9ebf4444fd5c9e21f2f535d114755616a438f7054f4fd64878a64a92447ca3aa3a5586d3149292918299227ca3ac32504a96aab2e5ea52ccb56e9f0735,
  0x30c65986a3474c90ab88a0
        ]) (by decide +kernel))
        (br 126
         (chk 9 5 3 2 5 17 (p512 [
  0x2db49bcaca71965b4ff535626694f191870123289a2e3c5592328b9ea4b22653a64ea29ece44e4a2cab1535fe1ac5762289d6d2b6185568b113fd137cb4e7b39,
  0x6344cac95988907899f6b6959132227d45e76d328e4ec8f9f5f2c76289db4c5599666b0c4a8959d98e4ecc32b69bd8cc717d2f4b755972638f497acc46022d46,
  0x61b4c26ca35b90e3d8d31eca3588c950d3a51d557c8afbed2b61851c755944d56c712b61a26a18f626c7b51a9e3e3ed1712b83925a3a2e3ed2b8fb0c47eb2899,
  0x1935d50d5628cfb334b10bce652b88a32cb0661dcb78ea56649594eb0c8989745d7a648338f6bd325123fc669ff6728f1322e6499b590ff5defe8ba5d621dd17,
  0xf3263292ac48bb1462a0a6189d2c4c56495b11256259369da9da73d141b1883a049d2ce89b2444d3b2e6cebd698d331c27c944daf4b751865c7469d651361959,
  0x99594158f378881ea14cd1964d95668e762f4cd959e461aa482a76a71864ba76331f15b64e32b8a4ab0ab2214a9889833246596f193c63e3258a4ad4e46458c9,
  0x8ab289d0423c86b1aa4b9a76565f244ca9889131f33b282bd156a7a269dc4489ab244513a0c768ec512a668d353ab2628cb15dbda2ed3162aaa86c70b15b8a36,
  0x66d8caeb06d32ac44da72b4444291366cec8
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 16 (p512 [
  0xa98f3916e0f5b8a6b4fbba0e63d0c405ea82862cf68f4da5c2c4e9ea7c9f6b1a3247c5ad1c5b95616ecd44b1e16216c334cbd5389e99aff4147fa3e82a9e8b1d,
  0x4cf945d2220e8bbe4f55189724b1741ca6c06c645cf51eacb1f280ab4629eb07192838a3245f325196b5a5a746689eab2f54d49ec648fbe6c65049499d315869,
  0xcd1ec1459a404ad314b624a63c15193dd2c5098a6393223c91569139ecad8612556b0c1ec6b9492b69d148b528f50b6ff4149ca0e95d8d7aa715a8ca2e4f4c94,
  0x6536f1f294d1c54922a1a9b3d82b149aa024a46697b3515660992f52333d9c94513d2f556415974ba193d334504c989d147aa266295a8099b4b92c7c34d5a0ea,
  0x4a5146bd232c3a3d2c1f345948a2a976f0c93fda66b9a8c328b2934d6326b398b8a34e4a19829c9f34b31e261fecd4f44f5f2326034b19aa1a0339928d326a33,
  0x66a7b6329a2560f6f24b1751c659ae41ccb488c322e6bc154632d6a17a64b4c3bb2c69996750b53e99a52a248b9174e6dec321863b2
         ]) (by decide +kernel))
        )
       )
       (br 81
        (br 105
         (chk 9 5 3 3 5 17 (p512 [
  0xad7b174451d8091354caf98b3918b450ad36b2e7a45d3726c810daa71363d90259d569719a9f1721ed86c78f8c323a56ce47991d2b672611e680a1443a7d3ab1,
  0x28ebd4a5a844e51d406224754256c56a034b4e63efd61a9c5698e2f4ad474a2ce453887658f6c71964da3a2854e1dcd68107a4689e30c87218d6aba382e5372,
  0xa7cad8888779bf44fbc4788c33e4d70d77b55c5d8a1f2f50c57cbc5119491705f22e2283bd45eb343e5ea2d6228fcb452586f180ce45c9361530545d0715a772,
  0xe9f0716aa3c44a48975f8c3668c72ad4962c744d8d725ccaa24c54960a31d1d61c7c7c98e8f8bf8ea229d96c041352657a7715ac7225fa789130773e63a2de4b,
  0xc8fa8e3e68b25535e329222444479566b2268241e6a35d351eb2920ebd30c505295ea93177895b5dd6f31c2e69e6bd1c928a0b0c871574b7a8b9334b7b0c3bbc,
  0x52f5e33d0ab30c5597261d260a1e6997e8c17885598e45e63050971831131eb2fd0ab4960af1628444f33b98efd3c53b1f11f798a3c14555ea9d83a9a88896d1,
  0xc489a22cfb5d67968913ce8a25b054b9ac88a6297889c45254768a262bd525e21aef123a829e256dbc22d1d82b1e5b4714588855c14f510555ad65a1ae7c9570,
  0x10759c9bd143b98f55d2c98a6e3cd054465a2b5e36f122799113
         ]) (by decide +kernel))
         (br 126
          (chk 9 5 3 3 5 18 (p512 [
  0x5505016587b33c8eaac2c63ac312f88a3219d199c8c533d4b4e55a52d4f631196798ac119e8ec044e4ab6794b619f32d06799c719c91d44c7cc655a80a763ec7,
  0xe53b1f16297a02a09559ca8a22c46b0d1e2c5f65bccf628a0b0d1323a89aaca73ec66a0a88a3ac55091309b4c62655b3d012e41f49a2ae02c30ab67a029d9690,
  0xb1a9c26d1f0511e4094ea1132b96191727c58a1ccf19eb7558f109b2e5628099e6716257d8666c5c98d9c8099e97658b52ac4f94246556c303761a62cb1421bb,
  0xabf888f64592521632c31867897f131673159e838eeab4c8c333d8319e61972bd1ec619327a93c67986855884f92233b0df29d13e9c9396794ec3847a1cb708f,
  0xcb522e8cbc69f0122e8988f51cf24c6322fccf628f5808f35c840b0d2f1ec7aa7a8d17261a7c4e5ea988ee33e26ab8889c98698a26cf19679c066a2e47897e10,
  0x9a045eae430d0e82a2e67aaec6b11620b92e444b1182bd659e6445175f8f3668a1c5c4a98a5fc4478b2c5f956304add8cb79e2c3d062ef51ea2a982cd618f525,
  0xc6bd11e61c4499628f345c6196e11a8bade8a6291f119ea9ca3861d1e227a866b2e89d1d3d1864d9ea8f196b919eab45856b0c9b3d4f3082b350e57d19618f57,
  0xdac1cf4479e2204f16194589a6cc78b6439e26692f0ab79d6dea30f471134150e8bab45657a4ca458615647c44cd27254bd44fb0a999eb1411f674958689830e,
  0x21e72f144439a22ab3cd1723246525a3a0a28f798bb0ca99252d91130cf555c4c8291120ac33d6
          ]) (by decide +kernel))
          (chk 8 4 3 2 5 17 (p512 [
  0xb4fabba8f0147e0a7cb2c2dcb9859131f235d564314a15b2d89a630b0a57c9054056f1f62892ab4cd53965405473159e4b4c31f2a5514a725ea1a8a9cb3e3ac7,
  0xc898a876714f2f858c122e6096f052730b5590b4c4a18c8b18e655bd60ecf16e2deb751e72a189f2163e50b50cceb72f6260b527b5d6f2dd571f10e9898651c4,
  0x4c5869d42e52f91226193e5a89c96f0b16f0521661d1c829eaa3c5d0762843a0a3d4c18bb0e0206b51e2e85b0d3aab182294bd27c9494e8bc945a5496bcbe0a9,
  0x3052fa392f25a9ed1c264bd96a7a8ca5339112a497a9f5bc2c3157a09b92a86359499cc051351c526032961c5c9c96e9a90b22e8520abd08d5b97aa1628c10d7,
  0xf662adc58e5ea1a7a65c878085e95ac15394329e52c314f14f2f8093e18b6729d5a2f4879c8c5
          ]) (by decide +kernel))
         )
        )
        (br 75
         (chk 9 4 2 2 4 19 (p512 [
  0xcaac8fc5c20e47aad9339539051929cc054512f7f87b23c89adca54d8896596320acb50d571f0f99aa5a6492d82ca48c84714c8f50d2a3f53950d5697b3d8ef1,
  0x56adc1c83c5cfd62894b1459ef68394d41c8eab20e949ea44a024bc44a454523b2494c5cf9968ab19215ac98991f8bb149e8f562a74334ff4f57b019c811e0a7,
  0x119e4fb14324f3808872e4ab097d9c9e98a0247a6d9ec70ab2b49189a7a7a91147602d31367a850c16628097741517405a67c8cf4e5013e58f1f96bf432d562,
  0xdeacb08360a269b04b479965b89b2dccb44c8bc393aab23a53d1d44eca475132735b9d8b711e5ba6e3ec76791327b311ea89956b506d4be229c932a92762ae0f,
  0x24449dce5878ea6c1627b699f621d2b55b1c2e6222b8954ea0213ab94c434d7a64a26964758ecb0c5a5ade3e13b133fc50d875c9fe97a2c9d853f0e33af8da45,
  0x89dae5621cd4b4ed3a7b145bba96cb94bc3cac89b0e2e6623cc8f8c8c54f43dac5139c8ff4ae96ab2ee9b8bd32466c65354c6dec385e9fe6d2ae96324ff15e7,
  0x2d1d80889a968ec453108764ce49cc04888ee7acf44391e44d3123efe95939808f59e911638c131d6eab20afb628a294ca696f3ce8a1bd934be966b17a608958,
  0xa2cec4c5133d49b2ae22515179da9da62328bae47a99a83af4c71e61395c9825ec44be88b9926b43936cb1824f53abf7a8b097ab9334b1a788bdbc21a2ed39dd,
  0x9726b15cda2748ea9e4315d8f0120a808f33151313a62c44da4168a3162f3d12f82a0227a97c1482c4d224be8a4158e5362f1f1825b9960aa82a26b91395ccc4,
  0x20ef91565251120f2982b1483a3a17b074498a27455a3a5f
         ]) (by decide +kernel))
         (br 105
          (br 88
           (chk 8 5 3 3 5 18 (p512 [
  0x93145fca7130f6799964c4b927525d7d66de21cff2e58e1dc6598e79d1c3b98f1f29e9629d1114f1927c89a2e3364b4723a7f8ff66b148c911466aa62cf68b3b,
  0x86ac93927c9d9898b4588cf42e44e8ce5aa6e726190aa585aa6ccd3fc409123fd0a4ed148b8ef4b4f93932d8e52c5ca14cd31c5c90a66a254f1f14ea38a714e9,
  0x4759695083aad316198e3e99ac5186185561428726d1d2653a66c967347081669862e4c344673011197f93666a62416be1f4c0cc68a9c8c33153757cb7a274b1,
  0xc651118765981444b232d3e335e73120e79d0482a2231ea72fa582b933133cd1d33498ada514569dcf644c9944c444d9722ad0e4faf42babe83a3acb11ac78b9,
  0x2234541531045a3b112798f391860c3bdc44bd262cb27d0a2f4a12e4a766889
           ]) (by decide +kernel))
           (br 156
            (chk 8 5 3 2 5 17 (p512 [
  0x93f48925e8ca9c569f25eb145ec05e244c889eac54065b3d0ab2f726568a13247aa9c566de9d8391f31e022ad1f8b91345c4063e2b30745c7ac4ede9131e5b29,
  0xac21cf183967889138f855c1d11a3dbd8a19661c1d11808c52970163cb4192f54c6227f9867c8ab23cb9224215eb011f2a74c8ab29c56b0c4394f131e7176289,
  0x5652c8b9fefd3d53a3f54e30cab18666a6b5b2b63e99a9285393efd49593131f283c5d8a125a09499aa444ee4aa6861bf66b1731e02f11173d6262b56922289a,
  0x31eb6114c31865398f2f889594bca296fa3a1c9f31e263e5073ce2ec505c93e55a1d1f7a99a19ccd09f66c5c275eb115e87964ca3a3e4451f8bd64cd61c0445d,
  0x1dc9f2f43baac6591d15cad4f84f559943bcd457d5a469562acca44e6ac718e44c9f3da645a95623c9f2ac9d4ca245c89964a9c618abb78c31eb6f
            ]) (by decide +kernel))
            (br 83
             (chk 7 4 2 1 5 13 (p512 [
  0x79d89f2de97b0c61aae3e227115951d4ec89a0f5b11e11eab27d92799862e4c398882aacc3326331f20a95a627a8f330b5b889f22accba2e8ca3f6f9dcf68afd,
  0x3e63c151f25122a494d525930713e61cbc829f23e51a568f53e64a3d69a3e592193053e50797d144d60e27aa0bd4186ab609128f1eb934be224449950879dbcc,
  0x41448936648b4a
             ]) (by decide +kernel))
             (chk 9 4 2 1 5 18 (p512 [
  0x585ab5cfd8893b019e86b99663c151328eb498e2768a196abc9941b08c523c51547619e68b2ac55abf93586f7070c78385499b0779a2f4d15235e024ec46532d,
  0x8e326027a9e68ba763e4450510eb3a8e2ca61c15135597e4f0798ab27a1e0a89dbc82c5c264c132d312def313e47b160a2623bc15fb1f2d279ac26b96753cd73,
  0xbf0ceb78a93cc5ec1ca3c752227d6acd808c331c6198f0120a3b9ae63a2e89a6c514813c60a809fa62a7c3b9ae2d4fd62a026382798b0540480b1d2a5fe26ab1,
  0x8ab2e45a6dec50fa429f2894888f1576f33eb790a54a24b7b1421ede9f5a89963c1419cd630d8a638c31865cd3e0e41e3a95054932b93598a54c83a3b6f4e98e,
  0x9111865668288c1c79b1c4789e8398f67b78f145d1120a88aacbf2ee54e22a084f789672ad3bb190556dbc05ef382b1e8e3d51118a6b8a4d6c6b16f5595a6db4,
  0x2a764de235b47c326233d0f388a3f3162882a2eab2944d57a7a852d1cff899928f93e47d078bb15e3451e20ee6ba3c82a1cb3a26ab2fc9e4158e20e3bb3f4b88,
  0x6c3fd8eb3a2eab12b4f51ec322e224ceb789899ece9f0c36393f2f8fbf482823cee63aaca18893e0653b98e4fc442553d3990b194e93b226a5c445ea8288c74b,
  0x314465e4c51741d13a08c79d9312deb08ef11ad82adeb1144d179e95d05ab26228bcf407d563cd9a4458741326619eb3511722f47b7cee0231c274ee4f44b64a,
  0x4056fb499619c6b47c404c582a3ccb4888fc04f963c94505352e4b2b155663c1c47a0e26c64a249d19261b16d24058f4d09124ac531d3582a0f2f1ea1e711989,
  0x63c7c478c5
             ]) (by decide +kernel))
            )
           )
          )
          (chk 9 5 2 2 5 18 (p512 [
  0x5c7d3a324f312a9290a9d09d5ca263ec8f22d863ed139d90544d012272f23d3633280b0cb70469b55b3c19eab22e26c509d33d0e4d9318292f8091362c7e5afd,
  0x567d9064d907428c31868b2ac47a6ca5865bd969b8d9622cf0ab33c7d89a3ac51869cc0433e260bf4b58c3dadeb1a6c32696a710ab19428f6196f2df435591d6,
  0x936b7b198280b2c8c90e262b732e0a58d628993144c98b2c92d0e964749b32cc30f6bd943b7e1e72ab8f861474c34bc978b94be233944c5599661e5627b074b1,
  0x273732c6929139c91358e973b18311628555871147602404cf25e60c4c8ca227d931b7858a9b192232b2573126280c9696565734d4495623aa03639cb0c16229,
  0x525232a72623e87b22cab53e1e9611ec309929d7261a2c6192f2794e9b286ab08b9ca866091397d945c9368996330458c468a20e88d8e733b679471e655a2cc1,
  0x247a52a56192a23ab755c159e568cf16e9da626b99eab62cb40e4b947541b184aa14cd79a2644d116191330d564c51d4bccd2ca5a8c32e6b297c45139c8b94c,
  0x9105b18d720e9299b494eccba591f314cd9ccd4b19f6828ab4959e2ac5395985d8c8b16ecf9cc744bd135b90708509e1642e3eb728485ae59a64a4a4bc978a92,
  0x107534cb4a48f8c32ad074054e449f229d1f3e58a23f314ed9f2512b94ac297a9a2dd296698a19abdac697bfcf951e4b451fe61860c7c66c04cf1aec592a9b3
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
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 141
(br 85
   (br 138
    (chk 8 4 2 2 4 15 (p512 [
  0x37aac4949f2858fda0850a1653be44c9eafd40c51af6c615e7ca5af53fc58aa6a0c9e0265c9394e5b952fd8e853c752714e17bfd0b6388ba8c8b0e662b053ebf,
  0x29535d8f4b1ae4f92e4e85b2d5fe15c970e24ed2df23fcb933d270b969ab457c044ba4f1d7e8cf1a6a74dc57819030ae858f6af32c65a064055f4b35d8e4450,
  0x4e51267a44ad5b85ebfca30d32dcd6f91fefd06b7c8f6f54b94f3fc4895ab734d4e15b809aca7202cf1016594e679fa9f2b6f99387a8b569bfccf42dae49c3fe,
  0xa7b4d0309123af12b56e6bc2c609ea7fc5c2d5e253e0696b3c61cb734e3a6b8b734d4f7ac447a99e534cf4453232e6afd15e34ccf7fac613ed333e9e2bdea0f9,
  0x3c94e35adcd712e6b96f9f8d7
    ]) (by decide +kernel))
    (br 133
     (chk 7 3 1 1 4 15 (p512 [
  0xc4064a7a93f0f22d8d6735a89fc0c23b4f81942f167862a2d7ea727a5f93e5c939988658c117a72f581cdc7a95ed70d7476ee2a67e4766e3fc4d9ff254b5f2c7,
  0xaa1ea920220248bd5e2a18c52be1e9fa06a313f1e50f9ea0627f0343d2a2927340d114b6424750f51ad45794bbba9e3d5214b6fe2bd3e2df4b2fc39abd2160c1,
  0x314a527f032023d52253c9b87a42c11e204d4f7
     ]) (by decide +kernel))
     (br 88
      (chk 8 3 2 1 4 17 (p512 [
  0x74d9256ba7493a761fefd40e7a948aea4efd5150f5f8c96bbd44863a24281c758a4e89d2b657bfc678974e96a9b7e8a3116bf1929ec0cd743dea1e664bd652a9,
  0x7a692bdfe2bc81997013e53618f1d495aeb50ff62a6a988c54ed319e840e3ab507eabd038eb1603214a47ca020958ea4b014a55e404cf17a67a5c7e8fd4064b1,
  0x1354c51d3fcc531c9e8578190123c9f93abc15d5e8b0bdaaa6a9886b56d8a63a5ccf15b62a7a67a8c6388c97afd52d2580869b267a1a6cb2f5032
      ]) (by decide +kernel))
      a_sub_0
     )
    )
   )
   (br 77
    (br 103
     (chk 7 3 2 1 3 13 (p512 [
  0x99329519696c95fa5291729cd714a58a5e2aa91894bc5ea45fa8084cadc8f2745bbc4d78ea8c2f5ae4b6624953151a16f70c93eca58e9fe22b1d29f2d4edfac7,
  0x4a92e97af51512f88a6a485fe17b454d52598bf49294a4dd174fa726b87d916b93053a294a12dc25a02cb4bbc4514ad13264a1432d623
     ]) (by decide +kernel))
     (br 123
      (chk 7 3 2 2 4 17 (p512 [
  0x2253314946396ea38782dec70b4f8f95153b56a944f87b2861687b5c11e3dc2dea1f6fd3e50b2324e693151f3255b8b7445013e57eb1058bd4b94c56e405f717,
  0x6266d8cad97852deb3d5bd254cd8787c2c14eb9d6d5f7a90b489313d51129e1e22e02a32befb0bd7c8fb809734dcfb4f8f55fca387afc97a027c89985b1c9d9f,
  0x7aa321b473a594b2
      ]) (by decide +kernel))
      a_sub_1
     )
    )
    (br 121
     (br 69
      (chk 7 5 2 2 4 17 (p512 [
  0x24452d1cdf2b732e9988d1b4913147fc949da7a51c76022c501444fd638c113d5c9fe99bf43bbe56ea713b3fcd6b994f2dec3a7e6b5ce024fc6292ecd28e52f5,
  0x1058c3e6644460e4e66cb5258092d7eb1c334a35898a58cc54b6661412c4b53e91ecd19ab9254669624bab4c50b58e91260a447f84ab350346a324456a4ba960,
  0x49c5a92d99a5ca30a593860952fd23aa53fd2e2e51114a5cb053f0
      ]) (by decide +kernel))
      a_sub_2
     )
     (br 79
      a_sub_3
      a_sub_4
     )
    )
   )
  )
(br 147
   (br 101
    (br 138
     (chk 9 5 3 3 5 17 (p512 [
  0x1a1ec31465fa1ebd08e138d69f4e87e94a87abcae26b014141bbf42facef12859e0d6892c2889fa3c87d1e43a2b4eacf274475a6524fd3c486bd2de2bc3d2eab,
  0xf4c3a38f52f53e8e8c31a6378798e2f4a517a52a247520ac717afd29627cc3a08eb110921ad5e0de1e63d0e0228e35abd0f15e4fb4c35ad4a3b1d6258d1d1fa5,
  0x11a67ea74f14f9052f49d1495ea3a4ebc47ea8c2b6029920282a66a51827e8f2a91727e9e25ead43c8a97883ea951e4e9d44e96a548f552a2c43a859e970692,
  0xa02ff3c5124054d444ad11e5cb34f55892f4854d286a6c5c43de267dff1d18261c453a3c480a8d9e9915e2b5160a1d6d17010fd2bac5fe88b1c4487ed4d3a789,
  0x9e2232fd3c53a12a4eb0ca50c15f8ae75548f50b17ea74a54f96330c44583491e24894aa931a58c6478ca546cf116518bd789a6294ea34ccd48452c04f51ea8e,
  0x39374a586af5192925e416c3013d4809125c9523fe32fd16361c3d1e15e7dc650134c7e857dbd5b8297aff1a634e0aa689d5ec5c579a6a4953114fac45a9427e,
  0x434bdfea997acd43e02252bd1865195e50e1f014ea941949d12c63579013fc5c9017f92925586af439052b457474631295790ec320b114591733241bf4d31014,
  0x15b050b9405293c60a892529d1124ec443e90a69887a7cea284699430f4a4952e51220294c5cd329aff10e3d69697c453abd129669a63fdea20cff2f4505
     ]) (by decide +kernel))
     (br 103
      (chk 8 3 2 2 5 14 (p512 [
  0x3519495353d27aa4ccc4150ac69564851152501b0d3c416c242d4c9e901a9d8e063f48089e2e4fd28cb52857b051632f5724b52225a91c68919ac748ec65e297,
  0xeb611ea48a144e9ea45ac606214b15287e9e3990919b880aa66778957632a6a285cef36556ec29acb4465fa78a763aa30b2bd58254a3a232c12a51d488bd5683,
  0x89195ea2345faf519489112329130c9b93a8b4389caf5291833526aa292a7acb4b517a458bd4fa8f05465e2242f530c82ab498a2264d5396a7a8294d4a521415,
  0x4f53382a5a484f15095a0a5479628b16d6a23cc11822d51e61bf41d4953d5725abc53a1e2fd4149493a7fafc474f37f89948a3d520dc4f55c0c1984f4585ace4,
  0x9d162b501a732b93293b287654f5fe095b18bf1d48aa42553a3244692b05548815abc4
      ]) (by decide +kernel))
      b_sub_0
     )
    )
    (br 157
     (chk 8 3 2 2 4 19 (p512 [
  0x65114f9632a4c12ce7f90697818a73fd8e8b79829aa4a70869745c2a6022a5629ec0c8bbc43c916c1088a2e730b988a2dfa4458f431e259d0352cbfcac1d56cf,
  0xe48cbf5e616741ccd0383821b4e7fd6c57558fd4a46ba8e94aacfba1b1c2c53d7e98212d43ac6bf838a713a35a7efd2064693ec11fec72c658d52608609e52e4,
  0xb388ca58464b93ef3c59051f27fce462995b0a8b11232405194767223305476228fadb4c12e22558aba1afc40d57070de4cdf681858a3aa6c65370cd476929bb,
  0x889333fd472c36f798ff12e4fa327f96f25c962dbccb79927cce496a42a2adf11bf812c5b79c14a6c5caaa9a96c46ce44488af36f3de6e20b114e49b87bad533,
  0xaf2069bbcd1109778aac828ff5be7246549
     ]) (by decide +kernel))
     (br 85
      b_sub_1
      b_sub_2
     )
    )
   )
   (br 138
    (br 85
     (br 146
      (chk 9 3 2 2 5 17 (p512 [
  0x2cf97a9fe6ba1c80a547f8d7515f2d39e8285eb0331c63d147ac3d7e10380a1e4ebd4c72ab4519e7cacef118a4e99ed751857be47f9f28b1f2d3216a333e26a5,
  0x5da634cc10b153cf5a08e28729e43dea3055f171eab72171351af46991145cf97aa8a2c76943c69b5cc73fc67996618f969945638c76bd2d2a16aa2b0440cc13,
  0xd343ca34c8a34ac2bd1f7c99e3f5334b43d6f1329220e06898e62dd0121680b045ba56fd57857a06f53fd131fe41a1ecb35d6a35cff11e2249d43bd54523f374,
  0x34cf187848be50b5787b4458e163a5c7d8351c78adccf51b5c29cf67f99e4e52b60a523f435e9635be463c2d46146f91f23d8ae3fd0b33e86a14b55a2bca3d0c,
  0xe994a5febf062bf4b57c8a91fab57a83cbd45aa026da78a0bf494a8ac50f5b3a7ab57f8fd1a4a35155a196ff1fb452067ebd4a784745deaa34eac462a225696a,
  0x5216ffa0cf445df27e8b5275ea0cb8b98ec325ab7a794913a629eaf911f7a98a999e8d322ecf16ab7b3a8c7e8fd20687a75ea21cfd18a619eaf9578a1b1c8198,
  0x115d7c9fa2bcf134c7c99eb50876199e53a529d7a8af1773594ec342ccf1eab7a7d2c3f49d3055e274c56986096a5492af52927cd3e225243d6d299a685796af,
  0xf933c94bfd1
      ]) (by decide +kernel))
      b_sub_3
     )
     (br 101
      b_sub_4
      b_sub_5
     )
    )
    (br 135
     (br 121
      (chk 9 5 2 2 4 20 (p512 [
  0x860b2909e948b55fa3e55a5d6223a272f93f6ab3d44c6087cccc3e6678b5c9211fa69d6e8a30653312523f4b14170e505114145ca5331b386f519635bc7d4e9b,
  0xfc2b897659f31f4a53a262d30f2cd0bd2b495698699e59a33642b90877e8955489f5aaac5c9163ba2e2d56e51a3c3b83da1da621d7e21c8f2f4bf8ba74a28cd4,
  0xc118e25ca32dd9b394b41575d52e6a9ea5a5fa744e8cb60a5aad7cca4205294b83e6b2adb34c1282a344d6e6993e28d11438c94951d3d4a51fa326722bb2c7aa,
  0x12ecb3e53b1f292ad95b968d32fcab2944393b66852a2c5b16e9948a358a28a908c73de2565538d3484b9334aea3ea7a8b3f58834d0a65a3e44b342049dd158a,
  0x6bf4eac4146b710f6f51513558672dc3b96e89aceab16e9f21ccb91e156b94b49165a5c2dd56a34485bb2cd314669ae465aad6202d4b9c59cd56d3538559dca7,
  0x2d022dcc747d140851ea0afd4cd8e44d46b9458a92fc870309dca7485a6b907d5097f135594518f1d2ac34c63a168a34d2a8ea26fd22e3b93e99bd42950651d5,
  0x587aa8a7e98ec161c9d2acf6a716e2a53d18d4765a7618e8727c1eca74393f3b32da613f4f12c58d1f47c385fd1cb734d4b9f89dc4d314cd1d23a898b4cecd33,
  0x130e65bc3990ea7d6d036997f3d25d565145498230572b7274c70c1829ea69a9483a7c4e98e305215293e3056f7b08da38fd305722958f4b2de34d039e98eab4,
  0x24351d3a54a955612c638c72da0e760a5474a35bdbc2dd45558a0a0ac73d6265756f5154b471454154a7e89f7accd16c518e31c299cda63d49cd9c1ccd37ad1d,
  0x41c8b4ec8e9ea20f3b9cb2c66a62c71eabf1826382fc4f43a2e5b8ae10eb745c96df4ad9a7459e8d3414bfa3bd44398ead8af130a3b4a8a1f
      ]) (by decide +kernel))
      b_sub_6
     )
     (br 153
      b_sub_7
      b_sub_8
     )
    )
   )
  )
)

end OMA.W315_119_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.W315_119_H3_R1_H1.closed_to_goal
    OMA.W315_119_H3_R1_H1.init_r_bits
    OMA.W315_119_H3_R1_H1.init_b_bits
    OMA.W315_119_H3_R1_H1.main_closed
