import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H2_R1_H2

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 157 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hr106_hyp hb120_hyp hb153_hyp hr157_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr106 | hr119 | hr157 | hr217
    · dsimp only at hr106; subst hr106; exact hr106_hyp
    · dsimp only at hr119; subst hr119; exact hr119_hyp
    · dsimp only at hr157; subst hr157; exact hr157_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb120 | hb153
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb120; subst hb120; exact hb120_hyp
    · dsimp only at hb153; subst hb153; exact hb153_hyp

private def rootR : Nat := 0x2000000000000002000000000800400000000000000000000000000
private def rootB : Nat := 0x2000000017ff000000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 106 ∨ x.val = 119 ∨ x.val = 157 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 120 ∨ x.val = 153 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x2000000000000002008000020800400000000000000000000000000, 0x2000000017ff008002000000000000000000000) :=
  (br 83
   (chk 8 5 3 3 5 17 (p512 [
  0x4cfd4ec66023f58a2c4872943f8cecd34e3e2a48734ca5948873f46490d404fda49694363a22cd397b34c19e8d32c419e2ecd10d66c7419d9a4593a69a961eb3,
  0x3c82b051e4163a10e4f9828f8693d1ee9ec342dc644e61b292b6a6c765ed32d234c9ad25232c2929a70d06166c742aa5b5249fa0b452d42dac6a4ce59a7e91d3,
  0x9350c80bde4639863879754fd0f3dd26bf0975ad3d10fad8ae9364c7ca2e52a7cce43ca4a3eb9294878c13e57252e4c97798c9404a69013e4976694b190b57cc,
  0x9f45c4b8b9459224355287a4c82a3ab1a96f348c7b9
   ]) (by decide +kernel))
   (br 89
    (chk 9 5 2 2 5 20 (p512 [
  0xd5fe49c6434e0287d043fe028ece59a264baa8287b35f22ce5abfd0f3343f93ef360c7c4b50e1728ebf4d30fd49a3f4106721d0f5ca8425efd52ac5523cd8329,
  0x933966a1e22e87b4d8a4144743f8da43c16d287b3487b056219a91ab29cc0505047c7505b4a1eb181d1c80a7252c8743c828a5475fb194e56a31efd54849c745,
  0x3c9427f10f0334c3f9fa7991e97a5d0f1fa0b31db0cf59a628336333d5490112e9eb3582b10bd4f632575728e87f9e68bd14b09e76910d36a928728a828ad36a,
  0xa244b8fea16696a40d4a879fa9d13e3392e28aa140cd1a9717434ae514fd43cfe22e369fa3fa1acda4b04404ae4e4f95488543d0360b14878870ba14d5d16489,
  0x95c0b9e61e6cd40e7e930892859a7f15a5091d56ec615a6d9f9a7050b69f8fe4993f495174768a879a4215a6464ad12a6d2325ad259b390ae28a3fa3a58539a4,
  0xd316a7e9355bd9625d17475422d60612ecd3a
    ]) (by decide +kernel))
    (chk 8 6 4 3 4 15 (p512 [
  0xb495294da24d2f48e3a28693016687c94b4709780b2c7ccbc14c9348bdc5a8d380c3c33a5f0308b10a9321e02cd4e8f728e7b8f69f28e87a065c8a166a2d82bf,
  0x2c4e98a314a116b1f43cf94894a2727ca44a586b4d3ec121a405173e50f21a7ccb5221ee9f93faea46464b19a71d346d3010f780d2449a1ef95a8a284354b0ba,
  0x49a5c4bb4cd72c7231ff3f8092d4e44ba5e43b2d2335e5234c48d9669a52b18cc342f4a2b14a517262a1a404a1315269769be48ca3e80882ce5293e50d48881a,
  0xcb27a9a9394fa1e162914649d253392326451966a2e9cda52e4667e13ea2c649eaaa8ca2e27ca2c651fada5c13eb125d3d506334d2528fcfe0ad3112658cd0e6,
  0x54bdc629ee81a2c459ec8fa0241529548970c74358dee45d232e4a1bdc8ea3f6352d9a2e51f2c4a5a0a9e962b5202a5ac6cd8c93d52c29562b533466c061e
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000002008000000800400000000000000000000000000, 0x2008000297ff000000000000000000000000000) :=
  (br 148
   (br 160
    (chk 8 5 3 3 4 16 (p512 [
  0x797e55a9ca57c8a782b0480a3a2790129459a466292358a2ede294f91f252a7f6b20a7ca4240d052acbfc59968b498860cd2bc050523690a1e8711949cbd4ed3,
  0x3d964fccb20aaf232b49f29199652d7e4760a5791b9ca2e024752123281cfc65a1e4b90f79c8d6225e43c6d4ecd16643d8a6b8ab21cb0a7a3553883a1f232468,
  0x7eb16463248ca0f1b1fb2353b1c3154547483a462bcaecb19697b5c83d25fa0b18ca7afd18e65c153232d03688f32f52315e59b1d4ea927a7a9199f9f23e6364,
  0xc927a7cb1501246cbac421d66a72d67e93980939484fd58c0c22d968d9f250d614ded65a48c92f83ad2fd64858c64c523290bd4f9528
    ]) (by decide +kernel))
    (br 83
     (chk 7 3 2 1 5 14 (p512 [
  0xe4f51d3e636236a2a428ec04b9c3de6126aaa970d3e4f397866b04b30c699b7356e8ac8aca60a3b190baa1cae6791952c67b1e5e47c348ea0a3052186cf6d6d3,
  0x588727aaa983191927cd75671b0cf4ba86ae95e919053f55d6396b5750741491a32a12464bb2582464b387bcc224ad4e6029e888e6e1a0cfadc344996667cf6a,
  0x43c668ae679575d182246cfae90eb
     ]) (by decide +kernel))
     (chk 9 4 2 1 5 17 (p512 [
  0x245991e6d33e1a82b3482a02415012cd3f669494890d67c7423d713250f2a61a7990d7ca3aa5123828aac3cc146e024066e27b0156d0590921a49058ea66bad3,
  0x94cb80a721565246d88c04f320282c0c406b70f142f9202629825f952304a958c34485261c939ba9051230d27ab7c3d8a0e4c9368c951cf33e692b90912aa64d,
  0xc14f482a3b551570f15260c6440d0f63bcc88a1ecb68880cf4598819e6fd3363252d194bd9233d56991565798e3cd82d18ddac598cd4f60a4661e52d7133c9ed,
  0x183374f5e64646b97f031e6aab1ccb23a2c50765a3224c8781b34465e681c3c669fa31e0640cf35c59240d564361e58632a92aa21632879032f71943de6c14c8,
  0xe48cb4af2ad0512d81a1e7cbcc50d5681c8c20ef5559e67cc6d8e31c57a2282c0c8c9619e91b23ebaab609074150f24596d120a4150f31cb3b9886d550f81a6e,
  0xa4fd81891c350563ace4220355524b494af38e9233cc91d555b87859b04af18357559231fa4f583013e63621f0d10d91ad2cd40596991ae25c43ababf5790709,
  0x99563e4c9a49e621b2332e6ec72061f2c131e3646cabc0d9a2af0397923246c743d96bf07ea3a0209335b1612e8f4bd5759c0e1a0f391ad24360b0320a26b235,
  0xc9286064f44bb15821e70346daeaf2eaa4a6e868f321d5ecb086c8e062c60a40e3a4048d25d9e2c2aba73012c55e48cf9556362b70546c91c3596cd08733d664,
  0x33cf3524d746c599e635ccf446062ccab8db0480a361ec
     ]) (by decide +kernel))
    )
   )
   (br 163
    (br 129
     (chk 7 3 2 2 4 11 (p512 [
  0xe8b24248e1a7e95517b91e8d2b55d438094335d62b510e9e98e33e322028ccf480a228298b2b698b5878465a73d5d505446ab6b0b1a192612b47a86ab679aed1,
  0x34cab346b133d23286b8aaebdce4aaa1f0112b6992335d5e2cc82aad236092d43ed
     ]) (by decide +kernel))
     (br 121
      (chk 6 2 1 1 4 10 (p512 [
  0x269a96b11a63f686aac8ca593d2c47ab3ca569891bf5a252c8099e22d4ed3b58c75acd360c649aa7220b214e463b4562254b124c872cc9e966a192c9e9ed4f0f,
  0x2e669b349fad27e98
      ]) (by decide +kernel))
      (chk 9 7 4 4 5 19 (p512 [
  0xcb3c929115ce965155d82aeb551614d48c8cf8b80aaa3d59e23a88da5556288f62cc5415f32b1822646696a9ac76027a87fabcf59098a465053148f7ccf6d6d3,
  0x1d4d6035b1fe598c8acb81273698092562dfc28ab38282752529e8a9aa72b32729aa4aa1808b2c95393d58b7324a8b8c5d84444f962cdb451ff651977fab74d8,
  0x928444b68f1f29fc952624a8f12c8b4392b4f4908c19cc951755c154e139c896250c648c866c0525a5e5d690b382843e429c98a4cd74ae9195a4b1a2ad4b4a33,
  0x6730110e5552b4f6ba534c1554b3928872ac4498259c94865552549c156255c8f3150f22219ca58b93d92be49eaaa958ad474f9929578bc042d8b7d748a568b3,
  0xe2f602ae9eacf9e892e3492d74554c53c891909821835d1e9591671d668a133c935a858525aec848515e49b3455b04d248c55622b09675d0b366c953a494bd4d,
  0x964aaaae74b8088f15947602a4c44584c72fdfe564a4afd21888cd8ec942729f33c5d9e49535655610cb2762e5fe4a57517abacc919835510523c8ba95f2c522,
  0xaf94764a22eaec16564adea27290b351d32eb7ae35d11959ae691c5c8896a959498bda49ca92525392992b4e5498ba153518baea4a6691155d5d4960aacd545,
  0xcc98e9195f1917348cbf24d162843dc8d5e294b348ec692c059a45c8b121baa3aa4ad59ecb19a334fd5299e294c711cbf33e872b2222fc90a7248c148bae62a6,
  0x21a88adf433458eab1624052624288a2c1ee4649956b1246117238bad6245a2af21ea69431cd4a91ad5fa4951115644519878aea4b215987b91ac58e514a9105,
  0x6785b2345a6c29ed0d4b58d4e23d6acd111869f2c716a19d9a4359f17057602b5598531fc1b91d53d0dfa
      ]) (by decide +kernel))
     )
    )
    (br 158
     (br 105
      (chk 8 4 2 2 4 14 (p512 [
  0x2cf2ba2bca49331b43c2ca464cc744b9e68e91b576469d8084d6bb0f2aea6a92b0a5f177c95d23b213e490aba7ca1e4f86897b0448d5f4515eacad4b4d060aa7,
  0xb5576b6b324e022035d3161b2104edbe2ea089da4a0a0bf4e927214c8a0c3d0d494516de97c5d8af916a4853e8e95d495ea4acff435f22644cc95171fe7adae0,
  0x3a324b0d26bacd4145c9174b92645d134513aada0a21b0425d232464bb344bacc4cb041f566576aa49a76022d4c128a5ac64aed060ab13145ad0f4ca8256c4e8,
  0x11243a7493112495
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 18 (p512 [
  0xfcf325cd2cd8088ebcc6697579952b32ac8bb2c91a3b371974b908b348ca48ba94ef34bed68b8d196ad47fa4680a1b0316b7997ac125e81a46cd8c9194adf2cf,
  0x258ca82cd8d87b12efd24c2388ba868db36463cc9fa591b4bacd0f2468daadae48d7ea71fa20f6520e45da2fd16a1a3238181a63681c8d563db042d6925f859a,
  0xf51034393e48cfeadafd82ab14b8c8af5749f8789f192ba93a324abb1bf4505fe8b93ecd172429218789f66ad6464045793c9d192918b98ca82c1246a4a964bd,
  0x21e91c860611750646b3345032072160845e42c965b14838d7588b315b41d9723105a0a4268b1445d5b1fe4649966b17e84ec04c510ebf819050f70110391a36,
  0x2aea8b038285064683c0457c8486c6454a0e4cacdfa1072650f8088b9932343e421ae973263241e0ab32bc5a4c95251b59afd82b112343c48df2a4a42af59923,
  0x55983d91b48cd6b356d7ec10b56ba56a1891b2cc925d0366857aae83b2e1e505252362cd250743d6640c41e0290952b332cbf7a890b3517196598b590d761a1a,
  0x5c46d6b5da488da46b357846cf332d035cabc8d91b59c5ca28bf8e95f253485fc94225968dc5cc94eb3413e8b7993710d9199282d744fc5c64ad697a2f1b2372,
  0x9d59985798adb2c659ac9591bf452d9648cf36888ba4695b2cb34e8aa9a36948c4e95d5e972b309d59b5e06126cb40e1eb5169928599966b923693263a5a48dc,
  0x1a34917f450
      ]) (by decide +kernel))
     )
     (br 103
      (chk 9 5 2 2 5 18 (p512 [
  0x99fa3d4c560c0480a1b65588fd0732cdfa698d32cd624ac069621b1b103aea1b014ad5b5f8b1acacb31d2b40c9ca7f01246c122229497b585d444993db4e42ab,
  0x9224e8b4c5889ff554595529a993ddada668d6c68a2e56d2e2923cc8f2ce96872ca4ec84465e63fac56acb15b6999681891809191a6f944501ac8cb34c236916,
  0xed6f348dfa7cb46336511a2d4cda198e55c486ae97a730d3e490a5a3d45aa5b0d9791f11232a697527e1a4354e405324044aeba8ca6ebec444e6330d06d173ae,
  0xc354b908284f92a4b17f94ad31397ab1c3d4a569b042cd4e8192b4e54569850a2c7b0a134de697a9c81c958214580b4d030b1799f2fd4bd6b6b1821160da4ca2,
  0xa629575be736924ab399f65c69b9d2ccf9854e50d5772f55b5b4c16a97d6499928c13f4d38683ccff928ff96c6c5089f69c35f248da21a7019c8d15a52b3f491,
  0xdaab458b9572968cc95170f33c84d4353f928a725e2e69909452cf5548c90e34496d291dbc91aaac6d667219aacafb4555c4d6b25768a56561514d337322224d,
  0xad8323b0366a4c23749a2891b356f60e3a5261a475539a8893e433a6aaca96b52227fa6ac114e5988781ac4476d2acb364a16aabd747fa3b690b0e4d2b338a68,
  0xbf8191b22d030ff2051681a348e892c65378da0691a84b791d818fe91afc8d8c1c8cff2fd163fcfd9ab323a7f9e660a067b1694657e4bd2140dfa0ce495e71b4,
  0xb7b047aa72cd0b591a9c6091daea5c2350d24692b34919a2b55f8d1246b54bc0c5ea72a98
      ]) (by decide +kernel))
      (br 128
       (br 105
        (chk 9 5 3 3 5 16 (p512 [
  0x9c1459925578af0dd3a56c64669824bcacb5cfc8bd26422ceaa8b5a4d7457aae5a961aaa1f3924721868aec8cb4d1427cc959a46cd14959a472124266cfe3aa7,
  0x82a7c93a2c652524b8b1f28ba46af1ea9290e4992357ce59a414bf16b47b34a2aba336cac111e972b22b9598ccfe561225899b4508f88d7541a4859d2cb38fa5,
  0x8b13233517414ba4c9f9f21f325464b33253a316f91b4b315f192fa4e9625fa47555a822e8d93a9192d75196095d4fd2325c58e35651e68ba0b2515b199c821c,
  0x2d53941499b58bd0af6b2d65f942b517e55a2c45ad6997c91911e43dac8daac8b2fe7e21caf5941b22c7b2fc66aba4660aa99259cbe6824844746d18e4286a22,
  0x5558c14c8ab4784b5752e690b32991e48cf61ec9f8d88e9752355a74ae13a0dd15352b29929266a428793291949304b592eab93e8b178875dade0c4351687932,
  0x75354c8bed621d6c24455b04cd928b38b9211dc3dacc3b8b94894cb51219fa46599825aac425d82488c12453e305565a9744f92223d424651d4bb34579222432,
  0x143e59a9cd66824315790aaa9aa9227e3a4750f4c865a2491a6b211397fb34ae21ab54747f8b15a9329ac84aaa324cd9c66a1a9a9335910d5553536a3a20aff4,
  0x6266a467990f9ad64668cd2c427d6317475663348bac52e2bb5924acd60888d651d9fd14abaa60c54894ccb2ceb25a58554d3f66945335535262e474f916662c,
  0x5fd49282a4d745aad2ab89cc352566d9cb09
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 17 (p512 [
  0x394145e46cb5f845a7cb4a832f083c95673743c224bf45845c7683238188c91c8ea329724a8cd2c8cce44e5217f87aa32638b88b9ff39a091b1fc9d4fc8d4ecd,
  0x4e5615b8cd550d23682a42658b7ce5212decb8b8fd1fb39435495a8f332c4599682ad63b5d045acccb8e88932d193d4f39cd06462d5071271b49410a971fd268,
  0x9328af99ba961ecaca731b41cb7a6e2d572506931d24a5be362de9bda482cfe3ad77996956c8ca950723a5654145e0a24e329711757ac70f20f4b6585052e87a,
  0xa594b8d8ab2c5212b68b84190c8d5ecb282566aa41e8613eb513ec12d2688a55a95e6baad0391a562965ad5e8bad49365c3c4395e466decb83e4b1a0a4d6f4b8,
  0xd2340c0fe35bf50379a2e8b5a94b55b5c1ecfe234598d75d4355646d3f20e8b2cc5a53f1d48cb4acaa0a432f12611b5adad6f43abcae93748edec181afc47556,
  0xe575252ba92bd4264da909a5396092317aaf2d4a54ec0c4a83ba4a68c8491ce60620b5d2ba2429ad75253453f371973ce374b166819a28bc8d8212f485faf345,
  0xb24aaca5f655bc52e364d55d9184d284a754d7227246d07abb06b910a91942a55a8c93cc505e643a431941ca0a0f1b57bf42950e978b541c41dfa952461cc855,
  0x28b4
        ]) (by decide +kernel))
       )
       (chk 6 4 2 2 4 11 (p512 [
  0x33d6427c92169c14326424b6730d24295a867e9393e61aaac3c6393243c87a9d7d5cc3e53288cdd556985860a88b4e576b16648445b2d494adfb17105639fad1,
  0x18
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x2000000000000002000008000800400000002000000000000000000, 0x2090000017ff000000000000000000000000000) :=
  (br 128
   (chk 9 4 3 2 5 15 (p512 [
  0xc9f2b92bc2bd6f0b1636695eb38f82bd7ec19629e90b66d14aabf5398c9454c5390975755e9ca629ec4429d5e9fa7a4cc2e364649e89d335f285d149abf54ab5,
  0x3e98bd45697a9d2dcaf7b8cb34c5799669d3c35cb3859a6a713afb0fb6594e5995ef966ce44ca0e5fa8a2ba8f4e543578adb2c9fce5314f59a2bdfa1a7052b64,
  0x410d33dd5e4e8af52ca44fda67bc7e8a216a73ec69a167dc7c2c4bf369292f4f941a159a28a65b4cf7274afb3636911ea4389d28e871ae69ac55e274878285f2,
  0x4141fd6246d0acb40e9e15e4b10a41a3d1b252b35392b47df62bccb286fb2365c94346e3e2bd62a785b34226629f8f640d5e4b93a18a7a95ed3276223ed0b415,
  0x1f64ea9ea0895d054f5784595ed3538a7264c52065992b46e7a589a67babc4b95e818d33dd329d94bf42c51f69a062c52920cf91b59640cb314c589f25cb2d0a,
  0xfb
   ]) (by decide +kernel))
   (br 90
    (chk 8 5 3 3 5 16 (p512 [
  0xaae5222ccb70a99e96e63a1c7da8aaeafcf788a0a2651d334f7415421729aa9acd196f7236a6a5abf17258dee50d7f11286b1a9e9fc166205aa52bc9ec15630b,
  0xcb2cdf232de70d27f05a08fd0fb8cac4f74153d888c93e466a3a82a243f50569a36a714a66a848dc4c529f68989944636b327a95911699194f56682ae6631f0a,
  0x64b1e62f723a47622514fd8c9454e45553d88a724661b1da39ee4f5472227e91944555a3a7b1d19a88c1662b127219a89ce5224e466c65421e69fc6505588658,
  0x20e5fc4488c7498a230510d4498d1962f2cb8da270d7ca7a88885165224aea3b2d132fc2250b0510d429fa9ac74475f68d8fd9ac4466a2629622
    ]) (by decide +kernel))
    (br 83
     (chk 8 3 2 1 4 15 (p512 [
  0xb458f72b4c57d8314864b22c62becda27b294748ea325fa0d1f28a9c8fd3e50a54bec8b7989f15ca393e3e55e7b8f74396c564cd5cbec62aad1e47d974f636d3,
  0xea223997e162b721c98a52888876baa6166390755bdc0afcf4b645c4c87a088105794a8ec721cbf79971163054661642c913dd2b88abc5ac4fa8e432584494b5,
  0xb63da7e55a5619b632c64c52b33d7616c711d315f679879a0f134ac2bc2d8e8b087505662cd1316689c7d8e4f5193d51f3e59a23ea1b1d4f262b721e171b08b8,
  0x3cc44df73f0fb2d8e6b1835cb6674fc7385b342ea67798
     ]) (by decide +kernel))
     (br 125
      (chk 7 3 2 2 3 14 (p512 [
  0x6162b9294444f952a7da61f2d34b59b371168e88725e064359ab710a2da06d713125d729e869cc61a1966996f31324a6c363a858548b92fda660e87314fe22f7,
  0x34c69a3c8b05c9fc8f69e0c5c8b13162266a1abf07ea94f969a7cab2cc2ce22869570318a4e99
      ]) (by decide +kernel))
      (br 69
       (chk 8 5 3 3 4 14 (p512 [
  0x163a9e54c2c12f1d0b798a74515627cb1c9e8852c5527c90d63dcd9632c3f97e4f97d3f23a529eda627454c44f91f2c7a192920e9fbe62653c4f6baa6dce16f7,
  0x3b4c23a3f55e5294548ac444e1a98b245753989a0af99485297e449394c592b10bf94be49cc668e232fd245072bc4e69f4750622c710510e82be49cac4b7a8f1,
  0xe6589111225b96688ca43892ab110ebf81abc2953e2becb3b97e56c4b6b75d5cc4f82fcf6b93d4ef4fa3894a3afd4442c5963fa54112776593e7931ebf9b8bf4,
  0x20ab94f4078be48ac44b8b94dcf35750eb328e47652b718a89b5c6293da09ae20a58a1b295bc0c2cd114158a959
       ]) (by decide +kernel))
       (chk 9 3 2 2 4 17 (p512 [
  0xca26a126219ab931454cc6527aa3632c8f4d65629f294ae7ad37c8b599afd5e50d0c766d04969faa12d6a3a7a434cb3d59a9cac434d9a7ec7cba9f29cc2e3299,
  0x2e3c9ee4295659aa4b5a5ab8a742fcf32ce82af129415473169e8397e334af19689a948763e8235d02c70f714f859ee63b357e6b88f8e74746d96910f73c8e69,
  0x7ab2c48a0a7e941434fd94abc98a3e21512528ab295ead35c844b4c2825b34eaa9e88953e620b681922c71eea92be1a46d0331498b4c5cacdfb293d56223ead1,
  0x11332c578b6f394c34f50d37eb147ac7e821e68ebd5052b6a694db8c3672252bf166fd50854a5466bd47b99662c34628a982b4c82ace6242c859ec8910d50912,
  0x44c479434af5d562fd4148d95ef92727aa0a334cb7cc7c3e5fa48b158e4a4f91f298b1ca2a727a91b5792eab7b8cd26e9cb14c71f232e3af719b1f69d0486a0a,
  0x644d56f723a28ec93f4cd989f28d9478cb4c9b8974dde6429053e4bab2cf38f84fd1b59ca4f332d623347e8f93250a2d7035890779ca45996279b1479c7d5e33,
  0x3d962fd0b1416527c8f962894ac519262f99cb1c46d9689931285e6197294651b40d62cd1194a4f9346a1cc59b0b14216eab93b8398a223d4cd2c53185a2
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x200000000000000200000a000800400000000000000000000000000, 0x2080000017ff000000002000000000000000000) :=
  (br 69
   (chk 8 3 2 2 5 16 (p512 [
  0xd35c90a726bd3c9fa9ab554c0c414f9446ba5a8f97d8752c4fb2d50e3d43d54e4c6bab323a90d0cfb798528c588c84f514b1a32188a54a58ea873dc95c14e6c7,
  0x982cdae4e63a57aae0ab508751e9e7d94727b055abcc536c62872d4e5a260e9e086b72fc95cfc444f55997f4f609192b280a0a9cb04a59625fa0b3f5356a20d1,
  0x539b458a650e29c3294e8757acc10658d0d6e5f94b59becb9bdc2dc875597e1f6b712e9fc04bf419f228f113e4808791fd82872fd6629c892b414e8722572b33,
  0x18d2fc3ca0a5f8be830f54156e339ae3d4d72ae2e20cd72e45c9b54e11a6529c
   ]) (by decide +kernel))
   (chk 9 4 2 2 4 19 (p512 [
  0x125caf14a5495e829eac729c172f94856a8c9ea46d29a794e7dacd0e0c533a1c7f32e2dafccb3568194f3447cad57e65cdc2cd2f5708753e8eaf1ea5fa9d06f3,
  0x87d3943a3d3d670308196a8f26e479ea3f598b315c5328e4154757d3c639295be96fb07e65b4446dea82a9cf6224a72bd0518e579ea1f91ea3b2ce62e49b8a6c,
  0x3dc5aa3a97b1a9612f6380adcbf8b116ecd3dec6cb19a39acdf68303054a9fc4505475a22fd320ee41b445b8c7bfd0c4a5a28fd1a9e31c529434850eb50ab232,
  0x598298e6f72fa7a8b74159a21ce6b35388533452a5d1d35c52a3cb1a9ab72426091d2bccb35e222bccb35e022bdf2ab14a1828f1848919d0eb35a96345cab1ee,
  0xd53c7b9b98e4c94f4146529e2e8757acc56952478f65342bda2a95b839a654358d9a296bf1fc4c62e45d4fa9b06f755888cf54d3d4a5a6447aaf1724282a52cd,
  0xb4978db04286aed1cf6c7538908f27323c3fa4247a94d711a415ae9891b52882ae47ca96ea52d212945397b01414da29532875a852e8ea728f4f0caa78f65395,
  0x673344499abae052e1048daacfe4e51f1716efb60854d2ccd4758e2368723c23c7b55e96671474151daeb1d322ea7b087808457a9b51d051cce7b649425592e1,
  0x4b91725d573e505a19011a2af27a90c756eb50a5a427b94f1152a0a579eac7559cc5d4f514e2e7d8fb1ccf63f8f5175438ff173ecda8e97513a559b47ab1421c,
  0xf525d1f2fca52d4d71a23dc2d4af3547d2e3350529a52d3d11578f70dd1f1ecfb478fb334af474f5638b708f528dcfbb18cb3ec5baa4af1eb5328e
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000002000008000800400000000000000000000000000, 0x2080020017ff000000002000000000000000000) :=
  (br 121
   (chk 9 4 2 2 5 16 (p512 [
  0xda6290a324843897e90c34ae1ccfb67f1e12c8b4850543b4cabb1e2b8a792c8b43975162a54750563bf4ab8861167b31e8e41d0eb39484192cb321caf1ee3ea7,
  0xd358a6b19a387b20a7a94a22cf6c734cb317e44e826884ed75a6464c95acf64220d1b2963988b0f6af474ae8288d086ac5167da0c56e1a8cabc3da42a5a3b1c7,
  0x8f1f10e7d898a32b19f6c12824c51912ea0d8cfb60886c656ab311b7eaba20eaed39e862ab6c72fc608bddd4fd53e62a2829b3150e0b7934673231fa272c72fc,
  0xcc79b857b1cb343bf4294b95990334cc73451e32d5ea962ca46696f27d2112e4fd8d963047cd8c7c93ab516a4e9829910e8eb2f415986096ab307b1cd1ecb346,
  0xb9eabc2e4a51f6a09335b27aa2d1dfb1958886b04828c186a5b3908b579722ccb12e4d32be1a8515e5fa1a3458e732e2b59a30314b1d15e9ca062973e31e962c,
  0x933468916c948c9f99669937334d3908cd294956089519ab332cd39c8b322ccb34d530d13232c59cf4b4cc54a8e8cb5c9a6fd15d56c5f9a74f8695751c25a648,
  0xa35b17e2a69e22ed7479890532cb3227571a2346466999657a6a5765b479cb147c8892b5328c9fa2cd551831923a66abb31a78bf21c5997f13475f62b4bf688b,
  0x5091682ad43d58ed12eab3908659670d48e7231c54b454f2cc7e8fd8cbec53cfb60afc5fb4e63471829aa361932d4742bd9291cf6822ccd313769966638c13e9,
  0x123474295fb191028e9978395dadcc45a8f55299219252c366f2114f7aa1a5c831d165fd74
   ]) (by decide +kernel))
   (br 143
    (br 101
     (chk 8 2 1 1 4 16 (p512 [
  0x24f47cb447c9a6fb4a823d6eb55043f64669cc42ada75b5891128688aacd390a44a1a4622539485194756a7db347ca466984454ad37d8d31a7374c9232a5a29f,
  0x28fd9496325298c153d16af78eadc4cb4c7c8d714c9714a224a54192eb75a8c72734b58d3231c58d624babc63a75a323073345fa69a8612e4e4fda5c8c7cd6cf,
  0x5289d5add51b12e07939b1c8f528836bd8c2958e2968e106f951ed74318e418975ae86af1f6264fb41bdc7d8e6172fd59a86287452ceb62e4af1726bd0cb38
     ]) (by decide +kernel))
     (chk 9 4 2 2 5 18 (p512 [
  0x53351316a668f7471727ccdc6094a9e8305fb4b9484c59a89bf63ab7598f707f25d4a5cc44f91ee299cd13559112c64e8f960acd3e4f4152f72c622a544da6fb,
  0x4eab4793923c32531aea429ba64c13d8b58d8b51725299a50622445a7371825a99a50ec634cb544ebaa75988ea46cd5ba7c898548968ec4494d4d135356e2c4c,
  0xa72b50e9ea43118daad6ab3166638f7a08893147b0ae3bbdc17d1e57cdc272aec4e8ebfa36a755b4c20a48a9d974dcb60667b8e6a08c1464911cd325b0b616d,
  0xe36226fd46e7b5d19a63860ade46182b731e374153939105ba83fa0b04fd0a73d8a3a3e971314ea09021fa55d754194c6d322228935ca71ae35e0a56a264dca7,
  0xe975b8b750d8e16e7316e5354cac20b215891248d1b21d9a25436a24c53e5823155e1454e5637aa7ac11397a98f1333463a527cc6c31cf6558cd31e26222b731,
  0xcad450d8e5c95e60a66f22d4a707b63a7429cfc4b91363b046b93a2549125c8fd1abda25149fa72a2ad47ca1aa92f6bfa7aaf1f27aa1ac1a0c8c5a95f1ef3932,
  0x196e631cc14e5a93dee2d71b51c3f52ca9ad6a1a1c836390546d6e3f8ad8f9bcb442dca73d57c4c14f436396e2029c952b723d6a3dca1b1cd727a8ea86a6a8a9,
  0x5a94da
     ]) (by decide +kernel))
    )
    (br 101
     (br 79
      (chk 7 3 2 1 4 12 (p512 [
  0x28c8ae2e5219e9712af4109d46c97b792356caea3c5e02cd09957a8e245ea1630d3d4f9c187a95ed31621f2c59e93b837ea96504a3962b593aa0c845ca659a7f,
  0x41ac4918c540480e0e8eaf0b190aea4aa0a232989f682ac41ba391720a7a97e85809012bc7eac4295313d5fa48a5a8501b58aa67ad324
      ]) (by decide +kernel))
      (br 63
       (chk 6 3 1 1 5 9 (p512 [
  0x69a2c699335d5049735c4c9a7a78d341cf75a8f75487bd3d41345ea1ecf91530725d2248cf928e9b9dc809fb073dd5eab
       ]) (by decide +kernel))
       (chk 9 5 3 2 6 19 (p512 [
  0x3a5498e8bae8bf2cc69886afa7ac42182ea5917669054358e10c654049d14d6a24263de490a035db1adc1b8b11dd8e4191e31501202852a463d2cbf57aae4747,
  0x2e4d480ad51ed355890a3a2951d1eadc638fd80aac2a4c552898c45054051218a639cd635587b94ad13d9f2830e63d99a8b96ab3a19073f46999b010d11a6219,
  0x90c049098a7b9214152d1ef1d41d8c3d8e6036fb53d8eb35b868cc52d46462a331d1ea8298e57868cc54d4663a830f67a96ab30f60fa2c9cc39bd4ee2955e2be,
  0x9ea50c88a94f555b1c7ca0a34e2e3ddf6a9628b533466c84bcc348d91614ab521e9c4b96a698833145595e7aadc5c7c8fd43652c791dbc20f4b2fc9ebdcc514d,
  0x4909624b6d29892163c468618e431217b906599623dd2d82d8c5c8fa57d1e63a9ed31ae58d0d561eeb719a1b4830be02b30fad38b8889cc8345c3ea2e47b4c94,
  0x1ce61cd5691d0c6b8d72dc86b3af8af0f72bd0a8b1ee90b1a8eb1ebf9cc909624598ab316e548b75ac8e2f5b12ea68435996b4b47bab680c46c62e45ac045ccb,
  0x722c5015a9323dc398ee37c7b4c1f64c95d8a80d0c31d2e2f91eb3558a298ab71013f682bc8f68b18acba0f4f34e464451d14ac723c53d8e2bd6e69957231163,
  0x1ccd1abadec62e6af20c578afc9d5d6b27a95a5a4ba0a3d53d25a9ec450598905a6ade86f718a3448b2d6ae18a90d5c62c75114de864044359843949573dd012,
  0x916af23e031707ea72b6a0eb73e54da7a1a95abe9b8215f298931505ea1cc571dd8e0dd1eab22da610657057be4af5713d486624bb2f5f131afbec8387359662,
  0x10729f0120f291a61af4334e02b2a52ab1526682bd6f6380ae69483babc2bcc75ba2c57d2d2d1af75a7c8c41a9e34d327d89198eaf5bb145791e34d8a28639
       ]) (by decide +kernel))
      )
     )
     (br 125
      (chk 9 3 2 2 4 18 (p512 [
  0xaf11afcf4f7959114e4fd10659a2644d56c11662cd135baa439b1c46572d39491134d39139534fd64a22f70a92d516698b362d1c2a6233d1fa2756e69ca63aa7,
  0xc447aa4b53dd566b9fc35d713e67a3dd3d13d5990669a14a3a7a5ad3934d4380a22b18ba2614a9cc053d3349e9665f99a335a7173dc9ec4e6a34c8bb345fa941,
  0x2f18e2dec65fbdc31e867355d1c479a65fcc52fc97529220f68bb4d0333496880dfe2ea3accf725d0e0b198a2e41dac0ed62569ec404c11ecb1c9acd3e4e4852,
  0x56650d16a53358e27294a331358d0307b529426293a33602315010dacc7b8b6638c73056666a0d6e1631d4a441a06b1adcbf1135b97e3156b23b43638c72dd52,
  0x2f745896a52c15349b91663dbe061eec739aac58a02669018b86763acc8ca2e7ca26263114663a23a5287b3350f6b0f643a2d7e4e49f26a94a3d662d7290f631,
  0x62dd8e296b734c9bc052931ede2c64599a899114363a4769ab734c1ec54916b752a269f35dee83041c75177b8f715cc74b9132c4c712963895475295b95c7ea5,
  0x2e732ba7cad91147b1c3dd292d43dac58e5f8c53dc534350110d2e4d1ada528cc4c4bc0d6e16e7b8ae6bd0cd38b88eadc5c8bf2de3a8bbdd3e8b1ae9493e4dda,
  0xfd2629ec463a609318ba0214a531ee8f23a5b2
      ]) (by decide +kernel))
      (br 129
       (chk 8 4 2 1 4 12 (p512 [
  0x72cc20cb39ea9f23808265664f458a2d375799b5d15a55b46522cc909061574f59a7cb7089a2d5ed162921464c510e1ed4334cae992d420c7362a4658b458f47,
  0xae523d5054452316948e230126e20d6e5f96691ca415eae5f9666b96ec545dbc5b9664f6425154d828aeadcb31668ca234f8e93d29e5a9a311918d350cd19c8b,
  0x9705f95e52444b390cdd561ed4327e96c1ca7b5c4fe53834395718b11247014f9fc909ea828a588a4648ca7c44d36296948cb3486024051d44c3facc1fd661b5,
  0xaf10a44b166358a4eadcc712989b4c9ea6e0ec7344d6e222b76ba2c17e5763c
       ]) (by decide +kernel))
       (br 105
        (br 139
         (chk 8 5 3 2 4 16 (p512 [
  0xe2952b2ceae2e4316b5a953e5f48dee29cb380a2c435752651d9e880cf4a792180a9c8eadef729aac9ba6223a5796c8bb59933e6ae089294a76b439053dd5747,
  0x729acba562a70d4442cd5f014d490a2216d66b132e5ccb33f69ea78d88da3a88a9cbf23662a022fcb687bf8832bd2b14e5799d1b0a7296568da7eaf3d14e2cd0,
  0x3f98c40a46570b35396a5e8a72c89f2550a568a718c870ed626d14e1fc8540a224dca75994f91abc59ae44f97e53ed613eb5cacb6f
         ]) (by decide +kernel))
         (br 79
          (chk 8 4 2 2 4 15 (p512 [
  0x958c7ec7457e2695ac72327aa39ef11ae89899b2146c53caca39ef111ea7bc76d617cc527b1d48e9f35064b34af19a8515f35808bf4f4b1162a5888a3ac63b19,
  0x6e7bb25fa3de723dd3790858cc4ad16691c056a0c2ae90a54bd4b10a68da954e0649f4bf42bd455cf7a0aba5893d42a9517110b6404a3a9d1e3da363dc8b1ee7,
  0xb15066264c4315eb190c14aea5629e993d93950453a82430f9a3939bc939a0a151e8dc8c7a9fa166c543672314b19890d3d67a53c539ee1ed1b58c34f590c742,
  0xf51eb214f4fd4348d9014f547a792b5a94e434b4628950a1809e4a795ac696a36851827c87a90aa0962a70c17abde5632547226
          ]) (by decide +kernel))
          (chk 9 4 3 2 5 16 (p512 [
  0xfa9c3c96a4f51318a5abde6a5485394b4757c5f54e324f54a4f97bc4d0a8f5587ac04b13dc7ea267a92952a6e7b8573dc6d2fcf6214ce56c5f9ed8f6b5fd0e8b,
  0x1e182ab7b89163a64f7230aed1d7e2950d639471ea5727ef7077309fca38a3a6eb1404f509e2e95cee6383ec4cc77b9ec2e6be2e4ad2bafe532529f93fa38aeb,
  0x829ee214b50dd0e13d2295b29464a29fa5ac768ea747aac3b89929cb532e30a8e430aea3894c4c953dd4e57a14b1cd51e2c6366388f31c2b56263d3c2acb3ae9,
  0x2b92babc53d1b3b9fd32112b90f54e91252a1c635fc73252299213990f1b1fd4e1649b88ebdd05b5a14b5a3a5689ba3298ae602b51ee3d4f9404c59aa6442a26,
  0x1b59ddee55d1b0873e5eeab844e0a7ba3ce47babec1a783bae45fd1b5cc04b12cd6a1929aa14b518a3691d398d2f503912d0a46d1d399f45292239b1c51cee16,
  0x5be4325313d91e44ed6634c790c15321192eac68f12d4e5ad1c57942529fa4e9ee2948112d1b4c96a284b7ad4a988847966fd94cdc9e8c54049ea166e638234a,
  0x44e7e94a228f12c7b8bf0bc98bdd325ab1c44d193d88f15e9c9fb0109d3dcf62
          ]) (by decide +kernel))
         )
        )
        (br 89
         (chk 9 4 2 2 5 17 (p512 [
  0xf8b96314e1fd3e5789717669435e58e31cc515e5bd828ba79012024eaad6a2d294972629149e8835bb34c72427c8b14859b5d16f65c33b1d1666b274f2d62747,
  0x52435624e96f63c4d162c5234c857aba52e9e89d7c8993a21b131218db1ebeab1426b9fa66a1c44c8b608cd54add4f29155bda1a9097257833adc9f50c3fae4a,
  0xc6c834fe82cd2363da0e4fabc559ae839164e44fb352153ad6470111b6683fc6cb748d62304af6291b2b63fa54a51565ba74ad8fec5a78c71fc2ac873fc6cad9,
  0x2625b94a13e4141ca57cb34fd22eaf538d765cac99288a9c41d4e8b20eb7a7a1fcf290aad6a554b1485072d23e87f6b8a75cc5c5ba7e29d5b484178fe6d8b8c5,
  0x73123b411925791dbec4c326628cc6c7a9f32113a27c7fbda3a10e2eb1668a913c8713191bf491c4457afb055acf450497314ab8b91617ac13f88b2b29ea9785,
  0x5952c5090a9ea72651707f428a7a59f5ea29c7f6bac646247111ea89d04325ea6bc5c4451348c8341c7b3f8b92263dcc54ea909f21c8b3f87b21d6353abdfa2f,
  0xc714e5b2645396e43a2c5495e4f8ab2a4af5398f231f25894e4449941d0d8d92144497242ab13e55d8c53a2e29d17a
         ]) (by decide +kernel))
         (chk 8 5 2 2 5 18 (p512 [
  0x116f4f1fa89dbe462422dc74aea82ad96e89a5683c8c43c6dee2dd071fa95a22a5272d72961fa0f1326b1b949053f47ec34ae9fb431169196eb594b41c4e8ec7,
  0x1a7e8a92be0b4b14e94c6d6f1322229444c9e39a3a42a2c4491d64bdd4e48caf80880d0cf70f745a0b134ac8da0a889214e4832be978091b7bc8daeb514e438d,
  0x86be531484f518a989ea8ea742b9214b61aaf7b95b29c52d32264fd4e91b548c9192af2e447a36a945bddae29c7abdc18b0d3d582548c92e5ee8508b29d3148e,
  0x50520afd628adc5d5f7b8fd4eabc575417bc742e45ca3c29b3f177baa56e5753f6bc8c4290720aa79e8c7a9d0521d0794842c154556535485193d494c8e8e252,
  0xb7a9e731172de7a2a5fb4332e3da0e41cf724246d07a59473dede4d6090129456d01889724354a086528c38d2e4299074b2149ac10b213
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000002000000220800400000000000000000000000000, 0x2080080017ff000000000000000000000000000) :=
  (br 163
   (chk 9 5 3 3 6 18 (p512 [
  0xae5cd7dbd6325296a1d6657d6f10eb35587b252cf34c62a5280894a4caeb32aefe1ee8f21d1311e33969516524a66ab3d38a298223cc12ce1aa4ca455caed73f,
  0x33452d48e98e445525aa03694b56610d5890d8c9a31da6863b5cb91627ba034991822d6e4f31c96a1a5aae486abab4c4d83390d394a26b78932c469dbd36b185,
  0xaaab3a7ab58ea536912b66acf4d80d141facf21a8c952a2886b05fab7059a1d1e183053f56f6994a5b4b11d8896a809358ca965145cac6fd406d29696b226c72,
  0x5a59e1ee9ea94b92d3136282449d8989d2e566919552753d16e64922a952c449ebf6525a5232c245a6a4e9617eb3e32a691d465352d688a52b30b32d6b734c95,
  0x2cd80a1a9ad34439ee24cf716ec5528a9598cf6086291311223297e852b44a7bdd55416862b2608a59e8b72a58a2949b4e9677bc4646a6cb42de4627b234d52d,
  0x14a63b6918e45936559114a566ba9692d4a49ae5c99b6125266a3afd5b8669fa7b20a8698eba8835a99a474137e8b7c451d229293f51d5eadf4f23026cb32ded,
  0x1fa63a6eaaadc80cac63a568ea92477224a52baab3c8eacc55482ab32b88a02284ad19a699ef0
   ]) (by decide +kernel))
   (br 158
    (chk 7 4 2 1 4 13 (p512 [
  0x1608a7982296471124741689298ccb48c95d10d6bbf4b3a276994a6a88d2c7bad22c71d46425c59ec6918eda4669a6b3808cf69c88a0b674dd522a5373de4745,
  0x53dc26dae43569aaca54121a7e8fd4accf19e292b791ad4d388ac42952b4be228989194b4491ac69ba4a4956a4ec04cd0c5918851aeb3b3cb521a2a49b6bca54,
  0x554b
    ]) (by decide +kernel))
    (br 183
     (chk 8 3 2 2 5 18 (p512 [
  0xea86b0da46b9ef3f94867ca58219ec9a7e33ca556ac711474fd6891d2533f2ccc1536832d066d349bd3e022e6522030da08f74a65a33d679f8f74653f4de8b23,
  0xd147ba0a1ef0135c6795a64ade52a6d2c6bac6548ab80a0a4342a526d72ac549fa59cd7678f755a96533f28a828c152e533718f152a5b497259d4f9fa3215a7,
  0x4443369a59c04a9a8633c80b062282c942d2b76b8ab648b4d9dfb292922e3693f505948b1bdc9d2a4c9928089525eeb1a82b7669695a9a71d1a7298
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 22 (p512 [
  0xd44d9e5f92315a699827b880a1b6b5fcad52ca4a2e5c4e652494cd808a4ca5654bcbece1fa4e96a83087232599490ab293a66a4caf87b23d0e274cd49a6daf3f,
  0x554af2e15e6eb7202bfc98fd59501304aae4c549fa4e602b28b725d25474fd3048ec06d36717280cdd662031d44e9b2f11e97852c352e898a4a9f1125288a94c,
  0x5f5633952d9e34c5254f88a031d054a9622609fa47603674dc5ad538e91d18252a0a809fb29b3a6eb7b495f2226091121b394b59ef723a9491d4ae729686359f,
  0x88a461068f639564b5a652d23808639823454aa5da58516e59a970d2cf2394cdc52dee45a722d5012fd3e445293f565292bca26406c34521a3dc5c9548942901,
  0xa1ef835a9014a53a436cab709531c67c36527bcb494a023dd1d35d6e2c6ff3991d9c4744e87b91b5d354ac6bce6021ec64ce4c18cf2d29b6b50c64cadeea5d3c,
  0x8d0c4b496ad4c1888933dcc127296c465211192a52b75fd4950e037923a4b8bf90e7b126b794844d2d88addef83b48162a2c05397bc769a252c72cc4150d6099,
  0xa494a7280911cf8cfa1d744156f4b0cf4062345928aea8b294047ea02b38e867b1c96b046799c9694a6b9827b9263de0a80adc8e8f789a33a716efd0a531cc18,
  0x1d5958eb30b73398e33cf75ca3a2cac70b76bd251ee92f7ae94918e7b973293f47b9fb65a2c8ca096dba86b8d79cb1cfdae8b733d01436963f5012027eace8a4,
  0x94adc66b1c3ddae82867b5cb9948cf959110d767ca69618f292bb699cb049290d2b2fd276523f6ca4947bc469624d650b4bde228c9fa2ad8ecfa2a9433e52d39,
  0x139092b5cb94762286bdc6b87b8cf01345398ea3295aca1faa2a96a9
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000002000000200800400000000000000000000000000, 0x2080080217ff000000000000000000000000000) :=
  (br 160
   (br 128
    (chk 9 5 3 3 6 17 (p512 [
  0x4967284c1adf694fc83d557e6988925d671d11931b1d49ade4951d23a89599a6f30ad88cbd6b452ce55cf7265a65b894a47672bef753d5e7a9232bc933ddaf39,
  0x564187eb57bb4c8e92b25d725fa4a4a5190bf20c47add171d6685fa2d293cc94a569ba0e324a145bf42b2ab5b83330749a2d7e915785fca4fd688ad57519192b,
  0x285fa27ad7aedb407b498ff3f52d928357845bf5695bacc8d88ea470d4594fb488eac54b1238da325988e9fc9345b34a6a46bd7e81de473726e875a89b535232,
  0x48c91a9b5d5a4fa55e4a2970725d6f55c9ea0e2962224c9f46e3b6913d475235b636b1d7491a3a2af25594fd586d235c87aecfd6a4f4cd1375ad7464bf49e99a,
  0xa8e92fa6a4c0fa5728436225576f7eadc4756a6691d3cd294b93d23acda683ea4a8db342de3ab515e5ac667e2c73f53cf391b5c57d3748dfab48d7b69064bd4d,
  0xb9f8f359e475d1e622d1b9fa9a2d523b494acd24644a5e5e5678ea7a476ae0799ec8c2267e91c76ba11f1d1ec1456b23535692959a48d370762d51e8b2ac5a99,
  0xa50f75093fb38a54fa4679c75654f43cd2
    ]) (by decide +kernel))
    (chk 9 4 3 2 7 21 (p512 [
  0xecdc912b45bc745f9a6f326e5bca49ea4a7a93d8e992f7918d72be5fadca51ae8b5ac1531d2b56e5a5aeb102931d88a1ab734ece05bd9e231d4d9aea7bde7f6f,
  0x49193f5052427eb469a474f53f5115286364a9bc44b199235e0ac10a7c1543909ea68d35ee2c279d754b1e70524224e0ab3514f528a9e8a5414fd90a3769948a,
  0xa2d6f0d19a22c998c92b324c1c3562fd30624e32192f7465a6f51678c94959cf72bb1d25ad7869eaa59f835c7f4e583b3a6e5719af791ca430642a5a0a3d4d1b,
  0x2bf2d4360e1279d46d6d5851d093aba8a3253245a57077e92b5243dce259adcabc647f1522aec5b07675856d499ee1aecd34c839aeabac4f7b58f716c7155c25,
  0xe9fbd646f716e4e4d71927992f9cac61a8c88b24305464f524254a7218e93829eab1598931264ad3d5caaf1d257210f27ba5a4ad3744c89b25a657d5766bd6d2,
  0x714a4e64a60e26416563263ab712d4756e95afc0fa3da6e2282a561835ae1a50e35655b97eab10ed79f89f24a8e91d35e7a1ecd72df0767125c19073f11d486c,
  0xf6d251496a8b1d0d196b250d3d60e60c69bd58d27b210b13058d909a305a688393752a4c88ac63d656d314d828f595916334f564adcb4a9b399788ec4486a3a9,
  0xea7eb445a9ae9ea4a484d74ae0a2c6a49128ec94d125a90a3b0512d4e63af508992a929b890983432d74f55e0b8d11d5c4d7b38d79b9673062695e0c96d9482c,
  0x608a7c6e4660cb5a6c845ba86b592bae8b396e5aaeaa5a9f2116f5d91a0f112bb0524666bd45a8d3388f341d718c92b88bf4b495d889
    ]) (by decide +kernel))
   )
   (br 156
    (br 145
     (chk 7 5 2 2 4 11 (p512 [
  0xf6b949574cbd8cd17bcfc496021fa8319cb706b5c8b55ba2d9e11ac147465d25bc921b2d25ef672228087ea9a5341bd3d9da216b79534f53dd05312bdd769347,
  0x1fe6b880ac4d32cc3645b3cacb1eaea8a604929a3795943d48b68e5e92f724a58c2d566c
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 15 (p512 [
  0x34647b9678cb465a46496a32c123a969624659e60da4534f6182638fa7b5991d4659eab18244d8a7b88cc84c12263b98e9aa5ac53ddea314897e9e680b4e9f47,
  0x1d2bf2964a66ba434ae8fd4359e2169b46486b3d63210d3678c9a689fac4cfae94db5c7417b199aa8a86a23015a859dfaa2c64c916b19f678cc7529688b49eb4,
  0x198e8f716186ca4b3ac233c7482d0d19649435248e84a6c2b7558c157c9d3def2bac14b4905a4a02afb4c4d95e2bd66226c16392120a7ec4da6414fd242b0a87,
  0x8da2253469c844866a42d5e88b5cb716953643678c9212ced35544fc976b95e88a16abd2d2f5ac047e9e65254d50e0a434d394858a03218c9136455f27f292c3,
  0x64ae0b6b10d3065290c945349762889bd50d648429275d5ca2c2e58a4150d3251657d693e90d44c33ed32124282b06f34f23a89c45a6f724a3d4af2d24cca642,
  0x24fd253056e26d8e2cb21a698f27c60b1cb71225491d4367e6098f5f2268da9e97d2d9231c67ace89a7e95b444459e9fd3c64d3525968afaaeb3c85130dc89a5,
  0x3292b4d9e226445936968896abe4cd756d07f828b0c35927ac9485cac92b467e48492a7ea1c2c49696aa84cd7482c972633e7f0d21711226d160ca4c793e9f98,
  0x5552eae1730d414968997ad747ab465e156c133d4b9289b2378b5ed4b32e68b3233e7f57a7c2caca2285a862971350d551134ccbc446baa190592da56621a3f5,
  0x12f4842ccc590a6b6b57434d5d4ca4a68956f516ab2aa6a5850d6a63c15
     ]) (by decide +kernel))
    )
    (br 128
     (br 105
      (chk 9 5 3 3 6 16 (p512 [
  0xf95a8b339e68d849a5caf2ae79a2c765596f3cc9323a60a7f5725c90d1cf74d89325d373dc919e648cf33ede419e42c59587ec652b0f3242bf3deaea3c75074f,
  0xb6b2565993a41ad48ed352590a64b3a427b98215ef33e96b46c5895e20cb64dbcd6a2cf6b1ec86c9495bccb3a565ac45164fc678c194a9b2146d3287048cb15,
  0x8924cc155e6e2e5e64ac2c55e66c6411de7210f74f51f1da3ad495a368e8f72c4fd29a2ce6e4dc6eba1ed1b0c17ea36a12467d55c41d9c94a3ab32327b9473df,
  0x2cd2324719162649671d458c5244cf3349e8937b86d59c9d4de3288a2e8a1ef23236f56096790c9424c9f8e892e2c5263a476d620c9b45a3dee8d89f09f8dc8c,
  0xcac7aa0c91acc4fa6c33d235897e598b326d3d5cc3457e920cfb4d5d479596bcb85c966c5b36ab1d18b4ad724dc444189f5e9922855e4dd664dd235a5193e8ad,
  0x1233cc7a8bf5c8d24e
      ]) (by decide +kernel))
      (br 145
       (chk 9 5 2 2 5 16 (p512 [
  0xdc3ba7ab127536434ad55c856eb51ae67d110ee41d9e6ba8f6928eb396927daf21608d719e5f8d751ed2f341d6a41c977e89f2d25aa6c2e516cf13645afd9b4f,
  0x32bd5997f4dd7b13d0deb36f0b7cf51daed1c889592264a9ebdcae9eeab1624753d1fb0d089aeb342228ed768e794d866d1d5a5f9254f51b7ba2cb3a1a568973,
  0xe6292b0aca9ac847ba6e4dedea3d742364ea64c9ae8bf20e9bc64c9b4c953e5751b41ca3a0ed12b55641c928d746d67ae9794b86bc955d25c476d182495122fd,
  0x8e91d1e62247d204b1b49b49b85b598f741d16434fa7f13e19ebf27d16911223f8911b47f3ea6e4acd2ce8da8e8399a32ed75bc41d7e1ac7f4b8d757a0c41a2d,
  0x69fa8326e42b7182d7688ab2325f957690bfb4a464aaf122888f518a60a647997e55b46427ea740ce7b33d675997e5bc8d434bf5b9ee33cb3a56f70f764adeb7,
  0x71ee6bc6eba9928e46d615c87d18cb94a450b5d322dc5ba369eaac7b9af4d26da321060c84914a96259dee1ed665f886a445986b213f53241c12eb1136957e8a,
  0x3f53d4d4f5122459191e53f166d70daa5b4c94929194a5721ad366b8bf3dc914f54ad10d
       ]) (by decide +kernel))
       (br 165
        (chk 8 4 3 2 4 16 (p512 [
  0x197aabace5eb520e8d9e685892a3c27eb516b214d506f36b925574d751c2f64a90bcc2f64a8dc456627ab59a32108b3d97ab31ee23cd1b3a6f6931a48cfe52af,
  0xf5452ce3253d6707958cdb6926440992ac8b36b8b352a7ef32d3119285cc666a09760a0cb31064b97e3f567692361b549b4c2e424852512e6092583a7eabafcc,
  0x9e9195ca16990876492f7ac9582b30d153e3226592068da53659c645992ec98589fb25195a6522cc5ee329e8871ed364fc944dd3d9a26deed71e659a1a8894f3,
  0x92e12e62a95a3216099a59cf7088a5f5759d827bda497d347bcfc88c1d16bf1925f8bd22d191f4839795a66e8c93f94a849f99e9eac443a0eafb264a2fcf52e4,
  0x494fd2f250c84cd1a21a3293d5250b92ada36926ea6
        ]) (by decide +kernel))
        (br 170
         (chk 8 3 2 2 5 11 (p512 [
  0x1232b4c954f66cfc166bf8ea523242856652afc64ade4a41c92c64c923b3f09d92acc4a5a245afd5e12eb34fccf2ac236792e5255fa44bedb48ca6e64d5d6b45,
  0x7b695ad5c6696a65d4713d94e158246c4759ac910b6692e44582bfb484951d336d35716a60a4b6767d7497a3218d5aaca48c9488d3ed224a4756a57afeba3257,
  0x9bbf52f1259ba0e4dcb75f8b53f67a53e5f6927a9788b1a38351ed226e5fac3691827ed3d9a4948ca3697bf42dd928c97e466
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 16 (p512 [
  0xb6b8972433723a56535476336d0b946582648b09ae8cadb253f4929365fd644866eb5cf6d2465259f9354f43263b2583d5c55e4a9a9fa11f252bb359baf566b5,
  0x7f1197991e3a93ac14fa7e327574fd1b678472d33715e835ba2c9ea4aafa329084ca931b217214972615d8887f52c95492325754f85cf48cc76d24d51d3ce7e9,
  0xb3a565096188ab255d6d9e8a521c56656af58d14a4a7aa295746e16cd1a23f54a4d95e4f4bf25c9d2b617218c93f3050720ecd27e4ba331d64835a7caf119798,
  0x66e1269f43507252f44dd839093a7ea6566af24a9a925575353054213d90a2369b39218696f0af4bd82839e43454a895b852ac28ec956511d47cf48e99efd11d,
  0xd42106cd3ce7e2572912f1d242d12432522285a4a3f4871e492a3690e8d5650cdc8e98292a43195b87b9952b2ce5ec64a28134897a33a0f375f87b4dc4849d30,
  0x24515066497e8b8e8bf90c664a4845897a4fcdc869423053f45afc9fa16cfa7b344f89f9b8aec752949492a4337b4a9a2233712e79c863220c9ba328b19a60a6,
  0x54d9b849d5c8daaf452d260c84908fe4f89b6b8438feb322c9f6496e29af30b74da2d7f370b65f8588d6792b56615c6b4d93f2748b4987326c931068b858b73,
  0x5e617211ae4946ba7b574fed21af4d90d3e3226e7a8bf57d472ae9e8b15d5997e17ea590a642c4aebd6ae9094b2564b041dd0da4a869589327e3a5a45996e5fb,
  0x13748412e92a2d563d4909a29b172ab15d5ca428b5f9664851b4954f6b89d172d12562959e26f5714b294fd1192da419e5fa95a259af2344a3ace50a94b9
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 144
      (br 166
       (chk 8 3 2 2 4 13 (p512 [
  0xa9ed70faff18e1a2a7d1d5f0b82b1431cd325e9748cc12d6a18834ad6e22d4f6b8d75950e4954f59537691828d82bdc7f975a7a962d491d3c3e923c0b45fb3d,
  0x8f4f85c14c1a96ac94a8c92314a82d756b2bb4ba39810c12c54ac0b3c64a4629f232ad4b42d4b47b2c34a4a1aa2869d85854b54b0b791c368e858d16047d1166,
  0x59d4313a344d7b3a8635cd1b2b3c306d6aea92a18599ecd315eaba78b3aae60c94b2962d10c1929a2b52
       ]) (by decide +kernel))
       (br 145
        (chk 8 4 3 2 7 16 (p512 [
  0x49ea15eb77bac5364f4578cf45b149e93d33cc74aebab17eb440c13d53279345113f4f63f5111667a9fa69d64d76291b35c6ba22b13f67a51d113f46bc6d9f4f,
  0x4786ac49d26ea4a1b1b026e434dd1d6256942b75ad745fa0a3d8cf18a15ec559e228dadc1d9ecf3458b39613d58ab746d562365bbdc9e84f4594a56e8dc455e5,
  0xb726e7bc6c579a6fd629493d51b0fd6985f9164fbcd1b60b3c7aa74639a65989d8db147a9494f4f5ba879d1c9f23a94c34f5b093d4adfa62da38dac532434137,
  0x13752d475651b27b11414415114d88b67888a85eeb72ceaf895b4cab2ccafa39473d5499e9a33cc5bd9d9e27b113d5ee4f5292953a2ccb79ee869ea
        ]) (by decide +kernel))
        (br 75
         (chk 8 3 2 2 5 15 (p512 [
  0x4a0b5d10d52d3e165e4b2963054f455b04a1a9e97ad2cf7bad485ad26295e69b0a2c51d08b3cc2e9e24d831fa82a868689360cfdaeca482a330b4c94f0dd6ab3,
  0x32a96787ad94ab4a45b956c512d4659e94a75821624da7a445052c49b54da4c17bb44a4ace52d0d21a96a9f935a433e1a68a86b19e96921b2f27a8ca1b67296b,
  0x357b94f85850962d331ca94345498e85c659e33d1917262cf44bcd73fd9e7bbd47ba17051564b59e589ef0d60a644b52b2a4c782a6e7a92bc18af9e919252b2a,
  0xa0ac52ceaba0b0b60961292f760c95a1acf2cec1b043c97258cf5a63fc6b95a8ecf482a225f91d35d9ef717e67a330ba7a2c548c57e9433f4f5948f52a47aac5,
  0xf74f45a5ee9eb044f49ed9cff4dd5e25acf30667ac494
         ]) (by decide +kernel))
         (chk 9 4 3 2 5 18 (p512 [
  0xbc34f518e5a9eb6910630a265a87b4b61a4a52f7ab4d9e35cc934c494fa5cad4d118569a5227d2f27ab2a53859bc344dbd5822c4ab34c8d27469956b53460af7,
  0xbfaea4b938692f0f34f306b55749689b464f294da44699a2af262bcb9628992d5624eb060b0b29eac86bc96ba494d156a3a5ac969af1d4d5ea16a9329eab16a6,
  0x609693149d52877434a12fd9e99ae8a1ac22a7272d61456d1496952f54746bc15a329135ae80f6836897f434ae5a8e860d1d2f35f26c292f53c62b051933c968,
  0xc50b1af992868d3292fd436965a60a20b6519f0d6093d4dd850958694735d8a4453ac1292609621cc9d88858b061aa512d86ad252d697eb3c8289dc2886ac49d,
  0x6990d3679824156631d5613ed32ad0d324b31ae9b967111666bc15163d4c1275053ed3c7a882aad824459ed1a382c4a94ca4a86b4c46a5ac2973111eaabc767a,
  0x992a3cc34cff5c96299345ea8eda4a3967345e62d6f36161a9ac667acf1a22c695b4e5e2cc44da64ec75351fa63a0a4e8ff2ad35608f5624c90fd69a0b494d6d,
  0xa4698d3599065b92b5fa2c5fb448cad48c98e6986bd25677e9192fc8ce161af316752da65aa5ab4cbeca43435d7235cb77f9e72d0d3a5afa5fa1b85172419566,
  0xea445191eb69598b52645a953114d5833d2924b61a52495a9369256b4cb54bae84aec2b3a92d31454d5e719b58ab2d4b4ad67eb4cb4c669e6648ebd54b465a22,
  0x8cbd511143414f5a7aba0995d60a7aab34f576d2b30f54d92a2cc699567da78ff20a559ad3203cd75370d5ab04d11
         ]) (by decide +kernel))
        )
       )
      )
      (br 148
       (br 181
        (chk 8 5 3 2 5 17 (p512 [
  0x169664aab0d41cfd1fa335615893b191a664c6d32293111934b554224f788da48ce064ac10c946464aa68a5753d6089f97e63d14899eec1828c931cf7275ead1,
  0xea6452456c954b5a55588a3a52d055a51d2beaf27ab8a65fa24a82ae2b0cfd552aa89da59b5d0b988b4e8d8d786862c351b4469641561b4aaa5ec0c7b0aea5fe,
  0x17130ab4b25551a6f506b9631941ed223b3f82a1acd1679f893416d2c09194148c9a6934d469a0a910c5a4ad2a17
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 17 (p512 [
  0xbc1582d12228ea465592e3cd1d598575b91d434b3c8d9e256d34dd2647571604a5244529ae8db058a59d5f091afa4c49ac55e4351b52455d5f8de051d5c532fd,
  0x795baa45558e9fa0b1d1164e95952d6725d5248e0a9fa3aaf19e429934fd3b19969132bc9b35c4d9af2d4f4b49576b8ea8b2ba2e512116af35cf36289120d757,
  0xa4d6e67aa44f49d2148b88abe8a2fcf53464dd134891b2ad1183a0a91b1c44d3706c971e707638cf35c679556be5622828d7116f541445a1c5d12e83a46828bb,
  0xd712242de0a2cd92d75564ac125e8596e4b59e2bf4959ca5a5b619f9614f463b3e46cd869935549fc15454b63b5d0529ea2fc89c45ee9d41483a464744767e83,
  0x6254a128f13122b96090b6b860adc931cd0b3dd5e8b889235ecc7162aba5e3cd4a3cd72488d70e457c8d13326c2b88d727b5f66d552c33f17e318d3b8a451666,
  0x525ac0899335829d25ac513d57892d859aa2ac6462642668e6ba245ba8eaaace26246af34cd18fa9d13a4a9231cd0b3dc7baacb33e912c114a44c9d21489cb5a,
  0x5745aa5922cd0b2be3ce3648d5f9f9eeb127e69dc5eb4507bdb53f25e8595632555a5a7f05b4b0441d4b122abcfd630d08b15f5932582a28c15559a1827b2dd2,
  0x3dcd319258d2c8ccfcb0c143ce96abe04c697a31cb6a755a5b4bd23269ab5525889fa74569
        ]) (by decide +kernel))
       )
       (br 133
        (chk 8 4 2 1 4 15 (p512 [
  0x2a229e8abc151b5a9372fcb566da69f190898e8a5c660a24b1924b1112fa5dd582535252aa97a568ec445a622c1ae8aacbcf72df672ce97a975d2cef54168b49,
  0x4aa92ae2a489514b12965f962b5b48c9c2c44b0aaf050f2415654d8b55a51616f5795992c1928bab0433e5a58da5853468ecfc60c15a229a66d5d6713f9592b9,
  0x22cab68947958c95fda65ac2b0468955244b7abe4aa7d2c4b6ba2c68ed56573f16232622a6a0a5a5055093d4b4a125b0d41486d35821f45089acd1664489a479,
  0x4bc20da295cb42b2a9b452b96cdc20d6a48afc4998a97167274a9143b3aae5acf0c2d9d5731caf92a9e5a420ed33715abf3256ab324a25f5d2de97d649bd1c
        ]) (by decide +kernel))
        (br 163
         (chk 8 4 3 2 4 17 (p512 [
  0x23f443579919a6b516b4f1fa35ca13350d3f56aa7c656262864a0aa6ac4a491367962fd16259d131928cac464b162282d1462cb5a2123aead669ad54f4b5ef1d,
  0xa869fab515e5a98e678f3246288f67ec169a294c8c8e7ad153d63190cf19e4f96ea7c8c1a6b59eb04fd88a6e2575d3f42c6d7194367f4911689a7a43488d3e3,
  0x9e5a54341dee2d45a5a331d2367cb52b25b35aed3c4f54b3365aaba8a4452b4fd453fed64f4fd13d2754a5c9e72d4ada2304d1182d35bcaba793528a48cc15ae,
  0x5a4224b99ed756a2ac05cad5b9af3d18f3768c8d6b44c25ab555e7a9a8b0ad5a627a31ef32d628d1060de4d7919a65a66b5d4fd632b0a1b1da222c91ad463aad,
  0x5cab2a594baead4a18ab9eb441a379838a541ed29fbdc6387f31ef2c51679e82e67a7bcb4b1
         ]) (by decide +kernel))
         (chk 9 3 2 2 5 17 (p512 [
  0x7496a0ad72fd374f1a64fd6996a3616ea52bcb94f89d2e52d08e2e4af91a5ab524aa917f4f8e8930fc9f22641b4c9f98d91add92112c93153f16acf6ba2e22f7,
  0x445f8bd50982182b49e4a52e44f4754f8b956dc417323aea5b1d5a8b14fd236888f55d1b11b43a7e91aaeb51a248d827d6ba6c96937b8925575ae474c91f5564,
  0x2d9132d6b955864cb4475425c9ad2652d072a523304d39e8bf5ac6797e649ac5ba18ad2fc56a5e47b4cab41ad44fda396a924b6360372d6b85aadccf2949d56b,
  0xea7a8b111af05919058ed245aa227e8abacf454b4798f391952fd67c65a33d12b1ea45c96469784e92696a3aa12a45794ac1152d711d2bd42609ae7d048c74b9,
  0x44b5824b6225995a5497119191bf448dfa35d8311a7911b594552cb13064acf8c95761435cab96aaec2b3cb11fa59cd7678d7274a93f5632320a889116786bab,
  0x4c9425d6a4f8b522d7e4a9aec1678829a660cb4b1628c117e6ba2c6bc94ae9fab110768e5aa58b5574fd91b3e9e2ae8da3ab5166b395ab5d150528a60da49bbf,
  0x5237e92d5c56b8692d68c642970792aba153054dc82e15076088f574c10d757ebab53f64655c69a5a83a964b52352cd2474d75894b54ad4a28d324696a96b55,
  0xc729775585822
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_7 : ClosedState 218 (0x200000000000000a000000000800400000000000000000000000000, 0x2080082017ff000000000000000000000000000) :=
  (br 141
   (chk 9 5 2 2 5 19 (p512 [
  0x223f567a35596b498f98cb1c59a9d0e13626caf44d56c7d3886a32c735c24cd3639ae14ac735d56b5679210a74956689d2c47166971fa44cb388a1653aad6f1f,
  0x9639d3d5d3cd8216f391eba33cd4b2a6aba975d66c2c1a68cad693639ae0f9a092669a32c7085c34fd3e58ea7558c9079d246d2652eb32ac8990b1929759864a,
  0xa9b5dfa574d78887f2dc5bc8c53a0eb3095485364296241cd7a5bf444523a5a3ad38086bca50d145399a65a96e6bc0463a5280aaef967aaca98f368a32a5864a,
  0xc1b3c3268267a9e2224ba596511d40653415756634e263ccff0b380ad453e53190acbce02629ff416b87ec051d0977eca4cdb0494aa56f6f05cd255d3151d4c4,
  0xd2516b90abaa296992c04b4aab3116a609a73905ce7279b4d8e5faaef9b2911292808cbc054e92b4c699e67ec8c24ab380c647ebe65215a5ccc5d5d6b5b602d3,
  0xd2caaeae24e99753eae91c04b5ad243a3311698fd0fdb9aaf9729e698d363a4de629c8ca02932dcf583ca4918cd5991d4beae48d571feb6a46d3296b3cb87ed3,
  0x450e1fe9babe0c638f5404bf43853d92fd2ae25dfacd498b5a9e304d731ee7494c5251ea7ec8c5668a5ad4f7e98e3249760c654e18a5754f43a9c55cc753d271,
  0x237e8aea5c92add07498933d50752c92b04af25e4e68292939cbc646bb2ea5c8c3fd1d48d9a9090eb553acc90a3a58a22a5a4656597111475267fa6cb3abb4c4,
  0x24257b5c931976ba0e09743ad5
   ]) (by decide +kernel))
   (br 125
    (chk 9 4 2 2 5 16 (p512 [
  0xf0bf2ae2291e4cb0a4b2f7b90d0ce5547ba38d33deb61ee6bd6e5f1125e919058994ad16292f2fe7ed1e3227263aa65fa8f114161619ed734cf742d2353e532d,
  0x1119abf35cf644d9f9391864aa53930469c942453114ac9699ae26252b4ea71142e5ef71f2ad8b2cbece4ae8e18f13595477e913050c955b4c622445a22261a8,
  0xa735cab24ca5a62ada6acf89833e27318580cf1189cc426d8f1f23eb1c972608f2fcd389cc5252b615da655c7f4eb588334d0b9590531c1225e9fb11678f68f1,
  0xe9a4e8b6cf4bc8cb284e57287272b333e5243513629194460220ca724c19a93b9a268b6b8a4a323ce023458a870d32ceb6b2846c350146652cfb3cbc419a631c,
  0xa731cab2e4971e6698d353ca46bb160a29c699e6c72ad632b0ee0a519a3d4e405294656633c9b22c47e32a0b345599e88a82a5163296388b16c4f11619a799c,
  0x6394e4995656cd367cc43b852c4498913296222965287638b30f6d320acd1e6a507b41b1d2e33d261ec97558b30a588a0ac725282b4d4f1f
    ]) (by decide +kernel))
    (br 133
     (chk 6 3 2 2 3 9 (p512 [
  0x933cc96c448cb0689905a5d3c2d50da98b58991d60d538295344e960f596c4d051cc8292d20ab52757e936895352e9ef7
     ]) (by decide +kernel))
     (br 121
      (chk 7 4 2 2 4 16 (p512 [
  0x296a4a97853d4163a8efd4849699b0c72c6cb2134e832f4961a4b56b8ea0f290b17a90e33e8e6b8cf35d0534d6a25d47b58cf6894725cd335cd11ae69d06431f,
  0x44cf24697c063afd1858296a959ea434992af2b8099e2e6774ac5791363c34f50b3b4cd782a5e95c044b61a7ca02cf92882a46c733d1d405a2a0c845acd148e4,
  0x7cb3d4713113156e0a64b149b2cc96b3e2618b3933e46506023
      ]) (by decide +kernel))
      (br 145
       (chk 8 4 2 2 6 15 (p512 [
  0x451f4750540462b5c2d4c188b3d1eab22244d1d2a5014e50555ade4a1428f9eab76888ea56b72724787ed31fa47c5ad24296c66bc962224a7ead53980aae82f7,
  0x2c44ebea73d94944c16b1d3d6931119d9e22cb9584c10b958622648a5948b980aad6e33c88a0256845a958e0774c97e1dcfa9b31cf6d317b4ea9a4051d4174e4,
  0x5bc044d857b14a74056e162b944d9ed11a65894aa58af94d05fa2dc3156e67bf44accf63d3d4190aac8f8fd3e6264463a528b56b869b4f693f462b1c8991355a,
  0x92a9e7fb4c94a2211163acc8698288a52d32ca94d3cd17e8c744cd3404d190b3c67a5230447d2b5cd84636227cd5451cb7256530d2c23d94e8e95e2728eb4e8e,
  0x8b5893a53add21063c34f53da22a092923caf23e41afb5d129d3b1d4f2322aa8ca2e02a7a3eb77e9feb30c1a398e51d16b092996880d9d2da0a42
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x85ee15e6d1ee8fabc04ab9ee48485336d67e858c4513252f7aed1c8994280a324766244deecf2b63dcaea399ebfc7c47a262268ec15111ef256291167cb5a72b,
  0xa3b15fa2a4c74b5ee8b5591122688d5cc72aea78f5a0c847ab16988ab8e892be55789bdcaf96b90ab2929560c72ea82a9ebafd8896b5045091ea78cca49096b4,
  0xc34c52736b506925a4f959486a0b1d92827349584ad53c4449a631d31a9cd0525cb85b26cb19932125ab5b3eb6f73fe5ed31fa2fdee638f7678b0bf4c7064962,
  0x2868b6c590ac43b8871dc59b34f62bc9b0cf26e4a7bb59195a567a7c05fe2aca711e4995c28e53bf94749c84cf14e415265559e555053dbf63e22262d6c4589c,
  0xf90a5b252ff4f678828fb210445527cc864aaed1c8c913223475be5a53ca3acb57908b39113d98a86acb21b5b3ca0a32595451313ba23251194c96a92b3c82a2,
  0x3a5a4d8f6f7478870b5889f2f71ef47055cf621d1f113e5ef2518e262f919252c7488a3b397bd047bd3c9cab6a3a423dd1ea755829e227ca3c3e6d2c9abe2cb7,
  0xfd196785bd2cbf296a0bf5661ecaf1fcc70afdc5397b8fda3a2c63d2c0b52a61af73f68296c74504fd3dbe556296cf3e51f66c84a3862abb47222f73d92d1255,
  0x2d0f647b2498939a0a6a96a9e929394c51f7cd2c838892c56a51cc94e9319c8c91929d16eb58e8bf31df214c88992b754a2d56f709cd04a97b941106b78f8b72,
  0x15d1733458f1f296adacca5a3a988af07a5491f64a5ac520eb168863a5a8ba0aac3463255b3c5a88b2d4bf96a822fdf20b52a68267c463a35c7b23c47573
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000002000000000800400000000000000000000000000, 0x82080082017ff000000000000000000000000000) :=
  (br 141
   (br 105
    (br 139
     (chk 8 3 2 2 4 15 (p512 [
  0x186891d754d15f6955453b2464a935314e8e95eaa9929d0fd5998290a64579328edb6024b50148d555a4aadf52f2ba96969576034f2021335d4b56a90e5e633d,
  0xafe27c234beab6427f24252d21c6a5d9e484334afb5d3d4e54d255ad69536df391856785394d5052362b2462a83557ea3a4b4af614a715d91982679492bd4b1,
  0x3e52d7f2fa56d5f0629f4b2c452d233f69eab9a4bfaae1f5369d90a9cb5aae52d212425fde4a5aa7973f87cc95372e5114759e296c9205114854f4531e5ad699,
  0x5feaa23abfafcadabe0c2c9255369632c5b5883ee359709bcbb1acf149aee0cae931c1d5cd25755726c3992e7f4ec842d6aa2ab5766b2e19b2552511a59693f7,
  0x13165eba5a9314759acf2ba3364ab4a227e8cda696f496834b2deab8b524b4bb48b8a8243b35fb9f24a52d6f50531ae94b
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0x790e3353a246a6d24c986927011218691d80a22cf2d22cd3a2762255e835524286a22c59e9015e46699e4b9213f49e5bf3ef3222485113f56a554c94ccbe3f37,
  0x79962cd0974b296ab5a8f34854b4b8b552c574c22b291d754b4bc8532352421863a2de5d3247f0c2939289b4756a1fc90a04c924d329d80815e46a6c3491c445,
  0xc10f93091d48d9a3258325306a5830d754b90982990af669822f4cd2c4ab2248e95eb3298ab2bc6695e9513ea595e55d3c2bd9b41162a5accfa10e5fd7467926,
  0xd2748a54d273114198a3b4d4d87aa7d66a70bfafb651d83f6ab3114e9d5b536242f91ff31658a6b04b5b4d3e03570f94864a60519485fa23a579732133485242,
  0xb119e898bf545242484cd3e8cb3bc943b94d7e9f232c6725e4299166485f217e7f9883732ceeb50c62d8bf2b57d555111d8679f4972d67999254c9f162669e76,
  0xa9b4998c8f93162963a64bf409b3d51d274cdc5966b6cc519325fa3e626a71eb25948f347490d34264a798a2694bd4b4a4298a6a9489d4c56d265e6fd18a64a3,
  0x3c53a3afd0c97e9f35f948372267f8faf51eafd06e5fd4f0d8f8fd0fe4d9271f11d3cdfb2912e3d4f921a67a6d26314cf79a9e5ec71254b555869217e97515aa,
  0x49c049187659a9249cf462c964993659ca5fa4a51d272ab89d3c79aaa98a72899313e467bf4f39494f555732aac1ae75d5167b2f0f37ca1a568f952cfdaf8873,
  0x4954566d57011553e5234c60252d6b504cd4c5fa33d23338fd557366459f3252392ca43e6531312121e7a16a9b2fc5a99e91d2d3d67ca5a3291c860223a7990e,
  0xfd0e64d8a599b792cc98a92409fb216785b438cf4452633f31
     ]) (by decide +kernel))
    )
    (br 99
     (chk 9 4 2 2 5 24 (p512 [
  0x708b3466e25d815a54b8ca435785919273254d52d0d1b9aae27296d3c5fd5e26f52628c92da7bf652f30cd459564d9217e95f33d1194892dcc459a34dcddef23,
  0x991ed6941d268f85b1ed4e41cf546556c97eca4465fa868fd3e65a464fd334b59b88ca5b0d3fd2e58d4b2fc608f2aaad4556e75d1ead1119344f6294cd2cd173,
  0x7ca0ed15743460e9996854ce483a73454b68225b0708b96a3b694c4988a725e9355e167ac459225ac2a62f516666be466a5a938c8a132c5063296acc58c743f8,
  0x34157e3e57d0b7bb2464945534d15063e67c66722850d1968b29c4c952678f721226c926eab9578894f0b8ea4c11341df288a4cc10cd59ab6aa8e8c13e47aa16,
  0x6c621c899f298c44439313e622f716eab94abf94e83a3f0b282a6a627c8aaa9d5785a272f64847df3131732b32525df2a6ad47ca5eb2a172d2ba968b129a2bdf,
  0xaa7575a89a94b730c530d2d572724e50252be5322ac889934b23eaba4b1953c2c97a5a9b8cd4dd458f99e4b56947eca4b4a0a0ef733d1f26ea0a5a42e6283c3,
  0xfe3f4f94bacd971f21a8c92d47d555fd195584662666be51114b8fce51d59b3c4dc7bb9aae1f296dfc325f337037579288148497ce4c912f7fc4492875b6c349,
  0x18dea7ecc456913a0a6e64836b247a94aadd197f53817cae43c4d22f955889097449eab9b2488cdc24b41bfabe9baae8657cc7abf532ac8c9113f512628ab06c,
  0x5b821a9baf94a7d1b49924ab10f6a70f62e70d44683190fe4393a53ad4bf8a15a9322b95a282b52b4992c4c54396e970d72b4b13150e5ba23375985398ab3344,
  0xb717988a0e7caac1996f4326c5398f8393929c874451d1f30764e9e4e49c96a96aacbf0a98ed5d37130ad3fcb62d74b29d92
     ]) (by decide +kernel))
     (br 85
      (br 143
       (chk 6 3 1 1 4 12 (p512 [
  0x6539137bb049b8f97b8649aefd42da23f452be50b4caa43ddf260abc525ae60ade3fa26579ee1ae68abafd14b7ecf539988b3126f7304cf29df22cd972de16b5,
  0x2653704cae5665b8e
       ]) (by decide +kernel))
       (br 156
        (chk 6 3 1 1 3 13 (p512 [
  0x1919f27a8a4a9ab780a7426ed2534f9a086b28517649493e646a92264c62e282c6ade30a16f74044c5257bc8c7ba032921a80c5d6e2034b1739744c98bdd9ec1,
  0x12316ea4a9f01434a4a9ef90cb6493
        ]) (by decide +kernel))
        (br 90
         (chk 8 3 2 2 4 16 (p512 [
  0xb9aea74ec842da5ec050b5996f15f45caf88a4301594f97e8532dcaf7ba1c33e464c5261fcaf33dfa60ac4ab8b499ed72b5ee3ddf2192a08d72dd0a54bde3b13,
  0x4acf24698c04d7a590724d49126f753bf4919ae32582b28c935d657e83f459a1a62cf35da23f47b9014c6c66bc8c42a4d435b8f71a2fd46456be449c0452a3a7,
  0x375042d95e6b20288a5b0d19e65cc5262c6b735c5e5253c85b98c79b4c05073e646f726a4289f35cd613b3741c83a6e798087ca4c9b8cba0cc4d77b8cb13e599,
  0x1012cc53d37808abd761a3444294acf184b33ccf498996afa9e27d5f4b63a8b96e7c9
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 19 (p512 [
  0x12228b95591a6c7ba2e91b5c68a86b2b2d3e5052d2ba7e8a7c865a9b8852c517648fd91889a14b188bde3a3249f474889f286c8458891a873d8b93268bf522a9,
  0x185287b64bdd070f752b5c475ee94ade263e5012430d20eb720efd49abcb9ab26096e262b385891c5c8b7b8f53044cbf652166cf31513252f748dae22f4b54cd,
  0xc122e45e022df015b8fe7bbf45094f83aaa6bca646304a696e8b996f71fa7f1a23dd3d96a4a3f65221a88bde3a4f9cea644427b6f80adc9ba2e5bdae3fbf50ba,
  0x5eef52522ddef1306b3dce64a52314cda89a9592c11417b901326f75f8fd2bf014756e474c9404c52deaf9ccafadcd70d688a7aaaa1a6288bc04e6123014356e,
  0xaf509ed5c9ac5ce648c9ec5cc219e62cf4874852eb944c45d259183ca2e735fbdd3e1fd212233d4a459c2c369fa214fe2dd2e1e61641cb7525119e85b8db114c,
  0x88cf06d2dd363f99e7391a6e33d2e246679b4bd18d0b010524febf25e024f43e57e3c9cd9e2234f57d57948cf58d5494c4d2220e8ba42732425f9570fe53ace7,
  0xb72cd2e1a27ebd53b219198153492ac71907f8ba6e5b9654f48ba154b1a2979093d7ec8c3c8d67b98c33e6f43528f91417bc4498c5ca1c2c39a470d2beb1a2e8,
  0x4a6bc8cb1917598399feaa166b93d66e4853714259ae6325a59f3f452d5d398532ccb74287badd374bbd45fa7a1e4fe1e52e4f5eeb91ee2bea7a6eba4a50aa58,
  0x10744ca4a9e6ba6253d31afb2445e227ccb42665a92a4c3090a3f5116591167cdc809624447ec05ea6795d5bd258e8b733d
         ]) (by decide +kernel))
        )
       )
      )
      (br 121
       (chk 9 4 2 2 5 16 (p512 [
  0xd12e2cc4c9371f42c858974d9fc80a2dae08629a5d9ec15a8b5344a09a27b2cc688a53d50a278a52c4f6599fc48b2e5a9014c6162d45ac2d413d5014bb357f37,
  0x33572baa7bf4668b333dfb1f1669883cd74d160c2d5219e8fc845ca42a28cf8fc0480a164052167be45749d5993668868c045b6933d6796234480a42b333e3ef,
  0xa126c8b1625c85d204f64db3c918b6b34f949264ad0874b90142d1692acc678b32652e649af2310b4bcb49291dab9254894155c91869017a88facdfaa1668a79,
  0xabe27a972c69a7cbf444d4f7c9aecd5ad5c59877918fe282b333c67cb4d11a2a0c8d2e2027e8992164ea94b14db5d92202971666794b2f1674b09d5999f21508,
  0x94f131b5a9f1929f0b1317e99a1417ec652f295489ea026babefd23a4861a35dfb4d0aaa5d6629f0144d9a7ebe55e0b34bbe4b2a7b4d090b3d012028c974b14b,
  0x861a7b3e47f0812b8ff505661acf6971dd7e2cd5f2fcb2a5285a5e5a2522fcb3988bfa7c050b14f3d64929264c910186a5c9e962aea9f4d2268089364a5b3166,
  0xa092d63e9a3f50b33ed2974ddcc5572f4b978a1324cd2bc50a5a64acc858ce5791e9e5654b2bc67b3646d714e598e64a5411f25ed8f7ea42994b8aac06be27c4,
  0x1a087acf501b996522cf5a58b534443941346dec7d34472fe4849e9a2fd8c821d830da0a5e3e19a9926c6d0672d84f197678c92d54e9711d163051f33c34632,
  0x4e452541af867a5e5f210735fa444f50b5990d3e59eb525e3fd2f9e9526292f9496f0ce4bc8ca7a5f4b6795efd27aa49
       ]) (by decide +kernel))
       (br 73
        (chk 8 4 3 2 5 15 (p512 [
  0x4cf8eace6ecd29e55453d2f314b54d5b8f929d4fab85adccb31666715708602989013264a3e4a92456a8b53e6e2fc536868b55d2f1a24351150d928ecddef0b,
  0x28e8975f93996bdd9654ccb196fd27a594f797a52136b380cc46590133d0a89be6ae15a459fa4fbe51d4f4242b58f93a67886c7ccf3e458e825ec065e24a5ac,
  0x26d422952ea90b1a73313d62283852c44fd8ea029d65bdc7b99e5b8ff2bc949f27f8a0cbc8580a5c9497e6483fd2d4a52e5fa2ca7cbadd664a44725ca697f972,
  0x13dae90a4dace02404c912ecb33c65adca78fad44e8bf429529c84ca151f1fa16a3f114bc8f8c94051f4b92f4350aa51f29b0c23f53142c748eac62c49129592,
  0xa125c9b2cc889366589929c9b9489929e3ec908f907949f2c94743250b0159abcb893726cb312ea79e911
        ]) (by decide +kernel))
        (br 133
         (chk 8 3 2 2 4 13 (p512 [
  0xfd6a7924a21d074e4b72fc6ba5cf31924a5a8c90f69c87cf235d173252e1ed7f2d22e5bd571b8abc04f916ec929f113c9a3cbcdc5b97e4954f8c9f296ca582b3,
  0x250a62b5a5919564af06d9297a5ac04a295a64be66e22ca714f4545c21eaab54b98f25c4bd0eae464534f9b9aaf4b22ebf25a8ca52979085bb24b50b764aae2,
  0x43b1a8f88e25d437b91929625ec6b72bc4b85b25d6e5799625c64bd4cf32ec6cd3dd36730cf21d6aa2901515172028cad57e23f7318f5be
         ]) (by decide +kernel))
         (br 137
          (chk 6 2 1 1 3 11 (p512 [
  0xa4a5e3e652af98ac133c5ba7a5f8f967b3435e971f23e47cabc46965fad45b97e182bf538f54bc87948bf678b719abf5046696e67c75397b8b73de3e9b
          ]) (by decide +kernel))
          (br 89
           (br 143
            (chk 7 3 2 1 5 12 (p512 [
  0x753b243fccf1fa3fd01439014fa5c0c944e5d2f4b6bad4a5b5e90af2a09213147f3f45aa4a4d5329f33df2335010ad4ba024f99eb52ba4b8b65498267a665f37,
  0x35cd396ea71ae484975386d4cb04265ae5bbf4112994b9525799a9292119d255b89752cb
            ]) (by decide +kernel))
            (chk 9 5 3 2 5 17 (p512 [
  0xea0e7d15750992568f27ac959a1924bdaeb7a1c24b01b7a2283add8220f0135c9c8c120283b356e43b2457891b3443abc7ea22d75083f59ab721d931925d4f29,
  0xc18890eb59ea9c10e54d5e9096ec99e8b1c8cbf22e4c95e7f88bdbd9729e47014e58267b14649ae6791d3253221d5e48ccbd048e99efd41c4f6de678abc04d77,
  0x7fa5e02404af29691bf4ab858d2499608fd304875794b48e8a4749aa9660abd11908952342c9ec8754b243249abfcc6971926089f2bc35275fa27cfd3061a274,
  0x72f5f2864846316a672bee6472b241cce5791941cd62431757dfa60c8c91a0e8b8b954d2f6492346892a2297b25236095e4bd2319e43a25075ad2ca596215cb1,
  0x68cc059e5fd971fc4c8ff48cbd8ba5c86a0232497cbade22e7f839234ccf5820f6b726e871166ba3a9733d52b11faa5a3235d175bc5bcf96695f412325e4c950,
  0xbbe6ca2f65a8b55cc04a99e8852a47f2744c93e8c89f19701444a5aa67a405712035db28b6cdd5f43ad5facf0f564937464bfc8ca9cc48ea928ca473db783da4,
  0x7e60a3291cf41ed5790b021ec877ee7c485378ba474bb7e5c2dede2248521c7b3386ba849b292285a32173eff1ed1624b4b24b194deae15d91a5f012a42d60e9,
  0x2126ef945c9ba2f23609570af5fe82b6aaf3d26eb5a839f16f597e89f0c9b9a6f1748e976f17a2da873fd6a3d85d458c94dc5d1edfa3fc8cd34b53f55726e7e9,
  0x15752d232af072d6abcdca4a3a908c948e7ab2bf4909418b8b95b9212d66e50eae233
            ]) (by decide +kernel))
           )
           (chk 8 4 2 2 5 13 (p512 [
  0x5d2f010c231ca59b2329e1a25ba9f119694d2a6820a55ba2e4731a6e3dc9a9928fa5c8899280c8c4fa47377e95717e96a6ef748c48e027b8fd94dbc9bc7d9b43,
  0x5ef72023e4bf7bb3433da75ac7ce75312e5b885579752eaa92aaaf0a964b167a26f212034119f5db29019484fa2e349ae464bf27d07458b9654f9579175bcb76,
  0x25cbf21c55c53c1ade8f9eecd33c3256efd15e7b8f75bd1f0af4b59a1f1fe96272af1dc8e25cb71014752e8cb3c21d2e7f097529ea2dd5221d1727b2d2fd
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
    (br 165
     (br 133
      (chk 7 3 2 2 5 12 (p512 [
  0xa2cd575798a29c6b99b2557479966af15e98d2459b160a15e3cd2f234c560e14b3b2697a9262cc454857ac6bb4d868f31eda215e9b16e4dc4c629f257ace22c7,
  0x2dc7b55c53acc45bcc598732dec6799b498a1a9929abcaba44c53cb545df286aceae5f90d5babc586ba26c96a04a52764
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 21 (p512 [
  0x2d4e7cb3c61582968c9b3a93298984b94a6085394ccd91c04b4a7a28f0d4f45861a9ed7541918c789ac411a26d9e1a30b0d89ca55e20a7f292a7274cf4065ef3,
  0x474e58ab791b1ca08598a7677e8f54f4cf51c5253182a1b79505a65e4b7ca4cf639471ae9729cb4a62c72d65aca77ea02cf7f866516438b560a0c5aa3292a641,
  0xac4c57f94e47d56d3a38a7c6488c7c5b9a664cb747e227cc4d9e4bccb3e45baaec98b7868cf7cc4e52196345627b14e28ecb86a272933cafa224c60a86889a63,
  0xa1a898585667fc050d9ed344668f2307f8e3014f5194369b1f69abc4b8e64648d2b566889113e5938984b936ff2ada62c4599f288c7cb596e2cd6262c4cc9898,
  0xd0d8985756153e0243562cb9182b94e315965f9370144c5e6027f94a89da42ad5732e2e94889a6a82d74ab9023c91754cf58af903eace53c047c93532603258b,
  0x2a227ac8d4e2229f2028290533e4a7b45c5285cc144fc5e9a4953725e62cb8f898b26cf8fd8b88d444ff64a723f54f1f4a65ed316a588b34a4ff3e63e4062e47,
  0xa52d6889014bbfd234599c1f24ce4cfda396b2d69ec648b7f9ed9e3d53d0ceaba1b2904b28592a38ee2654f4f57223280a7b6b55d7d7e877232a3ae60b1722e8,
  0xd7597235898351ca3a7a09a5093d7ed1d4a7fc5c1fd4765c8c13ea13f4ff27af5a3c4d8a51caba8e27462be53313948fd09b50bfc21d3e398fd3e44e566b9244,
  0x12f171eca387f51d3acb91901131809faff44452982c192e2cc972233d2ae2e7f44c888ab2fd67608a5a68b95a566172b33fe0a4f51398d1c4f531a392e51ca3,
  0x13b1f3f4559669ca022741ee02cb66c8c9e8c15aa9e4c49759e0a1d61a25c9f0b3338ee1d52550dac4f5473f98b1fd5c4bb2e2e
      ]) (by decide +kernel))
     )
     (br 105
      (br 139
       (chk 8 5 3 3 4 19 (p512 [
  0xda0c51d7933632b30b34fa6c586d282a625c5695e583bf9833f69e3f0b1b48f94c569a39eecb8087cabd1d0ee2d936830fdb4a8296a223f28e7ba627cb2e7b57,
  0xb8f765c7c7e8fd5c99798a4a0fda6d8c26d92525fa88a7c8cb3e3f2f0cf548e644d313e6f246525415312c2bc93689a32414fd5899c7c9facba3825d62a12bc2,
  0x52b2e62f7232828b612f019b9ee4647ea22136cd52603373ded61fccf233454c47fa3aa2d24514516f2b153b0697bfd8c29ec659816ac92e69aa49938cd8efe7,
  0x98a463f9015096b4393d40556a729e315312d2b0a02552c267bf9313145899ed65fd6bc6b3ca394f62c532928ec16d65253d4759627acb24a9edad4a51c51f02,
  0x1015fcb599615dbcb052353491a856729a9ecc5624e4a948c91ac58b472ba9e8a7d7561808a7d1d0162e0c
       ]) (by decide +kernel))
       (br 143
        (chk 8 5 2 2 5 14 (p512 [
  0x7b18a914a932adeeb52fe59de6949ee167853055b1ef11979313f4609fa59d1c6092e55bde0a294ada03638ca9c4beb64ad2fcf9114153712e799ee9bb06f741,
  0x4c5660331af85499b3118eb309ac182c94223934c42cccf054668e515114be6e3ccfd19697b1d3112606d8e3bc1456a1a9ec6492a029790d464776692554a233,
  0x58cc9d7cf70c73de9aaf8f34bd823d993bd88d3d4b959c15131e63259a3d5455662233e1a304f72fe65a027b8b386d8c4f901436c67be
        ]) (by decide +kernel))
        (br 151
         (chk 7 4 2 2 4 16 (p512 [
  0x9c369f39179ab87331c4c6f29318a98a7dee2bb5788cac9ba5a2d6b6f318e2c9661e6cf2cd5b8692b888f720a7ba1a9333c86bcd4e2f6c52cd33291fb19132ff,
  0xb8a925e2282ab4869ea7ea2221a5a9ea8b264fd6794926488aa53f1d12e4454a434a54c5260ad86a953ec915d3260aaf949b5a822bf5d56d6b5072eb989319eb,
  0x25c9333c5294e2d8a94da7c9
         ]) (by decide +kernel))
         (br 83
          (chk 7 5 3 3 5 14 (p512 [
  0x7c66632b28eb1b2e67a9e434c0d9cb0ded9310d9ed054fbfc8cae9054e4a95742d75d80c76ae2630508b8693d20b29296f2a0d9c6384f6ba54c36cea3d8e46f3,
  0x7261abaac3f4cd2a4f7406d28ca0a33cb4ac7112ae67c0519226828c133d52445054b91333d119cb14529f4ce3dd7f58ca60cd26e027ac74a7a02628a9a3c146,
  0x294b33d4599531118af90ae8733c7c8c11624ea
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 17 (p512 [
  0xc50a79f55d7c86d06d6284ad0a6ab31f4ea97b90d324a93d4609392a56262c44f907ea4a8cd1ca39933d58bfc2747ea63393083b93ea9282bea33393daaeaf13,
  0x3980d3c2c68e9e99e4067254ad4abd76632b16b9489f26c8e95a3146297e86ac4c27b1735251dafacf6b34eb4862dad4f48f273913651d4f26462a2cf63144f8,
  0xa5e3b010fda39ee52982b120b114f4fa19e91d749188755d5f31d2f054444ca4a49622a91eeab860bdd7257a2339628a3c15010ab2a4ab876d3ac60a07d66ac5,
  0x264ccb50ac6c67bad6ba26e60d3d5fd8ab2d8cf7a0a9f23139334abaf2b18cf55e9e4c96b1d8084ea4b5d504b52c6225cdee31c7c92e91a8e2f24dd5cf782864,
  0xd053fd0d23a8298a9b98b33ebf9358c4fa3ad5a8ef328e4f56262b2c32e8e799faaf94715b31cf7b39ff4957e0a991674dcce64c59d37b09fa59e73010c786a6,
  0x726f0d67967162fd3e458abe404cf41c345c9927cc46af3d302324f92e29eaa4c22c5113e8730c72c68ea925d32c518e5f67251d529b854a73474def67b9473d,
  0x45693580aca4056b4f142a386e5994b25272a289b92daeae5955b4b480d3caba03250f331eaea6ad61a1f2a4c953721aaed6e22cf1f24b9690a988acc975896,
  0x5d3118298ac630531ab8abcc4ee439662b44e96a58b34a6ac65154da3ce4335f2938c95b57c55d49aecdc9ba1e1a1270d0218fe7babd3d2f012ce53545a3aca4,
  0xb30a992c44fd0c1b394232d676323282d
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 99
       (chk 9 7 4 4 5 19 (p512 [
  0x34145f8ee30af353c3482b442b55668bde5214a48a2665d1c89a0b390ffad8cb2cd415bd8c8896e89bdd8a2ac26da22ad8a53e32fd0ad46445d8de65bc359f23,
  0x4d4e1a292a2685bcc44d0b929a2a7ab43452579a17390a53d4d179a575767c6443516345797996632cfd558d129d112dc5ba2255d76c62ba8888b5ba82ab7b8f,
  0xf91f3a349a1a2850d2744b9fad15063e55c60966495ea7ebfd2b14a59c7c57897499670b2b2aba9ea0c356221aa2a4a68c2d2b08b304ab494d185d5d6f1ea85c,
  0x295ee3de3e1f2ab0b647536f7898f744e562727a9f2ab1827cbdd6f948c95bde74121a4358133d6379a22444f395820cd75a9a243523638fcdc82ac6ab9a225c,
  0x585be489bf53233c4c80d306deab8a97b8f967c9442d1333cfd50cc42275b3dd5260c356a4acf30fd3cede629ef131e6629270b1ee4ad473261625d971168cb4,
  0xb18292a62ff2524ba172b79c1482a1a44e9e929311e6a7c34fd49592494c588898a16a12b4f57c8f74a485a52c118192a62a92c6326ba51cc9ada9f0d0b997f2,
  0xe65fbe494854a64d126e3e97658cb125b992e3da4c2392ec1acc49d5e162bcd71cc3e583126b755ec659c2c498971ed972b558989824b8974888717f47b7aaf0,
  0x3cc5ccbab06b988715b1f3d6c6b32fcb197f3115f8fa
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 17 (p512 [
  0x5cb6161160fadcbf0afae95d2bdaea08b9142649055bd82a7067a449729d3a12250e155e2bc60a029d4dc5c9ea263f6df412628baa48095a54ad56eab50e46f7,
  0x4d3e47cb4693578b70a69322c9b548f944d430436596e9316e6baa56a56c98a1a60ece97d75174b8935cc49a2699227171f22dd522268324d5f251736596eb55,
  0xad4af96a7254a6e2625c3cadcd1156495f260498adc970af5ba5e87b1a0c1ed5e6bd0c3c9a22dc974bf462a4d7097a6abe86496e693122528735698a3256e5a5,
  0x5924765ab79794d4058510ea4a5ca394af915225dea57839b2683438b8579ec1ee5aa0afccf09d324f6282f94c57e2e4c91fb315ba2c7c91d2d44f4aeba34442,
  0x450b3c589052b52667a7456a56b2a0221b634ad015294d8e90d04349ec44999e8513757c8715ec71f4b89590e3fa02504529f337b1a4c974dad463492cc60a2e,
  0xba5c53f06346c731828a91cc9b99229af9295564c56e2e4d72633757d262bcb939d8c82a6e1b8adcdcb757ec62e4e7430e6a1d063e3451123aa6a1aad22282ac,
  0xdc94a028c90b6090b3ce9b0544c8c917808cb9491945e7afd2169bc34196978c88cc2c65cad178092b44e523cccb22e8cc2e7af9abb3450c5a952f956cc18939,
  0x631974395d5c2fccba394e5881fe5b599827cc144ca4acb8f85364aaed1ca7858ff42d6e2766e35d5f4de568b85b96a53c053d14f4145e4610b56d172cec7194,
  0x62a0c59ab67c9a31f166f32826293a2ae024dd664053d274c50d162a824eaad6f2345c3166e6bcac314ab9e96218acb3cdfe2ac59b2d018b8d727a62c4d
       ]) (by decide +kernel))
      )
     )
    )
    (br 150
     (br 148
      (chk 8 3 1 1 3 15 (p512 [
  0xc90791a6491bedee0c991a0f0d4743262631e46d362d047d92e7a89ca8f6d5844dedaa909d2a616f5b4a0a19385a4d13839354e4a57c89ea726b8d782bee46d1,
  0x4cc73de96fb0c720a6058a8b89a6e4c87c9f682cbde644513434c5226999196911391ad28b2225864650c151d2230d2e2f97bd74aba0e899234bd072263260e7,
  0x4d112cec1a8669a1a5590789bdc34e3a919f219f1320e89bdd19436c23ccd3585829926e18e7e9f2a3a225fb3c93699714353d2de3f6d291ae5ee4dc4366e89b,
  0x31cf348c9b98e18f613f6461fcc589b
      ]) (by decide +kernel))
      (br 133
       (chk 8 4 2 2 6 14 (p512 [
  0xaa0ec1cc48bbe556c908bad8b4a8e97bed42495317c8b4cc57254c7ca631744d9266c889eb7352c44e227ab2489beda23ecadaba63c45252baadd1c7cd5e8739,
  0xae8355be431d5262849b1cc5689f216b115c87dc454d8ea562cb6f56e8f310fe5a8d145cb5989f250c9907b51d5355e22d10a64c56e5798eb54993d5756922e5,
  0x448392e67862b1b691575b6b95956d69a38fb8eaa4245f623b1324d6ab90bdb2c528639375988a5693b98732ae68e4a934ae8657517a9917116a2a9aa9a4c579,
  0xaf24ac9ab6fb1076399e5fa2cacad2b515e31caf6b87956b
       ]) (by decide +kernel))
       (br 140
        (chk 7 3 1 1 4 15 (p512 [
  0xdc36ca928fb2fc4191e92a6e958cd496aef9474f329e36bd47dbf68e64d572aebf3362e1329f14a83222ad172265524be347f9f651cadc991398d2c7cbce7ad3,
  0x3ccfb25e7dd94b78f3346caa394b7db1c31e264aeae3fc979f689bf47
        ]) (by decide +kernel))
        (br 158
         (chk 8 4 2 1 4 16 (p512 [
  0x52b4b93e445e632b0ad12656a94fb8891148e63471975595a9595d3e4b4c5d374ad4a7a99345e462b48baae26c97bb4c5c5318ba2628e95a46f92267cb25eecd,
  0x7246898a51f689d6c51e2e89c8cbf88ad24455744c89d754f51c86997b0c5e6217291a567d86292241bfd2b43a5f11172978bf4bdf24450d98c5cc9a6313678b,
  0x4aea71741c6b95d45a9e92852adccf16eabcc62f130ad4c68e2fd924adf244492d1d5f44daf23558cb2266bb14ac88354888a0a65ad4b78aeb7988b7a0b45f6f,
  0x98b2cc13ec20e22cf166b191734682af1319584955ef956c2c2a5b24cf8ba575325f43256a1cc596918b4815e8539a96c9
         ]) (by decide +kernel))
         (br 163
          (chk 7 3 2 1 3 13 (p512 [
  0x70fb5faba928fb2fd8aff02b536f7414af92c8c5757e82cae225bd9355cabc44fd2623e54a7ebdc91a6aaa9259ca62c58b8f706d446563162f311318bce63ad3,
  0x4555c96463ed26172adc8ccba18734ad43306a194348edea5becaba567d8453ecb991aae621794c5f692c8e7233caba569350df2f70b59885ccc58a31498ab6f,
  0x12352e22fb3cc65a465bcd12ae629cb149ca9e68abc52e0e2de574aeaa5
          ]) (by decide +kernel))
          (chk 9 5 2 2 5 19 (p512 [
  0xaccb4353215713156b98b91168b2448d0d6bbe4958d1222ab91a9a22f25435f2af9cbdc7c913ad82263a86a4705098a962e91be42055a5ab24434a982bedeecd,
  0x8bc35522baa0b270d4c4899a6a95cc44246a931e26658c72a42a6266b8d75e55a5cbec5cb2e22929ead115a5c86394dabc4d2b22295d3d564ad96247053f489a,
  0xd71578bcac0dac926c9593ea58b8b545e5ed331a69a57237c88753482a1aabb4c6395a558c74c4d733ccb4585e96f138b82c98e55c4d4327448d17cba9f31262,
  0x70d5ab242a4b93ee221dd0521a89a0a892deab8b586dc592112b92dc9b8e8bc98ab9959ea16efb32cb7b24f568c5e622850d45c50ef2989525798d4c62ec924a,
  0x665b44624c5b8a4611344a2e3a5c486984b882532d0521465a6e3a895956a6985bd3d0748d1395ae444cd388a0a8692695996a790543532688a9089559971122,
  0x29f74d0b94acf525f0d64b4c62a0e59d0750d926b88ed9d6f7e9eb23a085bc97246d248dae4fa242762662a462dd4f3ecb5ad8c52d706a922218ed753d0548df,
  0x4f8f657a2e2665aa75b1f665913197435ab3cafa4aa1c8dae179adad3132267db5c95917445f665a0ed114a8392b41cada0eb528695a0e8eaa596c91a2325ea8,
  0x371734553d791f64493a6295d53d722274f54a2c54856a2572b58e8a1a2662d842dcd3898d350e5f5b21b0720ea2a872309383a86d164889dbc45e342d5f6970,
  0x699134e4f90bf3ed2f888c789b4d9f5b16f19e26aba86152ac973134deb63460e636d231c89a0e1e5a3590cf41e26a912267a0e41d6ab918e57936c6da55a1a7,
  0x27e630d41c86a262af1348da244d4f22717226d1578fd5bcb39270511382a5f0d2af110c7a7a8255cc741626990b1d9e22fb
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
     (br 123
      (br 145
       (chk 9 6 3 3 5 19 (p512 [
  0xc4c14a4f589a3a31b014ae0a23d9359d5f09f47a9e235d062b1b011676351e3d98ec18296f898316df137cc94808570aeab23e58dea47d9a8ea7d1f4145e72d3,
  0xad2ac9f828a6a636789a6d1e505051477ca824f56f2c656a3b2507e3d88b4fd044fa9c4286a4e8a527ad6221ec9f2c37982a3e8a11e62a7d5f05ca65fa262f92,
  0x405135baad9f391013e51327a82c448b4f99e47d130a3decc7aead3253d89f1134f98e7b2021725727ca6899132d5014c45ac968eab13e3b9724948b2d49f888,
  0x4b3c4d6efb0c1d39978883053645c4444c8ec95baad8e3f5112dd9329acfb1a9a9fa26d458889189829363a3834da56ec9c463afb122535529587da2e5a66311,
  0xfb6760abf695164a1fa80d852b06280a75163ecc11015d55e988fdb3c5c95d052e444f511692e142e5f6a0a4b1d54aad6e444669ae4d91d35e2208326e231d33,
  0x756c41498d8d3629a13ca73144c4443164a028b4e85ca2d524c43f63e45c0460a8b0566bec64a26808b9135824046d5d4b4b0480a762e444b7c5cc1a09317d82,
  0xa291656ca531a3adc98922838c9282915baa45c86495b114156e57ad4a389b5ba2683b1c80952d755d2cb1a262a49724a4e9ed5650d5b64d4bc68689113f6976,
  0xc9608ab5a8c7345fa58deb4118e23d2b55ac6f9106d18c7c792507ebe10cc7b7880a8f075140c3118ba0e4eb3c7e81839759d366495b111fb31b1963274b1abc,
  0x54251cad47572184af4f51352592b71253ed6e7b0c94f59757d6e9741d571128e13d6168ea4c45057d81829ec45135ba0f470a3c456ec955ca456e3ab192e2dc,
  0x10524aa38c1adcc710a3d8a4a147347a6c64a92324fd5754963853a156a8b1728e94e5fa5df62d4a38569fb5d21
       ]) (by decide +kernel))
       (br 156
        (chk 9 5 2 2 4 20 (p512 [
  0x7d635791766b2df24ac86a224468a63911b4b0447e2295d6c8bbe44ad297c95b88a2f132b71d698b18d38f992a7c5d134348bac64351f699f72f1ea86c769b41,
  0x5f34d8f3118a7ea3e89a1a18f0598d359242cf528e51cb75cb3cc994c7465a228e84463b134ad2fad86ba0cab31c0866b98f85868ab7ac4d8231c9b2228f92b4,
  0x3154231d3644daea92c6ada62b915b9781e5224dac467ae463aa5f653b4e222dcd715f55b1c7eb34859a632d0b3d6d28fa5c7d89d659ae4bd1f699698988fbed,
  0x6d72ddf6c182886ca486a3e899eac110e1756d4e8c7316d2f91f28bcc5a72521a19697829053f513549a62dcad14f98996b116244d9ec72c6678a7c2d63b4889,
  0x27ecac616c288ca65e32d2f101434fb4fb055b0fbadd7c7d9ec1f6fd88a2f318fb4c31b0b2051767d8219b1780851d575cd4385a2ef92c45592231cd7b1a8628,
  0x18b8516d24c4b9828b4dacb4a6b572e78fc68fd63f2f17958182fb869ea7cc4e5209f24deaa73ec538cf24e9298ae42da22aba8a60454e92b95871b1709b2e6f,
  0x6e22df70b44c16f1360b26521f7113e52b9896354cfb1f6b4997314d441a26cf8b841d8c26517899f6c98faacab8fb7e9f20c1c9b4e3f4cf6b1facd404606d33,
  0x8698e94a228918ea6cc431e1ac17d90d3ec5bae63d49d65cbebec91962dc49ae6cb88ac653c4db04f985856d86562e441becb984720e5655e62cb8bc14097499,
  0x44e3e9a9314ac4d91695ade2e1af5397a7c9490d97a16958831637ecc55b20286d356ea733e7e93a4c59a8fb2c1830d22cd794854e271198a56c70a997a3e226,
  0xc10cd41883252869fa98c4d363f4cd49b3c7ea1a23ecd44d0623ecd4992b44ca2a747eaa51625f014c50da6adcb7945
        ]) (by decide +kernel))
        (br 162
         (chk 9 4 2 2 5 18 (p512 [
  0x11f28099ad310152bed134ae4a15334d9245c64becd3b48c934cb132c64bf69b010aebf59244b141974d80a221f7014451252ae4c0c1e3a20f013252b47e5341,
  0x97128ef54748ec2c8ecacb89ea8ed7c197018ea172fb4845b4d2b42df23460f291819b8c91a6b53063e5a434d4d809831f2c647e225bc5e0a89907107b19270,
  0x972c6af2a612eb733c95aa648b2cd3b4a0eb516e4ac916587b33da64155e25d5b41cd35aaae031d07989a168ea02475fa34cab1fb4b0d38f95633d9f5ee275f6,
  0x30544b2ca98a4b4ccb67a0e911a6658cb44a0eb902cda4c91965ba75f6a51635b949698d3658fb34d729b1424148b5f4a56688f699693250522f7b58d9634d4e,
  0xc94929371f7254484895e974dd0707dd753648b3e924948912e9bd25622169744c8fa265ad5da48a4bee7b5b6487dabb5b41d7215a89284b48f6a71623db4c2d,
  0x127d63b485fa0c2748939973a59795659afb1698bb4e02574fb52d07346921424f9374b16342e963992695a26af28e27a9165a568984f1cc97997174ada6a57c,
  0xb81f67365a263eccb1eda711ada9b1f2ba65a0e858fb11f69a1763325722d4c9073c2becb1c2c8fb4d4a1f7012c67ca2f5d4ad1f3367b2f0fbae8b567a0ea58d,
  0x1f62c6a3a02fb28680afccb18589a02d39aa0a7cc5c295f66894b8
         ]) (by decide +kernel))
         (chk 9 4 2 2 4 18 (p512 [
  0xb8a955ca5251257cae2326b4ca5357d894b247cad556182ae9f2ab1836f5ee63130b733cab92a5e1f65a56e8399b254bd07630c194957252a72d5568bd4e174b,
  0xf251c8885ae1a9ea9d415a5927cb0626ab1fa3341a69b20d1e559ea5fd1cd789b3c4190d1a2222ab64a4ac15a4cd3d62665adc54d9630531698cb5b99f2f9485,
  0x536a609786a0ab499a831cc88b3ccd911c7adec6cb21a7aa0aa6b365051166d3e60c3e64a8fe3d5fb1b4e5e12522cf5324a769c4cfd2625a51f7ebec1facb989,
  0xe620835a9fa16a7ed7556f90f92c506398915b880d755731b1b2c29505c99568b880d069a13682a6e4151e9f32e62d38f85b9af531ae5499a0e6972dc6333d17,
  0x68399b251fa608b3adb133ed25b48d3809136891165c5e6a15eb716e7b26c4d80b1a7dfa64cc52588a0a835bbec82a7a7ea924059a1934134501a68971faab2d,
  0x22c6529aeae99a831f2669af1328e86a8251d9a5e43d90e4fbe4cd89b4c1a641da4998b8b1a6f6988a264451398bee4a3248f0d160aba7ea2468abaf90f935e2,
  0x4e3b1315320ad344e3b2b2c68ea9e58d36476b695cbc505962d33d23b414d5a634d4155c5ca497b55e7aac8b7a92a9bed417e971b4aba3f46bd74d134664ad5f,
  0x156b5a9f1d1f26ba8e1613d682ab17264b
         ]) (by decide +kernel))
        )
       )
      )
      (br 165
       (chk 9 5 3 3 4 19 (p512 [
  0xb8f9975059b2820536996697504cbb3c053913db3ac23358f4791859b26c12ba67867b4e9e4368f237983990e5993969bec6acfe53d4e35d4f50632f32de5f29,
  0x19324f99e91718b8ce256180b4cc7a787a9e6b332cc50559e6a7b3a2ed3053d9d1769c04c7a0c8c5a66a1a76b64e1a82853a3c10659a6d825caea23da6fb1a6c,
  0x554e56e798c93cd964053d13db3ade2ad072dd824ec5d66116a73cccb594516227cd1c0b11b501339169f1dd971769935445310ff8999658d36d1638cb33d011,
  0x1f6c7a397532c9e95764ca68d2991b602d38bcd463c6ba6d75a99014e566232988aea2e8cb3cff1f68ba7eaa3fd92172cbc5e731f698a55257b1830134de72f1,
  0x71116af9464688a78889d7cb2455996d71a27d9a7398f8534d18c8cb7cc7c33df63ec7caceb543626398fb21b137991947cff3cda7311f67f91f69ce68ec70fb,
  0x669a3ee62cb8f88099f6b1969f23c23288a6d1e405971f19365e265c4f37dcc447e2e89a62aba394755482b271f3cd17538b5c4cc989f64e2f1f9cb4c16a29f2,
  0x23eba919679af5309f405394463e2ea4ec7e62b31173446b922b53363ecb262f3088a9ac9c04ff33cf3227318c8589ff3745c5289bc
       ]) (by decide +kernel))
       (br 171
        (chk 8 5 2 2 4 13 (p512 [
  0x76ea43519505e729232cf69a032f15660d47658ab2b6cb95a6a60ccf4d52b59caa99e8098a28555314cf404f2b1d1c539699aa828ccf4b5a224459295cbda717,
  0x64444f989996af2ea89911aeb4e8e34c4c5a71d8096b16e5ada71341e7b2b052c650d1925052e9bca5e68988b2568892b193135391924d2b3324aebb1158cf45,
  0x62b10c72bd564e68e35d432dc9ea8ed398c4c67865d05474063a9aa630711657ca42727caae26838d3888d31925bd8434e0a3ced71941c5760b1194913252c94,
  0x4dcc715e6794727a4f6d6a0b4e
        ]) (by decide +kernel))
        (chk 9 6 3 3 6 17 (p512 [
  0x80ac36f557165bc9762dfcb3b2e2e08cabccdb3c0529a0b4cb1b46ae8fb0cd5b9ff630cb2ada28cabc98b4e3e44cff22c88d8cd367a52162a09a2af62b1e4739,
  0x958f8a795b4d2f8091f51c86a3e65a56c71597ddbe522149d0b1aea82cb22e4eacc8f99659a0a95b144590156489bd5613cd4e0b0d9e3f011f313a3864a8e808,
  0x2b289b255f1f23eb7a0b65628cb08ebee3e2be26c719e465592337b1ee3e535058e9f22c4b4b37133151f98b4e8e45cb788ca2eb91f7592ce51e2ecd1f63362e,
  0x697d8e9b1718e44cb1aecc5a644cb197b57cfb8f8b5c66cb67222c9c5c2327d96e26b18d34663e4656f58ecac7678d34c52f4ac898b7bec7a955a6ab6c94c5a6,
  0x5f6b5a822235d50491c66f614eb3c7d4111d446ba4056b4654153deda729196335f244d19066c76c6fb63858f0aa6d9cc72aa59eb6a6d748c9555249db196732,
  0x8e5e2bc5be8f1791c44b78cd7da469bad71969cf483966798a38f323a957dc7d7b11d32f0659d2e665490771d668892bccd4752a2566a9ec5c8ea7b2b69c0429,
  0xd3aec442a5a22bb2388c76f648d1334c34e2e6898f191f23ee327a9231f7193e58ecf2b2899618e9f2c5b7d1c88865c8da248d4e5bc3d9961633059248a270a5,
  0xfb44d192935b8e96f14e7ad756b3e47dc64a9ac6a4c5da6cf20aacabeb982bf0a8baa4d39b8af64ccd1965ada663ac632315f25ac32cff63b44b1891b1da232c,
  0x8aac8cc1aeabe222ccc999a4a865a14c9a5d6232d674e8cd2c7235359353b4c336c6509822553ab285727c52a756569bec6588eb2cfb63b46331f1f64dde69a8,
  0x34cb3967b1c75174ac4d58e4745291db7bec918c9b7a9c8eabab8833c5d2f3eec62e6f6d31936991725cc168
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 147
   (br 125
    (br 99
     (chk 7 3 2 2 4 14 (p512 [
  0x28e905286f9346b6c523247847a0a873fd66325a71f1057995613b0320ad348862c351f438c91926bc651f2b668aaa86c3c79b4c58a1b1d0b17ea864ec0d4b29,
  0xcb3cc819e6fd49440e1a92866a0635c15713f6324158268ce48cd248790d496723e69
     ]) (by decide +kernel))
     (br 85
      (chk 6 3 2 2 5 12 (p512 [
  0xa5fc045f9972923e21d05599016b96232dee819f2b507b7b9667eb045891f9ca027c87f2cd830f12947cb53dc82da4e622cf76b88e972fd598c924e0647df2a9,
  0x41458d96b5a8
      ]) (by decide +kernel))
      sub_0
     )
    )
    (br 123
     (br 105
      (chk 9 5 3 3 6 18 (p512 [
  0xd8fd0491855dae2e2d69d23f3d4750d15a60ad6c9b34c9ad644bd425a953e11ec9a7d264344fab652e1a95a3d0e5ac35e92e352988a0a9edcc5ad3d82d6e5ea7,
  0xeaab24ccb92c7c92a920aeab27d4d8e9119190102c80a2f2b32d4214d6b32d054844bc5ece2f5394b448c5c47c8c7ca2321222a529282a031d6282ae7e8f32d4,
  0x5c911414cf6b1432f2d2cb90ad4a6a8a5f945a5ad22e452921a6aacbf6587e5ac95a7a8718cce2964ea736b0fd3e0f95a71a9edcccb97c5c6584f9568f5a94d1,
  0x8e8c53050d222cb40d2b52c9452d471064a51692ba937525724954a20aa4d75750c15593f4b1927ca4b2d868b92964614a9bc94ad434b915367a47018e83e57e,
  0x20aa6ac30d1058e865c05034be420fab3c1482a529ba7280c76d6990c582896af4c13162252d4986829dac7b5f9964fc67982305431140d2f7a8c16694533539,
  0x12b16b626031d2724848f95a7b0518af92d22ce42a96f54769311
      ]) (by decide +kernel))
      (chk 8 3 2 2 5 16 (p512 [
  0x7a2f2d5584fc1448483a860acb3e656bf1492ce6b6795e19ed397e3d6374919e2fcf65ecdc8d9fa8191f3d1424f453479975fc5c6094923b016ba734141d5723,
  0x79a733c82dada3358cf4fc4fdad67458cf51ca3a74cd09bb3d2657d4c28f11414c949a2e2bcc74328e67d8d9658c932d65043735c0d2115e244af90b2ca39475,
  0xc750549cdec64451733c3d87b33ec28f84346c82d34cf49a5c578c592ea498b5259f114152737a1b2c4b84fa5c4fa6f4d4fd264450d222ab67c0c16c7e8da526,
  0x54940556678a5a3caf31c5c95a6eb7a525bd05a68a92d56783d06a656c43a5e838932ace69718d731115599f4b12146d1141d264751155d04439495a50722264,
  0x3fa4ca6b5c24aa4c4466c06d282969202b2d64b3a6f4983929404a5ad5112b6ae94d8fa3667b4462d3a43
      ]) (by decide +kernel))
     )
     (br 143
      (chk 9 4 2 2 4 16 (p512 [
  0xfb049fce64a415112949096a54a72ff2ac5588ea97112bcfc3fe334d07b598b3a694d2953f2994d294f34fd4ef51fe564ff5360a9f95d8884fc14f353b0682d3,
  0x56a922290a962c71140726cf28eb3a974d14d52e42a2cfc67a9a40592a48b314a67d654990ad4ac89f1de42a4b3423d663155620a47aad4e223595248de4d4d4,
  0x972b10594a7256c172cbb09e7059098e5361e4e5855351b2969aa4287c4458c749bbcc59a7a5cc156a4a54921f395344993f112231b20a87bcd4e2b24fa93211,
  0x46c5aabaa0c3c4b9418c9197ea72cda6882ad567555631370ae977e89f87b456bad88d8ffa5ad53767b2c4f95e3d99e2ad0f156574d13147b90a83052c75b33d,
  0x526f2508da5cb69bad682b3668992f64fd04b587bcc8891b1194854bba8f3a4a84a0a367faa56a20aa9445012ae4a4853235cff1563fd52578a5bfc8caf56afd,
  0xe9eb295344abe54eab27a2ab0532482a9c5853d59ad44b90e46cbd5a857538c946537122b519ea749dac9b9aed17e85ab3caf17a4dd05ae83fcde4a404ba95f0,
  0xfb247ca7a2027cb353d4b8cf64c4369292be696b5043c3535ae92a66a8250623371826786b99f5d5052e5787cb1cc1333631595999e9ea4ed631cc121d851197,
  0x4b8f94cbf4809f3411fe3fc4f50e4c94e3b4b9413e525101a0a5e962657319b4b4
      ]) (by decide +kernel))
      sub_1
     )
    )
   )
   (br 135
    (br 73
     (br 144
      (chk 9 4 2 2 5 17 (p512 [
  0xf92e52c35624d54d19b05474a7a9a4ec661614e4cacd5b2c4a513158966ad94f1d9e881ace222cb314fc2e596f946d032ae3ca7f0b27a7ca94ab94eaeace02b5,
  0xbc8727a8c9ea63c4d662bd1b0eb014153f129bcb1c43a0a88bde160f5aead7474a42948325916d379a9c44cb94151d436624aca699b19414b91730d8f8476628,
  0x4c59a2c51963b2c5791963aac3dc0e1a53c94a3f0d306a0b14a0c6486c0cf5598cb11f8284ecd5f2574dad340e029928628e2b8da4b0da8b1f236c6da631c9f2,
  0x122429ea1e5930d2171963a2c5891fb588fae45499ab17a8b934c5c99620cbf2bd9a69cf4f57c84760a509f495638f91f29cb4c52c0d8a3d4b142e32252c7162,
  0xd5244c98a9a529314749754b2cb9a0b0b7b89895cf91f2c526e9f94f9a9e6f529e26b4f98a9b1d0f72753e43a95a63e4b12cc47559589f2f50f97b9623e6bb31,
  0xc9e9ee7ca3232cf313f86ca4869eab16693f3dcb147cf53e519638536ba9cbdd5b47cf9698f53e47ab4d3d62d044dd41534d74b97e3cc7b598d75293d2ae6bd3,
  0xc1b2cab216af44c5790b6b8972549d32c914290b9a8af46d62cd0599ed5f031964a63639a06c70a12b54757cee46d0e3158e57c877bb4
      ]) (by decide +kernel))
      sub_2
     )
     (br 133
      sub_3
      sub_4
     )
    )
    (br 129
     (br 125
      sub_5
      sub_6
     )
     (br 159
      sub_7
      sub_8
     )
    )
   )
  )

end OMA.W315_119_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.W315_119_H2_R1_H2.closed_to_goal
    OMA.W315_119_H2_R1_H2.init_r_bits
    OMA.W315_119_H2_R1_H2.init_b_bits
    OMA.W315_119_H2_R1_H2.main_closed
