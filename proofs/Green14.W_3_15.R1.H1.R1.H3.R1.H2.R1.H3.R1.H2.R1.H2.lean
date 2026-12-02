import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_121_H2_R1_H2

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 121 ∨ x.val = 159 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 143)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro r hb108_hyp hr121_hyp hmid_hyp hb106_hyp hr159_hyp hb143_hyp h3 h15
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr121 | hr159 | hr217
    · dsimp only at hr121; subst hr121; exact hr121_hyp
    · dsimp only at hr159; subst hr159; exact hr159_hyp
    · dsimp only at hr217; subst hr217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb143
    · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid_hyp ⟨x, by omega⟩ hlo hhi
    · dsimp only at hb106; subst hb106; exact hb106_hyp
    · dsimp only at hb143; subst hb143; exact hb143_hyp

private def rootR : Nat := 0x2000000000000008000000002000000000000000000000000000000
private def rootB : Nat := 0x800001fff400000000000000000000000000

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

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 121 ∨ x.val = 159 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 121) ∨ x.val = 106 ∨ x.val = 143 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem sub_0 : ClosedState 218 (0x200000000000000800000000a000000002000000000000000000000, 0x200800001fff400040000000000000000000000) :=
  (br 146
   (chk 8 5 2 2 4 15 (p512 [
  0xafca3a8290cac7fcdc82935b2a93275ebf4a393129547153274dcff48e0215bb4a470108d1ec9984a0a48d137f937405054fb1d9a9094d18e9bc44a548df32d,
  0xfc54a224297a0fc6b46a7d8ecd0bdb1e4648c91b4cc53fc69cae0a454b0c8c812722fd8ebd7cd249aa8280889c250149882c2529a48f911d849f3494058a2829,
  0x55e8a5d84b7c9d0d3fd2b152405ff23bd94744529222a3c9c86bfc88c8c88a0e2fc8f5ea56444bd2fe1a4e4992e53f05488a92469bc2489a471112384a0288b,
  0x58696a0c8c54a129194a247695ed7a48e222f54f31e2a2969f1a6829b4a32225ec9d37146ff17fbdc8e02c517e69a6e2fd263fcd348d05264b18892341d090f3,
  0x34d2731d131a65fa4c9d2bebba0a47a940cf7d
   ]) (by decide +kernel))
   (br 69
    (chk 8 4 3 2 5 14 (p512 [
  0xd2447e8da7121a838fd8ab4c2ba03455faa99591106d3f69a2dae44acff66cdc93a0e34ca9b5c04a62032741d06202fd244a90c9615017e9354ad520f28e268f,
  0x8284c4cb58c52e5027fcaca6142968a14b59b4b41a7ca588abf505938b92444569249e5a524e2c9105456923265ac5958c92e4a4be4668c54b4a72b8993c838f,
  0x54cac23a1c672561dc5b4b8ce0f26a14c339d5fa4e89744c25dfa54cac1ecd1feb992b899352b92741c0e24bcb60e9b9ff6b25a5ce
    ]) (by decide +kernel))
    (chk 9 5 2 2 5 16 (p512 [
  0x75fefd3e43f682c90cdb09727f98f470da7c9414e9522858f230f99199283a261f349284b9274d32a5fa1c51363a64968ee545fa55c81295f242513649f656c5,
  0x89a089ac24a0aba998094b66cb626133135a50913284dee461f280a74cd2a458d3eb5a8c13f6180a7a64d6198dec88a2a52e265e84faa602fd938a1214ff1b44,
  0x8f93bf428ccd3f63a34d4111f3928e64a22a79861f4c9a088f2029fb58c7a5cb484cc60e444224bfa0d6ca08ffa4d2c3f696a099b1fa7127532296f9404fb1d0,
  0xd9495126508e2414715c98e992ae89a0a8a9f4426ca34e8ea6885a0b242e60a86a264ab0abd9599b19aa0cac59cc41359ba0b092659a9f2123e592534972a57a,
  0xc5090aa89377f94647896a6293b34e2c9848a917f052948f4cc0488a425ea5a9896147451886d06b6297772029e9249a87ebba865ac90a4a6f31a5b36260ea82,
  0x269651aa48d898f919224557475f34f0e23b8da455f23353646c24594a50e69b66a66570d19a3353e12632936cd489462447728c64bfe9e2474b4dc4a9fe4fb1,
  0x9a549274769e526827d12948cda48a65f32b14b3698e4c45853d8ac9c48e12a0a3466cd5f313109668cd2125ec74c9455210e625d1e1cd3f6b0bd8ed2e0e3344,
  0x730f969a3c2659a9fb590921253d098eb34c92fa212cd4fc9e97070996984fa654122a255312969b9b5520e66d4d9474164f09669492f5571274a8e29d262a91,
  0x1667c82793e9bc259b271a6b08a7b362a4164266d7d8e867192
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_1 : ClosedState 218 (0x2000000000000008200000002000000002000000000000000000000, 0x800009fff400008000000000000000000000) :=
  (br 126
   (chk 8 4 2 2 6 14 (p512 [
  0xa22ba3d244487e2f8d12b91aa1518bd2e45dc5f24e02cd4bbec68992928a0d94f94d61a2a62e345318e8fb4f4445f67fa8cd3628315464bc365244445b16032d,
  0xa86d22552b788ad056fa3959326ee2d501274ce2249f2a48f0a5629124e9dc4ca4d162a48b3448a93e456bea3a631118a80a2a18a89a091549529bb96f4343b9,
  0x2a475f224266d95576497e3e53152484a9a7ca92c923a3399abfaa8548934b8bf6d2134907f11a0925324bf19246a7a9d524888f92959a5f9119eb166f2b18a5,
  0xc5cff23721adacf4127a868acdac9ec369225244a4a909214ec35317f8b7d65312aa98d245655bb5ade5056fa4911b2b1464a742a49b98ab64c5a54ed5e37372,
  0x56cc9192a1d95572127f9f2a1a7a51d2543427d7a64c069234c5b6370dabd54a48c529301155a4aaf318da4216ec54050d2b2a494986
   ]) (by decide +kernel))
   (br 124
    (chk 7 4 2 1 5 13 (p512 [
  0xb25d26ab866a7d5724d8e565176989718a64a9e5548b49b4e57150e24f8969c4d363a122f5614c42f6aa42a2ab125b01262809f693668b12e53122e88b4d9321,
  0x2f4a32942c57b591a2554855890d9492380b3488a0291cf4aba829a9f6475174ea5241c839f6775188f27c9d4d52e49891d5cbd63c24459626288
    ]) (by decide +kernel))
    (chk 9 6 3 3 5 17 (p512 [
  0xde7b111415361b4917244a466495b3355f61d6748e2259d072f72313755a4c5427d9a64915554b5a4c844754fbbb3ed1b2ebd91151d4d27a8d5060e91cb602d3,
  0x629594fb1c42c26923f1239698a316925b5ac04929265e8cd2a53a0a9296ca93948cd18b118d8b1c4491a8321334ada9f292b73d9683bb341dd9b510d126e3a4,
  0x59cc94b62b431524b61268a4264cd58e3344b8ce638beb133e2fc744297a216429f06b6699231ca3192a0a6e4b98f1b88864e253d27b0910a64c865a22aa325c,
  0x4c9038ee9b4b88725a529127703f58975a08a7a82cd2f65a56e3aff0a128d9a9f222295524e9498490907f4924c34a9a43c462a093baaa44cc265ac530627e42,
  0x63bc6c93252a09078aa7b495193717c8ad048f0be3b91f1d27d162a49f1dcd123b2113798aba8b969412c4455628f27d1d149aa94a8aa3423e2a908c938d0c2f,
  0xf9572787747a2c0eea94795a5c8b92b6864dcbd4d8429c4bd4e8ad21a7dae537498851c52a9766c244393e29e3593642a7cb71f9113b9291a248943492f89b9f,
  0x2a15cbf20c5fd5c7783b1c5493a50aae4754924c8d222aca6ac522291ca4da2221795a3f18e8ba4c5f9529aa2ea18a8c5274cdd5e0ea30a0a1e2a1dd3a13b574,
  0x9e8a3125624b8734ecb42552eb7af56a55cbd454549363bac4ab8951f90a21d423bb142fdf627cbf92894a6ac52c4ff36883434439932508d5fab22b9c462ab6,
  0x889264a51124d9aa92dc3358a5ec6c469114753527cff6289323a588a14f9fec554ade4352e23ac516c8e98aa95bc971f6
    ]) (by decide +kernel))
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_2 : ClosedState 218 (0x200000000000000800000000200000000a000000000000000000000, 0x200800009fff400000000000000000000000000) :=
  (br 126
   (chk 9 5 2 2 4 16 (p512 [
  0x496a829e94166a864e51564864d6c909524b99b0118ea4c96362fccd4550520a7dae4a92424aa827dc2462c7656212a0a1b2b14195b152d7c92d19249bee4f29,
  0x22c4aef1595d1c8b88acad114958a425273ed1328f01669213e4325f6928fb27c5c408f96290166c4ede22ec911784b163626a96c0445d0149b348da5ac586cf,
  0x1b8a98a59450972c528315929133e4cd2127c8c9898f95fb16575101fc84c522a46c5eb6b59412ee69c85358d860e271b5ae4e19296c24509923dd0484a230d2,
  0x2b293946fb15f28df68ba2d263e4bd929394d50d0a390c4d1b18380a262184bdcd27272ca4dc96831511717250b36429c8565f7214d50d0c91f48b2d6429cc4d,
  0x98a648815292144917474c4a2f3518b2d898a1973224af6f0a3b0a4e4e45c64a22444f64495e370108d9a6b522e4851b7da276f2b9212428ec5d3946d2bad96b,
  0x4942227da0a3b2b3ec6489292c6d1722264cb43a
   ]) (by decide +kernel))
   (br 105
    (chk 7 3 2 2 4 13 (p512 [
  0x1ed66b45726696937cc5cb7a8e51cf99594756cc926c95c16363244fa8cc718ef98a8a3c1d270a3aebe4a5a8e3167b05969633e4ada36b1a4f012b67cc564325,
  0x258e5e92349d9a90ad482a641398da427c95f0649c344ca8231ccda391550488a65f32b115a78bd0e6a590d6e5b68f070e641c73a39275ec9393290d2d2615c4,
  0x314c919aa32455b12691a374f07b3
    ]) (by decide +kernel))
    (br 124
     (chk 8 5 2 2 4 13 (p512 [
  0x9a8d9a4b48320e89a92c52930916217ab144c548ac958f27107a59232dc60d2b8aa52552b97715c89c5d412530931c84c95264d5175044552954b1c94c26b721,
  0x22828c5b0a1b2b10295a0f252232d25b179e8832e54d28282a4a7da0e5ba6a57646c594c242d35d2b838a22c51732ba2eb149a5220294a4d6f16f80dec60cae4,
  0x146106bfad92549b1c92c4d234ac9aa464365647535496b612286cad1348c40c962a2
     ]) (by decide +kernel))
     (br 134
      (chk 7 4 2 1 4 14 (p512 [
  0xc4ea972dd925051d26c771ec36a4215c9d405365b98b4725aaf89bb2b126289744d2b316828ea2f5b0da8ba3a4ba4ca098b3509b2dcc5959398b92e83ca59b09,
  0xdcc5494a38aa52126fb4e51b496422dc9b2a65b0127292a523ca5a095669c4c9265523266a0bd2182b1c494b93d9520eab14d4da3147126c8da2b2518a54a2c1,
  0x9498a96d1c2b8b93256a325462
      ]) (by decide +kernel))
      (chk 9 5 3 2 5 15 (p512 [
  0x8e90a7454a5263ac59a1371b5ad2d80862dbd2916fa5c060f4715f52d2da3a3a9aa52297474a4aaad240c1d2d3ee035b16231e2a948a6d84fb4a60282a4e4b09,
  0x62a2acd959f72717a629618a9131717a45c8f22c7351d8b070c53695b19b6180a0a2e52e44c4d2652c91a524f529456de52c8da52c0e0e025718a26c829c41ed,
  0x15162a091b5862683d1c83ca4a094796a3a2c2cd9093d4765218b6f4a66a314c92b29aa8e94c1c894562f01ad8b90c5484da5c92ecd14fb0863dcc814f6d6a18,
  0xe8db3505a5c4c629623149d1624e97f151633d2a52d66cac8a98ab0a524844b50689ad76f4a59b07a389b0f6c793a83b148d91d4ad2d588ea18a4fa2ea34e92f,
  0x1738ba861234462a9ea532b13d2dc9edfe364d53d94a270116e45d1346d9224ec92dc5fbec36a2b1366dbcae46d2322e4f69691dcc4497e50527c991b5853d2d,
  0x19094756ca915b62c74294a9adc9636c70a0a3ab94985ad1c90a5689a4c9d12746cb980c957a4f88a87e90a4c5ce4e8aa928d8770c580d2e263152995d1d8f05,
  0x1a82548b590ca488a0e51e5a8e8b10a16694a49d354b6dec91259c885348812944469e839a542c517e4a873126a09c59a2749364aa62a2f4cd1424596a92a5a7,
  0x125474324af1b454a09160b3395897350d2767d138b93eb52721964e51e3649a8c92a4e7d94b8b9473ed5bb08b74951d8d92549c849
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_3 : ClosedState 218 (0x2000000000000008000000002000000002000000000000000000000, 0x200800009fff400008000000000000000000000) :=
  (br 105
   (br 149
    (chk 7 4 2 2 5 13 (p512 [
  0x2a4ca6b25fb150ad506ca888c7a4e0a7c8cd3e62a8d88ab25317e84994288992fd31e5ac551e2b31127ca41dc7668a5a2d52d4a515478d145413e2290cc5fb47,
  0xb6d69f0719685ad6c93829f221452d75777e8d13e53e23afd2a5391fb490fd88a3b2d27b1418ec3bea3645926162b56692529e92d6c49c85f22e4892da98d6c9,
  0x3445d2b28e93c4
    ]) (by decide +kernel))
    (br 138
     (chk 7 3 2 2 4 14 (p512 [
  0x1a428731c970c9a089ad2e2e5f0c95a87d549168f80a1b07126629920acc931491cb69e5ac9b18f4f7c9fa52c56d0529ad8a0d6cc7192509725f08d54a3e0f25,
  0xb1722378310c6b24c2ba7e032728e118ae86bb096ab7c064e7fd9c49e027c927498b9a4f1b127a4ae6969aedf4f14f5060298d6c2f96b6191e2d5216696b25a5,
  0x16b4b53508ea4d972f93f012c73121a98adf1
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 18 (p512 [
  0x9b2d92855459b9a0f4b8b97c5aa4a9a935ad9fa9f808d13252319a4ea5a3362e4c96b01111475393fc82d05a30794880af57b11d4960294a829327ca0d6df321,
  0x14b0824ce6273596f2986b5bc9347dae0f2712d15b83bfe0a16e8e92ebd19a24c618ea7b4919aa3c5c9905ec1eca3da5a8dc9496ad4c1a364153529682a9abd2,
  0x1e14c8d8298771dc195d3e45d7d1374d602828f951e2f6b52d1b988889f2b795c80d1c315a22c29ba3b6b52d1b1ec6897e024e52d25b3d7c9ae4a5f4b09f3254,
  0x4debaa8a36b788622e9311896aaa16b1d4b692d110531da28ba24d61352be0ca6334a94b51d22294a365ad63b796ba3ad45aa6446ed24891d1e552459697c94d,
  0xcb44a63aac959a08c5d1a4a28ea0a9f254451d4782b8d67321c4e92e9310f6f12545e8eff1164756f809268fb593116f80a0a7ca3d173fc3fc9d536031da5c1c,
  0x93f4a085557aa0c06da624d1bfc968e1525a9425a477284bf01111808a16392554d6c10d4282d3e531b23a3f45bdf2b1296314cd564b9dacff49ca5478b94791,
  0x417e83daf60240436a7c5f58c96de4dc336b65eb14306b7b34da6891210e48942cd274b52f8770d6bd16a48b4444aa51f0110d889922f51d4c52580bf4ae20b3,
  0x3120b0d1fa988d1869ac6698a23b11132a19ba625954192c04829498090105e9f8e88ec06b221a8ea630141622b1ad814d3ead90c6b17a54a3c52e928298b391,
  0x11d223292928e9254d489808b5a4d114042d70da4a233794c5c68905406729a8929322f98f019b827ddc8717efe3f50520a7ecf72e3f5
     ]) (by decide +kernel))
    )
   )
   (br 126
    (br 128
     (chk 9 5 3 3 5 17 (p512 [
  0xe8d122d6a519d52e8f0532ce36a194346d2d5cc518e6aec4459cd45064e89a6b832b88dd654b5cd2d23a8d9362e79b5ae4f110e663a045ea5b3512e9ae0cd69f,
  0x487721a40953491f68bc4488912d10d1498d1a48d10ee68d06223a95c68a349391a9bcb45f9a28bc754644c21a8a9d6ba1ee5347458231dcc9344649468909b5,
  0x52a2256d6f1d8d96547466cc464cd52d1354b69a17c5e434f6a32be4e91b28cae678997324ca6a8c49c4c672ca4e86b63917399471b9bafc5e9a22956a23a435,
  0x96f1d0b731e6e64a26222e6c5274892e5431b151a0a3a2534951a224a499494244756698a5717a628c594a4b4131e34499638e626349285467b0ea68a34a5ab2,
  0xe6e3448b469178e96b22aa091a3da3a7d93a8c5297a3eeee22a35b34a3468d18e9314744468f274de82970d1a08598924bd04b78c5adcdd290c5a0cc466a3468,
  0xb9d498a7532274d62644c8ac7116a4eb4512c72968991324f651ec9497a96ad4cda392908a474e22ea053149a2c52511348498f650c8466cc52d8985710c89ad,
  0x5745c508733447b4a89d324a1418a5274a14392745d131a23
     ]) (by decide +kernel))
     (chk 9 5 3 2 5 16 (p512 [
  0x112762aee8299a49c7ddd5674868349237572827da4f2d948b70ae3db1c27a2c46c8b1dcf64997b254e422cc7b287d2274144c9c95a2f2d29622e5693cc5a347,
  0xfc2d67b091922a439c44c944d04a49051425e9ee132522f392224469a1468f618c92a6832718e888c793a2f2d296424bba2e569397331628c94e44256362a0b1,
  0x93a429326295c444459266d5c4091b629113259aa18acf44492b24a9ac8444ce6ca25721bb9864945e90254a4486aaf59a0864c85110e741257770fb88a359a0,
  0x8d888b44359272ba686893f2d494f924acd2d62e1425ac147d89f1793896b1424d1640888c5cf94c58aa32366496a15d425272b49d174966ecd9487fa36c9256,
  0x4a828e91a8897d1650445a825f4bb34b521a4458e4e96a2851131c9322d52c59589745c8f24a23e56c54b5277cca4498fb0d188a627fc4d255181433766adf11,
  0x66492d444619116297266a8c7fa2e2e2742ba4c49d248dade14645c5cc72f91b5fb15f62222fd4154a1ac59891d18b1b1727fa3a4c63749929093fc49aa47f83,
  0xd8a4be4649f25711e9314964bec316827da4331938c931cc1ad64e8c962ad55d24c4152688bee561f34912266a6290952b093628456a4e93b2d064b150ca6291,
  0xf956e72475411b4a52f64a1a31b13e4094a7fb1ca5a26b5959052375998d44458b93e59a4c58a1464b916891f69316d7d986a1648a322ccd4d50d8b8bf334c98,
  0x8ea827fc24aca3af925a5043e87f2d4e488cc626a316b31caec7911505311526394192a626b7f844682b5cad253ec6c2d6925cd119b81531d1d96c5ca0ab6a48,
  0x12696c4d37434
     ]) (by decide +kernel))
    )
    (br 124
     (chk 8 4 2 2 5 13 (p512 [
  0x5c8e2a26a9695c3497a6b0ca44a267da4b15135525096292320289a4ac5226cd8aa7c93938bd2fc9f2de3353ea90bd17ea980927568bd49d6192c5480ca642c7,
  0xad4789f2d518b995cb188697101b7941a4a5aa34f88a92ebd27d1190c9c44c73499174749aa7ea291891b1491cd525948bf5b454cb51d05f62ca412e4a9ac4ca,
  0x522f4bf4f50126a5f7d9110be4fa2e2e4a683210ae0fa932f8809c45713c8f48880a44934b98f475150ae8aa3c80a2b110c5469928ea2b491623b89e922b1454,
  0x9b13e22e83cc483c74c1c8d46c511e1265b292027da224b6468991d1272b256809278d55d16275413ed6f116934bc5424e
     ]) (by decide +kernel))
     (br 128
      (br 90
       (chk 8 5 3 3 4 14 (p512 [
  0xa7e134912e5184b3ed8e918519ac35ab6504b13fd929784827d9a31d352dc8f629ae4e49d2929686a530912766a0e5f2d6ffa38cd27cff19a4fd6c7fd1e432d,
  0x3c4451a3a31e6725c8b2728e8bdc1ab69f18aac97ca7ca6364f51d60c4297a3395cb29a3479385f908c54150d474669978897a9f638cd09722d9abd19a48d7a4,
  0x3986a7a1164fd3cffa89378987f8e73927a83a8c92a2c8da5e2a2ce8b14a2f93ea328e979389bc6c35c9e3a27c2a5594e59aaea3a44c5462a1a8e9fe5493f1b6,
  0x1365bce492a1a8eaa59b1b0c7a3cce4f891b350d4d51d4b89f63c248998e66a2c2c486a38b72f8a94fc8446d6f6697319c7331c6397cae3342da3d1ba3c9c629,
  0x246c74d51d0b7
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 18 (p512 [
  0x48e29f1529299268c847fa4656df65bc9388c56862e74719a688e6571a26b0caa096f51d42589498a8571ac9d8d932c515d246b7a37832b96b19b8335a7e4ec7,
  0x4648d118e9114e50992c5449a2691884916a3445238aa6f2d6293926291a5a8eaa45f952c908ee042f1f651a7cff6287164c24688e3219a8b7926cd0f64c8995,
  0x4119a96a471d7f8888fa2da6b17a7d2e942cd4f95552d2310e3d8af5b25291a734712a429ac2f4f6369266263a24ccd92c24b0a9e15284d054b4166207b5fd1e,
  0x334bd2b6a3c865a27495294a0942cd8a88325488a5ad12c4bd8e888a2a49b34852743eaf48ba22a6a36919099691b4a52320ea7cb59a689a48a88d9dd4f669a3,
  0x51b0d159a44a346891486860bc5c8b151aa53e1c47722c358ea38a3c48d1135a7c518b3324e293938911d509324b14da5c5e8a33263668a4221258a36bd4464a,
  0xb9232d11d4a917175186d5e8c52a445a45690da8aa0e8e8833ecb968a8c4451351917174782bdbc4ea8d3e22c51a7e432722a41e5a424a38e8a31dc6d4795545,
  0xe71b488488da2bdbd3e8b095344814a4d28e9498d91d458b14748ea2d1b236bf1469f54893a187328491a7cfb4dc844887d13a389729145892c4549222a0c749,
  0x29552326a22a4b12151b1119f8ba8546524518e64eadc4f91e9b07da471588942a948c6c469fe4788d316d244d731ff094b49311a5b95247c554603c5f24d8d2,
  0x3dd0448c932858a5bca449c745f8a389b2d839074744e444874f8b7c45072fe2e4b53d2fe1b150ae60cbf1d4c9398d13257b234a920aa087d214875b85fc551d,
  0x54d947b10db2a9ab1564
       ]) (by decide +kernel))
      )
      (br 134
       (chk 7 5 3 3 4 14 (p512 [
  0x25524db346897ec794c845a8b90774cc24a927aa3b459a648cd2464f4bd68a0ac518e2925ec248f17d05669934758c6c9a96e31d7a629133fc692c52b23d2715,
  0xd51a5897ab52564b4774383b926c55f93e41c91a6a2152d588ada92858eb14688ef29162935194724c49ca51644c9b127294f52ecd03a96a51b449ba38498b54,
  0x62afc4fcb44
       ]) (by decide +kernel))
       (br 132
        (chk 9 5 3 3 5 19 (p512 [
  0x68fb9490a1a221a2c6699221a5e7b6f13732535628cd8aa522c5151d4cd4b91563d6c92a0e41e5263862b35ff479683989544c92aa31b49c47d1da2b13257ab5,
  0x8eff638d12dea39a516292cd2faa6a3a46c9744e7ad111d415a2951fe345212b69f5191551e4f255893d47423ceab144825488a64b162b350a214971a263a7c6,
  0x51350a4d9b155f8839752d3fcbd246838f668d4462888b1552408c550c553ec70d24d491a2725475a206d34b460a4ac66a7c8f13f138d8a3414d115b47939152,
  0xb341a622138ee4982748da351256988cd324ab8f6c59aa9a19b07969858e89332eb7c464b291a24c52d4953525a46d6fa8ad6cd629254ae5347043a74bd12b49,
  0xca424d9725cd61ac934ad0e1ac8ad468e41d5b4ac0c523629269520e83cf89a98a5e9f421c9d284db2b3252382882cad07c19294d64226aa14b49328292a6a49,
  0x54c53d44c226c554a8c2b5629724c51bfc7f9268b8ad5c4b5529389b9ec8462a4e24d2e4c49724c8bab91712e27c9c9ba46b4c95075196d4f5079084bd6d6b96,
  0xa18397ea911b98a9234c5e2a1a3115944fcd51d097689374b62e8d18368a2f271a2b79ea8c83a2620a9bcac9ecc636459134988dcac146c535a7c8ebfd6227d5,
  0x4a90e228cec58d89f24d177b1fe8b8a39ec6d0daa913751d5b46da24b553250e23289f3da469bc4c9aa6e8b87ba8a8f31096cd6b67fac3076284949388a5a508,
  0x44e7a970e6c506727c
        ]) (by decide +kernel))
        (chk 7 4 2 2 4 13 (p512 [
  0x14a46293a94a2c132b7a4d2d5893a94a5e8f2728e1415094788a7221e52c527462841b16229ac559a34642648b110c6693a2c486444bd35d1c88a2a9f24e4ec7,
  0x8421d6c91ab34768a72c53249d1664eca41b5164b96a09758c44c92757a4ad314fc5422cb55062a46cb794c845a5a209ca7992b716ab7a7e2a16731949214c54,
  0x26c2
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_4 : ClosedState 218 (0x2000000000000008200200002000000000000000000000000000000, 0x800800001fff400002000000000000000000000) :=
  (br 125
   (chk 9 7 4 4 5 20 (p512 [
  0x9427d8244bd4d6304fea90cd27cc77a8d34267ad158854db4c521a9ec44af0b18aa425a8d33156d60bd4be8be5f48b4fb442d53e4693148549bebf411a1d4aa3,
  0x745655b40486bf53d889324466ac518a9a932b922222c8d2658a4eb453e109a0acacd2def5324baab22b2c57ab1c6993e63c843251e2d831a5d253b880c44854,
  0x6d2a245a26225952f22a3187e6d2254221a44d957715268b15ea31c1da2c638fd5e2255b254c711b012758260487274c50c1628cd2b90e77202af4c911404992,
  0x9ea9f4b84f17a1cd8254a6c43b1cee21ac8a6aaa9595b492df555152cfa534f7eb3cf52de1facf29a9493d41bbc542b8a55665f0157a2c4554f7e8691773491a,
  0xf3d53ea107313cbf9784795d7757b36de48458b24a3bf4a395e98a42cd15f0192a6c9788f5a98223c7f3042621ca630490a7b771496893a7acbd3e18c68b3c68,
  0xd1114a5ea809a27ed1c5b4bd8aa43555dc64aa3312027ed3c7ecd6fe18a7fd247fa5f7b2fe80a93930d32b99e2a4c6524951fcd32eeaf4f9d411ebd3199e2b8a,
  0x2b494047aa7aba90115e5f5910997da75e1217adb44e890a1af5b6a0220359595615b663a3202b4ac2b6e5eee434ff080bf722a8abab2ddc7fdee9e2daf54bcf,
  0x7325c60a74d3222c51ea86b442b2a0aa65efd1317ac5409939aa4d184897bd4fd315150f5588236462a71a48cf4ab3450552c0a2a5092f504d16051166c07462,
  0xbf31cc92024b15c2c50e4b9dc3f101264a52c52e6310e5896c0da5eaf056978873b880deccf8ee43ddc68cbcb69f1158491168a827f8
   ]) (by decide +kernel))
   (chk 9 5 3 2 6 16 (p512 [
  0xa17a57d94a3434292b6b4ca366ad2ba85e91acd34ca3bb977c99115250d4ecbba76bdbfc044ed594452580a1a4467ad10d14f97e19b6d34c8098b7751bd6474f,
  0x95360a69f25ca484fb0676a323a5dcae95dea4264a9b68c8c3d6b29e9fe8685fc050d5490147559b793b3d43d57f0916155d71a685bafe764f48aced1dacc06a,
  0x86a7b2f69d6c1d8d6334bf629924442425b29da4c97a8324c5428ef0151812fbdd9613491838a96d474f5aa96d9e8f5476bb011295494a2aa5197bc8b358384c,
  0xeb3014550d3fc95a6255d154c5fa25f0d689593fe03414b888bd468a033d18d98b034115780a56584c986e7c4950190a7a59535aaa82283013d59aff058c8549,
  0xf7b23a3f50d4568f57aa84bc348b0cfafd7562bf4b69faa4b46832b292262f5acafe9a813e9bac99243c065e224649114be2aa30fdb5a2b3130c7e9872ba0864,
  0x6cc498d25a34116daba223261255d11495554f51d23aa0aaac5809214d51126c88c044d6128ea03557ada48ea628887ed24f51ea212bf3d4d3a3ab215e3a25df,
  0x5e12989014c52f9db24628c92fcc5868c922264b15150b0abb115fcc5fa5b457662b0c449d16a8adac98931b5a8ec50bf4b9124be76c98082ae9dd571264c348,
  0x243354042ba926b23a84aca7e9259aa6c9a96ac3101594a55e868d1ca5c4a6ad32ca4d58728e9b1acb0c
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_5 : ClosedState 218 (0x2000000000000008000200002000000008000000000000000000000, 0x200800001fff400002000000000000000000000) :=
  (br 173
   (chk 8 6 3 3 4 14 (p512 [
  0xe27c9a98ed310231462bf57a3f521518fd698cd9acbc1dd8a9a9fb172b844b1ca912a54c45351ea9aa7c4f9476b2527ec5cfe26afd405290ee4d61a4fcbd9efb,
  0x1d46204a51fc5f94652992c52a451d5d40992a7b4e02147091628ec944063b4f18a9a8ff177a81d8f6cd07f1de2ef559d2c20258a527b1296497a9a8fc9fc7a2,
  0x42324a09eb394745493329486022034153c9ac961a4742c57a4cdac80a574188b4c4e8635982b6988496b5517e7b08cb307ed31ea9f63c5e21b0967a5c909251,
  0x7aa02445011324864b6524a13309b28f558e8e8e9783f536bd264b11155192e2ebf19a7e84725f136054f648c54ac62a2afd2528ac0490a03255fd045652964a,
  0x21b354bd13212
   ]) (by decide +kernel))
   (br 103
    (chk 8 5 2 2 6 13 (p512 [
  0x429b1fa7f4094f3bc34495737ea7c84a52a5cd4f64248098ac916a6292a4be42cd12f80a2a92aa42db0186a522ab772db2f5fd3d90a9e92bf49293d97cd516fb,
  0x490a07725ca190ded9a2343491b9f09e7711a97193acae69acbdfa152fd20aa4c85921824ac0424bf4649fa173f86698b2f4447ec85251fa95afea7ae61257ea,
  0x2cd6a469934f8689d8c5a3dfe4b232025cd2b44e124ac4fa570926c64a2e0a406469713d6493db5a0a4f6ba3049712ecd958b32025b48e9e28c2ce136f89d2c5,
  0x53497c05494e444d092cd927e8272cc84a6c8f05166314b9d56124c8cd05ca3a78a330666dcc4ca1264d74
    ]) (by decide +kernel))
    (br 163
     (chk 8 4 2 1 5 14 (p512 [
  0xb4b9255b4cd312a0a2c92b122a6da69dde9622a7f5ed572da2b9838a963a31fa2ce136b5fcac3f946425010b184a4b55064af477c1b27413d8299ed2e15e9713,
  0x6ad3b5bd4908fa315622a6464ed2f0d05899259b26c1c253baaa8218e54c049dc85a63244dc24b333647252524a6d292aaa908fda08b14543d93c84a5269a821,
  0x48d3d25c14c91aaa57c1d7469dac669fa8285ec54fd324cda4d049eaaa16d4d9674991b264b893ac52f64eba2
     ]) (by decide +kernel))
     (chk 9 6 3 3 5 17 (p512 [
  0x9d829f1fa7a9624c92a45890b053e25c5c1f4a9b98939eb7364e2e1ec8b4af37971232b87e9ea534f88b8aeb12647b0fdcfa7d361947b18a7eb04c951eadf67f,
  0x234553ef5238c9222f5494a7a4aa594f193411f6ee3249919341494ae5cd2b5b9013262f970c94d8a6948c52c4c9b98b1324f52229fbfdbda64844961a484fd4,
  0x4d4326e6a7c8dea5763d7e204a48b380b24298570fcf6398570fd66f50c90b3b9bd4aebf48e9645445a229188b529970d25764c04a58aaa35924c8b326c7e203,
  0x4af6f22b9f598a08aec910560ac45aa7d362c43de7ca30a659925cf9477f24a1eca321292dfdeb8353e461929b53cb794164834ab2c93049907d64933557ea46,
  0x53d5354d8c94d6e755101aa90124a424851158b4c40536518212f56299b6d34eef23bf83b9013357abf22e278302b9f4a9c1905898a6203412850516a9f3d850,
  0x6426971311e1dc918ee29c04f54d901434772d94914984bd42daaa7a99a4c9af31593013d8c90262991d163254b2966491c4e96b325fabf9583255980a4b4912,
  0x29629082fb147da8c45acdea32efb5ce034b20288893d256d409114f87ab24b1b988ed6449eb29ec44992229aa5ec9276b1bfb4c4d52f5f9212023161b2f445f,
  0x80d05923f44a5ea49cc525e81136bd808e2c97d880d0440516fb23dcc494fb135b9b2612c3b478e72f4ed3649480a65464a5351096496219b6d5ecbd3b3dafc6,
  0x3248d25290a0486a7ac9cbca4a4a4693c4857a6723c4be0216b01247268b2224bd255e9ec2c52731499668c97e89527ed6a31011c4
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_6 : ClosedState 218 (0x2000000000000008000200002000000000000000000000000000000, 0x200800001fff40000a000000000000000000000) :=
  (br 173
   (br 155
    (chk 9 6 3 3 5 18 (p512 [
  0x10fb5ea221ed42cd9a89ea631130c88bf4b75b482ab24156fd5cd6d659458ad6b2c4488a4aca965d1c7424afd54a2286a0aa592511c84a4aa325d9b3530f06cf,
  0x6cbd30d8a182f531ecd0cd4c6b28ea82508cd4d986c518b0158c5c446b2111acb4488b258218a4cd651d6682df1d3dc45052b288a1a59d95fa2ca8ebf46096ad,
  0x82a2213292e26027ed958a52ccd1ea7d9ae0cd68fd33622625415082f63afd5449f50536444bd5991d080d45822d59a7ec444c8b664a845047f27e221fd8150a,
  0xbf4a516a5adfb115450527217a577eaa341089a0a0ab780868a131130341042487336235941712be8bd505fb6b13d4e63a544fd4168373212475ea3f57b6d0c9,
  0xefd0fd3fc158a285b114263a8c9e8c0e4eb2d2b4c59b5e13a992950efd808a12f56d0f54f602d32ae7ab34a09eab2ab282a7afd5bdac416daa89a6174595554c,
  0x23f50123a88ce5252033162d944c5097a96d4c47d2bb1d30da24246b2227d2959b351a6889094749ec4434c7a932c12bb444f8992c4b52bb344c902649465050,
  0x10f130123a4741870d21a7eb46de3f52bb0c44a89fa63af48ecc58a474415f68ea136f2a37180d647a8fd24a7eabb1d4160
    ]) (by decide +kernel))
    (br 75
     (chk 9 4 2 2 5 17 (p512 [
  0xda0a8996ad1325fa0c15fa0afd445098e85a982d132505868c93f46895188942a30d164a0a9b809092d47115afd12a8d1fa86a0a52ca141612b5a8c82a6d9acf,
  0xc9d325fa213157a87aa0ab12124ca759a16a84bd47aa0a41541b69a6b1445a234cf516a689ea992b2505a6c91a2a580ca43ed353060a27a3dbecb517a9907b7,
  0x32192fd344d31fa84a62994e683012d669a1216aa0a1282b062a25ed134d311a298a829086e0232a82abaa09a70121315202416124c87b2cd6a1b13f6b66c743,
  0xbecc94155db2ae234c69d95318885e962cd1fc9ca223f65e34d62d11364f962a4c26b20c997a22fd4145654790a229cb44424d33aa96828aea1269a0a75d1bd5,
  0x1a71113669d645f8d1242f5549a747226505fa1f731608b3192a15d4b6a0ab12759a444a3c243f53988a8efb09ca12c936a934b7ac549089b3ee5e2c417b4766,
  0x20b5117ed3
     ]) (by decide +kernel))
     (br 105
      (chk 8 5 2 2 5 16 (p512 [
  0x5afc80b3426602b1988bf26a9599ac54353d2c5018e9492e482c543f682b4901c1cc480a82669a220266b151dc496ba8ce5211a3291312638980ad2a8ac6b311,
  0x6289162609132980aa44356260d47809011fa7aca5f6554b19287eca683212d27d8bd3467213efb9a9735a5555c56522b2b505294870218aa917b3d17a68901b,
  0x6580ce450a0a7a8c2a9664a84f514258a72649eb01638cd1fe4ea02f5285a32908726c689929ac3498a531507162a529d22a94a25ea08660d9492a2b1d29f412,
  0xac963312e2b596e2f54b3d68e2f6822e47fbec8ea829998c042b2bd53d925251d14a5a9326497a98942c57a8564bd2c58b0d688aca82bd524f5169565413157b,
  0x5eb14294ff8e947928cd51d6207250a1aabb1682d1282179f61927dbd4d1
      ]) (by decide +kernel))
      (br 125
       (chk 8 7 4 4 5 17 (p512 [
  0xfb24d12647e90a10a3b98d9a6891561d24bd09ad1d7a3f9ed8e8f24a97911519214349ea5ec52a463cd5a22247f31425ec131d35628c58aa8c4bd8a9a9edea9f,
  0x6784ad42a5ea50972c76199a18a7f1522a58a5cbf42c592468becd1622b9ea52b1d46870c9519862a511434bd15251b45fa22a2a5621ad4aa333d9a11536ae63,
  0x52808a9486ca306823f454c55866690d213354a5014c8cd305290cd86d44a958c443c8fd4285897cbf22e589fdea0da589d4cd88a94314b911794a42324179fc,
  0x4cc244698acd24a488c35f9dc629a21ed2f0cd80a0a62d2463953651fa7f648cd31d620fe84b15014ca843f83f5932f62a2a314d12c56f4865218ec59abd4689,
  0x414a0a0afd1fa
       ]) (by decide +kernel))
       (br 165
        (chk 8 4 2 1 4 14 (p512 [
  0x690ec7c15466551d1629790dacd44b8a2a58db428e7f1dca3e5c5adbcb6c325221292c5ea2b6d3d6633482b14c99a88aaa468a8c989318a98ac11465fb356ef5,
  0xa32ce12588dc86a4a7fd3d9a2fc8697ac519a3b98a18ac956542a32ce03650629828296d864a42f14b014248092f225fa5898ac91fa6193262992588cd94ad44,
  0x809fa28d8ac782d241fcc753d7e618628fe7b4f88e5b858a0223b043d8fe6759af46287f98ec5454c10c19498aa12f5fa11ca0a92152a192a1aa313a62a2a868,
  0x4c58a3f4bf566123f61a2eb595c497d0602324a0a247fb14b88a57e87b62c045fab309508cf18b092c51318a7ec04ee44c6898ab51664848ecd1fa7fab30922a,
  0x12940480a523714682a26809fe59d0431e034f19259c5c2fd0144d4645d2f4d56709159678d1
        ]) (by decide +kernel))
        (chk 9 10 5 6 5 15 (p512 [
  0xfc5eaa17e434c782b343360ad10f67f96e97a62fd16a64a1a44d317e93582c547e8fd19b1d1fb3150ca4628cd6491521a8ab265e19aa19483db14d19cc068373,
  0x6aa32a29aacd8e203051354bd46bf1015fad4909fa31d925a84860a649fb2f4d57ed126a4d5924d5a35950d67911438c97fc24bda4297a6a3f46390190dc5355,
  0x150b366a267ac242de3a4256db2dacb8a534f238c93f4598f66713e4bcf7130c297a430110153d9a4054f2c582424cd53d3af55f89f68c7f53c7aad6a89fa436,
  0x30d31494b119a97a0a92c042c501a4ca4ee25262bf535345052aab2a0a8a98b0120289c76af41192b7a2a344b7136c514268a12a360862d74c144dfa26494b05,
  0x498a032f48498c25ea1fca3334c7524bd2cc5665e9ea4afd263092425a9fb118b913494929f492b14f59ad543245ba4ac54a5fa304fd688c53452f1636544602,
  0x4372f53cf668c8aa02b3438430d642a8d3ec7036414fd0dd363b95940509988a59287ec4461cf459612426032521230dfb21a39214c49e9755bf4701978d157,
  0x6ce63d4c544cd11ea73beb345a9fa3f59e8090116a5b44566322cd4f92540642a31a29093e121809ed1342868b15018884a93f2b486ca4bd3553deac12022c44,
  0xb768b147a8f542a2b09166438f605e67a
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 148
    (br 167
     (chk 8 5 2 2 5 14 (p512 [
  0x6cf13d7e94bb989ebf62221266c1484a852511180ceda224aa11937ed655231492a034b19223cb768b4d092fa8b9a282b35ea19a84a845c4cd7ea0a58bd5676f,
  0x2c7addd3d45d5769957115829533b109b0d2d7e7f0a1688829114ee0298b44415a32b6084589b45646a966845bed3b325fa3f4a322d3d4c52312b829fac93456,
  0x76a30b13ba2238a6c699a254a2eb71a64ecf52577755e0a9ebfcab9059da96bf043b1cb7c3a463d56649da224b6148c344957aa02aeddd3ba592352e7a4acd15,
  0x34cc9334b10b161dea88a
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0x134792aa4335279eb06460a530dfa68db48ac9d111596494763bd4638b17aa93257d8a1324d1292f5988fd3253b474b59933119a7ea03250fd496dea3bee837f,
  0xe5f69dc946298e484cd7a9fa42468c04fd9e95d51cc70a8db606439eaa4b069da8ebf9289ebd52542417e734d9664f4c5494f55193d4959e49cf54bb343d59a2,
  0xcfa4bec525472cc9cb1e0a18ac72dc33612c923a8499e3254d5b8c533c8eb5a588ebf50530e506d7031fb495f87ad1da62c5770f5bba6269a92a1202a4b1467a,
  0x142fd345723d47ab4cfd121445fb0118a82aca80869b45eb6d9e889454acbd6621fa3f58f733225b4b6a870f470a9485fa82993889275b4d3344b17adbc5cdfa,
  0xa594b73d559a4ad69661d5d296a9177c2ada7f185525ea314b11ea7eda6db4769898bf5050b6b34c182ac47e8828c9c19fd4750b16832b1a2594d12b262bd6da,
  0x9a9b31d8a324cd6791ee6334c12126099afd4b860e0d472066098ed1324526da5cb357e4f4cd344639fb491ea275fa62b241878351dfa68afc7e89d544c55c9e,
  0xd4d11875ac15ea1faa5b4d05444a5a92f59edbc7ea468289da3a7fd2d05a49091ecb334480b2662cf18a5c8c960864bf58e285036883fa6cb311659b1cc10609,
  0xaecc757491a23f4cd3fc7ea969649d6565e463060a4459220268ac34b576622c419afd2fe96ab8d1655a70124682db445d6b669fb497acf48e91da5890b360a2,
  0x296c129a52dea98b44fe07fc76ca0c92bbf68291c051145416351b59a259646f5068d44bf588cd11ab780c17062c48bc8cd1303054847e8f64d87ed2d053fc04,
  0x10145cd1282a58d15cafc80b24212a8d2ed68baae5d683912836517e2fc91c5c5c52358b45ea29681c04f5296a91fa3f602a0a62c9
     ]) (by decide +kernel))
    )
    (br 144
     (br 158
      (chk 7 4 2 2 4 13 (p512 [
  0x94dd552843f551a6a469abec3f6969bc959acf147689920c345d6ea8bd5821115aa8c4b99242525678b54fa6d9ab117245d2513e7f96e45c5f35e0d473ee02d3,
  0x118229ab8af51d4d9fb6d2ca89a6e49577648c1495425c491c74c95aadca8884c45fa4263a3f66a32425eaa9b8c942bf455dfb352dd6a3f489c44a1143255194,
  0x29242542c92122eb7355e9a334fd3d6e35
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 17 (p512 [
  0x72770548caaaca9da4ad330e2fcb5aac4e021a72b22630ca35256e4d8cd20289b45530d0d16399a4eda72558892dfcb4a57511a28ba12213652c69292c05eb47,
  0xb31f68b1f692a6d7a3ed3709b7dd46223ec929f75115301415429db36decf109549fa16584d54c33462642505958a490566d942f4b5526127e9ecc3929594bd7,
  0x115945993b51a22548b3222a327480aa53b64bf4526a2868b29ccb54157a9d85baf53b2929dd44a1445a23f45496a5ba0b015453564b0418d4d5a92e4d96e25c,
  0x916586978f21292e04414172fd137d88eb0445a12cdbf82f6cb7f44d6a3f583a5d242a59aa111da5a4b3b0a9609928295526d9a7e9833466f57809492dd35325,
  0x926c68c26ef931837ea6a82d2c4ee1aa910d95afe53535899359891d4d542564a920a2a5377b52df6cd1f6c1a6b25a88fd19abf175266c37726e5fd2c7d87bbd,
  0x9c74c1d5e6e1ad0934626b70aba930d26289cd48496e5ac159a1664361261c4c89a9a1177f44c5edb6f65de96fb307377e98326afd41577928bbb447e8fb6095,
  0x5e89a76fd54592a92968ba7225efe7d85f09b5cd3e649fe57c1b4c2ee32757551a339604fe17c9f2466995f065242fd827ad56de2e2b2a0a992cb491555cede6,
  0x7eb256a2fc65d7e5893e5766a6c5097e5a8919fa7fa6d7a439230cd4daf43456a4bc754a21260a6c5f96b1d4c84bc8c60afcb2bec5fe467dded625bd83155b2a,
  0x93a85212a14ed922d45d3ec8125e8b942c94c91710a5e94245bec292b58ecdc9dc954afd0b3648ff1a264a143463a971f739608aaaa2c117a52a12d123a52bf4,
  0xc1495091fe528a531d32d117a92a9ac90cd4084266e7d97f595e90e25c51
      ]) (by decide +kernel))
     )
     (br 163
      (br 149
       (chk 8 5 2 2 4 16 (p512 [
  0xaaf70940d9a222a4e3d5712f0329aa4b0492aa5a2cf29669952ac90d689826490d92860d24b0a9293c44a49625b96a1834958622cd0f6c917588a4a86b458b41,
  0xa5a2b120a1f69b2cc7d966c7162628fbb8aa4326ca2d5628aafe1325166c3899325f64b893cf6b23ec9752d522d49e8bd92a6cb35fa744464e62a922aa25cb35,
  0x5661349149456136d187135fb14669a65f87da0a93d25ea105a49814bd773254bac94954bd43d8fb4152ea5b36121f65fd253d34ca88fb1f4bf4d9a6b51f686a,
  0xaabd4fd20a565f661a245ea962f59a64c248482f4a94aa6cc77d861937116993da5854581
       ]) (by decide +kernel))
       (chk 9 5 3 2 5 17 (p512 [
  0x56ee4d4c69a339406debda5939554598fd6389ca4b6560555a5e1c0fc87598f652d8730d9e31cb561cc32a5629725e63aff263450116f9cd942db4b9cac67713,
  0x3699f91b585899284aef656be96a0c9552fb0c356925344c75f85d4e4b51fac30be439868b4b9552cc84a02b7b34c510158592a92829c8d14e501b6aaa3156d5,
  0xa4880b4e4a7e9259aebc24a9ae06c33db594b405234445eab2939ea4d4cd546fe4d6975521a33646939270bf86a472f647465d6d7492aa9a87fbf880d85750f5,
  0x63c1eb25c3ebe96525252da4970a8093517b2d53651c945ed899cd259a21264c957f910bd3d589325395064b9f05ed94f505e9ea6d33e13915064a606937f189,
  0x15ac8cb6bf4b4c9e923d480aaa19a6d4e60b655be4a44466cd55121a6889b918fe1eb1593d2406d7a26e927ac949a98697b3efe9e8b6a4f611470915133e4b77,
  0x3936b1059a9365848d19dd557e41433d3620ac52a546cd918b113baaa0a4eeca4ecf5b0905a8c05a63258152683252da4466a939ea644c8cbc4b9223fad22f4d,
  0xb18baf6cd2da334a3aead2d118a5751729966f51470d9ec8c31cfd9392748ecaab8bdd64b0c9c97bf505a4880d24c52db351462cd9354c8e1b410b7c260a4046,
  0x2bf182809014564ec3a1a9ac145960297a6ad3326162868d346c04626027ab275d5a860b26f5284bd92e5190d58a5ecd84880a22b8c550d64d898b905689270,
  0x17512f80a1288a1a9aa5c4261a97a
       ]) (by decide +kernel))
      )
      (br 183
       (br 125
        (chk 8 5 2 2 5 16 (p512 [
  0xccc55e942cf9e8b140517435050aef59ccbc7e91517e97b4c8898250a8cae2b4bf26ec11faa93f9151fc9caea9290197a6c80a2aa3119394154b3fc7ecbee741,
  0x8a64b0482ab2d30f65254f58b36222dab12a25b7138fb9959b2959444b2b149d7ace430454982bd8087ec0484b14cbe4c458c93fee652726571fa6299a6489b5,
  0x18a9f30d7ab2901415433dacc9ca48bbcf411a8dfa18ab2c04f56986a6b22c69b511a6544bb8ad68cf536fd09b33c4f937017ee3727110b1425054369a3442c5,
  0xcd3157a7aa934d14d4169e8485e9ea62d34a6a2e0857ed3571a49097ae4c2cad380a124258b6b9e8cf4064b3709f34612808a795abd2a4
        ]) (by decide +kernel))
        (br 137
         (chk 8 5 3 3 6 13 (p512 [
  0x8847c7a8d9b370bd525a2809094044f992b330c34692a318a68aa5fa2b29dc04a4c25952a2405097e91664af58211d809a3871527e8fd9ac244d61264c959b4b,
  0x7cbf305fa61c42587809a39b068c150d4756a61dfb1118a7e9273f6038fc98bf27aa8a1245b44a8d74a8b1e5190962cd4aed96e6080e3d169f2fc4f6928eacc6,
  0x9f3454619c975982169a9f25d16cd111315822e626a84ad4c34bbf45994661b059218292a5efd4057e27c84aba97202bf66d54a8a026481191661b44c96084ba,
  0x51d4493c4419da2648d15252e25d1709139888c95e8a8a729aaf53bb092f42535b6b044ca12688ce24a
         ]) (by decide +kernel))
         (br 191
          (chk 8 5 2 2 5 15 (p512 [
  0xac9793a7759023ac9ea92a768780b4c4266e276fd8a9955ac556b284ae6b2e0d051a61ad73518f64b96b59c9c93cec5f94964cbe025d5050bf8abf411b364b41,
  0x443f6d692d94849657eaa2426db55c1cdc5859545e222c43d5814766e58c467a8a84fa6e8bc445a63a889254df0682dad3b23a9eaca284b288cb4e0f12a88531,
  0x8ed652719acf146679865eb144621a9ad652723a25d66bdd59114d517b98fd47462c5cf524f71c98fd4252716286a027ead33d24a5656240cc9344c16195980d,
  0x2529ea4a4b3b202b9a93831354064acf10d4966a870c180a132f13e2964a4966a4065e5ce2e34486cd4425018ec9707551493d67a26dfa519524d49ad6505608,
  0x4f535435
          ]) (by decide +kernel))
          (br 185
           (chk 8 5 3 2 4 14 (p512 [
  0x34f23a868f52136153d5d54602444ae9eaa7c04b6d44a8adb396295132505212a7c059e15d80a231d5b42a622a8d3eca44493d44a8b3e6a16554706aec068337,
  0xd4a694997a6ab526afd84d2c84aa24ed391362c8bf59adc9dbfc4547f93b26034115133c50ade02baa22344f55d64e9e90121b412a28086999b013d60abacee7,
  0xd105aaf69f459464bd7ecd80c14868f549c2bb39a4cee024ec68ad28ac3452555aea2f01a890141480c5cb2a6b5d9eb4c1930197a6a27ad127701202cabd6724,
  0x24ef540468a732f2024f66abf109336925451161cd18689da9b5d29a
           ]) (by decide +kernel))
           (chk 9 6 3 3 5 21 (p512 [
  0x197ef510e4053e7a986531ea819255b4fd8a99eb3a58b4853a593701202cf0cd34c29ad74b26e02baa231d105809924041f66901414436990522b1d7ace6774f,
  0x24250133e0aa08809119ea0afd5a44f4d1a8cb37e9a6239bdad7e50450592829014f9a66797f031018ea82bd2a230f494150380cdcb8ce4087771176495cb75,
  0x7ec1484b0a28d052dc8f8089eab2b5182a16784f33d9a2307a93c8f5b88f21c4626c532029288c16ebd80d94fed340ed6404ac8a6f510ef634c9bacc9ea837b2,
  0x8975a9165ad470d17b2566b3c7fa4aba9fa93880ad431582b733c7b32467acc544fd88a6e6e1fcfd04e9fd658088c9e9fe9b6985ac04629a25e9ea3d5433d212,
  0xe33afd62418236bf707551fb61acc0536c520234692888a8b44a4ab2b08971eca393959a8c0582445495b41825a99349aca964467b0126b257e9092a4b322c88,
  0x45018298f64a8c4f501519ec54b4c888d31ee023f67a84afcd62bb8521242692c9ad62238364c769cbd484c94525ea9294184911507275111d5f88b4f985524a,
  0xa22dd513fb060a5348e98266acca3109a6ab3512067a97a4b89727ca6d32a27e966a9a5c04c18fe7e857212c0d5549a88b70f560912b53243d48950622435824,
  0x5b9172dca50d78f47850e0c6b4fc759a545655c4aad64535117e96160f0f9302727caca8cb37e8bd264b127da76b23a554aad86b3415f88e9acaca3b8d24e5ea,
  0x649513f493a3ad317a88a3aa10be1ff1ec9024692b588a9a6484facafd545ea84a723f63b591eab16087912e5997c1af1e9f2821ed655055d426b255703491fa,
  0x44454536d1324445eac134c488f51af4dc256acd04451d5a9ae7a58893d556117a8ecf493ac427cb62189bb5b26d3688a4d64c79664ea133d
           ]) (by decide +kernel))
          )
         )
        )
       )
       (br 193
        (br 75
         (chk 8 5 2 2 6 13 (p512 [
  0x1c8c689fa3da9491bfd3e5cc7f9167e93ea931d0e09c5a8ce4382c1b8ea669ac648fd4f8ee7b0ee54475425a29b23a88a9a11dc3ad4d19b91d4befe82a2d9f01,
  0xeb7f3fc54a485ed45157e8298f6cd127669930595b3c4dcb168a2a648d11157e90568b044f92a4e962cd3d89f45c4c525314bccdb9a6e3449952d1e2f9fe49c5,
  0xd132464b04cd34c7a97e7f1161930922dea222cd3d47eb265622efe425310fd608445eac33f50964cac2470930d
         ]) (by decide +kernel))
         (br 103
          (chk 8 4 2 2 5 15 (p512 [
  0xbb367a222cdb28c9aa266a6d271575a8b53462250a8c284c941551609874252566a2e022b3775acb5d34aba9288d448990db5a4b65088b45654d55742cf5fb37,
  0x49b16d68c349f0d126e038751c8ca4a2680a4a4c497a0228d6373aa880a8d2591dfc5cd5752482b05a28897355d774959a3045f96e519094351360b444456aa,
  0x8c9c86722e5692a26cd07f13661cad575f898bf50123aa69fa809134059282c2498a3a9ae1c9aa7a4e602d1b9d543d9924c54d4be0220a3453e8b30e574b068a,
  0x13e45b0ed1404c92022569b5fb0ec10c186a
          ]) (by decide +kernel))
          (br 128
           (chk 9 5 3 3 5 19 (p512 [
  0x4846a322c1ec875f8ee9b1469f2d28488493323aeaa223c62e8d9377262a8a9257551a0a6f6b26e8aabaa8b3e2cb2740ed21a64da7c8fbbd66fe16ec91ee2657,
  0x92bf08e2a4d32d6a5a8d7e40d1e992ca28cc1b58e62faee16d1e45adc91845a7ab52fcd614b5a97e6bb988b298b9c8c5d2449ebf45b85334ee7494da7e6e34c6,
  0x889529943821cff6996cc72465a92393a8d3e29288992b54582a3492821b97cd6a31a2818fd33a6c8b5b8b52c435a3cb59629b1096296b23cb591f495e946115,
  0x6cb6b0bd4f8bf579badc4f8b9a7cc7ab8f7131315f9fe2f8ee31d2f3fcc9246978952f9fe99358ff16291a5e24703338f6bf25e774d850b14cd28c98a5ec90c5,
  0xeee4dc3ba069f2b2a4a4a87b58588be875dc3f262c794a82a469fabdfc48c2352a5f282b2afd4634d0e11a8296b493f53e458d31e45f29a2d6cb730b19ea9a53,
  0xf4e69b4f852a0a9f458d3234474a55aa7c40a464e86728d4a44afc5fb0447982c954cdc2497e3ba061dd36458bf31d0e2f4774f9231a317e4664c0d1131c47b4,
  0x722d59a0f3f45aa8298a0b27519369f25e48c7b4bd7e4f98e871055053e8b162258f65f92518f7745d6b4785ead68f4d840afc9531d0e11a939faa32f45456b3,
  0x2d41857e8296a4b1ec19a4e91ad12f8ee7fac469b248ba5e2f9fe99042cbcce698ee7f848afea266a6c246a90f5316068d1
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 18 (p512 [
  0x6f092e70d4da8c4e8c90bd4f992aaad61248828d6a64ac464917519a7777a884cdd31ab9ad9a524b9334c929a5fc9fb5881c46ca14acd40d27ac91198b15fb3d,
  0x9550b0454539565a217ed65feba4c5118ab4dea2265cdcd3721a7a90d3d6fe3d66ed32925250558b059244ca5937928c52c5ea2c5152561ab51114c5397aa442,
  0x7588939092a0aaaa6ca3849a6899032ee7f44e1ab55891d0889ed621775ae6ec582aaa53697091233450922284c5c4e5039bd656a1fc4aadb73213375f884cdc,
  0x9287e96331109b9c8d050f598a46262f54349899286c26e62fd23abd54a0ad725bf8c316e525731adfac9116cd89c542dcab96eb5849a62725ecde1a16b0934d,
  0x9ea7e9a62ea62ada4e69669bd4fd4c43f66341416924e484aa25cada699fb31151849fb0daa897c245a9fb052964452f54a0a536b2c91554159a7e8c961afe56,
  0x116ac90c13250998a22426927fbfbd417f31294b94263a86852afcc995a22525319b889cac88b2737a0bf491909414bd525a25c869c1592204a545d417ec94a5,
  0xaa3b095250520a4158e4d6131307144d37207238482d612889a30d16b132133135b3482b24648b5c751725684db6e64454d5b573207652caa6dde6e20466a4f1,
  0x273032f49
           ]) (by decide +kernel))
          )
         )
        )
        (br 213
         (br 203
          (chk 8 5 3 3 4 20 (p512 [
  0xdacd51679350fb4bcbd36192a8cc51d41497a3a8be4c62c8eee9ddfc11551c24d133e82d46464548aa62cf9792f4d491bfd2b26a619671d2e731cd8d144e7757,
  0x4909404b721ab6a0305202c9b991d14b61946b9c14c98990d19b179188aa3c51936ff24a98a5ecf7dddc63931263495185f599012467b2468ba8cfe26aa326ac,
  0x170fe33cfb1ed1d628b6c359f54c8c4b8a13d5472f5f86b0631ad827e9fc3599e8712335896a35b8fb334bf13582bfc4a91d4559f2f4ddcd8f1a2187094460a6,
  0x891a2f513f6931516a7d8676494a8ba5e31c66a94c946b1417d8ab2a649ca227f8a4c3501848654c891d45a298b3c3fe124e52325d824d4f5549317e9fd46475,
  0xb2db5613ed2b07f12f7d901a5b3d2e48c4e97c19287809fc66b3c9ad2d661ea66
          ]) (by decide +kernel))
          (chk 9 6 3 3 4 17 (p512 [
  0x7901446629589bdae4abf22226f11536021876b16db2aa34967bec41622a89014ee4a4466ac9192344c98897724557a68ac9eca5a4ec122292a8d3162cf5fa7f,
  0xa29384fbd41b3ec3090a5fb14a5af7273dc04c3638a12d44d9865b222608c129286a4a2f612b5a8b3c898b5d6555545251138ea774b5ac0421cb72cb6b808136,
  0x3d9394ecaaa6ef51512966e7da0ac54dc047aa926795149c86d243da66029ab258218a2feb5ac5a33d16e939664dc045ae023fc8090d68da6a2a981909344326,
  0xc95ea3ecbf4144d9465bcf4ae89584a622c450a95172dc4d9f62fcf58af513a2dc49524ff7a8d11575b61a445a26b12c35a629bafef55187fb444a89f68b1527,
  0x547372128aa024047ea02a8c76ee4c501b59654ed77bfc9486a4a2dc546eebd901b9af416bacac67a67a034955c62c45a24acbd40557649a549c9eb148bc0480,
  0x908a9877b98a4644498dae6a737ddfca6a6a3f6ca235278089f14ce62e751594624335f765b5aa2734d96640551345090b766d5c2d6ca9aaa311152689139aa8,
  0x470d16d6723095668cd3d986082ded36cd262fda48959ed3221cc323cce39bec22a15980d258aa391882c265e2130548e6a4d55d30cd19893525e82a47492029,
  0x1a33897d249ac4c8e5257e24f1d53482ddcaecbeaa474c91fea6a5f0114313a5dcc4b826d2f096690d68cac1c61268848d44c52dc3761c3393e4382e020d1325,
  0x2cc84d9459c04c39093f692b6861e1d09aadec30d2ea5ada98ddc80a
          ]) (by decide +kernel))
         )
         (br 203
          (br 171
           (chk 7 3 2 2 4 14 (p512 [
  0x94444269a294c94165f012133167dcc5c90580991678a897180c8f1e544a8c045faeb3126341bfcec9796d58677131a6454be34c34d6e43e6cfe12f64dcd9f2b,
  0xb8c050d10e3599f7f292989311ea82a1c98cbe2a1fe97c255d9e9314f43d8c79f20654a8c4c5356490d2a58a22e7a8708edd5715360282a7ab73f8336470
           ]) (by decide +kernel))
           (br 191
            (chk 8 4 2 2 5 15 (p512 [
  0x931ec93f8d15459e454fd2a280951c4882a1d927f2027eb3e9f3b136698fd4045733e765253d22e8f22ea4a7a919fc91b3efa23d1140c97b3c26da64b9feef93,
  0x4e202c1424fdaa88eda5a73d2027da8284880993033053da4c8cfe4d5312635123a596629ad54849f72318a68901978c998d259f73282899058a9552a2b2a034,
  0xa32cc2a6d28ad3c556627da262fc52992fd415138a9090fdaacc5139e8fd525510c53f6828edd505105a8cd48a977a8c4ca8a
            ]) (by decide +kernel))
            (br 187
             (chk 8 4 2 2 4 13 (p512 [
  0xc595f6cd93d4bc609fa2dc9b28c8f0512b222994bbeee660511151c69fa97c98a92cc1928b84a027ddcc304b55b92e404fda69093ee5ebd24a98a024bc0e96cf,
  0x55010d79368ca5e6da6535112125758269cf6565b50148c3d55d82a462ab17699157ecf427a7ace531b68a5326034bb993d4e4b14550109cdcd8a8aa02b5899f,
  0x66cf6e695bfca0a62688d158a1219244c54c57a84bc54b72c4a31469588a3c4962a3f56d20a2dd654ac445198b03b993d8997c5489bc99232f50314d012ce962,
  0x254b328c84863c5498a12
             ]) (by decide +kernel))
             (chk 9 5 2 2 5 16 (p512 [
  0x91d688c6a224ca8d9a324978fefb415fa9b04bd930112f80a6282bf4414c99e93d52d0580b44b640486a124ae96c94b897c04951013693234542977da2d9f73,
  0x440e028992386c2480a64b698281b4428c77668b568901202324feb52dacc28cbf273015ab0e40da27b13d6490914b0126b31a58b782bf4689fa04d7efb0c98,
  0x518872dd17132026894d4d4c940612202b1474a6acac94d4c5202d11426893a16d1651a46b76094d4d462d94a4b25fa45c5b4f59cd347dd95a73d3f90d139aec,
  0x860c056f052aac690328c7b276c916562bd6464566a5456d404a4d9480aa27de4662bf2023d5014396e6890149d358b8b2d24b2a9b01c7d2c276fd0eed10c6a9,
  0x692af548807cfb8ba3cbf5ab34988c926cbf6296efd9e843c05511ea53523808d3255013f592405a2a321a80a2a958fb5253b4d52b7f90928ca4a02c9202c143,
  0x2d6d255ea1ea1447d2a4d2b12959aa31f622622444fb5294944d92fd8a94912a5ca3cbf1a30308b3ed6d7a88b68b044beba7da2ed319b255ea8487aac4bfcf8b,
  0xb21a828be5753b48e925c92b4c5fa3fc7b89882ada8f2cc5f11e9719abf10941566699094b93b45d1e324b923d16c710e2cc8f25cf63248f458c92c536910bf5,
  0xfd2b2ca82a022cb159191569880a0b1533d7f3b292455015a6469de6c649827aa7282a125b4fd324699fb753f9133ec5745d23809654c4b310132677133ed9f4,
  0x9b31c67b
             ]) (by decide +kernel))
            )
           )
          )
          (br 81
           (chk 9 6 3 3 5 16 (p512 [
  0x248d953d7ea124053d55d9b6b1666888e9a37386c8e22296d11a2c127a80a0acd50cdca5ad640480c8d6b2477f81901346762928191559b3466c1491c054325,
  0xa129a8a1405358294914f4262a13b35936c53463a9ec0535918aec04d1426637f1fa2cd31668fd6494d48da210d4c56ecdab87ea7365545092133d27aabb442,
  0x664f905689052129ec552f0db0e19c64a9a9da966b05adccd64d8cd8eaa4abae69ea0ad1a78a4b3e97c25114149912f80b44b2a76404ca2a3018ad3e1b2312f8,
  0xc048099b05a591c1a32f4f480d2d92212c927688b3482a22d128626970d122709b9a9e4752f808d123aaca9e9dcc5354beaa4245ce132f53d0182afc8a86b26d,
  0x1a31325e9aa9f0520a20a93c069625e61c5ac9e9682c043060b0db984361213f0568dcc202b5649a260e1e265b04262b012770db9901212405825259b7382852,
  0x101
           ]) (by decide +kernel))
           (chk 9 6 3 3 6 15 (p512 [
  0x1ecd8abec4bee625e88dcdf603e968284767aa5dcd939bc0516454a493d2fd1d7e992c10da45af6488a9295fa4ab346882c52246dec8b4259a23aa97ec053697,
  0x659226b1d4ad0320a4f499415fa9ab05a221a8292f52d057eb05862dab516ad119b053f431888cf52b6493582a2b0d1fa8285ebf50d416a24dc959e8a6aee427,
  0x4e473688c5105689fb3d1fb4b17a50cbd824bd35345529f7da2c8e881ae47d4c827d7afd4ac4e8634f97b4ecc186cd42d6e6bdc9d9a2024ad87a4ad47ea0680a,
  0x83ec90b32dd6a13f6bab8c92a2b2ad482a448ec046257361f36bfd5c16cd1a2ab84960ad121cb6a19b85ecbd1509d23c879791aa522a1dca966a847e94944501,
  0x92f61c86a0242480992c1276e67ec145b93b1a28acac17967015a9051a298adcc360d2cb6314fd1829283caf511255a2b28c512a9ec750580ad415c8f5a8b760,
  0x3ab4bf2c4588f26497e5692498a469badcbd97e4956e4e96255c9ba5efd868ad9ab343f6ca336223c8cd3f52f648454c17e9a266a7d7ea939a6c95880dcd2582,
  0xcd5999cbfb46554a6735f9ec1cd0560951445313444bdf6c1292b28b3a7d2dfac31f6445012f6ca43482939524959ea02d120ac92a28a97ac99529dbf5823440,
  0x6a7f1a23f4c91ad6a17ecd3b9152d40d34f5fa46b9b350e671a27e92b4d4bd29a58b456a3f606668c1275a314ce62549905d3fa0680b44254cecd5987e982b50,
  0x1dc8493c3f551345921e4bf414828f25f8ec53502329ac4f51a3489184b25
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
private theorem sub_7 : ClosedState 218 (0x2000000000020008800000002000000000000000000000000000000, 0xa00001fff400002000000000000000000000) :=
  (br 139
   (chk 8 4 2 2 5 13 (p512 [
  0xc504f95188f638936682360258a42c90da63b1405b356a3f4c71ea909facd0c52de6da35f85097e5a9fa66e6cafad7ab15f2fd3dcd89d27ac57e88f66a8d3733,
  0xfe92bd45b423b5a4b2d0fe47a8536485014b5f6cd2024a47dd048d7a8a5ca6e63165a1ac2853e5faf5733ec335ea96ca64227c438febf2c32d19262986bd84b1,
  0x8689202b313557c509fd36c1182b9a227a848e6cc1c74889eb4180868bd4f94452d62bf42fcb53f6d690a4a212b1404c5202bf889294d4c5968c548509057278,
  0xf54044c9
   ]) (by decide +kernel))
   (chk 9 6 3 3 6 16 (p512 [
  0x4311c7ad78918e1531190a4a4460b65062c3511beb13417e868a1b29444b6ab2fd1fa424b2bf652ace6c82ab22cafd88a4b6b082c85116899a1a71162cd65afb,
  0xd4a98898e3346698e4fbd482af64a152f52f4688b1305ea5ead44a5ea4cd7ac71117c9a263911a18ff505529ab345057a7a886a4ab188b4e422fb292f4679212,
  0x4373623b594f6d75f07c90e9b2ded66991d5f6befd959111862d31155d714a5370913d142f74dc04f52d667993157c9db6429ebf4d1b4c68da695b35ff3313d4,
  0x15f3f58a7c97a90884d7d6b92884ab35f2cab5c955766c44528d37c96b7e869abe6788d572be9f66c7536171a8c250d0d11376d30e1269dac9284d9f2495a309,
  0xd8e2d690d7cc9b3d293f6224847bc74a094f7ea5b6b23b5f23a9498a7ec45a72b0bf27cc388a5a1013e53e3e54669c46be314c930c7eabe929879bb589730d7a,
  0xfa830d182afc761217e933d5fa2436d0c15b5214d95d7e99b1d23ab28b9c249f5ed05ee126a098a82c3461c84172933dd8a9f0cd475692e541435264950d7ed7,
  0xb42c61231a82424b6c9c847e9eb1d4da5c9287ad06427b90a5e81b60290a62f74a4f5252fd8884da82d11366692ef717a62a52fd8eb4ca0854aa3295055f2a27,
  0x8296a9b3f58a2cc6b23d9b1d0fd20a5aa6d356887b21d932116a7b9fa7a8cd404f51fa90a82c93589ac84405a31d0f79aa869f0c1689eac316a5692afd3d8fd1,
  0x26d6a1ad9b111525a8d6bd0
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem sub_8 : ClosedState 218 (0x2000000000000008800000002000000000000000000000000000000, 0x20000000a00001fff400002000000000000000000000) :=
  (br 125
   (br 153
    (chk 8 4 3 2 4 12 (p512 [
  0xa17a58c36c6808acc465ad31225e9659685290e9ed652b57d8a808608c1678c13154a69234173213491b9b948bd3353d4369a0bd594c990a751140494b1682fd,
  0xea7cc96bea30bbd6656969fe3369b3d21abb9fe565554947a9a294c35524f486aca7ca4a4353777a8858e15911517aaab6119f25af87aca55fa1c843fd5f86a4,
  0x92c8c91a23411114b4fe45e7caa98986941255162558f6715f91a5b5924696888c8c4fb392548d9a1
    ]) (by decide +kernel))
    (chk 9 6 4 3 5 17 (p512 [
  0xcb0468a969aaa450e42cd7e9111294b53188a4afd1525292e5dd292e4a940426eeefd2dd8c5496a126fd2524fa6b0990d2c7aa0a27ca92b3673475f84cad16cf,
  0x5222294ad4486eefd336c625d27b5cf6dfab2a291aca565234d8f954a6a1069a952d1256919514d67a80b349eb0612106d124289a9648490a269f4a47b419294,
  0x8483f6537d5b4feb39114a43153e82abe3fbf6d6a326d2652c7ea5a939464d896d2d3e485272f888a9afd335093fc0451847bf509bb8c750f1e11afd8bca48ba,
  0x96348d8f5fd5f84a8e42344c11494b60289a52c7938b589b488f61ed9b012a28092b2565d20532444a94054ac5088b149db289d46b25fa08d4067a22f017eb04,
  0xe964049ec8626444414574453e4dc04bbb1e7e98f29a1dbc4f95157ca8a463d652c525a9d5188899251b151657cc7ca58e2b294ac4993260216513ea180a2c80,
  0x9a4e82c046961a888c132494895344d362cb5257ea1230e4f3db58aad656d1fa84dac86a1292929908519271742505535fb771297e8fd969213f5ea564c384e3,
  0x8aad7e9012ee4b52715afdb5a8c3e6d647a6d9a536273d2b215eee0d67f17e02495210fd4f8fd2bdde7a2be444813127f2ba8c971a693a7c4612afd49c7ec146,
  0xfd3f8fd4052712906d1768a9e569fed624afd424345fa938c184c053e4044fbf536c516b52d3e4d91121b8d169b5a5777177a5c85276984fadb6b294444b59fd,
  0x182fd26c426e269896b454fbb935b3d2c34e5a84a4e1fb11b2dac4358234cfd59469ddc69d9c7ea4e848fd06cff6b518fd48537292ce7f92734c
    ]) (by decide +kernel))
   )
   (br 149
    (br 105
     (chk 6 4 2 1 4 12 (p512 [
  0x2b461a88a3a14db29ea62a4b0dc7911b5ca45fa429695140d0d7cac45347c9ea7e8fd62c46ee5b52547486cb5afb5ccc4754f272a0a53934b573346b9e3e1af7,
  0xf5544fd11622e7a96c351d0b717cb
     ]) (by decide +kernel))
     (br 99
      (chk 7 4 2 2 4 11 (p512 [
  0x3848cd494f521ac91427aa75fa575592645cbf58b7711148e127ed7c7b955494c50964bb46124452512f217a892a1a88d44334c184b1516252475a3094458733,
  0x424868f549613510d2264f54ebf490a5a928934b61a5ae0af70fe24d32295fa9688b7bb143f47eafd2650527c1a46182fd334688b505a2c2fcb5309edee9f17
      ]) (by decide +kernel))
      (br 153
       (chk 8 4 2 2 6 18 (p512 [
  0x990b04b8884c351d2aea4bf4424f94db14475fb9bb5a9e3f5595245461a8ed3f065b4f93f47ea4aace0ecef7182304f58692d434f521a7ab0ac12a2afad612c3,
  0x9a9b0444fec54dad4a7cb457d3667b122d56e3d4fd4b6dac98686b2fcb5aaf5f5b488a52fd8e9891faabb12a8a5cb6abeb096e7eb34679111f2cf669fa22d72a,
  0x545fe4750da0c24ac8cf92aaf21af957495032127aa830db685f96e7f22c525295f9165ab14977eb343153d7e989614f5526126165a4249492efd334849117e9,
  0x6292e27c79524f5679254342f55132612f50ccc24fd6889764a745b90e2dcf536b1536b51655c6ae12ea7c454dc19297f8a0c34b0856a8aae9699b9295555e3a,
  0x4b50d25af9212f505e9a29d2e64225d7efd1a25b93d3449f
       ]) (by decide +kernel))
       (br 123
        (chk 8 3 2 2 5 15 (p512 [
  0x3df5737ed5c6552986a3a12692a3b8d5485ac351dc196d272a0d35291094a6931d2828ea5b257e90d17a968fd204a53fe3a0a9b4af52d92a6d8a4f5414164f6b,
  0xe69f099269734f833c0c3645a6ecec523a5345354186c0d49b6886bf6cb4f084b453e4d92147467894c267a11d20a8b84dc71b8fb68b55353da8866d654771eb,
  0xa6a82bd7eb044351617afd4855148d275986b2a27eacd7e1fefd1faa90bf7ea0a6349ece29b6554486d2d67c1b244950922d3e344a093d91a3a9bb982d4bd2da,
  0x20a5ab46837321290925c195d0da669f303596da2d49e8b586b44b2be6a2475412823fecaa17ed9c5255d29ac9d9d36a58f9a88cd3067b938a4dcc8e93252a84,
  0xaca53091fab6c345859a414a8ca47fa474d689094e484a9a7ea72d1ae881a1acd
        ]) (by decide +kernel))
        (chk 9 5 3 3 6 16 (p512 [
  0x8c743154288ca58257c9c9ea9288e911acd7d6d9ec2464e22899f2445132cc3e2cb11458b2c451d4b89ce356b53c975760b270b99f36d136469529784ca59acf,
  0x928e905425823255240c81b24f54e85b1168eadcbf62bf653ab09749ebe2dc9396f05ac89392e8b2ce3a56523a88f544454a5e5249c2dd5f25d171121a315276,
  0xa4b1145892c464f516290d21b5116daeb04499ea88aa415962c36da88ad4abab2c19031262d562c1b4712434928b17ae0d59a8c245aaa2324b566c849295d4ca,
  0x6684d90581a4f096084daa293c25212987f2bec1334446bea6bf45a8b9d7e125750986a464450992c0c5a99a57d4d4753f2724a86a465758224ac3a6d5243484,
  0x53f5523f5031595561294c1449a85820feb727c7b23a4da850566a2d8a20b0940c84a4a2d4acad6c1212b730e7ac593e0c68992938d1819572130349c4260725,
  0x88da4a5523e45a942b16695c6693a848ceb717e829052fd8254a4c8294a3256a609ec849259ea7c7a92919c9f54b0c649ea2dc7b7e8c92dd893f6523f6a21e4b,
  0x9a2130321290b355240d214754960db424af5436123d4c91ea86b34c1819214bd4464942496065f92e2cc5fa5d03608c9548932845f936c93d53afd948649fc6,
  0x4a98a82c34848ff425faa8c444e5663f52f2194b045e992149598478192e47b2652a915f5444db36122f4a6b34c1182c381884c0c529929089d5b94d53d49485,
  0x29464a42b720ac52228696755c88bf56d94929222a19ec0c4767a59c9c3f932468bf94a5cb592740e1220612a84939fc7ad44bf628fd344cd192
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 165
     (br 123
      (chk 7 5 2 2 4 13 (p512 [
  0xcff186c696a9a861b4d357f9fa2e4c1da484ad2b592c34c4835a7ed6aea9e3076992869a6acd2bafd7fc74a68c5565352bb1d4c527c7b5ec9b365753149ecf13,
  0x18326ab526a4d42c59e4fad5698098f9292da6c9
      ]) (by decide +kernel))
      (br 103
       (chk 7 5 2 2 5 12 (p512 [
  0x69fa406529aa0e42ff0bd5367a25b4d565015a9494b4969267f1feb72e63db264d468abab0d9501c3a5c0fa029ec9dfa4b4c3c747fcd4968b58e8ff9a9ed9b13,
  0x956b4a59b3526b5906b2f5837aa5a94d3425acd344acbe7125ce864264a7ac74609615e96654a92253092cb0520ac97e87aa93094959b21252316126696130c6,
  0x68bd4b4a8454989609734b56a4
       ]) (by decide +kernel))
       (chk 9 6 3 3 5 17 (p512 [
  0x7a589927f598855cc81916bd103458e659a853f0110696892bf50140cd6d38b89a88b509354b468c2522534f627c8f116598f67f15d7b0122e8e92d84b16276f,
  0x6ab52c64d54d809094a6a30d928b8c0c928cd7a8f5325264352562563292c2c49099a884bd50d2d6a6bf67a1fab0bd47ec96a2c51fa0b58194265245463f5511,
  0x91e02b3818a6c241f2f584a3b2924a564ac99b6b494b9ad74f24b698e93584c047e8a4ab2fd5a602202a1a4b6920b6356612c593e0c345eab3ab217e6d23c94a,
  0xa937ea128b06b698b528e13017f8a31fb4d191948b1ca4c584c942a32992c5c10f895348f6992e519352fd3f0114d4e56594dcc13a9a98658c3517948bf3449a,
  0x1fa4f57a5a45ad735a63a1a31d4f64222e13491a29e93563dfa84af6024864a30c909faa30a8bf501a1ad6c77a84bbf469869993297ea124252e6b1ea3d4b4ac,
  0x667f96f29b1c5d052ce9c9fa3f53528ca992c36062068b49496929101a4a5afd40cd71749c1ad258bc844f8bf35a7a17396e2539434fd7f8bd5ad2593c75a693,
  0x50ae494a9b3d62bf468824516a1524c917e64af6024a4a332563218b850c24fd2428491350a8c213014fa5dfe2ef69146a9051bd6e2b68489ff2917e51b16ee1,
  0x3a13f014a45b93e161b2dcda292e3e424747e91623a9abf6ba3054d84c0493a1226b31a88fd4267ac5898c15444f94664a2c28d224745ea2ca3325af809514a4,
  0x416d62537dc7901b9c9cbba6a2137758cb1c961a2cc9f23c2e93e23a2e2f031665b9ea28d1e2ccb753451a3ca6a7e7a2f6a224acd3f44071e7b1fac69099eaf6,
  0x25a7ac24fd08e3152928d4264a2c968bd8090958acc848cd2eeb4bf4aca6b09809514f49ac258b132020fd429ea6b518a32130145bfc2dec663884a7cb7
       ]) (by decide +kernel))
      )
     )
     (chk 9 7 4 4 5 17 (p512 [
  0x773d58c549b24a4ae60f243a7dea4052998a84669ea3053e3058a4e8acb145c93b2940592404f5304929eacd50bf4998ac99ac52744fa3a66c05257eb4e2e8b,
  0xa13d65221b29424c36790980868c451d2be8ec05ef571114b52567a669e93320a66a66cf1a2a6993018499b21ac0adb6527d1d7beadfe202cd2daf51f2404c53,
  0xf259d0966a853f0125233d01669596993557466c06133114f88a6a8ea0a23aa6ade5217acd0f994c259e5355d4767af5939011a33310527a977eb3c4a736f70,
  0x424af93e17a4fc2466c152657f56f7181a6a6a16af788b3c17c2f23c549823fb3d46af84b24d8e17c5063b5f2cacf598bd324d34156e23ac1a7b7330649a22d3,
  0x57cbf54656492be4569334a4c16293a16acd19a9e902a180a4afd69c5c6697a699f24b9296496d474d31a6aec944785b4fc053624c6896c86a4b8329880c2686,
  0xd7b8fd0fd94a3b0d3d52e2523048980bdc948c588a3afd69bfc285a2649f24359a2930d4b5fa344b3324af96e9ab047aa7a5366680b343f91d1b4d1629394e92,
  0x88d12756a3354a4758b0114d575a24756d4258a29b11212cf202a566c944267a4045998262867ca552fd5185499c7f222a0a938950c868bd2850592b44929a2f,
  0x1112d47cc7484cb48
     ]) (by decide +kernel))
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem sub_9 : ClosedState 218 (0x2000000000000008000000022000000000000000000000000000000, 0x800a00001fff400002000000000000000000000) :=
  (br 153
   (br 126
    (chk 9 4 3 2 5 16 (p512 [
  0x83ebd8a84490f154452b6492b454c96284dafcc512b4d8579431566af460b26c2404485778aa5a97c3490a029d1927a9598ad56de21ac10c18695284b265341,
  0x429598aa54d5729f064d94aad3642182a4d9462d748095d4d97f6d3d652292a6c8424d5954ca42fcd1b2ae494a9aa3ab22faaca5cad57dbe132f242a3a6a8088,
  0xbae1e8f771a24d53a9d89692b62a02afc4488d34595116088f54a9468cd61a344908b1a1321a6c349d14990911b3ced59b7898a1a68a03112f45ea5692b14446,
  0x85faa51ac9152f5202869754370e95b1652345210b990922cf2f41926925642202b92757b150d2325216457e5267b0d0c9445293491b09a690d5644a6b292a56,
  0x2bd22294e266210f672cf47129c893baf90d43e6e023349aa52cf189b3a7b0d446128d22a47a5a2c315316ca262a8ae501af88d0acc86925b6cb872da69cb486,
  0xf54a74958bd292a9909a231652b912913b0d459a25bd294c9114ec3f574ad6789da6b214ac9ac557a5714fb0a7659c5fb24b7bd52b1465faa652435a21832922,
  0x4545364288911545496294d8ac344b59f29071608ee57cbf5e8b
    ]) (by decide +kernel))
    (br 105
     (chk 9 5 2 2 5 16 (p512 [
  0xf9473fcb49f2b1668c594e4462b324c9f2446539f4f65a4a47c99aaca6a4367656693159087f99b152750d4a4868bf549114d65a94a349a932ac9a290a7d6b01,
  0x6355a4849e6c9db02aed7c9eddd4f578add84bf224b79ff3b2cf495489713ac12227fab2c54f8f91f2bd27c5eb14adc450d18b294943fc9d58562868c1264d15,
  0x52276a0d255928286b329d13b297a88ad35510c128e2a92ae440a2283b1c7aca5f32119a26c86ab2b19d85c9f2b15e981565413fc5eb1d4221ab12fc50acf871,
  0xd55022f74d4a535a7847d849d9ebe42830d31df21657ca8262c36223e50d446563e456cf53e65e14ad13fd630d44652136f992cb45e9922e5993256216aa8aa6,
  0x5823fc93435933101feeaa3565932917a2b4af648c950a53412562bd9a5353550492a569d4a45ea3d36ac8f5173414d47aca73e4eccd2b2b3d24b0acf2b29aa4,
  0x28d3d29295a4ac72ca4fa3c6695952
     ]) (by decide +kernel))
     (br 99
      (chk 8 5 2 2 4 13 (p512 [
  0xd901b68fd3b1014253e4688d0d6b127487c286933b146159a608a52c552444f962d7e2a27c688448d6cd7fac496c0642132acb149d2032113a4054a4fc566aa3,
  0xc57c92168a7c0385f4fabc909214f8953355f35b386b22490b4488a422ebd41ad3e7fa5c18cd68f43a0c3193e2232d4959a15c7aa7c66abece314f5ac8890c90,
  0x9fb3abc9087f4b98a2daf526b219d862a7c4792148d3e2beac8acec0e574ae9029f578bb9fe972be1192c570255ea7cc56b2344c117a5d90a7cd6234242a8af4,
  0x22a668fe4ab149092a66c0427e2a80d9c3e4cd57d358acecb390e7709f3f98a12c
      ]) (by decide +kernel))
      (br 87
       (chk 8 5 2 2 5 15 (p512 [
  0xede12d1e831591cd9e8b1f2bb86d66897d0cf9b7a4d2f09057e9b0d2daaf9f25061a18af9324a34e8a9314575cb362a5050d21a5882723564c9316123165301,
  0x349d29aac915a0b35112be60be490a4aa68993253a4551eadb7895a2a50d62cd152235f2ad3157220e28b246098af994819a7338b3c6087527477669f226d595,
  0x1734d4095a15acf6293d9abe59b1507aa82cd3244c992ad4e8a6afa334a391ab47c88d1f2a9608cd2a57a81115a0923352c2b48b69529aa04adab702b2b261a4,
  0x67aa2b4c34b921a2a4b94a493628b0a435f5b5ea21b4932419f61
       ]) (by decide +kernel))
       (chk 9 7 4 4 4 19 (p512 [
  0xd2f44ea5267bd44ab26458c90a951bfd62cd2b2949531590866911284fe9b15268a42a317a2f59a9a8bd4a54984a343fe6aac942a499b2f096cd55984a7e02b5,
  0x6ccd13225559334c1589114d5594f86890eb15f9fc9a9234553e274a89a266ac53633c7a96d16972223d58a4e89d3d53e335324a4ff2524f9fe5b58a8e122c50,
  0x3d53b0c92ba6d3a2e66b211f24d88d2b5fe26d3a9a97204392eff23c7e31526a93e563151f2808b0aa50d23449be62aa551b347f98221c8933c7aa5e5652f4f9,
  0xb152232b679013e54b0d0134d87caa4532349b24286afd2643457e1b219ddbc23526ff3f8ff26a20eb1405532548c4041276532612928b6d0536446a30d58972,
  0x96797e0929d23cff46c5455467c34ff84a2233cf92962b354b8ad2fcd112148e1280884a4e2a9d0ad26420dea484ee439652135f21d4f49ac536136b109354a6,
  0x74ec478c95688f52c3447dbd361372323491a575150c544a9679268087117d010e70d09649a776f4e9727fc845e8f5434f9286bd4785dcadb09eab79ff435b50,
  0x4fe2ce9b24cb6a863d5557c99227e032118a4ecf51621aa921ac50ae2a4c57f93af506762936f929aa09fe4e93b444a17cd7d471522a2a4872e485849ea11e7,
  0xa957e1a4b58b552424bd492361a7aab34d14d86cf448d0d54a86287094e9592525cd0df24ec9f2a45f314a4992ff2129d2929e93d4e8c594be43fd3e5f93b4ec,
  0x43454bd5012347ad0c8690d90ab27f10d13af5908ad4aa2c869ea2027cb1491bd5523d52ea328241c91a82
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 103
    (chk 9 5 2 2 5 16 (p512 [
  0xa91dabc90a4a57ad65651d295252db9c265e2a42f59a4b9366496b092023247ab34b58acedfe544b2925afafeb9c34c895d4e4a923ee6c98aedce1282ca5fa8b,
  0x11afab2494b5a3c24848c12bdf315b0890be45a9529292157c26522f4b52423b23c3e55246ae466c943d5218aa561a4145cc05511616164a13721172a4b04314,
  0x9524ec253b4154390890c34b992cbdfa3e448646ada56544c52a262cad357c8c540553090a4925250b73b5ce1a82bf652af0b51f284db5318aa4a4144793d485,
  0x2b6057669ea9b91a9a26ca94e9722a66b091ea5c895a74734356366c56424ec298ae5b2f6325254b43b2da0c454769308315c93808652b5724e96d3d42e4ad5e,
  0xb258884fa750125c274da3fa029b0cd8695e46405233253514d86a6a5e92509f2341ad430476b78f94ea462a20c9304c8f527a6e467358c7ca0ab915182a269d,
  0x94395e85957aa6dbe7621b494ed7229b0d4153b210395cd3d4250560ca65efd27a43505056c52a44ecb6262e4735bc5ca1a2056b2f2274d9294b21b2f4b66a16,
  0x8d4dc8dea305f21523fa4ca4dec52d9a8f95c5414c63608b952c9d27d0627d265dc49892d13346899a5e93252ae49d1824ecb6de4782b0d13061b6f23c60a745,
  0x4695b2626d0d1235893a7f97321136b48feb1e36da4850d1fcff9a895b44899868d10d97a47352a56a48d2b2a49960c242f4a95891a1074b24e2609e765442c4,
  0x2747ca864a9fc7caa44e4a95461ab7a6c5ca46899ff35169a5a
    ]) (by decide +kernel))
    (br 87
     (br 173
      (chk 8 6 3 3 4 14 (p512 [
  0x546a5a6289d315fa090a53514d5024ac54fd12a3f27cfe26a2a6532f444b8d047e99a4d4fdafa87151155ca5321498c73f44b1fa7a93e638975d0fd8aa4d0717,
  0x3252021b4930733db157afd34caca869ac84af2f0c734c86b14b57a8a907362972fd34d2d14ab6b047e9eb210f584c94909091dc69ac45c982998695e5f2913,
  0x62222ad3f53b0bf9dc549acf64a2fc589352bb3415d8afd96c4c8098a315fa202fd135434f6838c57c90d56c264a0770d909930c586ac2a30f62da4c524cd62a,
  0x11503f58c453b2825e98a315f29f1fa2cafd9d89320ca31f25859b3521b418a9014f5
      ]) (by decide +kernel))
      (br 63
       (chk 8 5 2 2 4 17 (p512 [
  0x2dbd3a484cd4d49ac5cc941d2b48e1b3d15263a4652d73958b5b24f913d90ad67c863ac4958ac9c7cc8cae15d892427aac4202896497360d04868b162be62f29,
  0x26f9282f518d7ccae2a4b52b13e4c94c809b5fa534294997ec4d0790a4627c90d7d074ac80c8e130d11548d0966a2e4247ea12c93344a93e2027ca049527e2e8,
  0x41c0756c7146414fd6490507b4951363922f90a19290566c846493f098a890a4a28d8193a7691b2440a46455256489352b34489529f80a7425ac53252525a49a,
  0x494f91927cb4c9522ca5a0c41c4e2a12c8334c4c9924192169e647b808fd101968f920e4ec53d404cc9265163995c8aa0e5f92c47a0e7bb7884ac4335213f4f6,
  0x22e84b24b12d4f91627c8af151fa848fd
       ]) (by decide +kernel))
       (chk 9 6 3 3 4 16 (p512 [
  0x594a4c8d37c8732a602445eb171467e85cad6a1bf4d31fb013d62e82a0f271fa52886a0454a94ad649eb210c57c9ea305324d59232516324911732154c265293,
  0x2d42464a12c5456de9d296316128a9159a91595c343253a24497a5b734ae1afd1fa8499a424fdb79014461b219e851c552f17e8aa0a548992965efd1465497eb,
  0x668cd3253b2131e64a424d5713f53a47c5cbf8bf5852d4ed4b979154be2e26cfd153139086691b1345cc91fb35b9c3602424d32c51513992a5a8a91531612669,
  0x62ea30c9b687e8e6cd306deb08b13f4c1298b0c14fd3d53a1e45354189922c9294f586c862a17a929054d62a7cc9c3f49d93a5a424fd2f51f131fa7c92734ca9,
  0x5171322e2e50d496126088bcbc84c95fa1b59a12b5cc44c15051349d250268b89d424763f4c12b99fa58f93f4a5c35169125a5252593a0e49e6a3d54b24e92be,
  0x7172ea69a7a5647aa5b4f293a38ba136b1fa96a4a2e5014a54fb1c446691e8a98a5893244499222a599364af44861a24f1531512813d93e20266b14444c962a3,
  0xf2933b50cafc24274c54957b7e9a696a7a0bda1a96c9566132f0762f8c5a5af6b985b2c51e4946293e5ec552d485160f9b6a9ec9192acd8d3622a969fabd9cda,
  0x2e529193732faacae75
       ]) (by decide +kernel))
      )
     )
     (br 158
      (chk 9 5 3 2 5 17 (p512 [
  0x88f586ad52584898b04c508116a7aa3480cbd922b68d30cb4d65831718286cadfa2d42454b5ad46fd202d3938b6a4e8b94949d1764bf4f921ad111169bd64329,
  0x127c8c128ccd1f31522eb189852a5a9f25e8ba8e029d938c9545431f30722b2713684a2b110c18a99a405367fc5e436f15930d892b6a496a62a961a346224346,
  0x62a952b86bf48498f888b6be4f58b90950e262226993ac57e8a32da838f945e5a47b4c4fc24fd928629364bc25170d368aa24b49d80bf65e2f469a5b0124cb12,
  0x5464251545b159a34d4d4052329b5190c342d62e4fa2a19309455014e864a2f0131449a2e62cbc4c9928ab04a6a2244e5a9aad496a2aad29a668a3649138a911,
  0x70990bfc65e2e9595b629ea808f941d2b12e96a5698b062a5342d5464ba6a98a5b134ae1226c3d54924d3669a57151f256d4958a032d4d4969624b52322aa526,
  0xc425ea2f59a2f4f57cc9417af98ac4c484cd455095ec04126f519af95e8c92262f62a93b34d38088aa8d628f20219b013d52f698bd404d1336124d4589ead325,
  0x4548aa2ef522a8bd6d050a12f5f21f31545d056989cc559a49d2184a0
      ]) (by decide +kernel))
      (br 148
       (br 144
        (chk 8 4 2 2 4 16 (p512 [
  0x12a358992b56889d9a661c3452aa41de1a69b25fa0c7a4a02b6bf62f5b1728093997aee286b98abe4618a50a51b6da86d6da684820cfe5494693b1d6252d26f5,
  0x25a20b964bf4d184a4ca69a67e897bf505a190d3f486a0a68a9450ad6930112612661a22d350d358284bda663cb42eab40930ed0644a94ad69aa30d03da5c5d2,
  0xc482a2a435153f6762765a20ed120ca6a972b2c3433fe5c3f96122f49435fa17e51b1c86a75a36f21a5b50d4c8b9aced310d5197e56bf5922da5ca945692b055,
  0x16d95d94c30a368a
        ]) (by decide +kernel))
        (chk 9 6 3 3 5 16 (p512 [
  0x251724cc3609ea304a564aa65e172c5274f508b5a97253c4ec14bf63b24848d331e7224d2e9919b50cbf8a8bf52d2586863b14f54aa94979863f97e63aa656fd,
  0x6a65c49d2696a192dacc5c6498645caca96224f58ad24a3cc546a9938c90c95f8ada0a62a32d44a96a619920e4b29854ac12e6a196d4b4f5adc5c29546458994,
  0x872713a58c639474b18ebf468a517ea591152d46c3628bf30cb091227b157217d626b6a31474b31261d3c61d65822028918abab068225c8f3d430cc9509eb151,
  0x69cb482a623e62a51c4c60a7f1427a8a695af564864a3c8b28d4b156390111e7a8f53e547156985898a6491545c52a2c977ab1c3d62a849a2a35a949314d1415,
  0x68b49c2450d828296a284f918b59304a7854b1532a3c8c316b6a5cbe12344c505f96b2f688b6cbc97be582a515916a49cbda2b11f3150b6b461b171068bc4501,
  0x598ec5162a8b449292f235a90550d352e4d11eac51677a9a2344a962ad498b062220ab12750120ad120ab9146c50c382b0462986b50ad6296a60a654225ea329,
  0xfd43548a312a86ab45696aa511aa9698b5095284fe4eb1c9382b248b98a5b5425c9ea304f561850b1c49a2e24542c118ef552be458a0e5f9462c5a2629074bc4,
  0x2c54645b1c2b51a5a95b5be861
        ]) (by decide +kernel))
       )
       (br 163
        (chk 9 5 3 3 5 18 (p512 [
  0xeaa4a02c728d4b15b09614ec2a365b9a76545638bdd52f2fe82a5f2520a8ba1355066d262a525551fb3951c4ede25cad344286c2586924c47f7ec543fb158727,
  0x26badcd5f536aa6164a2ab099592b5ccbde1551a4892a6abd22ec5226b124aa4a468b9498092558a76a334c2568b1ea8f63889a92f940460942a334d6219a7e9,
  0xb2a929db164a089a0c049ca03251868898f2d8b90d22ca8c942930d5195b22e4b019785fb1c4264a88973611865b6c264a1b1595bf48aaeabda72969814b70a2,
  0x4c55ea6b09869554bc888a4c955545d464250163b3469a72f57f939504f92777f212698f934e2e97d245c696aca5f55b7cb4869998088a9c59a9c9a22b4b90ad,
  0xc245187f5483f9530995a6a699158b84e54154be4a0c0480cd4419251524d96b2324d461d46696a3aa6d2e4acf51254ac9b669eab140532344c5618b51225aaa,
  0x31425252f2f29230d8e62cad6a296cd0ee26c4ba3d7a50c8cff246099a4a4b0d4d5472f808c73fc95b24a324c4da566497a256c728c9d24cc93fb1452e270145,
  0x356958969a8a6a4542d37389941a4c3497bfcb0915436467f9232865ec1519152fd250c5b18992c54641c8cff1ea398f561cad8e21aa32c641899435462c52f2,
  0x8321a584bf23d8e66a8c18ebda88bd29552979189dab30d95889b1ede9abe45e858bfd927c883aa55113ba5bfc63a73619893130cc79590d91bd40cd86ade48e,
  0xcd2fc4d97ebd4ec4d97a3061a17b0d4ed9b310f6294a910b0d585462a5514bc8cada633518e31d920bf6291ac791a6a2c4bd3265705062c4d8e5cc
        ]) (by decide +kernel))
        (br 173
         (chk 8 5 2 2 4 16 (p512 [
  0x6921565114b5eb073f4f98a92180b4c8690e24d35848fd1529aae49aa74336771320a5e93b66bfe424b6222a266c84a099a888445a6a1952f590c1d133f62a97,
  0x417e866bf66b158b90d13b20592444a58bbf4a09862e5f27aa0ea913164cd49792f31d7164a2e31c32a2b0d548f9416a2193612d66b0190a8c929fa2429f0ba6,
  0x9ac560e314244b53061a324a562c4d0521a12648c34b992866a4d49494a0d86030997868cb5250a19aa4b0110d9897262a5a4b4f9405825a8f511b314b4f9669,
  0xa62c9478524f55f62e86b250ec30c93061a5f8c321ac921a50b362a15b091f23268315929093047e8fd63adec517ea0c548a9622c4aecd96911125425117aa0a,
  0x12109f8ac1c45df260a6244e121c5351fd051825ec064227431c048b8c67f47a0c90850c85f2828a4
         ]) (by decide +kernel))
         (br 183
          (chk 9 5 3 2 5 14 (p512 [
  0x950964d060216141e2a9c9eb5f2ab410f5a7ac36b2fa62d0c90ceea327109929139c8fd5c9fe2fd4b1464d840a8ee6a5bf45cccd4da4e3f450b24ff5195e032f,
  0xaa7a9552e6b2b3b268213e61bf4cd282aa87ed255f9da26a1b1c4b9865953b3d5463d4bd4fa7642494afa852d0b9d262a9ca4b172933b2ea2929dc56b28b8a34,
  0x1ff49495430190821aa5274bd335a6b6be65b1717230d134158e415a61a7255247f5188b292a325d9a0a4b1df2669eb4d849672c34f147493345ad8e61c24a4a,
  0x424cdaee315fe20b6d5355d9d94355623015665b130fd8aad6a88b0aeeb6c5501a5a26324f9655810a37e9f227c4f9fc9354d2c7f8a95c96d45d8c7e84fa2d7a,
  0xd2a5eb251433f851d7d592a3417ac862b0728612ebd324cd7e86393efd9d9fe50cff2d2669922fca342ceca18fd3fa8463a8654af6022b4fd0bf585f27ec564a,
  0x524b6c84c94b4a4c1445525968cd90c048ad44504a0a9709444a594b1a6b
          ]) (by decide +kernel))
          (br 213
           (chk 8 6 3 3 5 15 (p512 [
  0x994947c34849094859a4dbfd261713e6daa8936a308b4f90e3d97ec719aaca9a9a9921a3355356189c240fca15258f272feb9863a7e2e3da760f6c793bf4ff01,
  0xff8987cb34bea627fdce2e83a8c305fb270316099a518b943507398cd7fa5d27150832e48f0c184cbc8aa13270915192e2129790ea313e8b89888a8e2e45d6b3,
  0x654d5fa1723d59aa320e7ea5d7e1929aa222b60acd12763906f91064e912f50c95c93a41bf51e242f542448d3ba8b35fe062c11053e4cd19a7e95c4d53b66a3c,
  0x1eaa322c3e6468887a9ed8e459927f116930b988a4a8b8c997bf44d53e4999b2706249d2d638c516163e45ea9a911111609ea
           ]) (by decide +kernel))
           (br 73
            (chk 8 4 2 2 5 18 (p512 [
  0x4e8bac4a5668b9324a92b5faa347c5410d9d8a52f59b2180869ae45b53153d2d4e582f541422c955197acd14628d8a4d892a8711243657aaa62a24acd45612ff,
  0xfa5ec5ca6c1c7e9f24246d6690e3d5311b4878b8c183a8c225827a98a14fa590e36c5d07295468b1fa6686d958e683a5e1a1928387eaf6c25cb4c5c90d1527ca,
  0x62a7d5227e12162cd165b6a4af90f63053e27d172557e4951afd19b090f9405820d69f0ca66a0ea32f852b045092ecd5fd85723f4c93e47c8da7ea434d1013f9,
  0x8da4397b63d4d849512a642276458ea9291a26b8dc2bf4811fa19552cd979498ba8c52952304cd28c8b898e69724ad386c0493a4a9a93545e425188bb067215a,
  0x22e84c9cfd1f21f8c14fae492a129ac3469893bf62634e2e889272422f4a97ec4c3e5a660c5d3a0b97ea8cd347921315390c55e9332d29b2584862bf498
            ]) (by decide +kernel))
            (chk 9 5 2 2 5 17 (p512 [
  0xc8c13352154bd44d869a5c45521b0912a3b18b1c569e19a9724296b4c8aa42a6a8ee7012be2ab3b20269a277350c91d3e2b512a2152a322c54a659a90c25fe7f,
  0xaeabeb0c4d279d9429d13e4ba4e2867ec452dcc92d869274e9cc89a2a939fa5a9a6454d1889428121231d09668c7939a22fe2e8f80890b2466a461434ab04c39,
  0x9a6f53f4c5246c92829cb352a304f94b6270d8a91522c831071134c4b92d45a224b4f6445a79902bbf4cd63ee6af866a12a331e468bc3415361436463166a484,
  0x35f41a4a20cc389a9f9916563d2da5a46a7afe22cd3b992d8984f92341a4af52853a31d093e51f611824f8a322d8a4c4c5649093f4f91eac9bf885424fd92854,
  0xc6498a5b5825cca969bd50908f29546438bd2952ecd7fc5484a227e8fd40992485113f47ece42c51e4597ec9186a92e689a47092bea7afef925a7c92d3152a26,
  0x89736317a96d2c2c5ea13ec738c1c42c8c2e646975f8cd17ac919a64a44f51fa7a99aa90a9a58b6334b9518f93364e09d2eb11923250944469be5727aa251e23,
  0x111256c7334d324a97bf451bfc5ea222c4c54458220cf94b4a68a7aa676b9df5610cb0d1236096a2a91a62a75ea304c5444548ae897e8f54c43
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
private theorem sub_10 : ClosedState 218 (0x2000000000000008000000002000000000000000000000000000000, 0x800a00021fff400002000000000000000000000) :=
  (br 145
   (br 153
    (chk 8 5 3 3 5 15 (p512 [
  0xfe8288941908909a70d446c240d2117586a0292db53594bd6ce21a3fe2a3fd2996c0453602948ff2025d62a8362a6a6993534c96f512931c80cd62a81be69f3b,
  0x1a94c0426a8386bd5822bc2a6425b26da615b1518254c34615612dd9a60b0e21a90d84892fd061f25b335a7012ba7c9410cd41d74a0c84c786a6a605218eb445,
  0x69d25ea2f51558d773d64b61212649a27ca223dd1145c88a1315a6884e06aa4253d16380d553b7f3fcba8f994afa2dc869ea4dd264221b7522abad5e06484f92,
  0x2aaf5444771652829aabf2f494f90a9a4a6af584abc292a0c55ea68a5c25ef58a9a2d30af849a218a
    ]) (by decide +kernel))
    (br 157
     (chk 9 6 3 3 5 18 (p512 [
  0x6113b0a53015a894a42252409fe9b316570544c7f9f3356887fa2a5ca528ec052ba0859463ca59ab4d9d390d1b38a9446c294be4699973fd3e2c2c551c064af7,
  0x1a4ad6d3d52d94b343d6929596794b4da23d50d4b64b472e634e9e89a4a20d137c929d599344d0d0b395a26d11655a9a3870adb39a725a3b1c2c2f989a0a3265,
  0x2652466a0abdc96ffab136c3a4a243615f6fe7a95795b4c2db59a4b120b6d655fa4a56b186894e1c6056b6744eba33c86a56c4acab515186aa44860a81858c86,
  0xd66584a5ca5470392894d24b0a1b5d18a81d3c405298ac95ea21c2856e2784f6092e8316786a5abf9ea5463aa368b3c8a9150f567acd21afaae1ac928d190b36,
  0x54adea4c9614a5f2cda0a065b50121b7f10186915bf9ff03a78406feb1c0e4a7f19a5099213966a242fd61b3a275d08ac360657a5b4f5a9675fc4b4c90d2ce59,
  0xff0aeb327c496526714f40e5216794aa303484649155ab361a456262963e62b0392a8c4356a7f85fa1c68bfe529729628d4b668f92523e9362feb
     ]) (by decide +kernel))
     (br 77
      (chk 8 6 3 3 5 17 (p512 [
  0xaabd9e3e4d117b84c943e6da2f70992a74336da1a705b49094c94a3b867a8ebb9f3251c543297b9292a29e8d15354954468cf707032f64a5215260a9ebddff2b,
  0x371f35148589a3abc2a5a26691527484a3d9252a5cac921457465dd4f5644c9928fcbb4e520c2ca56b052eb5948515082ca5154ab26a4c2464e1325b08cd05b7,
  0x41306bbc94346da950bfb6a92c124a425852eeb2d6468afeda2ff12b507f629096494221ad13e57ea91511186ec48cd3d4e62d8570f52bb24993f915425731f2,
  0x3fe2a9e88aaa30d3459e1f21064ab14cf57c251519a97a39635dcff7bd9c4793d1f24549ee46028f305ef7f1958a87cc24c3ac5214553d4a868d4484d1e4a575,
  0x835461a25ecd3fe02a334455d4d5561210aa38ad1c7fbdc7f885
      ]) (by decide +kernel))
      (br 149
       (chk 8 6 3 3 5 15 (p512 [
  0x292959649591732118e88b1490a3ab1689851a35994929a7864c5460a5ad150482a5aa0d6492c7494d3df22d468a74c57a88aa3ca0a5ca096d5a905929fe1ad3,
  0x6eb121a7ad06520f6cd0d1849ea5b8871fd53031523f92d68bdcae34468d44a927a346a25b87a9fd530310e1a2f74a4632da5dfe15225cb64cc250563acc88a4,
  0x21abd4b61290b3462b468e1a2b3a3c9f19b057bb1caf9a22a27f21c64c544b4f44262a978688d2dc5496e3dec3090cf81c35722dcc9206f512ed10cf81aa21fd,
  0x94ac550e52af19a18b4701c68f0947881949fd5e2c4f70fe7b9cd2e314973dc1fc5dec2afa38ae23dee73d1943a7afc18a4a48aa5383849fd9a688234c516311,
  0x27a2d4ff819fcbb8b5628fe30442b45fef71f23149986892cf50d2a3833f88997292b147c8fb510f9424c53eab361a384961286b342d56292a1a7c
       ]) (by decide +kernel))
       (chk 9 7 4 4 5 17 (p512 [
  0x11a6a1a1a2fc849f3150d3c39fec2f5cb8f525a7fa5228e4a7aad4af0b52be12b32067a8f5948f57f8bd40d251fe8e96e213614fe1c7fe0d0625325599ad9f4f,
  0xa4f5938ff1465aa922d4f594929bec947fb3f43848b098e96be52930abea53092124262a9496313f87109c39fec224ad3bac3462692818c718e93a867b28cff0,
  0xf718ed159909494cbb0ebbb067f44c7f8ff1b97e929664958ef70b3304af3f9fef53d99f432825b71a404f992929a1851c058e2a2a496656551bac35893fe064,
  0x46b4f820cf7054558e31c31d1a54b4567250b52843fd6a7b1ad3e4b8b931d67137bd9c3f8f742468bfe029287f15c68be58e7a96e23cc131d5e3d4828c17a9fc,
  0x83d6527f9ac67e06909295a90344cb657a0c44c92a3b0184a2a829ea25d0323a89894c264aa312981accd787678ff31d05475291614556b3d0f640d061633dd8,
  0x34b88f27e4e4244346e9e98a2d462a64b12baeea32ce065b4c3bd481c95a616b1548509212b1e4c2ef093355e67d77818af7ac34b6a42c0b1ca8a7a929eb29a3,
  0x30a608d9a28d1e2d8f633d217fa5c6058f115336c387a399eaf1f217b15a3b1c1f25c9fec5274374f92e27cd63fcf92fcf61ed5f59bdc669877a8ee0f70d4f51,
  0x14247b34849727f8ee1a3610854359710a808fcd6cd27a84a2ac196947212a396d42a
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 149
    (br 105
     (br 148
      (chk 8 7 4 4 4 16 (p512 [
  0xea72acc0c4c4f98aa7aa1126af5c87ac343598715ad87e99b052eea796e5dd5b61961624f55ac56920f98ebf4f73d4bec564a24ca0da55b1a25aa2af5566434b,
  0x1533206af868fd414a4ddc578b7829f33b908999a2346429331585495ea16a90b45333dc81a92fd314f58ed048a9865a9fa8e9a2434d14544cad2489693f4938,
  0xf55a8306baa4a4d4709d8ebf466a727c9872114781927155b921172a51824f5a27ac7490a2ac3ac91148416c4b2fcb75668eb52ce7ec955f051f220698c1c9db,
  0x91e93688d10c168932934b8d1324b11fb252228ea4299639114849097258b447ec94bb90e8ad3d7e2c468abb772fd2f618b12944d9570ef2ea3c0c58a8f1113a,
  0xcd12640d6a61890d95753145c98b0368c3430e0630cf786a42f90d13e642629fa8ebd47a9fb1110341da223b037e91d7aa232515a475214c9033f64a0a53f
      ]) (by decide +kernel))
      (chk 9 7 4 4 4 19 (p512 [
  0xd0bd2fecaab9fa888972a6430d1313e6d3075c888a62b95242e581556c28ea9e86be52d8a87112db49f29d455ea1734153d314451d12a968a94551190bd58f33,
  0xfdc6a0b39093a0a63512ba3e96b1513986c94435a23f5054967254a2b2118290c75eec72427e8b13f47e9ef4125a7ea5431555596824b54d7edb54f1f31d868f,
  0x8b27288c946192e30d77478c91639518692c44ff9714f4950d6486b98a435b8a911344c5494485318abf490a2a263157ed868e2b65cacad109a459fb312827e8,
  0xc35361f27e91f1525a5288d2c4a5b696b2964a5656a49444a6252b4521304b54d8bd2d4689f32545c353ef71826890d4744352643b065a2f6a288a4e0955e972,
  0x23e5475296d1e1fc2fa936b18c5492168932732062655a3e55204e43b4499399ac8f05347a2d2e3e5210bd7c9a32522a8f1525a92f21c4b2728d0fe775888752,
  0x2d84b0a627ad745860a8ed3e2b5b2067eab630d728385c96b2140c30e4281be56248498bf4b6c94cd575051fab58ad1c2f61a8aa8e398f93f5152b94709e571a,
  0xff1586e5cacad64e8c324d850cd86ac3112231d0fd889414c53b2bc6689a92c44930c3389392a51ea52725ab061a8ecb58a908c32d4cd24a243259dc343e5869,
  0x6b58cf4435fa52d2f4ec48676fd49cf592847c1492a9b0d11e57ae69f150c59e9051f24bc544451ec5358f517292bf431458d75733d15d7a8f5a69f23f4f94ec,
  0x4747ec9527524b90b949527b0a1a1f28ea23255750d1055ca1b
      ]) (by decide +kernel))
     )
     (br 99
      (chk 9 5 3 2 5 19 (p512 [
  0x3c57d18389fa614f9ed7e4b4a8a4c8b2822cd7e68c25154148ef7109455924848686d2259b095f9091fea912d2e3446484ec251a97458a52be5488d45bd58733,
  0x5a1a3414a56a5ba58a515c5e94a9296c529ac3ea845cd417ea135129b431fa51cee3386895d472d89315cd6b30a246896accae13847a2a8296a59d1c2715c362,
  0x162c939d04524c9435737ed2d7f2915121d92628ae226d14f9054b4a55454349896c351522b05599052cc1fc8f4992c4e529455fa0faa09a292bf60a32543316,
  0xf0d64a0a5b0fd868f53f56a829054263a97a08a4c147ac347a8a4d3d0d648c32c4c982c547a893474f57ea8721a58d11726092f4549d6482ea4cb34cbf43f592,
  0x94114a7a96a5b14a8a9093f4d62d90945484a2a3b16cf6bf24a616228a8a952ccd4561a425ff2d62d1c24d2f6485c966931929d4b8fd4548a9fb732658a31415,
  0xad461a828f54b52543486d4419b2d5452e5a97ea9848c2a62b096b053d64e555050fd82c45310bf66c24a894b4ed317ec3411258ad59a98a136110964a5af58a,
  0xd1fa4447ea127ba0955344284af4994afd5f9134349d21c2c526d13d46883e424ee5c85f94b052d4f6fdad884a96574b57ec148488d7acb4849117eafe2ac507,
  0xada5d86193053d56d1fb4b262bfa7846cbd1d13f058489c9ea84b264b7d26217a52e9e4252d92a4c3f60b5b66d8430e6260a4213b534c3648b55fc85317ea130,
  0x22261a9692916aab245ad5d30ca8a43552fd92fd4b446ada3f586aec14324afc159a7a905979498ec244c5925756d3d4829eb215a87eb24f52be3d4f641521
      ]) (by decide +kernel))
      (br 148
       (chk 9 4 3 2 5 16 (p512 [
  0x6c8464c9460952545ee9990590b457e434f53447eb2466992f71a27a90da8ac4849fa50aa4648f5344cd58add6a15eb52fd1d12a2bd7ea589552cbfb4bf58b41,
  0x13210f6424c57c966bf57d2cb6ab690a1a25c4b96f6d669ea0b64bdb5a214bbeb064e897604955ccf5b6b0b0d29725648f942589544fd1497ec74a49f26494d6,
  0xc0c4792986b70fd818a5186b71fa5ba547e962a98a98790d245c8cf64acd6a2e4911eb430b93364ac6a2ab7086da61281b2484a0612ecd3d51633566b50c9416,
  0xc85922eea49fd87172c11fa5246eb31492e4d6c3132649a24559a24e1a972a27e8c13d98359ca4acc6e334c115aa15269ef75f847686324f561a5c7e986bf067,
  0xabfa399eaf0a5459ee4b8c1334b1599036184999e48c0d5b11650d8d454fd46b356e304c518629261d3dfb1522a84909818a8bd5492130366c94546ca1dd8668,
  0x196ed1206598e6cd186c55aafc3f4849fa3cbe4c94856e2aec1cbd7e2ba5bb996b5752e19260ae65b0f6bf3f8fd574c915d848ec7309d7e962975cc3e4b3436d,
  0x3a2cd9a97315fa11d2da2cc35bad4b095a9e92e7e99219f0325ca5688b94c8931ccc92cca188639bdc59a8639a5d9a2b65c932c124acd4e8991035890307c73a,
  0x8f7317541d823e8c93347fab2a4acccf19ec3a18ad192b30fec37ea5c3d4669927d56440d49b9b15361fe11d376155cc31ea3dda2a48b966a5cbbe1e86324a4a,
  0x4f51c4e93659a2c1a2cf2c4aea8eadb02ff60890d255b3123355d34481bfedaadb04
       ]) (by decide +kernel))
       (br 123
        (chk 9 6 3 3 5 14 (p512 [
  0xb8c9a5acc7e8ff2388f1a2b14ba6d6a16afd04984962909927c89b54a54c9985314b5a6c4c51c396896290c9426cfd2d44daa52a16afd898f95de4b612e57f41,
  0x456243462972ff0c586d653e3fc5252eb0bf52759899aa454be5273f48290d416c2d1136c5968fd344852e5752559216c30a4e7b1fe21ad1324b625e4b116ff4,
  0xc225e1f4b5058687f09f5cac2a6bf54313e39942609ec3e61a4969a3716d86d3d7e0bf2e59a6489f4750d12e5fa1a7b47c256a424aea1a4f56a89a5a9f7fd2c3,
  0x57e1f2999a33115bacac521a3aa61a266a1b34fd315fe1ff474744e857275932129b495acb42cd4d7e98a42513648a7a131518a4259b250b344e12c924ea6cb6,
  0x9313e61a9722aa198a5b4fd213154789b495218685d6c2fd4348d5cafc5a60aa692524305455094e87ea6c64b143f5a2648bf62d1d051334b90562b343452e25,
  0x29b2cd5d2428e972485a2c1242a49095253642516b512a62921324cd7f91cad961086819ad7213a5a9494c63afd50dfe1fb09345270fe9b3988b4251d26cff47,
  0x1f
        ]) (by decide +kernel))
        (br 153
         (chk 8 5 3 3 5 17 (p512 [
  0xba6c7aa22c364ad46685f2e45cb457e2fd6a17eca992fd0c97ebfcb933642344f53f63a4449b1094daa2335fef505cc3606d158886afcf5324f910d5fbf58b41,
  0x343f61288abc7ea2264884b34fd92a6c535117eb0e1abf21286a3a618fd534315faff3d47ec365a23486c549d33c2359e9725a425151098691ebe3fc4aa75154,
  0x4e8b94359a26dfe4251ecf2c24588f2230d584e6af0ff5890d3f51554b0d2ec919a183094554daa98625acd51d552224953a8abf6c23f488cb4c923a4b4fe4bb,
  0x7f9623e460ac68e126b1968b13fcfd109584ff4aab6c11ea1e5fa60abc60916424d10c12a49919b253f95eada6c62a2e1a47af86956c424d18699ab129b151f2,
  0xff182872bc471fe3fd0d29af566888c35a2555f213ec16553d7ea5c
         ]) (by decide +kernel))
         (br 127
          (chk 7 3 1 1 4 11 (p512 [
  0xea5d1c2d47f26e12818b516ad13d4cda390919a549ac649ea6687ab26a2272b5a19ec68b0c9b67a5c5a9056885ab44cd18984c8696212b53352126c84aa52e8b,
  0x24c671625b16a8496e61dcc84d2c24a7f0f661b3c52e129cac56b3d213510f55899e848c9254b68f54d98a49c348
          ]) (by decide +kernel))
          (br 103
           (chk 8 3 2 1 6 15 (p512 [
  0xe3d425e9b24c8b84a4281b249cc1492926829663242a566b56360647af951424952e4c35f88488b96a06a91168188aa2d1a4dd7d7b54446916618714da3d2f0d,
  0x81afc6698a60b261261905b5cf415c4757c95f217f4f08b11e9f2ce0a2e5255ec2461a9e9090953d3a479572ae61a5d7ef98ad844556a2e4c98195e25ac94148,
  0x1d88d4be8ead897a22cd182d19eae49e8bf25cfe49d1109782a5a8b30d6a54a3c16eb56896556d474be962395f5457f258493110990a729d23c98d1d5b089b04,
  0x2965fc840f97eb56688ead4c9415a30915a88a0a2fe9e22ed6324975795216c974844bafd82f90b5a9f65938cd2e55d4b4af4f606121669a3130c9afa2257cbf,
  0x2d45fad6aeab6cd16ed115e17e6d
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 16 (p512 [
  0xe60666a421a2bfa8cf432536a89fa5f8c322c7ccb4bf5487f668426aac92132d5a95d2ab09186bf2964e52164ad44c6b32d39866c24fd1368b3e4c347c552f0d,
  0x222836d96a9a4264a3f40fae67a504fd446a227cc9ada2ac504dc24cd7aa0a23482a2a954953d81ac56a07c30d9268973032822bd3655d6bafaa25ac24aca722,
  0x2af2f849093347a99a39d5cfd2ab214590361c5592213151a27ecf427ac5555258499a3242452f84a4af94862a2f5157eabd7e4e46499590d350919290d647aa,
  0xa9d5fb168e1925c92d92c247ca5b1522ab113118d5b55184b362a97add846899a2ae952e484a06af4f451c7a91e12818819094952d40d5ea59874754b1490959,
  0xe4148f96c552600fc9d6d40e0acd1664d84752d6eae8fd0b784b34c15f884972cd5ac5464857c250309533eb91369d84983050c92a5fab52d88e17b093347ea2,
  0xc6899a4445f95e9511192d4484a758a444cd21240e224459a608fd2a41faaf92afea2c519a3353a47888a965b11e9eae857a9655d7b66c24fd574bb95ea5d3d7,
  0x34c184864d4555152c3111a894d546db4f153257cc547e99227caf14184b244f8d6b52db14479214253a4996222b093f47eb147e9623145f9faf964a4cb357d6,
  0x19ac92fc6696a60857ad45ab342d4c38297ec17e9272f65ab
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
     )
    )
    (br 137
     (br 157
      (chk 9 6 3 3 4 15 (p512 [
  0x119a649a23fcf62a4d1519018e83461a63bf6423464ab5a08cd3447f91e2228f3fd06296fd6396f34546b521ac49f2d19fe18effa089e47926c90cd5aa5d16f7,
  0xbf16afd1ad8ed11391ed6968b365a484fd09263cb490931968dcababfa3648bd12617cd123d46c9146486a228d524947b4f911586bebf17a969525847b7ca02a,
  0x8e97f0107f9eca34b8c9474b98085ec059a63b44af8a52bccd67a2b255a8a4ad5253e683210b9d748ac95f25a6024056a26b011324694d4d6022c2add6539868,
  0xd756a98886a5a5f9fb010ff82cc4173adad5fa96a62c9a08b3ab7417c82e2a0926bf63be4b53364b1504cb3dfa2d32d32428d92cf2c4c76888eb134b4b466889,
  0x5924b4358a64b70e24c6b0f9fed15752e25b875755ecf066b26821929cdb55596a6221b2d25b87576de13aa0b46c3010af4e59220a832b58a98d1c41480c7496,
  0x10d31cb72bc638f62d8dc4e9723465e64a6351292888f94e52d4bd5b54
      ]) (by decide +kernel))
      (br 69
       (chk 9 5 2 2 4 15 (p512 [
  0xb3174f947565214761a5252d43ad496992193415762aff8082db24a4a3a4050d9690d64dbc3b90d4056aa393151d92c7084ad53e6492e8f0c9a0aba68bfdef4b,
  0xca7cc344190d2e48d2dd6a7c8c1334af64c262a28e5862a869fb5d14208d316caaf64c24485f31709f668b0c9d3164864d865b410c73fa8e4683b23cf6425412,
  0x8f7ba5c5c9f230c32526496deb9848d14c5fa2bc7eb252d4161a2c3211822c3274d5f2584b566c152d26231d41495f224dfac90b7648c1524c97eabaff0c9a4a,
  0x23c18e9f2a98623e82b50aebb8572791ec941bdc4995f20cfd31d838087fd05ab60cb58ae1c668c73fc3fca4b1d3e96993154f526195afb44186c9335fa80bfc,
  0xc68b132d416df01282c7ade27d6f30c24e138fb98cd19aa09fe61c14fd125426de49526c9105406deb5afc54a68aca749f15c7f0fd64bfc3f898c056647af89d,
  0x3e60ab923c96c34fd334a096f43466bf6bf511093febe3fc8684757b25054990945f5642484d7
       ]) (by decide +kernel))
       (br 165
        (chk 9 6 3 3 5 17 (p512 [
  0xb97a404c93e6df0917e496de2b88d15cc519a7c98a3e4b65fc9521848b52e70560ae492901494f98aa430d28e2f47f8a8c52d47f2729aa2af925b0d84a3cf6af,
  0xd3fd1b410bd84a5aa4c94a0941969671d05b4fc9d6af70b384896afc5a9274b56224f0946909a0b2602494b0a2e314bd92c244d5264950964a83217c92525c2,
  0xc721a7b4b64a3244b9ac669822c5925713e8f12ea92ce324bfbb925a38b335b1c4797eb925a24ec925b59afa8f61063c065a68bfe8214d5853a86c25493fc309,
  0x51e5cad6c248490a2b6122b7d22b7b59ca39865f56a4b997b39ad8f27292213619395d2923dcc57e5346899b614344e54d6890966e5450d765a5a5614c449966,
  0x24b50551da29724a68b1482a8e6286d2ccc33f9212cc8eb535b1c23d2623d2e11e25d7acd304478b6a112e28cb6c929a3f4cf1528fafa2f2d19e508648febd28,
  0xf8ae50a5ac319259ad42fdf3258a87cd04b524a494d18296a96bf58a49498a4ab2bf45e8f922f012c50721a387c99b151019697a30cb1cb8a4a8dfe47b245e99,
  0x9ab58a9655cc3d96a64ae480ac30d2723a94266a1b2d09e67a0a4e8cf1b9152987c5a4a366833ec286b265a8f84a5c8b9927c850c5d5d2f44fad4b0d05fa3e43,
  0x96ad61b090b365541689f21a33920a5ecc42d46196b95b2c8468b0f2d282ae92d0f8b3b7c05fa484fd304c3a5a325fe29296b04f6c31493252d4158223c6b61d,
  0x22ea180bf428493a0aba16a96d0496b0d824b450ad59a2c2a3bf64b1509f629658a8969425b1928f20a7cc5423e5aa4c06c224ca39ec505594d65ac90c94d48f,
  0x8bc04f90d1304b60b6a97f9021f2c9478b53244e541928b9414ffa4a4c609a24f61b2d0ffb7972498f93da858a5948bd856f2d4a091e4e8bf2d
        ]) (by decide +kernel))
        (chk 9 5 2 2 6 14 (p512 [
  0x25819789aab29d9689f22b057f91e374b89716c809fa0ec97868c547cb43ba0e326de24ac910957d92572d90124cb15f8bf04c204772f496ac6125b4786d5e7b,
  0x9288a5b5db788f2de47cd51d1fe4393e5191f4109f6885f61ebc8689db78a0bfd6f12596a827fa0c475993f5f2fdee2c482a743f65a82c347ba425261aff23c4,
  0xcb6def7afad48a9fa22249c0515968a32cc5198d6a20aa367a5c60862a7c6713acf09e37418935f84359e454b623986c9202bf2b8414bf68bf4cd0c57ea2b252,
  0xb1c8b997444bd9adbf5e21a4e89dcb96ea30cf5193e31cc33f96c649727b98e47b985c93afd24315064cb61a889730919e27e1260a2a5b21247161a089d9688e,
  0x4b631cbd3152d8b91c5c99e30e2a239353f48ad86121fad141c5191e16d877363c1496a0a314fd2de824b4b78a92121a4788f0dd472d10dee16c856397a05bcb,
  0x1faa319e3351703d1e1b30c3b966275868b88ab0d8217c8f2028adcd8e254a323caf9fe3b89e43b0dee5b07e278c131c7d49
        ]) (by decide +kernel))
       )
      )
     )
     (br 157
      (br 144
       (chk 9 5 3 2 5 17 (p512 [
  0x53e6823fd0529aa4e54ad9a282d06e65bcc934c68a0b4135eaf9a6a0c944345fb26be344c9a0ccecef72224a5a68094158d615f5690d318ead8aa0a80d9e4b27,
  0x4d982d328d635f30ea6a9298d2c929497aa0a08b699465a9930d94d06ceff101649017ca4a1652d5922a53396c35050858293388c95a216264acaabb45052232,
  0x1a2c91a2b994a2b0d17325a088a8d31eb15326934119a2034956da64345861a88a6b2963b4469cc6e64947ea2a4955b51d156990d2c51563c145a8b38099e16e,
  0xacea4a963ad14c4292a0aa54b648bf5059a6395f6983e592669eb4152e2a82c9419b0569b469987ec350124b0534c5a666d1866982c935ac6be1925a9fa7a8d3,
  0x4455825497234cf52c6fa931eb5922a9995a2ff15b3a92c986d0466b2a3243256341536660c734eb6a0db54b6265259d9e14169aa3298289b2fd2d21ad320282,
  0x2fa326cb2d86a2b5b59d695242c
       ]) (by decide +kernel))
       (br 142
        (chk 8 5 2 2 4 17 (p512 [
  0xd0f7aea4b4b55486929929a2a55a97e494ae9ee3d47ec94d14b6b6496ff05455a72f21a4a65aaf880b44f521ab5a08b5d057d26267d3c5ad9dee555254365f33,
  0x9af7839a659d7f41cd393ca45a8c15f5297a92924aa7a5af97b9a2504839a7494964ec71316287bae50149d9a56d253f4f5ae9274a5a28a901968d1494ae9a37,
  0xf5202415415195183aff8d0b596e4cd7602b52027babe679655d5051dd5e070d2d203cb70be9636f3dcaf415a96f3f4b5829514555763efe968b53d52d1eb151,
  0x1ef0541d253445345ac0ece2d52d19780a4a9f33e9ead971345112a24968269a4e82ab7015cdbc27ca31f28f828
        ]) (by decide +kernel))
        (br 147
         (chk 7 5 2 2 4 13 (p512 [
  0xe2037f5cda65aea22a2669fb615245bebaa3c95725654994869b15291a3074958f110a0972afdbe4aaa8324b9d7692f52ca34ece568c983c958e16f4141e5315,
  0x65c9d3fb3452e027cbdd7d31c25f2e6360ebf8b9b268e20e975cde
         ]) (by decide +kernel))
         (br 151
          (chk 8 4 2 2 4 16 (p512 [
  0x5b44498589929b18e998c13372ed111a4cd4aacad65b5b59e522f4b987aa36b62b6fec92e44ccb5648c9948f59cb04b1189a0c9428952b3afecb8f592cc62ad3,
  0xfd57b340fda0a62f564972193417cb1e2a20b7d63c4fa9aa518a3475e2d298a96bf5b7bc94a49313e4a4ccc6495ac52660c4cd62a6eb64cece324930f7b0ad4a,
  0xa2d922b6aab256a5fd04a0c1cbfa9aacc06660fd46972c91677eadb291fb59ae8ff1eac9574cf98c54a4a5220d494a56aa5817af5a0b254b2bea585cd0529518,
  0xa5bf44197e32559405575a965af9013fd0d2fa5e9513fd6580a0e8295f544c541d6310d5198fa37aad6b640449b255b2fc40457d930dadad6aa0f52b4ada6cb3,
  0x9baedcc3fd2d15e6393a519525696a7a98ac9a0931
          ]) (by decide +kernel))
          (br 146
           (chk 9 5 2 2 5 18 (p512 [
  0xfab4c04a4a0ed1a08cf334fd94ad6ce5f55f1f2afccc5865aaf9721370557dff114544d54966a721462d4c741d7cb0afe5b072728a9fa669615f56b83d06b6f7,
  0xd60e20cd34e4fd18e9ca2a81d2c99ac2297979c97b5f6935f1054a59a83a67692064e58a688c740d9a7ed0451e0a13a831ec99a969f33ca380840e0b11a48b89,
  0x9321aa5dad8f81854c466605eb1ebe4720cafa964fb3480a0a7c84f90105e448d66a528aafc9689aa3d2931e0a80a8454a6a223054052966941222a0d854f62a,
  0x948f51ea7e89b519636715aa7ab6cd8a91520b01968f53e4868aedbecf011625797e49ca47e9f24360224e529b81b4c68a2a298a313ccf418cf26cff2daa09a7,
  0xf05819412832928294bfc54929275925c8b3a0cb97fc55057e854ad30108adc4b180d54b3d7e66b518a1fe49ade99b2428dfe96a96a91465cbf4f98ab1c5058a,
  0x1bf62acd0c5252b7b254b29694a844e6c294be450bf486c1606af08b7f88b4a5eaa594b17e86a5241cb3a58c92bab732f5f11567adec5b3c0464a0e94bd435af,
  0xd9d06ff8aa8d9282bf421b01504c8c441470d297070f25cb46027aafc83a84a0ca486c16063254121a29eff64a73912df4b0afb25fe94bd43f90d282ff2828b4,
  0xf53e4436967fcb5691eab2a5339062e46027c9ea435292e47a9f62abf18a585297c9a253d3927deaa10cf1f259cff438549ea830f950506afa2c2824d
           ]) (by decide +kernel))
           (chk 9 5 2 2 4 16 (p512 [
  0xc1689fb31147017f94199d9ca0a5a828c9346628082d4b97e8b534da30d404b610586b453773312a89352d6a7d45814e42a5a25ce9f2d272a8d061a8ac1def29,
  0x1615bb7b24b92c68282953152eac89eb2d2e688c044c82bd6b0db7a8e2d29351d37036986bede1a266a0d4914da6b5a970d203334c42b941456da14ca0a0d4b0,
  0x29ec97a8c9988525eab581d2c16ac57a8ad916ff5453141cc564864a62fd162f55bd062a41c7fd3d5b03f6bac0d9e06206fd3e62b415a66632445d2d1141414d,
  0xb3466da25ab046686b51d6b670b6e24fd0fd527136fb3d042c6d6aecb42ddfb4b18968ad61065fb14fdb3a5a83c46060b35a8b164c1cf940c2b2f54369f2d16a,
  0x47a8b2d3c64d05fec7989674c4b3967b794f7fa0f0129241d3164941192a4a83757f9594e8c519245bfd8ef52bef999c5419ac94b462a5a5056b4b86a623365f,
  0x27c939272a0c0cf941dea29686c04f9aa9392830dad8ff1ea34d0581a0e9f1573d5fe86d947fa0a6999241cb3a0aff2e72e315ef410d353e1a53cb3b4d2d7fd7,
  0xbd5d169808d13160e819fe9f12a6290341d1e7f854a7caca0f915756b4121a98862992b52660241d3332462a3da2b17bd849989992af751f22bfb1c5b4a6d060,
  0x50462a6b5b53c80a0ebfc0c7eccca7a075d20283d54ae901202b7a0d73a7a0eaabfc1fb0d19b013fe063fda65
           ]) (by decide +kernel))
          )
         )
        )
       )
      )
      (br 165
       (br 147
        (chk 9 5 2 2 5 19 (p512 [
  0x91675557380c147aa9282df416b157aa0a20f5f4be0361a895d16b1d485354b48b8b0c5cb1b2b4359e922c6b99fc6b34c80abe9ef541482cc652186bdcc68ec7,
  0xd345cc980d24172cbc0682a69217cc943f52192a623260e5560b7d1ea34ccd1169780a427e973415f245f2e24a93d5d862a09f6297b011f280bd47c87780a4ac,
  0x8aa3a2d5ef6bb3ca490a6a495215ce0a474a922f21698cd6ad97968a0c5c8b92590a5a93243abb08ba88b1ada66088b64c04acd5521243432027a9873114118a,
  0xc50c5d1db9ad45841f1eb439ec86022cb4f5cd5d16a5791d69c5c6492d3259a405a6f51eb31a48d3212933dc52a9298921345eacf15e20298a0a91678f550cb9,
  0x23e62e8ecf4648f93f52a16e6896709359a74f7a94319a62a840f743b28fd549a23f4a9304cd8bb248ba9e57b4c67a7aa1c147aa5a5782bacc973dccfa1867ac,
  0x2e5c5c55580d1e2e34c8aacf251a682c047aa4a5660268ad48290534c8bc5492a2eb1498beb02a1c159e2856a2d41f4c68eb990d8464b22699090cd344f9b5a4,
  0xf984841612bd344b192a75ea27d1519a24ac9849f32f5644262b4710764a0a455a62d640ab2b9a7caeacdeecba8f4180869c55511927a91f7350c4062a96a7a9,
  0xaf7cc942f662b2bf44553d8485ec2662192d3334a6993093e42129320acfb2a921930950581b5d9c8ad3e4a5cca0a9f257e9492827cc544bd493e612cf22ab10,
  0x525f282cf47ca5e456824148ab4d7aa4cc49e8456cad3524829a6
        ]) (by decide +kernel))
        (br 151
         (br 161
          (chk 7 4 2 1 4 13 (p512 [
  0xe4853140480c943d57e96be4404f9929867b1fe3fcae8b8ab1c5bd618085b20325909153d48ad84596022a64b2917a45b1612af13a948809730957496c962af7,
  0x68bf252f5405fa7b16522a5450182a7cc94985cc9427accc3b7892bf47aa4b1519b016785733c234cf5998a61bd50713e4b99f015aa2c94a0216b01252fd8ba0,
  0x126c111e7f8fd94bd459c046699e3d50133c4f30d821f3154
          ]) (by decide +kernel))
          (br 123
           (chk 7 5 2 2 4 12 (p512 [
  0x9a3d8e20d3e59896adecbaa44f92eb50d1cb94c478dcd627c4fa4c7718f7b45c1c96a12404b621301336c216e623f4cf26284d74c38edcc506925252d285a729,
  0x2f531524524bd4f96696c24424c344aca187094c55b1505b4fa5a6992d0d93161c74a086
           ]) (by decide +kernel))
           (br 185
            (chk 8 5 3 3 5 16 (p512 [
  0x515ec509ab25692da62a498aa1334a4a2e125853119a45854a925757c26822429c91755253492cab4a62a49170915b8ba2a98d05fb01129809ea585294062acf,
  0xc669eb098a8ff20a7a89232586336131562844bf5090d33f6b6f594cc4849fa988d3474459fa8b96262bd4aecc6534926a66992584b54d4c98a8b52bd7b2633,
  0x1234d0916260c551d3d88b28e96a2a7fad47ca06c2c518a22b21a0823b161231475121a0a2ed322a62b045062ac735866aab1545c1c6995d2e4c941434dea7eb,
  0xc92d449890a4cf6d32bc506c69cada2a61290c54a0a5abaa5258adb47272a3d54456da4845e96a66c55a76108acb4fd5198e9ca
            ]) (by decide +kernel))
            (chk 9 6 3 3 5 18 (p512 [
  0x187eb5608f92423258aa8b4c7a9925086eb0a620dcb992c541b88d4b88d06ea30fd6a1268d2c4c557c24f620d472cc9a9529722b052de18a4357ad462b4d1707,
  0xe249535525f2275297ac24b6af0c54546e8b8c5455173690e455213e4461f85aaa4203172d59282c548ab158e20262a8c070fcb38488ad043e4753fd470909f1,
  0x5925abd62a584b56288721acd87cc9b1ebf159214b47aad48e6b63c5c5a9264b9a64050924277076435a64bbd41eb097c8c55eafc362a42d61a928f940583150,
  0x8c92fe6292c5433e428a9211297e87d47097ab0c505929287aad589808f50fafd9489a924752922fcfafd3587ea047ea1a8e92d236db1512d2d5fb292927a85b,
  0x28a8595fa908e57a242d12f48ac965a6b698dc9287eca44a58f69b161a415254363a17ebd4162a3f531524495fa60a62a384862b4c6565258c3458bfc31682ae,
  0x1435fa3e4d14344160294c842d5255ec558e14984ad447602fd4b92124a86d9463af440485a497ab518e4ba6b2d6682fb447fa2a7e972ad0932f61b8f0fc94a4,
  0xfc544784f91e6128c862fcbe3e4f52396112e27cdb0d3ff1e584b11eb291f892c54c50a94996a1187e390c921ac5455261f1a27ca6292ac4d6d31a23e45cb453,
  0x6a5bcff4a47fa52a0c850d7e8bf33d352359a9724a314ff4352124a5f9eb297eb1c448cd152b55885a9fef52258e21a5aa4b2d5953e59498a8d0925c7d24ab55,
  0x11d434689924850d7aad44a57e24a7cc357d648f96790d416defd1294d6426893e86b347aa0a8ea1a404f54a5
            ]) (by decide +kernel))
           )
          )
         )
         (br 144
          (chk 8 6 3 3 5 15 (p512 [
  0xaa5a22b494b4bd5fb1c948a93f6029287cac27ec044d515b6ac725638f93d5255796eb627cf924b9524a7aa536912931e02af2023f440652639fd6a8ba1c5ccf,
  0xd1c669fe3fda6192a49467a9695ac058e2bd2d34cf94591514d4e6de16dfe5447fb4d393f67a3f6c2476930123a4a571b0bd6e64b4585eb292e45e84f972835,
  0xa58e864b1cff9aad42e60a1ad927a828d82f5a094192c54b09fe50d625b8d36053592cf47faca5c9f234c932f4495a67b15e495a66094d623d62a2b6f534525a,
  0x332c1b1d6f3fc4f8968b1923256f2fd614e97257c24535925b5512a4afb78c7ccc94a19a622c
          ]) (by decide +kernel))
          (br 139
           (chk 9 5 2 2 5 18 (p512 [
  0xd28283a8f25092a4d2da4a07297c85496a4a56258532bf252a38094924c96894d8d6d7edcc2897231e49c553d7cc950711db9a9227c5193f737ea0e81c0516d3,
  0x5ac34bec962ac71822c612afad849c95012027f8f58ab1c80abca49ea809253d4809ea7f5a9268ba1ca49e929504d11725e9a30d17268dcdfa8390d10d51d632,
  0x26a9584bd47aa6a504cd3145a992a0d246497ea17ec069e17e968fafd0cd7aad464942405823f423c256a5b0a24058262861d04ff35a5a3e4fd1f27ed3c7a8fd,
  0xc045acc37ea6af59e8bbbf4b0915a89777ebd458d1d7ec0692494585152d6925045c98ebf2d64afd424324cd496a25bd59224a490693116a0b15fa3f561144af,
  0xefdadcb4284bf21af532464b461240c5aa2cadbf62a3244258a5295e5e9a22ccaf175b99eb4164dbcbf1929e97e504c557c345ebfe03351faa392a808af2e49a,
  0xf54759d056b2524a3148d3261224ab6d3df2282bf192b51420fa2d2566886be4c51f3713f4b89f35f9e8ff4345b5f33d4968e21a92be4456c257c24a09928e98,
  0x196107ca8ec286bf4cd1f23e5fa68b1cd628e81a0253d46fd3d4151a0afa5e97f4f5b62ac71417aa06af14f22e82cd6488196262c75155342c6a7b262a17c875,
  0x27a22d9b093f4688bd17afd3458e8
           ]) (by decide +kernel))
           (br 131
            (chk 9 5 3 3 5 16 (p512 [
  0x4526404f916649d7c41a7d0213f3926487529ec2e4ad3b94a498c713d664fa2dee16d2cb6180c549696a2d5164d462836bf22d5f091a6419262fcd159bde8f25,
  0xbf2bede2f6c3094b67a2a234ec698c050d2125c8b29eb09a88c9a0d362a17ed1314a492620c935f9a76917a2b8bd4fb1c63a1a27ca56898ab51038698e0e64fb,
  0xef1d192b58b3af909439032a4d35c8931529d16a5ec0c849a627d7a5b5092bcbd4e9734d416c228d8e32457e835b16a9695f092c22fc9fa8c0d8a5a5613e42cc,
  0x18a5fc34ff2f6b48b1404d12f45fb156a579ec51915274c55aa828b8489ab04c70992d61a63b34c529e29f0d31d9a27d8a7b106a6966262a6b1cb3af8974fa2d,
  0x881d05355189ab34f628262973013345ec2517312722fcb56295180845bd44ecd47a9fe5ccc62a262f5286304c7548a4dacd153da681c048a99553edf5b96897,
  0x74d61a18b013d53ab52024e5015ab1c50d3584987504869ff09648cd2b34f2738719341629414245059284ac4a7a95ea7b13a638ff4357b31cc1668a57aa2c80,
  0x1feb08c148e7c4058a5e94f669f45e94
            ]) (by decide +kernel))
            (chk 9 6 3 3 6 17 (p512 [
  0xea3ab6a4a415ee2eb314e4b2a8325476033526abb8f79c901ba9310c998cd62b598688ad06c24c47ea5a9a97341594526625a57327da64c65a3456a84c75ff4f,
  0x74969ea92c24b5b4a0a35f9a65056a18b7741a8659c751592ae6de1ee80da480ad44f6a27b9312d6036b0a5a8a93650837eaa2344b5325ee6848adad3980d047,
  0x669ee3d4b4c25922a57e3231d454af115b7916b72fd6b2992d0c829a67b905425414f4bf1fac38a8d14c4f74d541928f94b5594d4495f226a52ae3893e55980c,
  0x31516f1d6786695dee16e83b7c956b670f5404ff49b1a7e9294056a1ead14044b5a2ae97efd0d1a4867967294d602b58e8b51eaa89353e4a8c75736f4541ec91,
  0x357a0c5a6523f494afe3a3f4ad252bf8aacca6a825ae62b196f8ab4e4a434829a22e5497e906525ea4747ea3ac534e032907eca6ee30c94afcbea92832cc3f65,
  0xa4d6264c35ae62bf8e96b2dac90506be6b6eea35fb35053dc16b9497286adea35faa468972648b72c2c90c95193abf668937b81f25721d6b35afd52116bbda4a,
  0x53610f96d4d48eb44c4ad30929341b7c04828a3426821acb9b4c656dea3bf4b48a496d7e82d44c48a399e7aa2dfa22c84afd4715948c13e4cd19efd2d27e8fd5,
  0x86d458922a86e34449635de1a9e9eafd1617aac6b5949635f4ff2d67ec34cb962f5a0d2458941594baa73295349ac761a4a6c21a76b1352125b5f9164d5a70d2,
  0x652d1c8ada2d5618a8b9131595775cca56d4b5fb0d1398eaaa28e8315d50507754e4699fa2132945468bfd073d5b428e4a9a72986d8722f522a9690d9c97dc48,
  0x891a7511555cc1417ea35cbe41a65fb0d417ea12424fd66c54a8905baa7213994b44c59eaaa26b2908354
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 173
        (br 139
         (chk 9 5 2 2 4 15 (p512 [
  0xc6524a464a5afd10d53d216496b09b78b547dcca0a5a4b5fa608c92c47ec943e60f2d94afcb79253d5fa3d46498341949094b47e96a1cc755be12c986a0d5e9b,
  0x204ae5b8f54b48fb9d0652bf1153f8b64788f5fd7c5f860b246089d435074956a4f0fd26652bf2b83256b0913a86bf4fe835183261a80a8f0912d4d4aead61a2,
  0x33282318364189639b1cfebf282969fa278cd96a50b04cd16a6baf88f24ca4a5a88ca57e23c21c9e3f51e570fe121a09627f2b91c7e9823d4fd9687adb5353f4,
  0x1fa852aa998a362a424a4c54ce6a2aaf919aaac251a295faf528236aaa5045f27d5541af4454a32cc99d7d523d66a4258a4a5fb2d6383bd047ed847e83bd0653,
  0xe8482f96ea3b99fd0617a3453e831217aa5ab30c98a8491d6124259aa314154511868b780ccebeb526628296bf6c223acd3f4494f57e9214b59b419490948515,
  0x9915486bea91eb35282fd96b1c908ae3f89328d8e28c7fafb344f9664242fa12f52dd4621a5c85784a8c8e27c4f23c47bf4b724a8393e27c8e31b1c3f5018ea9,
  0x2c6a787aa0e6631a8ca8a4a7ea124983fd6446cbe8211a999415f65f15426aa4c5254bd3320321a481524e8fe5e935e87ac54b
         ]) (by decide +kernel))
         (br 153
          (br 77
           (chk 9 7 4 4 5 18 (p512 [
  0xb8e70d7bd7c4051d09adedea80c845a63ab29219ad55a64247ea031516a88992a4a0f21202445015aa62f7a0921212a09eab52023d4c925e42282c98ab4ebeff,
  0x414b66a52ad61af72027c942302b2a74f51f2bd31422ac986b042be0228da2b58491d24a80a3a324b54761b2121ab0959a0c559a494b6a3b0d69925222222b52,
  0x8892990be42832db0a529096b43c05a61926197b211929ac343b9ac5bcfe874bc1c96a12a0866e5a4bc452f479110ae66c8720d3e3f89f2b4a521d1ed323ab59,
  0x49652bf0b530cb150565968fd928bd3f4f590a3a27494cb43e43921ec7418ab4c618a196eaf1fd92182c93356a21c9328c40abd7e1532144419b0d96a432924a,
  0x2128ab24b521a0debc485594a5925aabc84a828e93516d7e9a2425412c59ac90b0b136d589fa4ea6a52ad61a28290a52c922b2d80a5c96a8240541b088ec0515
           ]) (by decide +kernel))
           (chk 9 5 2 2 5 17 (p512 [
  0x8d8f015a9252427ca3b0d6992512523b115189a97a88ad53f0d1a65299227d7ab924a8e97ac77b8809113f51549a5c8f30c6a572406d2b70b74852588b25ff5f,
  0xd53e1ee808b95247550480da5260fd5ca94992c4a943b4c9f7fa5c6097a7e87ab1c5b20cc322a8f648b7c052509380b1d7e5052106351bf4928c95061ad10628,
  0x40682406d2b769bfc278c1319263047a98d7e0e33518c8f638f51fa2fa4da622a68afc4a953073dd0e4451d4544565f5519a3d50d4066b2d19a5c888c1cf741a,
  0x5217a8c77c9413e57b1521b1d69cbc809973f50d20f4118663b273625a30c8d264aea30b52a586876988ed04495476b0c796b369f5fbdc31cb7a091522ac30fd,
  0xf2d5fda624b2d5fdac5c9826390941cd791c55c8ec75a8f534496a12a0a2afd08e426aeb5282969015052d7a9a2c75f8d108f31cc35965b2910f2124a90c1c4a,
  0x21ca7ad4252a0ab2d13d5464398ed322ad587f438c74fafc4ea1ab72b2a0861ab27a98
           ]) (by decide +kernel))
          )
          (br 131
           (br 37
            (chk 7 5 3 3 6 12 (p512 [
  0x6af1065a97e3187a98282c551a3f8472fc9684252958bd4b94162a8d2be7f3db1c55d7e4b8609a2a3468afa8cc73f83fa8cc72fcf63e5052de25e1a2b28d36f7,
  0x60ad40472566c8413ee65cc8e202cd4557f0909e4a84f2f57e11f091ccf6424bd23c28e125ee2b0d4da5c97a8e9492e08d4b9f25fc24f
            ]) (by decide +kernel))
            (br 123
             (chk 8 4 2 2 4 13 (p512 [
  0x209ec32428ab25525e93e242d14b911485255f8829a32d20b211a25ec956a34c649a20a369ce4973b8c7abac4bf1a658c46abad4f6274142bd92a42f94da3b41,
  0x8d7e5bc86ade8ea752e17a3bb4c9712dc798ebf479ec5e8c53364a848bd90866cb501b784fc45091061fda6f98683b95d0516a8710988a6a8aadebf25d1e9b22,
  0x63a15115f8fea318e28cc341a7c2d5a64fa1c848c6b590e971a2318575f92e15c1bafc975186393eb506ebf41a3c09e9d698abb4c471a67f5193e345252f4abe,
  0x31c688c3928
             ]) (by decide +kernel))
             (br 61
              (chk 8 6 3 3 4 16 (p512 [
  0xd48d64b0c96aaac4ac24b7461bb34cd9a620cd3a089f82d3e2a26b714252d1a6c54a4b298153e8294c54969418aa5262897ac48ad94a527caf2438fd1afe4ac7,
  0xbc324bf39c2682af1f2264b18e82bb4c7f0d13d5a7419092118c8d1465a91c96a3a506529709ac064247afe12202c512e23da6b51929685189746e8dea1bc243,
  0x618cd346c709b784f97213e7f3fcbf66c2461b4ce62025062ad309b66c251e9708fb995a4b92d5beaa4b5155550d2aa96afe4a0bd0fda64fcb69e4a4315f25ec,
  0x46d5aca44350106da27c8934da9e252d13e53d61dbe5a404f511e61af50d8a8cd4546691d4465a8aca45e9018a9f28f5fb4c0c9a0c85a63356a1862752996b4c,
  0x15c4fa0c73172bf12d29f6fb9899324b95f84727c7f2febecd0f5416528093d1ff019287a99329a0866b45254f52112553d9a9cd84314cd588d130d5a34
              ]) (by decide +kernel))
              (chk 9 6 3 3 5 20 (p512 [
  0x4cee439fc3e501455a68f5185897a62b4c4950997afc7f125a092d484f9126bf94a1b47579050eef5282828b12c7092f5ea5ad0e669fc6b0b12f4d66330d2e9b,
  0x4c648ae7c93cfe16a435210991c4f1f257438f91527cadf0120315478b123b2924a588fe3ec34d198666a1a2c683213b83bb365706c849573196e2bafc2799b3,
  0xa20bd8e3b823d47093192d50490b453e22aa35a890b4d0918c6e2fca3a2a633fc9ea7ed64545f93f2d43a5c27a2a455219481f893a0a9e9515c810c93d5fe358,
  0x9a4292709478934751524a90d8454a222a6428aca488a528e8a98aa3da62f43990a8aa4c3e5265198c4e8a32387d424c62b8f524c499cd3e1b11d84dad8ebf1,
  0xe27e12a30434fb1d0621c908ae19a9f4245786a8cc723815c378aa8c430fe62a024b50d504a0c86da2750d8eb4c1fc375191ebeb52128a815e5a499870945652,
  0xf1fc499464fa0c6991a6491e5a23ca384b1c4493a138ae254be4a49d0c780c551e07623c868ec7eb73f91121b1548413438f52dc618ec4f1a22f94f4f8a7dcca,
  0xde9e18ad3454a78fa92ca48e1fc6981b325a25722a9f4195f20c8f84a8c6497128c9f929863d4cd0f56497ac318a23cc364c962a0371e90aa3086ca5a27ca028,
  0x1558a1c476525c4505fe86c947721e422750d45492c84b4ca4feb70689b5574f61a88858c9511c29298e9294f50190847aa4a0c362a0c347cb49e8fe504a98aa,
  0x122c545417d
              ]) (by decide +kernel))
             )
            )
           )
           (br 97
            (chk 7 6 3 3 5 12 (p512 [
  0x497a628fd57cc598d05ea3254182c545f97234cd79a6851a6a920aa0cb5a226cd317e69a2a90cb5496492918eb133dea1ef2126a6498f091a264c347ec56bf25,
  0x250584b3cae9053d53d7f92186a131d109909fa1fa62c368231cfd315494f5439685f5a27ea9468a42f521b3169ca462a1a3249f2fc1830d50e132d575550b16,
  0x43484a9264824b44bd968d341662f73d44161a5
            ]) (by decide +kernel))
            (br 105
             (chk 7 3 2 1 4 16 (p512 [
  0xd0bd4b5a25aa6c64ab58a506521612e6c67fd05514c47a963298a8f74347c963a09ea326bf1590c947ca6286862a5a58c153d435a2344b91f3290bd7cbde4b1d,
  0x720c564bd56a43a634108a97a82d061a7ac845954132418a66aa6fab296560db4f5564506daac9eb2125a4392d3f5364798e5755eb5868f58aca45ea922f52
             ]) (by decide +kernel))
             (br 146
              (chk 8 5 2 2 4 13 (p512 [
  0x716a5fb14425923256b1511e5bd3e315155f8b34d56a3468adb531649ad8f5f1f2508364d9652b54784a3a103094745459252c543d592408c967cad66a6ebeaf,
  0x153f449a53016283995c6727c5191c630d852a2b652d46e6b63afc8aa7a67a1a0ee832fc3ba6d9a47464c251518acd3d56a2f43e65aa54d5417b90d4d56107ef,
  0xf65192d7b8b913e47b1cf7358a32c266bdc63d8e7b9af47af0b9b79419492926d9a2e4a49ea96e3d6a12d84aaaa0a428ea4c8aa3a25a7ea4cc58486ca09faa89,
  0x1214252d2fa9abd4484fd82a5a6489f23cd6c73dc27e
              ]) (by decide +kernel))
              (chk 9 6 3 3 6 19 (p512 [
  0xd5312862b411367ea92a19090f551c36a5e129b109be94160bf43f546c58682c55db6c362b2d948c73f5153dd0914a9a8fd575eb2d252848e6578d17aafe3ba3,
  0x15e9b2b59262875146cd5acb4565920f551d65615f56b5f8496d3f555aec345865a82abb432c2638406830d3fcb964cc62a26d094550d07e98ac91fa62bd61a2,
  0xdaf92d3d5312624d9ea63c145e965af8cf96a0b0d688f72e4f5a09634b4b19feb5096af6c264935566de7fc2431559604ff192acbd56a58d8112f591eab526a,
  0x3f4b09ee58a8626e2a94c244d62b41989095048aa43312124262a90921456626b5f8dc2c4f798a8609b3f5470d1fac750e5a33eb0ab30120b31080a636556593,
  0x682415554b4fd26a3f4c5a0a0b7313596a0a970b58a92d90d7c252d13e65a62a0a0fc8f6383a9f246c24f74159e6b2428a89ac255d1a24f97b415a92182a6e1a,
  0x5868c73fc57d024dafcb0c16621a5615057b8b58ac36421366385198ec97e8a36289b3155f0d24349165b69fb0194d0425d5f2534733335848ff564b0936c53e,
  0x4d59262c04ea2b29ac344cca44d61a7a9ed9b2d416123f4f5456bab52b27a8f93d47cb16c232559b78cd7f8f50ca7a98a57b241fa7b26d064b6be5e89726d5eb,
  0x8287aa02c92ae4db352f158483161aa1c24d1476bb2d109809ea4c543292a1cb4b7ac22759f5f9087121463ac294a872d09f2f59b058aafc8e92121a26d42165,
  0xa42d11ea4a521689ad8f0523a19b7331caf0af4d9fa972ca949ea1832931d4266826eca750ea668b12f5369786959a495fa1c84b7c74406e6a383698f8140592,
  0x4c57326aaf146434a95788d63c555d21a26a5eb344e9724a5eb2147612484fd2427ea8cf76887ac2494
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 181
         (br 77
          (chk 8 5 2 2 5 15 (p512 [
  0xcd9b090a3b98a7cf52556506fd0f94754641d5e51d337eafe5a6052d1253f65b6f27ab4849c54fdb9a0f0d2e61f2b99fcbf41e5a99a2b2914f5a5fa68bfda717,
  0x29292b6cb68e25b0d4fafc849254b5f206713afd3b5f2124a5f208c7faf90e977bc1c2c4f9848cd4d6e683850bd499b34b51497aa1a16a9496d64bd499b467a5,
  0x9f578f518666894cb469aa3417ac5496a62888af9488891a8ecb59b09096ca68ef94b85495c4b414872528690e7f0ee439268f040c951d1669930c46499411f3,
  0x848cd5f9153fc60886b356aa0a0a8345854bfd0d202549ea7ca1b251053e61b292df1d2822f4a9478ff4448b23c47aa602334c982c55a61a682c54526532d2dc,
  0x84c951d11da0d9c80d0c96897609fa7bbfc3e49f4f5592b341
          ]) (by decide +kernel))
          (br 123
           (chk 7 5 2 2 3 13 (p512 [
  0x46037359886a4eb33f89e399fe999434750d6391c15cd62990e4cc9e3f91e49850c7faf85ec713cd32393f0711e23e661cca659ae62d54721c4f27c8f839fe97,
  0x5992993927a0c048f31c9390549cc9b3a6627c92cce875f21a619294551d2fe7facf253589ec7492d9e66474bd18629c954f93b4cb983
           ]) (by decide +kernel))
           (br 131
            (chk 7 4 2 1 4 13 (p512 [
  0x534c0fc1567a3dcc28ecd96a0a2d5058a856505639fc49a7c3f93e7f9ac8e51d6f2de498fe81b1466c55a75f0f55e986207150cd8ad1d6f4e882abc8727d2697,
  0x127669828a93a0b32949f3d602cd5acb4a7a4f0514781a668a906405470ff035b98e30d47ab926d325282905498b
            ]) (by decide +kernel))
            (br 127
             (chk 5 2 1 1 4 11 0x41a62cf34d471868ed7c8ad041fda74f1111ea9757d9eb7d0c4f65aa1c5c96813d064bcb59b33 (by decide +kernel))
             (br 139
              (chk 6 3 2 2 3 11 (p512 [
  0x6284894fc05332524195d5bc629fbaf9e99aa793d18e949614a5429351ee664cb9a9ef91f3254c5a72d2921f2c7325619892d66c6696a9f4761b5f1317ca4b43,
  0x4c54f1f25e96ea7a0
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 20 (p512 [
  0xe0b6cf5052d2f67ec54a09418a88aa559e5fd3ef54b894c04a3b1494d9d7f126bfc9424e9e1274f5fe7b1d13e17c9f6389fa796a3d5319e97f59c9392c55a727,
  0x1173159eb249498ebfa865454725aa0d84a393ec7b98a1ae688b370ef5418cda0c66dcc5ce9eb519166ab2202c994cb45841fb9d1c3052d5aa7c13ec798d7c8,
  0x93acd808b0cc68f050c32649f968c72949927cfe585292024264b0567a84b3a0a20a651dd9a7e8afb3c6798b3125aa0c06124c48291280dcd258a96f3152917b,
  0x6224b5053f62b6109cd1e0a27d4f51b1ee6262b94a44fd0c59d4692afea19014a63b03c39091a26694653e83013065be9ea187f1665191ecf306b7988c715e52,
  0x49735882a7b29a3915252888874b9266b12e83b39010d72516e8a9479e96faccb6fe1069f21e9ed32fa3f6629e88293d416029894f51e83291012f67aa18a92d,
  0x34154f50506283012850528e22acda095ee62da8ec3543af91cab93e57cc327a9f4e90d4555f252b99532d6788293194973431ac9edfce63d4af2a51e9719a41,
  0xbe0a474b091d59d0c86a3b73af9754148f2dc436525bd9c64ccd6f53e8228505494c950428d9282ae42dc653f9ea8f578435826694fa0ad53d4fa0ca1a0a4354,
  0x64a0b254cece4b505a1d7c21a47b3c869fd6a60935263594f6fe5be9e1fa3d5019ab3ca7a876f26b47598b2ca49491eb55b85b9467cb3c5996e2d51f731f2b7e,
  0x4148a94996b3c5196f4711151e7a4549f1fe82570b727d6a8f1053b88adcd7f50d3a4485992db9ade8ac157f6785bad51e5cc874fe1c44515868
              ]) (by decide +kernel))
             )
            )
           )
          )
         )
         (chk 9 12 5 6 5 17 (p512 [
  0x7c348b94734d3d203174e8b6a9341b390117e3f92f2d10196b4cd79a623cc65babe0e15f9ba7dbcaa89d2252f31446c05a68488a9fa7bcb555a7a82afbfd3733,
  0x5eafeafc24d32bef920f0197a822432d505ee4b4f51926997f078ba745256345682af95f5048f475eeaa8f713161549a3cb420c9a962cd849f3558394d4451da,
  0x5b64a8ebdece14c33c5b41bde9e454f70973ba9e578772bc9d5496e830ec7a96e16f2d46986d38390921257d418acbc9692d88a12a0bdc1fcaf5fc5c80a6a7c8,
  0xb1583c5e1a9b18e7e87ad354729341418a0c5486a4da60eed32aa9e8a9b0ade274ee838b9494b484a62a0d8424e1aa394dee4544553d49506c914986b4c2a506,
  0xd2f5660e15f018b880c547bc1d1747851e027bdcc849412fcb580aceb6c552528e7b82fe2b2d5561233482bdd1592c1d4f15ed588aa8e8e4798325b155369e1e,
  0xad321a90d7c2936110980b1c07c84b1d26a391ee72727a4555f22b0da3c1c8090d30e2a202cd31e4e7f91583a5c4f95ea391518ec1b4ca7171418a88ab4e4a3d,
  0x3444b61ab08b36081f23c545cd8351e2
         ]) (by decide +kernel))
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
   (br 123
    (br 90
     (chk 8 4 2 2 5 15 (p512 [
  0xa2a445a3c2c4c95e916548d3235fe10e59c4485247494fb343fd2358932648d6324b60fcc926622c5809494f45069654c349ecac9ec048890a8099254b15fb2d,
  0xb94548d6297a9f8885eb34c50ae8b0c74de4652e4e9988562a7e9301127486568389ea4a89c44324ff3490a7110689ac495911629069b9074ae1a5254192c159,
  0xb24297a8a85eb37272b721898c52f64a4252124357192bd95bf451c92c8d1d54ab222cff64894a3b69544669933344c8698a455168f0f631c872ccb91f90a2a4,
  0xa931cb348d0744c2c64a4aaf48896246972408b138992850bd49e5653e0e127b4a925cc952356417258c464a5ec2492a1b4108d2c6d72966c149499a62a
     ]) (by decide +kernel))
     (br 153
      (chk 8 5 3 3 4 16 (p512 [
  0xa2953512952a6aa914b5d129a0c0412e71134a586cad9215292aba80c745055269cac518da26f314051d4ad2554cb58a28e3e54194c352557c5966ea0c759afd,
  0x9b1129a5048d88a3a91cb58a494aea122227faa49948e5ac513750523889233e65acd18a669fea1246334911e622b94f8d319a86886b4d2b7525ac5a4c0495a4,
  0x9f0a9628219b49166a1d1ef913522e5a223415e91d48c4ba5210d0725c8b479075fc447fa465fcb463916a5668954d4ada1d777c95d42492a464755f2fd4148d,
  0xa3c1d4129b2310e2d932336879b92b4d6829183bb4d359695124b374ad4123a95b341de4abaaf5234f82f247091a65492a16d4dbaa4a9a95ca0a4648d7a66a6e,
  0x4d418f2555d499b9b438906
      ]) (by decide +kernel))
      sub_0
     )
    )
    (br 153
     (br 87
      (chk 9 6 3 3 5 16 (p512 [
  0xf4a340b34b0a9e66b1e2a475616252531c2aa7dae5074059a52a064226a5ca524f52b8ab36122aa84cadfa23cc91079088b3ee2acd2ee45583afc248ebf52ef9,
  0x922752f2ba086292f2b9694d4b49695daf89d334af651268d1925495f19a64d662a4bd04889469f7dbf4ad8a12c5292a8325024aa9f2b45c95a2e7db120bc9b4,
  0x3da48a4ac44d9525ba3a24da64f94d4a692cd9093d252919417db3483b4c7da0ea3107a3afe5b012c6594d3476564accd4746292f0913f01aa8c93155b21b171,
  0x4a54d1a67db1458b26362c2a0aa49f45c83ab6d329a44992c729a7d94f56d8a64c6e220e2648fbb1a13412da8dc8c7da363158f5523653515baacf0d0b15a59b,
  0xc6c2c48aafeaaa0886ad694c1e5b4708f8d8c58686d20c8f7d8fb20e9f2308d4d4a95ca7a3a93a4aa5c86a7a48cc95e95b2124b99afb34d0748e2a2a55924a71,
  0x10724c6d0c93693aa0a5213a7322e2a812ee4753545eaaa0
      ]) (by decide +kernel))
      sub_1
     )
     (br 87
      sub_2
      sub_3
     )
    )
   )
   (br 141
    (br 153
     (br 155
      (chk 9 7 4 4 6 17 (p512 [
  0x3162809ac35a8c1b34c2fc9f6989e638e651a1c8e93669971c18849fb41476d6b710d47486bf536cfab85096b2857180a7c9d3244b13c8ea9acf13e67add16cd,
  0x9e18250c8ccf4f9cc8e93a8086781d62974d8bf17c7aa74c514f56e22b293ab72228eb3c26d6159622162c9425ea34cb72ca889ea68a6ed64445be6e9e3f5198,
  0x14a1196f11b79924c6ba2dd7e13f115767ac52ca9d51965435312928889b7dd3492c759efd0b725e026287e30f6b45c529823f06493cb55b9015f8bd29a8ebf5,
  0x17e4393b9310e4aa02908bd3453a751114f9923270690a85252aeac98a5ba028b548344f5526df591a2118f5bbd34a4d04869a22e5491193d286ba60d536b16a,
  0x36f29536ae8bf1ea8917298d75a62927a9cc8eb4caca629ed75822ee9b27c8b4b8952b29e9594f6ded322c5fa7a23a52932d31cedec16291d1936555d3a5049f,
  0x8854d4622f545cfb18218359496ba566a30162b4c445a2222a6d44536a301275ea3d48896d7ab4e3a21c63069942f5426b25fa8caea2d8a28d2192b1c0756899,
  0xc5ea2ca8ba9a566024ebd6a22a3014756e4f4b6c24849494c6a2f530686a9aa4959a8c058ac1157a0a428885ec75258085eaa260c05ea53d251eb51648bd4449,
  0x9748c9d4047aa922c6a226d6ed11ea88b2445989b7949404f554b142f61a4244da
      ]) (by decide +kernel))
      sub_4
     )
     (br 87
      sub_5
      sub_6
     )
    )
    (br 155
     (br 173
      sub_7
      sub_8
     )
     (br 125
      sub_9
      sub_10
     )
    )
   )
  )

end OMA.W315_121_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.W315_121_H2_R1_H2.closed_to_goal
    OMA.W315_121_H2_R1_H2.init_r_bits
    OMA.W315_121_H2_R1_H2.init_b_bits
    OMA.W315_121_H2_R1_H2.main_closed
