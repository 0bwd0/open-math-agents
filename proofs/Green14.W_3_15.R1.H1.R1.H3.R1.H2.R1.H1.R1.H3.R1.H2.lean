import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Green14.W_3_15.R1.H1.R1.H3.R1.H2.R1.H1.R1.H3.R1.H2`

Credit: @Goodideax. The 512-bit-lane SIMD `reject3` propagation and 3-stage bit-parallel
lane-splitting framework is adapted from `proofs/Green14.W_3_15.R1.H1.R1.H3.R1.H1.lean`.
-/

namespace OMA.W315_119_H3_R1_H2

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

private def rootRA : Nat := 0x2000000000000000000200000800100000000000000000000000000
private def rootBA : Nat := 0x20000007ff400000000000000000000000000
private def rootRB : Nat := 0x2000000000000002000000000800100000000000000000000000000
private def rootBB : Nat := 0x22000007ff400000000000000000000000000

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

private lemma init_rA : ∀ x : Fin 218, Bit rootRA x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 141 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_bA : ∀ x : Fin 218, Bit rootBA x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 := by
  dsimp only [Bit]; decide +kernel
private lemma init_rB : ∀ x : Fin 218, Bit rootRB x.val → x.val = 104 ∨ x.val = 119 ∨ x.val = 157 ∨ x.val = 217 := by
  dsimp only [Bit]; decide +kernel
private lemma init_bB : ∀ x : Fin 218, Bit rootBB x.val → x.val = 108 ∨ (108 < x.val ∧ x.val < 119) ∨ x.val = 106 ∨ x.val = 145 ∨ x.val = 141 := by
  dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem a_sub_0 : ClosedState 218 (0x2000000000000000000202000800100002000000000000000000000, 0x20400007ff400000002000000000000000000) :=
  (br 81
   (chk 8 4 3 2 5 14 (p512 [
  0xf879093c43d93244c050f21280ac44e91ebd8e8f14fabc819965786b45cbb13a39976f92dc2dd4a7ca25ea1ac7315f074dc39add7a23c7997a819e31d2e55a91,
  0x3c8eab54a2dd371824a6969bbd440cc17a841196a92c95aa592d3ca594b9ca7a16f439b8bd17a2f848991ed722dd299682d9645aa72658b7398b778bd46596f4,
  0x1ec8123e895b9979f39bd43b88e1b9373985bbc43c50f8b8bb3c56e9bc263a21e78cc42ede24c61eb755c5e98307197377a898a0294bd4819e31d0771cd6e65c,
  0x789e645c6295a788b745ec6738490313739c248795af18ea945b90743cc1cdd8e32e065d9e24b51f29654b04bb4e4f1b191711a5d9022ed12b732c298c10d68d,
  0x22f354f48b89bc951d659761dc6b5b88e9967727ccf24a8eadec67322e5b85bc74bd398beb916a
   ]) (by decide +kernel))
   (chk 9 4 2 2 5 18 (p512 [
  0x718e5b91e45b5d6a3d42798abf2f5212025fb1c90916639aeb524284a554a2dcbb0b781d34c756ca6b047a8e66bb1425b111bd12b513631d2a4b52590a9552f3,
  0x269a98a7e1ac1e4b6abb11ac85bcdd2da6bd455cbfb193735609ae212d70accdd572c6ee12b372c5aef52126bab58e2965307d23a9b8489b7a93d4851d35adcc,
  0x255765fbd54e23eabd5430696f544452deb016385bbd65a50c2dd7aac99252c25191315f94d3252a31d62f514d244ad84a033d17e2954d7acb66f0329e878a7c,
  0x2125794b92a328094b7ac7c3c95e3fd1f44a6c136952fe3b3f5b9091a4bb2943dae63c40badcbb5a8bf2d4bb4ec742af4b1fd195a93a245765f8aac247f80c94,
  0xb4c95e56c5c3d4ff5da9c2bd960f6bb35d5b090f90f9538ef435d95e274af65c3d2a7308f2959ea08cf568f55d9774ed4b1775363a30456a3b3d4ee12535eb57,
  0x390853e631d3148393265d0c3d4bd314a7204af5b9333d16e7a97a489e48b88907546912b511a50aa56f091ea4652d80921838912dd4ec1358ad32ca1997070b,
  0x5ac14745a8f28e8794c4a564c244f0b7528af6291d5abc46084ede292a9696b3cc119e609e56a0b75a95f1d2132515e4f528b5444af14aad264c125a8ec058b6,
  0xfc424cf4b5016290142487982b516a6bab64a14c7725ab735d7a29c7735dea55cab96f3f17678b3c5390f5d96b310b53156e7890f3c59689172989eac19e9592,
  0x99f571830722e5396a6f9daed7731c2d61e1327b1bcad63b5c63aae305074dccf9daee33dae31d3b35d5a254c131cd752a2ca08f5a589e5f8a5b1cc13c4bf45b,
  0x772ae23c7c
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_1 : ClosedState 218 (0x2000000000000000800202000800100000000000000000000000000, 0x20000007ff400002002000000000000000000) :=
  (br 129
   (chk 8 3 2 2 4 13 (p512 [
  0x54057eb10a12d4a51eb3b5046695e07d12b74d9460b79c95a9b28c8f65850a62aa95cb716ea332d7ebd0bd2d53627436ad5161525a99663a6c57a2d4a4e67ec9,
  0x7e8b32cea11a88c06761e33935d328925a4c897946b516e63a854a04f5b54a88a6d7e49682f319a11e5b94657a6ccb20279a2d6a3cc92a2a9c925aca2309508f,
  0x262994545a98ea5139a6a82cb0f15297e5051a8b1715a92b1114a28532147112fc9945b14425ae808f12fc7e29539444789
   ]) (by decide +kernel))
   (chk 9 6 3 3 5 19 (p512 [
  0xd95eb709fa69ea5f8f13044b56e67ad4ad15e39b36b2a09831cccd2bca3cfdbc39decab9ea52925524cd55dabac9154c4b8d5ca6bd63b4f998f745cb72bee6cb,
  0x2d8f7313244512284b50b6f15789945c8e4759e2658e5fd0c5696955d9e87ade4f86086ef72dcaf3346788eb3ce64f95ea3a18771e2cf28c8f2bc57a7c31ccd4,
  0x9ba7ccc5b9222dd4a7c8fe2fe1e2fc7a97a679fd822fc4494a4e8be675dd9a2fc136675fb34cf3d89b35ccf1795a98ac12ee50b3516494c5060a5ec59d8d729a,
  0x6c39fb793f14ef60774dc245899e7988eab3092aa8ab3536b7146324cf4d95ec7021a7c6099ab733d36d7ab8929ea23ab72927aaff227ba8c3b13fabb46d5a92,
  0x25aadc9f578a30cf4d95e6bcb58f5245b536f50cd22496ad53657afc33cb551866cb428de280afcf54d9492ddae28cbf57e0c629093c6dad18b73d4d71474950,
  0xb9827b14613a9b5a8f67f5f94b60d5b0c5a328097eb6a307aa5b7729a2d3b63bcc4f536628799929b0f33dccd30536d731dea19a51a927b9ea3d5495fa6d7a14,
  0x7ab5cc545ad44d83b45c3c6ad1112ab77a87f33c8b19e9b28e6aa16083e61e2252d4049d6699c17cb62585b2746f33d361bc3d59a671df16a329e4d94f4ecee2,
  0x741d8952c45b962d74d96b56d4b5194d11155eb31d49552162f91093e53645a2458a961e2943793e45a841e53625af911d28d3645a2444a956ab76682dc7f4d8,
  0x2f4992c50f089398a12fd6c44a6c2029baaa1e5793ebf15a33532c713e4f45096aad2aa80a449f84b3c3c49b6795e21eb163c
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_2 : ClosedState 218 (0x2000000000000000000202000800100000000000000000000000000, 0x8020000007ff400002002000000000000000000) :=
  (br 121
   (br 82
    (chk 7 3 1 1 4 12 (p512 [
  0xf43d36324bf3daa48486b2f51743d2d17af95f844a3e7cadd6a17e43e127cadcd74d8a12fcf6cd1f225a92b1d928c831cb7b991c28491359366f5a8c131e1e8b,
  0x6a07094b4bf06b17d7e8ca8c989172de5aa58539ed8a26c735090f1ed1ac10879cd6e818fe40dae25a92adc81c24b92ba81c7546b514f45d7e8c85b92d6a09e6,
  0x4
    ]) (by decide +kernel))
    (chk 9 4 2 1 5 21 (p512 [
  0xec9ba7c5c7b31d7e12d7c86b44adc3d5f28e91f9f89ca12b74d57a58a6c504f94b56e8b10196a6a9f5a8b525a94c5d57262c729631cb5588bf35d3f0947542cd,
  0x935b93e9b06798f57504b61fe1eb145ad4b98b7425363d98e1f21cd1260adc7b13656d8ea30f93057651a7d1a17b4f4fc519419fa5a87a6ca0a7a97925a58bd2,
  0x5899219c7f12a7314e1e9b04742435c756e67a8d1229687cf444c951d27a96a3a4767e60c049687664bd4928a33253b7a972f91f24252d3d58287a7c7c94f4fd,
  0x9767321e2ece6102b760bd51d2e5461334edeb0f2e43d4b7968bd9ab05362ec424d61431d47cc14d89b47adca4b1e7e212f9096399fc258e6879628f1f23065a,
  0xa9fa58791464fafcd731ca137a74929829683d9f2304c72dd5b3e51b098792531d9223243e4a8ec2542ad0b784972494a594b2fcd22fd22f52e5f227ac518a9a,
  0x4cb44f97658a970f62aa497a2e27caaa9f1755d3f8790f33cf56389f35c4a97ef55492f284bd1326297b0f21f196087ab1c33d46bf1737a97e6398b0f1822fd8,
  0xba5a61e4d4d72de5a997a8d714287cd43dbd57ac1192272c740cf660c5bcfc9c912c7879824a49f182993265a4fc893046d5344c9932da588e90af5244c92226,
  0x99922a71f317649358cce4a4a6281cb5210a755d3f5d9722b2a15b8a4a4a5d22562147092fd2d35c80a129162b1c4d50f286966b91121e96a8488842be65a9f2,
  0x1314d45653f7aa3a62a247b0b73247b46a7a3e8f962d54538a129ee74b14f1914f84a6a1ea58a7aacd3d3b52e622567e3e4f50fe
    ]) (by decide +kernel))
   )
   (br 69
    (chk 9 5 3 3 4 17 (p512 [
  0xcab9329987e63aee379334d8b527e7b9f2998989f3634d9cc62a52a35b8b71ecc116f3305f99a6c5ba8d3e3dcc714c731f24ca8d4a1324758ea32fd432ed630f,
  0x55949f226729265e2336329103ba234f41d7f1d5b90755c11c6b5ba0f4f20eaf4f81621bd3cd653deeb71425fb1c3c48ea554acf0b133d035b8ad7b8ee9b37a8,
  0x80a231919a9fd05621aeb719e2dce63c4c94487c50c6ba028ead47ba356e6f52c0c4da3a1e3096296a4254a50cf92c4f623278d2c18a66d8caaa9e9b5f96b011,
  0x8734fd36b71ea29ccf5a8b5548c94e8a766a142a56ec123264ab51a06f5da3a4895af111d4b5eac9444cf0895b8a967c053224ac90ea5350a47ad4abab264925,
  0x16a5f91549478c74735399f5a5214b49fc745052da1936b9901254f71a622b52028e93b9fafd6e0463d55257936b72ba4e85ccb59e9fa14ad6483c59e1ed4e36,
  0xe678f54ec50993572af3f3788d264c91ea4f99e5ce9e7fd2c5b8cd486ae7f9bec67313e6499f3308d324cfab9154969625ab733ca13d44b56e6499ebf1ce669b,
  0xc91924720eb1afcd7192134814884cbc4c13248
    ]) (by decide +kernel))
    (br 81
     (br 79
      (chk 7 3 2 2 4 14 (p512 [
  0xe5051156ca0a2f43a58f13d60e2965fc5480c96334f1635b87caece66584314d5b2fccb8b8c12dc892c422e4bb18e6f94cc3c239176588908eb54650f50e96af,
  0x6f090b778c746e47466be444ab6b70378bade83afcbe3e5092c483a3e4c46ebd0f966a6633630cf7896e4242370eb72d8b7379cc2864274e670dd175f8bb2c4d,
  0x16f5fccc444f57b8bf83a3e2fc8f8b87b96ef1292aba4a2d5
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 19 (p512 [
  0xd92d2f62e2854ecf13133ca512da1a079b3789b56c5ea5299d3d6f5fadde229c5da2e448f614e44cc5e24a612b7089ad8997aac4424b53c56e2d52958a961f1d,
  0x4ebd3d95322f3108d3c5ea62cf480c9440511449772d17e6394a7c9ec7c9ea3d5624e94a6f4cc3c4cd3f4059e335035b9572ea5fbd65a206b717ab5a08bf1762,
  0x94a9a2e295414c4c11eab8a8317307299e9093044a6127aa964a4c44c5f3174a65a162509e27cb3429c432ed6e2945f3e563173785da5acd0a191d6e7b8f5495,
  0x5687ad3caf58c6f0b7b195ef933caa8cb0909213294a032d3d56e455f2569ad3dd7a2fd5ef117e5b98a5693167837afcad32e2e8d4887897e6f2f52d52ccf5aa,
  0x75da0267867d3632a0ad56210af12fc6b08e8f9422857635bd4b1274cf4c9bc7a89d40cc7aa89562979316121ea62912b733de225a7cb34f51eaf117f19468f1,
  0x12ed7e21298a9f4b589ec14281a048c97e63c961210a92a352d2fc8fa5a6b25a554a6bc4bb296ad97ea194bd46684d8b67bc5ccf7cad56e2024eb3456e12a111,
  0x7a8642484af4ad19e33c83ce47748a0256847264f933c775d844ce55ef119e33c4256f392bd2256856535238eef15da869629ec50674fe5218b9741d7a4c99f0,
  0x2259a671363490277136a1818aaacb4f5c0a32f117aa1a59cd2228447d831f8be3c9cc8f92fb187cb51e21e2388fa4ca5af5424e6218ee4a4bbbc43f435dadc6,
  0x9232969ea4c4b54647c99e50512f112a97952398f9789422f63309a587cc64cf5049ea5a4bd3d4fdea555722f612bf808cd0969e3293e5ea1f2f1466121f481,
  0x176bd2628c8bb5f8ada5e98a334b176bf9a82462a812c48b97e339e848c0c23ca18cd5d1f31e4b
      ]) (by decide +kernel))
     )
     (br 129
      (chk 8 4 2 2 4 14 (p512 [
  0x93f5b9eebf05aa24910aa942f5477468fbc56e1767b8ceb735d5a2aacd254ad22a492c4ff1fea5176c94c84c23ef14b59a5a8b74fd9209e7b982b7529ccde9b,
  0xc919296bd501c38f7b9adc5094e29d6e6495cb61ee33adc7bd3cb19fe19d6ea7cbc224675bcfd7e2bccd202c73d85aac45ab249fb165a853b047bb9adc52b2c6,
  0xfebf16263884dcd1e3b94e35ca70a18c993733d9bc1eebf1cd5e1fe39ad4a515e4c94ad190937dcd1ecb0f1304af31d6e0be8a878bdd3fd18730fd4e2c4c5c64,
  0x8f19f5b8c7cf6a71f3fc7a8bbbc4bd3dd5c3f99f4f0fec90
      ]) (by decide +kernel))
      (br 77
       (chk 9 4 2 2 6 19 (p512 [
  0xc8969f2cd3dd2539adc2d56eb118e7b8c73dd6e3de2e3049d1ecfe1966b98e7c95ca62dc951eca73989eced49a7a947b8671fcf7d1a9e62ce617cf729a7e1f33,
  0xa87cc652d3d5426486098e7f1ec6718778adc7aa9ef732e9fa623258e2ee2e245ee535f82bd9a5f8cd2fd4e3e5ee2fc539ecf96495c3c56a6393d9fa02609ee7,
  0xf12b3092959225a16e2a8ebc59e1f31753d573dccb35c264f53e59a3e5415a8cd8e95a53d4b8aadc304a12d56ea511578b3cdf631f23dd824e83e4e67badcff5,
  0x81e61e892ee5ab510f468cd504a53e56a424f550c943347529e1f1d0cd2be97155b8f522a0fa1e48491334c153866dcdeeb729ebb4f8b74849f0b729e622dd12,
  0x2cf192d74a9bc8b8da4489ea3b3f2244496a7c9e56e254cd425ae1d54b0f0ee5395e224f98794a43cf9304a5a2e554a5a797660a34429e47aa84224a5272f566,
  0x38b8a735dfe0d7326ae8b8b6b716955de2cfcb86d1fc6b2845399e5b19a928ce3f4b16a649093c49d3d70e27cb70c9a4ad4cfa5855de29688d474f95aadd9a18,
  0xcf27c3e56ecd16a6699667e1c951ae7a935848a733c6792a66aee3
       ]) (by decide +kernel))
       (chk 9 5 2 2 5 21 (p512 [
  0xc87839d8e0e3398e0cd55d172d86716d0f29ccd3e58c3d5524e8a50c963cdef5455ee3586096a6f3fd2a73478b711c3dc793e59250d330ea7ba956f0f3fd5ecb,
  0x5f56952214a116b1f1f260dcc6559b8b53adc4256e649ea214b5324f59e864bd4f97ba3c569fc11ef95a9ea29c5f14ef9284ff668b5908f121ef5275ee9f399b,
  0x6f0ed9a5fcaecf55953e864fc5bea73b31c66b5ca658ccc3dc7f41c83a2e3bd8c5a94e0cf0745d3f3329afc35d324894e2d4cf35c5aac51e2ae7bced3e046d0c,
  0x83ca3c7f16e3b3dea633a584fbd50921278adc5f6baa4a96bd19a63c579a8cd969354b52af926a23a7aadcea2dd333f2924ecaf96a6a2dd5714e539fd4e1e731,
  0x47899e64c847f050492a6a42b77899e1fc47add6a23c4b56e7fa2a14e91484f22b49d468cf9abc47aa5a1eeb74d4ff5ea84538feb5b98469eca6471fe2de3ea7,
  0xf2dccf1ee9948429d22909e45693a8d7891d3d52d19abd508950d2a71fd6a1eaf74247bcf45ac8592404679f453bfccf99a3e4b7b1c64789432d0a714cf2a9b2,
  0x12b0f3dc3f94e27735789ecbb93b274a73db24b10fecf1313e61e2ae8399247b1a7c478f
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_3 : ClosedState 218 (0x2000000000000000400200002800100000000000000000000000000, 0x120020007ff400000000000000000000000000) :=
  (br 158
   (chk 9 3 2 2 5 17 (p512 [
  0xb34ca527f11584abab7494c45ac8416a971ed767a9ae42484d35315397f9b4691349e822aeadd2455d6b094c65ec926233cc152c855a9465f9a65d867b5e4b19,
  0xcd98bf6ae13aa52d4bd2ac6099af59bafc147373ec4297b4b5fd6a5d9570ae8897f373ec2d6967d9493ecbf9be249baab2f7eb3c90a1217709485a62d25db3c7,
  0xa60738b8f593d2d1f2d2265497ea1f574fd7614ef5424c549c1d5fa5e9eabb60aac87a82a5a5e2b7332978f4be2e444b4c8498b346293b88a57092d2848752ec,
  0x2aed387a9caba7e7d91724284ae4bd315a626cfb34cd722d4626c791323f69262a82d360884972c114ebd2956b1111f424c55a8b93d45ac7c9d2f4518f25ab15,
  0x90f1d5595244690f4cbf6aebb1123ec6097a98b4d3e5296a14a5ea1e7fb4deac514a5e9fa1745ca24255823c95a5aa7c60862bd52152c25a6182849fa972af31,
  0xfb0b527e994c460a62f569c7d091f6a09492d2a5af6128e9ea1f75b534c1262bd136f58b
   ]) (by decide +kernel))
   (chk 9 5 2 2 5 17 (p512 [
  0xad9309464fb0d392cfc28ec69dc3d8e4ac2d71755dfa61e122f487bf54e05aa3582ad97b09629093ed2d67d25210a533c52b1e127ec947da569fd045ec657f33,
  0x132b27719ab896a1e649573fe3e42632973ef2e0ff7ea12972d2c5b4c84cae2e425212f44ea5ca50bd84da4a4bec3ed0997b254112fa4a76a09eb2d17b196b84,
  0xfd67c7c3f536b1a3a7f8ff424fb16b195d8fb2751f4851d464f96987fa12d34b5ea3e5095252f3d44652ecf15f43deaa4ad6d35387ca7efd1554bdfa26e13492,
  0x5216be6c6ba425c9fe9ca272f7aa3229d2728249eb297b0493b3453896bf4ad336921d53f27532910fd669ea93a23577c8c512faf9f69b9825184bb5d273e65a,
  0xd4cb053e4c44b94eb93fc4869aa4b5c9894d56e924caec5e932a4b065e26496a1ec1314b92b290a222e73755e1e1facd4e6ab8913fab94e938aac9d574fd7633,
  0x76692135cbb2b235d467b0de5c9fe43d766b95943cfb3da271255d2713766a26acaf47d9aeb913b55d5f5d9ae5256a35d734d0ae5393aaf95749d76524ac9d49,
  0xf29f0ab3b94c6bc5ca711384dbc16c5f9ed3e852ae5393e4caec84a82426635d608f92127c9179b96a9f0d384a959a292afc25135bc89cfe7296b14909a66b89,
  0x5163b7d64c9bbe5fb2d0f935e967f8d729e9245d762ed8e2ee7e1493b94ea082fe2e6ed31ea84b1e8a1639ba56898a3679574495752c6bcbe93095a8c72beab1,
  0x44c4dbf497909aba6eb516a8e9fa6b8fd2f66ea31497eaec97aae7f9578eb1c4bc
   ]) (by decide +kernel))
  )

set_option maxHeartbeats 0 in
private theorem a_sub_4 : ClosedState 218 (0x2000000000000000000200002800100000000000000000000000000, 0x4060020007ff400000000000000000000000000) :=
  (br 85
   (br 143
    (chk 7 3 2 2 5 13 (p512 [
  0x69f34d3fdea2d47944c56d0f7aa26a3628c594a82b713d53488cddea14d9094d518b79ed5488a329ea43377ea82d72b28ca024054a6489b7c901a08adbd6532d,
  0x23377aa5c3f4f5bb8b911a4fbd536a727b2711329244a8a9729e6229b571935543dea9f91144c913d57d43d3f9eaec2f69a17b4d468957c90f4f53f899392344,
  0x4c53d2629ea1ef51361eb594f69aa0cdc1968a4a8ea55cbb93f5f2
    ]) (by decide +kernel))
    (br 148
     (chk 7 5 2 2 3 15 (p512 [
  0x8afdea3d4809eb1d1927d9ec8e9eb3962957296f57ca7452881a4ca1293018e9f2ad14d315122dd2e818a694b4f80a3288863bd4ad17ea5a75f32d0f6bba5ac1,
  0x523aa28889933d3d5a6a515752c6da68d31477711ab1a28c99c8892950355cf58eaa48793d27a4f696d3325ea912ae14f572fdea9fc8481931262a79767b4749,
  0xa31725da549eb24bf21e69869cf51d3d9f24f4dac
     ]) (by decide +kernel))
     (chk 9 3 2 2 5 19 (p512 [
  0x16b91d45c55dfa8793f4921f397a8c926ea785fbd69a2dc9ba9ec752c7451a3a90a22d749c5357ea5a4f41808c9111899ea62bf493c067a18ebf2547ad2df32d,
  0x9c40e228ea9aac94da5ad287cc4648b745eb22263a26f114750f7ace58a2d256eaa6ba963fe569b91935e4e4dd8a304445035557669a54abb1662fda0cf44754,
  0x4c45da026d4e6962c47e962d79b898af582f5093c25697aa02a5a688940c53a2ed3222c10bf4fcb156e12529ea52ed62d63a2ee6bc25458b8fda6cdc14b098ec,
  0x1215dcc63a26f6f52cbb14b49d7669a5c879a6a529e84cc4bb8fb7eb062e13f1eeaa2d5019bc245891335cb1a26b126e9f888b18188da4bf42ec46bf4b5aa927,
  0x13f27f312ab2117e6bcdc4c56f53d37294c1aaa96f52aa2c49f9b895a9f5b0db317ad662217709155699f65ba1e5da5c5d96e5f884d552180cfc2dd3f35d6aa5,
  0x8cacd75459bc7519a095926e307373e5622b33751c7460c642b2bac767e7cd04635ea31555122f92963a30633459384dd4b5192b11296519092a4959bd367301,
  0x5b63bd43f98e1ee3a8491d52b148e834edf1d1fb11218371ecaed79b8254a3ac97f3716a6bc84a2a3a23b771f69b222d79b8b590bf67e17eae98aa293f2c4bf5,
  0x6bc469aa08d73d51d45d5d98cdc35d138889bc25138ece4576be52cc9296c57a9fa484fd4768a24c5ec24638b52f425dfab7222c7aca425fc7451a4228d6e5f9,
  0x4493257ca09a687d5c4c881525134b2baabcfdfa7c860deb6b8485d9aefd1eb5d2d7094e8ff2b2a693ef5425833102a54658bd6225282fe22a91a76f5763a29e,
  0x3f469c748e9eb450d38ecfc35e227cd04
     ]) (by decide +kernel))
    )
   )
   (br 158
    (br 82
     (chk 8 4 2 2 5 15 (p512 [
  0x6a425ebd56a1a6b53d4a38ec0c9da06698d325d621bc9f4e88f25c8d2ae9bafd2634d6a28b294cd090d6aa973a4926fb17e2fe6649cdc948fb5fd2c94cb602cd,
  0x553ed2f098ead44452980cb4538a76987db4c8b6283dafc4d9169dad429e76d31a71d7ac3c11a58afcb92b4bd84a428ca2225c4de1296a032f235820b14be129,
  0xc52f4c918a97bd5193a84fa9cc5476770907b5f9a655484d351118a88a5ed37aa325eb041ad2f3fda6808526f2acc25115f84fb056e4ee421f634e4e17e5ba77,
  0xb91ea4297a3d4912f485c98
     ]) (by decide +kernel))
     (br 142
      (chk 7 4 2 2 4 14 (p512 [
  0x14b8a4ac69a0b728cbf5897ab59f8d717a88a5c336ab4d2225e9116bcfe02405ea24ca30b75191d9f372524cd76698aaaecbf3167e2ed3b0c5ad8b5acce5eb0f,
  0x27cbd2d42c52f0927ef54c43da7e25ccf5a97a326ada568bad4c54fe124a5eabf292698954869a6794f09797a56bd12f5bdaf4949e12fb504aba2217eb
      ]) (by decide +kernel))
      (br 160
       (chk 7 5 3 2 5 14 (p512 [
  0x5908d724e5898a7dca862a3311b699b4d0895d99a19a491cd7e5745199a6bd8c58d36aa4ec576ae96afc66c3d8b3115b5aa4e55d492254d669270d75ad6e5b01,
  0x35c9b2ec62cb46286bad52e608c544c62b04ff25c7fab3555ba1e5259b5b2ea62da49b95
       ]) (by decide +kernel))
       (br 166
        (chk 8 4 2 2 4 16 (p512 [
  0xaa7cb18899a146d30d353d2c58cdc669825a962bf0b534e2298a7deac511f4deee2ec42d253e27cd3146b8a435512eb558853962a4ad4ba9ec5d5495aa5d9319,
  0x415ca741ecd3aaa969f0827d91ea3808a5c2662296975a84eeaa5ba1417ad2cdcd34492ea5ad47d8853eeab01296f5588852fe5242575242b53edfacd07b182a,
  0x2f7114f946d31a64bd317e9115a982bfaa89c91158ad4519724e63ed311f4e56ab7162bf9b858b2458ad45a8fd4e4b5468c93d9b696f52664e89caee8d4bc4dc,
  0xa4aee9f2d24248fa763ab4c88afeaa0bb4da770944d6ab110a1fe3aa347b25d764bc84ccc90d256a0b188ad6eac91ae2d4a76493e3f4974e484ad45396a2d57a,
  0x53aee5ca34cf1ecd68fb34c85
        ]) (by decide +kernel))
        (chk 9 7 4 4 5 19 (p512 [
  0x5da7091572de12c998cec16e8d60992698a35893f2fd034b44bd4e1243dc852f4b53251b4dea25a84a1e2fd0f51a3498a7e879eab113a518ff5fa2696a659b29,
  0xb529c62d5d3ecf8887ed645aa969b98acf58880a12f53f425c8524c730b193aaebb7eb3d92314b194b25d8269c44565fa5a4acb34bf5e92133562f517e5d8bfd,
  0x47e32b111947dfa7aa0220240726fd2f92d424f545b26b32f1ea84901678c13152d466d218249e5a66c06e231262a348fa1e9ba7c27c997e90935d8b8517e4dc,
  0x97a35cf51aea32e435d32a49f69b4fc45825c50f564c94b4bead30998c5c55cf5848f54045d9554e602cd4c52d4646b8ada62cd3f5f6202755f9091d5494e5a6,
  0x29a44e562895a94f44d7ec50da62cb6b3111fa668a3242bb29eee177595c5622ab710b7aa9f75912d5d884ad47316a66bfeaa7d921bbd6d2e34d553ed2d08d4c,
  0xad145c51f1d4b16bbd435d6a698a360b14bc8a3a7afe6e2ec6d25c9f8d32dcd79bab4679329d23eb50f612e5bc3cbf4c96a4fd2ba4bd417eaa0e6cf3047da56a,
  0x6cd352d4e34dae4c4c14f8972aa8cb5c95a9f9732f4bc985c57651cc44c8d2c115d4feef4b7a8bf1465dcc4c127f4b146fb62842576c935d19458d3146d753ca,
  0x304b514b90a62bbab85fa
        ]) (by decide +kernel))
       )
      )
     )
    )
    (br 150
     (br 148
      (chk 7 3 2 2 4 13 (p512 [
  0xf2b5f2a514a0a14ed8ea931481afdea56a42c904ad5d2e608c162897335037a88f95752d2e202a326d7ecd7c8f9334c5568a7c7481bd47abe54ab74649d9af11,
  0x18e93204f90816288fb35f245c8ba4c7cad2bf2a4c57a913aca64638c14b8cd0c766a064bc757e31480a06bf7a849a02b
      ]) (by decide +kernel))
      (br 143
       (chk 6 3 1 1 4 10 (p512 [
  0xd014e5190d73d4cf80a94908fd44eee80b24669fa27255deacd3f56e67be44d9fa44cf95d99e524808a3b1d355944daf2f0c2a54b56689397acd80a266ba4341,
  0x14928
       ]) (by decide +kernel))
       (br 153
        (chk 8 3 2 2 5 17 (p512 [
  0x7897d24895f8c19134d5b9ae9da94536929daf6023064c93e44a762954f31d3b4ebe61ecd0bd21ecd476624ad8a56cafa5e95a92cd4ee0234d31304973edaf41,
  0x8accc4f57e84dbf56e878bf63cec2f462a02b725c5e94ad331e3a3d50114d4c5fab74f84bbf47da944bb265ed713123d5b555765b96a1ec4089b9134d5bbe4a,
  0x6e3253a0f9989ea265475923b211f72f5d9171124ba631d2ae8bcbd7e28b1d4bcc1678a788ebf662bb305015ba6c25e44b4a54d8d4f63a328b8f93161ea52426,
  0x1012027ca547cad4565017cd144c5fa698bb1cdf22fcbb176f94c8bb2fd924bd8ef52
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x8bf669215ba9676474b712e938bc98b57be92b53c6292b4d1f262a3a44d6d6e27cb55eb34a6844a555725d9a9b185526ea16e64ad6b616ac94452e3db5e8301,
  0xcf4d88c92f4d44516b7528cf3f4c116a7a9764f9234b1928cc842edf24e57a6bb3460893668cd4652e3d4cd3166ebf17a5e64229b1d5fadc26e6e93832cbd216,
  0x62a22c11ae6098eb51494752724d8ef90c5445825688197485305115aa2c4985d2b4b08babf292d78e8b1957909ae63d269acd28aa4a9e0cd4fa3b493169a334,
  0x5144593a56d34f944527649911f3552f233d53455248e8a7a8cad23a7a8894aa5d9a26ec1abeabb3453cd662bd57e476434d28b11292324bda6a22d75b85fc74,
  0x45359a17e5db3425d9a97d24898ea22814f89b35c97df49ba4ef912611d5a9af8f5f555a492f9cb357a2931d1af1123a4d9ea81149315558ea22934c94933d69,
  0x223a50a1f131a6d7988990ce6396b133250f1598ea9b3129687ce5eac503e4d6938e9ae8885535d362ec6b25d3735c678a218b49348bf1765f95acd7ca4c4dc4,
  0x53d5f1ae89abf4d14f4dd2aa2891a49495ac74899ae474d724cbca29374d98263be46b9132df591226b8d764cbe9235c7d0b74cb045e99254d368
        ]) (by decide +kernel))
       )
      )
     )
     (br 148
      (chk 8 3 2 2 5 13 (p512 [
  0xa10a62aaaa591f4bc068a4254a4c9032e4f95b5ea29b01514f952c8e909405f2224f9a087cbd696b707ca43557aa657e0d33b085304a5a48a59dd151f4261ecd,
  0x7e58cc4c8d3cbececa796e4c59269d1495a8a99c845d992519f339aa921514518a5908732247cafcd32768b7d192324b72261214e89b26734da5bd43e53125ea,
  0x67a9b451f70943cf91f64ca7484ce49d949878f97d89d1f7096990181a9480932a4a1e7c8f97dab49594aa6992a2845d
      ]) (by decide +kernel))
      (br 143
       (chk 9 4 2 2 5 18 (p512 [
  0x26b355262a6abb3713b4e5a6485014e66ef56b84bd64c916a89a4c9b26ea3679317c8699194852e3b9194854e7d8c5d5d5ba4a763ee8afd5dcbc9b92e3ee9b41,
  0xea52992a2c8498b347e83735cf94d8976793c5ccb74de7e6f3b13e13633cc4b99b9594847fa7cc94652e276b9538a693781a7625dff31485ea2f4850c9a69215,
  0x2c56e5659f3724eba96319a6d1465cd798a9a648c99095f0bb34cc998d5443d627ccfc58d35ea4fc64c9e8a49ca6c84a28d35c936b129ad78c87a94cc51a6b11,
  0xd33e62298942272d71fab74a9312dd033e59a40ccd58cde9af51873f434d5d7eac430f372433f7a94a89a4f5988888bf4aba675f1ea33662336723f539262cd,
  0x66bb369b372262b37723424d9e35d46b90d734e629b262b744e233f15dad92751825cb787d667e35c6bc84b12beb79b9fe09cddd46bd294c92061ff31445a75f,
  0x24e89a57111ae7f957484d33ec3ed2a8908cd5595ab9f69f17a58b166234c5b95f4fd54c5232ff9587d92ebb35d2b93d34a4a422e428dae58a4e55573591a
       ]) (by decide +kernel))
       (br 153
        (chk 9 5 3 3 5 21 (p512 [
  0xba1f312befb5d8a6cc6765549bcfd6156c5a99abd29b3b4e602087aec5da6dfb317cd04305a1a495735e8234c4c4f9556eb572eac299eb709797b5e764ee8b19,
  0x48bf14547536b70f5a7b46c787cecac8b1d54aa95331ab9574fc19a7fafcee28dae17aa35bcc58a09b5f94955ca9ba957accc4ba96a95c854e5d4b50aa98abfa,
  0x8f8ed14979fa3f48e9aecd56431e9e4f11d4feaf9f4bda63355d3d531524ff5157e17e9ce5c849fa648d332521bfcc44c5928e9374faf93155d2140490aaad7b,
  0x7e93997992ac9372ec4c57e87ac49789babf09a6aba4be724fc977eb25ea314ff5348b97ef51f234cf93ec5f9f77d3269b3110f66ab3391497ecbd7a1a67dbe5,
  0xb3f1997f8ffa6d7d69699f6292b11faab8f59899e5544cbd67f1d9b9554fd3725eb1d255964c8434cb59ba1e1fe97af51d2029917a84cdc97b250f7ace4b5b06,
  0x9d2c54f69a6f55ab8cf5246baf58afd18e47466c24ff698ab84dac4a3849ff5516284cdd7e2fd92f5a6cc497880a1250c7549a68afc752f9f89f295493d45894,
  0x7e80aaa556ae6171ecd9baf443c3d5571525d9ae5eaaf59a7b062f4b11a69bab3579fbf41559bd5d814fdfacd8e8acb34c14762e26e65d4f524c2cdd7a31a5e8,
  0xc1b1ea6c266ea11551a74d1633f2d63e6b2a6d7602f52aab0834f0355ac8fb2ddf28487cd54fba7a1e0cd2d5a7014250f9f8b733c426b22792ed30fd7ca12b52,
  0x29a9f909959712b69fafa5b93f95c24995857f5510107695b16b22f29b62cc5c1cdc9f9f22b2
        ]) (by decide +kernel))
        (br 173
         (chk 9 5 3 3 6 18 (p512 [
  0x129aa5a8a0f52f5fa6493f2faea2216d35ce78352d599f8cd8bcc66e0d37c8bda699234cb717a5ba862253626f50c719a63cdcd3848cd89c743363aa0c3e72c5,
  0x233f604cd58c1cf024fede2af095755266d55610bf52cb14fdea2bb098e8b74762e1ecc75299b451ea3d5592f60224ca596345294d788d344fc95a25118e9f34,
  0x4259a55c2fd055f8eb4ca48fda098f576961faa5c45414769f0f0bf56576c998884aae93222b71ae5fa132f0ff7a9555050fab8a36b88e926f55b8bb64cc67e2,
  0xa027cd06560f92a69b574bc7fab25b87e8e65d96e67205ea3e55966d2c58d972d35744451adc49ac4bd7ed045f97653946848ff588afc447e9534d1fb597a8d7,
  0x4acabf379f95d4bcb548495c249894aa28d797bec51854afc49ad5fa2858f378eb3c58d5d3023febaaf9f7498e95917ea6abf1d52c5498269c445f98e699825b,
  0x605d9469588a9375a7898a5cd70935aaaa98d5c429215ad265e2a4a32d47cabb4d4bc2ff0a63eae9097ab92ba97a233111190a62d79b9894c4ac9f32f16aff51,
  0x4932146b5294997a8bd09faa9f6bf0d67d9522f5ae2fd8eb51f6bb8e8648eb098ca832f1112aa519aebd2b29919a7c9374f96eb57ace41134d5a57e2eb5f5669,
  0x1da095712efd5a55d2d4c1506aabd16e639570d697304528b54b91ec7282909928cadc888fd33692bfbccac7aa825bc5bb5e3a2f61215faac764231e573f0d76,
  0x14b210a53e6ab1d15d8ed345656e5f85fe1571698a2bd4d760c445555d5c63a5c6821af8f5c484d569b570f5334c142519a69
         ]) (by decide +kernel))
         (chk 9 5 2 2 4 20 (p512 [
  0x2251b4d3e5bad5eb3924e28cb112a62b3545162a9089aca9225d034ed6e5257ab509162a76bf8ea722f2a4c751931460c62cad3b8ea32a94e69a12f27b49f341,
  0xf4aaaae3358d5fc74c9316678cdbcd169a35d4b32464a3a3ecde422c4a5b2e97d54aad35458ccec4edf228cb919a9094f51af29f12a909469909bb4df29787ca,
  0x66e368a4765e33673097675758ead42663aa6b4cc90a4b4e3aa6992d729afb90cfc3e59a9795d426f24dcfd1fb1d42692305274749bb344dc5fcbd918ede68a3,
  0x35c7acadfa1fa95bd6929399316266b5caab142e4b55259a518669557ecdd2b5883abf532d30079f29b53c39b166ebf8e85c63a49da362cdd2b109a68d38e937,
  0xea7bf4574c57e99e6385559ab1212bd2baf90aad657a58a5da71d088ac5264258d5e4c56491d7dd148e9fa3046694a54c758a84afc4268b19a6cdcae8a798af5,
  0xf3e50911d304fd6362260eae296074517a52cbf7e8c73e63a6691d84a5f492aebb91d183494bd03ac8cf64c86aa16a5fd24bd6442b6b2a2be6ba2f4699465b9a,
  0xfcf9a48a5304f93d4305eb8d1fa6090a81de4cd1fa668b533526428fd88bec4459e16b1134e3a635ea66a3c476922d639aee937cad28b9823e6223354ac5a28c,
  0x979088e945a7d25f61af213d5922aaa49855ed35598ccbcc6a32524aaa93212934524264bd490b365e425215154d0b188a42f5116cd95d2cab9fa31cc9a42b52,
  0x325693ed1910960e3a7a85ac74f5908909f35f6691d524f555e8b2b1576695240e8a62cffa495957d
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_5 : ClosedState 218 (0x2000000000000000080200000800100080000000000000000000000, 0x20020027ff400000000000000000000000000) :=
  (br 153
   (chk 8 4 3 2 4 16 (p512 [
  0x7136d77d9ee42480a2e67a6d132aa969f71d2127ed3d46bd02d69f0931e3a2652945d9a0eecd1099d9371d5e880a12978a90908b24cae474be35a5c4b96c86cb,
  0x19febf15b9e9fa3f480ab6f996a3e19c9499ebb2c2b491fcb9ee93a9abefb0cf45c26c7d358ce3d91e49a5d7651466bfca7adb1d07cc0692c7896d8569a9abf8,
  0xf2a31f267884be546336269b2aed1a7aadc5c809139d8cf2ed3b499431d212475097c88fa6d4f519921f31d89d7ca48cd96a32475095a93935d1d6796c58d555,
  0x7d23e5a9537c97c8f33c3350944d
   ]) (by decide +kernel))
   (br 150
    (chk 8 3 2 1 4 14 (p512 [
  0x50cd94a06b1af5462446396a889930162c740c617d1d265470147df281bd458d461836345d9a19b3764d538e91d819ae12e50ce5297ac5488a7a8f95b7a9e313,
  0x9fb3b0fb5d8fd0857e976a9c4546d70fd4998eb19615247899a13797a9a4cbca76a4c0cad976a9a076380895514cd12aa2af467a965228acf202a51f6cd202b,
  0x526028ba524a501519592b694d3d63a9be449946202a35e8b1a02f966a063e48fd8cc94068ab910316a5cc44c98
    ]) (by decide +kernel))
    (br 81
     (chk 8 4 2 2 5 16 (p512 [
  0x4bed4233c67bc5112dafb5a888d6d3d1013f53dc4b3c45eb62235b4559e9ed8e6e1e2629f75b1f6849723c9e33d07ad353d4e5e25559b2915bb1aaa4dcdd7b1d,
  0x88fd2029ea62b53ed762f4bb222ad931444be1bd8d3e3ed4545488d8e722843053d33dfa7aa2b116bc5c7e99e88a06294f978901424afc45037d91133d293149,
  0xc59e8aea7a5ead44fafe2b111ea3d6226794f4e62a455193edaf2909b8a9552e6224dd9e26cfd58ccd2e4fb315095e89ba63633f55527a7eb3c80aaa62926bd4,
  0x33cbd4884dcc509455455dd8c5aa8b3908f97acd8ac04285019b90144d7a454a14cbd45ca26848cf2e5ae17b1f4f88fa023157b3752dea0b4cf2345fbd45f96a,
  0x13f31515150d6ad899
     ]) (by decide +kernel))
     (br 137
      (chk 7 5 3 3 4 15 (p512 [
  0xf57d038aa4c888ff3d63a958bb262cd306523f59e3d63e475194accf8aa6c9c99245632c709dbc63a1931d3f67a1f6f9282ad94a94c458a315ea3e49b40e2a8b,
  0x71f281a9cadbec192788cc7b4b86b10eae9f0cd62a3a948cd0c57e9e31d4b8f53348e9e2b4a56a0cf60653c8ea7a9489eddde25f09f8e9dd760fb4bce63e29e5,
  0x3c47c8d66f35c3f515a0a122444899a5f1ade2454fd8ca5c7
      ]) (by decide +kernel))
      (chk 9 5 3 3 6 17 (p512 [
  0xa9030b549a06fb3260219f0312e5aa4de31d12e7baa681bd67a2323fd4133e062f55349a3ab51268e93754d1984a8422d9e22d26bf13e3dcbb22d5349bc62acb,
  0x4a428185dd9a638aaa92cf819453194d78c04648f97887fd559a12e35aeccd5e90352ca63a3dc809293c52e639117ba4c8198f537a85f88b52bfc1777db3d4d5,
  0x8e98e5eae43ecbf3263a911e2a0bfc80a3e27abb4a4c78ea6c5fb3606504cd4645888fb351d3c5112fa5c5056a2e49b9bc0e2a3c55517e4ba56ff7aa4c536029,
  0xf977fa5c66bdea64052948447e126685f7c91f7fbf4989176698a45cb10fd6697d2f3d19a848975849fa982fa445aa6d9219e4dd6caaca53d78c75764753b0a9,
  0xa67bdd170313da7a522d4cd8bab6cb909474a6a2e5eb345699aa920245d9a58ad52e2d54933516335ee2a5173147cb34ffc197344412a529b202ff1fa6693d0a,
  0x2662a72225054b5aa6e8ec551f3dd3613d789f63d42e5499dc05931d23a2953b9ea53110fd23b014a6229b23a668ae5d8f116cbf9ebfc6795f5351d33d6b1522,
  0x7148be4de31484a031d22e8894daea96fd5a48e8ee7eb1e9119a4a4f72f8763ba3f457daec3ec3c4fb4b8de918e848bc5417fa2a668ff0c98e9febb23a889293,
  0xcf47c6713635a123f515199ee35cf933c5abfc7ca53152233d8c91f404a6c552913267cf425d095ea771d788515154d88558c
      ]) (by decide +kernel))
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_6 : ClosedState 218 (0x2000000000000000080200000800100000000000000000000000000, 0x20020027ff400080000000000000000000000) :=
  (br 127
   (br 101
    (chk 7 3 2 2 3 12 (p512 [
  0x60995f96a9da4cd358b1c8a9768089352cfe24cee5f82fe2a98a4d034ed622b51d1170109369a96f552953648c1294515355ea9b151763f93b3c4f569cf53f27,
  0xbf1fc58c0c80d4c3b87ad547aad2a0a33290cdaa96b0147d2658d1
    ]) (by decide +kernel))
    (br 95
     (chk 8 4 2 1 4 12 (p512 [
  0x583ba9522bd1a6b11354f5fabb177014ca4c498a789f24f0e9731eaa1628ad54f15d864b16f112e638c95dd5455cc769926a14d858aecd33f68224cc11edf733,
  0x48c98193e7da2c2aa67ab98e192c723aa755e2644478cf53b4a6069b22231480a2a7aa14fd588454cd4f6aab1a0285528d312295ac680a157a19a69a3a9731c9,
  0x7b25d9760c2389960d3f1d22a898c540d9222a89a7d621f29f0b1c3aaf133daec6
     ]) (by decide +kernel))
     (chk 9 5 2 2 5 20 (p512 [
  0xfa4494d2e33aec775e8295a755404c71dd3626c5aa322f4b11c5fa3da5cb18978c9f7272aa07b2b59a3b3ec5eac52e0b58a9620d95b5b3ee4e4db4d3e40d4e93,
  0xf552932c781a6cab98e9c8358d29731c66a132917c56ceda64048f5a88e8cd4ca5c777d8bf8912b69e4758ed35287d1fb1d142912b49c8fe2c4ad15b4d58c2d4,
  0x2b8aa99da7570ce19a762ecc64fb5e663b818d1fa99193252ea5aed4e0fe44b4c7e9eac913a4489d649ec63638abb06675dc4f4a7c3aae9d8c6bb0f53f4f62aa,
  0x5e27c9eb2906f6b92e324bd14a9d7a84493abd2c66b1f06f199623d8332c5531827b15d2f15058d546bc7eae9f698c3a3e9daae15c37af53b2c57697899292ec,
  0x63eca6c7ccd8fa64a3a80d5e66971152b70969a02b1c9c89a9d3ebb26616aa49e2533ec6388eb24b14b9f7135d8c981a2c2ae6ba545d27d761746f2125eac42f,
  0xd66927a69a2a29e66cd2752e3f8ad48e145694e5a89799c04939f4c60f6449f2d34cd132ae2eeabc7c7e8c6324b1298fd2fcf43e70a3e83b14f0f156995b55e2,
  0x66989717b13299fc4e4b52748e8d6c9699628f378338a62f8aebb9aed30fd4b91e63b24f6335134cd191fa5c92247c5ac4cdec952d4e1124ca5c7f029853288,
  0x4e9626ba78535a8fb1425a93a49cfd25d92d324e58c0d1e2d45d17a913f8588ec9d9125307d4e9ac5e95a2f4a12b4b1266a64651f4a677131fa1ad7a4c963032,
  0x3e4bd1758a35e3e095c2a5df6212264fd64ab427592a9152339aeb13d858a3e224cf572d88a96e4e9f076bd9922a5621ea64a3b29534d631b1c358be489922c4,
  0x1ac2b456af42a4ad3ddec8e2b4bd324a9a7b146b9928917a528c92f4ae1d48e9fac93d8c69d0993d9093f49099c7e92115cce6bcd952b10fe
     ]) (by decide +kernel))
    )
   )
   (br 139
    (chk 9 4 2 2 4 20 (p512 [
  0xb13d84893afcb9176b17c94d1c52726cb4c244d92e84bc57a88ca42a74f65a222aa62ac432e9e4da966e204fd1427ea129b49d315ec547c96b57d7f4dccda693,
  0x935f2628eaeea7b3c3e477ab877324fe33cc99387dbe562bf109b19631e3091f6b9334963e5634044b57acd1f2b94264e5ac65dfd4f9da5d762d309444bd4c4f,
  0x8497a33ca13e47c9424d59b1d938bd2127eb3c5e9f3014cc7c82cbc4fd67c56c6a35f86699ebf538b1324c1ddc29c9c5e927ad89ba9b26fb1154c5094d8a11b5,
  0xa947e9375ea45463e43790d531f217d275a9095087b92f063e6a6a312d3d496958f52a694be59a33612972ae2fabf336587cb347899a17f06a9bec629fa5a9fc,
  0x13d679ae27a84b3c35ac69f1494259ebf17b5f5d86714c971fba318da63e432602a4ab6c5a7d97331fa3f5775cd531fb4f5c8bbbc54a172fd2f5364dc4b537be,
  0xd3eca2a9a5098a27e6e3349b63ca532e52f969ac6262f919e7c93d69a82b50fd679a637cdc808cd7c87efb0fb7c99e69a7d46b12d225dfa88a627d865c2652c9,
  0x7d7ad319e658f108584a037d1eabd1123591540480a2a9f5fbe45e8de31b34d7518c18df090fe13f839b94e25ca70fe539be52f969a945d8cd3f5f64c49ea7cf,
  0xf91013ddf2b911dbe97a2f4fd7ca448497af50bd5f9632c6bd5db353e1fa80bc47ea034b4ddaea30fa6687f9b9ab4c4448f94e8f942577294f44c70660cbb9ea,
  0x536939f43e501aaa627da45764f47cc043e4d6915f8284f98a9fa8117a8d17a7ea02568ad2f63a9b17a3e5022f63a424fd9aa449888523b5348a659e4dcf12f4,
  0x7d9360febb26eb21727d93694aeccb40b3c3592722a2c6339a8711dc7f5aa6c3ed314745ac2
    ]) (by decide +kernel))
    (br 79
     (chk 9 4 2 2 4 20 (p512 [
  0xa858d3d6399e1c57d15899157e8bbbe46f2c4c926664aa63719e9b8088ac048abe623572124b4f956e024267a4f62a3e5a727111285a6444a1649e25ea9d771d,
  0x96bc54acf03bc4d017caf4a4949678cd5e9017da7b2703ebe5a667ac42d65ad7518bd1a696c54c92eaa2a9ec9c04aa9e33d1f6888499469ed3d8b8095334cbd8,
  0x6bccda629c9e8b132a88be62a266f953b4ccf1a6fb162d74d84baf480a66c915af90a2be5278a91599b4c69a66cd6584de2abf4cca6b2c5fc0478a262aebf488,
  0x93af5f2f50f544df267a64456e64bb5d4711099bf4ad4dd2e9393749d1335c6bccd161ec88be46ba4f0914f25d1329d277cc549d909649e33d0f189a123ef0e,
  0x4993f49b8fb4d67a315ea9689b7eaf42fa4ef9699454246b92ebd49c4d92db18bd6985765a4c5d9a64dd4e2a32d7334d1309752ca584a26cf24e8996344efabd,
  0xe25a609a6974dd9655e2634cbf23e8097d1349d46f51132fd2617b1355d273dd0111f55d5326a937eae5766b8bb2af1358c5d9f69b94e5fa4d3624d964ec9dbd,
  0x630dd2e33c542fac6fd66866bf66234c2ed6a5f91f25d8e124e626405153147da649ca0289b3c80ac65345b2f62abf34e4ea326614d264a7a792caa94e9b8aa4,
  0xcd4889da5d57c192b335a6cb1fa8497e3344bc5597632c63eccb5c96353ca7b2cd3668bb538bb16d5f2aad312e32d015c94a6997d13ab9ef3322aa697a5140bf,
  0xa7a5cadc9cadd5cfb1e2968cd244712c4b9a766f2fc6692a851f68f5d94e93226226bd29d2d49e2ad3109698bb34d4e7ba6cab8
     ]) (by decide +kernel))
     (br 100
      (chk 9 4 2 2 4 16 (p512 [
  0xeaec56b1e02126ad2eccb1279db0abd788c72f4bb3153314d8ea766b9ee89bc65a1265291d33d8b090bb8ec067a40cd323c81a269318a8989eaa50949c45eb29,
  0xd489ad484922c516a849361724da76b5315270103f498f9899f7331e27d98b3d8e9094b44989ec24fa3dc44314b51ec9b2752e4264e53c757abb1277d8fb5545,
  0x34e4f1d0b534e2278cb43c602998a57bbd526cb0932271f172f71574b94f337e98a24cc08cf4d89924c8d1122e9eca2cd57240d13939854f612fd07b84b16224,
  0x888b17c858c44ab98f3347d2627ad319cd74cdf60fd4e97e67a5c8e8cf2fd26c70f64c89998a3ea78988eb1d1f81a6c0d71d3dd1f4b91d4666619e2d4d34b8f1,
  0x4f58fa5c998fd4cd3d27ab5a76ada4f113e52e47c3e5fb4f27b2723f3b53a4c2f5ee5fbec33cbf112992b4638c75297f110fd1731167a2e028fc0c7e88fbf4f5,
  0x11f1fa84a7a5893a212ad9fac5889133f5f23f
      ]) (by decide +kernel))
      (br 94
       (chk 9 4 2 2 4 18 (p512 [
  0xb89193cb576222cf1365db4ccd6b90935c32cc68994735146a50fa809ea1e2cb4889ab2c8f6788f888cb19d4a4453d404bf55ca74d8a5424f5284cd51a4d6b1d,
  0x157e99e51a234f126895f89da224da4e26cf94ede225ca366a4d9629e4ed269749c4e526ac89ccd59e53bc49a8244474f49a4efb1f288867d3539516ee40513a,
  0x4ba4c6f09b498f75709b49a073795afc848588b14db4c38aeccf888ded72ae53d4a26d3b49d0923ca349858cf51522a9da4e938884d89b28d4a4e66af1678d31,
  0x52d67a2315226b591f23c9b49b35761e262b3d414454e49c52c54f94f53b20278a223e5ea4259a49c9b8aa4d972911522b637c93b14a51c44518f6f980845513,
  0x55686725d2749b4ca733d7225c9b28c454ad6994e8199e1972b5aa4c7b52c444e49da4d2e9389b2b52b888789134d91351cb460a5a78c559e2272d097499363c,
  0x53d596538f6a50cd26d7649d19ac8851ecd3be8d352cb416b4b3ec2d59e69cde120ea95b4dea0cf5dbf4679a69c8d3ab94f0909d4baaf1312665bd5362744b87,
  0x975b5d9a73126e69c244dd55679a644cd337895b4d132eca0aaa911a65da6d27151a6424f71a667c55274526eaa89c98b3749bd419a4b9731526ef549b2c4891,
  0x26ccf34ca6a74518892
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 18 (p512 [
  0xfcf108e6bad547378e95d4f456881d8d3728e5a313159ec0449d3b808f18aa7b2909322cb25898e16a9bbee122e503136997885f9e3014245a98f3751c754acf,
  0x7da544460345569138a9494cc584c749c058a2c263a923f52289a4d6b2d153525fa8491399a2a25afd263154cde20cb78947099ecd44256a5ed5f7d98e142c72,
  0x3f4a35aa4c223612c49ba790344d3d2275bbb94944d116bbec888b53e6c2588bb4d8fd101424a35a92a4d9fa9378849d3df6bf17d4a8a4d56b628a9b99929202,
  0xd136287ea8daf119a90158c7cd653511947dfa80a2a57c5f9f6990a92b6030388a52b907e96b7388b5c4ee7b139685d9467ca025d3f455d766589712a538fa8f,
  0xe6bbec35d467dcdc4d93144d2651c64304b184aaa88ca54d9e9370b565aaf091271349ca5aaa23f63555224dd5afd29289b14a4a2651ac628cf756851cde2a24,
  0x2a723c513bea04cb14d8ca4c50a4e658bb315e3290b928e07112ae818b929e51d2e22939195545dca51149afc2e4ad7c82c6daaec253151a9b378a9312264d9e,
  0xa845ae4f7424d77d913206518b9aaa0498ac48ca2684a4d6a24ca34d85aa8d639b9571264dc057e49c4cc935c97e93a12bb44caa85f92ebb55662a2a45f24e4a,
  0x15f9ee539193ec8ea56b929c284d365a273b2b426d3b1c4f565895ae4b56987aa6ecb5f8c72fd3a750d3474f73c57256894c549d3c4914ac48c057e9949a94a,
  0xca53b22a88a644ca6da612e5a8f2a79727daec5da2ad31765aa6e320b256cdc8ac64f53ed96315014ed290f53149d8aa657e9312e27450ac491698992452b133,
  0x3dc4299ad31f53715789a8c66becf526e9b29c315a6bf04cb349b5d8c545466
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem a_sub_7 : ClosedState 218 (0x2000000000000000000280000800100000000000000000000000000, 0x820020027ff400000000000000000000000000) :=
  (br 153
   (br 105
    (chk 8 4 2 2 4 15 (p512 [
  0x52d59224d9b5e8a321295a6e83dec64a25e226c2d55e5192e6319a839964c946937c89b17a648bd4294628cb13248d4bc244a9965893b11a4a97f3e51be53ea5,
  0xf42bccb6688e9fa775a56260946f93c4be33429a42ff17caf8cd484b2af098a7537668f94c5921fe9d4dd7b832fca30a618d9a518595dac52e9f17b56a3a4753,
  0x375a4be41d3123af910780a63415a498d7c5da2411987254d64dabebd7fa4c788f1234a7a687fa9a4e9aebd8a87f5058213bac885b5b34a31966690a51ac5f23,
  0xe7657a5d926318a7e90144ad29883f8ee9b0c58aa622719657a5d7a08c3bb2c254cd29dfa428b13346b29c4e9b2aa2d2b14ba6eaf7c8952fd41324b18389b335,
  0x238cd132bd324fd358869716c139dc2fca1358ad3f5624752164a6c5663a8a93b16c5f277594089915e3594e2be0e219fc7e95a62
    ]) (by decide +kernel))
    (chk 9 4 2 2 5 17 (p512 [
  0xebc414c23ac92d524b645478922234dd8d9e475096b8b719a5f96a930a6518bf49a6caf09b6799a3e54126d26578a30ddbc4997e5b95f4313e28c9358d7d9737,
  0x7e57813d8caf5b88a98ab724cbf98af5462fc849929b1262f8c9579469f17e286f92027cc7495cb495bf4e6b765d7c282aca9acd3f6929689b5e8372bc9b5f85,
  0xf91ea0e6f52dd7b0f09f24c975e8ff2e6aeb508113e9b7ccb59a26223a5ac950642126970e6895f8fd12624d92bf0c6b515f0f58896aed5723a7ad0caf12658d,
  0xb635b884a0363499634f95ebd5f89f31e12d9898fadd249740536a1adccb0e26297e7b94e58d874faf61ea310f57ac60bda1d8c7cabe1225c19d6d3606698af4,
  0xf0f19287abd3ecb1fa25ab735ccf5a8f91f216f015ea6a8a89f7abc427cb77c99f2d09694b314f59e2629eaf48099f5b5ba6d2e4748e94b632c6a9a6c8e880a3,
  0x743e59a7b9764f62ab54b8fd3257eb7a08b947467849b34c13dd2ef94547c97ef5968f7057b34f7259cd3b878bf1922f47c9fa9ecb45db252f3b17e9b18b4eed,
  0x1c4d95eb115b5a67a26d62c93189b62d3b61d3f0f0e642427c84954b90954d3b455070e69d9622f4b15a99a932f64ed83abadd7e3f42f59a7bad47e992bf2a64,
  0xcd2de422d47758a4c9892e0e75725c894f89921439912fd315260ee50a74b54eca48f1524ea50a77551fb2d678f50ee9f2d480d0562bf05e51ea1be59a9892d6,
  0x90a7a66cb48aa3a9d99a1a4cd2d4d60b2b54d8fd41e5ab70429327e98d9227a951fb216789507766bc43e59a7ea7b2d4853e3d5625325a2f4b7668c93f50927c,
  0x3f458d04909927a99af10f51dce2212c92c50a56ad464907
    ]) (by decide +kernel))
   )
   (br 73
    (br 123
     (chk 8 3 2 2 5 16 (p512 [
  0x6c54c6aee42a5a78be59a0a6bd2c49f0a631aecf957a5c649ea968f112aa2af4b1325117d92d2fabd2c54622a4ae5a92b2df2404ad19efb58d36324a33e55ea5,
  0xb42bcf55d97e5dd46bd8a91198d7c6499e284a3404f11fd7a568ad32d013c4fb5a896abefd14d568be7e93b151fa4c55f969f6b55c9354c464bc52d7a9013f49,
  0xbf1017d8cd509e2bd1635157a7eade2a404c919c5faed6b411454c5f23f4fb5b8bd7a84e97abf284fb22ab94c4f5489732fd5ea312d3c5ea4b4fd5c8fb669394,
  0x3256af92a654d7ebb3d40e68f2b4bf37bc44045cd5357b244b6a6b77e9e23f488927809e2bd8a9491fb4f67896d4e62fb19a515fa788a197e50aecaf7c89f988,
  0x54c
     ]) (by decide +kernel))
     (br 144
      (chk 8 4 2 2 5 14 (p512 [
  0x513b7ea1462ca49cab592b10ad8ea4a7a98923ac519f014ec8099f3d1115070651a5dfa4f433d4d2559228d7f1d27b898483d52f3d404649ff09588cb3ed9ab7,
  0x8c4752569d3d3b7f93d252f1a0aac41c85789461ff096999628c7d9471d4959e47451bc4d35a909404fb66a943351d32666c253b444fd6993da09f61fa5fb2cc,
  0xf45aa0e3f4c54dd2e92c044cca4949964aab45e5fa5d89726df6276fd13b7eae6864045aa5ec623a9151b3c5a87d98a4dc75fa4de1218a5a95b1d64a2218b735,
  0x57aec5d94e44a627dc
      ]) (by decide +kernel))
      (br 87
       (chk 8 3 2 2 5 18 (p512 [
  0xc404bb4a5567d8fb1769b4259a4b4fb25aa4a12691feb991580d0453515809eb1d0bb7da7e7a25c5d9117ebed6241c5a8f125a94d6cbe359f6f925a84c4546b7,
  0xacb1334668f26d5e8bf10a6695afb19a5fb14326a68f7c8cd3e46692a730668f2bd325f66999c914484a9cc6997e2719e0e334b118c1987d4f8b14494cbf4bae,
  0x7a2f4f5334a72c4449e3010d33369e559fe40513154c9011d49b2444bbfcbe99a7f8f1a9962fb42830d5d1554c13aae0e19b1d16492a4454c4e53be546bf0ce2,
  0x9acfb51893a8eb2f90fd49602c90ad315014b94a4049b3ed7b3d0cd55d3d64c972ba0e25d0735936ff2127c8474f913af4ff8a92e538c9808f9404c925d62326,
  0x2c4cd18b093c43f94626c894a99b010a378a1266ca44ca526293e809372149923a5170666c0452539aaca5623147d29ccb
       ]) (by decide +kernel))
       (br 82
        (chk 8 3 2 2 4 15 (p512 [
  0xb84aa44a4a38092906b3ecb56592f017f96245422aa3379324dafcd30bf34cde4dcb49685fd5d5bc792d4eca5f21ff551629490a56b4c8e97a8095a58a8e12cd,
  0xc465c250abf2529ea5426f15315f2808beafcbd6788e93ef96986917cf90be7cc747cc056a0d37ca02f192a8c8a841cfe5a90ad3274a384ac420ea37889527b3,
  0x3aa76c9aac243992e196c1be4ff28a3e6564fc553d6989b9a67cc256a03f96b757db
        ]) (by decide +kernel))
        (br 88
         (chk 8 3 2 2 5 16 (p512 [
  0xea32525ef069ea765148aa52f9668d23f4770b46927c5c9fa677f8f919211ae469082168ab29bfcf55d8266021dd76b91f264bd57e2e451b353b3fd092ed6e97,
  0xedfea91761fa7c8e256d146927a4c54157e8a34a7ca76994f13e9eb4e6e404f923df6cd09b9b89b3fc335d8b6b719a7a8668fb15938d31f6b9c9d637c87e97d6,
  0x339a4f52127a9f47c8369fda67d84e33a6e2abb1962ec5d9dc3e4ff69976851768f3e87cd544c4ee8ab2c338fe55a3d363149e8fe84bfcd2b50be4d8bb0d2d33,
  0x314fd14e4fc54569fa26c3f4e2c7bfca2932f98a9fc5c95353dfe5e9319da4a5d5f2850f980a7a17a7f27e2a9d0fa5693d3fd073e5fa53d3b3e489848f94f4
         ]) (by decide +kernel))
         (br 77
          (chk 7 3 2 2 4 11 (p512 [
  0xac9f2927d017cb344f9310b23e62a9f192a76987ca7c2704e6f2a6fb5d83366e2e6a6b988aad4912fbed6e671926785db3d31131699f73d4a8ab2ec272d57e7f,
  0xa9a65d82baecd327afc4f5a6678d3213312ec5a8bf5d8b6699f6ae2fcfb0ee53b4c4295a9d2522ecd39eaa49e9521242529405121325cbf5014262a3ecbb34c4,
  0xd31964c6aeb515664a745dbd429da6679ac5
          ]) (by decide +kernel))
          (chk 9 5 3 3 4 18 (p512 [
  0xb1f225cf98094e18c735da144f5019b9e25dc256e28498a2a3c5f2a323d2d1764e94e8514628de296ade520bb2feb64a9bd35095215f3294f47c9fa78add32cd,
  0x89ac93b4deaa4dc894ac75394945d848a7ca129aaaa5b5727596388f94c53926f09518a11f64e9424fa5abb47c54224b980a133d096a75e89f2b65ea9ea33fcb,
  0xbd11d314658ea971226d11d558e2b70cb5a9a66b25592176b53f4d35fd548a91d34eaa53cd34ed8b3784cf44dc46ce48580ade0869cd045aad7372fa47cb62a0,
  0x2723f62a94ae48e835afe2a3c653095ba8c92a3a939727aa5a13296ae4679725d8f52e57ec9282ff17e25755888a95c9fea0addfa454fb324359fe8abf5a6324,
  0xf12496674e648af48e9a667d272ec5e9ea7ea449f5f937acbe44891d6788ebc4d394873244534732463abf8aa86122f45918a3c57b611292c929b0937889f2f5,
  0x54f88abf4bb1767d1fa808857c8a14d4c5495018e880afdea9125a93a5280ab2b95e8fd4b4f904cafcbd315257e8fd455764dcf180c759e5d49b84b4dcfa3307,
  0x2e1bd762ece242b3c4b94e69a0e2ecb9245961f484b3d0a9f1075d996ab19e7c8bb25c89789a63e541c1a643067da5d6ab78aafcac8fd1fa97489ea0f55fc54c,
  0x110d21ac5db15227ac9602284971febb14278b4e524744ec04b52aa9bd6c2755f3c576699c44badc27d01c4a161242471214a73d469ae4509f42129765a440d5,
  0x111fa78a73014a4405e2f5112474bd2260262c247ca2224e96a45113fd7650c4caecab7887a9febb1fe55976f16285cbf4f10fda2a83271e33b1a7371729b9a7,
  0x5ebc5
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 77
     (br 81
      (chk 8 5 3 3 5 17 (p512 [
  0x43c62a9a85fc24f99892d6b92d12d7e9e298afc78a5a7ca5e3a212889eebd2b54213afd06bbf65a5498245531425015ebc47883e66252bc6c69711d84a866ecf,
  0xec3f94ec11f7311ea4762a43d1198add7a474f517694a02588ff4b4c5377ca64448879a6b17c93a5e837242928b18eadcd335cd604ebd3d4fe282bd3e4ad7ba9,
  0xfb30435be4891fb118091d2bd1135cb1963afaaebb24a9bc062a204409fb112e562455310d65f8b31107896cce87be4d7538a11fa7ac45313e5eeb71ea1eb553,
  0x6f2ae878ce3078f09240a723314d2e3b827be4019ea69a5cd65ac5a93d6997f453f9355052d43d962348143c7ca62bf538a153deebd22268d533ee52b19394dc,
  0x94d2d37084d2e7298a6e
      ]) (by decide +kernel))
      (chk 9 5 2 2 5 19 (p512 [
  0xf15664b5c1bd765fadc7d9fa5da221bc9535cab10abf5e8cd2fd6f1512d445fa2fd765548f157374e60235d092ec5d956bf8ab3c6797a9d93b5f94f7dbdce763,
  0xfc9692d7e93135e4a3c4fd8a9310bdf2950796089ebf47dab5760bba5c546b3f52e3ed626367d4c7ea3a9d8bb92a724e59a1f6679774b176cd8a8f92f4608deb,
  0xaf4f9948973f5119e9295284c95a7f15a812926b272219f4569fafb28266a96a18ab4d621f3291fe84cf47da7b5998864aec849fa4b4fda59e44f5fa4754a5ea,
  0xd63f9763e4f594a847c8cb25e2a5d9f4cbbec5d85f378bd4f85f94b4d7e32494be515115225762dad4879f6cd0f98aabc3e450adcad3ed76970cd7c8ad4b84b,
  0x625d7616ebb33488c062a3253a454cb2ecb7bc9f45594b16acda68d32dd8234d4ad70d6223014a576324ab4e8b72ec578a8f9324fefb4a89d29c7f2ec4296e6b,
  0xa127a8cb34df2cd948f90d35ecf413ed34b4fb5eb343f48ecf4f22ecfb66837e1c9594eab32ce6b78a89725a4295e7fb4c5d94eb71926990a192bb2bd6f791a,
  0x4e9555c544b9f27f9094e44e56e9d94af94959a424fd25b5b176a5a5cc11017ea12ad8b715b6497abb4b94e34d4a6b1a656cc125d767d94ecd9e87ac24294b78,
  0x66cc4a59ea7c12e1624a9fc97b5b06bd0571ad7a65a94de20278a12952fc1b8fe1f59a5fbe43f94ea50b660c66b14f82b49d3cd2cbd1964c84baf55ab106bb79,
  0xa52b1325f232c9d29d4a6f109a6a623f47c9823064b5535e021acb115a52c745295a78c96524ed114f54eab17a3e9f62f4fb609ae182fd495121f5093344ab04,
  0x16a4c706331015894b3b27a658fd3c532426622558227afd0fe5d8d6bd1fa94ac52e4944eca44c
      ]) (by decide +kernel))
     )
     (br 81
      (br 123
       (chk 7 3 2 1 4 14 (p512 [
  0xd5c8731f66b57adc7ca6a8a8bd275e2cf25a4050f27caf33d7a58d0111341234fb11a6b222a2a629f5b92d49496cc496c9df2a527292a1e2dcb97e9f22f5eab1,
  0x12d28a98ae4af0031ad763e5729397e2ecbf24efb27265a8522495273e45ca4ebf4f95ebd2625e9e29684e686bd29ef
       ]) (by decide +kernel))
       (br 91
        (chk 8 3 2 1 5 17 (p512 [
  0xa91d52d0f84d3d7a1ea84d4e2233467af467d2ca57cca42156a08ad3c5f9ead440bf6223ec9b9f67e97df2b117a7ea1260cab50df6204992c462a5280be4b6af,
  0xe602455395399f1106b32eadd3d8a262f5425764e602504fd2354e1830121280ae6a18c153d3d7a424fd1fa84d4d1d67cf47894a968cf43ca0973a4b2e7d8fb8,
  0x449f72d50d3729d25b1848bc49ca128e8cd968f598aec9ca6f012628ea72a75e83b50c8ea959f152a642a0284b5c304fd485ea5285cce52d25a7edd4bf8a8bf4,
  0x14da2a3b3126ebd25a98d3c2f5fa52b3c4759e334f592a422f673012729b94e2d44e2f8
        ]) (by decide +kernel))
        (br 88
         (chk 6 4 2 2 4 14 (p512 [
  0xf4446e6794b4f0b9889424c53965ac66797c7d9a65393e1f4f5509019288abec4e46f3594ed37c8a567c9c808ce5e89f0d65593ef93f93927d9653abc4de12d7,
  0x7cad4b92946587d5588499a7ed649
         ]) (by decide +kernel))
         (chk 9 4 2 2 6 18 (p512 [
  0x124288a12526028ab5c5c5358a9fa3e5253c63a6ba44476022d612a5183849fb3d9bb3c3f91e0fd9a55d0f39941939154f5015f8f9474285e2d718a50a459ea7,
  0xb85f9e30115a8ec254a17af14b44d5fa42a0e5f0fd5fa5a838f18ec94474bf84a845e95a7e896dd478d663a4e53184be522474bd28a52d5a4f9f4b19635fc550,
  0x3d57643cf534caf88a7c3ea3cfebd1e22634f5f8c1a7d53474924e5317c8ad4d51d508692349897ebd1315a95a491159ca62f939935215254744c54309405116,
  0x9cc24501358fb2d576698950d6bf55915314d31768ab347ea03254fc9c8e9f24fabd3a24a6b0963d47d5d93b450d63d57687878bd4d34697e34c579653aab27a,
  0xe912729a9538787723d6a049789f45343c87a3c509e23704a7349cde4d54d49d634fc25764b4d32fc48aac3321252973631827ca2a27caba6996164790ce9f35,
  0x7a7d8a2c693a3c115632590193a5c7ea86b1a7c35a9e3b8e623c733790f4d5254fa4ef5071258e64f92943dea31f592047acd63a2ac4549734932fd2d6f93d64,
  0x4e52a513a7a976274f5409274c6222235732c3349719e2a809ac699fd3e47462a3a7f4054a9915b50d9a335099489f9c8c1d55439288097e6b23cada4e7e9a65,
  0x9cac692c548894156d2dabc9d7627257a5a88ad7152227a95ec5358f53151522ad33fa7c8e93e47525808af27e2a4059626f1d6980324e6f112cb21ea5a4e48b,
  0x11d2ec2868f292970e7755d9a6254814457f1522a8e8f54766e9c8af3d4bb2064b0123ab5a4e7a8ad2fcf540ca4489961bccbad892c04
         ]) (by decide +kernel))
        )
       )
      )
      (br 105
       (chk 9 5 3 3 6 17 (p512 [
  0xd888abccd294c62f4c54c556b18aa5c4b98a5289d0ad3ca5ca527a91578c52b4d2509293148a94a4c922a1252929fa8aa1458c442c5327eabc2be4a8ecedf2a7,
  0x5db269a60bf67a183a2aed6f1fc378cd4f41adff6fa6837bfcb93353a1ce6ebd1f25698a3157a32d2a3fd013f67aab2de1acbf3f93d3353aa506f7f8fe1bc9f5,
  0x5894af914a2ed963149cc24a5568a5788f1485394cc744c57a628bbd5de33505eaedf26299288cb6520da48962cd19a5e9313058a808bd314ad58c24aa9f626a,
  0x7357e8fd3e56abb1567c8ab16c299aebd0b6f9588af2f4f94b52a7f8aa7c2c5f22ed21222bd7eade2fc6595e9da4293aed6f8e87c98c554bd7ea3b3b23b27c18,
  0x480a12bb2aa4aa12c11833116265a967a19639cdc5e82e2aacd2f66e33553af86694a55dcccb2c45e8852c87e6713a7321dbc3394f6587e224811b866cad3d25,
  0x5b057a648ab0ad55a54910de5598a98af4c907f57a961228246b24b126b15305fb3d066c957a272cd0c592b05112ea990b192a22857c8b7982fd495125e4fb31,
  0x83bc1cad15e994a8c913256d2c6f1458e8f94e952b114a2bd8a2b577219484c8be7f09d264fe6b85f1bd2a04e7f58d2e2aab0ab254998a8cd15e6595a4cc545,
  0x6315099067297c899224c913aa53992954d3b3f8a52ec4c8ba949013e592454c5529fc2ea227731abc244d792a227f892aed392a49913af922562132c9475799,
  0xad15a992445e8ad58ca437899255
       ]) (by decide +kernel))
       (br 85
        (chk 9 5 3 3 5 16 (p512 [
  0x313e534fd7da3a2dcbda0d0e7a52ccf13d88a6a10288a96bb2a4a743589112bc6588925622408c152907322c132dfe0f960b2d11678cb5e8a5224bd5b9cd7f15,
  0x42aa9ae579e2735e8ad2bc67a64a097a7c9964455a4f8af4c8f133d3719657ad4c6504a7431f26792d4b8cb29465b3ce7534a88eb3c60a124759e505314b56e7,
  0x90bc490b040b7484e6f5285e260aa4a5a6a274ff2f61248582afa1ca4678cf13a578dc67996970e6b77c848c9c7fbd5320bb7fa12ad11247ad465976a9a76221,
  0xd93ad85baec5e94c734b8b5528bd60abe873d0d722a1e1630f5d9254b4f5788cf2fcb725c2652a5faec3e53a4a97aaf399822fc8ea6a3d49da585b9cd7e474c9,
  0x65397a3f4af358fd5fadce62dc52935a595ab52fc5150998ab621288cc56b0f1ea6797ac1222569ea33cff097648cf15eea735a890a22cf3fd5224582fd10943,
  0xb16e304fdaa9f7635f848cdd3913b7ea4a2bd5b29d934390c04678b63f94d33c9d8ef0943d7633d8221252b24b15794d2950925d3115a60af4849fa96b3c6797,
  0xc87332cd750e4a2ecb524b3b4445d9e2f50e67c96eaf10f88a7254d4335ccf92d2d2a32cd707d569ea4caec4ba0e7c99e33c5dc24a743588fd1525d98288d54f,
  0x927d9fe84a23350fd5887eafce75311132d7722327197377ed0c4b5312c6b22eccf24258cc4679af3712a7aa629087d43caf5f99e53a1b1424ef54de2262a829,
  0x554a5514fb23b310fd5b65b372
        ]) (by decide +kernel))
        (br 101
         (chk 8 4 2 2 5 14 (p512 [
  0x74af1fafb7b82dc549d0c97e93af7509cd1e1ee4092a424ae2e4f7198c933c98bdd4b19e848c97bd3c7bcecde1ee6f585091019e9ee3dc973b1eeaf5b9cd2f53,
  0x7e7da943dcc67f97e7719229a7d5e12c12ac95a99a33dfe673044e9ee2959207c5b50abc4e95e668cf2955f3588e9fb3d649312df772bdf62f499294c94a8a92,
  0x93aec8aa3a2d5f2234f9475facf47897176a09eeb70f7274c6a557867c04f72745b8d6679ee9ba3c5b9fe8eabe76730678fd7d8f596aecc63dcff0f72d542b71,
  0x4dd4a60abc6496e2b8b7678b7404f73e4cf19f77c19013dcc93e43b1726094acf1eeada2aa799eb72032725901274951923ecc93784b5bbdc5a9fe6b2ee7b96e,
  0x19e9e90f57dea2762abb3345899a0f564c9dee9da1e8f16e9b87715c6b
         ]) (by decide +kernel))
         (br 88
          (chk 6 3 2 2 3 12 (p512 [
  0xccd0fd64a832735c9e99a7aa2aaf0de6b9412bcfb35ea625cbf9d8f913e4ec93aaef54bb25411f2669ae4fbec3352e7d9aeb71faaf131649f2ad9ee6bc3cc743,
  0x1f6b94e
          ]) (by decide +kernel))
          (chk 9 6 3 3 5 16 (p512 [
  0x106635c1b25a958ee9dd8c1d8d7532a6f9a59573dc7cb34de3dcd754d3b87a3c57c64c3b23ebf531999b50e1eaf2a62bcc17ba7a2a6b1ad52d8a8f787a7ce6b7,
  0xb8971acf11dd5e1f6ff2b6c9122669ae7fa9c3590f3babc7f92d2047957922238af3feae50e7697a9835e8235c8a3ddf2335218ea2444a1e64a647a9ee7f9929,
  0x3991d49cd7a1d248e88f25d63ac9932d14b9393d7f86f2fc96dfce6a1d5cc985ad2cf127cbf39ced9f5319a888977a842b35094444fbd6c61229729c7ac46766,
  0x8f998d5c37b46a7a863e4b9475098099755d7f9eced92334bf15c7f2649f1393357b150c93797e7dcf43f67a7c98dfe13e730fd7b8779e8ad264409929f0ee8f,
  0xb57a769f0af3d62229aaba768f1e2a72833d09d478fb4fd647f379cd7a18c7327c4f92e27572851317aa647e84ca14811e52e18c891cd3eaf0f77c87bd253da6,
  0x3b4931a44484bd285f6889e2d767831a5cc943c67c845785e9f30f2fccfaba4ef7131b4aea8ea824d52150531535924059f3d9dd0c12cd73ecad21e6b9f7590f,
  0xf5448531ea793dd2e6f649013dcc78ad3dca6bd24a476f23f5257b8fb21e7bcc6b610ac1d5e2a9f7c9274d493a529ac551d077474ad16a56af496324f10f290a,
  0xf398e2938ad29c7f1f68794c9643d270fb1be2a43ca64b4f90913a853d44892984a843f4f54babc4950f258f53f47a9729741c4babcc639a7c7a8f12e44c942,
  0x633e4891fa57bdc4ecde578febd0b52a696406425fb3c234fb6793b1eaaba76f713a9db34de8f0f933dee2fc5e992f733c42d6eae3345ebdcc957a769f1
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
private theorem a_sub_8 : ClosedState 218 (0x2000000000000000000200000800100000000000000000000000000, 0x820820027ff400000000000000000000000000) :=
  (br 157
   (br 142
    (chk 8 4 2 2 6 15 (p512 [
  0xf33137aaa423c4aa96a92827ef6a9d554b093d513648b1a26f198855cbf5aa07091269392a40484aaaa6a635765880d5d6e207554257af10792fd2678cdd9f3d,
  0x484259178976bf157a1c8490b1d1367ca4989794c71e2f2aaa63574f8afa1ea9aed315b87aa5d31658c73c52d1a6668b0c4ebe96a7df215f7ea12bb2be4bb2d9,
  0x8329d274dd26cd0d33c62631d133c54a24483cb4f12aa96b34a799ab144d26424f153c7a9e284a9e9312681adc4e996405565b9629c8bb4e62707132879eb316,
  0xd316a5b865ad4c5679453c592524789075a8f5648912d57a9bd544c8f669b1706bf1e2ab9499fa6e55c55e872d213373c59f2116a264cb18a9f5fbe432da6529,
  0x83a7e55d3faab2484cdc4fd92
    ]) (by decide +kernel))
    (br 158
     (chk 9 5 3 3 5 18 (p512 [
  0xaa94b19a74d9389baf452d372c592fd484849fa52cfdba9322ecd362cc455d3784b06221532ecb15ac2465bc455e969b89f44cb184c445d9e3290c988bdd9f35,
  0x7b2c66efd2f44c98a266032d8882ab2d4257b013c46095378b1652cf0b14c596698f1464bf2aa466d2d34b82ecbd7ab4cb546434d76fd6b91947d4e424fd1a67,
  0xb1315413f43d652a0a3280a94789fa8495a17697294d34fd364eff11916aa9b269a5887eb5c7ebc64a3c54d24d8a44c9340c81a26254b127d1f8c84bc7d9224c,
  0xd4eb7222aaac4576aa64ad217689274bd2c5ae52d4e252f12fcc9287695bbd4a994d66d4f2ba909fad7a58fda086bca47ab26d229da3306bfd5d4faab16624a4,
  0x2bd6de4cd21ab866bc56948602d724a494fd6baae406425a4f55558b4f2824250190a664246bc85554ce9e69e3ea7a695d1765ab5ca7112464f12ad4b485762a,
  0xbc3d4f7ecc448652b886b9e3290c990d058a7e9214a45ba4b0946501529195048f98b6f189b7e9d01088b1579a999790d5cc79ea24b4154d1923e62a66a1bf49,
  0xde34ccb64a96fd2f66e2dc695b54f52d0990d346997a5d8c12ec732956e5649f2bb552ba69eaac952c5a982aa8c943cbf39926b77aa5a6655958d093d49f35c7,
  0x24216bf47eb14b1cdc54d0344dfa528a75a9537a9134fe4c5593e27deabd296aa98329d6e588f7555ea52cc1628c92
     ]) (by decide +kernel))
     (br 153
      (chk 8 3 2 2 4 16 (p512 [
  0x769858b4d4157ccd16269a4d8ef918e2326bbf52d2af2918f5f2fd76cf20e404c729ef70aed30f74ba1283962cf43c4aa1e334404f56699e972eb5faba7df2cb,
  0xd4abaf4b74dafc49ab23fc9344e9e1fecdb199b40458a26931ea96a6a9fab8c9538c920244d014fd5ebe878505294d52e44cbb1ec2992e5f4f848a023b29d275,
  0x485925ea6b6925252d549a925406aab126341ab921424b163b4c16ebd2a63f52ec91fb415d8b144c976989b63d7cae98a84a8a3d5623d4bd4d4c76986493e58b,
  0x7e95344cb7485e22c4fd4854164aec4b936cd96947d4f4fa42a9962a09214a5351ea
      ]) (by decide +kernel))
      (br 123
       (chk 8 3 2 2 4 17 (p512 [
  0xea94f514a98d7caf8fe22202bd044bf4bd5cbe4b16792525a3d52d398f54b49b49c456e51496bf5073c43f4f996a6a7ac443f4f539926b7094cb57252b3ea6cb,
  0x13494cd4fbe68244ccf78a4c928bf2dccf889e27ac0c5f8cf2fcf91f26f4997110f2e287afcaf4f99ef94e4f517ef189a069b25a5899225acd8092d839015285,
  0x9d6499b133c55f350e2a1ac657c9466cb5f29f1353d4cf4c62208d7ec44193073f4995c95e66be4335f29f0f94a6e24aaf65a1fb4d4c425d7a37932508b92bd,
  0xa59e244d291f4d73c66a073a1ae4d744e5acf192cd855cc1a1c3dea93850d9260a9afd578c93d5720555355e9733d312e5019685c8b598bf443cb53c56366a4e,
  0x3ec4ca59538793125d6af509757cb41f31354d29
       ]) (by decide +kernel))
       (br 143
        (chk 9 4 2 2 4 17 (p512 [
  0x5d36f588adca98b1bf52a9087948576444f94247f9f292ad55f8993714c94c84b144e862ecc726a948f64fc8513498971564ba4b274d425c4bbe5fa92cdd96cf,
  0xf289b1d4e9312e18f4b25e9a22753988a5a8278c4d435587d29d3652d31658cb29d261e4d18e75314d64c4c4c6a64bb2c5d94e9312a8994e18f4b43c7fac5763,
  0xc2aee2250df29f0bd4f95612e55bf69a1564dbfd8e25c6f17aa1a7e6ecb1195053f5e992465f20b15e84bb34b17cb2e6e3fc64d7d3734caf9f36b63848592489,
  0x9cd4150ca77c8f91437cac5213fc7f98f87a831310cd363aac7887b15d7eaa67ad341e313b7cc5a61fd360c652b34b19394b48458c9ca71a69098289b5caca96,
  0x26f5e8c73e562bb0b7d2cbd2c5a65058e44d4e9b13234cbb283a34c71eaf88996ad757ca5a26d35e91329cc11fa27a865383c626d729d1b89203411a6b17f83b,
  0x1424c4a52c4f6938e69724eaf11363895938a71cd4b4c47c9273ea0
        ]) (by decide +kernel))
        (chk 9 4 3 2 4 19 (p512 [
  0xac9484d143d5e2a5a8a8c9ec2b4cd78d04325ea6299ab10b164860d660278b3c63c456e20701444f90f17c99ebf44c54e969095341de2a0b14cd18e66bd65b29,
  0xea5295544d4315542a72936695514a34ef701157392930f62d15f2514c918e8c9f2ad2fc2b4c18198e7cb142757ef11762ede25895a7c8f13058b3567955232a,
  0xf58891342539182a70a131e2658ab45697a41cc72b71e1cd012953ac502ed3aaeaacb12b58a43c9d2c59b3515584927226ab295a6f5176aba86aa94b17e89b4d,
  0x50135e4ad352cf515a7ab25195886ba3501336820bd7ad5484b4d1913f49d01b4a0e34e32b119b41a28cba86bd554ad44c34cc97f8d35e9095294f9f8c72ee62,
  0x4c14649aabaf15e883afcd32aa69a62a1cd6123c5214c4809aec51ea2fe0223daea50cd44dea928f18c97e49612bd20e9890135d8a0c16bbc5094054a7bc484c,
  0xa99235afc316c1af49b49b365af9183928c1889f224cabe0cf919b2d33d1129688c9c5bc859652e06a50f17a8f1628f5908f53c444b5d4a404f56489ca0eb4bd,
  0x54cf9689334c2f57257af262cb57f11296126bf9b94b214cb16252d1e65d1434d8a5beb2564bfb5b064a5ad3732d9a5bc93a8287996cd2b34b9c9553047916a7,
  0xfc8c919a6b3469992a1ac49c97ea599258a9290bd49f9eaa6d145154d32d9b410acabd62516966256f1725b99eb11734b9b8ff26eb14e49ba72a6a96957a860a,
  0x3146497a5aa
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 127
    (br 77
     (br 73
      (chk 7 5 3 3 4 16 (p512 [
  0x14857657adc464fd558a51fb19506424ad01132ab2bd7ec718e3797e31c48afd2947d2b4fc6f8187eb1c733c556a717a448f6678a12bde22ec57ab499ad62afb,
  0x1311fc8f17c7b1e2809fa5eccc4fd3c7ea1269a7e3d9bc405122f96c4fd313f5a62d49140cde2c6667744cbf080afd2147ce6998ce504f
      ]) (by decide +kernel))
      (br 153
       (chk 8 3 1 1 4 14 (p512 [
  0x7e02ad6986bd4c7b2ddf612ed37e8fd2dc7d9fa5b8cd6a2bd1d132fda0ac42f59e1ed4e162d32ec648f65ad531edfa6099e97ab8788ccfb5b901325092658ebf,
  0xe5924f84ed5cb729cbb788b74a4a7c75f65be6a30e9724ab71a65dc76be47cf90b58a8fe5d9f43daa6831326a5a864abe3a14ad33ed3e176fda08d37ac8417a4,
  0x2757a7aa9af10eabe97a1eca527c6baaf7daa925b4b4c5bd4fa69ae604af8ebec1e3531eda635df73505bbf70234eae8fd043
       ]) (by decide +kernel))
       (br 154
        (chk 7 3 2 2 4 12 (p512 [
  0x508522b7d4957a529ac5d9e67a47c44a5cd758d4c4496a8e97f294bb4951d639412ed4e18e5ad2c63d05fa2ed1f7ac4c5d8f61cc3995c7b4b87ec4d4e44d8ebf,
  0x2e7152ec79145494fd8fc846b92e3d8ce3ea3eb10ee5df0a274b11dc56a5c58cfd56224f73d27224b093d478b3ca
        ]) (by decide +kernel))
        (br 95
         (chk 7 2 1 1 4 12 (p512 [
  0xba925ecc48619c4c4c56252b4c26216c662995c7eb3e26294b16991d1a6fd0e6f53da5c95992559a6c722a53d4e58a7a4556e52c48aae589773d1769ec96a703,
  0x2dc7e93e67aecfb157524bd989f6111a
         ]) (by decide +kernel))
         (chk 9 6 3 3 5 16 (p512 [
  0x25e33d29688ce464abe78ca49ca7b411e2a0a2aa695f16ef1a9c963e2dcb10f17ecc4fb0f1989f61fd43152625dafea29119c8f9a094128298d4d3992c7d6b13,
  0xf498bc49c9e2454f9a9c75f62dc8a94ad31574694ac957c25d763058e5b9f5ea24a7a97a9d2ec9893a4c53915a5b94a973eade54c548aadecf508bb454699f63,
  0x47dfa525eb5358c0c958f14554a256fd22ac14e92b22a78a944adfa7ca74fa2ecb134b1533c78a2aa50b133dfa2162a9d2528a8cf2ed25b79153eaf66216eaf2,
  0x13a7d232788975b94a0df1fa5d4c3791d8a8c75393d4eaaca59253f63e52a7a5b8672a5122dc5594a6bd2e2a7b4a89732c5c8a94b9ae5b9ecbaa7a8e9312f497,
  0x563530fd64a82273115062a25ccb14e8f976b70ce6b9721e3535d9ae7a4a5411eaa7a9c9492929d564752552a746152ebb9094f57d1f0a72dcb76f1768a95e67,
  0x295735ca517a57aaf7d14a8fc94d60eb4d264f2d30b661cbbd2cf22fb7f4745b99e4c9e6aecb1764e56e454a52ef452d63afb9e85ea3f314e43a97b1527a6bc9,
  0xf48ebd458a964297111347398aa56405ea32c78cc407a69cc63e4e62af513236a56fd4a8cf324bd3d46f0ce538793794122315324794752e631ae4b8d725d925,
  0x4a4a51f3f515156529fa8a9ee96c7131648c9294ab3f52a07b7a9fac91565e89d324851ecea7e9aca515e8f90a7ea567a4548aab4bd3f48958855d14950759eb,
  0x4f7124854d4f89e8ee33c7dfa0ef3f2944f67e588ce2754b29143318e94120298a3eb107b295ae8fcf64a152b1162528f6672bd5c569fa505014a480c75563d5,
  0x1291159ca42274bb9888f454b194d2c4f5292c51da497db9d3c3b94b8f942888ab80d045a9fa7a83baac951ee7a294779089958cfc9fa622acee24329
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 153
      (br 160
       (chk 7 3 1 1 4 11 (p512 [
  0x523b579ec04af87dadc56a962aa2849adcb527cd314a63cd54566be495a622bc3e10a64a5cbf17f49468f12d464afe7a44c1124fa66aeb1242a49629eb25a6fd,
  0x314bb1f65ba4294d24c90a58ac7c34cbb8a8632bea4becf110ad3668b134c69d24fb5f91
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x1f9097e7b18d2ed30f68b0b1265a69363839a268fa42c92dd4e2f5354fc4b97e399aca6c7d7f27f130c631d7f5551f44cf6315354b8974790147526d350eaf5f,
  0x58a429ed54849ea7ca4369ab87d94a636bcd53ed32127899a5f91f23e589ec5e94a9369869d5e5363e9316954f2e3ed135e8a9d363ebb5b85fa3e970b1484f61,
  0xa523a26562c74981d8f6fb14d1f0c58998798a3e8499a47e42625559e94d4f49ea9b558eaa757089af4a51d94d5ad69324b12db5ca98a5424f919f5c56da4a12,
  0x4c655d763d94a5a55f3d4783d1fcbf19a2e96a78ad3572ab070b69a88ede45b4c9499491522b2921256cd6d21ac5f7dac4579073c55a5f8948bfbda5c5fc1d22,
  0xe274a53dd5c1ed62c727ea28f9a68b1264f52f66aa9da44fd533dbed5e1fa4754a7b08e4497623ab14d54d3da5d7e2845fd535d95f553ec2be023e98c4ba942e,
  0x32aab4ce48918a4ea942858a8f93a4a53555d1f589ec5095aab95555d626386b5295c52952509f23f6a63d4abd563a1431d94b252e3e458a427b0b17c94a8392,
  0xa535a489f56d6f0cd63d4c63cd43e56e938f847b5c2dc4c96ecd4b98d131cc7886713d0a2ed5a19a78a5cbf23d6e3ba4d7afb17a4860e6b8349ecd758856cf51,
  0xcd2529ac844c6c28fc4d26f11217ea1220e9313294d8562292fd6784ba4ca6a52c978afc7ca7ebf98735c5f99b4f19b3f31266cf49e87e578f92dd275316278c,
  0x8ec84951629094c5a93d44c8ed6d7a33d424a5531eab8aa78d2a7610b55e99e90cd6ae6bc5e94291c789acf571485138f85b97a
       ]) (by decide +kernel))
      )
      (br 73
       (br 144
        (chk 8 4 2 2 5 16 (p512 [
  0xd56d1f5b8ab14e629624ad573d7ed04b099e4d63258a82474a54a40913267cd49ac64569e294d055631462c05113f43c58aa523aa0a6a88ac5a64d509335f73f,
  0x7ad33ec6b63a66c24f594ac495a8a476060fdabcf5a62b73d7da731129aa285dddc8fd8c888bf46556658b127c88a95a73d516af3516a47507568d35293e18b4,
  0xa434cfb1f72b3c63a98901929317a8464ce2152f093d45fa9e7aa51fa949ea3c478a94f62dccd4c5391314f6ee8397e95bd467bf63a1a73d4e60299156406be2,
  0x2d49e9faf13ec849017d9e2b71f678a629c8f12b4d32034d9eaac5395a23ef13d466afd6e2fcd332c3c5072751ac509ea02d33c63aad55c
        ]) (by decide +kernel))
        (br 137
         (chk 8 5 2 2 4 13 (p512 [
  0xd2947ec64fb1fa52bc5320bebb18e8c976fd07d97d769c972f15b8c716e4cbc4a0a6a4cbf5221072dd76f13f55aab23a81a528f92b4e5295e94a23b434ad56f5,
  0x43154f4afc0d6a09f98aed2b8ca3efd30e22e061c4032725141d765e4af9c7362dcad4e52b20e5baed7a23e959d5532f447ea6fb4f90352bc478844d05197e8f,
  0x2dc4e4b78a892a6b15335318c89cc552519a9fa08b756cc755e3ebb0bb5896e1
         ]) (by decide +kernel))
         (br 95
          (chk 8 5 3 3 5 16 (p512 [
  0xe99a63d6c7ecf65623aa51762751d78863a74f57cc54c50d37cb3425dea7caf45d9a655bf5224f4aba82f180a644c9f632d6a3c4cd4b8e61e2d3d0d2b81956b7,
  0xe28c991115c8d0e827155c1c839118e9013f56225d3e5347aac576679117d9ec7898e7e98a6799a3c4fd31cb21fa7aa07151facf069639e2ab156679b5763c47,
  0x2406563e4b1a091518e9d3c46797a91949153d4c50bb31ca5aa8f13eb2c93b4c789fac8d0543389012445060252b4c9f0fa67aed0a0dec72561bd8e11c61579,
  0x25dc544eb36b729658f520269a06a53f50ac71292450a8e956a716267a066993d33d5b25267aec5da567dc049a91aa0a442b8b6459769f42a5c28b5758d538aa,
  0x13af13eca9b4ccd2ec8b1128099e4054a948f1a0a14628b227cb11cccf13c58a2c6991727659dc8a892d54b1156928d7012ec476aea7962558f512
          ]) (by decide +kernel))
          (chk 9 4 2 2 5 16 (p512 [
  0xacfc668bd4a50a3345899a992783bc1aec5d9525ab3d2e535410b55be12788bd48c7494a9e78b14215f222a80e1caf50e7227b5356e3ecd0cd424da5aac56efb,
  0xa95634d4a28a9aa3c771a6a5669492533d1a677588b14f49a93558a82a6aecab9f8f1116cd19ab1a184fcf4b11623599a454c5406a68fe1c5293e58c9c9e97a9,
  0x69956556122ecb1c252e8894f358c85b1a6b112ea1a4e3b94eab1766588e1dd2a538a1cc4b4aaf2922b1f5bbc469878b2e864554daac045aa96833d23a13e673,
  0xc460715899a3b162669beb612236d54fd5a4d69724abeae21ad57aad3da623e9ca0278d34b12e2a685ed5cb5789574e612cd0d35fe0278c94fd0bba695b11196,
  0x51f1724f8b235aaa61e631d29a1663a9912a35ad3295b8f15a4a69e2b486c558373f61c4d54a80ad27e9e21d569112f14064e4049f244433bd5cb4a7e0b89e13,
  0x4dd58317a2ac99bab07011538aa6a7ec7c5d95a494ad2f60288ca632b10794e94e6296a3f4992ec3b8fecb5588ed5c911966b08ec262a9512ecd5e85db2d3e5c,
  0x4f451557c95b3fc19354fc849fa9749d9a112a7ca44a511bace466955494cd4e8572dcfe020fa8e94ac724ad3196bc97294b341f44cb362afda08bd2622adf28,
  0x4d706bd2024ba36329f13e4b9291dd966385ab4d0331e124745ea446d788b8d048d80a945693523a9cd54a7a735f8a898a735f8f9552730994898c245695faba,
  0x8a96c62a2a8fa529720216e93aeccb7c8c8c651d8a9122848910aa29227eb4d2ebd1e22b72753da665846d04cb5b8973e47cbc57a32cd31a6adc9c8f91e7c945,
  0x4a48d4642d49178a328a88d32d1fb991c
          ]) (by decide +kernel))
         )
        )
       )
       (br 158
        (br 160
         (chk 8 3 2 2 5 13 (p512 [
  0xa2aea494d40c9918d2ebb22a58b2c2bd7662aad6e2fcb12dd4f0b75d957110b781a2749176af53bf4489622ad2556d6a2d455a4b152af4d56915b49433ed4b01,
  0xfee2b52aaab98a5a9295251dadb349aa4e24e9735d5618aab55458cd46bcaeb65b525b4845a645f976658bb45aae62554692069395e35d16ab24298b14cd4569,
  0x11f40ccb5b92ebb0af8ea2aa7121495a62b55615eab4a56ec523a92a422dd254482b55645c4cbfa69152
         ]) (by decide +kernel))
         (br 69
          (chk 7 3 1 1 3 14 (p512 [
  0x1b26ae2ee4f90394d2c40c66bf5bb2c4b91d49ca527e2a668730b731b2c5dd4d8ac4686fb131a6855c455740e961ad43325ea2b657ac2c3c745dddde2525f713,
  0xfdea2fd5f430b72b51a15a68d6e5359ea7bc63a4549f8b9a1aac4699eb74c9195287b4762261c8cca5714756303094d0e965f8fd0cf4641bc1afc50e6a8ead4a,
  0x61c9f17f1d4d4bb9558e8b53d4af2fe6aab2aa3f56f1
          ]) (by decide +kernel))
          (br 101
           (chk 8 5 3 3 5 13 (p512 [
  0x4af2a495eab1125d95e55f362aac9d6d1f55b4e6b271294743cad4e618c325327357831ddd570fd47ce68195340eaf4d2ee58ca4789f71d478cd2bc7dd0d3eb7,
  0x3555e531a69dca189cd6d63c28adbc4add56e22b71d334c28a54c5a7779485a94a4ca3c7714aaf2d23f9fa9f2ae5a8fe7a89d2d43493f093f46e3baae9a1e4b,
  0x528f2fc9f0bb27de22253169858a3d6a34d7f350cad4d1e5f880b4d3e494cd8ed34b4a9a13f83adabc819a65a706bb84a686cf2c4d39a88cb3ea65566247467a,
  0xa923a17b7d2c6
           ]) (by decide +kernel))
           (br 87
            (chk 8 4 2 2 4 17 (p512 [
  0x294ad315763253138cd5c266aa569f6265620cd4b1562dd353e4648913e4760284b4c8cc0d772723254d1349592a72028e8b13d8449ec735d9562664e49d4ebf,
  0x28b711d89a5c4b92947d7ad311d6996e3b93eab788f1444cda3e90b245dc06962ec15658ad266c8484a5258ad3354b8b13d54a4067ed350eaa1217e96abe99a9,
  0x3dc24f55d8b14767e514fda994d8fb4d6350c448a9a3ef134f194b873a58f13f47b44478c74bbca5567dadc90a6a9
            ]) (by decide +kernel))
            (br 79
             (chk 8 4 2 2 5 15 (p512 [
  0x3dea8abc44c53284d563a525572aeb4d364ed31535d99a23abd53452e22ab69953162d33369252469956bd78949425934944cac5fa5e4b93c42eda6aada5eb35,
  0xcd7eab1e27a9312947ea5d92ab8f526262df52524aaba3e98af44957a8f94f7aaacaaae26ba969a314f51af711aeaba42bbdacab9ea3d6265fa434d8894f4042,
  0x127e8fd55c25eeeabc4c735b866d5c7ac4c2d47fa99cd7b4d0b9d36ee44563406af6b0e6808bd2dc8f78953aac745a91d446262b47b474e61328894f135d83d9,
  0x84a72c3af557494b12e2b78c7af6eeabcc4aa9f75b2
             ]) (by decide +kernel))
             (chk 9 4 2 2 5 21 (p512 [
  0x62528e9cd6ebf11f5693a2f56a8987344d4947d273f9534783696a44a3cc92d2a287b334575895552a5c3dafda62f4f147c78a64788fe54d0c94a928fc4d56fb,
  0xf45d9ec7891a4663e50deb7744454a86c4ca42deb52e290bd480af5e31d55adc35a2611cb52b8f63f47ebd527538a78e6bb2a43f60639c9d562c4399125749da,
  0x23e332555a9c39aa68f91e4963254d03aa8630f14a8c921c4c3c91a1cc3ea70ad2f447a9a3e964ac3b11c792646b153466e695c0c6486b1ede23c633134b9093,
  0x5a5458c83d89178d4c7ec4d923d4bb9ec9aac44791d789ea35e8650e037d07a98b2129afd1fa47a45e2222a6d2d013c56a2347b404b18c9d4a6a3a35ca280a86,
  0x87764d2523f77111cd84adf4753e95280a34ab9852539b46c0d630c52a4b50f27f67d0c55d3f69880a628abd4ad1a6bd78c7446606b155a3c479692d5e21b4f1,
  0x912e66cb18197a3bab64eab0c9569523d86b3354a08e4ba74ad04ba13534753a569bca996312ad749ce635b3c2f92e25c6b3784729aa99bce6c91e2649ecb15d,
  0x9aa4a22a1c05321dc6b93a488d34b9f54324aa68bd1de3af14055a2c484a93351eb4d1199f8d335d6f7aa079327f257e93526a8e9195d9a63b8cfc99433164a9,
  0xb151f4055ac918a2e5eaa50773d95aa923ac197a335fa4a51d80ac5a6970775550169a321765c91a4563a06d35a5c048e289254b91dde218a9747592f509769a,
  0x81aa4298ad12ab1245a678b5c64c9c6695a2f4cd5a864d4cf51ec5e9323dbc62618c9933cfd818a7a735332489ac4326a658ad63210abb169a6ab4314b95d83d,
  0xad1e264a64
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (br 154
         (chk 9 4 2 1 5 20 (p512 [
  0xb6297549ccb19689a2ca712e3d99e39aec0cbc1be47eac4ea34d134c8d35ea7c679f665a8763176504f1a1ac652e4eab8a8fb32c3db4c7a9a6bb0cd89cae52bf,
  0x2e57b4c4889146a8abd6685793955b4e4252d1922a9cb4d43098d2d4569c24f558ca458d5339a26292889cd138e97a26453499529625ed54bb05b484e663a26a,
  0x90ab5d99e7909f245a6cd283217884c976aab4ccf47c31e26ab24ea19491ecab50eb70917af17db1422ccb7898e17a55cc478c65a64ac95d251f0bba5bd6261,
  0x6f1132bd56484f92123d642ab15ab12f47c8f59fc4ca29215bdea55e1331093be59a8988958d24476923354b4c6131569a3e2acd30bb559a74b176cda091522b,
  0xb3fa5c3fa7e93aac3f9aeb52a6ada4e3c5ae9f69971157071e3276585db4d4317a7cd4c5de7c4e997831a6b1485138f8b1a265e9e34b177190f92c51355c559f,
  0xf0b969a33578fc843f6260a15dbe43f87b2ec974e8b649cd74fb4c67d0c27da6cb2264c51335cfab18c73f541a1aae2a514a9be4f550e3eb11e25e4a149c4499,
  0x28cb272525e25a89d8caf4fb09d69a963ecd13e1fca5a7f0acd94b22a8eb1c8eaed56525162bd496982bd815599e2e57a34e931547dfa7ac4c898f528a7eaacc,
  0x5245dd565ed0c3e5564e4cba1883a86abcd8ad3f53216ccda869f5e93908ca7f5bb9a72c7b4c7cd0c69b5c466ee93d8d2b15196196b53f57a42484a74a75
         ]) (by decide +kernel))
         (br 69
          (chk 8 3 2 1 4 13 (p512 [
  0x5e9b4b7a8f118e5d9af25515115687d3ec4b9524ca245da9c7da945da3a0f6fb7c9eab11422ee7292a7c7a9313ed3f4957608ec73f8f59c9ae40cf553aae2b13,
  0x152b4b56399afb58d0c7892112ebf2c5ea1215bbc4bf2c59a49490a4af12c511568b11fb193d460cab8eafcbaa4b418ac0c7885dadcf966a222dd4950c6496f5,
  0xb58a9017a878c54fd1923d4fd318a6ab222fb4a91d1cc7da949f1277da4b1529d296695749c41d3a469eaab156fb22aa70af8a9ea4f8c77d94d7e16a3eb1caf1,
  0x5355f1eb3949d110f1199574105a9ea66d2c959c97e2aca593c54a5a4ecf22224ead1f2
          ]) (by decide +kernel))
          (br 79
           (chk 8 4 2 2 4 14 (p512 [
  0x3afe2a4e5458f87ad351d1ea4762a32d5b8fcc435cfda5a4235e4b412b632d5ba5c9da61af152c42a62abfa18f528214f41928f59cc548aa727a8f192c7e26ab,
  0x2a92852a164ebf699cc7c9922fc8fa651518e6255ca6aa71f9293114b55ca65fa5c989395e4c54c62ab78f15063f1314b649a67323a648536998d767b23a4e49,
  0x8f14caf47c5d891c39877c99263115224c6d723f279cb4c49e9a0f8a749cde7d945c1b362725b9578fade456034b2fea60766bc5435e72cd26264a032112b272,
  0x9d988f59cc547ea4acdc7e26bb0f980a2a242f50fd3d69aa0c7c319793d52f15988b12228ebe45e99af50b65d96f47cc64551f4c8f1a6d04536b6c1a9731939,
  0x15e3fd4e2a47d152bd4366a426322a8f97324f1f5bd01a59f61ac8fd2d6e64953
           ]) (by decide +kernel))
           (br 71
            (chk 8 5 2 2 5 14 (p512 [
  0xdc0c633ed6e4a51f455092a48c9f63ecd31ccf9449094eb2d4a2449ca24c50fd338fa1cd6ebb2ae4e97627522cb4c8a9206bb3ecf6cd15e1574b47d2950606b1,
  0x278ad4c8cc445da5693d05fa9524a49d454e62a24ed332df23f5094949c8faa1c5429cdb01a683193a46942d313a31c0e524a53f4e480bc495bee3a11c48b2c5,
  0x56405153dbd4a69ea273535062b0315e54d763d94a5b8af16ad3559538187ca4539658234a54b95ed31014a5a6ab1ae55c0c4e976cb7a8d340c67c6509454939,
  0x54ca9b2cfb1ec5334c1011b84cd769aac56d15658d769bf4405155d996555494c51f50d
            ]) (by decide +kernel))
            (br 160
             (chk 8 4 2 2 5 13 (p512 [
  0xfa2af122a4057544d8abf286b1485572523aaa88997ec91112a4bf89aae562ac55aec4455658a874b9892532c989ae40cc55f89989aac5d9632b64a93ac62afd,
  0xe465a57532aec644c9cadca512e34d4a53b35f3450a93e5011fcb15d8bb14b1517ef90c969a87010ee2950156a9a7cc7d5e1f280adc6f2fd4e45543176629438,
  0x274452a2b53947cf14c626315014c57eab15d335a6b11766594d50c9f99b91ae8a517eab2662a4847f156528595babc5dc0de31d0b72c57611a4752ab1325a64,
  0xd732d0129c94a0278a6265adc7c8ad93a622d4aea9b
             ]) (by decide +kernel))
             (br 156
              (chk 8 3 2 2 4 14 (p512 [
  0x654e264a5010ab5e96aaf928b7c4d5f1f667a2b098eac47d87344c8aa669a8ea524748c9e3532a7135e8fb588f9244b51f2908991f2909ed5eb1698b71cd96cd,
  0x7b290d340eee40494a0389468ab2d4c97cd345b9a680d4deb4b1964a54b01428db6b4d0394aba56e3aab7aa4b2113f18f532b52969a3218ea9a52d32a694c0e9,
  0x5ccdab68fbc5190bda7a7ed3057a3f157d91d78a328881e2a11f55b50e53697aaac5ea021a7113d85aaddf22f499252889ec4bbe52a47d498998d5b489dac3e5,
  0x2
              ]) (by decide +kernel))
              (br 161
               (chk 7 3 2 1 4 13 (p512 [
  0xd0c97ea12892274f638afb24fb549075aac435de231d155f864ca56325095a634d0ee9398e7ca543b85baa4c11dce663afcafac5560bc7f17ea5e8c55bed5ecb,
  0xf98a80a128ad34536569390164a5278a543c63a6487d9e31d35c78e44649e34f94a3f13063d7e3a3d463a0e5bc7478b26522ff295364e31e56bf0ee207093d4f,
  0x4ac8
               ]) (by decide +kernel))
               (chk 9 3 2 2 5 18 (p512 [
  0xa9257eac48ea5321131af84ecc62b1323a928b194c0ca591589a061e31d535037e94b84aa488a52264adc19492b52590a9701559010f194a62a9a27152adf73f,
  0xad2c4de2b95d15a5dc54949498ea2b01cd9153d462b25012c5ae970fa1cd4a2ec5b3f56289897294c7908b10b144e0e63c947e96252c84f6af698f93f48ea8a5,
  0xaa6f54ab4c6799669afd0305aaed2e53a0652996cd0ab25c5abe5a6b1a2c9ca999e3c5318a8f146458c556f818b72332756d31398b12425896a3995c6f08e298,
  0x2a494c1cc70fe4a51d5b8eea788ac74c969aad973119a6590152d1f39a060a1469f25fbd52529b03039c7d7669d4e6217a648633252abb2d6a9855a5e2a40494,
  0x78f97e3c478b243f50a5bad626bba98d73249097e64894b4e9ebb0ba819fa8987f2a51240c7eb4c8ac6532ab1ae818fe69956b55884ec548eaa6898febb2adf6,
  0x5889111ae33b4ccf17635ca5af5a62f4f95ac7c47da6949035fbd42feaaafa9f25a6833cbbabbc4afd6c69a434f14f698d3486ab498e9150b7a92b0d5d8f2dcc,
  0xbb13a9169be51115a2fe4a25d9b011138399632d7a20669aed015f8b164bd6534505cb4e2a24b493e6263d5133e45eb4d7e2fc51626a585ac4d2bafbf4af97ef,
  0xcf89afe53606ab0e6578fecb15d3c4e681c7ca599e233533ed1d8082f5fa90d35718f8555935752c535425f907aba3ea5b4c608fb2fc5fa25762fd4f14f4baae,
  0x1e25fb14a98f17ac043d4f13dca50311d8094d474a7abb2941c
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
    (br 136
     (br 79
      (chk 9 5 3 3 6 17 (p512 [
  0x4a4c8e97996a571323a26c5f7b8d67321e1fa89cb4f57b9370f575484f58fa3aa30f72fd26b19315d54b1cd2d5d8fb50cf54e5374b54624cb1aecbf4dc56beb7,
  0xf6ababc5bdf6f74990943ce6474d717ef51314569e8794d4c63efd2027b9ea3d6628fa6447e1f0951857892bb176fb272a59ef5315eb48a6ac5218f8fb7b8f58,
  0x424adc05935393aac4548ea0284925762d90f579094b825d2a3caed823d5ee10a4c95efd3d4430bb296af9eab69b8989ea628aa3eabbf426cb52a5f70911f3f5,
  0x44cab93d8f857bf4b55ed4dae21e84d4c39a275f2c63d6a71515f7a99e2d6a9ae4f5b18a99ce9f872a669b5d4e35c7ec4cb9075284f58a9093d63e35cb9808fd,
  0x546cf1153d6be45464abf093d69e33c44cd333d43506be1eea71f56c8499e44c5ed4c89b4ccf8fab633d2d8aa5eae19e3d63e34e02474fd3d64215d7f5f9b8fd,
  0x5d2e25d6b93aec5ca3aaf93744cc584a021ae2aa92aec5abe4dd5fa4bdd2626e1ace68997f094b442516a505f7ea125ced614d80df48b96b5c7e8ad6b97a52c6,
  0xc532c914f7eac63164563b434243d83dbf4fb135d864c4ca14d850c9d963dc7b95712d7e8698ad0c95c4d7284aec89a3a8aa6ccbaf87fb59094dc1debe2e5135,
  0x879f6bd15b87bd67a7e8d316ab93d4d70bf278084257aa6cf5351f6a58d79ebf63e193404f5a687d2e5014ba62bb7b87b9a72d15e5c9a64dbf4224d3a6bd47bc,
  0x5c86bb4cf73a8b5bec0449d3d28da6f51ae35d361a6d78093d7ab04305ea8e95b5f8a569c3c18d875d9ae3ed5f28d3d6989729e1e4555747d27a5c245ea1e698,
  0x8a9551d35c8aa6cb91ae
      ]) (by decide +kernel))
      (br 73
       (chk 9 4 2 2 5 19 (p512 [
  0xf285363e44e54654ae463abe9b08ad160253ea67cabc94a72f55bbdc15ebf2b4c918f134f4ae242d32fd0131ebe3148ac24b516a6385f91eb528cc784c759ea5,
  0xe6a629aada24a28fb8a9ea4563ab123aa31ea8fab7212528fc4c9e9f27aa1253d5f139515758a86b44cb14bc248abe5f7535babc7c89909996a6ef95257213ab,
  0x44d8eab90940d15afaad6b5a87cb1c4558ecf4e84a90a56a2a53b3d5216ab1485a63e429e06b733d7e9b09947dfa478bf25d7a15c9715b4f5fa47b242fe2a8fb,
  0xd2e1f8fe3bbf46499e84cf47ec7d6a11967be48b11d5498eb75c84a56ebb7ac4c3f51510247a25397d88cbf4bb215134a501475156385b11360ccefb29c81996,
  0x794d7c5c8a7046fb9e946acd4d6f0916353e6e5394f2fd9215c5aa9cafb1ea62c4bf1095a98e4869e648a35f9775f5bbd456867adc67a245d15f33df7095d833,
  0xcb3cbb54c5197f272aaab873af95749c5abe59e2ed274b9f41f2cf2eec69383fa9ae45d8bf8aa5254e7b4f558b1c846b28c8fa2a2ef3dace0c398baac4bf8a97,
  0x989731acf2f6022d5f240552ab1032429eaa4a312b80a3e8a9f7537e9015eadc54977398fb358fb23ab52ec3ee3ab9908ad285463e449ce7831155a9775f5f87,
  0x5ac0cbb1f23e4b54e94ebf23a649f65f9327ca544ea9e9ea3f210b56796246927a
       ]) (by decide +kernel))
       (br 91
        (chk 9 4 2 2 5 18 (p512 [
  0xae56679727ba3f5f1925a87db5d5b3dd719893d95d4dfa2d53f0a994a7f5f4e4bf7a8bb54ccf3ed3d8e94f23aa798d579aec555c0fb5f2b71a64bdca7cf65b13,
  0xc932dea7cce5ee3ec46cf48ea821825296a64b5d459e8fb3157f0123af91825cca42fe3a9ea63151034b91e4c4af51976f796d4cb6aae35d211779ea626bd342,
  0xaead359988609465ea3aa6a033d02d67aa4a8cc78790fa5bd47d8fb29298d2ebe5067f159c8bb304a318ef52ea5fc56520e651bd4b93eccb0a5d7d773122b290,
  0x94ec1177504c943e7a29d7e73958fb1566d314b917244a648199309192f50f5c6a8223e9ead4c11153c97e73959922d5412fca562d2c554f55d962b6a3a474f5,
  0x6bf1fb218ed7c2e28aaeccb7e9325e9151cc3d4e6ab04787a8ccbd191521e64bd54e7d89e92a5592efd4544767aaca961ac8f25e12b517668e96af15e254795d,
  0xca9e98d0429309819fa518a1a06b55d8bb56ac45e5f2989395888f26d4f51531176a37d931a0a6e4c65b638a9033f487d6c588a7a8e2aaddd451a864ae0233eb,
  0xf73e4e74314ea7853c3d378f9777ba52a309fc3d46b17aa0628d77504809ee3dca35eae4a19437b98b31969314b44ad8a96d2ca5a5a519ec2d52d2fcf7a1be49,
  0x6a5294223e80d6496cf66e4269640632a32862c56d6b86bbf6623e4b127b158482aed798a7e9083db5cad9bbf43e6632dace0ca59ee424bb518f70fa6595e558,
  0xc91ed0325c474fd81a868b2969b8a5a1a06cb12e9b1
        ]) (by decide +kernel))
        (br 103
         (chk 9 4 3 2 4 18 (p512 [
  0x6484c122a3ecc94593d55c0d1328e12a50afbecc9319562ee3a1fad7294bf4242fe12a10bf2952e455431d518a78baddcf92938da5a32fd2bf1d135a5cb6269b,
  0xb51d193475fa7daf85ead5833ecfe4b47ca5a8ea4e970f94b9323e52ab923a84b5d56314fd4752d232d751c4c51aee65b265885a98f1d2c4ea49c548b563c751,
  0x5ac65fa49c5dafc096b52848f372ee8e9157c8bd3e542970ba5e9394dc920ad2ee96b5176bf7c9cc558f650962d784a8c2d4c91edfa8ea5a49d2d4ad3fc187b4,
  0x4bb49ce67dae6c625c90cb456932fb1157e96a3edae84a068b1629e93d84b2eee2fd6325654a5a4dc5496abf8a977adae6bf1d0b15a9568c85663ab5aac4ccb4,
  0x67c96a4dd31afd0cb988f116977d8cb2acb19bc54bd116305f281cb57225abb4dc80ac4ab6bd8c9a93749c4dd3f90b5dfa63957324fb4b60616b373ec968752a,
  0x232494cb4a697afb0f7968276f28b29cab8aa535fa783e4b13698c256f92c5595de0e4e4f5770ea25ca71ed16fd6bd0c93aee3e4a6cf521398fb324ab27b0311,
  0x3ec29daf6b09732e0284864c05093dddc12cad2f572939016bac4458b129df21767b1d49aa5af9624e60b57bbe66
         ]) (by decide +kernel))
         (chk 8 4 3 2 4 15 (p512 [
  0x74544b9324da421f3154057e6595c80a86b18fd196bdac94590c7e6e4c49b1eb2930b5b2d29fa5301226ada0244da663be51512abd0737a9722758263afd4f5f,
  0x25154057a47d96698a5a8783131a5a871f146bb11d3d7065d8a5bd63e94b258e17ebd0775ebd52d089cc5355d8d31eac7649871f24baed7b1f25a5a98f15ab89,
  0x35892929c55ce6f92f57e27afd18e8f92efb1fb1927b2d8995c8797609b578f27b27ec7a3dae2fd4b1762c9fa6ba864e2eda7538fc5aa9e899ea253093f5924,
  0x96ad725c7ad5c84873184a96b9013d54ec99e88925d31094579363ebe4879f6bd2024d8d749cfa54901424fdac8d725ca79eb4c6b8fb43eb27cd0c3e95e4a593,
  0xc73d46b98f0f27a7ad3c9897663ad3570bad353158a27272621dcc708f8ab4d1332eaf9391f87915a7aaeadbe4848af2edae65aae6387a
         ]) (by decide +kernel))
        )
       )
      )
     )
     (br 154
      (chk 9 5 3 3 4 21 (p512 [
  0x56f9425e2899f61e2136fd3c54655e0e6e18e8497f3758c5496b1e6598e0bb399aefd0f9b0adb53ab85dd5e7f3319635de2a997649d573c4bb54eaa7dcf59f1d,
  0x267daa64fd5f5d9e215793aba6bcdcbb3c547092424dd46a984aa4293126a9ad4baadea37ec1c176c9af9f69fc4caa83db2afd96a127d8f955d099bb1c5f8992,
  0xcb6bf1513955e12899ea27e92c267ac95585be8737514b1157659574fd271f65da449b49945b1e0c27eb59b94f5f286b0a63531964d9ae5ea8c54cfb5fd242ad,
  0xcab5ad165a17631e9628e724e63e968bf515394b6522349d22684ca51f43ea6ab7a99af921243e7a9996f4e4f51a67dd4c969f6899835d5131365f94689a845f,
  0x4aaf631cc918a8910a37bd251f898f12271f1968fa27155c9132928fa72a3142bb938ad2ed36cf4f91f3f43992624d1f5d9634e5462fd72cf0bf49d9e5592754,
  0x5e89a7576226b52942fd823d93249c5729ec69d488fd304a1162a5a26bb31c9bb2d5a54d1f14bafc25459cc5556226bb21257d6c8f94eaba6e5fc5451957ad8a,
  0x9a4aaec50f114aa144c87d244e982af62ca458936a9a4a6289328d53938c90ea62946b521ec14e6271f16a5894a2851f2bd3a57cafafccb33c58a26b53a8b51,
  0x9e2935d8bf2c597155c8a6a27492e51f1ee25df63ee12ad1099ba3e89bf4649fa89a3f2507ba7ebf48cc53615a3c527490a384a62cb0738495f2ed5e49c4e95b,
  0xa48b1ab6ae272a322a2bebba4a3e25df6918994b18256a453908548aee4e122b52fd33253252962b52b9bc55962fcc94cc9347cf116256b2c3c5263ed1f1f656,
  0x45462a2a7b8c935e87310a348a2b270f12fd3a2fca314251aecc12c57a4fcc1568234c9ab97a7dbc58a3255763c240fa4bbb9371375197763
      ]) (by decide +kernel))
      (br 142
       (br 79
        (chk 8 4 2 2 4 14 (p512 [
  0xfa7a7dc54938e67d86b32cbf9e8739090749c4b8ce7351c24275152d5767d8bb274c52d6429e89d2f45ec54c551a443f62b131769b4985ea8c4b4bd51bc54acf,
  0x2cbd1373eebf330fd9b9f62f667091fa9ea02f1258fb4b45d9e27e8fb2032d39d4c58d0c2fd7aab8ab92ecb2f5fb3344d922f49097e9b95f54c4ae3666fd2a6a,
  0x631cc8aaae9b842576bd4b666a30fb89ac6809375193717757999012729bc54afaaa87a6f335e9154049ba1f334cdad6ef91fa4ccad658bb3c5422a66bbf65a3,
  0x9767b42465a5c2d60287d6d315bcccab9f68988943c80a12496af4d1a6a2a9531a9cf45897e2c6028994634c9b97e53df62a2ec991150dc7dccd764cc8b89996,
  0x425372fc4a97e89d4cb713a5a8ab54a6e93869d7d2e28aad89741d3755d7e421a7573d4b5212b12af214a841dfb535fc044b97e2c5aeaba622bc54
        ]) (by decide +kernel))
        (br 103
         (br 77
          (chk 7 3 1 1 4 16 (p512 [
  0xf2ad09788f12f66e2435f5b94e930977dabf1308aadde2528bd5145b94b010fd9bbe65a1bca5658f1274ad44d42a312d2dca5519014a92d8985ba2aab44d26c7,
  0x7bc43baec5d8f21965bbc4bb5f896c05154a89ea5c2846e1223cadc714b9ae406aeafaecc75325a648bd54d5f284a9a4a8aa12cb788bd0bf55ea6fd455773306,
  0x648eeab2623ee6ea
          ]) (by decide +kernel))
          (br 137
           (chk 5 3 1 1 3 9 0x2be314b5a4a632d4fd15098d858396ccc2ed7757df6f9 (by decide +kernel))
           (br 82
            (chk 7 3 2 2 4 11 (p512 [
  0xb2dc494fb2dd96b55f8fb32c4f2c4bf9bc242792e485161cd1e4984f1fc9717e932428b4cbc44865a588ab639252dc2d48f37848bf1035b97f0126f092f5e2a3,
  0x592c48b0595595f45c847dcf437a4c57e5693a4a96ad429a4c95aab22e4258b1c2b642588ad196b1af8b14842c666a2d7df60fea
            ]) (by decide +kernel))
            (br 72
             (chk 8 4 3 2 4 18 (p512 [
  0xd40c516eac198390c065a1a47ea025d53d8a926bd1948d13d9394e9d267257885b86e9fd7c5ba9265a2aab0f9aca42972b68090190b1c5b93a2553d5ebc66ea3,
  0x7f37306a9a2b550bf5a93a47bc45f91e6295aa914f4ba4ebb848ac9595f9f6b52b4bbcde033d346b0a422ed83808fd7c88d3e61217f152c2379272dd564ba66f,
  0x4feab5962455a06750751970141e8632cb75dd275b1093c4fbafccd6a29cb731c206b75a93a63a4d8a284c54a4a292a5a9a462a655b2115323ca7b06bd81aee1,
  0x8a98303aad48d4b9164eb2c7b3ec2a5faab127658eebb398bd16e124b74b94eb5314789095aa752624d831e20dc244baec4bbee66bf0ea56d3a2f2a92ec754a8,
  0x32cbd18cdefd4a45ea8a9fa6f010873315957e8a9f92794983
             ]) (by decide +kernel))
             (chk 9 4 2 2 6 16 (p512 [
  0xbad49d788b9877375b907494f960c1a56a5ebc4a497a24cbd5a959495e3370f1aa9779badce63f5372072d40496a069f937c192c50d03969423c4fda9addaea3,
  0xc75697ab74aae49997a8188b2f60216e80aed6255c80864bf503969434314281e0d339085b9f7032f67ad730624ca4bf45664e54a0e2852eb59b845a0208e939,
  0x2b612809091e28f2b56b552ee78cde7a126acab4bd17e7d9014cc2ab3196a065facbf44deb24e846bf446a3d6a5e93d8abc409799d65fa8a992f92424698e4b8,
  0x29d6a8a899bf41f223bc62a5aa4cc94e8a7274755e87d992bb5882fa74b71963893a8386732d072fad4750ea7e85f5a92916301a2ab64255d2723c23e125bc54,
  0x49d2fd273d27e9493753d63acaea32d5799855cdd3f49d07c19572af5360c2f5e27d9acbf9e8a4997374fc9ec0c65a663ed2681ad45baee4273152234a91d507,
  0x524a7adc958b52b53965942c93073724e81a664dd332074fafafc2de9ec189693aee0f2b52b
             ]) (by decide +kernel))
            )
           )
          )
         )
         (br 91
          (chk 9 4 2 2 4 14 (p512 [
  0x5c7d901aaa62bd21e78ca59a2ae635893149547530bd879e2ab95f17af143d7694dacab8a18fabd14757afc4c7e8fb29546b58fb43d434b59a55d6b89a6666f9,
  0xa9c3c879e32d6698b5ac9b262f15fca5465dd3157d2b143535e21e2713d523291429c9e3158987daec23576732c64d95eada5250cfb315375ea8c31a1eab8af5,
  0x40512bf2ace617eab25278a03733ec808cd5f9592fcfd969157886717e972bdf753498934e53119a96c045ad5366aea9f97758d6b54e73150e64d95e7d94a7a8,
  0xd567e53c9096a9fa670113f49a6709b5cf4ad91529c459964b0dd9a1766592c375891525a958979498acd5649499296c06a621eb1aec9b4543590f1c4f15dd4c,
  0xa98bc4c794c4c5d909176af58c9b498bb398a95f85aa4af189901424ab996b1152bfa9858cafaca42bbb5ccc809f62d52584887bc6b6988d74c5131565dc3c84,
  0x756c2b6ab49cfc44a7e81dae4253441e1278d6462ad7214a87aaa56b24d7f012be31e12808c52a5620af56c264227e90a55e217af15fca42edfa57c50dea56a4,
  0x1265897efd06baf9f65364a9b92b1730
          ]) (by decide +kernel))
          (chk 8 4 2 1 5 14 (p512 [
  0xd98f15898d340432d5e3f5724d93260cb9a1943326a6b10f55aca518f15baab2a32dea28cb41e5228cfd2962a80afc29de23d4af564c95d945699155ac4ebef9,
  0xf70120281a64cb41d7e3d4789a656ca6275f1313eeb24b483a1e43d7e5153958dd6522aa69a7f75564fb80831d4a3c92a58afb4329f398a8fb17663a73290a75,
  0xf52961f3d18e6998a404cb1a8c77d9722d4f55244b98f3749457a073f13a7aca43eb156234c6392e569034b4922ed17012022b58e579762b5e3291014bb2e420,
  0xf13d45e9eb010b6c5272928ad5750949602495fa3f5ea4953f4acf51eb29baac4539fa83853a4f0141cdebf21e15af194c4c92a8a9f93964d25848f58995b524,
  0xfb43c
          ]) (by decide +kernel))
         )
        )
       )
       (br 124
        (br 79
         (chk 8 5 2 2 4 16 (p512 [
  0x9996fd31a8fade80c9451899dc62653d135c889e055717aab97ea3a2c5499a3e126fd4e5255d844b35194e462a0325519451135a9e2a326eb98a9377ddad6f41,
  0xe4f14b57647d368089ca8c9b44e2a2b6a326d1399913296adcc478ce53315eb9a6737b5996cd24a80a8a5698a7eab626eb944e2a4043999651cb51325a2ed2b9,
  0x89a8a95beed6b711530686454fd8491f286264d92d12e538bb56cdf15212898a1a269729d7650d971f18301afaac15e6ec3aae1cc9b53b4c4b5398f895aab314,
  0x53a6c958a19ea73263135d9137d996286f72871522aa5a327db1b1f0b18fcdcb9ce5461767d98ccb1cc7ea26a3998bb0aeadcc48ace4b9cdc2c57651a6f33146,
  0x2e478a8b331768cc7c7b85d996935c9572973749d3984c54ac97f2511f7ea2a405155f9ef2d07eaedee
         ]) (by decide +kernel))
         (br 73
          (chk 9 5 2 2 4 16 (p512 [
  0x4aacbb4a45f86697f4f96d4dea22a94a3278a3eab28c3de6294a4a8f8ab2fe2a324bb253794e4f7788ad2aebbcacc98cd4c9992b8aa4acf16b47d778abee26b7,
  0xb2589028faed364254f4e49bd149fa6f192024de2a45673410fb2ae2b292522acc9a2c9422b4f7d946559772ec4fe3e99d652928d2a25cfb588bb7bd4d5e4048,
  0x5f9457dad6cd2acc70972fd9aa35c88940499455295647da5228d7a4cd4c518a2c059a16b519e2bd8a9157eae4a997f094888abec6684559afb33a7e63d4ccf2,
  0x9f7134db3cb19f64545dd14be3ee9e58d1f3eca49328f97c4e6e74fa0915948fd1ec9c96cbf22a33a8afba98bb2fcb1a9f6b0fa6687d7dd4ca98fa66ca6122b4,
  0x48a99294afe123f5151e28cbdc5d925214a1c55464b48aa8def274242ecb942493afe2a2fe4b29488bd266959771518f250b95dbee2611e98bdca731c5d98e92,
  0x944e3e12f27514c78abf44064ea29fa55d27203915f941accb44e9195566224ef72fc2b5ef7710150dee274b55fd4e5a948bb4b4f10f749d45a9afe2a2ed371f,
  0x1090c75794ac52b444de2a0c7c8fc0424ea36997ef51432b5462b94e2c4af4b8a332cb1638c7272a32b627152623c4a1a7f5
          ]) (by decide +kernel))
          (br 160
           (chk 8 3 2 2 5 13 (p512 [
  0x649e0215a60a73138f9fa52c2458d5d93f2de731358c55e96245391f6264dd734516b5d8bfb191f29603278a85fa8b4f4c45d9faa28bb4057e4c696acd4e5aab,
  0xcea64e5371f65aabc99b2c2eef2a9cb6c631a9498da9a86bb3025ece626244669aca744d72404bb0fa5f972bd0bbc0aae80abcabb2e8b1515e29cbb4e49150e2,
  0x7641d295185da8a7da241f7455b56366c06a72d176ab8fa4ac92a5aaf25a9107357b2c8b26c98a8dee19651a26b0889d2557b589ba9cc51999bf41f72d4a45d9,
  0x10155d311394ce0298aae632f4628cb2be0228ccb5fca417f29a284495ebb2945e94a56a6e2680c94398633597e18e1e838cd2bc87a967b9cd
           ]) (by decide +kernel))
           (br 85
            (chk 9 3 2 2 4 15 (p512 [
  0x955531a58d3172ac99e8095a57a8c6495f49cad8aa0e2a6f580d2c8097a31d272de2abfa6915274f11ea202f5294a2adcaad2ea667a8c808bb8a99e5eafe532d,
  0x946991f89a629b16e529012fd7a3151f4eabe4a44ca314689a04a5202404bbaaafcb77aca48f85297b013f4cf23f595194533d3150d7e14749255398a8a53d55,
  0x989371914664864c25152b56b258fd346293a4ad43899719394a122b734caaaed7a2ecb722651a455e2bcbd9c8b733d9628cbf14298a3f1312a5f9cc44d7e80a,
  0x1ea3d467cde961497dd3e27398a8afbd45eaecc716eaf07d7a8b757b049d809012727da4e9b94b226fb2ec8498e89976b54097544d6f1516e518bb7ea273119e,
  0x95d4048ae348cbf68b271131555eabb017a8bd31ca72dc84ab62b39196629ea32c899f5432fc3057e7a99e812dc5c97e50e4a50d6b93aec2de12898bb5e996ad,
  0xd8a9157ed148ad0c289132bc5fd5e7e556863243c6274352cf58f94380c949f9ea122aad2d3f44c28c94f58fcc4294fd8aa860f146569b9cfd43928f54655b98,
  0x16e1f6268097e29d63150a59f49
            ]) (by decide +kernel))
            (br 91
             (chk 9 3 2 2 7 16 (p512 [
  0x8abc7da8a8ca26a114f3ecf1a9b2c55522bf8a8af226ad295312271910151afe4a405ea334455ea7ba8ccb19a51ccc5559a534bd2968a52cbf7ad4c5eb3e5b29,
  0xcd5d88ab355961d963de633304b8d7011363d91e8966a62fb96d4c2d9134cca38c85b101a68b658c652e29a493057e2ec5295a78d24389362d8bb4e546bd1f67,
  0x5fc041eea48972bc059a9895e20257932cd52ce6bb1323dca29ee6f8789b515faa30b55197e3dc4b8e6bb28d9a53ca518ca33d5731528a14d2f602c8a9eaca2a,
  0x9463c4a3a1c7d012bf3322651a569ca66af9295732c512f4afa3244caead847d3763255554887bb2cbb95bf44d98e5197699c9428e3ef598867a6caf09b25d9a,
  0xd76177157d8a2a2443caf5663245612bb398cf2b2bb899791f6334fbbac548499a7da028ad166632c50d137dc5428c9980a9664bd67226cf15d45d937133d489,
  0x8c943dd9651bf6be3c43357680a8ed7331313ed9e29699c94fd3ed92564cf23250a629b9589b15e47d37153ed5a0fba79eb6b9cc4c578af479190bd8ca134550,
  0xea730c980b2e864547a9398aa627e8f184aed4640451a73157dd7c8a91f4548fa7e9b3d57624a8acdd3980dac28e125c9f612d668fb58c553122a96d14399469,
  0x55e125cd8c65d0c7e8a384972456878323e808af25896b34f74c5761e2cd212989eeb49
             ]) (by decide +kernel))
             (chk 8 4 2 1 5 13 (p512 [
  0x1e2aa114d8a9fb1f89a6c52546a2a2a80a52324972fc274ad64d0c569f65dccc3991e214ad0634cd2e3dd1eb545577534a5722a648bf4998bfa9ae5154a5372d,
  0x129151d4c8c98a56949093d0cbf48972bb2725691349c8148a8ccb8aca4999338a837c545fa9cc71473784846448d4d76fd988fd3ec9297e8c9f74915a2d6f73,
  0x9bce613151e25fc944c63e428268d2818a856a151f1925f9258cc9d1348893a1477226911ce1253cb12b515495961f539176f127313131516324e5e22ecbf89a,
  0x8997f4b3c6628caec9c85ad76815cafa2ec5ddad7d1f66394e
             ]) (by decide +kernel))
            )
           )
          )
         )
        )
        (chk 7 5 2 2 4 12 (p512 [
  0xfc245ec9c51b5de31517e8c9e21ae8d13a549824585fbc52617aaabc5470962cf4529729394f2965fc9d8aaf94f40d15146818a15ea2a294c9af515bbc9de32d,
  0x5d98e31562304bd5fc251917e84926272baa34bf51bc457d42c4aee528b753d4b58a7e5f8bb8f74dcacbb2965
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_0 : ClosedState 218 (0x2000000000000002000008002800100000000000000000000000000, 0x22008007ff400000000000000000000000000) :=
  (br 83
   (chk 8 4 2 2 4 17 (p512 [
  0x7459312a4c118222d4a64cd461469ab612ae8f9a2cf58a2c4a51397ca135b2dd318eca47a92111a305324fae4649ea5cc25763d44e5215cac499295433f58e7b,
  0x3e5a90c9745a3c7c8e24789d4c8430b141ccd5b2ec96262b14cc97459433e48b85b1c3e53169982304c92dd761d8c131e164c4c147d3651cb71821dab24390c9,
  0x161fa8eaeede5753549cb78fae43e63a90858b1462a2c5e9824faee4e51cb72f26094b5b8fd144149524f430795c93a971f293a964260a894c5764c61649c5b9,
  0x11f4f847d433252a5fbe4e6bb21c3b26c8e8829fb979893da18f92c44c63b0b24f332aa2dc864ba2f
   ]) (by decide +kernel))
   (br 79
    (chk 7 5 3 3 5 13 (p512 [
  0xf97e85997374ea044643990f1f10645b150b9ba3c5b8e6458cb8f897588b4c851d1f53142d764751f99ae45bd7b52d76204a532d622d74518230576b999a3f27,
  0x2c4b53169916c51971f4ecdc69866b166e4392e314975b8fb4ccbb5f9cc1cc8b2fccb858fd4b58a21e3e18a4dccd8ea333d4ccadc7e8a2f69acf50b11d4667a8,
  0x12eb7cf50b0b722c7f32e161847b25cb721e3e32c65c
    ]) (by decide +kernel))
    (br 67
     (chk 7 3 2 2 5 12 (p512 [
  0x198aaacfd6e0eefb69a2c2c47ac2d191ea7ea2c4ca5d8e1fc3fa94639eab15f9ec3f5a65a96e16f29668f919a325fa7ab4d3a25e3e206c9cdc429825aade169b,
  0x1562bf182568372665b4c9f62fd4a1525b4e84f16e8c97f3314252dbc2db4d6209bb3652849eab785a0c6289d216999dd4a4cd9225d315884695a5896a4325c2,
  0x5b18a4686396cfb4c82dc
     ]) (by decide +kernel))
     (br 82
      (chk 7 3 2 1 5 14 (p512 [
  0x6c509b5b93a49da63f92f1f0b52a56e6598e26da634cca2dc2d56e8b16e45a5eae424cb34c5a9a6811968f19669a750640cd30c7afc7481bd425d8e69b34f6b1,
  0x4c751944463863c259b330f61cd064d83050663cfc7b26d1619a7b4e8b723c5aa6c5aa2c66845adcbf829eaa9449373fc2c2fc7f34d0620482a26c7274a934d1,
  0xf923c8
      ]) (by decide +kernel))
      (br 61
       (chk 8 4 2 1 4 14 (p512 [
  0x4a628f23e9765cdc5693a0e6bb42c894c882d1d5f263195885692b0525afd24264bd51651c43418cd414466be2bccd2ec712e0ff3731e1669c4858ef52f562bf,
  0x6465a6c51576b1479dc6496f5948120b294b8973f83faf4a92b69fac68a1767712920576970bb3bac5960b14d9dda75711e02ec78ae9d3b858a3ed312a2759a5,
  0xd31bc9928abb1452e5295da064d9a606ebb27a3c17294a75a6414f540c94ac5760ad5dd15292
       ]) (by decide +kernel))
       (br 71
        (chk 8 4 3 2 5 17 (p512 [
  0x297618ebb9693acd4c8cb18e218cbb19e44c6828b252939765b9294758f0958a2420d5b63905336522dca996863d6c5499b29a48c74a5f62e5450f994d1e3f3f,
  0x3258be4d325a849fa4a692aecc58e4a5090575d98e4f2ea9ea9294cc68f5b1365b96a51e962ec4bc9d371094d952b76691f10b5ba6c5a99aa134c45aa60a34c6,
  0x2c31d765e9525152931df2c518e51c8b04b4651f4a68ebb2be8cb1df207ec718e31ccb7cd1e62464829fa66cc56eb112e2c4335f24bb2c4db4e6e5d85b8debb1,
  0x3d20b290793786695c7531d325ebe4638bd649337acc44646f26df208d27a6f7c8e6bb32e4e9b83f2559252c7ca3a31b35329d26e4260a5e84c95c7720ac77cc,
  0x24f
        ]) (by decide +kernel))
        (chk 9 4 2 2 4 17 (p512 [
  0x5266a290594cfd622749918256adcc71ea5bac431cc19396f4b1313056e2ed8f9f13210d3f5b8ff136297d15a213293d67eb71fc5c9ea425f6564b1a1b1e168b,
  0x26522b45ca52c91c502265312273f1213260b2916f336387ecb49ea65294cd3a3f43e9362676b4463a57e0af928e9e8fd2a52182cc490a3a9896a13e664c68ef,
  0xb05767da65bac5363e454adc948be7c9126393a992127a95252df23e46d2de7e44ac57e19a54a6463a7e4e8bf9e8ac902cd94ac52e831574cc775c96e243053,
  0xabaab8a11dcb74c5970b1192b8cb34e625b8bf2dd1219ab74bac43b92e3785bd8c9d34f3f1f9ba6c909fa27e73849ea1dcc718e9bcc499cff3e2c62613f5b8ef,
  0x53e5767d87f324b78f8893e5634517e4c9625bdbc588f91a6b166ca68e2325cade173554c67a4c51394aec98a7e41511949292e512b11555b8ef0bab88c8b796,
  0xd3f4f916a3265215e4e6381714d6ebb1768f9329d65a5c4492e8f9099496a609764fd692c437ae46686f82a23291428f92940e624b9cf4e262609dcb715b4fd5,
  0x19a829dc993247cc9c1f562488b154d141f6de15d722d5025b83d44badb1e66226c755cb90de5ba1258b3482a131d9491d0c9949bc9e8a6a195e4e317278f8c
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_1 : ClosedState 218 (0x2000000000000002000008000800100000000000000000000000000, 0x22008027ff400000000000000000000000000) :=
  (br 101
   (chk 9 4 2 2 6 17 (p512 [
  0xe9214ad1211e5554a7320cc1bed8eaf0b01c5628289d8b9934725d274f9174743262e8ea243c6c6adcc56e23b473dc4c63a93a7c85adc525554f96e98c5e7333,
  0xea1569bad4bb989827ca0e22324bd25a8e99a5ecc463956f91297c8bb304f9a1a0e7226e8492b335177c8cd4dc406d37d2b54a11ea52dcaf8e9ccc112b474ea4,
  0x3faf45a8b55b97a8f988ad20ab5334c77c87b3345b9d4f71ee5aa3c82a02af1569d52917121a39eef120a2765b6f1095565a8ecdd0627a7ba424f5213dec6731,
  0x25a7b8a39ef6fab8f79ccc5a61627c897304f91f30114a7cac67a3e5ef4521225d212bdee4e976b94de871715657992193054797a142b7312549324e98eab0f6,
  0x233656f910569a027a94750d9aa51723f632476424857d9ecc56211d2741457977438fa7c9b9011bcab4143791d4ac7dcf5025c89f4466e55a02f913dab9eea5,
  0xdec73188812d122ece7432228291fb1a5b318eadc11d4868e93cf68a5be862fccd4652b08b2ee870517252a6a95c445f88334cab82c9e02222d3172a2a7a3f63,
  0x9cc7a1c7c9592d2e4f12ae867e8fd47c528a0c85370b990c7ce743ad91f2c458d5c624b190a5655d0e623dd291457ba5280a94a08a520a7a9ce875b2829591f3,
  0x18c3f8ae63cc469a8e0fad320cee93cf40bcee4b93520aa096327889f30111e4c4a92bd624eca4414f98898e1bda60e7374
   ]) (by decide +kernel))
   (br 161
    (chk 9 5 2 2 5 18 (p512 [
  0xa72d5d8416429ba56b745c2d824ad591569bc14f10ab8297a78a5ac1444789572af134b60a5be233d20a5bd65968bb89d1e625757f4f4b2b36abd1cfd4463b03,
  0xab142ad7cc744754e3f9621ea8e95b3d51ca3aaec95dc15171328288848602789474f60ab720b115293d3f49694e93927b7965a3c144b5215b98e29cd716f212,
  0x5b8ad78c74fd7da2c56c7b12ead6b8f9638f53f5312120a71f568b4a8b5f4f982f927a6b8aecf51f5b9314d51f6091d4c68e3e55b055d9f62ec7e95a7d9e2988,
  0x3c44c56a3b94e731827895e8312160906bf2b6d72b2c716e3c5ea8e87cbd4ad3992b0c74b6233116e6bb04cfa231d21aee163e49aa167ca4e42e5ac519231df2,
  0xa2e7c8c7b7a8e5bc6351c5e3fa16314bf398f742d1716e85b5cc73e423a96e7cb7bdd6e6396c7341beca2aae5f4ad325119e9ee4154531d6e152369135b272c1,
  0xdeb72e662bb18a538a70f28f2426f10982a42835db0445d823b85a9771d47c2d6c7215bbc4304bb35d06adabc3c47b608775d87b444b741afc53ab2c755c2c4b,
  0x117a4f93d3dce6419112c55a0bdc99f25c9e32b47d211ae5bcb44b56e4ade24ea0d822e44eb0490a3ab716ec79880f2534494e4253798adc35ea6b7a3e8b9472,
  0x39bca9e4165a2dc84aad02cf8a09e25ae027bc1482c46d2c1162404a2cf4de304a98b9aba4f3d47c4eb5c939ae80cb5562e6afd253ef915fbe8f17ba92b298f3,
  0x60d9f3f47ac445b9fa78cf4f71
    ]) (by decide +kernel))
    (br 171
     (chk 9 4 2 2 5 18 (p512 [
  0x68a3e42ed5662c44fd17b01bf94da65bc5c7ca7e9c87b919c7b056f14b2f4b14e576f94fd0627eab3c4a99cec65653732a8291948501b4cf4f54448ece6070b,
  0x1dfa4a494be5479c84e956f905f565f24baec54d56315f2c114aad4f890d6d3125ab6a624a454aecc51772d60c156f132224e6f2bf8c55d67a324a52d21ee9eb,
  0x8e2356f2a4fd32482c45763057e08fbe91b2928f213f498a8e18254ca498d1e0a8098a2d4a93154b1113d4a4bf98c756f0307e2d5f2a383f256989317ccf498d,
  0x862bf47b2b490935298c523d4e6baed279e890d6e8e20a58977114e4f99485c172bb29d27828f94152120a909633d888a3c753d4b5fb8355b4cb70a71de0a64a,
  0x64dc9d5eafc7e87e62ac62213547b0495bf60a13d82942c1a9884cf521262fd4e63a3f41fac4ad304ac982829faa720a8e9f32927a98a5229d2782d1c1be0a58,
  0x973e44b9af3d1829f2aa9b9375bd194b51e464f64f496cdd315bca3c65fa46452a627cbdd210f
     ]) (by decide +kernel))
     (br 156
      (chk 8 4 2 1 4 15 (p512 [
  0xc56f3f07b378bb4fbe6262749fc2d9a4fcf5908f119afd446631d13542d7a64953998a4cccd31f355b58f92de3989f99aecfb5cd1e1f899aec96b056e4766317,
  0x468af913e7b99a4a47ca56f740d0b21694b357a2567d9763d6b27bd4d03159a9a07115b869d3d311a75940d9289cb44491f7ca323f43d56e4fa24f10f52c4c53,
  0x2b698aec7d563c4ab34d3e34cab2fe2ecd347b146b9facd226699e29f9a91f52c6ba4e49ea63d98ec17a92b22644d5649cab21cbd12b4f9568f1eda663b04a4c,
  0x1823f4f7438fd5888fbdd214c592d31fa1ef356987bbf5925b92b7ad4ca5c0c8c8573dcd760ad2183531930347deb0b1
      ]) (by decide +kernel))
      (br 136
       (chk 9 4 2 2 5 22 (p512 [
  0x60992f57e7ba4264521404f73d89d4c47ed3b5829d3726e879e9094c4a9cdcaeab71f7b84d9ea5eb04c9116a54c60ad3478af30448496bdd3141bec39aed6e9f,
  0x28592d5168f3f476062fc96bdd1f56c4b4f5609ee56c9b39c2c958e64baecbf9f653c0c439ee3dd0681cfea6b704ecb43ecf75897e7728e4721c82c85a695a1,
  0x425798e1e4f74d8c713760c2c5a98e4c5eea38c12be1763418bb1ae404c529d6a5c94742d214a496c0512c127a5d98a5bd474a60b310435894e31602a51624b6,
  0x27a5d8c52ee0b032068316afb47aac9688f3258eb18b4b04f905db5d1ebfd4c47957634193d81c2c2036f58da64d55b7d8fb0b1aaa027b9f2d3b59532ed1f172,
  0xe35c7713780a1ca6162895ec571533735ed6486fe4a51f63b4c8326e638c7958bb41c0cf60c73dd4d030fe3f7d8a3a027ca6e539478283e67a829844f2a50ed3,
  0x3a0d1efb20a1019bb4c82b1c94a036b3d8809ae53af51f032629088751e0a10747406061a751e0a64a3a7c8d74843bc1493a1efed3298c705edec8958a428290,
  0xfafe4588326c9d4a58e2949d284c7579ec29caf41592404f73d85ea52f70c3012a5368f192bf97fa0aa67c8d312957a8e6b97ebd3d8c51f87b8bd3f6ba54b4c6,
  0x80c9c7e982528c9a086d2944da8257b247f6b0a53d53a5c90a548bd3d505b58b15
       ]) (by decide +kernel))
       (chk 8 4 2 1 4 15 (p512 [
  0xeed394626bb7c8bb34c2768e9b9621c5270952d5dbe63a9f2e27cadacfa9e1e264adcf91f24b96e4da7c7cac66654c97305f651d554dca0959515f37f0fda717,
  0x26449e284c168e57d5b58d3725a99aea8289b293039fb256f1d16e19ad32ed8214ed32ee6251cf74dc4dc77589ee969ec4da1296a3c95a5a0a296d1c9ec9e661,
  0xc43dc8f2bcc50f73da26958f7314a747b248cac5a623ed749c52e2669dac53a6e34f138f9ec29cc569a3d56f9113b591e44c899ed6b23cfb8f93f2c44c5a65da,
  0x142c529eb67b97a4f5592d37596a4f411a623429e269b2ed6e52cbb34c506df3d1774717669b15573113d49ed24f527a091f44c89a7aaaae537132ab2068f98a,
  0x16a5794ed340c96a7a23f3dc48a2aed034b51ab7155293358f98a18a53cad1f9e81a68fadb154796aac
       ]) (by decide +kernel))
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_2 : ClosedState 218 (0x2000000000000002008000000800100000000000000000000000000, 0x22080207ff400000000000000000000000000) :=
  (br 121
   (br 155
    (chk 8 3 2 1 4 14 (p512 [
  0x134d9658c39b2d9f1f20a7ea9606ca6916b2d9c222c125c5b10e036f698931628ea228b2564751649982548bd244c14ae7b09678d38f86699f3d0fe69c7d969f,
  0x5dfacf242c719a588b97c98222c8332458a0e4d52db4a4c2c6122c5f2839827f638b3ab3093059f29232424a699e7fa32b14167a33431cb17ada4c133e52cb0c,
  0x10911610ede60c0424d5902b4b63991d273d5a87ca1c2c6129688ed956f5496560a
    ]) (by decide +kernel))
    (br 150
     (chk 8 3 2 2 4 14 (p512 [
  0xa698414d394a8ec762a943f6c2a29454bd095bc3e52652b3484a2234ccda2d2e029f2524a596585295d8b28bd4ead5292ed9e1aec134cbb0fd7cacb454a6333d,
  0xd07256ca94865d9280a537358c8cd5e5e595456652931e96cf1435d86e15a6692f4ec06c2233653368abd13a6092f67867cbd2980897b3e0641c49c054735d9,
  0x6d13ab7a8a82c0497a0b291ea84b1463907628cd324c73155a1f29ac751146576992f21f3094
     ]) (by decide +kernel))
     (br 165
      (chk 8 3 2 2 5 14 (p512 [
  0xf3d145494b5243053e576335093fc3ea5da620ebb539616b834ec27fc2492c842968b1935e66173091655cc659e29c3e5695d99e90d15610bb33e337365e7a9f,
  0x9e809767fc26921cc97aee0ea7096305196794d18b292936119e0e6fda2a531929249633215d85a94d58c2447b2f19658bb585291017e9a694c6480af26bc854,
  0x59514a2b33254e8fd212cba4b47a68a3bf44894b452e57b190cf9aa0aa284eb4cd72ecfd20ac75164a1faa0a9aff49482a9a5ea4a33ee7454a63240480c44585,
  0x525fe65a533507723cc6972fd80a8f112b288c844be121bc3e50733e1288a3d761a71141d8e2952141e8b2518d69a120c94b89784ae45259eff183457e8cf305,
  0xa48cf
      ]) (by decide +kernel))
      (br 140
       (chk 8 3 2 2 4 17 (p512 [
  0xc97b0182b0460a121f29792e6593ed335e7a2c51fa694d2a4d333ac71f34518e69a764a40d0112e998639bd735c9a64053b098e89d20aa29a697ad453b057aa5,
  0x4a8e8b94747faee7b0967a8e1162d5a6b935df34d19e2d48ec053384a0b072223fc831bd414f8914bd7a1ff552546f4c84cb4cc72f49e848d157a4f532bb4a44,
  0x1bd1d46907992abab09a8fa221e48749996971628ec259e25e589476396afd7c8699726bbe484976cf5ea745d44b7e8fd4147ebfe7a25c832aeb7ad775292aaa,
  0xfd16a2e56331cd77ebe4588ba549964a8524b9b2a66a29453fd6f4f4f263bf6ea4f49ee846395ab992eb127b1d84b3ca29fa2e5f24f4b967af4aca2231c6f5cc,
  0x42555514699769f2649e8b184aea
       ]) (by decide +kernel))
       (chk 9 5 3 3 5 17 (p512 [
  0x11219e834d3f058fa2297a691f7c9292528b11e3b92947ee647cbd07e97c14ff66a06bb3f4d731e7e266b58382a63e5383fd2e69c7d3f0541cbd09f82c458341,
  0x92d32ba9fa0e9a9eac92d2264c72eccd82b06521fabb5148285c96210d4aa72aa976989765a4369212cf0d32f61280a42c19edcc4ae0a7e9458889ea0c8fb4d1,
  0x3f5149fb4cd713f3fd764f94e6bd563e257355144d6c2638b0c96ca5891fa2c1488965608c2c167f55a384051f7eac4954bd9e2ce8e8b637907659aecd31c8fa,
  0x8cbb7ac2aa8ff628b7bd44b8968332ece9598956653691af219eb4c49921495762e52510962da5a63d4a53348490966bfc9aa3ab92f345aa82dd549d6b959615,
  0xe494f544543699095528acdaab018e8c152652175b0af36329a9fd9d2929a9fe6c278ff1eab5b19054fd4db3d563e252ac9fe3072309514564ff4a61280d5480,
  0x252b4388fa2284ae53e4a51d80a5d970533625f4d56501b48b49ff33aa8bb29ac72e466d1d019a8c19c8b1125a6a8b051355160a416b30188895c05331014cda,
  0x283a432f1fa4a61290a3a4fc94d55694c9bc9a92688901445097f9093049940a7d2e4952b639290f24987ecbd16a708b4ba7dae24c9ea0239e6cc1025aee5e2,
  0xa931c5aa548482ed9f099ea343d58e4ba7a628cf11f6798e977eac52f04496af917ab7a0205d26ff27aaaa
       ]) (by decide +kernel))
      )
     )
    )
   )
   (br 101
    (br 143
     (chk 8 3 2 2 4 15 (p512 [
  0xbc951952c8e93e5891d2c533ad983050919ba964fa32bd24257a66476b6c9848bd2ac5e956c180a942b84ac751123b194b91149533a585324a8ca228e9ce6ecf,
  0x3a6e4156b55b0443961ad85ca1c9f34e224d44091f05474828874fd6d9250c4393e21d925355a5c2d46d4cd264492e558895781fac5ee06e4f92ed33deb66089,
  0x3dcab0b12ae0a5c6134b10b410e65c4c9a99a7371ee558c93fc9115e9f9bd6c34d3e4
     ]) (by decide +kernel))
     (br 148
      (chk 7 4 2 2 3 13 (p512 [
  0x54754ab1052a0c934d53384a324242ed7e9d3c5ea212f18eb3c54878a1d2ea38d331c97ada0e34d8233c82cf52d7a89125a9d2c4245a6a1dad7a34c5733e3aab,
  0xf5ea2948941e3ac912f4993d4149ecbdfe3049ba870934e220a182b352d3c63221278c15078eaf4285a69b8871169354d33838a14044855b41d9aaea7b0527af,
  0x2b5014646998e80c1469bd42e5091a687979fe4
      ]) (by decide +kernel))
      (br 103
       (chk 7 4 2 1 5 14 (p512 [
  0xbd4e2f2d0b52553d92a422f632f10888d258afd6a7e858d4cfd8c96327a5f97b093f4849fb197890720e59d2184d6d3d9b8a916a5c4f14dd735fc24953f65b1d,
  0xb2a71916243a0e888b10e6a908354e2e83a22b5a59534cd11122498b1a9a668f8cbf451506a992f88bdc9e93d525197ea427a85327e23372124265e27d2f2127,
  0x4049ec5d111334f5117aa4b4
       ]) (by decide +kernel))
       (chk 9 4 2 2 5 17 (p512 [
  0x2905445434110953507498c62c69334e2213a9718d772f5e8fd4e47ea7254c445fc849cc2457a2f5b0b39429388c1c8885499a46a3c43a1256a04b982a9562f7,
  0xa57aa5b11a09012870522f4d2930716a698b57a9172b65a87978a5a0b171731111741d3a9b9e39b0499826991e1bc450e4154b4b62f532136510144585535075,
  0x849014b94a838b13f509438d32e53e78c14a2897aaa9aa0c757b3314aad88f2fd1a109a9c5ca9acaa511146acb4d22307499093f5653d425e2e56a350e12efd0,
  0x212812e4bf34d3e13a80bf4d32328090f0509faaa3225a9b1d0adbf62e5063a890b924a9d84a9478c1d9234d09464adbf4609a62d4cd34d3a58a1c5c97669a7c,
  0xacd4154a34d05109829fa97109b0a8a7faf5761a7052f482a2f5b0d382a027a9094659aa55885dc2455537465173d592424f182d6e3b3d112838aaa0d012b50e,
  0xe9e305ad831d2c830d34fc044860a485059a8fd34e96ab60834e4292a8658c9334e330507fa0c938297b0152d1c1ea9721266af460c162e3c5057f93526aff17,
  0x43adb4e0a41cff4155e4d478c154b19260c852eab155929358ba5a3263a414c165d5b4749345cbd25d9aa51a6a192d52d7a334d352d6222280cb4b13c423da67,
  0x5f99a9d414ad13a5ed729f222838d382a1d7a9724a8b89f52d0e45d1197878a7e0a3fd5ac10837fa2258d43b5892bfd1730511182bd39858a428ed6da61e4c10,
  0xb391f054b5092c669a22bf5cc335fe20b2510541aed7a8ea225548e93f093f5930720a959a648509446d2838ad4147ebd53e1fb1145d0e3c4
       ]) (by decide +kernel))
      )
     )
    )
    (br 153
     (chk 9 4 2 2 4 18 (p512 [
  0xed364a3250583982bf17e2d48ca3d07419094a4928972fe331d458f53f497a5c9090730464a5ea3c24c741d2c5887e9269751e3a9494b2c5f3192125aafd76cf,
  0xbc0c13f454a6323350915e4661281a4d062e545334a2c14ffa5c1c41d2e4bc979267f8ff92a2da620e47a4c4660e4795a9752d76c71015da063c5014494a1e28,
  0x5a9a625c9295a818289e9fb09495feb1105275013f4adac294c25261a76952dfe24d3ebd09d7e91e3b9258483f4d31394d5b4f9217fb265ebb192424934b9826,
  0xc956242420a3f632bd419129312c8ca0a8e85b5e8d308ca75f28289e969f478831f95520b3d5244f6321ff3d58be47fd6c4147ea7cff7cc959220a534654b13e,
  0x4588fd3e1930924a9ea8b0553847a1cff2122b5e24168a425fe9f2988923aa49058ca2eb72f23284a725a862b05a655cff526963e43e6aea09feadbf4424d37c,
  0xff12c08769475197c8ff458f912d3222d5b2509f24b1914a4b7c97ac1116478f930
     ]) (by decide +kernel))
     (br 151
      (chk 7 4 2 2 4 11 (p512 [
  0x6aed9e3067abf15d88a2e84a3a44563928cd4b51d8c8ad304f915a2f4f9b09e37f15ac9084a5cf97f9e3191457ca327ba13170a4d6c8f3e526514f14fc767ad3,
  0x193d7faec88a428e86b01888d542026bb3cb5161ad76204f111e9d31c9714e8b09196aed06cf0bd8891183a925267e6085d90ec98089d2d483a22b496396a2c9,
  0x10710764a225899a2251d41d1111ebda
      ]) (by decide +kernel))
      (br 131
       (chk 6 3 1 1 3 8 (p512 [
  0x9f3f50920a4fa12f705fa030949d6c5f9eecf0f75da522832d156378bb18eab94c74876482657e5885aafc52ac6cb1d0c5aaa228c85dafcb18eca59f03
       ]) (by decide +kernel))
       (br 129
        (chk 8 5 3 3 5 14 (p512 [
  0x29493d4944795a7ea7b1d17f11aa9251331d1fb110bb378e641ab429dfe5fdac8e8c13f67aaca22424fd1fe5caac92a223ca2d628f4a6324a5110bf8ed0e5acf,
  0x294711e4090e225094668e424fd9ec169a24a7fb4c959114b9ae8f9fac482932929fa3f4f7a68a4bf4f7105569329287b98b114969aa50a569acf3f1fb249ea4,
  0x4463abb106a6b5d1ebd182568a7316d662d1e58e8628f1122260846aac6b54d8a286c7538fc41a3dfe35cab069c4526439fe8f5ea943fe223fd1e444ad34c8b5,
  0x30632a08ad8e94332e5d93dbfb06524444f521466cac14768e222bb4a67f050d72ec80d06228e862d8a80aaca696c54d5e44488a24c18496544428a7aff24e32,
  0xc54a4504972b69a94cf423d1a
        ]) (by decide +kernel))
        (br 105
         (br 181
          (chk 8 3 2 2 4 14 (p512 [
  0x7a7df24453509f506227c9053e6135d0c5b2a827cd343d60b3d5584151142486bb18c835eb0445ed2b3a82424f9648aac95793d5fe5547bc4466c651d4787f39,
  0xf9296124263b3d12a4768b011097c94af7479053fc6bda4f71f882aec871923f14c8c90552c992b602ab2e62babb2baa3aae02ff9fc9445c349225a9112d5094,
  0x1eb45484133053d68e9b8f57bd34465015060aad023d135b3e6035d0a0c15355a92b84af4849325fa431d0f77c94a18aa53e5325a55a3e47cb14828
          ]) (by decide +kernel))
          (chk 9 5 3 3 5 19 (p512 [
  0x84ff4c9012955b110858890156ce42ec848f98ecf4a2a3b019294727e228f1fe35ed2316223f034b14d723c9ea95f2096aee0b470432ee0b3d558bb5eb06af7f,
  0x4b0520ab496a4e98a47c49a3eab22c29b1641aee4a1827cb3672ff20218f9b1565ed044494a9f82c44529098299a9ca231d478f9554d727a84ab44ea5a2957e4,
  0x568793d53311082d34875599ac1222405112c6aa406ce8b29a5699a49563397f95906d2467a314bb60c24465095594a6147a926c2a9c84a827cad3613c48fb1e,
  0xd565fe4c88a7a978b81cc91609114baac2955a4c88544b2416ac535d825a532f90a5569827cbc53e18b4516c244b51f5f2c11f24457278a650e2b42fe9a414a5,
  0x4962a51f9194ad1f11ad8cd3e51d44446517b39799099a3fcf949562530fe735724a486222429925c56c943d4992e4ee4bb060a30509445f22ac5590c2d8731b,
  0x2cd74dd2b14284a228f4fbe4908bb82895c167a48652ab176559febd6096727a5e9fe55c24415194f52955c842b8f92c4c57f8a2c1462a3a4cafd214f87fa0a9,
  0x367a66a7288c7452df25d5815345dc647cc767a5151d808f91f2528c535f273d405322133d5698b20b61495192d35525a2648f7cc042f52d9ba3329888459672,
  0x4686ea0af60a2edee2bcadaf43a92d2f60294aacc7438bd05ac25eea5be4326b6a2a2462a56a54fc443065a1eb6956622213675d5117f8cd8cce43e6127898e5,
  0x982bb0ab325415a98f1f10954ede63c660a3151f0778f926ab0ae8b1823e53d8c8f930612bb7fc948f94ea3818a60a34daa08529828d5a90155547a2aac7fb24,
  0xaa8a78cc1447d565d98f0916aa28951a4a527c3267a8718aab848c718a7bad58505ad85537c
          ]) (by decide +kernel))
         )
         (chk 8 4 2 2 4 18 (p512 [
  0x112f6b7f8b1a3c974e4c755cfca28f923c55a0c47bfec611e9f24296a8262e12aba1855a0c3e71f4313f573fea6c10ad4447b98288a7a466d68384aaea1a42cf,
  0x1735df24152e9317349d4dfb5b20a66aa6464a9a87050a717446d22ae9a424b52bccd24b53156b919b1919b4117b2d7cab4569631ee9ca2373479452988cb351,
  0x4f5fab996be42bd1e3e5563068094d2e4f52d1054b4a647a5e124164251e323dc586122a70946501cfaaef99287ca1263d1e2369126bfad67c8ab3e445e0a465,
  0x2bc27b054b5faab19abf143286f760ca1cf5fa97020c9f2995750c35d27735351f617e9434053d47e828888fa2efd8c8fd20353444
         ]) (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem b_sub_3 : ClosedState 218 (0x2000000000000002000000200800100000000000000000000000000, 0xa2080007ff400000000000000000000000000) :=
  (br 131
   (chk 9 4 2 2 4 15 (p512 [
  0x1cb0aaaa99795f89ca480b3433cf3948b70c9444e25bd54992cf4d80955535317aafe5a16a2ed6289b251925a2271967d168e4fc59d7e0bbb3ade8a7ec06831d,
  0x979eb299cd7d9255c24ccf324b7948932ec5a976cf2f4c980a227ad542e448b23458099b195f8a54e49cc4c9519e7e89d16b4512eb997c0484aaa6797b2c2aab,
  0xb3942b52665fa52a915f35aedea564b762d451765157e9bc0484a6f2966bcc2ee024045d50160e127eac51367a224045d8fd80ac5134a497d5480a7e58555848,
  0xa5ebf2de5a14a43ad499b1b4d16a9b98e94ab452af42b58e5f97a4cd015aa745faec97aca53559528bb5e8a2d963294a232d849725953326694a0c7b16dce88b,
  0x57a8c90956c94a28ab4bdea8ccb4555922966e7ba961525a95f45306022dc31d26c92722ed39326532f0cf5a8b525ebf33d4a2f2a1b076753d5f0196c445a85a,
  0x2dcab788c162884b153a55
   ]) (by decide +kernel))
   (br 103
    (br 140
     (chk 8 4 2 1 5 16 (p512 [
  0xd475e612b1d227113d8a2adc7ebc479b0488a1679aed7a4751123a85e4c8993985a4a42e22b70c751d0695bcd5a2025ed9ca398e80bccf13f5114751e3ce532d,
  0xaec192af413b092ede688835a3a609525dd9cad0a997654d9e126b9292ad8301444f19287fac4c156458c45fb3d1398ea4a88889c75fa4951152850dbd45404f,
  0x31e12f34463aa529a5492628e7d2963a3cc2553ab2c74b29395dac5117e84ac744a9632580ab458a022fde24cc6b9334b94e9d4fc2de2643a4dfa24c4ea12bb1,
  0xb9baa34b283b20de69d4fd928883cade3a4451d4848ec0479ccd2a1757fa228ea2c5c9ff3f1729d24298a265ca1d62fd1e2324f14469a12d013c447933250b1,
  0x18e7fa174d404f1080ac49544d6e16e58c25e71d444
     ]) (by decide +kernel))
     (br 142
      (chk 9 4 3 2 5 18 (p512 [
  0xcd8e84ade5f2d15f495e254925315162dca953845926b50a190645a12a6bc4b12a56e79a5c8493a5c952a7b38a92c258cbd111e254956b70972dd6a54bceaebf,
  0x4289a956e31d113f4314fd5ba2321176b098e88c4d32445392545c94b0129f095694d16e63a23314051e515e64257d444a54fc44cf54babec72868997244c374,
  0xa18171ecb7b3a5d1631c20d3d5bd6f6720278abf47b1bec90a2644f2618b212ecbd44e2206f1a55f7aa03433ec7aa22a69fa62c847aa7e99a23131292134d446,
  0x972b50951e56f5525e5bd7e7af10892c5fa147a1a669791efd4ea0251ca4aaa3c67a58adca6a7297952ad27a9792e63a3e12152d728eab23c485564783754adc,
  0x30916239bf4c2e3d175f202b09fa50d4f988b79f9254a6aaaf943262b715da1d7e423f484adc7e8c757f469996757c962fa4c2129757ece8b978b749458d095b,
  0x2d49493a404fd4bcbd0916e3da124249397a263f509ba975275213d50124b09c28b70ab5b932bb22644d2639976a99f85aa2
      ]) (by decide +kernel))
      (chk 9 3 2 2 5 16 (p512 [
  0x531c5e94a4f56153ca7ae6126393d7ec44424a592bce5e89863c2cf34846385fa753279cbc849a35553d85943909393d626c52b460ac24be7a42e0278af6532d,
  0x559229e5a692c97893928b2f484d77dbf4638a5abf6590878d0c3d53a63a02405562dc55c04f190d9d2b4fe161ef3f59cab31c2aecf01888ab56509a98f111f2,
  0xea29d218085abcc79c057e18a4bcc585a43292f5e217662a2329aa8b14bcf17dcf43fd135897a13a97a9e89c85251673152f40642889655d559a38d744e675f5,
  0xd6a314c958d7e8b28a4e6ae325394a5ea1de02aba589d57488ad479926872b45aa9642d4a2d61301aa89d14ac53254d29a4cc85e32526216ef32ae4a29b2544d,
  0x3fc5a9fe94d2c52e531317ea592f78897d554b9cc2c62aba5ea222a55a2ac4cd42bb0ad84aa67e42501446c63151615aa13153a13a88a02a298e8311142c41ad,
  0x99
      ]) (by decide +kernel))
     )
    )
    (br 159
     (chk 9 4 2 2 5 21 (p512 [
  0x54a56755d3351d0b1722dd4582a5a69c742cf1d4ba8e6b5d8b7ca5010c55fe53972165a98251506252aaa631d4b824cd64da232542d0f67145257298ed5d7ef3,
  0x4e29da6c917ecbc465f1d1ae95a5a3fd89a3858c14c54b6522925cadcd31576999a96ca63a4a52d202948a9296ca4ad632512982c76121494b4c941ca4b98592,
  0x2e5623c4a9162af42652b7648f154ca9d5d3385858ca50b9c8a0af50b10928e5cac56f675d4afc4c85afe2225a2a4f138ca45d9494cc3c57699a5b295b929405,
  0x4e6322d2b72fca3cac16d6ea3c06230b1255b9fa514a4bf4f1a38a93c4f5336521aef114e6bab48094e415aefd083b39490bd559e34da3905535254c66651509,
  0xca45b92b4a533324b1a9abb16ebf8289698284ca50105d983054b652496027eadc5b992a2a5a5d8bd80afe225fe272f0f55a45bd5d4b97a72969411532d65b4d,
  0xa4e97a8099216e2ecc982d755352e122c4a4d155d1eec1176549824068a28b093056f254b622183194c455abaa29e2848ff444a915278b256f25334f5ab9119c,
  0xb85baaef12af3150626ff20a46496c46de7892b4cdfe23289c14f55d9334accdc4931b28fd05c93a54a02acabaa4d862284cad394cc82a22a6c65634719a5a60,
  0x634ad6e5897ef70bb3265a5ac8f20a96aa6b72fe124952d2ac629fa959ec2e4d73de5a92af45aa8a3dcbf968b995adc6b97e1eeb73265a95a960311057e0a835,
  0x162c97ea9a66e4ab7192bf1
     ]) (by decide +kernel))
     (br 121
      (br 75
       (chk 8 4 2 2 4 14 (p512 [
  0x3305319ea024154935d014f54a4f57f4de52f518ea6a621775f5b8b4d7d2f4c532275015295f50622515378ccb463ac22ec8b276ce9e90135cb3d14c7a6a531d,
  0x688d264bd60aec18e5d99329379fe3053397a9c4c4c15d9ae4e9318c8d33044387b90a22d780921464b51fe5da6426e3295adc60b5e7afd2624c49d35d322d4d,
  0x90a32d31a6a94c4699192fe669e92931e624ce9a53552b12864cd298ca22235294f6624bd19a
       ]) (by decide +kernel))
       (br 155
        (chk 7 3 1 1 4 13 (p512 [
  0xe3fa9e52e8e594c5b1cc4a5a5a2d42d6cebf16e5fc053d31e123144b6130b28b412127ea8a98ac62242c58a02c5d2c80d14accb4a5cf4a2a5a5f90b63a76334d,
  0xdd53010b72fe4a485a64b5524252d63bd444888d5d195b8a5d9d7e6399b1fa96c65210c2c16164e98b29b790b1a61064da2d6f6f31e8ec1066a9654c950585aa,
  0x4f45b8bf41a930b15552e4a96ca45b8bf639a6c5058adcbf5a8bf2
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 20 (p512 [
  0x4c63d356ab10ea1d5791ed4e29b4f5893331d0b0c74f6cf4d92a3b098c873172b50b745aa47ab0466919a29834d808d70bf99a16c729b454a499a4294cbe5aa5,
  0x24b12a460cf456a9a98d1c31258b4c54a0e522a4c7a38c72cf294f64a4c49eca52b62c26221a6949730517e99adea2d355f8e8931fe639a6a715a3aca4a6d143,
  0x52cf54ec2e4a52d0b07b18329859127f8b531c63d2cd353a8e4c4c72974742d295888d2b57305514136bf35e6669a52f51253d57e494f535d4d69cf6420c560e,
  0x4c4993058e5b863a9aa7dbd454a531a3cb45a4912a466a2cd7b36a5b060a2a5ea04f49936bf0d36385fd9e63290a769a9a4e99acbcf42c48653adc4bd9a1ed8e,
  0xd344494e7f98e136d7a9620eae17cc746c15019495d1764494f2111b114648c94b5751194cf45398aa0a224867afd1fb0116e2e54e8093af54c87fc657ac12be,
  0xe4ccd316334d0990a5688bfc69a3c31d064c7174b448a59a6c717652e6662a02c92f4f62ce53b4cbf2dc90d1d33a2899962fd2225e8c92f63231e967b192894e,
  0xcdfa4f4b931e131909d23d8e4581ed8e69a9cbd2ae1093fe0a7eaa4c7b3adc59c4e2fafd064851922cae99b29c5d2c2edfe6998e31533648855887f98e69a84b,
  0xf55568e5e909475219eb4c7a85daf60a414f5aab24929ea8e8cd31d6382925485a625254976485a6b1c151234cbebf1338ea4a7ea223f5534111a2c45dcf4c74,
  0x7fd5d6e63a0c84aba19ab1594
        ]) (by decide +kernel))
       )
      )
      (br 142
       (chk 8 7 4 4 5 17 (p512 [
  0x6c144b4f1a3b269a42cf59c878ca4a0aba5ba66c91338295d16f3378d9c9ca674f928aa955aeca65e4854d25ab72f4a4b148cac42e56e53ccdfa555394b62331,
  0xcab25a55c39a5662cb4af55840aad16b75284594ab753d7f0b27a2a63c6425aaeaae8f563c2d29b3878adb2d3ee8e3d43d65aaad9d192169ea664cd57459799,
  0x78aaab74959333092aacb7584aba66f182a425ecf420b675b9621eabb26c9d16e589eac729eaf55967495110832ac639e3474ad6f2d0ab27aabbc56f05448a9a,
  0xcb115ca731cd33dbf46397a82ab5563d5092bccd2a41f70537b1c80bc455a8a2deab4ae5a22d017d90544d0178a2462a02a55bd1c92a42a08c70d77e95a9320a,
  0xfd2b4ab152abadc5bcbc6b8ab7a95aa292a9725a7da246ba9455c54d9d622dd7f1128626458a0a449f6fd14a78ab59235cc929d7a5550118e2b
       ]) (by decide +kernel))
       (br 133
        (br 171
         (chk 8 3 2 2 4 17 (p512 [
  0xddae638c75588cadd1737c9b043165dda45fd555c55b0956456c450192831d6f2ecd792c1478cf5019093717ab195531e1288c945d9093058e426a69bc16334d,
  0xb741956bb8285845597729253192e60a669e23c56a80adc84a022ecd7948bb8caf67a4053914b411569ca65ea2dc2dcad2ee52177294967a11a569770590aac0,
  0xbea7b2118e414cd31c55a6f2b18ef717d45aa56e2dcf54cc9495aaa78a024158f2f2131116a668bb5e9567f9592f42de56a3aac2347b4ad6e8b0
         ]) (by decide +kernel))
         (br 151
          (chk 6 3 2 1 4 9 (p512 [
  0x3c5076359c64af7372f6b1d2ca5af6b3afc4c9115f9679b8c1d2d67192c1cdd36c719258a0265cf72ce5f16e59cf61e3214e6622dd83af41858b1d7ebb
          ]) (by decide +kernel))
          (br 82
           (chk 8 4 3 2 4 14 (p512 [
  0xbadc969925e9ec5aa3d564dcbf4993d2fd4b80c4441936578d752c8d4044044794e912b68651e56ab0f6a3a6e6f1fe07c5595c8d1dede5bd7f57a227ba0d6e8b,
  0x8b71055a9e26389b47d2c5bcb63231cb13fc1e3472b52b5baac9390d346b8c74c97e5689baab5d2cf2d4052918e17f05406cea7c8460ab5574316a6397e2de9,
  0xae3dd2bb48d798add7f0d731e6e37a3cbf1062bad74797e56a4c4c95a7a84f18f372bd6f5b97eab2562c60aa48ad8497e35d05424ad499552b456c24f5558bf8,
  0x31d4b1
           ]) (by decide +kernel))
           (br 68
            (chk 7 3 2 1 4 16 (p512 [
  0x1486023dd211ec5d8e6458cd4969ab705f64d6e5eb060a990c55345b97ebd96939a58bd53603112724c5394ac5ac0455adebb2969bb1e4a26e752ec92c06228f,
  0xef05404b190d35391014ae4a9c894a42cda0d76415160a1d1c914ad375b94f0518a7f93b295581221c964a184a72b7272a1a03295eb0425a9b993257aa4217ac,
  0xb982c842f4cd956bb326ce7fa6f2528282a5680819af1a39ae959
            ]) (by decide +kernel))
            (chk 9 5 3 3 5 18 (p512 [
  0xdf379294d08b41d2d338cc156e16a99929406d220a7aa964e96b25446621095a9572514b1bc669b6725a4cd058cd1ca589b6b86f375e8536663f98f094e5628f,
  0x6e4e52d5597ebda6dfca0ac69c8ae3b92d504459e23c9eec53d44dd2d4264a8c96a1eec588cc494a9a4a5ea4955a7b1630bb35ed21af2d988c7a68ab4dd9cc1a,
  0xa497f2925b113fc41d1c808ff948a3adca782aaca3b362dc53c1556bd608bf20d111e2639fe3c68ec11ec62ace495fe7a8f52334753e0aab20a20aab3dac459d,
  0x3d8c10c14b68631cb7bd911b7aae8e2dc5ba233116a4eb042876f62d7b92d766f9314982a22a3a725f92d212969fea3add11a190912d25b395b92d88aacf650c,
  0xd475b880d9d8f51cf609c13b057e1214b56e80d9d4f29e1fece7b009e9a98c860a7a8c16648b96d1d56126b72a6bdb5c2dcaf3d89960a535d9be9ca18b7305ee,
  0x751c5e5114a6ce4b68f31c795319fb3da466ecec7d766e304bb1ab96d1c78b1c7ba5292845adcc9aecdc1ecaf304872ad3762d6faf0b15d992bfb7d0c1827bdb,
  0x367bcb52b3d83fcf74195a6bd9e434d4e44b531cd878d9cb190a5618e9ba032d888f59cd1c1395d156a09e3214452935e5f8bb5e992182b9535572db3b1618f6,
  0xdc5ea4a2f4f69ec443dd766b8c55c4d7136f5b38c54ae6e2f6022ec96c0622c125a3360a8492d31e3295a2246482a32d744496a6f014ad8231caaacf25575331,
  0x176f72127b8c73dcbb212b54d85fc5d9c5a952424f563c
            ]) (by decide +kernel))
           )
          )
         )
        )
        (br 136
         (chk 9 5 3 2 5 18 (p512 [
  0x49fb2dcdd1c95945968c51fabd1fab724a7ba9e9bd069a3f5824e4fd0b54d94e87252a985ec669ab7325ae255722d45f95e55cb54502fd132d3056a62add4b01,
  0x21465295d8c15e9494c54d15702e568cad484aa450ebaa6c856305121465764e9f62428cabc4eb467dcc562655373ec5e91ac1c4bf45d8bb5b97a2f4c92dcc78,
  0x9ba2458d39b4a9a9ea6e1ec45aea62adcc7a5cc44a5315344c52ba6abab50a498f5d536d32111e5baa60aa55893118e55d134ad2115ab56288927ab52a54e7b9,
  0xe4b3da6c245d8bb5b93a5392b0ee53aec55e5658d76b71f6d7988aa9ae9bc652b2932152e9afd26229cbb16e5eb04c91315da35faa29212269cbf5090c790a8a,
  0xe9693a5daf5824ad553052d192c525e57656bd25a1835757d213fd3795cf4b4bdc5758e9695323493398d32ddee1a6a73dd82ad528b70bb92ac4b7a0b531432e,
  0x4234e644839b14bb2265a4852908dc6ae32d7b8bd24aaad2d5d05bd4e5a92bdcab96f53c7f5d8d32ecb54b6ab3d988b787b53977052569c9ee0b7055dadc5694,
  0x49859e94da2921304f74f552a72424ba5e949529ea622dd5f4bca1ca53d968ff12f23652b727aab1572160aec50e423fcb752d8298860addee5a898d4d2f9eb1,
  0x246390e6b9215146396ea94b9432a562989212d44a97a4a532c92dc6b94aad7bda53d0873253158b1e3256e9ed3456b042e64297a62609430f64a8835e95ac19,
  0x3
         ]) (by decide +kernel))
         (br 127
          (chk 8 2 1 1 4 14 (p512 [
  0x5325fa304c9214ad2969a304570bb3158e3f59252a3498ac6ae2429bac4908bb29d574d20a14b0590a3294b044cd317ece4f629c5dbf4a52c53947894b1e8747,
  0x96416835798825d5f5dc14f14a4829eaa5098aee0a7eac44e8a131531829af52d6153dfac990823e62a6a0cbf272569765eb0429b311374982a972184ccc1630,
  0x195296725e62d5d4b0ab3153252c869a14ebb1a6b11fa41513484f545adcabcbc62c26633d08b4960a7a85fbc52f4e69a3f5051aea510597af5821ec609e22c6,
  0x97b5d929eb31137908c6c4eaea1844d5d390adaba730992b043c4c1b4a62a5c64568bf4be1257d2e8cd1497a5650642848b18c97a4acd715a95c24f516321213,
  0x11334d433d5092ce2dc8fab8789eb5752e2690a945b89d2f484
          ]) (by decide +kernel))
          (chk 9 4 2 2 4 19 (p512 [
  0x427ab14ce624f529928beb3eb7adcc72529eb0b4117b53608ab0b5988c19993158e7afd157255d85d95aab4dc58aca4c47e8b190aaede2c4fda28fd9bd1e9b19,
  0x2422cc1abaecabd56662dc2dd3699aec25698aac84d4eaea5c4e7a19ba5acb310c92c4f6ab92b2ad4b175bfad218bad46d94b15b85796eaba185daad8321a3d3,
  0xb7131ababe2e5af3d4cc638af9ea8624cc5948ab60ab4abd1e26a52862c5762132f14a4d98e95a8a7dadc699f652ac6422aeb709b1ee99639450f189a4a7b5bb,
  0xc2a6229c9baaeaa648b13247ba7a5923c9e97ac156895adcad13331172c10b755d59a18f723495aad83290b756a6260ccc3dcb135e8747908bd17a66c94bdb04,
  0xe4a666a3c4d6e5bca9a9ea72ec5e4f55d98aa78bb94a8f13172b3a6e25a5da636529e8f2155844adc26e428997a53d4755a9d0ec127a1566396255cc75bda656,
  0x716e4bd8e7e92f3f5335cac42c5faab909330453254b5056e5d5fb5713343a874716e64cbe27311764aca714e8b1eabb2527d84da35ee4ad4753977212524a54,
  0xb48d5b95a55cd79ed0c43bf42de5266c5b992f74a5722dc9931a64bc44bd5a5fd6eacca6867ec84b1aaa58cc95556e3127e8f709b7b98a9b9739b5951a2365eb,
  0xb1192992fe99a7ab70b3c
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
private theorem b_sub_4 : ClosedState 218 (0x2000000000000002000000000800100000000000000000000000000, 0xa2082007ff400000000000000000000000000) :=
  (br 123
   (br 139
    (br 150
     (chk 8 3 2 2 5 17 (p512 [
  0x627aa6c24f1858d327acb534a794b113c6a6274676a73d1e3257cab444f0a55c32e9e9aaaf2b5e89d424f14d59a33d31928fd1a7312f4cf62ce4b09727aa732f,
  0xd161658cb9988389957498b88cb9898b093c6a6cf1fa5e499945157cdd9cfb3d14d4457266cc59627aada9a2d4cd98b2c98c451e1768f1a6cb92be47d9766999,
  0x9749885b25479983f4f564b2c4ad4f44cfb44a7a931093c511408f54c59695a16bba9adc4995b9e94f55c65d6d4d3c65666d0942cf1a390956c4e91e973c576b,
  0xbb29afd0734c4812228da9893858f5514b944682cb22256d4d25c4192f31445968f19612578aecfb2e62653d2b44cbb64ca0a167dcc4414fd3c682
     ]) (by decide +kernel))
     (chk 9 4 2 2 4 16 (p512 [
  0xea6c3f2944f4fa3e5424f4eecb0bf4951130465e6e0aa0cc6ae2c36b28a315319ed5d1f282424c18f81f5e6e647e63632e627c829fb5364a579b11f7ece65ed3,
  0xcd989f6771055059247cf94f52b5e89591aad264a93e49a99aa537a5c5bd724e89b256a52852e1b8fb182a11724ea4ce6876586f14ecd2e4668e6164de3e96c3,
  0x2f4d92f3f4a58b6b70e6cb28a909969aabd06fb0fe53972266f9b88f9536722ec870ae9ba39355e4fbb78c91f87d4c4cfa4a99a42931057ca0c90a6a4d933494,
  0xa0c4c56e88afca296789a5d260cda9d2c52ca93f60333193212ceab92ba9a67454e59741131327435cce60a964b2c7eb3c3c5315b99e5b4996f2dc8f52c7358d,
  0x18f91197a735365d2c928f190aa69c8fd24af1222b989963959211e2b72728fcad2fa283d47abc61689adc2638d5c62644e675721699a3d3628a9c9315b8f5b9,
  0x8c2d3944c4157666d142f59f35227254dbc4929257898baba6a495132de169789ca4a41aae97c2d134d897a736126a9c9398f9714067b330b7b3a8a266bd27a9,
  0xa97e2b6b14bc51e669592fa1da4abdf464b1a5fa575365d144c4f55b8cf264478a6bd6269715759e86326262657e23d134ba0c4150689a4a9ae6d7614d485339,
  0x10bb1c242c5432356f28e4d8ad648af58c2e4226295afeae4c57d42e66b912e404bf998cb2feaf5318f4f52e9
     ]) (by decide +kernel))
    )
    (br 133
     (br 155
      (chk 6 2 1 1 3 12 (p512 [
  0xf64a4a9789395d5c5798e5f9ae2fd3e50d9e0a66ba4d7a32464afcc733c50d7a24c835abe6222f4a196949b243e4fba1b5e5219ebdb2c32e13114aea72d2a74b,
  0x51d2b25664ac25eea7290c
      ]) (by decide +kernel))
      (chk 9 4 2 2 5 17 (p512 [
  0x34a94ccbcf11f266996ad0bf8488525af95a95a7ac454a1cd3953d632223c53f4b56e5882baee26529054955e8311641ae66f0f12eeceb1894bc52d9fafe0e93,
  0x34669133c57a58a0b4d7d9134cc44d779b29c485115bafc6f0865d8df2f3ee7e2e6c717a991626698e4ac83504913ecc934b2c638f916a6698f054b5967d8c73,
  0xa9847c15634d20a4a5624c93ef9418f5414f91294860ab111e6494e9f378bd1f2a19334b64a31d4132642cb11348686929532e69ab70b7192bd96c457e243053,
  0x5254a506bf99b2c8297a4152d3c4992f48e4b5251929131cb102e35cc7265399792d4e56f4796df22dc9f1ea9993a5f27296a8e2d5056494158963b7ebc4cde2,
  0x17a96a8f17b50c73969f6589929d4192b494fb13a4245be52336ce7db99f683298bd59c9c839d0d11b7a0eb3aaf29a99292528f28eaf1064155e47bec51d363c,
  0x7978b096755e527dccd2b4451e9b087b79472bdf6a796764cde23eae125909bcfbb18af16e24a66a45215d9395ec5899e7f18321b9ca4948fe1855494ab72c4c,
  0x4f14b96d5de263c4d6316933e5224b05b19cc7895a496c641525a3a73335b8abadf4b0f1ab9293ed6e5395e3ed8e51d7f333d8f54acd71e3630a6b196e9ccccc,
  0x789f482b5c50e52cd41cbc7896e18a66a0ab716ead298e6226c51ce2223cf118a9699a4a53d4b55e45adc60b5d06fb1623799e19eb4acf291f659d579495b59d,
  0x5687c9ea9d226c7928af2e45c931628b5568b55ec262233d732fc67ab51122683add3f94cb42bc8d5ba4a31d8a8893a27e7b304cf56878add115ac84d387b0dc,
  0x41d3d18e2df1358d6a39c942fe4a95a7341262f110663c148291317f251eb11a5a862f441deaf1496724c67f2907b6499e13f55d22f131d6e26535
      ]) (by decide +kernel))
     )
     (br 103
      (chk 7 4 2 1 4 11 (p512 [
  0x6b2e0e27f7320c80d0c64880d2e4a2029cdcd4396b2e5f112424cc9b9e3091253d54397c4499c859641cb714b4e5922875396bd4f92b42de5a9b8994344df729,
  0x1e228458ad4fd2b5970903dc9697130c54d53d7e8732e59b96a62136fb172a1cc44dc942be21d0dfb2d899254b4398ad9b8b59
      ]) (by decide +kernel))
      (br 148
       (chk 8 3 1 1 4 12 (p512 [
  0xa55d490d7959f6a1da51f109829ea262969eb9b4e5a64c5f71164cbca18c125e4292895a67214c50747d964bd3347df632441cc784a42cb25efb0bd97cb622b7,
  0xca1c8fa56699074c49fa62d3242d71a68f9aec731e424d7908d7334f6bb19a9b9a6f95891f4454b4cc889ae8fb4c6ba3efb0c6699116b99a4151135d1f49aed7,
  0xa664a4223e90b2c65ab507588cb34ca7ad28d0ad4e59669d4c415f683a2669b2431ccb34e0a4fd075eac62224acb44c15acb4064a47e8683a944260a69a26b17,
  0x14358c853f4c447a631f2268f97a4167f1105daf4ad1a733283139293f4e63ef9139514c7889f2226c93e4899114b91e25d5ebd5dc1c84a3e7d9
       ]) (by decide +kernel))
       (br 151
        (chk 9 3 2 2 5 17 (p512 [
  0x7902304f95a9e3012924853da69f24f662c98fb2c6589f2c4b72a5722e6d3196a0c04bae6e3e27ec9aba2d56264b5c80a96cb4e49c88f51516c9953a5ade22fb,
  0x8c7c8a581a54a965a60953516d301296a9a5a80a8a405025c8ad63adc325eb39888a6a8b0516e446c325222444f949aec910de50d6e5e9f32b4e490a8a999454,
  0x4395a021334f6129327a5e91e83cad017c8b95153712763404788a563adc266699f5435c9434c5e2c9909372744f65a90a4c23d92a1a4a4c52560c9ed152149d,
  0xe6c5d94a27c935e9456484fa5abd109b093a5cb27373d17a7ea5b398889ea434d4c4a287b63972b12b6bd1ae9c8adb24bd304d74e53e49c463ed316560e12999,
  0x5143f4ad499e26396f21212639e32527292906f91737c962c98f9596564c47d31ca55149598a98b26423f52155d373d52524b2d2a4ae8f55166e92d8c3f4f5ad,
  0x131
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 17 (p512 [
  0x9509b9cb5530bfb8a8e9c9f616abba984b5f6fd3d5315c88b24abb24ccd98da0a6d8f1318e50d96829f62d53623541398fb5ccbb44c82a727dcc53f49c7e22b7,
  0x29076392b2863998ea79423c4c799c843792e25d4b468fd9e8a0a86b08a697adc7c3c4c790864e0d338fcc421ca54ac1d9629b3309331d4599c7d437d90931c2,
  0x7c9ea10ef92f4a53d5a60b53d592bb5c8bb514b947d0313888fd11f1f4c447823da73750e5a5faf44dcb9172b1908c917a60a3e3f057da7c4fee64b94d50d21a,
  0xa2b97cad24eae2d278c942fe4a51e56bb24c9897e9b3d941a1c4c1e33958d4b5dc7c4e53115f2528b3589c1df24849d204a6ab6528b1a62f5295928f07d26592,
  0xd930f15a8bd2960a2a62325047af4af928573c4969ea7cc4626bb83a4c60a8e4957e50d2e514c1494929928f6989c9e20b6a3a6e96a3e56d311678936958bb24,
  0x933165c447e89ee6c9e96264cdc9bd743f60b334e596f9080a674d6593617a82abed38895efb8f84ba623daaebb1415d9f6495a79faf4568bda087b4dbe62622,
  0x8a9b98e32eca7b26256932578cb999332958e9bac64266d21888cb24243d942ecde7b4fd3106f4de9a35d019294d4fdfa484cd25d3f56ac492af4538f634d371,
  0x3e62873196a0cb4af5e88fa3caf18e88a3e7b15e809ae2bcc78f8d3958c756ac48faf60afb1766985ab4cbb26eb108f69a95f220abd2c496a0acb998cb2fc65a,
  0x2960e2667b14d57ac6424b622162f9324a18e73726639d2ca598e279054dce68f1f213229a22295f248af4e6978fb2c82905508b198a428fa2217af989a6c57a,
  0xf929c5ca4a60c851316b4b94f1114f7c97a2c4a541666
        ]) (by decide +kernel))
       )
      )
     )
    )
   )
   (br 144
    (br 159
     (br 142
      (chk 7 4 2 1 6 11 (p512 [
  0x67a9a685c44262f13d4cf89ce4b9863b24b716e6489d26325a72f10b65692a0a264cccf1ea84ca489a754233511405136b8c74ccd34b662f315f3d4f3899e335,
  0x4ad734cd13162649992ae62b2626fd062d262
      ]) (by decide +kernel))
      (chk 9 5 3 3 5 20 (p512 [
  0xdc4e6a176948fb02752d2439cc498d2d8f05404638c751e62ad882b1d294065a44e6acd8591312e439ae5b8bb4d4d7282d394941346a0b368b050d34bbee3ef3,
  0x492b1ccf28e64c4d33094a029782cbc638b733e4a4245f9934789863c965ea1147829eb315d85d98e294bb33c4c501829f67bc48fbb2bfc2d463bf511679eac,
  0x7aa232d6785bae46bbfc4ba6695b4c19e972decf0980835d5a972fc59cd72c6da56b1d093041a76d82a12f51a72d1fe63844a5c9b6b8bf2c49b5092b84b36524,
  0x1a6b78fe5f98e4518e5b8b596ac72dc130913634e5689866d253118e69cad1352c13475894b1ae9782bc4d3331df616f0951e96fd5145abd4649313ee12a2a5e,
  0x3b06c63c6675782863b3c89ac295adc31e332f256203095a92b44d8b5716162c465a31c6395e4cd762fd26b716335256b3a632d66c2c5fa6210ab596ac72e4b7,
  0x1e2649c7d297d8568f6b114956a5b2917da4d6ca39271f23e5a5499c91fa5bf4f569c4463a9678845976b08ab7893324d8eb7266948bb325e24cd8f2f084d346,
  0xee8e5385d9627ad1d3333f2656cc54cc35e66f1282f55b8fd1faa6d1d453d539abc4c24c7351e0a525253252d848bb3274b25aa0d6c64b26a0c7e2658c55b5c3,
  0x2bd5aa518a5d94ac115a60858c94c1a39fb197fb4c5f9011fa6bac572a298e55826cc16b98f054d5fe4a59efb1a714da62fe5324d33928d3609335ba531f0ab2,
  0xd62ad0e655b060a58d9f2b16231d2928e1faaca532532192d725c629aeab568c56082ee4a7b4bc568e224aa79faad112a7a64124966ab1132315faab25224d4f,
  0x202c54c456d8a2d95f695b97231cb758c1451e3224d011e266cbc638c797a9a35d3166adc284d75b90920
      ]) (by decide +kernel))
     )
     (br 87
      (chk 9 4 2 2 5 17 (p512 [
  0xb4053244c5d98f4127c62c2e2220a96acb0920acd949132dc7e8fb42cbb0513d4b613292164f90b13e7325e0ab555862adc83085d5d7b52d0184aac82b2d4ac1,
  0xb12b48fd1e9ab78487fa2e6b47c82d0c8b9334dd6e56bec930c999a867f95a4cd6f0980880ad325062976163fdf6b778a948fa020d5455d8639cc838587eaed0,
  0x522c45ba4b3305bd1d8f0b12624ccb63919a28d355c7e9a24ab12164ce9b1d2f72b2963251d6998e112d36589342c440db1169a1665ab451e165893e7d95a31c,
  0xaec898c9aba970918a8492982b4e2223278c14c942415ac56996b1116f391564f51f193335da562b51f2729b9eda6fd7fa5c88a665590b444cb6392b55ccd50e,
  0x120af1a5adcf74d18a56e028493347c99aaf5b5a4adad25fc0427dfa62a3b098b8b134c34ec6a5a831f23e7dccc8bbc42c62e2de664ae53698289b2262835bab,
  0xe90529d5aff20a2ecfb7fb146394e35d3f1d10a628fd126c75160a132cd31616b126a8e8ab9a6bd9fefd52d8aab0ff858cd20e6642cfb639afab9564cc66c251,
  0x354531d6f2224c8c564cb463d04a296af12ae3ed7555d6e7ea67058e8829facb1fa991052d5964cb244a99a1f69f82a1642d6a514cd62addfe4145d60aad2744,
  0x9978a1288c2c7d90a2228564850622c912d5bc24f15a8c72659a1115bbf58a3f4951f6a5adcc92d469a12425755063e80a16ab19a889a74525685a02f1829333,
  0x45c5a98a16e2e43bf4216c63d8ab4dd17abc442ff6327a34d8b572bf331629326a997e8bb32d0166bfc628fd8b9392cafd315fe4b5414dcfb88adc5b8fb32c
      ]) (by decide +kernel))
      (br 153
       (br 99
        (chk 8 4 2 1 4 19 (p512 [
  0x4217192d7317988fd64f142e9a2ed0b978c5608659e75f52cc19287dc2d2f44d193c65a18afb42d098eadc929ea788fb3c63a1f685a27093c65a4950b3c632cf,
  0xb612177058fa260b582afd4b85935295473345260a85a63098cac442cb15292e8c9659884c9f48fa16ad9790915a7b22519176f19290517f0b3c5139692f8eb2,
  0x82b4e5e0a142ef294c1429e0a7acc4b3a9634c2c9ad4e4ec951d216b293b1979a942627dbcc2d5e6a7cbca6a632582829b5b97a627d9ea8e8cd34e4af31a67da,
  0x26266982754a4989824d5ad1d1ea828c5a684c95ad342e4a0ad
        ]) (by decide +kernel))
        (br 148
         (chk 6 3 2 2 2 12 (p512 [
  0x1574b4f544c698a5525e69c85d9f705112a4bcd39588849e305475396494955d975b20a203053154a96b04ac9f6a494f44e5a3c63ab711d7895a62982cf
         ]) (by decide +kernel))
         (br 91
          (chk 7 3 2 2 5 12 (p512 [
  0x59690508b5d9f652d8c67cb58af11fe219052fe124065a4c4891a4cf295521e7053f4fb425823ec7d8aa96b34a0a0a52aa466963090fb8099ec111649c4d2eb9,
  0xec8b55de6fd10552de68595a3ed9257d4b5d898a9b052c4d39e6c94bc2422c3ed52c18294d84c048ea4a42e0a2b42fe168b11665a5c6bbeec614d45c2c85c152,
  0x22c79b04a0845c154b325762
          ]) (by decide +kernel))
          (chk 9 3 2 2 5 20 (p512 [
  0xa3ee3a3ec4b98a3ed1f45cff5a844d2f673fd76c91898b9ff3529679898a3f4b4653a465727dac41ee268b91345ede0f7134c5731d7e88fa32fd32c85c75e2cf,
  0x828723285d5d470798291f45dfa4c48fd9c9f21cc98da52c5e12c92be42eaea390b64e2eb15c94725c8778b2c52992929177a8c9568b516aa5b092d5c9fe3ed8,
  0x25d3e334a53d5a629612f30d3829ea4cac4c95c87fa02a542c9f78afc494fb47de6324fb858a942e2e7a90942d5751c7ea1717b7898c7d013f5091a68490142c,
  0x1167f91f5858b4c4ff698a692e7b84bcd76c910b4b4d33ec3ee127adbde6648a3b4c9a898d5cbb29e0af30aba5e0b2f29a5a9ea324d355d423058b257f8d320a,
  0xaa5bf4aea967dcbd395c84ebf424d2e47d4aad29a62aa5e212ead0b92b5a67dbf4f34645a94a34d2f016b8f10a4cbcc53e9424163e14eff24c29c5eb6fd49531,
  0x95a67dbfc84c2d3a4247921719021ca779a5e9351e0a3f67a529059a8ff8b8f345e3ad319ad75cac4ada022b4b11b48918a50a5c56c5c4c60a7ed1dfe25ca72b,
  0x53c1501475a623afd6bae53227425e3e849fe4eb4d4af3131404fd101629ae8ba5c79a6da620ad3282afa0b5b1fb315d8989dd472ed1729e1225ca5465090fd5,
  0xfb26c928fb6093a4bc9b4cb4ca711d4e84bcd4ff29c5395950573052171d5d8b56b829d77050d3465765495a66a7429e0a23e
          ]) (by decide +kernel))
         )
        )
       )
       (br 165
        (chk 9 3 2 2 4 18 (p512 [
  0x7bed479b87dbf4f50f53f612669575dc04b499ea4ca65ef31474a4ff5b9179792920ab14059a414b1cbd39788b7425e609b2ee9a304732d5e7050cd1144d8f0b,
  0xfb4733c699ae7dcf69a4d5053d6621fa7aa752d14e2c48b5a99a7f8b49fb575dcf45f8c75a5ea88ca458b32608afa6309664c15dd1e26212cf0d780a5216b096,
  0x925f897b5cbf1fa97b3ccb4b91f2728f99f6b32d8e22f4d4bccb4c498c7cbf272978d37ea5c4a60ac75893d1fa4bc4d6efb22233e1251ca3bf6323f4cf3d67a1,
  0xda61626d316c31f1a634c92c7e133da6c447a8c914ab129cc57f826e5e0d9567b1825bc4cbb176415a6cb8f96b6789ac4c53b04cf94b1c6b85ae9a979967f4c5,
  0x8bb6794117b53da631497b59614f6aefd0cf305faad182b77f8cf306531316e0b15bc4c73678fd12d42626cf5a52e26eb6bfcb3ac24d53794da5a60bb84c4c59,
  0x963472ee125e4c50fc64a849e962a3b2cb4b0660af29ca8f578b8a6982ff22e157054bb2e3e32f0520a4e9ff4d3065e26a828c5212a560bfe52d309ea8f4d7e,
  0x4bc7d7345c53662a7850b5c7e976abd1e3232d012ae8
        ]) (by decide +kernel))
        (br 105
         (chk 9 4 2 2 5 18 (p512 [
  0x8bfe264dcb0b2505256a6ab6898f52c32bb4d1c2d2ff7a8d75760b290c9282d759eb6a6cf6221e27fcc44c60b6129a60c0452af262a622954d3153164cf62f57,
  0x3a4151d52ac460b170109f67d5658a3ac51928ea033d1626098a3161280ca6563245dbfc528ff59cc5468d75c8314c749c16d241583299794d192628f55497e5,
  0x5b24a93a78ab324a50c552a029313d4954ab10c16294297849011e67e9829729632324f1294326024058b054269a4242c60aa6d1c62a333d988a732482abe8ca,
  0x66ef31054b8ff2ad8e182ff3ce6ecb8f8b14746089f2c63e9726e809f66292f6b8b8c93fc52ab264a621ae24d8e8bc169b1f97d8c0c5de56b799975b80901203,
  0x479b5cc7b38adc242c5f644982b5c04c59b88094263b2c8098b4d19662a9435d7662b068e29c82a2260b5d9707f279ae4b8b1b39674f9454654e26c9f305194c,
  0x74debe1fb053247fbccacb04829fe9c9e67fa38f39ecc47f992799455887f88705424629ecfe51c3f32c6ba4a6698aff4ae025851d444f39ed349e94e1830131,
  0xd18a4ac95d1cf3948f39ea943fece4e91f404b4a7b672cb474c95d57d414a429c978f88bd9ed2c9c15562224bbfd2f0f579a9c79a754ac11e645f36aea6e20a9,
  0x3fd1753c89a6f291e73
         ]) (by decide +kernel))
         (br 99
          (chk 8 4 2 2 4 16 (p512 [
  0x378850c94a3992899e72d3ec96c742eccb5b8a53054779c14f10b62dd565fa4ede46449bc444c7322e5a305838291324de2abab9350f658e8e67a5eabcb6230b,
  0x26fb19b20a52d94b1b1a86cbb7c7c5854d96962648ff9a94951e3a1fc97982a3a2cbb342628ab8f8aba39cc8e90965932938285598aa39fe8fadcad1fe6494a9,
  0xff1e7053c40b182b3b2b79a8689c2416252bcd3932dea78882cacff44e1220b2b44e236920ac1256a1b3eaf2916e64a2267a86444bb1fe8894a48a4d43659f62,
  0x3150595d1c97aae1fb6553535444f507b2ec8ca5b6584cbc3d4a550a6288cade623a7eab6f350df63cc4dbec419771989b3c53e0a848f33eca1bc626315059b8,
  0x24ca0a567dbfc5f9326587fa26261065748379a26ff5898a9b911232b1
          ]) (by decide +kernel))
          (chk 9 5 2 2 4 16 (p512 [
  0xbb788eb24cf10b649fecb2b4b58fd6791f64a653a1054bab50b324cb09146885c15255691362adccf3c94742c20b3131616b724a32d2f4960a62b247eb3e5af1,
  0x8a9f2ae4a56e990b755d6382a3a7ed0450626afa8e97cb5e625685c144bbfd292fa3fd2925ede3fe33091fe9d58b3467833d6e4f8592e4be562b44756f0b306c,
  0xb756d1712b5b8ee79b046598a970772de168ba572d0c97f956a394f5f0b745e0a4152e58c66c70919644c44d8c4bb05097f885983abc165242cff23e3b96e306,
  0x5391f4ba2e337171254c68e8bc2c8bb2cf3968c2add8344cf3226a708382b0449626799facf217310832c5fa82a5e32285790c933e8f1347ccbb2ebe3cc7fa62,
  0x44aac682ac57228e60bfd6f28e7fcad57192562ceff9ed0425ccfaba227988ea2256d19649e713b7845d5f67c4d2b5c9254d4b0d5c586af2b55cb43fd292ad6e,
  0x44c9799689b3d5b14e9598a172a3bccab60c144b9e6494d720ac132ccd8d733d2f5729b637f8b7ac667b24829924ea6
          ]) (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 159
     (br 143
      (chk 7 4 2 2 4 16 (p512 [
  0xd254cd4796f1ec51d6725e0a4aa3d5618a1bd261bc6b8deab92c15e2d323a1a70533cf93edfa3264b330fb26cc12d480b4d054b8d3275ae59e8e534c924d6ef3,
  0x4cb964e274b18e60a7319156a583260ab716e63a6c299f23daac23ac992864c75eb3989a56f10f12c52e6798e1ed4b55bf4898489ed1363926fb16231f4e214b,
  0x23b0b0e65fc930b9a2956b7162c789a170520a5
      ]) (by decide +kernel))
      (br 133
       (chk 8 5 2 2 4 17 (p512 [
  0x335f831334993397bd4a9cb496ce6522dc57af4ad655754a6322d3534ccab9769cb042bd7a66867af4b560c666a4057142519106cd2fc9689d568bd66ce63af1,
  0x169254e329cc740cd5baeca9a4c8b292cdcbc568c795d060a152bb3145d96e62af4414bd83a9aab17657b4e5865ec99688398e22caf5bcb6722ed2f55c80aaf5,
  0x5b2929a22c61968a52f4a6c145e99b3556882adccf20ac719abb25ea6af583192569993324d8e31d3347aae53495aab2d5babc88b06153aaade02828c70f3a6c,
  0xac32dc2a92ad25a4b56e9a97e2632d3d5822b2156872558ab397f2d3d58e4acc2aaa52d7a62cb5762bab0cb65f1102355d63bccad17e5598eb7256bb828bba5a,
  0x5f916c71475fa96bb0a75d98e4594d55d56c129231cab2ed5359e5a5ee96b714a29aae
       ]) (by decide +kernel))
       (br 121
        (chk 8 6 3 3 4 20 (p512 [
  0xda5c4c58ea2a724da6a6ba2e2618f052032b18f2f05bd2d5fa3c4e4afd0b0d1d014a656d31456299e949293f4d32532d9784a59a97cb60e2cacf89892ca6671d,
  0x2492a5b450834b656c7a3ade324bf8095f41cbf99adc4acc12ee0a2ee96254bf2dd4708d3358e5dd754b92a5b290b756d0158a5a51c314b6930d796a6a24c7ba,
  0x63c149b7f99e1455fc1c2fd5f2ee66c797c942958e4c4872ca7db1d9e4154b24a63cc68f130b162513a397d2232d51497c959e5ed5b25d7e80cac31e267f8bb6,
  0x147011d7a8f514b15f576458bf638c7133
        ]) (by decide +kernel))
        (chk 9 4 2 2 5 16 (p512 [
  0x6dfcf6405393f469a52809ff11478d31057ea12b1caed654d050bd1e2cf4b894c65372d266266870c54a57a58a5da623280a5cf1202fd67882cccd35fd9e5efb,
  0x1125aab5d95d335634711b2923a17e82d1e5a7ec05a72b07eac46bb1484b3e2634e564e4fd44444d057e8d363b5c9c9fa17f4789e9c19f2d88a56999114652ba,
  0x52612424c7525e2ab0c97c8889f2a14c6128e87ca22a14c455bf562414f1312415118499abb62d1ca39f2cf898bec4cb0c444460a8ecb4f111655911968f9789,
  0xd5164b7394b1c80866bfec6a70f65660e638b119aff33c41f0666a0a93b9d1c8e9194760239888a4d194768e0f5224c1b9c1652b7848f1212bd264b705b63962,
  0x155a662c5a61f27aaede31da38c125ec71fc4e52f310f6a598eab29697a5a4bd4b7cc259f1325ea3a02335018c8c4a5280dcd638392d4950120294c741ceb618,
  0x39115bac4caafe31c9d98a66c51f22ec58b36ab8296fa5855993052d292d2e622c633091671ae54adc3258a5db4c6296582aae4a192bb1f23f53a64b1662f10b,
  0x245d92643ab4564c978abe0c9978f687698c724c7b4dbe46b8d7314bb2f5e2ff1927ea5f1d0c982a3a5361231c58a5d5f2fc63c2536b799864b4c284ab92a626,
  0x2e5fc1d1d1352acbd2cf450ee98bf632d30fda0aba84941ab8fd4262241435de263b4e5e31c222fd55b4cb78e82adae48bf47ecb45d98309988b11e23c5fa83b,
  0x224f933c82d7c7c8c94a4f9465e21c4bd2c75e425
        ]) (by decide +kernel))
       )
      )
     )
     (br 150
      (br 103
       (chk 8 4 2 2 4 15 (p512 [
  0x9c2cfb217338494f59c2de6c85ccd6f2cebda6a88a96fd89854aba7a85a8f6a925f3a62a72f31e685aec85bc5112b6fd2167aa663d47ab24a548b067ec4e5ec7,
  0x954bd063c47ea563241e6241cb55f8c912afd9eaec204b72791d1e52e464797eb2e2e2dd2f24b6717ea5c1c979ae4d9458ea62fd89ccc2dcc5476168c8fb7e83,
  0x131ea899ae52d0b1ea7e95b138491978c5edebb216232b0bec2de16c1b39765368e2c2a6c743e6cf0b495e2097c7632fb7e8b1a32f34a48ca4af1232fd839310,
  0x4757a23a46511a5c1d0b8491d7e895d8d3d1072de1652d7af11f24b926fd8b883a7a499e6404b745d53a5c24fd9791759d0754cb2bf626287574248eacea7a13,
  0x1e72f45ca9a7b13226444f39ea02b522644d2f799f253cfb44e2efd11d59d0785a4a
       ]) (by decide +kernel))
       (br 99
        (chk 9 4 2 2 4 17 (p512 [
  0x242cfb232475192328e9f69d12f41d7e69c9612f3528439ea3e6332f2164e95a699e32524a7c8bb78c1d920a5c15771342cfb18a414f34b9f63ce16afc256f33,
  0x2641d76f134c2962644da644de37b0b73c4cb85dbdea20ef134c698d33ecbf54932f32724dede25eae5bd0778add8a20eb7adcb49f241d6f0966885be697291f,
  0xfa04f0b2172520a84c758b4709951de689b4c799921e6a53e5474997641c5ee0e60c4de2698574f152c2c89cbc5fa2634e0b6f25ef95ec5faf7078e8529f30b2,
  0xbd45eccd8394a2dca1a72a69363a8cd94498952963a23b13649f2891795bb15e30b2121e67c8f9cca6f73125465e6559276f1575758c5bcaba72a6d8e3af1859,
  0x5132b65751d2b539559f26f2862452656d11465e737ab9313e4bb1e65bd9447a3a56a759215262bccab926b71527c882c9978b3c74f92145ee26b1c145b9828e,
  0xf321279d5c126f384c74568c566c935ba2610e5bbccab24ca9dee6e56
        ]) (by decide +kernel))
        (br 87
         (chk 8 3 2 1 4 15 (p512 [
  0x4a3a7ca4a890870e6bd8b8d37ca766615789a57112aeb1c5c8ea0a44e83331a695d1d8a8095322e2eacac95a4c118a2acb1aed830509f2acab9af2b5dbe67afd,
  0x53112672569c4c658bd32cc92fd139983e62f3344e961a35862642e86bb32c4661680a274b05ca4e164064a2af0b8cd8de3070b765a56257695660a1731317a6,
  0x69cf57613e5bac2cb536664acfb0bb60c24d362c5cb3a2e09b41927572a655aecc52a68594b295b94d45d0b3248590bad85bc2e9b570a6d5e1694d2de23249ea,
  0x85bec5b9e24267a32cf1a19374650b35d5fb18cd62c4990e8f3ec479115593ebb1054f4bf88a3ac569cac52ea649849adde20cb7cb4d6316395aaa92c2cb78cb,
  0x99953a694a1cd3365d5cbf1065598a5fd2c46533b7aec0deae55c4deaf4d8e8b1927578cbc45b865b4d4b9ba32
         ]) (by decide +kernel))
         (br 153
          (chk 9 4 2 2 5 15 (p512 [
  0x9b1489a5d1712e3d8a3c2c974bc6294baca9b1744d7a5352514d89d160abb0c141e272912f80c76121e2929194f426de31335e2e1614bc4e3abb4044bbcdfab7,
  0xd43c4fd24df71945d0b4d8f942d76d729a83889d2d1d26d7626ccb226970b3dfe2692a3abb8289b42c4bc1d922aea5a0e5849b4baee2e32489901529930b1e68,
  0xec914d45de29291728f0b6590b55de645c85a4a65bc4f36490b608bd1252f68af34a42a49d5d996d597242d7af183afc79a028988c9f278bed132df1742d3e2,
  0x93ad30bb7e87eaeeb71917669cc62e25c56bc4a6a7425cabd35fa92aee2624c8ba5c8b9fa12e9f2742752e4195313495e21e284c5d1922631a334b5c8f194aee,
  0xe5e41c27c9978de452e0f0b898978e35928f4b66cd31f21fc569fa971134bc1c8f4984ecd49332cfd2aaa3d2c4eb4d3ebd8baec1e2bb8585856984a82bb1fa62,
  0xc8b90e4ec4c808d35bd293f5e63e5473ce3a13a49c1e4a4262e2f4f385b2c3c478a0cb9a389f3c44f9e7192128319a79a5e0e4647c87ca32bd849730713e84c2,
  0x11923ab3bed2513d7c98a98c5
          ]) (by decide +kernel))
          (chk 9 5 3 2 5 21 (p512 [
  0xf4da1dcb0922ab52c9f8384fb35f23d4b740519554aaa028ca566da6d5cb3a8e156a5c1c8bbe42f626aad36ae7f2262f51950e9a3054332e62465437cdbde30b,
  0x49693354ba9a522636f1fc2f582568ff4d32e2e58d672de5e262a596a4c569305564c519325736fa394b44cb920e65a5e8c9f232cf9c69074be9691286898b72,
  0x7645d2f2227996efb16e55cfd989e713a5b142de26444849f72f32432423b14bf3dc4c35eae4eaada6182699ea2acc9b38ab6b9e620ac94256f135d8ab83ca4b,
  0xa272514769aae20a6bd5e2683c44ab9a689c7489bcc64a222f5ae414d79e9e76f182ad9e683cbc50511336ae58d53958336aed3a38b7c150934c55da7319ec5d,
  0xaec889050bfab93755cbf9ea02a3c444b99b1d958d6d9c4157a648ab6bd5c2f4ab35eaf3d8991358c7d99279cf65e0abab8c19e94d2f8b8c68a9bf4c19ed5c83,
  0x5c2766213d57aab2c3f69c5e7a5955f564bf297617988494579c1c2c2cdd9cd755da679cf65e42488957359e6c11573f60a5b99279cc4ae96f430ab2f60ad789,
  0x3f8ba3a474479967e9053f6aed395bc41728e97f173350569ae68389f2dd17b1d145fc3f13a5cb2da76fa39472ae55da684a8f111ea5be1266a565856f1f27ed,
  0x5bd110b9888974f4cd2ae414f3669119ea3cfb95b4c82a2211141eae5bc14bf959f255c95aac1dda6a5b2424eae55c
          ]) (by decide +kernel))
         )
        )
       )
      )
      (br 153
       (br 139
        (chk 9 5 3 3 5 19 (p512 [
  0x924997a5baee0a3248291ab7478acc653a970ee4f96e3249a992cf212b721266a0a9f4bd2caa92e29b452753e534f943b4c1927ca5d5e609012c4c169d05facb,
  0x329aa5caf17705a5883d9c3720264905304cd4f8598ea5c2babcb0a9a735f90547421e0a8ed4c2c90e60ae5a615e8096b550b99e98f55c66a7b1f28632212931,
  0x429534c9459e95355d63a6bf56929a1264fa5e127eab452a7a4c89f00d7ac197b4c2be0a112164c15dc1482bd482b5b350958c99a2dc9f82c752e3d4b727c7aa,
  0x505788f99c8539629f07d35d0e4fa6dfa4307cbc49ace5820fa6b8b68718c7ca7dfbafbf9131e22f4a6bf4992b4b65da7c78afe63ab8fd3047e53478aa616355,
  0xc27afc2f583350f5334bf4158229a9ab04ad4d907499fde30b1354253e0974f9fef92faa3aab4d7e94d2b5694c49ab06723c43066a8ece47ca9a2c482fd23e4d,
  0x2dfa475ea44d3162a742752e3273619a530cf60d2d3e8ecd5e209d10b097aa0b07334c15faec3055e464572dc5ba7297d2d764987f2dd7e4151d22697e6c7ad2,
  0x5ea6a728cc2482a0e56882adc636092fb1a0c7ca025054d2b456c244f912c1829014147ca0a8d14d5bc263a23e84c158a465fa3fc933247123ccf3f5ea9712f5,
  0x5068f5ba5c828b3c1c8f6482cf072991e9f5e98320e38a7c8f3fd621e4418e7071636b679453fd9b1fe47a7c64d4c66a0ab15b96b5a56197d2e121557ec65052,
  0xc643993e499193895ab50978ca96b14e919274ff33d552de578ae67ebc2b8fd0bd9cc644fa0a47b24a6232c9838b915a60c150723e5e4145aac289a04b098a30,
  0xc12fcf12bc4badc7f9263267216282b25194f8a0a24f946507418a0cf45ec9fa592f194d5822c52fb188352c2559e4992e4f
        ]) (by decide +kernel))
        (br 131
         (chk 8 4 2 2 4 16 (p512 [
  0x7a7f60bc4acc26274b13109d306cf294d6164d63219b0513a94a0a66aed139283d919638f506e6395e9d3357625e63bcd961fea298ef332e9a32d7b2544e12bf,
  0x8a124145cc644ecc47aa0a584f96098ef14262679a5c808c131e0a21cc93c4609fb05658a2ad5e631665ae55324b0931c33576f18ca1622cff41482b04929ea1,
  0x9799a8ca2633d82592c6c74d5e25ed7f44d1984aec8cbcc7a93e669164155e0ff7eb24f12b2cf5d9e62ec8b8588d3c50933e27af20a2c5722e50127596172bb7,
  0x64a828c8
         ]) (by decide +kernel))
         (br 103
          (chk 8 3 2 2 4 14 (p512 [
  0xa216f1949091e28e9f30b8cd5caa9761fafb2965baee267887cadefd3c63216ab75bc7f44cbb8ed1c7fa3e85879a9b1d7da2625f1d42e324bd353d497c95e2c7,
  0x2cb712ebb065a5e124ca16f10b1255f6fd8e84f592789f62c4cb8e8182b9799f6fd42632978f8fb2ec92976ad2dc4657f5d8bfa763afd89d9c52e1616ef13ce3,
  0x2ec0f2f344d2e5dc64ff09c9fafb8cbc42ab252ecf185854e17253ec2f49d4bde6fd8c8fb4
          ]) (by decide +kernel))
          (br 91
           (chk 8 4 2 1 4 15 (p512 [
  0xcc2cc92167e9f68c8fba69053eeb763788f114755e168f92f5584c7492905306267da328590522d0b8e86590b44d4b0549492cc4c123ea2a4b4d17b82c7612c7,
  0x4d3c4a29faa6c2577054bc4c42e0a42c89a169b3ed822bcfb3c4971058592f5d9e67db0444d9a51d764bcc6132929a2eab1d6e8a98919a994d3250520b315c89,
  0x4057b4b90957b2e0a11960a029779c7ca29fe13de23258b09eab8af0b848a6d14c13fd0b578229928329655d82f1027c14c978c25765349ca6c84992788c6a8b,
  0x6092e57a8b0509779bf4f105dd4c69d768597eff32c7fcbe1269de32524a33464aec7de9e122bc4ba5e9b30aa6a8a4255d3c58224b31516ce4974ebb06e2ce93
           ]) (by decide +kernel))
           (br 101
            (chk 7 4 2 1 4 11 (p512 [
  0x731d191f22758efb5350b8ec248ea0ab3bf47ea023e4a9a7c7b3f60a2749c9557cc24fd8e9052f4c9275e62c4934047d8fd4b87357c14f343849962f93c58f1f,
  0x11928e5f931304fe63c2c85898ac58e42c0eef397b1d57928f9063afc83b3aaf0b9496
            ]) (by decide +kernel))
            (chk 9 4 2 2 5 18 (p512 [
  0x506b6387b1363da869a31cba97aff98c947aa0ac699a167be99b3192ca44f4fb82a5c6393d5865e3ee9a85c75e644c85d9c64b1c285ff2504bc4d3e80b05e2bf,
  0x624750b2bf25528aac7469c969aad1f27fa2623af344d2e3cc9b44c9295ac918182a4ab1698f92324654a64bcebf2f1a67f9f679a16c184b1c858be97aa298f0,
  0xf913e0fe69a7c9b64c74bb78a16d7097c7da67d92f85889a172f1a7257c84954a992b59234d0b0b3a954d8e89d3354d7f96785bcc9292e8e95920a8ebe569495,
  0x860a7cc942ceef1a3aec23e97a4a9d7985dbe51d1f3538c85da5ef9898464d38f9f69722c4bda65dbe464919798fb4fc75720b65db4dfe12e52c4c2e4fb89a3e,
  0x926f93243e926b3992b88f5b09369789bc50bab8c915c52e3264a0b0b4742f53e569271319a8288352cafe9cafa0b7f0b97ca0a7fd5e2679bf4af87f1fed35e,
  0x30938fade808b98989c9fa79c7c97c4eb63f6631d24a1e74b85a26192f347d0b27e5e24a8cbcd6f44c64aa5017ea9ece464245f227367163315cc4c27662ff04,
  0x9dfa23c5287c298f67f55d1978d1c25e54a7e262a5fe17285cbc64bfc64c4e1216f4f926808425f260cbe0a27501304b7a7de71f4a42b32f1ed3e4bd263f60b1,
  0x64bf47fa12b10c94e9165c5fe978994e799673f4ae94f133fe5f570f38ca52928f9535fe8e95557c7fb0a1055f9895f130fb4f8af1d2620f68ea74b989c64aba,
  0x97282c4cfb2722e479a74c140632182f327e3e20a7ca06629723e3cc8f4bc5c91e7a95e0faca02a77e87ec7c2fe8789be5e3672025894d57916498b14d89b13e,
  0x172949fa15e272f1827c9e623e8ccbd1e17af344cf947d7210f139484bd3a57
            ]) (by decide +kernel))
           )
          )
         )
        )
       )
       (br 156
        (br 142
         (chk 7 3 2 1 3 15 (p512 [
  0x9216c96391942ca1bed5e5344658eabcbd1769c2483d04227676482ee268bdcc66d7df211385abebb2331f9897319a262b55b9eb0ba6917678f933cc747e5ef1,
  0x589e6abc4d2f4ea3e32ec71928e28e8fc64fb4e8f33eec6c72262c72f44e3e3ee8ed306492f4d41e32192b1c7df6af0cf3cc4bd8e3247c3cd0b5899a33e5f1
         ]) (by decide +kernel))
         (chk 9 4 2 2 5 17 (p512 [
  0x11aa96b1f58cc5fa20efd20f3550460962514fd8fa02ff1965898e83c2d9a55ccb404594c74eb3c7f889dbd9e858b141d8e578639773560c24d309d67bc64b19,
  0x359652cb10f74769865a1667d2de24bc2669679c7d47176958933cd5b8fa5ca59651e74b55e5ecf41c3ccd38f834dff4d2670a29b8544555c68d32d55b5541ff,
  0x326624c62ef112e5be9a4c4ff88bce3e335251f2ab15ac915f7c99288ab6bd17a50557ad9253d6d2495f2f194b4c1e68596b130ff679823ce9b4b183635daae5,
  0xa12788f160844dfa60d2e4a98d1d2f8b92f44d252c4c5335172622c6aaa6897a59131634d4bd922974d4c49725ea5a9b1144dfe25efb296978bbf450563426b6,
  0xb3e4a5d1cc9c7de252e13132a6608fd4251f7c9418bb2c52d930b92abc0bb404cd7fc9612979115bc3ff0ab3ad21e23c90f4b92d1e260893057b35494f929280,
  0x3883c4df267b1e4af1212898f16b94365855d9b0144c78c2e565f55f5046591716b0b789f7630fb7e9454d4c178b1d4b8f91f17a7d8cd52d1f78cd6523c5290a,
  0xd5135143d6268590b9adbc66935859353d61260b1c899537aa6b4b9489799a2ae3e23efd8990985aee2e41d4b0a0aadfe5b9474a5931333d2b252cd1824c63ea,
  0x5bc8ba5c8b84c4d9216f110a5c4d2b88b1d177d863cad1345d25a0bf485ace1f297668fd978b742ede3e49a9270b638f9a5898c7c29ecc92e9d7ebe460c2e263,
  0x2ce839079adf49ad35925951f11f445ea9aad49abed2f4b22e8f9254c4b75951f8992f7988fa03093cd2e23f116391f08bc7d255890ecb4bc8f98f2b22e8f84f,
  0x2fac72b4c53d55716247d672c52f5daaf5f26afb22644ccd8fa0e98a5e41d0b4c4f992892b3d31
         ]) (by decide +kernel))
        )
        (br 165
         (br 87
          (chk 7 5 2 2 4 14 (p512 [
  0x92d2cb948b55154d5c46698c534cd5bc4c65a8ad38f93723eb73045560a9a9925eab49b9a7578c85663f5334c21cab2de269b9614de17474064a1459ac4e0f09,
  0xd9a665cd4a39f22b62f251ae5b919a3c4ca0889a2ef992c7c5153d8999620aab2dcc94650192ca4a6a2632d135898255e16414899f69721628f1342e22c1614f,
  0x10b19a58e2e7
          ]) (by decide +kernel))
          (br 99
           (chk 6 2 1 1 4 10 (p512 [
  0x156d3464fb41c8ca530b216b5931304a922d6e83c4c7f919899f634c98976679194c5e63056f134de8e16f131cc2c4f6d316eab2ec5356e6996b55b2e3efd
           ]) (by decide +kernel))
           (chk 9 4 2 2 5 20 (p512 [
  0x7a5ec908cc5e5e53ac4af96e0bb60971baadc649567b4b94769c4c67a2623d2f45da6fb0bb3dbe454ece5be2ea39a62b50104693f174dd7a41592d34bb2e3efd,
  0x8f324f353b4e8e13d21266aaec1698cb5cd374bc5c4bc1c4dd2579a232f808a2bfc7b1fe3da2280e4c88a5e6ba0b3116f7fd344dc5c4052e3794eab10529c9f4,
  0x2545c5656f7ca0a59c5f2325aa76622127cc1e6b1301f89bcc898f907e65c5cf392913988c11094c62725628b9204ff4d49ad3489a6e9289f3cd0f315896b2c4,
  0x69bc435d0792a5e4dc8732cfb44d2e1e6cf1ae55df22746b982d38b9e725084a9260b4d138b9f7350bb6999635c3e96e6b9e7571895aeaeb8dbe267dcc67a2c7,
  0xda3adeab8a3d367a92cc45b9aea28b792ca45bc7e264f46bca4872af1710e35cc521e0a325470fe2f2532c45d8255ccb2750166a4b1919265c7c6ba4a8ca2f2f,
  0xf130f992a5e28aacc944968a5c9733f95713a385164af345e023cd453d52f070cf1f23fe3283838738f85bac6c141c4d57a8ba524a65e83858d7109829934714,
  0x2c2d32985bcc79a5d76b707f1725e992a779a2e0c55be8f6b69819ef394a3f6745d2e4a5253343e92241aac33576678cd5c91755a5d6e4a4495614c68ed32dea,
  0x7ad4c9aadf736592f85c5c8f8ad176abc6460b2e9b9971f222ab858c15971720a5399725699171ee16ab19e19e837d92979827d8c49529b7a0c7a867ad69a98b,
  0xd7665a6f0528e9bb35fe97c64539772509f51c536224fa4a8f26f2f69882a5cbb65c7cb783f96abd13c3fb254f0b27a60a32ab8c19784fc7d0120335064c7e0a,
  0xbf17eb1305a65dbfd2f0d32ed4d2aecb30451
           ]) (by decide +kernel))
          )
         )
         (br 87
          (chk 9 4 2 2 4 19 (p512 [
  0xddfa8494a3f5374d6c6a9c648087cd6e124f5017ecac7e93ea9c1c80a7a40686a9869c06131765913153b4a9a89aac89a4c4987b30556c70ab53d3739b2e1757,
  0x546516ab27a2c53d28e94be501928b18c8f92b47cab64f501cfbf4ad9f24a55b0b97f1195a9a4f525156c529d2989885404ad5343f8bb4e12404589834354c4,
  0x13e8eab71358ca2a0aacac633470bb22eac9133d91ed37c889d8460aaaafc4462bc6564666e0d395c466b3d12e444cd95a0f017e860a9b0527b170f67e8a3927,
  0x86999325bda0a15a66bfd053e50778ca58f45117829f28c81f283ca4ad56cc5c695fb0aecada6cad9f33d89a023e5a61a689c743e569898afcac3b8f6acc95a6,
  0xaf90bb405970723e47d1710741956cb256fbb1a26b77e96320a8e91d7e88eb24b732eb6608c147505464476b6f1b1913bdc7c8f91929b1f4ada689d1c54d5a8e,
  0xee3a8088cc7d472e6a0c757623e7daa7113c5412567dc745eb06c64752b406f74d2de23a9aa6ed31976323a9288795dee8e03c4eac532c8f69ac72511eb1cae7,
  0x1d46547a698a8f8a694b1da1d8c64956d30d3529294f5f240489b24f9a6c9449577077892b4044063e8e88b9267fa257626f113fd17b1d6c58d7ac11718fa6e1,
  0x1f59e277b1054657a6295aa1856c159620b6751d354743e68e4794e8fc9492b2c56e3f371971722265865c5d1312b92d1d297c9254069b7b69a0e464a1c4d171,
  0x23f053f59244e8ec7192a38a3c15770b2a6535376997626ec756e171d0a3a9a80c952b4751f698b2a523b8c785a7b251a71f4ac69c76e623f370c18f9fec7a99,
  0x57e87133fc8087ec968e7da3e53a6ed316e
          ]) (by decide +kernel))
          (br 162
           (br 120
            (chk 8 3 2 2 4 13 (p512 [
  0x57c847deabb67ca44060a7e8fd89a2e3ecfdb78bb16182c7cfb45ca5b18c7045eaad358d7395a26bb7c84ad5765aed9e32464963a3aea84aecc72025fb3e9b1d,
  0x1c63a968e2eeca49455e268caee7af91ea6698a7d94114760d5d2f69889c1cc121260adcadb2460a0ebd5d907182b795abb34ca1c7e0a31cc119b1927a89a0f2,
  0x6495a8e2dc8940458cfd506c2a1d6e3f050c94bab6278978f95b5e6aea392556d1f898c90fc5d85eb04a50fd3f4747d2f69c5c7e98a898bd23211a9f92a6abb3,
  0xcf295410cdad94a2dd7663c7ca3a3f1319e80aca176bd9ac
            ]) (by decide +kernel))
            (br 126
             (chk 9 3 1 1 5 20 (p512 [
  0x25018b9f3350f38f91f3d9177cab71d698f957ca68978cabe60c7c5260b35183371a6afa829b97679c758e1264eaf48bb2464c044bb143263e4266e82b1df76f,
  0x723a8f8f344c8bc7479c7e3232c84d854923b474f60a45e822ce4798af90c523df33d40453afa2cf4d56e32afc7c9e911465e6405638bcdc4466ea49614dd095,
  0x658e9192b6cb4dd9e44c44e13255b421292be5a679d551122620e609952560ccd33f02acc668e3252b3cc8bb4e0255501445191e644d17445f2ad9378cb4e7b5,
  0x4ab6998f8518ecf8f8c92aca69e6d3808b71f2b491747ece256f99bb4ccf9e83e4c1959fe2d32b4dd17c98f66163ed32dccf25641582679f2c7a3dec5053734d,
  0x54d8f865c7e8ec723e3ba2e9792f63a6ecf09f4ad1dae99a2b31f3352b4158efb023c9e5b9e67332c9f5d98e594cb67cc77cc64414c765c1c89ac645cc704eaf,
  0x53453a2ef911d47d6e8bc14424b18baac3fd4745d0192a6a82a225a65e51e3a19a3bcdd4d57c7f9095257a668cd4fb063ed3069b0
             ]) (by decide +kernel))
             (chk 8 4 2 1 4 18 (p512 [
  0xa64a89b4cfb20e959ff5b226cf4dd8a0b169a27252aabdcad3726e5664a9ac651d16f62a52fba38ff41449a26cf0ff65d6c82a4a2ba3a5d9053ed1db1d363ec7,
  0x2c5f63e9ba3a80d362e3fca922ebb23a62ac44798aa717aa6c7c3e6af2997b4c2c55b8ea26929132745f4f589c14698d332d5b2512595a0f1d948a92c52b0ab2,
  0x568c1a3cacfb8c82c6b71149482afa8c9974d12627b119b90553dbc82dee3e4951f1625698a27ece7b24a8cdad7b111494ad55d5e263153526b1123e8eaae80b,
  0x4760a20af332c44de7254751f8cdbc7c96f3ec7c849976f99e894b14a12f57e14262a14bb2a5624069b254d5fe25cf926ecb1768e9e7259592516292d1ca6c04,
  0x8fd9d1723a8bafcb38b3d6d4d8fa8f0520e9792f41d968fd7c8e97a51d0725dfe8ba3e95c6489a6a8ea3e0f71150cad23e9ab2cf3
             ]) (by decide +kernel))
            )
           )
           (br 132
            (br 171
             (chk 9 6 3 3 5 17 (p512 [
  0x632b3ce52b11362053e465e6a7979254bc444f9588f14c525628ad304f994aae261fa60aac9b1674c54e23aab62cf460c04529823f19258b2c58a3a62cbe2ed3,
  0x645753e4690a549476395327d2e324f24c453a149756462a62a9588a3a7a94bcd7f11958649f2a14c4ff3cc3fe7a5f88b324ff4b95b63b14314ae98a979e87ca,
  0x988a51dd0a5499ab192897204c92624bac63232c933cc9f18e315e664a942e4abaa942629fa25d623cd4ef918a41449bc4ab605f2294c727af9b4c94638f380c,
  0x8587b2c41b65c6416f6526d2e305562fe4a42e9a336622b49b42de242d318cc4c314ab2f712314bd5885960a7cca47940494a02bf18a4057acd1297ca9b3d1f2,
  0xc745560e3cd43ad8ff4164acb196798608a722e4b052c5563cc4784aa5e49495334e6a52c5261cd566f0c54451da1b068b9bc2c2a56f58882926ab3cc9aa4b37,
  0xb109d5484b98298cae0a62ca56f0f69a849967839cc9bac4b79496767
             ]) (by decide +kernel))
             (br 174
              (chk 9 6 3 3 5 15 (p512 [
  0xd5ba8e33d1fb7855a94ad51c4dd79aaa8ea4d6c79b3cb2cbcb71e647d37ad99f6f196859e77b28e51ccf47d7b9bd358e26ea4a8f5b0f99bdbd7b26e97d35a71d,
  0x5285b1c7f8c94a4cf42d8f670f95364a7ea5634d1fc595fb78b1496534788dec1f6f350d8e17729b387ed7cb59e729a383cd714aee66797e69b1ef713097b394,
  0xb394d9baaa24cbb32498b4c9bb2e3e534f929af358e8f25182559625b8c12955a3cd9a2563b997251fe5b9e6c1079d561697be60b29638c11a6828c16153133e,
  0x8a6a86c1b1f1a34e037324ab899269cde3f6f085a8e4f219478fa5623e5ceceb721747b792914f6366eb285fbe54da3bfc60cac325853f66ea3c7da63f46287b,
  0xf5f97c444c4f35d94e6398b66e8e143399133728ebb858b3b1d8d2ecafd1cb4892d3d8e1f5315dc44a7aa70b217379486369b053c4699055255963d7c639f669,
  0xf5f463d4ebe34c315a6c74ade220a31ccf34d26a1c7d01aa8a3be5311f2a3b1e6f2528e16f2b7e88297664c7c829f747638b11057e996639631f14f2b6993d16,
  0x32ca9b04cf3c4d30f99e9fb31534588ee182b75d8b125e65be459e16c1638d3304c
              ]) (by decide +kernel))
              (chk 9 5 2 2 5 18 (p512 [
  0x2a7b01262d3d96a612579c2ccf1694b91f33d8e31d6e8baec92a3a29e321e6a725e7ad3a6cbc7fa3aad9433cc8ca5c7f9fe024755b6295fa3879ab6cf32d8f07,
  0xde3218a80b4c6784333d8f0b8ebcc928cb596b225c9e95b78d0d250b778d64acb4f5f5d8aca3e4b88eb151f9bcf5a632c6bccf27597255641f33725da65bcf49,
  0xb25cfd4ac918e94d12264a2298c2cfb1318fa6f2b21642d625dc6467c74245567dd1d8eb716763aaa1774d31c596aacf7fa6e176bd18f2512251e4a5dc2c4fc,
  0x60ade305e2aa9962b56140656334f111d78c2c85bec8fcad8f4312e4169a8c982122c133c67b2e4a8b8cf19eb4a5e56123051e28cb04cf32f2b32e6219ea994f,
  0x849c151d0ad82a3aab2b6b18f88e886c716a63a5ece24a9ea3a24cb163c7c9d33e6ecb202123173fc4c4fba393c7f1019b9767da3c97699960f965c7ccf63dac,
  0x38b8ff45d25b3b4c8290533c8992a22107179592e25c4bc142a4bb27e8eff4ac9293e31623372224bc75a633c498b4c954db9c2c67947418c6fb12ad363a3c92,
  0x14ec14441cc838ba4b2b11129ab4ab39
              ]) (by decide +kernel))
             )
            )
            (chk 8 4 2 2 5 14 (p512 [
  0x360c8e92bb5aca2b2f99291d4ad255894ed333cb1a4a44d634956267b1e3220a89c6457d1963a272b4d5e7471175899a1179eb2519959e64f43169a60c5da701,
  0x3a2e20cab09e932b6564f5310f992a228ea635f89845c4ccb6387c828d84c7131576c21788cac1e4ff7ca624c6d3130f9aa98b27b93cdc5da64f505495ab3056,
  0x244d77cc952f89996183052be326c31195889c6467a5ec18b8c92c4932c2a9cac35c9887eb17fc6498876ac8fa5bd8fbfa571318a97a6a958ffaac5da73d1838,
  0x1314bd0728229b4198c4c82a5e157134bc3eac5a71109d89c5c53e5eb7a6e88a3a4649565b3c978ab3cc8b274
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
private theorem main_closed_A : ClosedState 218 (rootRA, rootBA) :=
  (br 133
   (br 73
    (br 85
     (chk 8 4 2 2 4 19 (p512 [
  0x541d5b2123231d3d28cb12829b8c75f9d63a1ccb12fd731e25fc1ca0ae74f5d8cb264a731c7f9f3912dc5b9973d05b5e9f252a8d2221258972bb26e78cf55b15,
  0x295e315074fd7e0ff3ebd5252bd622bc4c996bf0fa7a95eb18e946c709f912f14050716a96a8278a963a294ff23b0144452c24996292d50465a9a98a0eb5928a,
  0x4a5d8bb1fe2fca3cac1c5f937177893781a747f9761463f8ff2456eb52ee1232422d6f3d1eaa378aa43e56e17e0e4653740e9e2fcbb11e51c24b58babc2dd366,
  0xcf4424e6a35bad4bf29a838f95c9fe28d7e28c894661281aec4dd035aa5a17aa34f5e27f0b75a87fa7ebb28de228cbb81a2c5f8f12dd070febd2b5761ad6a911,
  0x1012b42b501398136739f86b44
     ]) (by decide +kernel))
     (br 155
      (chk 8 3 2 2 6 18 (p512 [
  0x39f2c92b4fe5bcc94ed1e2854313ac95fbdc8199f1d4c93dcbf578b5d3501324a52645ab1f3340d362626d1eca55553f799735ec5a9325883c64aaebda2e76c7,
  0x8de22051d1162dc244f6e6a1ab2f14a909324f147e3219a3350a889f2575fabc58a5e67c92d66862d4f14d94d55d6f4592d454b719fb7a6d435fc0c3c67253c8,
  0x9e93d33537575ec28d9b4f99b2c2e9964d8f1215013cd6a0f3c5996a1896cd3c54619b730b741cb5b9ced16bf0d21f24726ca78d2b8e7ca36693d6483e56acd2,
  0x56cf366a7aa30239cd4f26d9a78943150f12a4cd1329da2ee72f1a1ac8fe97878a2ab5142cdbc8b5274b108badca51bce6cda185e9cd460b728d9b593c46696e,
  0x3c4a195799a2e2661f0779f11d6a49632cd0244e6cd2549b78898a6d6a670f53e496e7cab84648c256a1ea9db349578a2c3d5e2ad8398ef43
      ]) (by decide +kernel))
      (chk 9 4 2 2 4 17 (p512 [
  0xf17ea512d17ea57ab2466a627aac5ee27c3f94af71f2649eebf838f713ca35388d2fcf5504b512f5f91a5aa9496879a94b1668b9cbd3f7a93f2fd2f84ced8e6f,
  0xbc8c92d7ab343c5ea66bdd43151154d95a668519e6cd3c4ee2c4a305a3a8ff1cca52199a336b667658cd13e5dd36bb04dbc4fe5dafc2fcbb8499aa0ac62e334b,
  0x52a448398ea0aec2dd6fc39465d9437ba7d7e1acc711e19a7baf576638b7731557ca125d96f3dd3ebf8c8b7177171fcc741d3f078a82bf988bf32cbb31cf98cc,
  0xd2d4cdea9dbde0ebf0f54256e2ae83af47c88f5ab2cc716ee61471741c5a99ab718e849e2a5212b12123363a839ee53d0940cb522cf75b87ba647cc5d5547509,
  0xba7abe2e3cc534bc8ed0431d32428c74ee5ea716aa18cd518cd4ed16b70bd4d4c766c667e1932d4853f08b2ec9e2869dcd52d45d5e16b3b2bcfe2de7ef114358,
  0x54851150501325191e664a772d638991dd870b5989257c92d7a8c952bdc27ab62444356cb656cbe5d9095069ea30a3788f1424789eea5429fc56c85529f2474b,
  0x191627ba85f24ecb13cd12c72ddcc518ada863369e8b28ede58e5e15e4049f3dab68cb34c3c0d2f538f505f9d9369f1317ab241eb31485e292a33632334f7b8b,
  0x4e2328fd8d5312d97a0f3b1358cbfd8e3e47b9f2c90f9aba0e3dc83ad69e1ea5ac1cc945adc1d54d5ab1d5e0bea1bc509046cb59a849e2f9139276798eab519b,
  0x495f2f70a6358c5adc994d8c925b1c3c5763f85096ab7449963344fa1278ad4458f54d59a917c85a942cd5292183896996a6bd4f91f2cd11ea57b8270f67cb35,
  0x7a8ec7cb348c9ea4b5257cad4
      ]) (by decide +kernel))
     )
    )
    (br 85
     (br 138
      (chk 8 4 3 2 5 15 (p512 [
  0xa33ca9a52ada825eadc2953578983070b7789822de13171024ddeaf951a447aa06232a0ac4bf7f9371ec48a8d5e2fd36c71195a9ea16b4b1115269a94bd686d7,
  0x1d461ec8b40c849e22d4a31ad0c5196a81a3d2a45d62ad1fe32c5ea5a7a85eadc9f33e967939929474f517ea74de0627a732fc7f97e5bc245c67a5cbd439be52,
  0x4a8a6730e6af1e24452a5fd3e863d6e655c5a9a4b92863fe7a952fd4ebb0afa18c1146f1838f533cbd1e3358b8ff0f2679ccbf53a7c296b5849e24f49a94b174,
  0x179a6aeaa5c24f517e28d3d78a0616ef140cbf3ac7441c735195713a
      ]) (by decide +kernel))
      a_sub_0
     )
     (br 155
      a_sub_1
      a_sub_2
     )
    )
   )
   (br 121
    (br 154
     (br 148
      (chk 7 3 2 1 4 11 (p512 [
  0xb93a7ec725a2949d216124e46794b09c485f9325734c8533df2234c4a94cf27239be582c52769f9ae7a93f3d4f99cc949fa2612e63a270f7c913267094854acd,
  0x4cc9ea425f8bb2fc8f9ef122fdf2d328a96a127c94
      ]) (by decide +kernel))
      a_sub_3
     )
     (br 146
      (chk 9 5 2 2 4 18 (p512 [
  0xcd050f628a6d045889dd3da69fc250f464f95694d4c4a6d050f668ac97ec729dea2e75d4ad4914a98a7af52027cab46b9766998f3f45c8b8992dd7ecd43e9729,
  0x685669eaacc61f330649a6fd3d466cfe764dcff27e484b1698b166c054944e9a29a9cb3575566822edf31f0a6c249d5fa1e4249db5cf929ca795947e77552767,
  0x5a8cf2dd464c59abd9b869cdc6996f8f6749fa9f494ec6b86bb4cbb5e8c996c042029f6b97e5d9fe32f5f53bd44059a26eafc26b257e42c71a626e63c26b2f9a,
  0x2424256a2c59a67b5cc5a6cf469cd396c4fca56b9f263b4e7619b3b2764ed8e9fd7e3a53cff277972b24ef2eb72b23d63ac75f90135cb131c4e54f4994a4fccf,
  0xcff45ca5a433b5a862c248913f84ad59a4742de9a8ec0c5557ecd26ea59fec754a94629ae7fa3a35cff45d1d43c56612d3212cd5290f35e7ea0893a7f091a6cd,
  0x766d34518a3bfb0a1474b2c71666a2452d8aaa8ab28c669468f698c9678c9206c59b98e29ac94dc893e56e1a69ddc43fda667d3464d04ab6bcfc8e9217aa5a2f,
  0x5acdcff28ab88bbaca3b3b12729c9948927ce8f563936aa98af91362aa63cde1235e5a908c51ea629ed524dca92fcc
      ]) (by decide +kernel))
      a_sub_4
     )
    )
    (br 151
     (br 91
      a_sub_5
      a_sub_6
     )
     (br 139
      a_sub_7
      a_sub_8
     )
    )
   )
  )

set_option maxHeartbeats 0 in
private theorem main_closed_B : ClosedState 218 (rootRB, rootBB) :=
  (br 135
    (br 131
     (chk 8 5 3 3 4 17 (p512 [
  0x4d0962ca42f49d84c66b6f30c75d9457989d22cbb0f9a2c4cc540e8e63d3919a0ed02b114e65a94588e681afc41576a9a0684aaca0a8a9f853bce128cade531d,
  0xc74528a8cae6664b4b732460a9cb10ad275765296e41562cd0f9424fe3b96e478a5153132c516c59484f96ebb32c5b91e62b1d371765889faeccb304a782a124,
  0x22bb1ee4a496d8d06514f1324a0cb66625b63424f58884e9e30128a788a0c9d4f4c60b334f956cb40c8c88ccb68a629623166e425490b7a7ac72d464466d6466,
  0x4f5ac95b2e60296ccd3e312315474496ab2b4f130c94ae62a295f326524fca0b1c89aaca0ca65a505434cd3158adc7babe51e264b6662b73393a7e0a2e4834a6,
  0x12928e3f94f0552c89a52524ab931a3ab71326aa297acd9554c53533
     ]) (by decide +kernel))
     (br 121
      b_sub_0
      b_sub_1
     )
    )
    (br 147
     (br 125
      (chk 9 5 2 2 5 17 (p512 [
  0xeb4d3e3c48e9e266c044f59ab1286f719251521274f79489f58b4c4a60a21305476cf330f7b9d2d964cc99305030d38b9fe58d545c96b5e9f31d15265b257f2f,
  0x8a9f92efd6b87c9ff432528363905818cb0e60e6c560d0d0324d7eab1054ce3290a8a644b9c267a4f62e5756b56e3a18a64bc4f71099ea32424f79693d4ccf18,
  0x425194591f4ccf7578f34cd476395b2828cc147fcd59a34caf31c4dda72269b094063aa558b2c4b94a9ca5245cff41484ca6868f91d41482c7c41ac6c625c22d,
  0x993091e68c905ada2f1d5e9093c460879b4cf13f57a6491d52c04298c13f8d35787ebcc914bc7d3e4f49aa529ec144fc7517121828f3848cd2be3a63d344393e,
  0x5ae9f2d645afc80869a4cf71ff0152a2e648cd212a553480bfc82b26ca112ff3c5013f4c9a0909224f345e3a504aa983010c1295e6a6c6430602406831713379,
  0xf63a2e57b0416a629454d4c5b3a4cb384ea94871392f3347de6294ff11f3160a96bcd39609053f42c47e8fed6a191f170ad2c4f3829438bc84305337e96278c6,
  0x9da6ccc498aea6a3a8cc7de6d308f7ea8621cb5233471f31d232fd11999a529d105589fa4cb15e61294d54d84a32f350dfec70a125a82a64a57991e9c8fd314f,
  0x1174153f25c0fe0a8bab4f91671694fe0294a4ca4a321725ec2519b48
      ]) (by decide +kernel))
      b_sub_2
     )
     (br 129
      b_sub_3
      b_sub_4
     )
    )
   )

private theorem solve_h2 : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r hb108_hyp hr119_hyp hmid_hyp hb106_hyp hr104_hyp hb145_hyp hor h3 h15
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
  cases hc141 : r (Fin.ofNat 217 141) with
  | true =>
    apply main_closed_A c hn
    · intro x hx hbx
      rcases init_rA ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr104 | hr119 | hr141 | hr217
      · dsimp only at hr104; subst hr104; exact hr104_hyp
      · dsimp only at hr119; subst hr119; exact hr119_hyp
      · dsimp only at hr141; subst hr141; exact hc141
      · dsimp only at hr217; subst hr217; simp [c]
    · intro x hx hbx
      rcases init_bA ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb145
      · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
      · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
      · dsimp only at hb106; subst hb106; exact hb106_hyp
      · dsimp only at hb145; subst hb145; exact hb145_hyp
  | false =>
    have hr157_hyp : r (Fin.ofNat 217 157) = true := by
      rcases hor with h141_t | h157_t
      · rw [hc141] at h141_t; cases h141_t
      · exact h157_t
    apply main_closed_B c hn
    · intro x hx hbx
      rcases init_rB ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hr104 | hr119 | hr157 | hr217
      · dsimp only at hr104; subst hr104; exact hr104_hyp
      · dsimp only at hr119; subst hr119; exact hr119_hyp
      · dsimp only at hr157; subst hr157; exact hr157_hyp
      · dsimp only at hr217; subst hr217; simp [c]
    · intro x hx hbx
      rcases init_bB ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hb108_m | ⟨hlo, hhi⟩ | hb106 | hb145 | hb141
      · dsimp only at hb108_m; subst hb108_m; exact hb108_hyp
      · dsimp only at hlo hhi; simp only [c, show x < 217 by omega, dite_true]; exact hmid_hyp ⟨x, by omega⟩ hlo hhi
      · dsimp only at hb106; subst hb106; exact hb106_hyp
      · dsimp only at hb145; subst hb145; exact hb145_hyp
      · dsimp only at hb141; subst hb141; exact hc141

end OMA.W315_119_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := OMA.W315_119_H3_R1_H2.solve_h2
