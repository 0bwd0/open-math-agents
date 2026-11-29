import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `p` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof) is copied from the merged proof of the
sibling step `Green14.W_3_15.R1.H1.R1.H1.R1.H1` by Michael Siebert; the bridge lemma is
generalized to an arbitrary first red cell `p`, and the certificates below are new.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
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
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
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
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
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
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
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
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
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
def force15 (M d b : Nat) : Nat :=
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
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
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
def two15At (M u b d : Nat) : Nat :=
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
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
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
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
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
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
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
lemma tiles_one_shl218_lt (n : Nat) :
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
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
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
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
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
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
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
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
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
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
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

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR115 : Nat := 0x2000000000000000000000000081000020000000000000000000000
def rootB115 : Nat := 0x7e000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([89] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 106
(br 117
(br 134
(k 9 18 0x1173f10aa12d44b9055495ec51125192ebd14e14ea32129721253ac453aae3e4fca928cde40c8fc648c9a73916249cad1e41d2b20e9357841d1629d0a51cfc4ba131f083a5d024aabd7a11f4cd0c4c88182a3d8a830a113249c84a3076cdcfb9ca1c429262a4b145adc2d60a2d536588b72649b24d0a5f0a934d2b23b6b298a126d6e284b916e69dcc9b4654642d1d292a8a6290d1c428552e55329839be7e222b52262660ac516a3c946b92c51e34caa925264b5a8c1c8ea8f098f876a6d192728cc5c44521a3c4d2b1492568e92b5cd4511a59474264307579d4438be16f31444b147888aa2acc1d098f824e0e712851157ab450e8e0b794cad2610e4bd6c95a9c95a4c2c6728f058cad4e92adc9296a474a8c952153d0e0a464d32dc4d57225d6f4384821d8a5bcec416a2b52522de770929725162ed83c3c28e4e2c53610eb51e4af389071f67920f091352571120f3d3c92782ad483abc112559391749d1f8ca8d7249d2b2771f6990f40c4fd4e4bc1d6e9f2562af198b83c8b92aa8e4e1267729c388b64acc60e2bd256b93ba7c0fab1264a726ca649c548fa5cbed466f132859438196b7d97e7e3b517578a8c1557151173212c60a565471633584831a549921ddb438789dc644868e10e259c463acd0e3e1dcac9da88a1c5385cab32d0c7094b8465095467681216256775927f1143c7c3b9094b8426b276ced0f0f147849da4fd3650d3f4ee329f092d64e222e8e884a5676632869d9ad021e52d888a3c950990abe0ebb)
(br 125
(k 8 13 0x27ea90a154c5c5159313206176ad2e49d9ac945488bcfc49837c5d772f62913284c52e4a3a564fc949309f92aee4f05047caebe8f8a0c7c5ecc41c4798fab66a2b48b5489f23c4495b2d938968f214b2da0c7d8b1526e4167e15a648bd5dc965e283498f85dcbe6b0927a4e8875692b5c851ab48fa5ebb12f96ae4c60953391f2b093339922e45f5dcbc4a8ad254792766b1f24a5c9252a292cad773f4d829e7a29d35989733f54c444ed271394550595a4f5f47853cec4e515afcac2760b274f9392a45720a9320abb29c09f114a5054994e1114a50e9520a890a79ea7d77070ad3b57653a8e7e515354b49a89f983399d876d2535baa8c7693596ac414f119fa773d8f825ab6a04931d573390ed5ca7f2b1da60a4e15c939fa12c90fa569514fdda56cb6d4c4f96aee5f19)
(br 131
(br 118
(k 8 12 0x9f2bd1f0714650212eb7324bba491909d25e92b711da48889c67a11ec98c9195caa4bb2f17685a325493d42ca98b929496064bc8c92c1cca96492f5d9dc177638ccf6928709b2dd2d454a997856c0c3a96f2b1823c53a45d24a9479294ae1e050c55925cd255f1308ad255a1764596422c73389153ed246d989724bd3b10e2e93f3f45e32b11195795225e5a4a485c949fc645249e43caf32a572d5d81773f8c99c5252b4bcb48cc259295)
(k 9 15 0x699f44795f1327ab91191949f9467a4863aa710e53a2627d294b572b512a1773f40d0e27653250ada294b2ee5a54c8f95ed31512bd7664aa67b172323152908b4acc57a5688fa52b525290d067a18b4112a568ad69895276a58c84aa258b17968d30a51f68243ea6889e44387da488fcecf340cf450547878815255f131364a4529e4c9629a695062a94999693b2192bc4284c59092b2921746f9fc743157a2dcc58ec854e2570f4b40de53ade3aa111d9fc6406f95d2e2621f2b4853f53b149f94b9e89729d7a21e9796ae68243d1d2844fc95a530f9e94996ae56a1193150227b5137c744b95ebb27e2e16a475826d15e8793e7917a539a66292a484fa9d0b511144b04da16a9911d60a4c9f3c93c879cc13ac53490f4fcd33ebc44bd3b13f479689b09357b169631440a6e7ebb92c144866225b4939850add1934c90b154e2233d1528595369cc49894254a164c443a85a7495a89ea3303053cf58a8cc848f88b54856a3c9f5b847ab51f6989ba3f3d8cd268215f0b06f4493d5095ad305da288f3267a2bc8f9b94153b162e0c59e95a5ea2c62a56566932d087529424c95a26d7ad30d35296a509216286d1a68cd255a42d7aaf92c544e911568bb96a3a254a5c94ad0959295ac915a27c6f98a4abd1762157ab94d844af44e97b2517a96ae44b9493cab56e0c9a5cb51d24a8ea1ebd12fa48af8bab5a64bc9d9e69d11558ab49dcb413a81a8c763309))
(k 8 14 0x8f12b6985a94e8f09ccbc83699bc609a70f06b29e7249abe7a28c792bd7a102a32bc4ad26b596c142249b36a5a26c42a257b0921281a8e2ae8f9590987bb48f94189845c4e063cd3f45c96c2c4f64b0f11252e724d49ed044a9294ec961f1f1454e62e45e061163e89d92ca495d061f13788813cc409f479a742a25529c93a75031d08b22eaf9c9272a44593a4555e23c458df2f54a068226c5791f2b0fa89788aea832b464891333960c4e0ac5))))
(br 87
(br 137
(br 120
(k 8 13 0x1273392b26ca5b152779c14958c929ef64ac19cfa9b2189b12335cada61ec933cc2928b9ac939694992ab42b65a2945a9f64ac9a5c1c9083e9579ecad21242aec8d3648d394858a4ad178c9210de29d024ccac2f5024acfb3909b4093d4c8993dc8da6256b52574145e4f010a5315194587b0f68b4ad4e10790d2c828c5a0cad270f05694b159d94219d1d3a448ebb0123a94a5a9cab53217a8e95b450f3324ada2a5a8e9744ad19408aba968f0dea33ece62e4747d3a4a1292ad5a9171e75d139aeab42c9924b55b4b459db0b)
(k 9 15 0x17339232ed22f0d0c9869398290538d842049382d043160ac12164167222d522b685bbd0506b8bc1e9711099284a964876c8c28f4b48cea55ca59367b64c35de799191a4751f4aeade2727ba58a5aba95919860222c648f37493d80d2c3a63a45aa60f2126a3b4ad8c88b8590169874a0256c2c9b28e8095ad3ae8888e2ad2429a95ac926a53cad85bcc0c2ad9ac06970918a15a8b77935808498a0c951e5b1019a9de7b1019a9016283dc35de61a584843da861aef095a05a70515a959358cc06724342826f95c1483bb5530f216265014d8a50faa1202ad45882a033b29f0b10147caca387d20448e02999e90167a6c51d374e486ced614090b41d4248c3d8b52647b4dcee036f698a126446656859844ca5623c93264a1858499d45a9427d192814d90c779014d8e94648cc84c11daa185a8c0a186b25da2b494a824668e75778ad3a460a82c50c251a7b197996d1922b4f2c515a5ec66028bab83b4a7479353dcec3dcac778a724d8a14a5ea9c938ca2e1e1e739434e910d3a9e656d843bd5a102f362d04648869d5de838ef16ae979c847798ac10d61bced15a7d4d82b4f23bcc2993d877a6a7b1e63b55b0b43877a0ead3cd16a113d504b5af8a0ab4529858a26c8ea466b246909eda62943cab43c8e2b515aa19ac06971512615a585e72543d1e11eb58b524a8f828a09d52579a4e562570510e464ad4ad2701359614ac304a19c9d482a122f4ad74bcc2f57e5153526b5d56c061629699092c2dd284bcc5a89d284fa4c8889d61b0507d18cd3ae8a2a6aad28abf5a88ca8b2ba093584c04f727))
(br 133
(k 9 16 0x53c3e915a7a3b050a18a8bb455da23aed1431ee7f4f78afc4b515a494f1728ebb67e096a52f14568a8ecfd7e24b152932da591d3c4a4c54929732d2522863a8c9733f82879a4a254b94965a254b94957b45182aa98a12f495cc76430702af1990bb67624b1107d28672799112855b150833e97a648439c41ed16792527d56bc417e4dd74fa76c868a444f111978afcaa97245c8b62c863aef06f1d4bb908829c428e2a812849f8418f74707e4c8f6c9778a39d4bb0a33a932284993db25db219d93b50c389434f1de38972690654c942ed8e8bf0a19287d2ed2bb0c164f0d0bf416568c95d9095d928fd0a34ec868a0ad465464ae0a5fbc4a197e5560e0c51aeaf5d95c863a11f5d49434cbd92cdc5a90d92d6421aae8d6b50f21e52b25908a286b17cfb5d2ba1be4b5982cac5191e2d48ea1a92a64f6bf9392548416b279a852e861866e798e8accd64a4d646ad4645d892af4c22f44c9ee4ebf84c041ec990ad2d49994a4b5908b3d919254789750f351328ba4a8122a2bb2192a948a8464655da9642ed9d89923226642bd25222c998aab450d2590bb68a0519bc9c91e6140c5c4b94610562a05521e55a2b481508f31e651a0ecf52a2c5c521408818bbb450a1e4dd2b7894590a663a4344e54940cac82a2a4dd2b53e3a86a644e92b4057a4ae1a28b0156ad424c7b1328f958509515555d5653224c814ec057f259382fd0252c04255da9fc845fc9c2d6b62f4ad2d6862b4958ccd44e9352057b2523a8086156cde12e9)
(br 121
(k 9 13 0x27a12ac12828197bf493c148a9259391d1325aa4b279591d23a1c4c5a7c9490a4e62cf51987853ce24dd0c93a2f1984ba456d4b14e90a333b7491714187a2f3d05729e4693c65faef026e6b2546612314fd16b358a91926e422b53d22c9ea72bb8b9211fa46547152324d8cf2ecf31d2324d8ad1771919e5da6cf217735176fd4ac2646093a596ca59ec48632485179e87b21d5abb0b63dbbe4e2af152423a47e9e62b4509b789153c4f31d0b54991e2ba811f44949940ba41f525499e42b926952d849c14a0a4ae93dc9e57011de316562a5633d890d8c486c6cf4d88ea7a3157aa72569323247552cf4584263a7b08ed252167972a923a92a568bb148abbe962132d4a41e6031d0f228a7962c9491a4a22d259693b4662a15a7915a8ea5a71466134902e4c69727cf24b5094a9154953d4b50f17125969193e84ac657a5148ccb6122649b172a98ec857707)
(br 145
(k 9 13 0x4acbb4aa5e2557efd04ad8502256422844a5427d151a790288d6453ae440c25fb0d0b917ec506b29d471910fad90f9dcf5fa1328b0b61ae974306b93a3aa32229093b509612c24f993214c9ee1aef0c534c77d2cf62547b12a5ea2d4e20c3c676a5a543ca6c548957ea2d9e3f5091a6972136f12ba2bc4849e34b3592d12522e959689ea4b2b0f24a52b49a2bc49ea1a5c89ec5d0d4abf412b5186c244a98b215dc1ca588cd5e4243c4960f4b2ae13a26cfb5da1c84f24557e4f450e7a9ac3c8b957aec849e9179aa82fd4a830cf50d3c41f6331527e8bbf546254b5204518a5d052a5b1174a93217f172d4994093d4855b52cfa6b1432b4bf4caec2b420cf434afd327b9391549c93cbcababb2115a4d94b9d8b56793d2565324e86ab50726d32791364e91649d32bf2764187d4c9194587d1a536a38e94341c4c89b40856d5d4b45cbc4ca32474fd83883d2d5a1d49933d367908b3e87d2763256936a30d392a6a20efda0883aecf226abd8ca544d92a49c26d02bd4e8fd4cafe1301)
(k 8 14 0x6b434849de324ad2ee1a27a569ae03170809e3250bb8bcb480873092971e57721a292d849494f4359f4132635d899284d68123c7b8ec1c74a32868508cf1928ea6ea740c344190f013bc8090d103019b9de5b097a061a80aee2e3a4426b70d21aef26b0187cec274a5565d22d72723b1524224f59126b974c3e0a45d2f4145dafc93897c5d730d7e897bf49ac542fdfa4f4204794f96b358ac749a9a61a70517f1d12aad788952fdfb45035cf5053e835cf41acbf053a5020319e59e9f1cd2a5f85747c9c496b2496224f62e1e66a1ec3c92a93a09359dc3e0218a5c881749e32d1921773d52bf47e98a2d5254dc5413ebb7e90178822e94a558a69bc64a33d3d1d282cb478af6422b4a9314829252867a2d55a5eb4c80bf62b451d217654dac74d064214ec5142d38a9512ae53a84a8ae5017ec760f2b)))))
(br 92
(br 93
(br 125
(k 8 14 0x136ed1da8c92b4be1b4f06f29f2313e524df1f5188fa574514682d8cce08ba3f354bd02a32c4518a7a065e67a892912b454c582fd22e47d114d90595840a7c972964967e8783a3213e7545c4ab3c4667e8798895a5f1927f110cf95c344393e1c4c54bc5e9f2d25e858814449fc2d194d65a23225c871bd372f868b147c102654d8e643cbdfb090ca5292e1951914f4bdfa868c582a5cbe3cd2f25a7e92f86a4c43a0a4650d18b052f90da8a5c1032d3f4caa33786d42495bf495c34e912da0c153f27)
(k 9 17 0x1f48e84f9bc4f9f490a9e3f0510348ca4cbc95a78a521e8710e6f20a4aa7e2e2328725495a9c27e0a27d2a2a2f34ed0f178fbf44be1234c919a6a713ba894f13f2b968978b1a7a5c9569c5c978a3254b191c25fa48427e225893f1e6432b24258a22d3828448ee27d36b53b497c244993e4d9da445215acac2f9621f4792127b4f8a32429f3a925277214bd0e0f29f1a63ca559f4f81c34a19364261616b2b42e0a11d4f6430f29e4dc25e62549f03cc4469c867a24c9f53e1ab513ba7c244ae2292a5284bb606e91350a8cbdfb1779909212cf43517918449dc4252e53a04872428184dad4a79f97c5390f0f1194092545d0949d1d44889464da49c5f424fa1123bc9d1926cf29f22e27d6acfa1897c64878d38b8d391d748c92343da73d18a8591942e1233e071d2124e5354f45192b198bbf6ce24e43a8c9f10558c5f49d02971098e9fb1924e848a527ca72a9a68911d84a6e3e1269b16a43e2e49a5c20a974094aa722e25e9724c9b829bc34d2a4db3c8c8e925682224951f60a2056a24e6326cf29f95c04798979d9214b479c95093b50e26ca714f1da9b4ed029714e34d6a2a5da871261a67ec0cf34393e5e25a79a1c43a9c19d3b1f9093196228afd4b4f343a5e3e24ca725c81a768787885881b4e5e9da1c34e4a19e2e4b5da95033cbe0695a4c4850d849da9b678891d282a0421e7e849f419d023b4da21ce2314fd3ea5c4dad43e96a84886c246124618e767d8c8b54d9e53f07))
(br 105
(k 9 13 0x10d13695cb495885509362dd2f1d23a047936b59c9d44794f0f86bbc86843e7ae98b89714242d2f0d3e841d1f1d10e4451ee9087a1d421d5370d5a94747613031079690342c3e92153ced063a410ab14869f0d13626e5e26d9e4354947c4e7228286a068f24240a6c86a3e83a5e3a0889d56aab0de9510d2a4de5aa6c8f84b3ea2e9729e561115050a39cac4356a2d5524ad4e8f24a83a561f0509dc7e722328fced0b878a128e3a2c50595877a0f1d08f21e770f0819789758a0b2b53841cec466770f13b4bd4b4b9471d09537887a154e4bd1f4bcae2e2770f84bf410e851e6120eb0d2248ea1a792566d5a821ce689105206761cc8f5590e85538679e419e775a8812ae2e2ad4e8514120e9ed64ba4ed0b408afa1443d1340e7a5d9aa1d420ce834944251742a1c92907466128f10911f93a1f41428829ecf26f4a92508567a3f0911e4fd1f3d91343ad53623c42c53cee32434fd4486f4dc7c8ebbd464ac35c0c47e7655a9c47e7695840c7e1655c5c5053b8fc252f01)
(br 129
(k 9 16 0x13f42cc11016789f1019dd44d608f27ccf6f33d5612e51c04e985c5c5b93b778ef3f49da5719a788c92a33d426725697b18a524c3da8412e5653e1697077d3e16a39f867c04809de9f16c3898a5bcec7e98a24d6f2b24a1070da7c2cf23bc146b792c0427b19a7bf5827d18a8caba16b82c657a12e1549b479e61a0ce3a8fd3ca3cc1145889fa86836a6e02972b90525629e9fc1632fd10a3c92f0d49880bbc9ca02fd2a59efb17a86a3a0f34b9c4b723a4290d4752e9b978bd49c1d46da3c648e919869848c89325d6e859f51e485373a444a9e4d8a38cc3493926fb127074f8aaa959f09043a88959f9294742ab1197bec94a3aef2531324695ba4ce4ad070fb41ce954907389de5b92b85cfc779117d9294749b8399c83c252e3ec94a3b131f75128e85cfc86894d1e2709518873ec28652ef0a35b9df1360bb47490d829011354fc345590d1ad3e710cf86c2c445019e90120e9f8688f8ebbc808da4049f8688f27e3a9b3c850a1c9f21a88a4c20a814f96c808aba3893a3aef4990d404e985a5c2b8ef4350185a8e7e1da7142c809daef6089f13e8ec9c33e030b11d478794fa6e12b5)
(br 135
(k 8 13 0x14e4f9cc50d07779521e58a58a5c22495399ec4a84bcf467a26963b486a0277a26765b1de62952479353bcf65590529c86c244a92653b04a92dc4c5491e2d55b3d91355877aad2e3a5194948cc24b6f3096aa5da0ab2712e1f63e4994eb720e8687524e5aa909329d5223e7d29c6f4bb160a0939ec9c24e7a9287353adc26a975e897869051e6bac58084bc5ced2762ac5b25d6282a9dfb2b1fa7691d3f4f23b4b596895849053bc809d2b51fa8e91996a6b171d30923274bb52f0b)
(k 9 17 0x86bbd0105ac7e0a04793f055ac7e032b21a7492b80c2c82901438a920b1f2023ac2d1e20b1f4fbec748fd4163e11797cac90a5b0b8388fbf50716e8391f7ecac1314ae3efd83bed3e1e43bcfac107d6091d4ecfb3cbf44fa5e246fd17a9b8fc26024050727aef1f68bbf44be027da0f09799092764dbf416e77011fa8089b83cac82a027e89b1234dba44dc1e12f31058e91d4adfa05f1be0a74c74f326b018b9053cd015a88376837c06130b14724e2274a0a4644153b40b153e19c54c1d060fa3cd021e6814ab0495895cbe02799e488a0e97850a771f8299dfa088a469dbf63e9f25f01246f384bee7e27cef03e96b1f82cad0b17a2dc84af4d6414b50d7179590985c04848c5828e9414674f88299ca5a0a74a3c5ecbe02fb20a3bc9ead485c5e028490941447cc6bd0b642696fd7dbce4e9713e8e90d466123bdfa2128bc9c77a2e4257b4b23a23f095ea6c20d1d47d3f3b808969d48ea4f0529693c244bd4b84a4f018988c9de4d8bd23f1d93c04137014663a49c42a4f1926d7b0913f84a2e29d1777bf5e64b408f21612e98e8e979d3c4363a17b0980c7c96bbc25a754051e1da8ecb5df571fa869018f87547c9c418b53a9fa7688ec24ed749092d60212d5a9da87778849db6121276c641d67210a4b1d63a3a5e74f21a8ea129b37cfe1645cf327c29e4fcd57a8691f7ec2453c9b3793f2d21626c4050b195ea1a2a4ef42c77d3c1526f3aa6c21c6f4186f3a93f199691140497a47190654650242d4426b1f42e620def3a7a8447d021524e48931c7d0e5393f3b7ecfc4665a405fa8681e53f0daf88488f1be1a7510b848a17ebcc86a324663e9fa490946480af4464a17988980bf41bceb0d2bc9df6a3)))))
(br 82
(br 128
(k 9 15 0x4acfd1f73d1324ad6e9d13589889a4e9d2d65613b2585827b3b2749553cac7ec2ce616f3d3f44d6569da2624b2b5ba74b70f09945e3a4bc877e8ab4256e286a8a131d3f4938a8cee2e3bdf73d6786b3a4791d317113554cefb0ee9924a84add3a4753d42c9e93aef23a9b5ac0c314b7379de3cd361238a9e31d2f8ef12b464be185dea79d9153cd0b4393d2164dc743c9e28cbf59e3f43f65e5f15a4d9bcef23223e26174798eb1442513558593a4799dadc8588ccf51d7788ccedfacf818cf1fb2b10f0b26a4ad197e87eb3e7b3b2170916f1387a2c26e2a9389f23223e17172663a24f3520693a555a4d4849162129f23e76597e881a7c0fe7f1f5b89b11591a26819254ee4f3d24a21717425124ed254248b8c9094dc741f4799da4a84ab48a84f5191ccee2e46612fd67a8c4394625f1589881a721e4899ac4c7da2ea0a6a464894ae4b274e8939b408e794ad14448c245830a2c873690310f273ccd44591321cdb1556848d1f4abec4ae828b851cfc79275f72712339a4f097e8f32571f33c799364951795cbcb593695c841be161238fa6d3248c55e1292c2d9e2b51949de6a328222e2f138eb1c8584fe3e9b0f2c59d810e79939b49da4ea4c544ad144489530843c9d3b3ccd55a03ce2e7d96b5f5249993954485039da6e7a26c3c9d23ce5e5f24e8b9e622e4cb149b979bc4fd099d93b4fd27799193162e9f0de9789395437a6d471f12544a32484e9112a385936cf8e85f20e8face2552f2f88bb3e77631414c92b5388906b19d133b8bd4445d9e8786f2764ecba439465e8b08728cfa16c614ac25fabb)
(br 116
(k 8 15 0x3ec9d8fb3b672959e6569112de3b0b1097d833c761623b0b425e6cf2164249295a484a7bc63b0b67a8c859f62122b616cf51c9c0f6ed42485a2e7622ced3c5095589fc74558b69d0a7839e64c53b78a2d8a4949592b3ccb6559171913a4ad170b22e76aa59f0f13b4f4ad4589dbc44cc85114e827a5742e768b15b09156454589432548676ed5bc0c4ac9d2b420d9f1d10e47a7e9088ca433b87bb6164f456c544c86f8b8a143c45c859f1d838ad3b4a392c2d68f1122a929254e95a4852576919485259ecec9d8b5266564961727818ad47497a1e10b2344d9eed84b4c49c79cc525859277d92781817d1993bec5252b8aa430709992834e4258c9677039e88b3ed111f715163095689fc2c48616496073b2466993185a33097684c99f0b14e2134967c1c9fa0e8792184bce3abb)
(br 125
(k 8 13 0xef40c5dc6421e322b58e31d8a22693c9489c6431cbb438bb3cb150240c8b08b89b1d4240cc70ad51a0611e2b5171963cec1f64a4b6320da8756c9d6231c458c927ef36386d2a5768718e5d8779f4ad45ac43e8ef156c6459493be5a1de7b136549de8727c3e9be7ea398c5450a7a1e6c76290312a23c9558b1e3221d3d043b14bb40943490c92ee7a2ee5f1993842de6c70834488b3e92722c95cb52abb98bf433c7e99d2d5d84abf52d6388725a92aec92a8c3f4be778bb19c8367a2e7e0cf56b1c6389351cce67c0e271112a928b156892ab64e162519f431d1e67c9447a545d9112c58ead8584d562ad0f3638b12552f5dcb6320955dcc4639495dc65fb09)
(k 9 13 0x44d8e5d917312261e48b4664211713089a2d572545e2303034e2f0b14e92c3e3e1e6c729e8bb4c92c0c4ad3a2832545c3e26f11e65be7627703277179e9234ad3b45c5da62f3978bb20c3ca54a88bb98a644ad76a71a625577178fbf429e76859e604554f3b39cac3c6261da513154e4ad9e8b8784d9531d3f415e76b71328b921928f111148626651e27945b14459fa22d52cf8191114f1d2127e93178a6495835a168b37c5c27b1322297d2d9287a1c0a1a5c75164da163c656cf698831e7250957e88b6288ba56fd69a9c45de652c76cfe1634cfd849034fc4667e4f2070f24a5262a849fb1f9da1c449093b52a1e64a2772529c3ca56327e89562a7c3f67a90889212ad2129dc669242c95a429b34e4a20719095a2f2d789da7ecc52acf5dc1c1471d18ec97e84c9ec8b8784545064af145c3e2643c52e62c70c749e3228c8aa2e62fd798aa99279cc4a7c747995a242cf0458df4f67cfe3aa311d788ad8a898c55321e715929dac713b8c88ccb488a2e630f85828a96bc497a8f15898f12b6970713133e3a2329ec5c2c6630f9dbf5a611693c4429f5d629da9ec845098a4845a8f233d16a1a482ad6f4148455c467b1d12176856cec89c75e22168723a56aac5690b8eb3e23252163f53d9d87e9e68eb3d1621cab27a45cee8219ed323a8b0fa9d92c6606ef))))
(br 77
(br 132
(br 129
(k 8 13 0xad3ec0ca6499cfb5dc942edda5e88756ba42c55a1943b9c57648438d85930d1325e8ad26593010f39a8f319ca39b907464b09630d3a474962498b15dc943a64692c067e3ec359262edf7252da7997656ba48e95a648ad53d770d0c97993228cfb5ec065e6f21a8c9e61470d8e8e91e492a1ab1568a1c9449cbe028f23a908b7919199b85bcd649ad44ee9e9faee4a9f24a4652507174bb49da7e0f2b197c357646488c963a1624c9f5191294ed2b0d648b526455a74224812b92f24a9acdcd685af602bf)
(k 9 17 0xbf21a80b3c1d30b3797e404589d280bcd9f1525e5f8c92c63e74a1617ec989886b25f64bc5e87721c6f1bc7e024543784e84090a6b5ec057e4645e95b0167c8c80c2c5f8812c497c062b13ab8f347491a3e1de3b010f32b41bd5ac97d82ba3e67c8e03159fa8c91a163ed071f72f0ad7da1a246bd80c7e963a507095a3a02fb1f67487780c8c80c2c2b5f6146fb0755192a5ec8e031f9fa5c4c84cc063e5f9016788f8e70185864ab626404749464bab44a932c97db1c2f65e4f99e33dd233e020c997bb4296a3918cf2543252ea39dc063e484ad3245053b8f83c90b3b4d59f0189825e5e6f2268f09912ebda5c7c8095acf83b4c9aa7ea18ee19e37af480ab5d229e53c378ef5b9785f994bda1c344957a5684c9c44fa55dae903790234af43797e9997c06461da952de9fba501858bf2629489596cfc5f9490674fa569e24aa315a5eba43397e959fc8c4052e5250117a86a167e464589322c57b25233490a4ac4ee1336d5fc36df2f7d87ea54256469dc34262994a8952f64a264b1039ac541969fa9524a25c674aaf692fb0875a95a21ac909533c8ca090d4865e6f4c85192b2312e812823ee5e6f5ec063e2972f50d3b19e25e964b4edb1c8c0f38725d2517e4fa56469dc34264cf19ebd918bd27ccf79c8497a22948813249f79cfe0ebb))
(br 137
(k 8 13 0x23a64bb467c047da023250145c546483cc7e02f123a648fb3c55b2d1154b496c2dde798a0a5f1580877c2de35708b86886a3a998083261a992730514b889319cbee5a2027d28efb20a0e2ad7dcb4568ad325321928715a9950a2e2a126790ad474f22b65a9929e77a2de2c713d475322b5f653c2868e5b9933b3e84a5219db25da1267d20a9925efb10d64ad49e8932dd01324fa495152d55a0de6b0b52f8df4786e1cf22c4bd0efa3d2c314b72bced160de6b2022048b2d46f3b63b6f0ed2d4be778b1202259d47b478a319cdf4717e478ce63a4d3b03088ad5528391d4e60a1531d32454c1c8f93967c06422b47786f67c1c58867cad03050ae96b6f47837a8e3e5759f018a86f12b2ba3c4f52d64bbc2ba9980c7de21de979ac52e6a97a776f0754ed1e37d1e06d3)
(br 142
(k 9 14 0xfd17621a9963c142657663c042d474bb52e50456bb433c5aafdda711325ac05255dc1cb1a7e2ee0e17e77c64c57e851c7cfd0790d2a3aec552124aaecfe03232023a59e3a52e05ac7ccf9fc05463a4978a31e53f8fc049fa43075dbcc7797e1374cc0496a6ea3bbd4624a80afc90ba5763a48094777a8eae12e90c1d0d14f24307459da92ba447eba92c06961e4bb1dea32025f8f2b58e933d760deef2d70151a6421a629e477a8c8a9e2bf0ef908b72f49978ba69e1e277ba42fc7978c06ba8b1768294619c6f28cbb5fad67f0b0929254ed470110292a1a80c163e14262bf43ca42748ef33c92c7d47019189723c47e9280a4a6f33c5aa4b2b1324857a4959f2383b4c1163ed3d7e27c6f1ac50afc1bc379ae9e27abf769c60e3b4b516a4bddaa1111a79da7125ea1a0e27a5f94682d4483a5f21a7d261a2a32f151869e450a8cab9074e849ca56f9f838a749913a5ea244ea86a2bf9293b04b50cbc8692597a7a7925e19e7e24af11424ebb676bf246a394785a8dde276ef13a5464b2f041d6a9f2865be4a8fa58b72ae2d35f9fc967a2b2b4aa325979e49f94777a8c5e93b1d4bd4593213b571473f5aafe0303)
(k 9 14 0xb18a92f67bec33e2af31fa434fd54864a5495afce978888ce4f33a451cea64afc50992b18ac2c3ec56c1c83c04ef4590b10b48e921bced4ac1c64bbc77bee5a16b0722a83bcc2b4c920277d75165ac2c254ef4051258bee7e9713547e0223eabc064622a8c992a3cfc80a5a193151fb119fc7df63f4f123f011fa8a90178a2c265df2d0c97d86f17b393cdde80cfe16a317e8085fcac649fb0d1fa678fd4cc06463bc7790d3f6029909996a032517e265deed858324ed4ca2c4c90d5095a2fd933f1424cbf428ce93a8ed4c8e948d1156cb5f6c70998082563286bf4978fd8fc064623f0179886d3d1f0fd678ed3c4fd4b57e3f45ec063f6f0bd265d23a5e62d6033f858ed3f5152472d22a96c347ea5a2fccf4c96a17e679c496a55db2b21691c844c96a264b54f92d4357f3f8382fe570721a4650db7cbc54c519624ad8d4b5ec7c2fcb19589ad8e3e1123ea7c808bf38a144f8715fc1e7f1508ccfcbe27eb19291f23e9fac44651195a7ee9132bf3892342c91a1a95c1c88cfc91c7d2b2d7daec27dde3be1a090c952a2f491a65471f808ad3248fd05110c94c94137cac15a991e2bd3786f67c8e0ed3))))
(br 132
(br 67
(k 8 14 0x1e6c70e976a1b0315a3a65a7692f86aec2b5d23a497c360615b0315ac743e264fc63cdc5dcbdf7350569925d9c61a50d3780829ebb968bb26b0156ba5e631c4a932519ec868b556aae2615c8095a64c7c93282978eabb7dc9c6389ac3d164bccf51832ac45da547d25e8ba6aad799410a1ac5015689fb3d7b3515a5e811e02bd409933b81831cbb9681c5772f86ac49792f9aab4a0a5e4be6a4fd2f25ebb40af5f71924e25c868c95192f3f1013263ec725297aec8ca1a4ecbda48bb4aa03277dbf422d035697627ef324e464959faec58837a8a8acfc5d92f3538a22ad7d84fc4c92b435dbb487af41464758a22ad7487d112fd16a928899aab427eabc666abd80c2c1624ad3d922ed3e56e1e43c4ab26264dc67ced2f8192d4344f9761333b87bb5d242c9f08ca06762f66acf2770f8084950d97aec4bd9280d2e0ed3)
(br 57
(k 9 13 0x28c9d2765da542f51d9d855c74bda1c0c524fd5d9a60b14ecec9dc948c9a676a5607070bb4c86313e715889ab252a2629909f29ce2b113b29e1e27cbf5da55fa12e2774f4fac45da3e83a55a629f3550c3a9932f0d311e4f89f679c69e464b733e0f3b81c348791d83834e0f4b17e6793f3b13e5892a3b5325eaee4625f4720e9f818952628ea3ccf43e16e921e17a67cd52717a8f99e5fbf69641d1f43c51932cf24ebf9d8b513e2328551af483a645e8bf7ea557609d9f5327916ae921e8387ecee3e956989da4f4727c264e25bcbc5584e92a579dafc698a35e8d34cb3e062333b50c2649d7492b0f132cf13a3c8992d49d2f5464652b1f85c04405fa406160fd51a0f231324a90b3f6931f1332f5d9234ec4c89dbf52b1f63867847d1ccf9dc66064349a84faee1a9527611e4f97f0da3c94435325e92aa58bd7490d4d65e2ec8f9b57f0109f9d84eec31fa5840cec92d1cbb5f84b9324792abd275d2404bb97d264efb)
(k 9 18 0x9bb4c85d5d034fd4648d25a58d30ef0b46643010fd50e462534381c3469a065d88b1fabb34e970718ea5a7e8c91f4dd4b0ea3cd173f7ebec819764056e40458a630d246f37e887bcd030519bc9f2fe46bb8c867cdd2308b9bc342ed2b076982fd075e9e72326e31cbb8f8c728cbb91bf5f763176858bb24b0b818f308b8cc0c40c5892af38c9fabb092a64a3a5606d38385dc64fd26297b4c48e3269c0e1a17e5192b234bc5d8bb1e68b11940a2237a8e7f0b19e4b885cfd4647c79c8d8e4bd76fd7dd3c5d90113f0d8189d0bf3d8bf2068f40a8c33c8151976a705897b15518671ec6b819769f0f60bf67c0d3a22cbb539034784aa052e40cbb4f9c4202a4c554629c64a7d76638c903102a312e63892a0546fb11f4b8aba8d1f0185864bec4089528e4664c042ed6264c35fa17e8b25c80a8c28e030b21a80a0f035b8a3254518a7458634fac447d194a891b3c4f91e3392f1f51c05a73b2062549d838d0d77038692f11e4b9262ed3e1a67721aad4c9e4a09a68ca545b91f378bb56d372771f4f93b17b0b478a4ad49967a8e022031509525ca37ed545ec942566228e0292d7492c0c23e76948a325c37aee5f0d1194a9412826f06f60d654613f25588a32ed7e404f317ebb97d25f727206638bf079ac4ad8ab1d0f26e2fccf9dc0e32405570ad8ab1e1631c24d170f082afd27035b88696c1eca3a3c937dc0c4c92647b1c3d880a64de9288f33c868952c6924c9bcea4056ea39392f15b0d2829da1e2659e42c56a333b47c05a713)))
(br 137
(br 62
(k 9 17 0x23c7b4ac498ef316ea60823d26c54e96c4c8b750821e80b3d0e5ba849526423cb6933c876bbcc50e27796ea12029518a314b69360876a64b70b7316567da4c5b86f628551c59e7b0d620e7633df6314cf3d99c33e322fccf2d4e21da8f1bc9319e7b778931127b6296d3b0312a42d325082dabaa5c3d270872dd424a93216f2b49c0c259424a93249526f13c842c83779f6a112a4ad33016093947446606938b731673054eb1c42de22b4998a90bab8ef2de064851510e37c0c809f72710e37c2c3c55a79a3aef202b73c90342c1ee0678bbc3ecc6404f1378f727202b74e829f1546672ef232f306352dde93beca3c0c2de3e42d1947c0582a308a9e2bf8596e2dd1515a799e34b7782fd62568bf42c2b50e79bbd4315216629def16388f15749afc0ad3049ebf49adc0ea82a4d7e1d44347b144f53988a3a60c939784e4eb6ba3929a5894a42ed43676ef81822b01272f15e992a724c2051e438f33b478b254e49bbc414b10b26493d4eb708749883194c953b161e8b22a116a5c54879920b15192f56c7b50ce69e20d0f12ac99e88b23d5b0d7792b08f95c9c5892ba0c3e0a1da3bd424e95c3b85b4791624e8f52d3b3dd1c3b8de258a0d3d4b3d9ac12e5623e7649d4b4ecf6cf81864d3c9d29c4199256a3c4967a4ad1f0707b4ee8e22e0eef78826489b09171335d56c7c9585da28812f67251d4b4ec53cae2a4752b8185a9ed2b42e4e8f0ad4aca35a9424ca0616a8f117a4932a393b3c48e7aa385767a852bb399d92ba0c3e02d3)
(k 8 13 0x77a6a7b2ac8c93b15ac9548cf404c92b4f22f4285deed60c0c549013c47dc555a21f0d1f64cab4f24058209522a78ab616549bc1e6961e74b4a94b54bec225e6569f69996b1c455035690121ac922a3ee4ead3c8b143467ba41da755496a64a242d616445f6ad9682f6730b17b0160a8c7789ccb42fe0264c3431471135a7a5eef8a8ef78ab58e2fc86b24ad17a53c5fa9e9c9555b192a416fa2ab592ef8184d5e697886cbeb63cd07a5a4c3cca93b8f32a4ef3167a3b6323bcbd3b60ea787a2c858f140e764153d2f4548a316aa13ac367256c81a0a76cee1e3c4ed1163d88b81c359220a28e6abd16a508b544c3447a1e2b6a5a76b567cf602d3))
(k 0 0 0x0))))))))
(br 126
(br 125
(br 147
(br 82
(k 8 13 0x829e66f13539a3c10248c65014e8953a50147abcb09e646522494e946451a16ada082ba8e624c549159929452d0f74ed04a4c6602bd1ee4054116182a0227e829d1457b85f3bcca4ea44ce41485d044ec042990b47cce913989d13b0107b4ea4456505859053da055ec51ee2bca32167b9ce6e4241cc6d28e02af2324d602f747b243984f99c73579051d29f13132a1d72bb08fa0880c2d1fa592d202af27e9aa771fac8adc952b2c2f32ee0ac7)
(br 100
(k 7 11 0x54c64339eea10bf4cb1421b55494fa2773521b2521a47a4b15ac850a1c38a4c7b9d68a15b4521a56913595e929434811ee9f62abc216aa574bd2770d9281c55ead07342a866b0924a4a4f78c919051d862e226b25fc357a115436b2874bc39afc43473a2bdd8a91)
(k 9 16 0x4a8f79184abdce99ab0c3cd822458a424af5da4c24632508f32ed721eec34e824d0b4569e9ea32f32ed2a21ce912f57aec53c7b14d1974a5e911194f55ef36285092a3dd1f4eb0c3c84ae9674dc5014aae66a8115f5664a4068a0932ed2ac18a892b06160ef5257e7492b55848509d286a14a4a7a5da542855e48ab45c43b97f4943522c594a6412719488559269131c3896146522c34e849a44c721257aec7b9358f89d49b0d42126c324aaaa4427c935792224d86956089f24c26b61488aea6b61465420938ca55825d12692aaa24e3242a05720f679a044ea6e9330c0f357a4c4ee329f40ae4554564a68ca7d022329b97c9b994aaa74929394a5192fae5269162c140daad6390d5d8bb2aa55682c73e89f2ece63bc4aa130d15a4ab0439892cd51ebf48871086a151e832127b89aa3d3b251229791f79852cae971cd1e956192520b554d42eca64ad1947a54419e65da1572b12022b5014b9465d8952eca5a82a48892fe6b0139823ce6950e69911e9d2024acf3297013aa5d861029ad2446503410a7aed02525414d6030913238837a55823ccbb40d1456a02405ee225010e237ab4ae2644ca04895dd655e24a80d04558e647c92bdcc347880afc86a24bb59047a5c73859762031fac95b97a0a58cad0bf0d494a0c05ef3525e56d615553b2321a15f2b1ee82a5e77628f71de023bc5f25ec38ca0522414478cf2b0a358a7c8f8a385bcc2fa564488148e329109ad2c7bd65128cc0572bd)))
(br 132
(k 8 15 0x13729f0b2032f2924057a64c7c2b482d55018fa5c568951d465488fa17e9121c67a949b308f34bc808cf79c9479ca45e9930da58bf3246492380b3d0a2f432a447d2e46494a48c8112329202b95e9843e97e5c97a64894c2c5ca531f30d2c289198097e2531f42d92855181d56295246c31722ac9b1238f92385a1d5a7993580af52f3f0c13a875648b95e84ab0c91af52eaf0cf5bc29495b792f3f918730ad58a0a74b3e6e2b491ca456c45050e6a514ac98fb1c445298fa462a688c7c2e67e226a7234f8495623aca43ac4426c8758cd4929064d58ea525e94a464966abd568cf2f51f14a295355ecbca0892cfd415e8bd9ac8e0209ba035d434ea4357b4515b3511f80a7a8ca949ea321ce028564bdc54d0d4d69e25b5348c9ec44194bd246929ec1477aa7298f88297a528a52a6bd39d24a2c342e473808bd86d2e5ebb)
(br 97
(k 8 15 0x43523ac92320a49cacf3a2dec9189d9c9e65b10113b0d97895a9f2f29e406b28f8b9054452b13b39223018fd2ca2a5a9ca6a41e464541cd2aa7958c52542843aa462a4b89554a72651299e891748f34451541eb20ba74aa474c568a810f3a2911465529ca7450a22565114d52264c367eaf08723e2e2234f48d172b89ca3d236783a992809014a94c4ae0a445234ac88a6b014a9ec8282ea14404754a9cd39b1875404c9a5a3e3ec711145d23a785fa467e1228094564cbd4e10533cfc3250188a1b2f08f12a5c9ec9e0e2415734f33cad260855c99c9d29e1ec4960a679f9559786791a441e65f0167c0c3269e33c9ad3cce4c47b9189cc4535098a6a734e52226a62a1d924d4bd8094c9aa7264863a8b35809ee3e28a81292732329d20a33ae44d4eb0d23286b245ca1a9889ba2c065ef7)
(br 92
(k 9 16 0x48d059fc6414aed8b8a4c5d2b82cb445d4a295da08724d225090b0caf74085f58c5e0b3904ed2d3f8ba3e47c057a459f053a6c69fc5ec21431720467a2eb127ea5a06bda8cd42323da45da1767ba14544835da55022bcf7296bb498af3dc7bcad7a12af725679b1c4aaed632903ccd6964d5299f867d5452d272b2ee5a13b0513a7ba14a515b3de0a24cba52b16722c44087958a1427c938b90e52d032ed9e951ee24cbac5a8c4452d3f4a935176969ee9558881a7f25206638cf21d76957685b12b3cd353cd2c8fa7ea312b9795191c0d7a19f3f19e673dca5a7ea322280a5642de6c716333a5abb52cc4958977997653d2b46419d77074285da0657a4d8a2844ae027923e74a1a4ae02959a8793dc298af4d8ca4fe3295314314a621d393ccca47ca327ef78c9762227c7ba069305f48893508956094f23f61466225d08ba3e9f3cd2b2689f5d8bb499634fcf742a060a2449f20a7ba4c2ee0e32a1c8fa5e20b033dd264fa75da1cc6728cf71ee2229ac7d17808cf42de641656c710a41887968414cb1f11f82cac43cbccebb5283dd0a7112e27cf351cc4918a592d19e7e17dee9712eaf958af79a041e696256790f233cfd2e0ce9757883a32cf81894a336312e42cadee915ed14588809e6bda5847d3e79a02bd0913cc37a330127d7b3f51935414ed12e25681406c6bd57879a54ed1059590b79a9479a56b163886a32bd2c480a9444a56839052c632a710e225072aa654a9293ca3212527c1d1958b3e073b)
(k 9 16 0x19e5f9ee31cf756c44638cf31c91aee523dc7bab49588a644357633c4b61abb4aac47b99e133295d8cf2658eed0ed8f90b47d2e42ca321a979f876a46064bc264cb2920e97c3576bd06f858855391546455c059e2b4e94649fc0447b254622a8cc04c5119809924058aa729280a32cf818a0b149596128c62c1482a84b19cc9423e2e50433a862a2863f4914647e0a23d6319638a322a8c90153c0c4bcab819eecf05092b233392fb7aec889118f851194ad0aa40cce89ac9030f679d2cf244488c7c858f3918ad2ee3f594a8bb42c264ca928ea9dc7d462ed2b3cca12544391e4aab56227f0b4444aab52b405eec798a943ccad4c9395299221a3a6530b0c986a9c8a86554b3c2f4a52b94e6796c31e722f4c94346494ac78aa8e7e28c52ba5050bd8088caf4c5051cd62e86a32c9538e92559e7310d67aa4314bd2b8c923286a02bd0955e94ac553874a450167c56c625486cbc5fa5f2326e20b1719f370a551c8edec70bb50529095a4a1b350bba48bb96d4d3b8b82a539aca0b174566e12aa712a82aee5613741d8a86d645dafc83cf647632224651132a1a314609224acf340af52e42c8890b52b1485b1c5fa5ec91221f4951944a90e718885b80b3d520ad3ca32314ad64942748c98695c629822459e4f592650ae28c8b859011c59ec720e798b641eb24467a4660a315d2294c1324bd51a062b3f07d1d5825089d2468b8ad9ab241c4755688096d4a13d3ac714a64b167212640cacc50f24bceabd4b9534dd2f132205355e9922850152cac97a6f2339bde8aaf)))))
(br 133
(br 107
(k 9 15 0x13a949d442a4a9910d56b245ca6227e1a0ef0f1a69f92af443d1613f251733169a944295a24a5caecd3528d321a949254a5734f252cf0ab2e64a496530f0bd295763b52f1fa5a1c4a59e819a609e2f884cd4e7438785c98232a221066a812225052d2ea64ed08b9b9565ca96b20c134c4fc266a8111f94a6469a94ed0bb34c978f89899439a5c3297e1e34c974faf44597a2748b9a892a62651e652cfa5a5441da64ae1e23e815d99e252bb5080cebb4aa0454d2720ecf4aa4493a06156915e9c441d3a4ad074ab0419d295da864a45d3512e5d9a7490a7c0cbb29ed3126afb0c9429749968d39cc1c1265eabe732b5cc145293a2529929576608bb13152b4d723042664e9718245d730324a8b8892b66e95b4d3e4a4d313226f1d4a44dc957b5714a5e8a5378bd4cc9d5e4ac6097b252564ae4a9d0bd92a6295aac8e94f92a6295ae44a94b0eb4f9285cade57298792514f9289994aec50e4a98a530f0a62049d33899274f72767ba45789913249d4b2ea544cc357622c2de6ea5a87294349ba9693a7606bf)
(br 116
(k 9 16 0x1051024960a4d52558c5c5765282a6458891d0487977294c90f16e9924681a7e2de1e8b5e9032ecf776a6c679a640c7894162c3cbb22ed3958c528ca7aec13a9f23e56d3202cf928cf494558f121e656793223cab1766592d6427e4695a7e0eef187d049f9a65dbb66214195c5c7b86f4ec94ac925a0a664ea50c54097a4953226aa0cac56e7280a57255289cc95da0bd458814ccac5e8bd9ca0217b2995c968a19ca309d2560a33cc5529bca0a0a5157a24b595054a50505294de9993abc2ecde578f743d273b8bb2bcf743d364c4a89633914994c3cbba78ab2c47b95ebd1432924f0595929105acc946995e9389118257a7e9f358b92324695cd49d8bda7c945d9827ba7f3176ae46293a2049a9d51624c49a6a752062e2dc78a4e0932dccb49a5a744fcee4fe4e26f272e277a5b14854c8d3305da12f4b0cf5dd5d0f0bd9294595bdc28d322042b5325ebc4a4a034545cfd3624c9d11762a04ed0cf4ea6428c9940af55e505013b434c5eabc32b3eb676cdc678d35089bcfe8249475264cf80d143b845a4b314059eab05e99f3f19f4f4592b4c8af27cacb3e2ef1528a52f5494ac4f92615e4e52ec54097a28cd352c5ced5cc749b8891ce022874528b3f10e2c4ad202a5678bb4057b359193114f5c9554066f359393b49cb3cfc4fe8a4fd73431276097234d4a23c9f33ce61955f378e8a8c3d0120a43cb3a9ebb528815ed24588b14a8bb529015ecd64b09)
(br 134
(k 8 13 0x162648f75ec946493e28d7e2c4bd2b67bb251f170404f2972ee9651962325ee3dca32ed7e990bf2ecf7a794f888ad29ebb29e22ca39f9ef114c895588bb2645f8bfa7a7e8b5ea6c64a8aa787d264132f10eb01648459d49988d157e264649f445d9249e23457b862a04222655692a9920245de211637c5d8ac9acabc255621772920214701a59eebd14fa88bb94955acac64a315350bbac8bb177599aac44049f9aaf62eb9)
(k 9 15 0x25e7f11222a532425e53052b29482fe3a93a448eb0692888b5c750f1762958e8722252a545dafe629904c94b3163848c3c29662c725abb23ac112a82b4e93250829a65da463a4154b31cbb34d73171da3b52325d7a3b576146992c4bd9f83264aa319e78aec5253f518f15d88f10e67d65a73152834e4b052fc125a2d2e9217a6496e4fd3ced9fa8c49546a509693aa32ee9222ca39fa6e3a18a4aca52515a62929a495992d144fd7e4fe0b1d5791d17a51562176a52f65a2ce5e963459493b4e60a28d058ec5c4ea3a578bd4752b6991d10e67a94b1415772511d17a9f23b3f519254755e2bd76ed5cc1c324e631522264cf0c756b2464932c54d862a057243ccf19e8b11723e99299e63db1d4a214c54d462c444588fd15765058ea513529556424b94baf488885315321cc9aa4aaf22d0312547e8abb24a3e912224a5a4e7956b1c6391617c8b9f95ec552d650e116579764c50949d8ea528a5ca121164258e5dd9d4b351255c92552a4e11f419889acb48ba4e27caf91d0612bd052a2c4da666293c448885d4c82bd76639574122ef10ad19c7b0f71f639e54b594a86389f428c131c136c756b3ceb1d1164a88b3ac448495e41c9b2a50a4aa6426d0ac90b9929232e66241c9b2b63a93881494569d48525612bd12540e8640ca0aa67e4ec8fa2ec740c8484ac266e19f09adc9c45d8e64a833fac863a6464a3c224ad41ca29f0d64950939873112c91e4aecf22e9b91d3263e839be962772d11e21d3b4f8571cd9f4b40c8fb1c84cfecea55194b40d3f424274ea5e89d4cc9c2f612871234453222d7a14663d2d3f8e8bd84a6c3c67e324bd13a9993abd7f01))))
(br 149
(br 107
(k 9 16 0x2fd5a74cd5151430504e50255c161e22a82a849aa72ad21ee99493d2fce913b057889d2f61b5b14217e8b5691f24f174e93d4c4e913a5095a414fb490a12b62a2860b6d948569153ecf45dc14bf1024c94ae97893d22298cbce91319797f6d8697c465114c53522b2919288a630d97919475352ac769558ea229abc43b62a9aca57e05dc3ea6ed7488fb0c93304748c3a4a74359da74af60a7109b0f274a2cae1e7033582647594a0a4169e46683031d282abd273705fa760657903458af13a2fd923c54b030c14c8b74e9222bd4b27358868308793ba447d949e30fad85b10a60860c143eafd3b0302e8c182cfcbe17e1e2528ec0d7e8b24e5699260abd262a2a12b421abf568f176a6441522bd0e978a95772523a4c9925e88bd051d5280e69d1f64b290bd98a230d9785491750a147ca22649da7d22e9ba967a274bd0bd38c642967a890b74e9f42967aa182a9c49e2e878bb0c11e232942bb2ea4e521d486a64435325d17647c5d27d828117649d5e0bb290ce37d4e1e937c9271e29923eab176811165798619d7660a4e0a2849120a7993e558c117586f909761a627514e6197612ec348a066a2447d13e5585d61929435333188894c3cd321e45d1143d32bb76843e6a8aa1a17729436da5528230d022826149e6a54dda9125286cc57a4dc879a6ab15e17e1e19e3e3dbc54a950c34a9514d5110ba88a6a95408d34bce90d38ba1f3512a3ca065d9a7115291d4a46995e4bcbc47e6a94a542750a4bba57a0a57484999c949ed2b0f768971563dc3c13e7d8195e6b067111619ce1e6982eb0ced4bc7c8f9a68183d9f67e1cc789bc429ee1ea710abb12913b6527e065d86f2bea9a6af12daa7ca61e3c49557a4e0ab9)
(br 92
(k 9 16 0x18a254c54f9571718aa718a2ad2ac32024467a30e5e18e69c5c4fd8729475d2475ee53cc344418e57a4d1f2ee2e25d87354a853a2e619e497c64a7c44479018f8af15e4b974466a2809e65e29317748b8c64496962de8b0122e53d45ef1d62a045b92643d862149d0c749c5c4ab0dd227c7b98230e22b70c14469e9318278a225d16e8f83dd3f8cd3d4e4f5494e62e17657d848ca52c192a058b0510543535928d38b894a6b0d6181bd1994a0b251a65dc5c3986d1cd8e4b52ec34a834e6b1714e61892acb293e92949925514bb4d62f0d20a5dc1d0ab120a47cbb8888085dc065e749517bc745d9ee5096278c164a414d320abb5390f23a7995682c0c79b1d860cf0f3dc3dd1ec70ded306f16282a7ccebb8ba945792921ed32beb64a4546031d7b90f21e4b551a5a5c35abc20a678fb4c28a514c2974094af78b823e1e7314bad88ea474b8fa5d861cc9aa0b0f0795887940a5cf71e24147325d02af1514b95e7bc5c545ef0153af4284b125606277052552e20a9f5d92347463896d3def171258b94982a524e4bb9dc3dd2ed)
(br 97
(k 9 14 0x4ac9c2a4ea5e92aaf0d62752624d2b03049d23051e2414bd48afe4a53893d051141491a23294a891882d84bb4b105938f9445054a61e738fb148e871255161299ea0aa712a934755e0e72987809e33cbcbf4c97b45282f10768eb4910aa750945929514f4bf629234aca6070721e4463e4793521e5155ea59e8399032e8d74528a144a11e43795e6b52b1e5e24e2be8b4111f39cd463a4f114a89aa229d1324a97a475454ec0ca2abd7f0109524e40af457a968294a3a0ed5fc0c5092ac71453c54aaf3589710252abc4748bac4a94292ac7ad84a94aaf31c76a6aa08c73c60a4949594c0d26e9075103353e54240d0f1268b588245932f12210335a2d32bf62888cbc7c91140532bf165494753e92548935a2ac53a1d425e4e29c938795ef91324c52d2ec4425cb1a4eaf4086b3a9554b563354a89ac9c87a2c979d2970a2ba50248abd7b0d)
(br 87
(k 8 14 0x20a415350fa814aaec7898e12b3d91a64839414d6024565e829d2bd2024061a26ea99bd8a3147d9eb2497a0a29cbb8392f4f6021ccf1137282f137b144d5e2bb74a948c8244a72b5924c97b0d9190550494977251325297a82a9e0e41d012032f4144797a4c8bb3c526bf0815daaf3d8b91714a54d92252a092d535ec645e91764864c5cbd9ac35ef4526e54492ca60e31c7980a0a1bc80a0e931e2bd2657e2f42068a9bb145766e25e8b017b862a04bd28a78a947b92522d2628a973c57a2f5453c54a4b74c74648f9264c98684ca3d7e828649f45163a8bc049ac35ee1bc49c142ec7b37af4204f123cbd8ba948292547545176a5a0a65d327)
(k 9 14 0x23e47b14258c939a022f481324730812591f399e58b2f04996f2962c144c9825057a5254108180d158af711120a4ca525590178a4e063c57640424a80d156e73214a97bafc3152e699293c5764a5457bba444447c5e1a20511264bd8084aaed6223c9ba7d1f8289922ea0af49aa2e64c34479054f992475055bb15ee14116f1d444ea12624a9d5bc660a7d13e498f747c5c808f94461a995f8415263050258c5c9974c9c5692a1158a1265bca462c44ea2ec2525599c8b5fa556221e7bc342fd1f918753156f2912a87d0417e4ab1e0286c4532224bb080b4c78a1a37aee465ba641bd2a5885dc8d0f74a025fa2d7a254e917a2fc9f5dc1dda1bc496529bb144ec04c704cc05926391f24a98a032f629e4928915058b050929d4996397a1032504cd156f0162bdc24e064a4f12657632488a658e465017bafc7898e3b5018386293a5ec94a2c05eee98ea6c8889292ac7979278284f22ea0a3ca0cdc93c94258c239a9dee2c278c144c6a6f72224ca2e9528a78a9e3e1e30343c8f91753b4c8f93e4ede2bb8389d21e732ec264e6c7040a7d7640ca2aec2623f39b1e5e6b0de21e73978736490f47c37cbd8e7910f49e822768b5e845d3f453c5762832763a54505179394108fa5a4e64d148f941282852a51f2f9410971747b1e3af780880c0c429e30f0f1adc9c5063a80bdc416061bca0a4c49bc61e0f137cfc49c3d1622f41045d16031d7bb1443eb67b8f733a2ed3080881a79bc34d029fa289f2770f78aedd2a5)))))
(br 129
(br 107
(k 9 14 0x506324164a2e5058ecfc748999e85f1be0a4450567c9c789251354164a2fe3af14367e8b28615c939ba6c43c87bc41ed7a50c7b87cd43b97278c164a28cf12e4a18bf9ba7b011a6132bf518568ad52bc4a19e633d469d2d93f4dc518cf83bc517258b8a48a1a88bf808a313277a0c941427726cbf126ad928bf80bc4186a5988931267741e4ab98e88ba1ee912b310ee4d97e17a739889b0934eafcad8ec946184c4915fcde4b0d94d2c9a972172671eca4972c19391d44467c148ea0a8ba944a9354954af122f29a1aec4949912545d72a511621a99438a526437a75d219c6f22d2abd2b89d2644951752ae449652495194e899869175caf445d2578a1a51b24d6494acc3417d02434de990fa17ca79bde2a55d8b910d309464c5726522e2e63a89087c156e4a5322e54b3d105408b95e9922e54b1953852cc414a8b92a1c275024c853ae54b3d17a7c86522ef19a83cc3652950c9868a57883286578c95194ea8d9f3b)
(br 97
(k 6 10 0x12525e64c3419d220ea4ea1b2f45c0488a828ea5291891a45d248d2f80d9c11e918296b1234e99c8f5f91922f3974891a5e9143cc986d3c404c94545cc750d9788ea1b2f45835c8d3707)
(br 92
(k 8 13 0x10130441cce21da634d0ab10cf1a6bb8387b55d5980a9483a022dc9fb799ebd08cced59588a3284b19488141e3a2460a41c4eecab114b1d296679771127705a79f44760214acf1d2294bd809ae764145ec0423c9f9eba55607759d0259d4b0114a58c1d771721a8088ec0482329052c4a509f40512bd2d88ecfc80cbc43d013c946295052f4b74b3d91121f2909a976031720b1d558828d343a9576464948da8ea328390562a04b111283816d0ab18c88946602bd05da1f3d748508f33d80a0e2c632a59da9c8ba1e12932c45230ca529471d77892a3a7b26c33a4a23a9289ed45319199d4a24a674aaee0eed)
(k 9 13 0x868cf80899778c1324cf4dc2c4c992932ef9d8b14144062e4cafd561330d1dec15d92917650d56bf039c96962a32f2fca48d392d2e8a17e97aec51cee530722224b072b6522ed462ad7eef19e20e732765e17a9d3c5461568b246995fc063a9103156f2918a45c44ea0ce5da55624442b926b74c81473b37a6a2256e57045cecde9a8f14e6466b26a10e8b266460e24c9473b21b2f37aed7a4bc88a46ef17707768bf05197eeda486f1267917a47a8cbf92c1c638f24fd4648d7eef1461333f5f881324992f65f018ea6c4fca7c9d3b82867a6f1928a33de32525e9193b9b93b14e5d99f2378cc4316a2a091914349141b78bb33ea325a2c760e1e325063d05624dd455067b1924a8c9419ec9c33cbb51c74b19e64ecf39b90f475e21ac629ec9b6391910faca96894f556224f15dcc5de4ec51a4e43d024652778851dbe62bd12748919495277895998b149184969f2378aedd224b350ab2ecc78ad0431cf2a0c44505e263c8c6298e678cf50d3f51819f0726ce74531e5f1d09d7793d559772709b41d192b88cbc4164de9d3591953883a33172caacc94a7628a751435bc59227c8ba4af15d8792b5074643c92aab2324960ef167cee02a5))))
(br 145
(br 93
(k 8 12 0x18e495e298a951d2e4978bd4a90949c25562c75fc643b8bd848212959aa04849358ba95722328728c529315ea55e2324a0a3a84a644c5094396733d1f5184cc7ca14aa958f011da9394a3b572254a794549502bd84829d2552c7450e8a12ab163832a9573099aba44f59e19e3e33c9f7885be7b4557a123b419eb2a50cf2b29fa2ac57229453b149527a142af2fedf2517e255258495f290439065391f4acc54a2552528b3d57bc5f3070518fa4cd3e5a1d492ac49786f25a611964abd25eaba653644425e83a15a6b15c8952b444922c9107a28839c52a97af49ea5e4a84452a9b17a6fa2a655e1f2992869786b2a2aa965a298e0eb11322447113648c9562ad0f94c84ccbc554eb0758a54489322144da04997495a3a480cbd122249925e2649b7494526d46813286126a810aa308af40cb5190c24095e654aaf6130d)
(br 157
(k 9 14 0x4a51714e3e52a3985eae52e1327b2dd8e14af112a7b69c7c5c8b951963578a316353abc78c3df3070bd5192a29492af57224b1f788cf0bd57972a70d38fc944e94b5cc266a4d49ac246483c6b29528d7aaf13a52c9aa55e2324cf51a945295926aa35eae62f0110798a029290f45c62b0462aa449d8a2957256a0f4552d0e0ad6498aaf2e4579a6a59e89b06b202a75eabc5657a76ae48786b3155e33d163c47b6991963a952a26c6998ea50854b98e2d9a6b958bbc1cc4f96ca38b8cf2dd3632453b14bd1024c87894d075ea547c9321ac53b15933d19e3c44059e35d64a75e89929c45ab592a35790f4d49292a43d0ab10a31aeb24064a25ca353af5722e51f41c6494552d7a8710711f1ad2280d657a951f22b5015e85790ead64a8c6797a1c525568ad34ccf4288caf52a1ac5718e69955515471f0e24db3ceab184c342d9463bc58c35a626d8e31c6998e519722e69f3f1166998eef2b84cbbc30a2c9f852ae53ea3358a5252869730f27ea317214cb752b4d4e424398b70f31c4e867528b610d39d5d36d309d84887a3a80d5d074d89d48937514a7a0ef152a2c5e93a2f4ad4391945c5696335488c724b3f4d9094fc4953a4d5e31752a8d9ee9)
(br 165
(k 8 13 0x244ee4bb0cb7131ae9862652a2f5724764a9b1ec5c9359888ed9c9aa3a87d3e4a4742f5729ac2484c5e86e917e5699217ea325c6485ea7d2a27d734f3584cd3c9f1861734f5ec3cc95392f24e84ab44265ec90bd5ca130fad8acc3c2dc9f8884da456216ed325c9f43d7ab910f2b44a9d65230df21329f2b50f5e993098fc345ca1a878f10eec767861a757e4d425e130d11d9f97c49c5ec261a3dca75ca7c31cb97b94f0f0f25198ecfa1878972186bf4ec742943b912bd5c83baf4bf4ec26ce4e45ecc44b57b091e263c763f011da3a90d5890f34cc74c90125d0f34d7a43d4a0ae7b09f2c4fa2fd326b0d6a5939291e667c4425e2216e1ea71471712287bb572ef0a57686b7c83c90169916bd17af978a1a8e94522e7ca745f8b0c7d2529d7a1472564c361214e33da64baf57307)
(k 9 15 0x67c349bc650704aa8b074059ec324a3be328387ba64538af7baf474a02cf9bc74a089ad5c39d45559b833e6f01436bb0923a84952ae8af28c3a64a809dec734ede2643aa5c8ea125ba2c2031d4257aa3084af49928aefb7a7ed335828e9e83843a8ca2c1eded30c921301459a6425473f20e425d30f6788ecfc4267ee92ba9fc05ee4050710d9b9de34ccf83a3f45119404d614177c64a0c049fc9546405ee27f2574c746998e40480cdeba5bccf47c2bcbf35a3e28d9f373984de02f721a80b3d1f42c26f69b14a5f91d808992963e24f0911d928752f58684c066a7c85ca3ed323a2e4a598c3c2753327778b9132c724ea317a84b4caca7a3254eaf86884c050d1191325e8cf2f55b0d2729aa7b0157886a6480c5c86a030951c9c578e90b65195f0140884c9caf30d3a202bd5cbdc204a52e4be4bd39438ef15a29d0964c350157b4cd62e49719e262bd4a884c35622748533dd25b192102952fd7a4359eaf080a1a999797e265d20f6790ea18532952fe3e21b573a59ec7061a76027c9193a43168233ca59ac058ef710d679013a457c54929da25e12435014cc7c74b3d8e3a49ac05eea3076bbce94650da2887a9486a1ebd21e999884c8ea80a8cf71329aba63a26ae9162648975ec3612d34d867c2497b1c8ca1a4c4e91e263c0464c359f6320231dd219f092be1b5721a67c3c474c75f9094750f74884a7442a72c780bdd175b))))
(br 121
(k 9 13 0x414a502e52260c742e5773b978f793d243c55e3dd56255762eca292f2ae3af7adc5c94892c74c355a760a5a2c74c31252e63a888489031d10b112da6c24a9b8ea2e21d86ab7b91d45d293c4829050cf1752ae5771f067972a32be4a8c84fa8caf8b8c31054a5113e89b275294ca8e3e2ad191571f13b92abc949024e84cc7d9212a9f09e1ed3ea55c899424a5c959ea393b5ca59092128ad04519ef1da490926e518ab7bc744dd33119f92530c52d594496b7bc266a17a40c7463a8b09052c263b4929693884a24ad1129d8ea2b359782742863b259fa8c78972bb12518b498e84e956c39abde3e28c44b1c43986f709b9e2d79fa2c6391f7baac25c8b3ba7a30cd79c8529726b9bc93a3d120d6a34f85f125475729f093a94b645a3def4b0c706f52ae65e49d3e294a2a4e95578b98faee2f010a3a598e5d85da8463977018e829572bb1725254ac78c92931e2a4bca597640533110c758d7624a91294949f69715058aed3b3ea4b1915918e6b33e7627b6b14ac755894b3c112bd35a5e9631c52ae57709938b5929ada8c5caee3e49c2e5461130917ab94bd2c27d221bd4a57891286af9488113537a94b15caee2e4a4b9122529295cd2c629562b54b63888b14a55ca1c558c5102bb9485dc2488a958e2629ec45350bb295ca548c93d4c519496125293b4d93d13731465295cac61eef)
(br 105
(br 157
(k 9 14 0x52cc6baa48b931c8e8b794d269ee9404648b117a58cc69e3a4b12545890264d6e130d14180a1a4c5014348613329434b95d85ca1b2f0deb753b5c43852984853d93916274a14864a4326528ca3d4e109869732d4a40df294c93152ba45cac576ef0af0a597b5c25c5295687b7bbcae21a65192458b6abcf464916294b12d91dabc642c50a6285cba54a5326e5ca1b2f0de57a8d4e2145e889648a340abcb9067b78a59ebbc579353b5225c832a32732729aa04b109f4e66a8ebc54ae90955e9930167814a876bc643c5194a8b958895295452e67aef03c503354ac0443840be4bd4a9630d5dc5c3ca0a518c93b5051624aa020c2bd3261a9117a82885588ed4a9ce120c537992990bd2c4de64c945e880af4de202bd4099309162ed4d83389ec24f67927a8c90f2ee6278a5433ac41ec673c878d652a11e9124af182b154a18a8e8959aa0a8109528cc22029528c4a9464b26cdebd176518ce2156eb122e8486723d8aa55c87b25c2f62a2644c922bd1e2c99292f5653d529e44b8bd264ed338993b4f69513d4648c8fb614092225295275827887d1bca75cc148e8b91f60a76932214ad6487b1025c9157899d4a18c929327b1024e9e22764a5b4fa8daf1f)
(k 8 12 0x64c342ed01a09ae1af414145d90d6486f17ab9435af2f9292513639d1452ae467cdc1ce4a33e6ef90d74e9733f8ec1c94901889da54d115290544488a0abb4057221a64cbc39a1b2984826537011014883dd3d72575254dcfc28525a2847a957262a03498e8c93b42e4f654d0d2e52ebd146274ab2e6931d056945222046f1ed2b2927a15691304f1929494fd73056bc7c5897a5589aa06022c4a55d8b915b494f4e91622c4ad9a89f1bd7a64c345d9930705c90e39bbc5c8e6cf9ac061214a9bba427e6f0109d2052229ca29bd4a274a539973078e8ef4bca329c3c50a51832a1c429bd7a0f192a64a528d926b10e172a52022b64a9ea64debb2adaf17))
(k 0 0 0x0))))))))
(br 118
(br 116
(br 129
(k 9 14 0x24abd0d38aa4a8f08f5697a50d6d34d6b292a2339ee69aac56b1c03ad2552d134e2a16e85b444e5a2d32ee4a3bc5a86f3bcca9d13d879deab28f379085ecbd2b17a265a67306723da27784ecbd85a2d6e4ed1169cdc858915b83dcfc8f699deab98a946095a4ee1e11eab25e2765625f0d2ad5a2534787b444ba564355a8788f7baf5364c45bc845588b5b90f54b4413a6f2dc964bc47cde22d3529474bd0f04bcac82d1e5e28ea5ca61ed10b782a2a1a2ab4a64a1deab9ab05231308b4d96e10b455489baac2a54afb1525e855aa54b2b338b52849789731c5099e561bc21a3c5099e8e9b14a50adc4e468903458a854657458692b28b4790aa4ea2a4226752533f4ad6e4f12b5b9368f48b0c1523066b2b89860cd62e15741ea32309da2a6a0ea4ec14b59c875144a1a8cae1a07533aec338eaa8a8b2304a8933aaa4ce4ea7b2b0ef4a9453acc62217d350289d4b547a1e9b13a43505514eab712a275073a89d304caef9485093a771224993a652563dc9d3069f0b10b3ba7a216911134ea4e56b71621b54210ebb12f57cea91a89ee17c8f43d3a9b92ae44dd3e26f3542c5b87331c673a86755d1c638d34797f3b2764ec1d5565cd1ddf1309f85c5e624d51528a82c4428a8aa96753d937471325290e31d36ad0ea8296a8a88786aee5e4bc31ceaef25ebb2862ae6e9f9089f2ec378732e53e5fa6c21c999793ed317217a679bc2e4709)
(br 123
(k 8 13 0x10945c52e622a50f8e91923217e8131e6b5b2874b12a5ca929b84c8c4948ca463a435732b2220ab52cc632fb24a25643d4b22ea4ce69f255c827c8f68a94b9989454845fa333526a8ccdc4f97f3184895a44a50733a956c114552d0a5495ebf12b3aae63b0b12e1dc879b92513729464989352d44da154594ab51d2325c941a2a5b2b4787b4749aa52ad578a2d1d1d15a4e89551d74a182ae6a911a69d3dd2c15a8ea6cca12243cd443b4ca1a6d42850a8c66564866a96aa59e172868aba0c952b2832d25625d3613741428b7a5ca61f13)
(br 135
(k 8 13 0x4bc9791e52447bbd564658f0911d4794e5b96267c345c85dae443576d721a77c760e4344d8b931c439370d5dd0cd384c8c5d99e0cf2ee8669c144a8b7176d382ca44aa4b0d6b92d43424ccf2ed361d44b8ea935b8932eccf54c15732b24a9692b6092b15e9b2864be125b2328b4089789333e5b091530525a22c9b9788ca9ccf9ddbd3a10b2513648cb4464d324ccf96c255619e9b1268b122344cf4d8429dccf69c165225c548cf4dd242dca982cac5065a94bbd724a4287052da7497c243d8cf4dabc5b9a28b06133e76d386c4c424d7909392333b8e8d10ead79285044ed0e4a95b5d092321ccc1a184894a4eb464b1d5591515f2127288a329081d5a29111657a04959599ca764ad70e690c26a64252b14b1d0a7b057657c95730b)
(k 9 14 0x34c2dcb7b4daf1309b19ea93be4625c33e3a2e5af4b89897958b90cf5ccad770711744d2e4643bd46b99f8a9222ef4655e03ab3d5277c45174658e2bc3be222a60eb95dbec8984ed5e63c65132edf611d519315da6c95a3a4fd46204204cf4f3bca2cfd762745f0de2a4bb2fcfc9f69a942fd0d5d89f69b5c9293b4e93b868b528e5d9968a2750d47432d167eaf85c8491a2616e5199e35d5e2534735c67cada7138284b8a95dcac3bd5f1383861a5c67855aa5873f252bb0c109567aa586c726e89856b3c5388167aa5199dabdf6146c10c1a2a1abb156276bb52cfc3062e45e6a48468a96765150d9f9199babc1bc3790f3f1029f2228f52886a6e9f6b88123d3757b4e171513d43457cdc3bcae538a510d41ab59f3b6986bcb48c936af0912b4d77799e1aeef4b8ad35d5f4b262968af33e6e4bc4da768f4dc4d522aba38ab6b8cf1329d99e8f26233e6aab25f0d56b4e26464a5a322f5369727e1c5194f84cb5c9b5f8734d48ac659ea32324d8ad15a9b67b1c97a0e07ba7c352f9a90d13e254b94ddbc21ce33fa19431065389f4ac34c78caec4c9762422ee9299978bb4f8912149ba9448ab59ed39185e973351824857aaf1de5f9313bd2e17b354dd5f4b17e4e97221d162e52e2872117b1923a8ccdd5f3f149a78bd779433bc48e863be333f4083ac7572bb26a1569f23e62232730e64399d1723caf9bb4e1709))))
(br 131
(br 117
(br 133
(k 8 12 0x17e60d244dd7f0d8ea620ad2861abf15e4f97ebd92d149d898a765151d9bafd16233370a34091e86c955f1511e8f8b14148ba7ea214b5255351c9505608436972521a45c5d503534364aa30bd2e4c192c155f390bf9b90512abd789052f57255c494b98fd2e2e0a55ca8cb11729bd2c9bc542662a27c8f2654af168cb4ac89cc363e12af10a4ac2a39c976b9968a55d44187538878ced2b55416321a29d16e4cc343a9454dd0d4cafe3b3f)
(br 140
(k 7 11 0x4a494c7c5797e82cdc24cbb87838aee5a9ccbc29cbb87a2a2e6733b0b9a18b99d9292732f14658cee924ecaacbc53c3c2e65f39a9b443c4bb9684bd4a82d8c5ccec92d4e731723e17f1d4a505a19059b91f43cb79dc34aaa4a2c4ad2941d4a551ae672494a5255e218664a5451a95055487529495094a1d0d27d2a7121aad5d89b9054f54f5f25292d5c538c994832a4ca79ed4d0b3f)
(k 9 15 0x1111322ed0f294741a2992f4ee4450f2f16210a48c350e21a8710f4b25a9527c7c4148353882af482a64ee43c3c1a24a95c634c97a2649d41850ca44ac450ebf129474ae2543a96a4ad250d8f8c353a3c14e5cad62282a3a9f2621d50f94a4a818bf13e82905588b6cc57e7117a5fc4c4f89f6497a2a2992f57f250b5264de4f85d932575fa54b995840d1506194ad532bf15a1d46f4a8954b8949d55e2b4955ab243895a8a897252758f91f87a4abd050a063a979e25c88797e7121e2d57e57a6652bba4823b438789957aec589371172b4cafc87a5698a4a4960a47cbf20b0f94af61a9b087a7f3d4e65634449ae423eaa186f12e67b2b28b1f88845a3f491414792b78b462a24cc33241f4913890aa108f49ae45f842a0c899d68a24e2ad1948274e242a84ad12652b463a54478ac4a8a22bf2229cc143a9394c93f8b93951475888d12c6771f088a657f1d09fa15422fd6a0ea489773f1770f82ca61aa91259d85cc4cea2fe521173f8283a8c93ecc4a11e2ad20a528eab9b89154752912950cf48acc44a53956551608a1282a8a757f2524ab93689d2b44ae0a8ea533d20ab9548a2a2b3112eb90a2a2cca5c88540d3b255e83c65b1328a1730587ca44c8ad304ea52839a868b1d0733e9124785fab517151125458240cb7a1e732529dbc53a1c440cad38d44c13c51725a481be7e4fa8cb121e9f93b928459273f95c14948ad9b878a744293aa192afe1ab7)))
(br 129
(k 9 15 0x4c45f99f2913b4ac3aaee8a5aae49d977090d122675214fa1a34514b51a2755488752d5731d06737a1e274b52e48708b92ac51e21286a2a9295c4f9ad7a5441154acbd0f949e26721a434de4fc25924a44bc34b910f0f1729f5d898a3a5710a2764a1cc813c49d389ac9305a95ce2212574c90a3c4cebb5fa6c51467cae264bc4a96b3d5c861cac33e8a33ea323868d125ec344e2a16acf0b53890a4a8675fb0c19e673d8bf22ac92d5362fc8ab45171394886b0cb9172344b9a89554e917130d13788b67a8c22d86bf8eaa4479134b8e64982f53b1317aa33d85fc745fc24948bf3ab0c9784997e655165643e97134584cac4a3126bf4d813d1e28cb99f92987d1c14465458a33da9e76b7045511b1a6e624c4a293b2513a608c145937298982759e5fcec67a2c86aec6493b5fa6e3a51d13444516221225dcc62a2b4bb86cbc132bf9dc744ed4221c8e4ece65645f993572775586ca61226c329427b11d339093daed72ef)
(k 9 15 0x17e658a8d7126c354cac4ee32fb06f3c54a43c2c1865cade562e5f620ab98588b3046893b2d16e77c2460895c156e84ae696970bf152cf9d842692cf4d878b5ca497286c24193095f878d259e9b0b996aa4efa5822aa74797f3b0ef92931848cf9686bafde34b8985fa6c8cae5f627660c544f9df2d1821731f4c5e2173314749f2fc5cbbe5b4b23a21d733f85a8c1533b0a32559e9b04c95b4967952514b977d2e461ec4ee2a779528b1153c592454f15ea6c648f64c95a0b9344f72d5492d77d2e2633c8aaa5197d814260d245fb463a56513145408d186d2e4b1528a8e949ac91708f3c59349899252b2a2a3b4903eb04c992972efa58d1464518f6b99fcb616af1de5f8af3289b2bd095094914b25152859de5794984a84e61ae950d719e5fa6e57151554ac265258cd72bc4a84a8e34ba1897d8e33098690b09b2a64685d2407198a1d3b85cfc4f99f2b3bc2c495a487186c25724648c945548a34d845d2696cf28a4aabc255ae2e45fb5d520e2cf0e2bf4dcac12a9f2fe6220a43a7d721732d57c2de2bb02c67673043c261abb0b949562276cf2925461abb4aa6c4a4b99e8b996a3a16b4927b5186aa42e54b22d4eef918972967b067949262647b67a6c78852cfab71538caf454b454e49a2e2620af121a305392ee0ab910a21a632f5621cc8b4a8274e645adc45aa433a6e0ac31e22c44a4f1a4c14e22de4a12e4997667a6c22c739495186aa52a1c4b75cb5c2dc94952a745c4e570f)))
(br 146
(br 129
(k 9 16 0x95d454b0b6559d74309d0fa8b499eeb71ee3dc4994b7ba763a28d929b14650c50d45822a3354e82c53a7ba3d3657c4ac9e33cbc127514ec3d6eb917a5c895a76cf3ad3a518913ad5a15a6499f130a3274ee27512b909f5dbae8611eb926eeb8584f91e91214a30c92ee5e264a35f885af51e8b1464795a87a74a7a56142bf8ebdd3643c87d0d2b4dc61905276b1488eb51cfc3ac915e913568649f4ad58a2c2fe3a4fd8608b49d7d2f43e2655c51a0b3f15982c3dd69d11d899132e656f75b94f1ef1d0ad23c878cf56a149d3e8b723d231369c34246966189faedd62757223c2665ec908f4e8ce9325ebb256f74dbec5182aea3134889117a499629d5c887a9dd609d33cbc6f2fc28e3b6f10a214ce2fd3a9327295bdd363049d3dc671bca19515666e3ad1dab8a50b19cae51da7a3c8eafc4e9828e94375c3e16214a32168b12f56a56f716221542c32e42168526e89a2c9e22d6242d464e52b7ba944584f43e2627f3b44e0a4fd464ad137ba456e12f43e269112f359ee9b03393d0f1e2639bd3256858ced135b9053dd1ea569b442eda62b5211365dcc54a1a660a454f26cbf1294459ead2530f12260853ced4b45b262614f2b5224dcbc4599e5155753da71309d6399ea309d4dafe3aef)
(br 125
(k 8 12 0xa389b5f8916085fa6d925c8b99fa8c5182b62b45778ef2b47d0ef8ad54648ef6095a51ce696af1194168e216914ae962333b4c67226c85a952b09957885a6536c99088fa167795f42c51c6676a52162b68aaf30e2ac70ef17f0b5785ea4697a6e62bb05a65f0d1174dd5f0ba284be1a9b28e4f97f0b988a5d1e26f714641489b24e20cf4717f2b0c957cdc2ee0a2ee232f2429ac7d360af5dc5c90cbc51cfe32eb)
(br 133
(k 9 14 0xd13bc899a2af0d19cb1c57a628996f6bb4c27da229427d82444f6af262a3778d12bdaf4b09577aec5e9924357663831d76ef52864b4e261054cc34296b74eb4dae16fa18c75168e296a1b5eee990ea9c992a318ec157c84528bf11f578990d35d76192bf3bc77a958e44c2ad3ed7698ad2845e8bf56942ef0a18688f68cecd7192608bd3254647a1b1357c5457a3a26419d2234516245a6ab0acac5a25ba745bae5af0f0bf2bc53e7223e56b92221955a5c84dafd431d868524e70f52c5ea2f391491d49945e73316894711d15ead5fd2c17b4526d7e8589bdc2be8e2971f0bd4e957474657e2c2525365fa642769227642b708522d564eab5ae2869f0bd5191e56abd1f146428854e8770c345545155688b2bc9b877a3bdd42bf8684f90ec121460a262664222a995f9d4a3885a184f97e9d2be97111324e55a5f89cd0c5ed1d3e1dcb987bdc3defe5fa3e10e42906bd45d3ea30a59c836ce50a4ec9cc5d465f843933437ba3da2eb)
(k 9 13 0xeb0cf4d89a9369513233ac6562b4992ddd6d7172286992dda3131ae87856b5d3b48da63242855e2b5a71511694a430f898a324251887d0dd6899c42c48fa8e46324eb2be26254b144e1e9b10f28e87bae26b723a146d79d9d62c410ec99da8e46162ad0c92c6763ad4f35e96a38b8192a32dc64a3e3f3b89b4de30d0bb3c646758b71aed30d791bbe2a48c91b4ceb868474af25e51bada2475de2724be969928daed38b85bbc4305df151ae648c18a8bf78d2c28cad296ef8a9e2af06f2bc8f788479e347324215a2d714a23cfa33cae2ad30a57890a3c64213526cb74eafc18d46afa5894d1c45adc97b4e2aeb89be40a3a58909e34b8fb5da6958d126cb708bac9a2c30d313669a6422c8553926b795b5e1e1a6d709b2ee8650d1e2b32b50d475b8698bb4da642167e27696a18a724e56b76bc3dd605f6995e9116ed716e2ddae16e69b5de32d1a2608c122d6e09126e52d10d1a8c350a292b778c3e27051d611198c8c4a53682a326096f2b22250c95ca4b987bada22a219ea8a6d42788f12dd732b09b34ca18f95b28f438788f13a5693248adc90c145ba8656eb8688cd1d1d08f459830f0699d4914c8558bf4ecd4d360867a6c3d99ed3568930931ec9e9d0be498f69122d6f4b2568792b43d0251d2b43d3a2b49ac745b8fa0cf294dcad7e2568e95156a1e650be8789b5f8d321e9b67a861a851a615ead094a6d3222d6f0f6884a5372b4748c95ead5fbc626f7))))
(br 136
(br 134
(k 8 14 0x8989d8e9ae651a62a4c37dc146b92e5190b57885b5d7669ad48f8c722cd3958b91571d858d70a35ac74428bb5a95b459184da96af34e26f112189857d1d3126290cfe1627f1934e2e46448c2c5a92a3aaa4a327ea2a74d38fbac5c90a19f13568cf18675a3aa917f0b3bc3aadc24d764891d10595bad52859de10aeb5b90e7e4154516ec325251ca2cbd2b67c4c6790b3bc55a6cb7329131372f3a8ef26d6b1d05bca67eeb4e895c745fc4c4797e9b25e5fadc5fc2c89bbd164749799f1369c0c7592989a8a516623acb99c8859d72122675ca53110b47e8a3eceb82ce5060eb82ca5311d630ceb82ce46197345489310b58fbad3e4dc952bc8fbaca2834cd2b5949452d663135692f4dc6996e38ab43893756972751d6818a7cfd37859314de26851d644d366993785ad63af7)
(br 104
(k 8 14 0xd309fac5d6fb15e8791f75c2c2757e7dc0c15b135b840d5b1369d1434e5681a162a5f6141479f471087859955b1523a08b5fc2e621d65ca1c6395e3ed0b758eb81afeaa3ac53e067bc4c2e4eb2bd52fba29d447d2b759ae8993d4e6325b52b464d7232eb2431320731b28d73ad318a8f7106c3069bde3eeb1d61d4cf819ee3dd5b13a2a14272fb3adee1ec9ba1c95a629ba269927eab859130a37da16c725e8fbac4589d13b2f2f91f0343ca08a291e752b50f28bdd3626e8727e87a0c47d0e89aac20d5e75946fb19e95a27032728788ca5b3723d06f7549131134c9570b16289c0c89bdd6e464638d658caca9a8a3ad4f1f2067bcdc4b66e40cf7a2c4da6a501d68a96bec96cad7227e63a062dca987cad860b98789fa65a72b6b81a75d95c0e2705)
(k 9 14 0x1051de23aab1aef154a14698a97d8d377a9426df6212d36b91d43cd777ad47ba0640e562ec5da6df61e2a96b90977a541d5de34c51c81c75dec75283de16fb216d7115575033aa3a6bbbd6a1167babe85bec588d32ed4aef3e8d72127ba069b08f2ad7e4fd8f0b27e4fe162ecc796863c2e1214784b1c4258ebb2d606ef4acc44c52b759317b8ab10ea91eeb7818af34c5aca442d1f759a6ab0952fcd395a26f16b87ba6c9babc33e07133adf623f092474522b292466b9298483ab1cbf8ea27550a5c4e1225309476073d77ab43047593695a3c19d52cf818b52a475add0b6b96122482cac47dee4b6561ec8f81a6c28e7e7bc2df628cc72ec55d362eec30b12e2bc97a58a5cc45dcb617091234752d85c3c51956137554a8a2d04274674dd54ea28cb743c67a535f07baa9b43d9471d3288f3056b0377ae42fca3bbe5a10a4abae7e31c5c94b3f2722fcbb2e67eeb7d90b8784fd865fa1451d3f5c98675a26951394fdf6a57b9392e42e67212b2f4acb99fbae0b19)))
(br 151
(br 134
(k 9 14 0x68a7442a84b5038c264681a26750b543aec2047591b5c8991984a4226e629c8af58d554e5221034d9df095daf45c842c257634daeb1226849221a64d22b13091849096b9c4ea22484a62715a88ac4c2053638c2469b5d2ac90275af0f23a2529cc1572f7959090a787b5da6424d307b698d145c3e264544a54248a143290a5112948c1415d22bd1869d8d12863a898c98483890aa1989d606b7226a59092460610f095d84a8c9909a2af20687c4cd75490326258a2c43e26af21e5da2681c247d93195bdd3635c326124dc0c8488b8188b87c4d6e474d7227152c68989b8ec0c12a5ab2448936bb81c25de990d38184acadee264b71ee9b8e8a4a624e8cf69c0c24d1669c3e262ec89a2c58b4c2748b68c3dae44c6534c4ac648aa849b91589b455e0b15e99f350b14ac642ed32679c42d3434d96e2c43da449b21ddf031de19267da6064d61f1319e1f6620f6cf2dd424888b58b4e12ad)
(k 9 14 0x919d7091d61d63ae57150f74a5d70f7c88fb4c2658e618c13dd732b8282dd8675c84549314d98675c541374929d321325691c5d9498f1d2e606d11d6699378a82652b29878d3129878275730f5bcac9096e8cbae0a15b1f0712e6321495aa663eeb1a6988bb8cc8e12d7094b462a28b2b18296ae45ca2ad7758a10998eb44519d6698eb568eb11d4ae8a94b4da3157c8b713660899136488ba8594b44548674b982b91354e8d194be61e3248cb5cd319210ab716598a644eab5aeeb15a5cc3e1233c2754260c744c90a33d4660b2433cce2d91675ab48a8d328315475025153a2749113a304ea43d0a470912a4d38a87d2460a5d94b440eb1d0cf054256e20ab760ae6071322a34e2627a992b49895b4b07b5e9326b8ad51456ca5a713848c92b44a55a2949126cbb98c542ec3a992518c74ca6e63211163d9314d84ccc5225d99233d1556c24524b92932950a4231cb998c7606ef1d66889b3be6215aaf0d190bacb93bd358b84c993294b49a94728ac90a9a296aad94c0e260eb2e5769cc5c3ae565dc8424607138293f17264bdc64bac75ab632fb))
(br 156
(k 9 13 0x1d71f45cf7276304f73c5d68c875bde570f2422c62b032625c8a33ad214763e3ac4193775bdc22d4a589eeb709fd6c529ef4f418ba9eea55ca8e330b16e47c9895b1715b0f7c92b8284ec846997305162ad85b5c2b64622ab12628e972a3233218591d2e606ef0b13dc858f78ca943462a8cabc11eb18a88f8cbad5a132c73bc217314658e42c85a333b68a9485a32af22e1458ab463e8cbac82882a769d1d445e9e75a76a58cae546fb11d818af15f0b40c4d54b4de2e3463eeb4380ee911e28569b5c20d2242871458910f14fa15a6eb5890b3ad351d68ba3e8ed15ee10f6b9d63ae8a192a954e2b2127675a8a2448b11622da67d8a8d330c9f9a6eb42ac47592b47e8af70d711243ceeeb90817291adbac75c0e5221ed715234cf74887d58bac7b962b995c156e474eb19e9f92119f1da7cec4ed312869fbae3210677abc9fbae423244f9d4a79de998ec2c8e9ae2bccf9d88f2bc20d5e2f5734f3be163bcb97d89f13f5dbedd7170d79da162f43297b3f0ca5ebdc5a9622049d9f42ba457ad375c7d470d)
(k 9 16 0x3dd0b0bf818eb42430bde8a40cd1428a32062ae1ed18a90f6991d346171322e486064b521858244a79f6aa40d0f5c85d56ca45ccb45a9151f4b981cc626ef25a849e20fa3a98c6b23e7ba5847da277cb45ccfe1625a848ef90c2d8e4642763a90c345493a2751247c4dd617220ab93ae1b2b21a257058cc2c64c4dee4b5131d4226d14ca942e4f16b8f144d2b68875c861b05879312e51d17f132522fe3a90bbc4ed1d3e8a32448ea74ca13f48ca52182898a52a304f94c4d213dd053ac360643cef206425d64a5ef1321640cf789cc4758eb858eb84875c4e1e42d2b44def1921e4c6168190f252f789b448992b63913879131431d4260644d2b7b884a7f1d1ef2b2430f75c350a42c0bf9fc75198593f8fc34466162ecc723a4c626959454fe3eeb23a52c41889a64f643d1646af86bc41629d6b89d8989d3c63a8c83463e8ebac57c4e1b0f043e6aeb8c93126a8f89520e56eb8693526e98a6b1926a1d6bf33e630d08724c5f99e2a55e7ba5ca626f723a7783c6a22a2cf4ec745a9ef29899473dc75cac1235189ca427d465f85f99f5189c761b0307118e559852a40c98a6aeb0c2af89889abc8ca1e4c53589a3eeb2edae2baa30875195f4b11e26dee324bf5189b57c4c5ebac2fe528ec0c2bcbf91a1ebb868af28c639470b2ec1134890f0d94c0ddf09568af0856495af71121dcab21d422ad1d3e455cd55aeb1d7030b7759ee4d61e4151d43e06b921e828eb8590b17303416562bc909f2eb3dd0309d2e4ab9aa0b0f89b4487a1621d312e4ad0eaa587b15b4b5794b87c4e124a498a7b2181bbd8343)))))))
(br 94
(br 146
(br 134
(br 91
(k 8 13 0x9f1d6265ae11240895361d66ba12a70d67b97e9b3ea2c3ac1e84568f65474ea64a6d023ac9b1f532a3206b087524e81b5d020eb0990884c9d030959364257e51aca3a2e60a7380a748284d9d66bd94f99890f0b953c0c27e0ad31724da8c94a0a29e1e4fbac8ebdce214eb90e25cb5d022fc81cbc979465fd546b97275c160220c7ba0a424f728a6c87a06459a626e12d71ee3dd3651ae5a28510b8190f11283a169f758d340e5e40ceb8981cc9b2ba17032dea388b85bad7e23f231df1342c3bcbf85c0c5fbad460d7a58e6d32270f27e87bacac81cb4c3998aebb0818ceeeb216d1a8c9c5445f85c0e0a40d2b4bd0b25e5125e85cb4474ebb49724764e42c4a51da5cace647606791034ae3a2565b256631a25f9389f2fc5f75c15ee91)
(br 81
(k 9 16 0x3493e3dd275fa44348b79a57eeb0a6688794fae421cc2324f228a6b195022047321d6120249da33534abca59767d9ee44d1f7588f8de2b4d14f97eeb0ca5fbee4e632866489f23cc98e81d672585923ed033dd5a8711e918987741c7ba06d15c848b44ad48cfb246a399249e6a344ad41cc9a5c2d5e4fc8fa4e6f21616b399aabc85a6aa195a3dd1f68a0e9f759c48e89c95a872462644c49e8efb84947404fb2c280c2d5eef10e75a9633c4fc7e7620a56d3b3ac9f2b4839de8fa0a91acce475c04ba226f713e8fbae6a41c5cc7d3b07d346728e95b1320e4a53b8fbacde3e4ad40480c2480c564624592d30e20f4d23dd032882be96476ae7bc2c8a88f9c9573de8e8ec4c5fc0c9621c48afc51d0196a2aaf9183ecb628945424cb4711e57875d6505a3903aaa4444dee75a071d13b7da062129523a829357e3eca30107732aed0241d0308acfdf647d0775d1d1d1d60e7094564651df615d1d81c04818c2ad0fa0cb0940aecde244849152ee7efb0e2569094ac043788b5fc0d929b)
(br 71
(k 8 13 0xfb20b0b12277916414a795c3c3bc4d9c43bcb6459154da46261734b43d1549e5649df652d152a21a60a1a6032785abc26cc55c862a6b4b10a39d463a4753507316d22399388b2d4a3d844284b45a0445ac43ca5a918981ce8e9b0b90b6911ce8e80c9df64e545256a3a731328e57886344e72705791681a8c7616f70812f8f2488474f24e85d3dd23591ee3c93a48cd49e15aef0d14eae4426de7ba444d4817ba6cb61c4c51bc678c5475ef590b94254e619011c56b35398c526b0b0ae7b93585a6d17031053dc8b488f724f0580893c14f7688af202489f48b097a757257b44ba1724d9c482b4482c04de0f33124e9140592d3)
(k 9 17 0x22c8594b779154e4409234b62abc2bd8abb1363453a2bd22d30aca069d7589b2444f9e57633c6f3150b458bb1f61e4c9a5976474ac9e5d6c53bca5a430b5787595e9515e1175948c9c9bdae75a74192919ad5e3b88b43898a3a6137a6da6710c36288799e5fa6d1635c2128732a6d762fd470f2c50875f93f0b75837b5ceb21e5da1c1c50e9b69a1415f2b27c82ab29d9390f13e4ec9c2be570123a13a4fabe56f71866b973033884ec9c27daf033dc202959a902af85884c0cbb2bdde1094292b399170f0ef4490b40abc8e91d958cf2be26f728a8ea12bb1722fc9f1725f4282fa1686404bb978f7034dba4959ee246065d90f27c308ef1f7584099291d2d5e3ac5f95e649ec57a763de565d81e68e7727cbf75d0c7d9772f1a22be563dc959cc5b0ee4fbacbb2be8643c732ee5e2bcc91bcf6719387b12d6baec4acbf6bc0c4f97eeb01cafd22f728e4554b9190164abe1643c6b922398912dc0c6b89184aec34a12488b0a24bf80abdde13e49c8ebdcee5fa442fd3a1dcbf48916c30d12f91d0ef47878244ee839e63e20d012ecde47547117012457eeb6285b10f96a12731d63ad0f8487727c817ba147580f5034307a3990b2f27dee3dd7e91081afc6f6ba2c1094a98c7a3283d378404d74b1df1591abc328e23e858996462bc5790e6540877d5ca99f64052d30cbcdebb04a90f095d903458514c28aafd5ec94da641ee870d7699ee262689e50934cf775a7c425d61ada67ba6d0a35c8710e950b130a6d763ac7598a85a1c2fe1669b5c9690e21e1e2f8849245892a839014b65e6137a6d160ca1e8f2f712f3dcd23ed843e9844265a21cbf64c044d932d15792d1e43d0c53cd1d350f25d1351ee5d438ef5faad22ad))))
(br 132
(br 91
(k 8 15 0x17e7493b230d1829d3270a5aade60faa78992128668c14e985c3c202ef8589b3ce7e20e5f9de9120e75474c91a25cbce963cd0b93a8c2e4ab2168f689137ca02d313b4bc7485593640676915f8d74ecf36f2b86bd2cab23a809933b539371d28f146ef0ae50d4533afe170321e25ea380885c3d2f27dae1bc3254627cbca98b9a5c3c5ca7e0e1cc892b481a17015fbac51e26305d24a479a168f09f85936b96892313675d0e02f7)
(br 105
(k 7 10 0x15f471dec94744cb5c344954f8ef193014c9cc32992305ae838ef5689168ca44488913ed1488428d13ca7d5aab09b428af4750151ae4879921051cd1ca5325220aba3bbd820f21ee75488e49da066f14743e0a28f0b7ba95a2207351354a90f0b2068592a51cee028f)
(br 119
(k 7 12 0x51c539e63a44a9d27385c3c4a9d21ee960f351d03610d63db06263cc9ac04a77d9151cc1ce024d4ad11e6560d2e16af05ad2e8e16132d2de624f477d90128e8ea035785a8c9785719e1630458ac281a28734bc64c2e52bb25e232a50fa32df4c9192a1c2d2fb2848bccc905b4c8f647937274cf0119280cbeb240479a02ab1e62b95752e17379a9018e8d72b456a3a52dae6512260b265303)
(br 77
(k 8 14 0x1a29aa3d22f73ac3d91e6888f488e92a69923d02af0ad19dee17e67758e92b419d7e87c2d160f6b90f6815791d25b013244052d4092d5c91d3ccca64d75466113f5195e17eeb85c545f99e23ccf2fc5fd5c4399e5fcfd461dc85a3c7996c3a6463a616678785aa3e879dc8fa1e8726a64afc8fa7dd63445118481102908b96889bcd6026d1029908f3ad2380c75ee85202ab92314674c2d5e10151c7dd642c96a33234749aa47017b858a3c4c616e9879cc405d23a491a0e74a068a23e2d4c997bed0794aec40592264e912964a3a80a8c4a5464e9acbb378852649bc04245464cc7412a32a05464cb257e4dc56ab2ab0f6b94f91d276a196b0120240a6b0b2b29a87b97bdd1f03)
(k 9 16 0x1ee4d61f1327e475ef2310a87a4ef314657847d1dee51e4efb2ec919619d880cfd4f277579ac0c1a55e5f93e1ccaf0579a60b530b139d251e274994746ba1f299187721c4e946cf01ce8e95609324751934546af1ae22c7599e8ebf11655d275194728f533455e81a3d021e6a3bec40ba4264a311987a4e8fa9c04438f71eea36793e0d2a357834a8ce93dc49d02289130547b454a0af23e02a344d2111ebf6487721c4893a40546cf1823dd5a21c68a3281232689a546af089464d14e8a35ca7c94afc89881304b1748f749df628c953a4bf809572bc1a60b0f3dc5a4d32768a3e6a10ebb0eeeb1d693a8a4050ea313207374a74993b874a0b534a53543c3c3a5162b52219d3a4c8653450151b3c289013a4ee25632688773453a1d21d2756895b3555828a8d729f0568caa1a9e6781891265d64a42d5d64d64e40607375187d0aba3a45eebf17e79a3a64873ab87d2d4d11d2689ce4e29e8b202738794728f491d22446921c9bc9c7368cd5ee1e68eb44a1c06068f1cc2c0aba3c16262c28f4dd3b2ede628cc91032f1569bd645f8734797241549051a3d82f9b0d1df6414f31ef232ac49d3f518f357ceca393f519477bbec40aee3214b519767bc8c93a1e43def131a29b94b2b6a35cbcc1dde609da1b44d7878c12b45fa8e26eb13f49d467589bc05ee5dbee6a63)))))
(br 128
(br 92
(k 8 12 0x34c19dd6206677bbcc87a0641495698ab029cae9681c75ee8f10f3acd38289b3adeeb72564661e81a7e3ec95c3c67c0c4aa0aeb3384d92b5bc148ec6447aadee20a7ba6c83a55a6850de3ed0b4796e49e1e0b7a093d8c96c51818b723c4796eac88f8e96dee40c62974852ddd61bcb712737a3da69d095798817490f3dc959f668c9d1eaf2168293f8e9033ad27a08f740d2720675a4e859ee9f1d693906255a71f1d693abefa3dd2740c41cdeeb9791911f4fcae57a6df6a3)
(br 85
(k 7 10 0x77c0c52e1e2b60627f0334d373108f9b9ee23e1ec30b7879a6d717e3cc4dcad037bc7423d8619cb5274f7528871a74b1122dc8f68c14479035bafc7991e23cb75fbdd232707bc9ca3c2d3e28759087a1cd47bab4b787860a1c95282f78f885a4445add7eeb)
(k 9 16 0xbb19ea330cd704be5a7319cbb4c94727107978b705dd44339175997a661e1472727ea5a2b0742d7eeb0ce4fc4c94a2fd226775842bad271371d7b8cf2322fd23274742fe5a9f9eeeb519031d67b8c515ca73de07591ef1d4595923a52ba485a4e5651d4da648aa3a4d49b42dd693a8d5e40c85c9c8fbac2fe068b10b9891f7588fa0a85a64b7216a393cb48191f13f0b9391f75b04264d62650e23e4f99e994ab4c7d8a32965a28e2aaca3a3ec3a65668c2e4eaf1f62d6fb93828c7cbf7594b8ebdce73708b19e061372d40c9c8e68aabe7642d0755cd343c26ede53a1703988d38e86896a4b5462d5eea509560b0c82882c2c5b689867d87da167328e5a414a360895c15a64acfb7ba447b9358593b1eefb1ef2b20b0bb0abe4e8f14b7b89b8784797ec517e47a6e0616e41d36a3159b7c0c91852cb4e6af9d885abc12a6990b4c3a6170f17e2fd0b25834ced599ec0dae28c51a6c4d9126f2b27725e8589928e3e4bcb7879cc87883d5d3d348b752a149794e1bd3b0bf51cd541b789f2fe17037588117c1c4ee584f6d713795abc225321b4c5378772fdae264959bd5e1ec47ce68f619a4688bf3dd051a359258f71ee8297e9917ea34088934482c6447afcba2fd6e9122e829058584ad32b7256c5178315f7058ca964e09b2fe96f7075a167716e89829d27b85bbad0b5f8eb97c9c5aa32979ee11e37a6d4648d3f4bd3b1474b5fc0c2d34b7b86b15956e7af742c2fdd6ad98d1993cde3a9d)))
(br 130
(br 92
(k 8 13 0x8f03d44896a24e21c44abce426883d29c9b40abc969034e493a06f340829c7a81a08eb3ee4249d030d6a568869a0cf327d62a3069d752d2c9470a328a04fa47cf72bb47229034d51915e3adee3465b0b0d74ad473ce322bda3270d14793983b4cba1d6879ee5321e81a4e57421cb4bad15ba4441907628f321e9fa5681adc93a0c7b94b878fb93a068fa08819d64664efb11ec348851cd469a4e6f588418def341c0de71418e6429d1d62de0693868ade1e43c67c0ceb339270df2121e93ac53a28c4399e4654e5bc0c6ba0eeb9f86f0fa29a44b10a393a1ed16982b2f3afb45ee85)
(k 9 15 0xa325442ceb87a7216ed7819769907d87a3a618c175a14758eb4e503459273ad1d5186bd2c85ce451c9d5e06b29daf0327e29d82eb1d68ebdd0b3712f8185bb5ce90b748b461e216af068a94a32de172714e85c0c93a3af73ae6e730fa2deb2256d785885899ee3dc83c3c83cfdd643ceb0a326da31d10b4c93629d6ed7818f710b29daf0314a16ebf09ad1488b0a6b0b578f342cfb51c9c539ee97885b5d7e4e55eeb9b89cabc5790b6baec4d8af19e1613983a2c5b89c3c43cd73887daed3643cbf8585da658aeb14a0b6759dcbf2bc246167599d2f4c9392ed4727a9a043ce26579a67b885c742790a3144595e9ba9c4e1e2b2c319f1318a26d4b68c76060d17bcac68c2cfb14756e561f44894ad185d4c30caf348b12bcfa21695b454a4acc5216d1112fb48d864e8f0f343d27578a5c1dd610295206939c5ae2c29090f899211c48193abc43e261ec7da3e4e3ceb2c306727df66288583bac4a89b74881116838e4e2d734883a24a588f93b142658b21037c9d0f74837c9d0362a054a139838eb40c31c9df6890e641e968185791ec33ee4e95206ac9039d812d1e5bc3d03898f3264b7759616045bc664ec5488f743c17f5138c0c41cbf6282fce2d720675b16a224f1927ec540e8241c893a5836f11993cde3a9d13643dd620487a4e716b887c4ceb35c23da26d21e8190f459d68313a409a2c5348c134468adc9390f2fdd64da063a40d1f18a74c3c40d0f45a3c81a4e6993f27f030f3348b744c3d16d1529032dcd72067588993bec35d136987991e5bd2c959ce1e42e063cc47ce6b70868f93b4522ab))
(br 124
(k 9 16 0x3aede9d6b8bb7dc9c14b79a7456abdd60a568bcc95a3cab7bb145d8f393bbc0a357a3b6f3dda252cbb2764be976f6bb4c579a613a2dd7e2755f4515f39758ad474912dc7996e9d2ac62a3d211224788595a3a315e74512234d3a62ce5ee304be96aa0bdc48982af256d30a5245ee23da6ab15e6b8c32be8a3044498b4134889146d1528c09a2791a34148a764f130ef25a9ba594b579761ae9d25635e972d69c1c23e265d847b149188f89bbd5e1e46497e8b2bc2ae26b7758fb09f6096f2b0d1968fb4ad82304d157a3c60aae4e24e89bbc94956d724e8984cabceba288f52b45a7151a2275ae64842b0468bdcbea764e4ed43214bb0bb3796f4788fafa2c338d71471db7a7468bdd364bc649aebf11d689af6f1aea7226f75b88e9bcb7a3c48b3c3791d5bcf747b444fb5da62fceb1932110726da6459773113a3ad1d3cb458b03)
(k 9 14 0xa5cc46baeca588f89a8c0f651a04a3a3e26af10f47877c3d56f31532fdd6037d5e26a32ec8ca1642ca5c4ddeaf1164b4c912279628a4aa633a45452a6a2abe16eb40885a8c7794b85abc4db4d1f0729e9f8e6304629de8125ea092b35e765716e62a9c4f9de5f9470b9b90b4ec79ade3bd4e85d045b9a6629df59479192dc75a630b09b3bd02528bf44d6f411df595586b8d73e8d748cec3e8c148c4c9f9a7450a5c2d6e64cc43887d5b8d76994b7789162d66530326217f0b0c189bbd3f51976226ef226c5256649769b818858f3629df4b1193148c9de62d15033f5787924267122bf2bdd61e6af17ea31121e4b125582519ccab048a8e5a28d8215d4142d5e8f93bec6891d4d88ea9556274af13a57a6d721a25c9765055f2714a579730f23a98bbe1612179abc8ccfcbb172898a50af458c87993595abe165dc9df604dd05e648e3b0f051986824acafa28a09a2a50a2b993847944b914a31502af0c29b3063b0b09baca3a4ac91bcd1da282d9168f5588f4ac565370f4765211e7715e9b4ad73137b93943c23dee0ceab4a6629b0679588f79b0c49d6e5053bac877a326b232a72630b9b84c93d4e8814d9a44dcc652d726e43c98cdc4ae8345288878a35b96f4dd050219cf71af6f146b713ac513b49d1f0b68a942765642cb73287ba149d4dae606e9))))))
(br 116
(br 142
(k 9 14 0x1e22b29abc4869e301938af16e9721abb8388b45ca09e3017bcac3c6563464e177451364fd6e20462a2cb796dbe0e4bc9bcb49b8975cc9c57a2e14a9f93bc6022e4a1a77451df170efa29732f4dc5ca6f27849274dc93a5608b9acade2116c59bc05ee2422329d68a947b921506deb91721ee814d96e4645d94f4352bc61ef308088f62dbe5a26c8f33c5292d4dd5d4620240cb4f11013790241e4226de34b578c113250cef539a2286a778a745c8d14da5c1a3058689b295e2af0b753a2e1e28af14b5414641ed5e22cb947b14519364b91e2bc80a828f45cd445addef130972ec8b7889b25cbb838274b99393f3bde34130e0226c4db44ef09d53ae4779a30d1433bd4af18784f97e898c587d0425e02c37b8972ec1ccf725e8a52add2746439a6e869733584c8c4b9463dcaf28c979a84ebc4733dcaf0a6a35284d9af4710520b4557857c9d0f6ba04b72829b8f719e57c868a143a08a3989945d9476778a95320f11cd3b0f09d52a8c20a814d423cd217d02a578abda225c10268a9505a4a7412f43a0a92b92323bcc148687450737b94b49c689cc23cbfa0a15464d55f378493728a869e24349fbc66a23cbf5b88f12e5f2fd029b21ed70a3147453292b53ca38298a11e5192e819aabc6899e5591e1a35d3de6e23caf15e67c868a28a4e69ef70f747937578691e59f4b079594be578ae9a47967cfcada330f78a95170b)
(br 130
(k 8 13 0x44c85c5c14789abe9642e7f2b0af25cbb9584ad7257b162e15e6b33e272d13785a268bc242e428a5ca5e8f1395862a173935e2e42c419af1394841c4c95a6ec32529bb5ca3a9e9bc248498614f3d6bcfe330304d9173989854cb92199f13968d742c5c96e274af0b5219175b33d371394867c4ca1a164a543ac96ed70deb9101314aea730ba98c52830b78a96570f2269d857c4cb9958a52e5f613a5b25c202a52e5f6a3ad884cec689332b05c9868f95d6c8625e5b94657c4c35e77030732f9015796f2b0b984bccd62bca3137849a2f30d157cad9e1f75509d25c996b94720535579a4264fb2fd5f450732bdf6b90e6879417d9015a9512269bd05a2a51134de6b098587d9cc294a337880abd0f17d32814357727)
(br 134
(k 8 15 0x1ee3bc77c2d2e1de7b0ad7bc2d46404ad43d161deaba8c4e91703094ad51e67bdc3c5a21167bd656b0f4dc4c93a8a12a80a6c2d62f27ac84ed2af116af79a8ad22ef11e2ef16a2d66b01898952d42d68f4522e689015acd616af24e1cc972ee4649e160733dc9c91c3dde42e0e091a76aa51d235a8b594a6a691272de76a3899919194f6ca948a79a954429554e9294d5161c47b5ad6606d713f4b880cad5e25c80abe4e405ee2649b1366ba1497080cd4ea6ba2e06c326a21eef42842c57cade3358b84dc0cf725d86b9097a1e7796f2d49c6ba027b8a31ee4f35899194bc2ee4e146b18ccd6062d425d0f12d2d602bba1a6c594eab728b19162a88a4cb4b580cd64709)
(br 150
(k 8 13 0x2b9ee976193b5155e93c6419e1ed5f2b1a22bde2ad19e61935282ac9168157bcdef1312948e265bd312bde70f1165789b51a7228cafa58812e45cadc20572c54652e1234d972a319e4ed2b35abde210278abcd75dc1c35cc32e64612b5cd061e102af4bc5cc8c2bc9712e579462ac9d2a5a898972970b940abd8b4124e16a8f7b8af5ccd6270112a378bb408630c6b59382ed032f4650f202798679bc8187c4cb7a965d8971ccbbb2c8d3643d4112b5912e938f3879766f282405f613b4aabde65da05de22626d231534bc4eca755b82ed02551272ed3e1de8c9cca7ae54623c44bbd2e173231ef134d9d449df66b89726de63ecef5d9941d51e3dd56ad17650c7badf493085da06424dcef608f72ed62504ad0b991a269b80a566b09)
(k 9 14 0x10f0f1878c32e60e2944fae60721061c0e6e277032bcc353c6428aaf858b93cc3cdef13145579ae5c84b9762ed16f198a264fc9f27ef324ebb7dc2c5d89726cce26c4bae65e1e34f3789b2e53e27cd75fc0e4213f4595ef13ec6183aa563448b79d143cd5e558a9a2d1f3989bdc3dd463ec89a2d360df210bb5394f23d17311163794e8114f4594ef15289ba2dae0cf4f13733cfcbf61c0e3222497a6cbf0b53ee422bcb593c2c10b5cc9e8223c819eeab5a84aabc4ad0ab915e7ba95e31708f818a325cb53044496aaf93822e8249d6a8f7bc4e0226c9bbed032622acb9a1c2ca78ef4b95e5bcef819ef130972bde622c970e6b915e9f833a7cbf81cde17172865d880d4d0240e6e13ea32164da5d7323085a3e0215e9510b33a7c4390a4aa8c9d9f6344ad3cd0185a3e6e21420d0b3d1dc4b8f351995732710b4b891839bbe17575184aa5c735791312a9f18268ab455a6ef37b83beaea3a0c51d07452864f6ae55d162175751cde0610348d03455dc661335)))))
(br 131
(br 134
(k 9 15 0x53bec8ec2c26d9e53c3c26c8b1df4b9185cb149b9589b315f62e44a97277d2e16970a7137433be9651ca72128a922569929b7d8344fba38d19cae51d85a8c25d4b12d232cf9d8912b68af1918f10e29b0d135895204793254ec5959197d8d128b150b0cb676a2bc445c8435e428ed2e16af043a64950fb2d4ee22d9e10e554f9c4ef4d88ca174f1e317246fb5790b6b894a469525f193be12bb0326cb3113759959390d6bf26284cf632064a6e62326136506b4897664d665e08b61972c53bc90921a7aaeaaa7a22c6b2ee8b19918fb2e42dda2d728e316b2c316e4eddf099482dd3a7b22c25c96244f65d8a7459e4bf296848de459192de764da8c5389f1bc7522ce22449b779ae3b030cf2ee462ecc95a89096a9b8e92342c474e2b52c278c5c35a16d15790b45c95a16d15c84a9ac3092e4890a9b2ed0b17685a2c1bd2a8ac5c274e2292989c52ab513a4bb45ae29f2f136525772319225eefb089eb5d1d4295b4b84b4c43d062771f43d0e47d0f3b91f51d3e4752951d5e1f6631f6254b91951d84a0422ce2519bd361c4ad0793b917470af2b6b294974438994b8438eea78795e5fa0452c90a535318668d1e1e3a9bd8a02d4e28135abca9a56252759f9bd0f252424d1acc7da616a688af07ebf45d1c90a7296a76a28831ae8e9ad5e1ae8ea657e818592121e4fa9c3a85cca50a8ac256eeb)
(br 138
(k 9 15 0xa32ecd30b76889b16e91628d744c679833b8cc0c3165e16e9128d7eeb16e699de2ce87b4cef0eb2be1643c87bada7494a851adcef0af8eb4c898a0992b7759a7538092b1163dc0c5195e5848eafdd70b087759131ac899bc87528eb5186bcaceb4b8a5a566b42d5ed36883ed874f13f4dd5f4525f090a334caf4d8af34cd18585fa1f7b54d17132922bd0fa98fb9f92981cee321223cbac3ad0f43b4c1e54ebb0de26d7e8b1393d8ba38abc2e90b44cfba78670eb30e035927291a983bccf4f4e45da2a5d8a810ef0ef98c2e263bcfb07d98a5b0b48884a5a98a03132c53621279a6cfb23a2d48b3447d98aaf0b5184d95345c4d2b878f34ac9d9f7193bc44d1da5c2d5e16a45c0428253a2e263cadc4dbbc26cce4593d3cb149ba521f7299dc66062bc8b23a829de28eef89a064c6a69b0b54dcac89a3b0b69a3c4592b42c94b4d325a85dc2c23e16d30cf5d8bb87ced4a12945c2d2b1763149fd5549858d18cced5e21e62cad861163465aa30a745c3c2e9de4ee322434b85abc42e96a38649ad0ba78af95b4e26116b515ab715a2d44aa7e624ecbf2629f68c2c59d5e5063ed315a2b49b14a4aa2c8e12a972eb15d6f1)
(br 130
(k 9 15 0x8b42c4ad8a85abc85b4c226d140485ae5462269b3140d717b0c2d5e35ca4c745791e67c4c8ec045193a2dd22b969d2c1aed34a889b4da22760244d8a314d342c4acde4ada2b75ca5c7d902bb23a6b84b977194741bda6256d342d2e5db5d023150b26cc335ca30c561a5ca59192652eaf23a405aed34e89b3ed0b21642e72af0c31bd36176161bd6e971ae42e724bb4d73210819c885cb485ca44b9295dc852a4b51d14f210a730e429d8091d4a48092e5dcb45dc842bc6f40ce58a14f132171728e45e1653c8572eb2967586299f2b47c95862a9dd721a98d314e3ad4f4b976c512ed1948af1360ba68a9e6f5ba5ca798625d4f39037bad6e4d895d04d169a15730f1465da1e4ac908d14ee574331495b4ca2c2d5e48457a1f2b25a4b95f0b14f8585d95b4d724ac95c3d862bc4054f968af95b4c95c3e260635793d87cac62ca462c5c30e021c58a0fb0b16ea75cc85d6f1)
(k 9 16 0x5d826d0a458f28f81cc43293b211a64b86b5797644d162630f17321a088b2e44e65691abceb5389599cf314f0f61bc45791669856bac28eb975adc8995eef1de35d72d3a582e495b095a9b15ab734c44d3635bbd2e0ef60a54264ad34d2a77ca5761a7132274b2269727225f1330cdc9c8954ba74518af1a24fcefa0a8e961a2a39c8699bd0930cc54bae60212987ce448d368495f4b2025696e48dde9713a9586ba7696d3246bb7c857a274f344c313e035b44b9579c5224c821d761bc861a66f48cd6af13245bad5a1722e5465d1c468a64519a64d94742d235784c9165d2ddd6ad32d144d88b859a644c9f48c899722966b2c26157c2c35976ef2262be46d3a082466f4da8c48cd6af2328b15ebb0bb91b4e9e216a334c5da16af2e485bae2e950ef2dc9b19e7793babc2d463bc56a7689c2d5e47cb715e4fc2dd6146438b9759418995c21c8b4a9843e8c94ad2a20da22bd5a6b6984ca54a0a770115e77ab5195da9426c9523d5e4b9014590b45c699764596f23b08458f647c4c2bd1e879c8eb0d145e76af06f4a93a8b388a52bc43a2eeb1d623da64b837985171356b15e32d1829b9371df45569458c8b5119a2ab5a228c81946699ec9b5c89694b9cb443148f68d143155e314d169cdc5698a34d03689034ad6f297c835a5c4beaaa0a7b0327aa0a142bc6791ed328c8ba5884a8cd30de5fbad0b3714151ae6031d))))
(br 121
(br 120
(k 9 14 0x1ed2a4daec4abacf7135187039e9454d5ef190857b857cae0a0deeb25af7047cb5ee87a2c49e0a2ae75cad278a9391c47bab65aaf62c4c0e23cc76063de1611d4b5470b04d9d6859aa3b0f8f86290b0326b21206a325aa2a6af78c88b1d62d61f1d04592e5f7bcb62619e8592f3f40d2709f93bdc5c8b97b842ae47ba6d2e49d471f24e49e1f1382b444647588b4d95e9924e2be27410af899137bb14618f728da2a59693114a0e24ccad5f3b3ac758c54655f132b29e9194acb3278a842b44b930ca50eb4e8a545868ae49b3ad0a1d6859e9ac4d8b53467616a68c7dd693a8c8b94e102af23eeb5a8eb45a5447d2b93bde6a23e3acbb25c8b378bb27e8b678ad16e5aa653e6b16a294b54c89d19e8b428a556a8ca093f5289ea7e9b5a88b9865a9c66af78e89fbac3467f1d08b9f95e7b86b18aa775cac57c4c5c93b5d9517bc7c30cee5644b95f3b0fa4c8af5a97e5628c9768c9e0b01)
(br 92
(k 8 14 0x40c972bca30d651a16aa40c25cba274973592a3454727a09038c8eb48480c8c7d8959884da8c958086f9e875a1f133ec43e8298bbcca43ceb3ecef3c9032de85c3e328584cd493a06519417b81bcb71aca3a0bbc4654625f197bc06131d23e1123ea5e421458fbdc28e964d49b42cb74bc844ad374ee330315e4fcaf426761f4a32456e1e4909a27d0de31a249327b091f27a1a2b7a0c9c93a071913a18701464fb4bc84ba0fb3464f190fb4ec84e209d819ee2167d29d5f1924293c04174a71d66f57c4e7248490c7d133ec95a067bc6493a1e8c93f9091984890cad197bb443ecd1938a71bdd649d1d7bc050b05)
(br 85
(k 8 13 0x2b64e296168c8d15b840a5dde2dc529df177c84aa5c8fbac8fa8ef780cb4569277da263dc90a270f8c84f5194298256a5dde27e9716352ddf271868c93d93a4303242899132563eeb22e22e26938eb4f8c33ae3ef780cd42dd033585bb44c53bd093c90f21eeb89847a7e93a3e27c2d9168f9bc05ef1d1de8988ea62ef27f01819014fd0f4589b216d72269e92a27e93c255aef089244d64ac052e4051313662c7dd71511f49d2a7da324fcf73ac2956a61c9e0225d0f11d95c0c4bc9da23ecc318675a2d8b05)
(br 78
(k 8 14 0x11382a12b71278292784bec84bbc44e0a3be129512721e75a4f133ee0ac521e1e51f1473744e3a49c21ec19ac4e12d123a484813446bb066a49c6798b0382c641dd392262c2af4a868a94b55185ba94c52d5ef271095a860c252a9796889a8cf71ee7589534a5c4f5ae75c0c20c976888f61862c7cde35ceb2bca55ac9c51909212f73ad0a484f718675a133d1d6a38190b3ac7d8de5a9a2a31865abde4f371ee8192e52c7595f2144c4795ef725889bac44dee75a129722e8cc0e7a2bd1323eeb5186f30c7591e3dad49d9d6891d6d193dbe6a15f1309757c84f712b90bac2bb2b4f5322bdf62953d2256a1126f23d87278289709f7592f4f60626d2e6b16e505368c88b2de7af72825aa324d838ad5a2a30b71bcb57584f91f2705b9e94162a15ee49c8551cde3b01)
(k 9 14 0x4dd24a4c15093bc5d8a73c9161755ec5226938678eb97c4e12d10bb24ea337a3e678939f428e9e9dc25de24efb183093dc93c155f190f789a0628c8508b6b93c459466f146cf0429bd46ef8489925475a3268a145389e3799e8b0a568a8e0a345192326f26acf11951bbc4b53526a852d5d64753509b29e6a8ea14b57b85f09b294d66f33d1613b5296b710ee2154a4d86f75cd42d5321dd0b1d51c0453a3e053a1602eb1d6f71d72740cbe27ea349d03202eb378a367c15033710189a3a47612414346770120282bec68c2c85c264e42482c66061a3054051905a96c9aa2e03131358989aa16330902dc9c22e968580c75ee22609b4bcd5ee8184895e226af5acd43dd5e518914bcb64f011ee34467bbe4f091ee818c523e958a39bb442d55e244b742d2f0193c143bd2e2174b57909818ef42c488fafb1f685a5c959f685abe4f15b091322a4f4a4ab612ef115425de9720a84a323ecef4662aaf1de7da16122fb518ef10b2b62a82bed1957c9c3c882b46322330977c0c4150968bde8a8f)))))
(br 151
(br 134
(k 9 18 0x1233dc06faba6e2691bbc389de262b54253703109b0a62fb123578b92be6a2d4bf344849ee57bee4e3edde06f5ac0c6889a9d613230ae7bbed37012126891610b093464622d3b1f6849a28513b8b9a3394087b22c4eda71712e5fa02fb20a9ab44ba911222049111949df663122ef849032d4fb24280832a06c21de9742c2536bb09b40502489192c29102bc257e4b90337a6d2a1f6af1f69b1f69138b24579ee878afa5a065d8398d1405226b9ac389ae3dd923264240e622bd0f11273809ec4a6aa51cf7808b51ee7364bec4260217d4f819f6bb938af3dc48d4627e969eea320aaf1e86f48d6b0121e7b97e4565a28889a068182a4457b5c3ed0291832becdebb0bb5aa2a4fcbb7da06c94d826ce64592f01136c90c97b92e910974886f4daed8a122a3123359f6971364884bcc593032122449b81aedde9925228d0334c9b0f95d916d71f6af26a40cfb2e89abecae91b0881a5a26d1669c4c34dded728aa4837bbeb29ac2562213433146287da792734d3584c0c93bee62424511f684cb443d1540d3626d460ea9b4b9353155ec9808f71ae24efb579c47d95e69a067bcdc5661e939f61be07131353165b0168ab41de45a46060b94bd2c89c9cd33de9e09d21602b9116d753834cd6970854bae4819ee05789a8cf645a4443d16d7080c8d134ba1e22e06244857ba6da2324ad161b29d4359324063a1ae79ba91d2b68a85262688ef48893c4d0380c5612b7)
(br 130
(k 8 14 0x2e45dbec2edf7190de4087d91d89a04b948b4489831c4c49d02b53edd701093aedf62567324e2551369cf5ae19c93b5c2067ba6cd395a3c44e1e40cf734d2744d2249dae81688911a6475771f122485275dbec48c4d8a1cc28f0f3dd1e4dc75a1f5340a6c5da3a8989712e379cc3ba75d6c511e56d615547dcf53b2780a6434c93884a65a6956b897274a70f7489095dbee320c64ae6a30cde8f15e135224acd36ba05a23dceb22637a6a93a3c49e7a9a8eb37a7602c11ee8c8528850d67ba5d732b6885cb4ceb6b8b9123030913dc9c689730f08b6290912ba09bd72eb8991d2e513037a74b9a0bae02b7)
(k 9 14 0x4dd2903cb456e6283eb45a71309b8987b26cbb98bbc2b5d615a25da71f6ba323244c5321a335608892e56e56bae2649d192ec93ab45c8c92ed0a1ef3756cd5f658549075a3a92912ed1d11d81adc1a6d732494aee7a98a644d66234cc90e6bb9e8d32ecfb8cb04948fb40cd347ab5df090ad8991387830612ef17649cef84bee5a4c4ad226c5116194b52de52478629bc4cc8ca54eb463a44cef0efa0a42c5057cad1ed18abe41d63be1222c9789d965a314ef49e2a1164bcb4899d7155b893a2a9ac248aa4f131094b6264b5278abad4622a3165aeb23af725a8aabc75adc485092d5d644e5a40d3b44c424af9abae2a44c7b96aeb8ea8c4553130c3066b098191525a9ac7dd62648cb055e4d462c75ee739b898a26296fb40e1293cd42970949df649cada5e272d1ef1d02d837c3d175389853c3caf9585b937130ce4594653cde07154789396e17e99628eb49df32d04ee4e4dcf56a485130de5bbac3896e4dc0eaa2658a243559bc7481a122b7233ee4e2b72789842b4449d021171d38ad48190a399bdd644cd72064ba4ec30b53b877224deeb60cd53a12f2d47468895136757d8efa0893a5b1306f84c6444e8296dd4344a79193975abe6a8ea8d7301)))
(br 156
(br 81
(k 9 15 0x52c741f4a74795f05113529192d63a9a9137b91581878a2b137cb44464ad8a92d47447a3245d5b1585856c4df2ef1238fa1611967d4d41899232325797278c5c78c7c4ed0b68c9c90a3eeb2323449b068a336f91abd3a22d1926c45ab51e0eaaf5cc4e6a4eceb19e5791947c4e2a0ad91f0b3ba332724e4655e26c8f67c4e0b01037ae448abcd64763e1e31f9d82de3a850b98b8b968cd41f55eb54049da3a9389147434cfab9a7c14a78712e53756e4e53c3ed6e3af72628ebbe16232539a2b91a234573271de2149b1bcada7c76062b67d08b38922217175c8911d4fa770aa698ea22d921de53da68307cc7ec2a79de753e8f73c478d6d5e651ee26440cea16d227da78710fb010ef389d4c95aa6c207612c49dbc4fa4d49adbca5dd4a288f488f743dae2ead11d7891d1e291514adbde3e26d9e3c4f92d5154d55ed18991329c9f93f6b040c2d5e56c3dd0a9ac9d3e20d0349cded126f171365390b13e37b4e2e22a81172852aa7d12e91515a2214699f4815ac7dd70d)
(k 9 14 0xd18ba1af911d7892986c0c91a2f0112d455f24b5e21594d5a2565358bbad0386878a1b3b49c93a3eeb80a1c789157c89112234d0ad71a28bbae1ab108f33e0623c47c0ceb4890d3c44888f8083eb15e32d4b88f07d7891e97057869e247a45a60f6d33e50343c0bb0b315e2246028f4588bc348691ef940428e68a2f0da289e8c27d2458a0d70b1851d52bc55f13045e5b1378807bac8af52c4e5af16892d08b55cd6023c48bbac1c5e31d132689598b847c751745132565a22b2af2462e8eb145788f4891d3ac47c4d1613713116eb2bc9168cd61af72261a71326ed712989bbe0623e89b45f223a48c660a0d7779a689c54ac9ee898c31a261a455635cc31a68791f134ecd475a1630c49e2e61a455644c3d9a685b5cc34e8c31225790f1347c1602c10eb86893c8e021158cc0cf90eb8ac048188b75c3642132404c13e8b94b4c168a5c378c153bac808973e9321f28fa5da2d3206a7880d4c68c3486a3af11d652929434faa787a2e260c525ad178c4c8ec643ad1396c043c626758f18e895be48fa9f1da2868c2c85a2675c758b0d7b853ae43de164dcb91aea781c6449d226b842c0cd7116eb5387bcac4b9ee458f7122d33ec2e9f0d2560bf3f43e1621a50e430f4add606b959d64ae169993c0449c1f572d3a78b92647d2b68b116a787c4e0ab7))
(br 161
(br 96
(k 8 14 0x8ea6aeb113226f79ab4444d5a2b456c4e5aef1de0ea5ac75a2f91133191230c32c24a78c8474d7246071911e4f92730c93abd0621eaf53cac49d5e0b74baae1f1368c1430d094a93b51c64c2d235a8b70b7aa96a9d1468f1d657947378e89f2bcf728c859d69507b6b9d61ae42d1f75a7d0f688eb0f6d75a90f61a7489913848c316b13879ee2d6068f1de9f91330e1e29cb58191316a8775aae6a3ac43dae2dcb521ea77590f61a741a29130e4e30e1e43dd6ab0c3878c393a3e0b01)
(k 9 13 0x1d70f09d0fa9789be4859f228c24ef762a641f52e51b460220275101b0a949984cb440ca35390328da20f187919818a380a9c27aef5ca3280c250a1d713424f10eb35947014cc747b9133bcf13dc939137b91d42e064049f75dad32078c3d033dd0ab93ad4e2450f0f243e269711f7891393a8c21491878418e6915f8a39f89142d1d3cc0c28c9724626f76888ec0c899ee8189740eea7524647632206bad1d0f47487bacf28584c342e52e878b97b82e5472185a2647c6bd2c47d737524e4065b611ee35a16821ee4de0689c644fa26b98481ce570f1726bc0c44baca303db5e0643dd68553889b144d92275c3435e1e9393f12d3bc3c4f8bf2775c0532404b91729743c16c8525d72f70b97b93f3dd470b21f13012cf28fa391d424d7859ee35c879cd4f0368c14899170f2d18ea5a4d51d12e3dcaf25d3268cb48189768aae0212ec948c91d147b9f2809dea5202528ef3468b1d226185de06187aae02226f768cd61243d191ee68c4c918af3ae1626457b444a452abda2f789cb428c5bc0e8a45d0a15f131a277a8d4b1d789031227114578c4c78bbc818b73bcc54b8875d8f1579273ad0316e21c9162a5c3bd2e43aeed6990ef42d2e49d465d85188f2dc4dee2569abdc9ac04a2bc55f1712e49d46476067b821c7787a4443881a1d9ea31ee4b61e978990f47d350918f891879dc4d50a9f21e475354063e97758ac9011c66af7123a295962bc55ed11de32931207294b4c912e57c8d2a45d1d48e8a48c75901578c94d98443dd6d19ac261aad))
(k 7 11 0x23275c248a95a9ebe489a168c8eb465138491522b3d3dd137cb4415a6bc2c94ab29690b3ec4e2a4d5174ec13e56cee328ac0c2c4a38cc2c9895a8c88111ec92de5b1384bbc22a9aabcef359357b91d12b358589bc0c5794e7bcac8e9198ac4c5a9094aa3a0e23aa8c959ac2d1e2d4aa893cf5375ac7413e42dde738490f6190342d3d21e85a55ae49d0f75cd53b01))))))))
(br 86
(br 142
(br 82
(k 8 13 0xd3075c1d0b49abc33d22a3068c465a9ca1206f68c1c85bbe2a8b21222d8af71131d30b5789690b84b3c49e16d1518265930111f42d46d175884a9667a17076987cb1462c05ee0a322dde22e07111929ac047b8996989967a442768bbac93bcc67c0d46d1a2a3c0ca448c21deb73ca2d8a21689bdd0311ed3678e922da2ab25e7b845c46263cd031e6a313648917136890920711018499339e5362831545c4ca08671ec8b88a8dde4948ba4af30af3d9374304db3e462bd277992726e072f093c94d1678cf918ef8188f22c3e50a459bc8ca4ed179a8c8a8cf4be07131e6a592b45d0a4ae06f780b1c809d228d1321645da6e922674bbeba4043bd8e69c4c92bdc42d0f3bd76e936889bbdf20ee69a4479a1e8b10b34cc2af1a649d195783b90e1ee9286798f348a8da2f1)
(br 76
(br 116
(k 7 12 0x87a12f325a84a6f071e30b1e685bbc63a132311335de284c343be1e848c72a48698ebb4d9d442cf75b877548789ee93dad4f217092a8651ec79c9cd30553d9170b578af1eec72a4bb0d1898caf14dd1445877bc57622c919ed8e1a278b4cbb22691b1d36217374a480b1c9ba5654bc485b455f151ee4e91e0f6f7a58f743c45adc8f79911404f763863c043c98f1515663c3c54bdd36c5)
(k 9 17 0x1e2d10af78a062ddd70d08f759033ad922be47011a21a32718ecf31602f321a08f4d95eb54560311068d268a34c85abceb9b93786c1c75a06434c243c6bbc50316a4358aeb3b9071d70d1d6d1888f31a288be4a8bc44889f2a28f7595b57c064f251761e2d340c37aed36176ef177071770d24a8a9e2d15790940cf934443da2f120686ad5ae49cf108692568abcd778c8c4b8f15dbccd30d36b878a1a6f4dc0cd73d109759090ef5d98af908b25caf7ca06d194822d2257936525d707222ef2061f27975c04455d63cceb40cf2d1479110c57cb4462c053a206d1222ef1763d95e40d37016385d8ef4064e40613230d6203093e9370386cbc8a886bc44f5e2d10d18a89ca870d286d178d2d5e4047ca031511642cfa4d87957bc58e14b88a2b013c5a631cef43467a9e1571568be48692563925689566bbc61e2bcf911580901a2a3c88a74809f2ab08f62c34698879dda2f17588f136c70c58890d648d3379ac2a491a88914582234b2f89e37b153a931564e95127552778639f5a6cf81c4c1e311859ae216f122622e4649449cf71185a458e20e868889ed8e78a4478b5d76202a949cef10d49d4b88c2d5e1765590d52e171110b4e98f232dc3ba4c2569d498d6858c724d767d13a8694324e5bc95e2d7818f1434b490342cee0f192c343195647a5f019397478b2486a0e49d033c64a49c869de962070d84adc24b03a285bc95e2575452d44e96e85c961b1175afc3e503888ab31c3cd2f22d146987b4ad5e4dad45f9365b89b3ada7258092f1d631d363c4a7a6f11859135bd1426e22b52067593633cc78589131d6f25869314443ad3a26d561ec7d25a9b63c0442e225b847c4d364e4b775c358af7))
(br 100
(k 8 13 0x9b22c759ee931073be122bca46990f22ef7898879e4a34d8ef4055e16b014ec83c5dd68f1164d8611b4551955e216b79464965267c0cf7988929170324a23c57a4d6acf889251094b9a6819eeb52069b1252571793a12af80c345087ba84f989a022248f21677a2d5e1e43c9ed36c712e69869a3cf63dd267588a8448e30d5a92721ad392d6c77a022733b0719ca871786d155e21a7928c7c9252d61a4368a24e07134d8aa9f48b10351a26b5287171162967928d3649c95aef1)
(br 58
(k 9 14 0x9728cd31465fbac3a45abdd36304bf345d68f074b5d823a5a29d18a5f8d72bda23dceb1a2af9b88997f030eb68976444d15797e65868eb22674b5c49de6819d606f4dc0e2674b44939ee35e06bf4e860bdc9b2267b97eaf16a144b53dd8268bad1e9311145845b5c9b4265225c7ba6c5fbad1e40475afd3a1d67b879285a7250e28094b35c9b88a2c50c261a0c250a03131019790340626405ee425d29b63881cbc4360625c8b26d8f13087a2daee968adc11f011df1151869a3ca911ea31a654b1c68a229d8982ed2651c3481a75ae0a3449270d112c7142889a29d578a33dc202617bc945195e3a58e429764348f202c730c2463b4536cf20240488b46062d4d18990f345d22228512b8098480c2488ad5ee0d347c0469c3449d0b9a91f8892ed123e22c8098269ad51f1308f405a622e12e4a8f62bdc3051e45afdd62dc87c4cbf3a5aeab)
(k 9 16 0x344b51d66311e9b9e2f32562d5d63c5e69f22a688919296acf16a11e79688971e68b6b83bd8e3bc8ac2d7e8b48aac92a06494b53462649d0344c5aa4a68d1e5221f13868ef40d8e3ac87c4c2a491329034eb3c7b8f79b8f74e9e2f30c1a5a5617657caceb8b8f71ef131525a93b03678711824895e6bca475cdcf179974939ee21f2f3dde61af293c60626f2f758f729e3056b0f0c526e53031a2f189945261d66b8d710349e4aeb1af3728a749583cb45d70d0f368bc53e25cc73ac4ae9e40e4a20689a45a3290d67b868a44eb35cbaf35b8f73cd130b59389762bac7b91618a7926d6a12747dd67944da3350d122e267b97e931d6458796889b5ac441225b9270f137031268fbae26314b733dee0eb92a2c40d2792a457e4555be426e1a123093458e4244890d88c94b54e8d31a242d3b84b1d1e2bcd314b3c97e69bac45d7e1d6bf9298a4b860b5c4957eeb42a74858f74d8a2946d175a3d3e3dc68abc40cf7988e2425222bda21f279a16af1f2bb3dcaf290c1819ee18ac1345d630495a4ebf3455e8f1ae809d25a885c9d0f227033ad8a2172725685bdc8ba53035f8e93dc7bc4d2b40d9e9d1d62d55e22685bdc94c0d7e40ceb22675abda24ad0367c35261d289b1c80b4c92a12eb10334d1e24a62c053a26280c94759a7098690963869a3c9731da33b10740e8240cf7928869ef0342e121d29125da3291221ee5b1bd3a40c9768885a458ef35b85fbac10147bad0a10d85afd22f722613eeb434f22bb010f30d7b9847b9a66b9d640c2fd22f79a88f25c6391e4ba44ba2fcd73ad27170f20d31164b017b8d313769c2dd23ac8ca027784592c0d7f091de6bad44b8cf3a52210349d6e67a4405f4b75a3ca29112de2a973cb455669)))))
(br 134
(br 100
(k 9 14 0x11540c7b3ec1ac99639472d16a7dbdc97a1e0ae755490f629de8b21e8192e0ef5aa5c78b1e5a25d4511e23e86b57b87517e1ef4547c2c87a06ef22240e4ab74585ba2c88a5e9724a4456a8f699f43bcb74582dcef899d52e12f2f4eda60f67dc9c1d54645c644b92f45bbc459469789dc0e873543c247d92b4b90b3ed4642cfb63867cae1e22c83a865b9e4b1216a32869acbe063c50341ccf699150de77c0c92c3c4b9575183ca658f2d14f4962a3bd2f63aae81a1e8b1e21bc80a22755a9033c64ad389887a2cc722aa311f2ba5e83b4c9aa52127254d43bec2aeca65f0311e0c22b9d65e83a5e129b109519094b90f45889a2c22c979791388962d377884ac4838a326a85a2e4b31085a2d7e51e27118185ac0c5aa5c3ca8c81a2c9d89522e2ed378b5c42c3da4f13779f6226ef25efb8491342cfb08b7dcbc4d4f69594f85d0dee083a4b597dc54878fb8ac4c2167da7a2e3be4a7dc9c19e1ecae28d2f3ace5f60f72b3ed0b7bd1430a6a8a88b21cca50c4d9a72f3ac25420a59f43ebde5b1309724d6a2d5253ec9c45d2589a167d87b22c9ba5efb0ea53d5b4dd170b7bd162249c44d0b93d142469388f95e1d6a5153526a3de8b2b8b8754d6134312bc3a2e4d612515f72f28a34e1221cbf0d2a393c960216a21e2e3c8b545533590f628717494e250d253cd1453ca1c5e8a1ee43c9d6a48cd32fcb78d326eb713929f5e2af)
(br 88
(k 9 15 0x12524ab71255bbdc1ae06858acc95f6c72067d84b9e5debb22e1dc9dade4ad308acdd2568892c0c4abed763dd0769a6c819252ddee40cf71eea36788b28cb70819ee714b9161c5468721e1be0616c5717dee9b6886d4b492a6aa29e485bdc859de8b0fb2764e096f73c6160de9d25e8b778792069d22d6e7d1e27d8f185878a2dde22d6e916387bb443c4b745a2e910efac8ef3c6725ba5e33e227d69c4c4952f7792f7da4606f92cec67cbda61768725f271769b19e5d9593c88ad654250d07aabbc16e06b72465b92325e839bd36d394892c9c459f6ef2dc639de5ba442775992a864bcfb77a1c5da6df218cef1de3ecc6c71debf25ed30a3a1a5e18c87a96ef898cf818bf33d2f7d9434bd76871f68990f3bd7667a6e6b091134b91320e89b45461263badc4e946cf0e224e4ad1818713bc3ca4e859de991df1713f329e2968910de9b3cc948393581c25762b284a14494ee9113e4d9f5a6d72167da2e10e42d65a22d6bb424a383ca1c85acb4686035c5e17598388b4256e28a89b445f89ba3c8768d0e6a0be8faec5b92b4591944df6bf0e22f8970f2878f88ba14754f81d64e8347b4622eb)
(br 124
(k 9 13 0x344bf095878cf7ba6c4d59e3dd1111e4d5ee27ccfacc964eaf068c3e5e9b893c5d2a92b5c3152e35d4649cacb155e27b0717731176d7296a1a5f271432872f5d97f094c9270c74dc24d75bc8c33d5e4be1228c2fd2224d5957c945d89357cbe4efb048c9cef578388d2af6283da5eaf68893abc3d952f70972be4e3c5154db44458f74db1449e4a26e864c62226c8b97b1d3218b2743c4d51162bdca1b1d5606f2127b5189296a7b57c9ca894325725938a1c95359cbdc5aa862bc5b97c3d9e14b2acf284b440f2d1424994d8d142556c718a4a4992ae4af70ef4bd8e2fdee4a428cbe1e8b5bc4c49c48cd5a2264aba1c8babc4ca3d8a2b28f28eaca7cbb2b2a3afd3517e578991e4689a51ec59292b45c9cc7c1469f23da22d4995fc9e2224eb50d61e4ba1f46b388ea1d4d2d121e1353cb463eab12747c91b585a952bf88a668618a994242448b5fc956eeb)
(k 9 16 0x8b3445a9a298a6cd7287091f6345ae15ed189822e4a5a9f64bda30309b68bde620af89b46129312e4583c9ef311137bb45360d181a2dae2072f1a21f54313226f784adc4f449cbe0624ad12ddee40cfb454a597e97b164e246ef25e8abec7dc9d5e33c57916a118e9124efb04dc968e24ad113654b3d265bbdc25ea196e9b989223ecd116f253ec0e26176ef1a23bcb792c0dae49c24e07430c725efb2ed03b08bb1769350bbc81ade12991f61174f13d2fcfc4ccbe060752665ea7c0c67bec4793e67c2dee0d355c5c42d035f96e3dcc734d572510b40e4a3bd033dd8a999382eccf2e8b8d2cea4bdeefb19e968f792c2c639de18e9978c8c0d63da64759183ac065624a8712534b3c2b6b5345ee7505f15cf69985c9d5e0fa314d133d5e93116ab1a2928d1315168714b1a32757a067b877c9c4289321d6a51e4af710f0367896b1c6793b0309b7d98a9296af71a25ab4d560214be9b7bb456e6912e63a063ec62ad4d17b91631cd3127030c547a3e494d167bdd36344195a345272136f73ee8acf5782d55ed1116b709b2a5ee81b3c26e8a22d6ed33e9d426d4b3c55e33cabc2ca2bc58e31c358f6af938931ac274facf818cf18e4c57e67c2c5aaa447a3e495a24959e9b06b22c75a289b22e4ab709722d0e5f4b2cb522c57ba662621689a4eef17691a2669bc46897e4f96e438b71a2e944cea4fcbb2fd3227b3f1e59f036b8af23c2d4d1af8d38ba7c17d2568a1c42cfb5f87968aacb71a245d3e3450e22cd15597413caf26256d2547e8a7968a2611e9f13e8fb4dee18d0b116ab2dd7e7504f439598f92b28685c955e5141e68a7515f25688b74b42a4ea4a845aa56b3121622d6f255fa65d711))))
(br 138
(br 82
(k 9 14 0xc543bacd318a5b8be18a5056f03379de8b10e21da242d9ea31113460e33c28e16d128288b15f6af1d63a498a02a0c4d161f48906d45a44799855e1034067642477cb616a36788b2bd0b0a33a55efb21219c8b4268b0316210e5196337328a32c506eb68858bac7da8c80a3244d8a85a2c44df688a02af6482a74183984839de74c445bdd2d169a3c6885bb4477b3e0613943b45d62dc899d30b226438f2c545868a230369aac43d16578e93bd761767d2ba1ec87879e6921d641d113261e8b20ed30e93ccde42cc535d1943aecda42c83b4c21c77c5cf345932bb4a89b2dcef08b899253cb15f228c8596e4cc4c89946f968bc4438f91a684c0da220695cc428c8791c2495c9e0248c79c9c4be064de170977867194629bc489b449df28889b3167242cc53bde74b1014c6b24c53b47e824c5e60ce96bbc9b88a544e5361d48747927379de15c889a30b57a8c47916154ef43ac5f60fa670ce19d0a9b0fb6487d3287999e611e6679f4992da3c36932284fa50457ce52f68a1c6289c9b51e3bcd3519bc778ab7c88cc04f99c877be443933019786b42cb779a2e26c7)
(br 58
(k 9 15 0x424d71366b8fb1de67be50ea3051a1e121275f6bc0c4db4c41cd1979075fbac3ed92296fb88abc24c34516b78986725ca30c93898268a2c859df09438d312358aed360de3e8b7459a24107d2d6075f2265494145d0953d2a25c8b68c1dae42c64bcc688a5c2d9222283afcd149bed5e25c88a4664a1c7d9a25d9a677a6c4386f3bd16d71f63eda23ed92af2bca47d8c15a845ac4f93e8f92c467a8c858c951a1e1244d03037c0d6264a2c405929710164a8c51a5e7490132626d34d90134469c446890b3ed7e931197d94580b255e44442d4588afc41e6241d624bd35808fb222a0a630712fad92701a9888bed01a2b2416a9397897cd51158b45d68f08b445de8997e44443e6b136890322684a5c808e984a6a88b4d363cdae27252d1f88b4488afdd6ab25a53d2d7d9a242cef458d322c28c77a2d63411de9196f293e4fa1f3130ef2de9e91ac47d8971b64e858aac45de878490312a519d2fb0fb48cb794a6a7c99313146898ef26b01979d3094d92f2fc3bd0b45c4c5fc443edf23ee22cf093c95f64244d5e697c4d4580b255ec7)
(br 46
(k 9 16 0x2ad2388c04779d23be4a176ef589013bd32f30c7809a2f9125589257cbec2dda218e8b5887918f2d10b63a2d3243c85916c721631d037d917291037d8f260855e527986597a4d16f90c13e5035a9f631d032a4c545b250e25c2a653032822a65ac7152d310328c8b304c734eba28cc7304949e68ba492931da2b112e1e6b745982f93ec4c83868c2df621645b1dde3a4ef1e307152fb1f6d1948ef216495e70726e0ca9345a4afb256778f392c9e223cc78c1c49511ae88f54bed920bb79bbc638a0d853d4964efb19e609a2478c911699639273cde3137cabc22c9321e0622df215ef311622cd12093744c95db53bafc0c3e91622da22de4af912a549a30720e24ca322de64944ad26af2ec89c9df257948f355834e0ec91e62a4d395c4449e4a22de6f978b5c2fd6221d9247c92afdf22dcd331497b440f2c5808c568be42644393353689a711132459a2b126221ea608b4aa0c79a2b251e11783ac48ba5645e0e92b248f8c52de4af925634e3e92c45e22fcb11a269c4556eb)
(k 9 15 0x33cb716ed31265bd143c96b2931c5a8b268aac8893e5593d5bbe42a4d149892b1e4612b78aa475b462220eaf1f6872825a9e3131d248e26d1948929e24bd8f2325e9eadd117ca64328f23c4c73e8691c424da2852b2346223456e792387dbbc9b08b438d322d6e49c4c34d5678b5e9e1e442aacf14fac41d73183a4a1e68a1c43ece2a99489b2022a511495f68763879c0457a4b131d64955e43c1c83a7a41e6292b5de2c91074a9079785b9947974891c04ef9387d9a63c6166f48c8090b34e0e4a5f7452027d8ef4044de031112a68c96965fa5f27578d310b2a62241d6ebf25ed1758ef40c78b44578614d8fad31de69a16c71239ca4af908b1a2af4989b1f56e43c79abc5b88b79b1cd391ca6261a7071a303176fb1df2721e818bf12948d2f77b1d1631e5a69c4c1bc931de68a1c6997657949561a72578b5c34ca4d060e7d897a4c69c45a2eb58881bed271167daa497879264b58390b28d0331df61f681ca4524f93ca3c87bc4c789a6c3c60e12779bc43793289b1d458092917e43a4e49e26c7233457dabc4c8fb439012a7311f7454790778bac8188b1264391703949074c52578b5d936515e194b5948d13051e424eb4f901304d1101a590935ceb9e8d774c455635c4be2644ceb68be489a2e1d6ab45c0c77a222071711e43b3e5e10a43d3c42a7d2374c2418f37849d60cf639768726e63c248b74a72fb5887dc447ca072f1ae2bc578de22cf643b5de6222872bdf7291e644c97bac348f2f3809273acaf7da3c112af21e0222d0926caf7db1d9335))))
(br 146
(br 124
(k 9 15 0x1ae75c5c3bd5e6bc1c778a3afc62c7dd62ad8e3bd1607108a2e9f52652b14ef57c4c45d1175849b45431e29b18e78956c51e63465255ade26f70ab758d73ae2e35e0e116c707d2958aaf0c14795eeb2864d96e156f162bde27391de18ebb4d85da0eef578af2edae26cb775cb46392357889758eb5b8899f6c77789a96eeb1deaf068bacaf0cf949562bd3a719a96e192af7793e9641d5723eeb3dd0a48c77d2cc75dc248989d6b95784824d7e2759f130cf949e224d3ad713f09a18f1126d131cbb14f23da2f74d81ae8b5f89997a4c8492957e26f75b83ca943c88f31cf13e94b1311e5fbad8b03063bed2250559274acaadd62ec3c8cf3bd2257d2c7bc0d2b0994e8bf559e2eb88856cf768a3c9f15924d3ad7049955f624d593c48f95abc25e406967bc453211e41975623dd56174ab3c526910bb31e5a314c73c55e315eea58b8d718e5d8ab6b8439233b2ada2f3063976f3ac8c7a3bee122d4852c41d4633e96ac11d75315d888de35c5fa4562264f73ac488e2629a2af498910ce47cacb79ed9e5ba74595d612668a442fd267d4e8c507b3eafdee15b3e92293126c92955ef115b359477db1c53d2667847d0635a458e16b1f758bf7baae2727)
(br 120
(k 8 13 0x2025fc9c8397eeb44c4598e4d9075785d9a7316ba5440d0716e93c3cf29e8af43e26d101a7454ac1d5e2470f40dae127033dcc734c4895ed189ca44a8fa2fcab4882557f1317e34cfad74cc44045a4e067bafe2624cd310e21d2226cef34cfabb6bac489849bbc8198e43d16870938791724e06d722eeb4a90109381c4e8a40c8b21e818a38390389a6c0b5438f349a0a768bbac255a63ae1e1ac9381b5e620eb40d0e58893899642269357916453eb241df079d877c3c818d383d24779461ac573ca55924eceb45d030ef5d8bb819d62c5a7071a2368870866d3c8ef49d2a58c3c6989381849a5455d2421b461f13a08eb2c4f7233130d358a2677d744d8bb77a5622a5)
(br 136
(k 9 16 0x799f73f34c85a126bc3c3ee7e3468a4d49b3461226a4795663d454589bdc55d4517f3f55bac5195e405a663923067c2eaea321642ddeaf112799f655e16c734e124044d90e42ddf09156d7878fb24623cc7689f69b13685abc6994750e167dc2419f4718ed14d9a7137b95322f45274699a247d7eab75d74519a63ed0b63a1e2dcd31a29ab144058e9a8d30f2c768a6dee3bcd122e68bdd5e3bcd30cf79abc85b1c68a6a33c47b15e6f7898fb0bf7dcd47b9a68387157b4415d0b4594651d0b57851d1f132bda6ef849350d3528ea4cb44799265b8d14ca7443e6a6997e11e7968aadd74b16a1f72d09b77c258ebb1137783cabc33ca52bd2a5fcac575325599e5289d31d5f0b10e4c85f9a2994e868a1c952fd56eb808859d69aa2e8f22685868a65d69d135899d6ab7b87b95e3454675a3c515a29d1a2ab1de688ef1a2a52be9615f4742e26c779c9c26c7da0e77a1e1217e930ef34e96cf89957126a8d0d3f6b9270ef4397f090bf49a16d79b9092d4c124e75c2c608995f89b688d162bdc4c9ee42e1249d1369b3d1e2ba991ee41d26264aea967d67c4c679321df5d3e9370912634532eb4e8c13449389317ef70ce69b3e26910b568a6c688f73468aa50d12fe16eb558b11063da642fd0b3be12870ea439564ca6c8594b5454f2bf457ba958f03)
(k 9 14 0x4fd032bc9797e688d157c9c42d7e12f93a065d68bac3de6a26af728d9e3ad2721c75bdc308eb40d2734a8da21eecf116d155887a067b881c2d2a29681bde6b3125eacc9d8ea51a657a1e4d5d62bd352564e0a5c3d034dcc457c9d8ec91f6a487ba4e638caf368863becd31842d9f634d57272edde1a65dbbc3de166987bb3d3b0d2368c249ccaf347956d1176aea4e808d349c42d2779985a210e378f7270debb16250985dec75289da5f5d564609628f09d91d23aea06c7648488f33dda28f0f767aac5660224e910c2f768b1c638bf27481a3c478634890ec79d8f72068f1229d0834890ec7678d33ed031f6f755ac44195e304348c301478fb53c81c8d8ec99a8d313540d6b1328ef710b609033dda2930f2508f768adc77850bbcc21269192330a55761ee5aa4cb70876797f2381a64699de43cc734caebdcab96e7ba4703368ef1ee819a621d235d9952a48cf79a865136f70de32c0da2b113f6b89fa8caf31df65745791dde35c9b1de9aa1cc781b265309))))
(k 9 16 0x2bc69bac42d5e4d49ac7d0b7589b34d350613eaa626c9069977414c81e6021d5de8f64c24839097d8fb1262a4d367c4c22d320faaf49827d2d2743cdcca0d33be96af15e67ce4970931ed5e3ec9d3a21caf3ac3ea0e425dec915e1eed34da64368e9405099a857d1509779d51e3449b06968bac799ded755c443ee228390f3450120327579070d19aa4efb10e25e22ef8481e556d121e8fc05d6f922683a3249c608ab688c10faaf93a063448b1f5e31310f8fa0e132428f3033ac87a06479e21e5569722e68bdc47939558f378a2e27317c90329445deeaf07cd2d5e69855c5c2666e559e2f97b87c98245a4c991261ee69559329b296071388824606a50438f2b5758eb1e68b45dee2bc44cf730a2c7b8f2ab15e7b8c2489173cd433cb1d4b012164044596b0314af7988ef0ea34c04911a2a59382bd6b01016d26b557bcc5288b2d5270311e1168f31d4a29556f789c4493927888693dc7920295abc1a6024e91f55bac459a2a5878272989d56a8f0d2a1893abde6932521d6b54798e871d66881e51eeb11f759ee875a89c9ee8745aac3c8d145a9626f99a87492f939d623cab246c7899133dc30aac4e62650c4391f134be4ec752875cbcbf1e6f71451f56b1364c048394f8990744e2e10f0b10e21e2e68c1cf710729ef34594341e822b2f70f7acbcc69917078b8839e621e829168c4d4af10d216443b454a184a93a8919e687202e91a2f70c7a59767ba96621a4808bf779d44ca4477a5e7ba964e10eef0f16494a2748f41c7515b479e2c911e78a9696af0f3324a50f33291e7557c9c2ae02789ded30ef4c89922cea528d60ce9913252a2e16c726a68857a948f2ae2ef789c465ac5)))))
(br 98
(br 142
(br 116
(k 9 14 0x10f13253d4a5ccfc27ca58babc17639a65522832b282ef45d0225cd32529dabda2264d115e69cdc12d024cca62a17669a9445abc4095e5d96e3aae6422272913b53ae4d187c1c4e94a246774c84da64c3aa84c8f44c956798a8811d48b0bb31d369915ec3968bf2823a93231e2f2b93c049592b8ba2634c57cdc135232909989b1e2a040a6e9231c52aada3132926888bce6870b878adb4c63cac4dd328b8298deb99593768c2e4f05099638459de81578995d95d30c88d3d292ac94aec1a54a1950294abc53d3257b1e2a256931264ca445caec2749f232812964a61abe4e1269116e2ed369912616d1714ad1b7a742749ca628b52aac5d88b57b1c4ea4a53a2e4c491206bab987bcc13693c05170a4a6eb61028f0eeab1568ba5c3de629c2e53e528f34dc944854a20292b1d3699132c39189f29429aac529568b45c529369995826536c71722658e26d570f1021ed4aaf1365c84ad0253ae55652854a6d328f899493cc4d8a6ab14a295e655a2c27c8f5594b1728298826e832b4844dd268a204a59ba6616f7)
(br 136
(k 9 13 0x1070c317e7e4fcc111953a74b54f93f77c0c3454a4ac498869a293294d703af8ef3e50d10726cd18098e86c0d332f09f4be1a29d0d4dcb98386397303099a18afa7c2ddf212967990753dde31c63abc6998eef908a513a60a4c5b8c1499d426e5e47a1a26d8e9913a6094709b4c9165ad7c60d3d1e34ddeab81c4c8a913639761323acb457be69613257c2c42d234d95f019f891c04ef15f0b9381f53a930b74d9d489a023464a8698e9909d4fd86ab81afc2ae167982ae7f671e6494a755d3e061379fc8c5fc0e020994dc8c9a89caa2a2a15360ef3f1875b14e6196b6355bce3e47caf2fc5296e29ef9798bf4ca7453e6a7ca3c798bf4c8f947cdcb911622ca7a3e5fa6d32c70f9a795151447d2e3e1524850ac35faae261372527e0f647aac99a7c0c5b8ea52cbf16a8f5583dc7cbf2448f8bbd2d7e47a6d33130b5558bf16a9b4cc2e1af7)
(br 96
(k 8 12 0x13255c4c83855932c789bcc31cb94993e5595d1d67ba9c2e97e9327c5faac63b44d217ea48770d72768a445f8772fe9224e1ccef6b908379cda2eb4cc0414b94c0c5fb1d0f498d30f647bdc974c88f44cf327d5e0b5478bf4eaac11f2b44d6a4acd14ea4c496564057e1e5a29975be411e895582aa3cab1cd321dc9e93f8cc0c1be332724a83895a665e734e84fa2452e6e6393e8157824e7568a3c25639a6ed126a044952640532134b724da2c71264c92520693c65029d4882052e5653e5655d49c5c4f92e3cc83c2c93cad3a6f15d4b8e6489032dd3aa712e2053e21649e56af25d0349ad57305)
(br 121
(k 9 14 0x1071294593b030ef939513461e29cd1818ab8a90343d071a229463a64de31d1e4955f01a59e498883d44458a50baeb4eb45f22e4c72744cad40d1a8c0d279290a23c9d31d32790c73ad262d5163ad3a31cc33ad325d80cbc1762a0a54593315638a7b1c3c916ab0af30c9ba889d22da2f9878a0a04ab13222c9d2ec0487a8a132b52a6a243d3a2055ef975c4c272ab87842a7295a7b510855598f3189830cee7113a49e321225c94a8f27caf9593f40d37250a589ba0a051e4ad3f257415b93e850a2a3dd623e4e2ac8f4d8a5a5a2749f23ebb37061936759e5034531cee9980bdc274c74c8a9152ab13d7ca74e215e4dd164ea0e43cc72be2739176838eb31e269924e5d93f18f272ed03a8c95020c78cce447e9299272a8a56818b931e92466bb254884e9567108f7b9192b211e9d2bebb2b93c94152f731cee4ae4e998082dd22548a555c3c2048f4896a4ad3f55c0c21e819dd274cb1da305)
(br 131
(k 9 14 0x4a5152530314a40d3a274b94badc6888b87901346063450175a3c4090d10d989025d0afa5a7675b465e22cf91d44eade424a434caf22c98ad51e3453af9898b92265c8d33ad4e8121a9182ce44fcd11265bc35d611e1e4bf40d14698d14ebe43a89fa97319797f0d81c94578972a29ca42af86861a5c9f5a8eb23c2bdd69325624d1622c82a4dd6c3548bf1d494875ce61b05325222d479415724bd210d30121e30e06f9186485d61d69334c153a711214b8814a50d2e5766984d986f98787523c5393661a0480a74928f961ca41d5870d0b51e50230ceab9818a9484a0a2e45d4e4dd4580a049e97e90c35d68509126e16244c34b89b8790113729435762947ca42730de3e51f1324243df29b699010a790853c84d17c84798426e5e7780d148ba4a68ca50d8188997ea9282813449bc841c4ee409290cf3790c144e91f1bce606ba2a048f30890cdc90d14ef010ee9287798a0a4c5515f9052d67990c35d699)
(k 9 13 0xd115189889ca489b1da3051d67793d13675d46262943ca6c4e8f2eb68be440da29092b7bc341cc97819ee638d1758c71ee75d147598e23dee9b30a4e1163998f23116959370312ba2bacef011f2256559e457afe0242d2b14ad382822440a6e268585054b0b68c161e0f28bb443c97f0121e34c49a764f05758ab294809a29d0b9558d152b4c24d7e29c53aac758514da4cf229c9382d460602da056a48cac82c2c82a6c8b88182a94348852d4962d5360f30d5c88b20275ad50252aadee0792d50217662f71237b87949c3cc0da2f91024fd0f2068222675a074920681436a242c2ae7f030c769aa32768c1482a5e296775f8771a32f2a29f8c33aceebf818d320aeb15d82cac31cd3828eb3cb4420576819862d50d75afe4e48ceb12f23dd691a069b20691afc9788f758479dd362fc8f93cadef014cc944150130d2e30d3a30c82a442f303539869d3882ae0620480975d6a721ec342848c0c4344bc4ea24e90f40ceb3cbe477a270110d87a4e1dd277592134607054c84154a8b172972029d082a2d2220ac33452e435011d7054e9c41d5166194e850f7359012069144c86a02c345882a02c72030321a80bdd36405d69997889c2c8689d89c0c819d62149d89be44d8a7aae2644c4cc2c4c89948bae1af711630d3a29c75936c32174f4888b2069d1d63dd3f85a46325449d1028b1729189c16724050508b42e0b0f09d4089fa1e5fc35227c847c9d2f07ca5686a764ebf80bac64845a9e26214912757e26c930a2afe022169b31da29926268a02ab3c89d21b3f0914989153d442467ed182c0c8689b81891a0695c043acf30d4c8813e44fe0695c055625681a0495c0486a1695a069182bde4ab7))))))
(br 134
(br 91
(k 8 10 0xc908b1927981842c45ee9910f688c94583cb1c64a2d33131325f8a7c2dee4144960ad120a85a664e1ee9b29c82b4482a228b89a448889121e95a760a1230553ae44594b44d2e3e61e17e912265f9d44c9015fc442448997e9945b260613a42932f909132533117b822e569726438a029d09723e7322e569182b0c264ea44cbf488f72fc266870f7c8959218789780a649d12b29c87c953ab914e61829cb50724e3bce5325bc2fcfca3c3cbf92a460aeb)
(k 9 16 0x44c48c0c3cbac8b2bc48bdc244619267581ca4899862bd133dc49cac4ea3e7bc05d6f907922422dd657a04aa22c49abc9d3487585393cac4e89d2e8d2f15c868c9c22ceb348a2c348c1487916245a61e29157b244e48124e0a193034d8c918e4161e64a6c82a462649d0f1132fe5282c0c82a8ef76186f23cbf1dcfb2c24ad01478b0cad01262bb5fbe4878205769594cde4ad4e2ed7e25693c051e3489d0ee4dc3cbf23d230575848d0139bec879f2326067ba6c43cc74d90322d231320643d012460a25cfb017662774588b4bc0c3d9f6f764b0e5e990bf3a89f7b8699ef17938ab0d33dcea80a1e262747b9a6ab5c8f720621c817ba45863dc34d0e82c9c2fdee69c4c5a84fc0cc74e9a6b911614b5fc04c910e5fa45eec32962444b5f65aae69e42c3ac8e8a26c2fd223a889245934b8984e93eb5122c393abcf647c18ef15c95e15f172fd0593cac788b53464e24e9f325ef0b03aafd360eab55cc0c2bd6a16af734c8b5584da4ea5abc538875a916f716ad364c4c156972be4e24606c3478bf117031433d93e1d49f85bdc85a5e5f9ee40e0b2711f4b98e22e0222d9208b4b4eac72629ca02f74d885b1c4bc9d0321623c7b2093626c7b5fbdd231312f4fd2e15695a5e4e324918183d47cbf20c7d8a91ccf645b2413e5e8f97e917bb0d331108f7585fa458615eb93ac51e0675b0cea12e0e22ea7d7669ae41747d8fb859d68aaf27e81b0e2243c4ede2af30df23c471037abcbb25d3eb930c8786f12e4892587a4ce2eb8284aa4b032ec4ba0687b0c5d8bb2457e90887977512b321125b0a460aeb4c85d9a725264389257888f1ed22af0accfe0657b0d9307))
(br 150
(br 130
(k 9 20 0x43dd32b20e7491f24d82fb0af3de7247d0f958af43cf7798579ef3915f2b15e7bbceb2c313a41de245cfb0d3073ccc1408959f6c121ee91770721eb75c84c9e701217250c779bec42d5e878b95dc1d4b3b2563a4f37d89d254d11e6819285bcacf36187d89f95bcc444b795b0cfa1e71f1821276179bec444b70539f84996f0baea64c33eec25f8c32ba206c299053aeade56093216b7b0a65a301161959f6e912b4792b3ed3a264b76389f24cb7093b0a64b0965586565fa04fb254895d20495c4495a3e24df6c10889443ea0656b709f22e6f12a3a926b530e567dba572256b71a227f613452b80bcc16e47b465711047de7619fa2e246ba58423d2a31d03695765621695abc47a45a32552c9c979274bd0f3b88abcc92adca9a65365f8c1172b73ce562fc90cbc4c8af4bd26c17d8b94dcf117678cfc4dcb99c97623de31713a3a8b7408732ed323c54a12e81295732183bac2dc8fa588f938a524de283849a3c49abdd249d4b889072fc52b4411f4b49e2252e0e31e5e471d6558fa09347cad72b580837c9c609292e4f137b4c3796ec704ba04b9759a622c9b63cbc42e4e4bdd626b6f6985b22c52cac9b63a3c4bcc111e839827520e1b5d2479826949849a168f52abe7229678adeaf060d766e57de2eb022d4a1f5266d0d645a1e9ec77982e56e2832510263a6463b454a431e63cd2555c7ca7847932c7ad8e9a995645860d4dd611f5395a4e1f13)
(br 136
(k 8 13 0x2ee0f231015aa4b0b07b3e89f21cd217630696933a94afb0a5c1dde21ce99f8fb52cbb56c9eab6953de2ef30bb3a9564ae2e45c95d3cfa3dc85a027ba04a79d56a0eaaf31cf720e97aec296935798e304e95d9ef4f7dae4858bf95a0e7989f4fdee1f477ad5171767b9d57248c63cac21e16ef1761de68d2d8ef327e8b8a931da2f752cc40999fbed2e11795c1c49bec8ba56f357a1e5153124aada1ef327280bedeec312b1de68a1d2f256e9216bf808346b6d342dee3bd5925658489778bbaca54091b0cfcd180a32f706957922e979c9c244c977885c1c68c0485936f111778bcc24e0e6091e4a4f60898ba0e9379d2d5e404ef2020fa5aa4d0b79abe4e11e5794f77bcc7d932295a30115e5f9df0b6389595f0111ef1296ef698439169abcc3c4f6af26a2948b2ae2e8f0f164afdef13)
(k 9 13 0x1277b945246264bc31df75918f138a91f465013dde2f3089b0e02177152b2489726d7dba444ca5a26fb798c33ac77c4e0e226f31d63ad8707788d11369d977070af2b9265dbedd2187073eceb2909761a1e8390f3cd2989863bcd0724a5591363bec44de63ad13838e91d70703ed3d8ef37dca62a2ac74d4cc71a2798b77ba5e4bd7f271317b87bc7e4e87b0c21e3e3465e5f91f7bbaca290f2732b344bfa989b25e959367d63c4e02991f64de0e3ad3511345aac7da2648a62c779885adcac9ee1ef2b53d3989bcc9d9e66191368a2e2273915e699d69597725a0c1de21eeb71eef325e7ba261eeb7a0ce42bcbb9d8838c795a54f7478f75bc9483895a54d117675c1e9649ceb31e5e43c97b1e261d73f226d14adee9980a9446448c1de628af30bb25cfa991254bd074c9cc3ae5e838455275abacaf232f779875a564a8f80848adc3de0226c2955f2b25644c5e26f30c3368fa1152230d5244ceb4a94130d172432552c1de2c9)))
(br 158
(br 130
(k 9 16 0x34cf3078a4d163cd570f137305f63ede61830f045a55e2f38983cd2b44bc4798e941cf39da053eaf15239849d0f1ed5f2b22d1e3a487c44f35585792e892a5e2c327287847a4e0e15653a0489049ad48b78a55e65b829d2b40a4c9560bac2a51e2bc8b44e2210f9d93b4ae4e8f0f381a4e87aada2a522e3882bde67496f271025b9e68388b94e8174c3e824e53f8885a9872b041d5e934ac945ac7de21e443d2a6f0e64ba9c4f8879e5264aad582b9074a4d520f355c3c4ad1eaf28241de25b8c13cd56eb0eb47887c44f3558a978b0cba2bc69a1e4d90f57c4c5b959798f32de7224ca760bad020c13ce4eaf206459823cc8f57c4c3c4ab798ab60bac558e978857a251ec334874a3c8b9f653a4e2328b89a4a74a049ba271112b43e4a4fd0f8890349d0f749e6d1529b481a1e43c4add22d438bede7271d283927798f77da7d5e16e79c9c3d847c9e5641e1e0e335445e66920640d279592740de75961887a4c87c1c2b25d9296a55986f324ab721e43c8f107349bd265bb05d621e93c9493a1e99089ce52579893a07255b84953756cdf277482fc3c87c4c41a1e79c9d328120689c454a25679c9c5ac0c95c3c87878c95e643e0e60bac4ee061d292c9e569f222a524e4ae1e1832b7594eb70e241d25789034fd0f88b0d729d10f1f32792861a270f49d3241ce244cbb24e819d689adc87c1c456c2f321e8184ed064f250f33ee4e41c57bccb775845ade2739408b73cda24ad39093899d70f0eb22c51e72af89bcc38a7215e7cd2c75cfe4b077883cc339172b22b4f9fa963ed1f4aec6c344e227d)
(br 124
(k 9 14 0x45c3c7b916f31ee29da64592ec91458898243c9dbc60e3c478a55e6af0b721f07af9071168f8b92b1ee8343d3214f031e2f722caf79b0c103176096e1e29579bac83a222dcf39b89da2e79abc459943ce22c947a942dcc18a8ef9c8b741d113061e64911304513241277da662a8885f95f2b27e0e73a28d34bc699137b95f1130444e0675adc19c9f81c1c819d6445eef39b8af22679c9ceb089b065e5fc0c5b9e644caf30e0e60c3e5234c79a2f273dc9dc3c30e0f030c18fbac4968234cf74e6620859ca8af78889321e33a65831347864c4c15e632968789c448990f61913698874a53b57c1c459114e49541d5ef3789f478982819038886187130626653c67224f17445070c1346d249e8313222206c383bc6560f183abd3e29c2dd8675c7cef1820fb295bc4c26c7d296264ad87078788fb0c09e7d9487d78c4c29f254ad87030a71e28f89bdc23d86584d152c9c52dee9c838c4e4e30c4a8f30778abc2ea1e1e30f8f8609a2850de68c9cf189bade69d)
(k 9 12 0x4645cc0c838b987853ae4c381ca441d8699083d06423ed038ca943edd208b8988b6191f75aade620efb156f34c890a63350d174bec2ec794082ebae830715640bcd4a08175852bae6f073cd93151d2799133ac61adce90ba2269329d2a2bc2ebacc34ebce1e40cd302cc9656af24aeb2564fcaf7992b3ae1ec3838619d70f0c381ba43ad191d72587bce6a0eb5b91379c3c25c75986a9254ba4fc2ec843ad2b253ec1d92f11033dd2a3dc79a2c7b88b81d14879ee81aad4a1ef2326e45e9627cc92ee7e27cc97bbec4967e918953de2ef357895c3c95bc421d1791bdc1f67e48d2b578ab52c43a62bb878b545deef317645c2ede74f3e8559cc55d8c2148c9b5574f538bb3ccab0da3e91729ef32ea7d6b035c83c51657cac19e7e2536352d5efb12b3c55ef31e70f11f649390e6c97d8a5c5c5ad0b1f79bdc26e992ac5c9e32b3388ca54559761e27ef72d49d12a35a8e7ba2de70361879bc41e2c9126f357d2c1f5e2d3078c848f95e47c5e7222d4b297357988f3c592f708b5f84da64ab4acce1327d294a3aaf3141c0e2711)))
(br 78
(br 130
(k 9 14 0x10f21f1f111294b987cac405324ae224ac993edd3272063a51193c64a79199d92f0a9a4e1f2b8982bc8f16e6f95c4d1914a5c922fb93ce43ac839275bb0caa264b71d70752907126c114e61add732123e9583dc9e26286eb21e8190f49ae58224f1347c8fa5693c051979cd47b92b87a064d5215c8b93c5039d92b34c95c3ca8c0e26242b7224449bc9aa3c909dc4ae1e7324287bc4b0891a8c0dd630c23dd61d68f619a45b8d64191e3cc7b1026f09a2ea64ee3ed12a504f9873547880cd5213d96eb91f62dc8f619329193c948c888a46261e7292064f8eb8089abc50379c969627c495e33b122c313b92bcc929e6eb9f889a0f29149a7c961e1eefb2067db0c41e2e41e4a2e6333b0529234f818a5929a7a4e1f139c8e91d279bec7987da45d21f43db0e2227efb60c6430e2223ec32c2fb79cd48cac2ac9598b90f406a6464f39f9f24456909179d866b2522655a7653e1613f85d54799d242ce2265222e5834f7dce64f7d09330cd22254a257133ad7217251126619a60230c36a9522095c043b97e9193c953243d2b133271865ca032122675a4f192322530f89cbc8c83d8df270fa458b937c3e27390c33ae4249ceb8089f43d2b5290317eeb1129597e8cc9d221125d1d640de28094573255b8fb07b1ad32204937dc9c404d224ab748bac7b9f68187dc0ceb498759bd6eb960857bec87a4f131ef1f1e221e7bbc5034d848c9ceb3bc94286eb8185d10248ce437b044086b51d2275c964f197988ba4aa5095cee1eb90a524452922fb2e60624492a94b987c4c408932dd7224c19d26fb2652207dce525504de8152c9dd35d)
(k 9 13 0x1031861e65b92b33c3c33c0e263cdd6f124e24ec313f52d272e9277bbada274a643ad277b9132430778849e2ef71ee93bed0174844d1768bdd0324e8188bbdda290c06b2a51e281a4229679bdd03a28af43c8b9f64fde6f714bac90127ef3a2c0d8614b79bdc699217bbc503899192fc8b956295332107ba64f323d4ad1132559173bd3f79df64f111e69589c99cf34d893cac93bcc838f779a7d5e52cf30f357c9c8091f2bde6f708babf4552e0252de7036181272ea3e2f2b4045154b8b8f134626f375911344939564e52b405334122e55893bdde6f11213c65641e02404f1799e54af91ee7c855be5821ef2546461a4e2d4f77591325e899748ca4ef752c04878ab1eec31f6939a4195a2a589be5e640cfb3cc5a9f63ccfb57d1422ef77d85faae063dde6c30b95a9a23cd87270b53445a9a2f3938b58192740c8bbdc7bbcd862fc9b1a55624ef352c4e2335))
(br 62
(k 9 14 0x242a51d68188190b2445d0752857917130d34fe0e9522675c8592f1079abcd3a59ee3dc95a561e0bfab8f7a590b22cf7a2a56061ef45206a0ae47bbc643111136382be73177583ad1f1744463c4dee12b4789b79c4c69c1de22dc478935fa2c3c54ad316e79bdcc181be44595e1a6993991e1d689a0679ca5e23dd03079528f3579d7170f3789475fc4df35d202409033ed013cd8e3cde21831305d328c35ac1c89bcc5798279bec759e63adf6999483cc043acd397a6475adc1264c97626c1078c4d166092931df6f37c899065459a6a51f679abc43c32c0cf3458f357b0e222944fa02f90eb7cadc7cb043e64a97897be64e99125174c1898af7d9294c8779f692d2c4dc4d2f7c8f152bcebb1521e8a82edf6eb90929173210c3242b995a0675a272f5b91f1e23ee7f2925627f297dc55e64fc2e4f1959330f1d651d3b878b93ae7f290715c9372e4710e69975c860e0f195d2d15057cad8721888808b931e823e5ee818959ec57bcc4a9027ca3de34b079bad03409e33f10361a76264b775c864a40c910910f24592c51e56b989bc41272b939d70123e89875c0411f6131e4e9192a64948c33ad134588ca27392069388f75c952249c45c4d8e11f4b9226724a7925675bdd72b725649e322d45ad865246443d7293d0449ca4ba26e63a53274c82be4f191162e55f139c8eb15f2711e5c98e9109131caf93c045c8eef192bcebb05)
(k 8 13 0x2321ef2b464c980bcc4062e49e16406268c90b40cf12063dd0389c654ae924e758f7798912e5d23ade2226f1949211ee81d64748f37b8f73ce1ef152c945b8465f678a0335749193a4246321e34f74ca5e61f678bcd921377d90f78ba44c58e78bcd4b152721525d4e5e62bceb60830d272bd26a922489a05d23c489057a4c8f548ab31cf14a863c4caf232eb40bcc2024062a939384062aaf898f161ba4579d6c13488c89f1d6f123cc792bcc1cd8631d2621e3dc4c19df6299a32740ba40be29c9cc749b04102479e30331e26495d693add22232913c434d2b93b449786390f45c4e723acab1d6f108b89b1e4ab71e28a8eb49e321e31312740c667231c8112763b444da56688eef192bcc87a4e12595a17274784790222da30312b4655e11eaf68c9e6e49461cad1378ba54b05)))))))
(br 90
(br 134
(br 76
(k 9 16 0x1273ad0515e4dc744d95f2f3a43dd3652c85c9d5e4add7111468188ec45ee28e9b137071574ad371175830a167787b93d1ca2a5f012964ad0b93c748591da590b93c455e75088bdd3623a5526d0b41c4ad3685c45d69f24641d1175a0640c88bad52222eb939273ad0385b5c4450f27d0e49c4755988c2d5e42c3be471d2161ce4e4fc8b81c45aecf0f74164a26e0e49c36c1493a5f1d2a21d23dbde8617e9d17ef729695abe4f11809092a290a031d1f2257278ea04979d3231524da4cea43d27137036bb0c939de4390320e97a1ef944491a530925e4f97f1d4d91f20a5193e438379550b28e9b5fc948e86b82c1c83a3e42c7126d3e0f29b21d7f1175898c0c38c24acc1497a0f1d21677877cfc5a17f0b3be6222c389df3f8ec45aebb29690a5e3dd8649487cbe26404f16b9034947b9de909273bc9b80cbeb22bd254bc1ee651c5861f67142d5e40caf4dc468a5f43de4e1d552c31169388b7792740e16d721e8192f27c875d8859bd469b98892c9c40e869b1032ec971ce5eef848a33dc519ee9710b3bd5e2bd36890f7888a3789963ac9)
(br 116
(k 7 8 0x68c4cd730c558f72ed26b924e4fcd349c21d3f036b843c4c93a06d70bb3dd3e41d26b93ac445c8b94f8d7618939a69f1a6858d343d5640d86d734869c4c93a0655b5c4ba4e81b0c34e021a74588ae4eb05)
(br 136
(k 9 16 0x811d46b992870d64d92e26c875d90b5790575a7c5d85fa6cd730c5da168781881a3e85a0e8722e95a0f052fdd627c8e89f93aec21d260eabf2ad36216d74fc0c49c68d0d074fbacf233c8190243956d72ec6b9d675458b90cf8997275c0467c7414eabb45d69f7b835d4e43aac3ad0e828eb7ba7da685026dee75a4c3caae0240cf734c3c8f73e8d382bad3e1f449dee69ae4c328a4ae4e69abc34e4e8fbac579d6618f755c747588fbada69f40843abc42d5f2734c42d5ef764842e8a5cabc3990b57c9c5c937031f644d034d9473251d85bdc514f27b97eeb0a5aad722e4afa294b3de3a1365caae2647c8faadd6d33aa3c40dae206d7216af3a880c2cbb4391335c44abc26cca26d120cf819f735388a926ca2b4cea87648759c43ac2c52e465d9070bf9398dd62e475c1c1a50ed185d5c24f5b47dd6d34fa8c899137b92b2026494657c4e4e0f24ec0cf70c332696af11e6795e3de9644e3f27064bde2635cb930c98a3a5cb3e07353885191d325ef130cf819465dae481b5c808691d5722267bb3ce2af858bb28c519772d1868b1928e90132586f75487928cf70ea4f992af4d88fa6c93a0eaf23e40d9eb910b4fb5c3aa3e56d9e23e9b64c4da67b)
(k 9 14 0x1010792fdd6698eb34c9b7bc7461868c0ceb498eb2e53f051164748eae5ee0ab878f72fd3f354146897f1d759011d685b449ab0d5e811132fdd63adee2e55e2265fbac49c0cf794868abc2bda25fbac75bdc3dda2d37c82a34b689e475a06bf102679a6f78e857c9ceb112d315e8123a711a6b923a1ef295cb460a7521e21c7957877cc44392b0169b24439036b843c4df242d1335cd21f439a4b0920a2475b4ec68c2e6aaf2ec40e6ad74089ca128725ed72bc23ce22634f2fc8992a731d1ae4e627051274953989be4ea1d6711a469c14f92025c875cd51d388fb7785ca3ad18588fced0b23eeb69a045c8d21a25c944789a269828d3254439d634b45f23bc1772742cf7050e242ceb688d15ccd45d97e42da31d40c953e2550110e3a8c24087580d8481a1233c872067b9d66233c22e6a871d602710d71f6af4088b15efb3c4e212742d5efb117033c51339049ec2813288b23c4266a873892a3c4af448af1bc44a1c98a02754dc9592a31093ad766b842aa425e42712127592f5ca4cea0d69f2a45fc2cd32169dbbc428d10d6519c53e14627ce303679a41035fa3ca39289b284ef1a651ae50a08522d9f2117667a8ce2758e85da6cef34df230c75a4c5ca1e5d9d6a919e619c427d5e1c63a2e57612f4b6b89f75c2c40b4e0a296af26c4aaa44ab4c57843cc5a68f12a548af859a6a3296b09e2618f16b8619364bdf4519d6625f4758484d92e67947038e9c59307))))
(br 142
(br 104
(k 8 15 0x103069957273ae021a675c9df2819e475a06bf052d2da614b0b878d393869a960705136698d3809452accf818d342c8f956eb09b3c97f0347c442e48f578bf758b910552a3d5223da622c4b9d69f38c1c8189d3c61610141e76679c44793ad3202495118fa2e83bac2e9394149ccec82c95030b4f9070cf83a2c5c90b4eccf89ce442d9f1120645ccf416164d9a72552a8c35855bac7b8985c9ac4d9e5138883ca0675c2c1e51f271d68788f81a6e4a1ae8b0699a8698886b40aac4d9d64ba7ce22ac2951e2a5270311e42ca949bac11ea533e1633d528b2e847d271730b4089dc2cfa9f13667835c2d3e24b0b22c9b3784da16939f46f47a9546f315e49dd622e948b982abe1610141dd68f20a939a64de16811ae0a392a05d69d4f91f12e1c60669ae47c847b4e0222c9389bad56c1)
(br 128
(k 9 15 0x2ec8bb24cf1d63ad1e4aceb398af3dc7ca56eb9b8bf4ea645c840b0ce224ec333d320ceeb22c47cba972bc7b8af1f5e25cb3e5626536172a51de8107bb0d027124e12ec3388b9779742bccf61a667af30d31de69a0467aa4fa23c4f97e679a67342881388710ba8f1a6174e2734c885a8c408859cd32af34c548e24c8d395a7eeb9b89326475a06c334d3a0675da06a51463bc77c8576819a65d5cc1c8fa4e2069fa6b6b0c334d0228d5249df27da29153dd2713255dacc324e7ba2469a7e34d279592734df27d9b92f44ca325e51a57273dc4ec0d73111864f9323e8c32169927e6e1264cabc499924cbacc31927d4781c47575a3c49cfa932644ae4ec34e9274ac4fc2cd35c869bacc31a6b955b04849ee1d669aacf19f8d31de8920a7ba16172852647ba3da72b20a519034adee9b112bfae895bad0328c8ba061bc9f23caf18657afe572712b818af5fc2c819765fbbd023ac5c90349d3a1e69d1e6eb9e9ac2764e274b7a3e06790d34e9d62be564dbdc35cee2249b9d89b7999ea30eb274ea27c49a24a140afe6a08f69a8af70bf28af74dc0c11f590cf2bc8f7bd1656274895fc9df325)
(k 9 14 0x82a2240de3132424d911484a99bc1c84879cde22445e2ef051c2cf911783bacf79b9e223cf13bc519a675a53073ecc48198212960c0c51a7b0513d94a6ef319e2273d79bc5ae0f14ca8c147099bbcdde34ca71d65798671146aabbc13f4940932539de732aa1873920a679c4c1a4a744c8c34094e1869d24c69a0627291865190b3bd5e264a56993f1a65f9834975cde0ea11ee08f49a6e061329b24de220b493e50b2923045799ea17cb4e0e1023ce6aa48c14a60709081389292049d50c1441482cac4d606bf3885fc0c52c1536f16b881c4485a0650c2419f3d132bf28e06f177c947b8ab1d469b3e061a7411a6c18290f3dde213e67c4488bc4256496169f60c144f89f819462569f27eab4bbcdae2825290238bcc28e9e4d9039886793f55c0c55c3e7b11779031d434e06cf0f67793692bcc40d360ce38aedde11ea569c246986997682609415261e2a45da6cd30e22e94b4fedb0b90c160eb9)))
(br 150
(br 116
(k 7 12 0x3dcfb127071564f8ef4a9292e4da4e87993eaf156d712a54b0c38a4e779a65d8ab1ae5da1c9354ae4ba424d7152b93ac442ed2a478fb5c92734d3a25caf49d8612f3f34c4268e888d72e4bb0f558af2ed0f15e4e81e4952a6565d974755cc9d2705101579ae4449b12e7baa43ccfb948e64ad1f276189b2ad2b2127512b829ee9f20e87a2691a0a88c04808ab1ce0ad76986bca57699)
(br 128
(k 9 14 0x15e2a5761748747c1c4ed761753b68a8c49cd34e8d314a34d528f2ac9a5152a99044a56c3345e60ba9d91367ce45196f898baf352cd44bdd621e69c4c40aa6eb479562742e8d134ca28f24e34e2675a04fa24ec127a4d9a2264af11e40a5ca995bcc26d2e5d8c354857a0439a65a707a2893927689455dc2c5da6c4c88f2eaa54a25e57a8c859a6c105d9545d92e5da59362565d9755269c1d730514a1a2a5938304fb271e64ca6cd3758779372541e624ac698ef34e4b07a2be46192f75a1225e79bacc3a282ed2a5492b4bbccfa4bca3216c141ce644ca9cc49ac244c952a51e683909609b442cd3758a952974898e23e53677907699138587bbcd527d47b2411f2b26d0b34dd625737105958819fd864e89823d36eb13654c4c4dcab2568f54c9d4a57c42ce669cdc42cd34ae961134c8dad34daae6249c77a4ef344d0b0ef2fe16346274113f549762fe4e7b2162bc7d3464e89b4e8a13575a17412269393654cac1b556d30ea13e57c9e5669b045491e7793ea30e6257273193633da611e2ed265d549ed7311)
(k 9 15 0x1250d151a4afb1563ee52f31de64a53070b93447998335408f31df0749492892c9de6d152844c879ae79976efa0a243bde64f9ae5da55321214d9a7071e6255821f483a551eef64c241832792857a2a3ccc184c944794731778d30ba4ca6f3117614679d2cbb778bb325234ada7258388bce415e52cae4e22ea569c950710f759a6c11364dc84c964ef368be479869a060e1f66bcbcf3089b4d0230ce30722635d2a204e269b067a224d31a634ce655c845f976812120d284a261669b041a7613051e35c6b9a69f24ec34e8d7558bf409c64a5046ba8c44e6a44cfb15f2bcc72b9392b859a6c10eb095525212eaee160babb54821e4240a95a7075c843c52a4f2b47c944ae4e38925859a6c10af2951335e165483390eb923da70713e5192e24b09152a5478a91530f49c9755bcda305137839f626cd32a6261764c9929b2a52a44cd71770914b34e262ee1289778d709b9fbec4a91e9bc1c859a66b9233ec83a1f0b398c134d5621f0b226d347bbe6218cd317e5da6c84a4e8799279976ef1ae3cd09858c94d8f335cc9102bb77a546b857cc27530cc92ed361f3076989b0d34f9934b3ed0b102bb0a3a5a4e64976f3779f4699e64f8ef648ef34e2a12ad73be4e1d6815d9c64a1134acd382b5c3a93e3ae565dbec28cbb7da16ef0e6958af3ad3e2067226d2e26cd33bd764ac7543cd7262b0aed53075c92b41c7d884aaca526d07878af2e4a533c5caae566705d3c8b940869a053a4dcb93e87b934839ac859ee9d38a7c1572b34e0ad72264952b939254dcd71a4a58593925d3623c89a5c3e93a9f3891354bcda311)))
(br 158
(br 130
(k 9 14 0x4951f9fbcd133ac899d3031026895e61883a229f75cac8795e3ce12758eb40c89c3d720f78091347de611f0187975861e687b0c959e69fa1ed7055b061f132264bdf70912f7d83061f2b45602eb31cd41e33f3dc83bac6bc0d7e1e64bcfc799af033dc274b93c6267b9074463f0f618a520eb90d24cbc5764acf32ac7b8f381a4c2e61e2e5ee23d2f0db2581a95a29b1012665e2e4eb44e221865ccac619731743dd24fcbb2270f176eb83aa41475b3acfb13f4cc065e35ca513eb92bc81bc4809a21027d1ee4e95eb91a2a595a3c959ae43d0135d865da664a1f69f1a30f1268a8f701103359d6d70aa34a6e2be8a2735f2bd732b6092b176fb18215e813c59e2047b256635cb5c78852c566a33c67abe570128295b45e62e55b172819e66b15e789723c4da2e53a932edd32727287823d4b2b27da21724ccbd250894c972c11022ad123e8438f6a55cc45ae4442e93325808ab25e2e4a595c3c35d32444d152c0dd21af2b25713172928812e48f95bae0ed3)
(k 9 14 0x424759ae818eb5643188f36ae60233cc112757bcc3ae1e6b90380850b0cb9799b613350d7818d7879071870f40c2266b9b5372978a0234e129909f2ad3627cab778af0bb3ebbd022124d4c8698879ae5da05df091de7db283cd5e1e74b40cdb09103899172ac6b9a2f3758f3849a66a172618f7898ab27dd6711aeef09f3e972d32ec44a286bc3d1341de221e35da675895939f6020e223e033524e909de7d84b24779212866a3cda21e709282908d768c0c17303a08ab68c3dd23448bd045191f352be40cda909a20f29d1e6559b66a9b0a349d0367976ef8087bd74759ee87d2d032ec3dd03af9035590379b444269687a065dbbc3ae0e43dee2ec5cb5e06d388a9430c69425e61a7071a7010f389a12ef4c8425320f36b9f502ef0fa424af4cb4c30ceb35d5235c399030977881699141d6ab30c2ad2a749b4d3350e2404eb0eb43956d7548819e655b5dde35ceb69976221e6f115269c1c9389bc466a2a4bafb135479e21a7073cd11368c113283a22a920ed32ec059234447a22fb0999783ea1c8f88c04889a22edf680ba49da7e202cf45c1c398c906d43b451e55a6c24e7328c8b808f35dbbc283251a3111564451ee98183ad1f4114e448a5aa68733cfb1183b4d4b15))
(br 78
(k 9 14 0x1e6eb17ed730cf11a25594633cd179c241ae60cd4d13a8d119ed781893748d744d0778ca435dd284a641de7d4094542449a12a2c0c0ba935cc9da225e4be4e89ae5099a8af425273ac9a9a626b4b759458189aafe4f012b2565d64d61242ceb93c3c899354fd27579724d52726d862e49b68bcefa20268bac43d12749a442d023a9f44f8c326cd179869bac688755fc9e0345101256f3939a630d36b9aec44898f384913425d6256bf17f013443cc9980df4132bf305f63ad096885fb0caf8098e4e2ac81b0d362bc57c9dde1a27527c579d70169be423c47a6d863c4225df116788f3a43ad0349d463ce128888974c2c7b9d251a6da2146d11a2e92267588f93a564f92787c45a6a5069b5d0f838f34ac69860a232b939032563dc9e6aa4c4c93a6aa4bec4f8f64da16295a7075c8c34ac5f8f321e75b06573523e878e29ca229b17e60c2c6197e2ba9aa24f61865cb0657271274ae225160ed38085ca8b2b26c8789924e530b25295b4c9ca8a24c6ba64a5aec9dd2204774acbf081b5cee5fa562e509256eb31cd441d824ad076786bc0d7f0b10f3dd0361a6c24c81265822642bcf6c333d1230ca511e9a92ab91821f4b931d765611f2b2b3010a3408fad75fc9c57a2626507758996b97224ee935c759af0752b4e4b05)
(k 9 14 0xa13445c9d20e945c0cf778cd426de3291e2202991a64dca475861c3d033ae86abac835c68c3d372909b61889699a2ab988f13454a0f73cd1e4fc9c22695aad1e23d4ad326a3a87ba3d4a9b5cc444a64a0957d9df31069d66a7012627da02d1889113c4a1405e6186789a426de688a642ec88c3de2a574c54255e60c123dd6858a14dbec7886326d42d7928609e64dc8f2ae4e3cc9395e75b0616699375980850dae89c44939366b94af315626cd223c879ee9b34d4b25688d340d0f49c89a4e618d33454a8f10f89887a6dae40d86f174c14789073bc9b3c54a254c11de811f6859e72124301079c84954d91377bc59220e759cc47c0cf11e23c55eef117808cf83b4df221e75a3cf122640d3615f2777847c05a6f92024ade6406160f781a3d291aef14d82b90157d14f17781e68a8f0f752ae5a711ae87d88f7790b9489b3bcd37cc947cb042a49b3bdf242c50a4afb94bcc859ae515de11eef989a20eb93a568f0af939a68180c4497a4a256f179892a0e799830b12675948d30d19c8d392a8cf3305f36d8a8d7203390fb1732b24f1368834d1f2b1464795269c9e03111f60f795aa57226c9392761cae023c4a92270b17247c9da2f30bf1e647cad5e2fe1623c958f6f14d9a7251ae45521808fb11e4ade3010a942e56b911394885ae642d17981747120657490b1cad4b78a7e47c69cae1f4117268ca4699866b92b2a41d67f0b34d73218392b2fcae8b990c2c478a524de29b172d392db60a7d))))))
(br 82
(br 142
(br 116
(k 9 15 0x85c15070ef466e23cc4dc4caac2e42cf2268c9a6858a349caa88b16e330f79b4417c33b3e1621654885a2c9d2a5e6d187851d3952e2604da799c8f85b3dee25691344ef10b4ae4a8994ef769aac33de633e164853f4250b1e62970913a32cfe16d151883aa4ef08f849110e6d11470967c2d5e13b67bcc84882a8caa88123c73176baaf68c2e4e135a78a1aec2c994242ad52c37b895a96858a5c259f07212f769cdc506564adee2426f4260e1117988b85885a568b7bd74459423de221170b90d3c3de2280c94918a4a43236990129f2185c259e41c8392585a7c83c8c80901524a74260e2770b779cd763cd270a723de6af09b464cf9189b89bdd8615251a4ef314b4ed462a55e52d2b69c1da34510942e1e5184150b9f9bca70538588577c257645c21536c37b8a710b1710b09053a850a26a95d051e2f69ae4276d38ba1e2642875967c5e1633caf23de643d2720287c8d130cfae9438bc2cee48c77c2c4dc992ba9ac5e16cf15e7ba4ec344885cfcef08b8593169c5c91a263cd7685d9e9e0ef92c4492c047b84caee7f0b1765c9de48e4b0f44d36045aa55ec315d8595e1454c8a2d75170b7bb3c26616bb13229ecf45a4a8bb4e563dc33e9e9f83dcdb398bc2c67a2f0f8c8af4fc89a56d349c3cc5f13753cbe770cecf4588b27546106cf27667d5c8b99f5b19f195786f27c8f10647a8caac9da70b1195384d94b45bcd9e15b135173119f1985c3da2f1)
(br 104
(k 9 14 0x41c31de62a4d3116b783c443cde24dc9d83a6442d2642d1675a1e34c29de2f315f113d8ab1570334cc725e87a2d6e3acd32a48b27467a222dd0b2a5033bb1c4e887bcd5621677638a92dde24f4cc4c34e2209b339d69d13a78a2c858f6c7798f115679b1d6e21625ef969a74808af1de26f14c9ac87a0624e8123c44cee93b1e5e2a49ea2c54a164ae4ec779a0e49c939a645aaca8bc44592734cb748b1c18f3f11e1cd6f0934d2226485a3d5e3d15622cd378827c3cf140c47c9d8e2647b23c6b399b64b050579170f10b57c9c85c0c81a4ed38290512782c2c31e0ad326e1dc8b63cbd324dc4b541549f281b1e2234d191a675cdc40d5269ae60e12782aac89bc43c5192aa747893727ea7bc6168b24a1e28b8c845c151385b1c1d46f498c73d87598e933b91e27f37226f145aa5e61253cd5678c3c478f148c0c3c522d31059f892c0c53a16f35592513f85bcde28b2761dc8b4c9034055644de623c8b12b479172f11e1cc7b489172582b1d6e5d0b93c60a40503113639730597867cdcb983881ae489a32c72964651347e76f17991f226819138289d09b91b1e032f16e6788127480b1c8fbc4def30e642e6e4ec1d3240c47cca419173ce6e34e26f92064661642d1f216af89bc67240c80a268fa6e23f0163a64ad84fcde168fbcc4da1645b3e2233d053cc4266e26c41b4e8aeb0cf2133b799013cdd6555414dd0585c9c23c6f4d8478df272dc9bb78848ba79a2e82a3e1618f0b67c0c5448b5b89d4d90569bc64aa3)
(br 128
(k 9 14 0x256a1c1586b70cfa28eb479034e9032ed7307176256b72a5862321bc8f2a656c78bbcc84867c2517978bb3dc2e57623c7bcaca8c658f171722e59f097988190339b3c27ccf39aec22e6742576b983a1422651a6d2b63857b0c618b726c4d9f68a73206759ee8f24e9d21289a0640d6b2dca995b1e5e11e57b0ccf26e42e7e9390b3bcb74481bc8f2e9ef6b24e7bc5e56c77985190b579d73715e2bd762167367d160e990648ef26d8e99b58c71d463a643bd8eaba087baa4818cf7ba6c639e6b761c4431c8ca764e0e74520693a745dae449de6c71d63ce4e2e49d81cf4d60bb79c9c156b75cc0c2ede63ccb7758f33ae4e2e4c781cbc31de63cc8941e1627c7b18e994dd2cf216e75cfc858a8bce7e7c95995c9e0a18f3f40c13f171373f1e6ef5d8f340d8e810f1649728b8b931de649c44b1c52d12f167cd431e06f9518cf12779a46818cf95c644ad8e4ad9e9b20695addef25)
(k 8 14 0x1254649fa4e132d37c8a32de0b3716e2de0a79aac79881bce6240d138c8415a67d2a289a0aa192bc484a9e12149d3163a65092124cc0e5e424bb2628488acc69e8cb1de627e6988b63cc478a1e5160653879d1467bc4fb1988888bcd0f27a63c0c79a7a26463bccf240c5dbcc6798f0b51c2429f0343e26f192bbc8199e24541928cf8c911103246ef44e2219f1132c64579a619c775d85bbac4d9debb27ad339a868a19267abc3bd2167a8c5493d8c8a146592eb2628c8b75099ed39bc1c45c1be27059c8ab424819464865e9c8639a73989c156e0a3284b240c14206b72564d92b47b4e26f1928a148411ec711ef789bc5097988509f0334c42aeca30bb34e82878bb13f5dc2cd390c160e29c3dc51976ef3e9d4778ef3c9e244cf747b3c14f13819eeab1ee5b8a32edde928ef848c73dd863dcbb53bce22b9))))
(br 130
(br 78
(k 8 14 0x1a71f44d6ed70eb21e9c9f28ba571369c1c549f7110b1678f71ee51b3cc74d858b5d6e3ac58b5da610f89b4c67bed13251e66785189147c94f363861bae0e3ac5b9872719f036bc6443c3ece6261f49924afb4645ba4b2b9389911295a3c3de7293c647ba6c4caa449e264bd277590f49e56b761c046ba020d337c4c37bee72256c31ae80cbc808f189ce56e26b013c46b9f721799491aea3292b72165196f2124e81a7220693a3ca37d8a36bac49389ac9d07010d35262634daef192854b0c618d353c4c33c8f4d88f54bee2229230ca71be4254bac4ad1e5390f35c58cf4ded383ae4938af2173f25692c3c42c589e32b37c9d9e10b33d164ca2f2b16f8191778c944092b495e24cc9da6e9)
(br 150
(k 9 13 0xfb0bb7dbcc26ca9678733c576265a70706797707408b734ca988823da707153114acf431cbb85833e569cb1cbb4d85da6cb734e0e2dcab136698d33ebc5af251f6444a9478d31a6419e26f35c9c91f24e4dc9576fb5190f4ac1f546d75b8a31464d952bb21643c859d5525db4e0eb91e6494fb5192b31d3244c5d98e11f2795c9463976f313b5dc1e1612f13251ce626c71253ed4617c9fa1e6f3c47331d32bb4d8a331c95a2618e2e8e67d5da6493a26978bb31de618f1388bec88a0e256c779b0d5225650626c71ee245d62bf2b63b0d6f011ee549464051334c43e26b70c7879ae44d2723cc780a665e13f9da8caf35c45946b70ba4caa44adae0d6f189972d3838899135bd2c7b9136391351bc44885bd8547271ee63a3e31e261f4934caa5e6454730c789a56b725689b4c7988915e937d95b53d2795857a4ccf89aa62244cf31325a51f2b0e635e9628c8f93884a0228cc7799af4b18e798af478c751c9cab0b0f7788959b58e1e63d51a6c3c46b97516102f3518430e65d0771ed8e788e64d4888b21e22de695b1cdab71066b87a2e826a2c8f3490f449273c473488488f6c71aef124e8f36b4e4ad1)
(br 158
(k 8 15 0x3dc3cd072dcde8b2bc798f351b3c284eb83927748eb1525bcac8ba5727809274ada22029924ee941c75adccf1f63de5681b466e731d2445073a493a22839d29f1a634e5693ce435d325190f74d4d764041be26a3092c9e567dba48c8f74dbcd9e3dd0307327dd27995e2765551c9c879ee21e7bcbcf3459033dd469b2067b91340d4645adc5fe568887bcae5ed368a0481a1e759164655e40cf7257276792b21e95ba5a62bcd31a709212f724a79a57032564bd2569c3c23e5b9d8b096e567dc9da28f07ba1e9b2a58611f113a59e21f113a44ae064ae7e0da69c961e8b68aac256b726e1e4fe0614e5b8ded741dd67b85b9370f27e41c0c95bdda21277993f81b454626d76222c3222d10c388a0268cfc68bdd524e4519632514e28c878a79fa15af1121e2969da56858bba4538eb4ae1f0711f4ae2292b45a6b9)
(k 9 15 0x7996ea11766393616f372ac5b9a6f16bc9424ef3639371a6ab6bc64939ee25689b1c95a269997849d8e7bc65e644c57cac8f31e224ac3de6e5589dbcd8e2454351d3b1561cc9d1f0b21e43d2b639ee9b0f18790b8190f459ee2270f40d27123093dd8eb713b78859264916389da8e95c9d1ed392b445790b87a4e2570f22692c9d9e49d7669885c9d0f256d34790b10b6899eaf0775bc0c1cc85abda267c9e6e20643d3645d1369c9433d0b4597633c67a3da72b78ba47989dc54639a67bd14839e73f8f8f71a634ceba2a7e878a934c22e9269b442de8b018ac1c31e2a19ca799e8b2bcf7a2bcc2e61e8ac4656524959ee4667e4ad0731e1f41454888f76884acb675aa4759eeb780d165e0d19dbcc41d767baa43993e619a263a6c8f932889452e60ed320268a6e4058e28c730ba24dd5111d6838ce9f92b7ba1572b790863c8431e4210f47a2cf7a588131c6bbc67e9b21e9fa968198eb727e908d778b4e4a31ca912b888f1928ada8c859cb4c33e4a31de6242f3445524443dd9e5d98f254dbec26cb734d024944ae4ad37884fe3ea311347d46d35cb5c49d0f33a127b8a331cf7256a90d74ad134cb4c31c6b898d38f92b7bade5e13e7bc847bc65e647c93c4ca99732b88b46ba7d))))
(br 150
(k 8 13 0x16e79aac79bc444cb0a830b929231ae4fcbb0ab21d12c798c2e222ac27ea7c464a42c226971198a32c779bbc2a51963877aecc715e678912568cac58e8f11963a8e4a33c27f0b3be62c78883be6258888d3d2a42ca93bd128cb1de6fb1d6679a64466e1928894945d46506268917677952699f4519a628d115d90b4ad3b67a55e30708b47889aa55e24a4d89954a3c92bc59226491a26a36793b4bca949cef28c5193b839e6f15d8f34ad091e697c9c4d5e713638eb14689b1d6f010d342cf9439623e52f4c89b1f6a91f2d3888579d70b2a447b4e0e50497a2699226ab5b842e0e41df64ed2780d049ccd44ee7234c75c9e4af910141dd68590b7dc4546d1)
(k 9 16 0x63c4421677b1e62f304c5dec779a84a79113c65669888d3dde3cd3650c945b8c779c642de06928fb31e22d10af2edf69b885aec95a230f19e88b4de2e925e7d8b719ed34ee0e19cc779880c1d2503be6280b3d165790769a3c1de28537251de85bcdf62de02c713b4ac5d8bb69cc60ef1ac8808d368cbc63bcc5b9a7257c8988afa28af9bd5440cfb2dda26526e791def128a9892b4c53768b4e2213177c0c68be448dde7d895936fb11e43d8eefac8d77cc94515de788d33ee620f4a29947da0da31124a8c877c9451917314651e78825ea14c69e8cbbd8ef3ae9f4688cf34e0e2eca93bcd34c9094edd23e48cc04bb33d4644d3b5b8e940457946cf1521e6fb939debb1015b9e6f94447796e41da63449cb4df22dcd3196227d0a17d869a860e194a1748b73bc95c9e026485bc0451becef7c89b2dcef1a2d3889ce8a15e991d62dd16163a0a326f5195e1d251d8c88c247dabce6d10b7818a32ddf283b4c40532222fb405462bceb34e0ec90d388857a4f013edd234e0e41c9da270151b3e6e22c79a32af2061bc7d425462071945b3c5b8a32bc7a27684bacfb40e32d11d220e814459e3e49dc0da2d31e6928a98889b2a4d38382eaa602c947853916f323c43dd23ed0388b3c2dd16d11d240cf95bb4d573d))))
(br 78
(br 130
(br 97
(k 9 16 0x40417ce280a4c10d328e2939387d98f4b135959370f2567d8674d91d4dd4f8cc0c4ad0143e6a8cbac818cf1e2588e280a4e56080cd4e71f15e937d88090c80a4dd72747c946b92b8090343c4ae4a4ad72d721e7589cc3e57019a87b0f61be56d712620cdefb06f3d86f1268f95c064e4fd2f24e4bc7c819d73505f9fa5e40ceb47a4c40e3a6f8cb047d845aa44652efb9f81269b0735c92aa9accae1e29c3789749c6414e959c4dea975c1c4043e67a9292780944f623e90ae43dd3638c948f88f93c04d23acaf25c908fb9e8af23e4a80c9ca9207192e8a91f64ae032716b93a071937818238c7d2e4795e379a48991392a3280ce48fa4ef709caa2449c64a1f6631c67a47e0240c304cb458c9766af30834ac57bcdf621e952a60e31d03257270eb40d559abec87c1d7222644ce33549c7ba1e81a6e4a2867113231cf6a91d62e657270f64793618e4f23c93aa2af38a461a1d70d4aca287bcbd0f75cd4639ee87a6c41e8a75aa44795e2be565fc9e023cc4ac913ce9e9fc0c8ba569788319e7eeb23e6797e3ad1e57c9e33110f74d9161170f13943d36c78993749c3d9373f27f190919b93f6bc3443e971381850e3a29e1f0d047a464f0106ba186f9fc1dd631d2712eeb1d6939ac9385fa7f1935c17e7f0d819d604f94c950112933ae42e9132e49f0d87a4caca0621e7375a9c80a9649c83a230f3990d63c7e56b7)
(br 91
(k 9 15 0x24af73cc9f9ee8798f0b0a729f390fb258690f42dd280b4c17f2586c0c496562173944456d0b69c961a12595b4e024ac1dcbf92c2c2fe16e907316e57014cc9c81881c94e963a6c639272aca71e22fe0687a2d221170327253d2f09b48a572586b1c4e60257c92c7d4f0ea4894f2f2730f86b4cfb131ee1c52581a264952712726d8f1342c938f392c0dd3091259f925909595749124a9e8e6a78092b24e87a7f2525627f274ae4b01101a093f4ad4e51d3f27e23a6f97d2e4b076992b4bc9592224e9180a64a48a18986f10a889f6324452f1bc88a4e9980d049ba270910349e5649caa1ef3f2022f92b37c9e3a8487bcac40e7e4aebaa0c74b0a829f3e9030fb2748c957eeb27e1be4e42d2b8793d27f1914f0105f9fa1e378e64fc95d61133d21253c648494ee913f53a1617d27258181ae0e858489613ec964eeb1323e92b4a52774845a4c93c2e4b035f91d2168b0919286f1ae0242c9f9add299085224965190122c74a04899ea9c9094b96890c64b0a430d979014648cdbc0d66f409630d9c8489d441e1a510d69927635a16b1929f5a6d7121799d23a4d7788e9a492b0d342e5b494860e4350f0eb90c1c0b35b35da6f11a6879d644d264a2565127313272d712b42da675c1c4e5a61ac2c672d3898d32730f6b8d383d3c86907388671cc899ae4f5092b103a4c4d0721e8186f69b5d622275d43486c1c899d6819af4928c94fa574819d31d075a16d7929d349848631d66f1ec0e72b7b89e96c7b13b35cb639cae1e1ee0621f292bb2b48525759754eb9)
(br 103
(k 8 14 0x47481c24698912c607131e2588b937c9c4760623b0b868194713da97256b835e4e1436ba967b81c9414e893d9373989a8c1030f7275ccae1a0869ee4e4e5a64ac7b819f4a718e8183dae64f09898464ce4fd033d8a926c81c668ab90672447d81c4c15f252aab99ac25f7110fb07b958717d921496174b579138792b256b912290c748ba5687c4da70706f93a1e24f254258e242af24b0f8384ad2542e96af21226e4b3f119848194f74b42d2b92c9c538959c50b92837c9e33036b8894941c6964f5259fabc5ca2684b1df6f31f62bd5244da6256d70d38b91785c75e242c69a171d07b53c4e1e2730b216958899ec3dcac58c2e4a6f9389fc6426f3f79c9c0e6a32be6e93c2e12e9)
(br 96
(k 8 14 0x9f50c93a16e928e4bd478ca16fb11726602aa903928c70ee47b4d0f0776988f2fe330389885c9485ba4638e651d3758c7dcfe071984839c6485ba44fc042ae3227c9342dd309264096319564fd768e2550249bee4e910fb9e848bed0792849d22bf0914ad7e37ac43791e9324a445f683a7e323ec87a0ea710f53aacac9167da4c1bda69980bac8492b20292bacde4053220e6f29c37ac4848eb40e4a9338895c9c29d3e1bca3a7e9ea2d27030a74f897cfc9f25e6f49bae32083c953eeb14f92c0c4add292c3c23a6f748bf92c9e1624a9f06f80a65a6d72124851920735539117d875a3b274650b217073782f9d4759dc898458cc2449e568591923307759bc4b8a7bdd033ae3225c33d7c8393bed26b9)
(k 9 18 0x10b095bacde7115e256af0baeb37bcc3cd034ae4e2be16e905d799d21d719518e915990a6af341ce29f1463889f9a82fa1427cfa71499073791128c7d1139c917748eb29f0b839bda6b110d405321f6f740ceb1f642cfb7b89b81a4c2464eb1109859f675a8c1d66bc0e162446515e891d609fb099d022567d9d761379260ce811bc93858fb28eeb319f435d264ad025a484d85f2909c64e999290315681c4c86a32559271f72b4f893c3486953014cbae2215f3f119429f6217253ed3e42ca94cbae0e10985cfc132a3858af7dc9c7d93210249a4492a7e12276b59ac50c9e33a4f0b24daf0374afc3a5f6434e95191111f2524e69ba41bc85a3e4a799f6261232508f93ba6123cd254245189cc651efb08323e4b351f71108f929d26f5c84da12e9232f3558809627d12b58a02b944492a1e8492744caf80bcc879e68189b46626256579be4e49cf340e12e9499132bc28f277d9f4588714455e52d034e497a232748c342fc779382f8ef271f62607b93cad5f0124e2a4378f64ad272757ba532c7)))))
(br 136
(k 9 14 0x1ecafadc2de8a9909975927255865d0eb2e5a28b9561567b61cd45159e26442a6a2668ad1759271ef194d4388eb0f6f732d15862642fd620a95fbad323acf717e47c9d863dd03103958f72767d94fa3ec68a4cc305d8b8fb41c7d9d68f3190342cfb67ac572832167d925689251258187b93b3d72125319f492a6492b4c9288c92747e8a5f42b45d69f0c33d838a645c94430cf7350c334e56838993bd7e5d0c727d463d9135b83eafd32459288bac4ab11349d8e99226495d6206939d699b2adc49d033ad1e133655bb0cca11eb12ac3ad0349d1ec34aa44458eb688d33453e16ea71d64fb44c331881b448b14e459a2256f140e4a7b0af95a169f0e21e27ba068c974f6c36785fbaca70f6d128640cf73db0d5642c2de96eb031afdd72740cf11d617eeb93a0678914758f731d862dc77afcc7489947b92517dd661a15331d1d61ec51c4ceb0f651ae5f63dd030d62dc9c5562693b1c1f6654ad8e5fabc81952eb4c867a6c17eb74dc4ceb45852c89ac64ab705b8195e758eb40d2747875a7d460b72744ceb5bafc898fb42d137ba061ee899ee4ecf3e8428f68ea6c554fa44c7bbee8a8eabc17eae4fd451553e95f434c89fd55458387bd0c2fcb193d151eeb08fa28eb4bc1f675a3e8af78c8b1aaae5a275)
(br 142
(k 9 15 0x9f0a1428ea9ab3c509a2284ea3bc2feab011f224606d14ccbc2acba22c7ba06a730e721e33920420586632ad0a3dc196728b4244a65e40e72c33a895a02489863ad7e4065f5505fc050a790eb35e422fcc74899432bc532b720675a763ae2e678d14c8679a4679865d0eb35e42515a29932830d432f212a32fc97b44344c39c8aab44c3388970c381a1628dd7554cc84ea0c338c0c43d03678eb61a841d6995f99e284eb61c850b0721249c6bc84d13c53229d091a281242809a224e9132a668a117551570114e8bbc445a049942877c849945d091a639869d55aed13aba43a57e3ac7d0eac70ea55afd6e23c32add862fc33d4616e812657e28cbf3287514eab264f303a88bf0eae909b3aa8c22695d7c81318eb2055617e9ca12949f4819bcc33aadd420ab699dc979d27bcac4adee3dca381a6c8586330cab1023cadc42a061d75593a649a4bc7921675a07554489dadd42bf808748cf51c8d0f1322fd1e26546eb2a23ad7e979d23a52f4784cbad472711e51933036894b2273916e8112b16f515f8a33a59e691866786198e4e2fdde5ba65e325)
(k 9 16 0x3f4bc34ceb8bc1c35e1677a6442cd342a4aa31326193942a4ab7122618b91d661d150a22e61c1d2a20683ae430cca91206d7929744ca121732b748fb40e4a4b52b0cf81c960e2121ded792a8c35d0392adc5c9ae25c5f9df0343e761df0343cd367c1e4630c45936cf2432b11e232849d5255b88b748ef49d329118684c3c698d377b5e5f650d12bcb974881c956e1d6b1838398eb81c9481946748819a6b930c1750aeb83ac449473848d17598699418a30bf49a644cadc2c60e74a544c8a5bdc5b8e70fb290f3acba2644c963650bf34626759760725488a32dc74a5e8396e99254779d626424d62651327981c95ae0cac32fc40eaad10ca31ce2688f71a29347c945f8c758a8c24c9b899ae5c893a069168ba47585fbada23ac25da2d70deb95890940ceb498af40ceb61c1c3e8eb44d16172ef3de9e40c7ba0713206d720650bae4a40cd7848f701949f1324ebfaa89797f5526e17cbfa5abf2550c0d86b73aca4688eb40d86172488e72743cf740c61bc56235ceb1ae92b444f9036b86f424eacf1d61bc9f27269a0d7224ac748909345aeb151cd42643d936cf8989135c849aecf0d14043464e91a2a665e3ac758a3923134ac5fbae863da5f2710163bbc3a9223dc7da57275887b8f793cac7bbada230c4cbae024ec95c9c619a7133ade28f17e49da2244d7588eb1a675b453e24e9c9af1367a8e4a28c849e2af09561c3cd3838c335d650914be262649f918ab1d69995d1489a4e759139c8eb163279593e3dc95c9ceb80855b4ceb6bc956ef9))))
(br 134
(br 136
(k 8 14 0xfb1ee8b1477589b3acaf3a931808eb2bc8b6ba64559f626caf4cb1c5792d0969f57ed73ac3eabd32bb0f78995e17651cb4af2068b6bb3c9aa0a428f73d883a2c415ee2fe5b01206d72e9554b47ba0c81b5d32c31d66387d5d8d730dd24ad0b3aca3a5c3ed0b48b1c25685b5ceb4caee5a4b45fc4cc33ad1630ceb22675987477bac45490b27e579ee75a6e4a2acbb1050f3359388f96cac18d4647bae2e0cf638f651cb42ed9e792bc5493651e32f77d87583daa58e26c8f4bcb474bdd86b91036b9861f49949c51b5c2658e51c4c63b0e5a2650349c5189b81c4c518ef42c9b81b5cf248c9fc2cc335c2a6ae2fcefa5c4c42e8a52d353d91326ad751c0d1612e4592217f0b3ec4c4588b2a5033db0deec9)
(k 9 15 0x1012ecd70f78b9f63ed364ec4d9d61245ca7425aec92125787dca5864c4b14d82be423de62a99592b26ccf1ee82b0e1e2fc63987058084b5f2a93bdae3e505096be552939ded71214055248536af15e9393629ddf095d8849ccbb40c10981b1cf67d977271ee3de62909454c602a905dd9612ef10981884bee423bd0398889dacfb426029b64a642bd7627c75aeec231cc32ee9e17663abc93b0e5627c57aed7e31c2fd368b1ae48e12bb58909136790fb3c87da6e12bb10935dde4da2d9234c948579a7013c60b2b05fc24e6245ee43d2b0f785a458e45ac4122794258e45878a45a6c9478678eb5d8bb5fa64938d318cbf488d35844264ebf6b889b3c3d8c6349092bafc7da02819e26f4db2547250bb42a4a20cbb508bb11e25ce2c33a8bf20cd7075a12af50aed322ec7592e1d6995dcb42460675875b0d2e1cc77a1443c4f439234b9c577091193ad866788c9df095da2c21d762ed0935ceb42b4d6215e2be46bb15e618991aeb15dcb426cef5dc242a5095d92b61c3c67b4df233ca2aec49576b935c57a1ec31255c8856bb4c42d7e2144855231a657646443d26a961bae0a1a67117651bec5d9a651c9433cfb5d9469913f81b0c5189928d5285842ce26f69b5c09e7181881936714b91926d461314c88727ce29b0e319252ef5d8bb1f23a92f4393d8bd2da70964c1c22eaf678af61896937015c84cabc91122c312b41e2e61ae65209b8995e930d749d32bb10b939ae49d0f89b3c14257cae4e28606c31a64d8f129849e6a96cad078b895c9c9fc0d86b98291711722d224dc4c69b5c8388b818cf245eec31ee1769594c95a0f1769ae44da0e20e32a5a8ccbc43c9722cd313ebb83c8eca1a66b9766526d199ac2562e9))
(k 9 14 0x1094cc94405863c59e22693c051963bcc15f2b808cf31e33110911af099288f31e023ed13122eb0c758c2632c11821e29f30c49cc325ac52231cd21833716249b1e12e905dbecd74c8d71294ae2a26e42fb465e6466221729da6e216bfb7c84699374b09b6bcfe4a33c5d8bf759a6b11d654890abd3f859a6b9838992127b8bf11f193193669c941ee57ae656202c785867cad524d88f31c4adee57ae632f303c95eb99597e3de324d90127f1954c46ba7d1ae24ebb1870135d320af619772719ea311669976b1146b992884bed1310ad72267590f28b0161aa4759ae89ae62235caf15658b0cbb27e849362152512578a025d939038cae5e64fd132969fcac2bd9e618d75dc5435d7626c47cad8626d730f12545d761c45497586eb132588b15cb4e0e0de991d6579ae5ca0420e816b972d32120a775976870d7849cd626d10f898a77590f6b8d73acc3465279b887a4eaf3acd79488ca4eaf0e6c31261cd86eba286f1d63992ec35c975833d1f6485e644e221865da4c49a261749361d260e186f341c514ea30d26990c789c460218ec3186930f1448eacf2edd23ecd7444a49aef311675976698619c499a4c1c17f274791669848c9cd3638d75dc94938a3913879e74f1872b63893b1c8b226d3679095dba56245d134ad012267d9092464a2447380889122a2cadd3270ea58925424c33586395f27499c42052284a030b10944dd23ae0e6bb4d8209395a16699472525608f95c9c9b2a6262a5f7110751765d54851c5c80917b09745dc961645d2569c1c4ad0144cfb93837c1e1669b04959133ec2e902588532ecc72b938755485d9d5362565319e6f69ba5732d)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [89] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by cases hq) h3 h15
