import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x2000000000000000000000000081000800000000000000000000000
def rootB115 : Nat := 0x7e800020000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 108 ∨ x.val = 115 ∨ x.val = 217 ∨ x.val ∈ ([95] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 < x.val ∧ x.val < 115) ∨ x.val ∈ ([89, 107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 117
(br 131
(br 94
(k 9 14 0x7b18d130c98fa42a31a31d2428187d4c43ec0d6f250a3968852d4428a35a98b3710aa5bfe3a216a30c5409726126616f3f518b742cc5a9a144bea65b89d62c0e4b012068f84d8e22d662952e442b4652262a0c0c40e824fe62b7145a4898d16a70b92bb45ca4a628b9496a62a4cd958a921725314548b6a4b3f4ad0ab9a089111b5caa492b369249492ccd2d8086699c5ca0c4594611d0a54c042553a7f8a928d729f90c1454d0b494fa5250b4a9a226d8a1f68b1469f0a3abe7b898c561cac518b1344568b73ed0493538d8519476188b27e672121642d066193140485a7d474910b99a02404c927e420d653a168b98d4dfe27a80a6c80aa4808913eadc92883083a0a92a368c2c22ea6298af31a0629d86c540c544f8953465218690b167a2aa95345da4cd2917262c6c809334fc860a274af13a569327f2cea31da4ca6c5c88b56adc5692a4c93e4d913458b3a925d27d0616727d2ad151c2cc596864c4ca31318082ea2c3ea92ed56aa41ad3345835a2d5ab713e1db314a931116999db4956848a8c519069f68c2c244a0ab51661b162af104767e913d82153675125a3a7c92ab4216124a5da3b4af4dd0cc647414f3f8e8a79da2e0614e8514ec510e45947474f6a96187fa6445612ad145425fe8507f4c94742a6c4ed0a56890dad3228e856192b4a5daa915e5484f1fd32474ed4255a484c334494bb494a3b0942d0c50e4251d55689479292516351e2b3176c2d0648490c1414e3fc56621fe5a92846d65718fcec15c6f234a92dd232913d8f881344f196a4a4966226c8d2a47516e54a46522868324a7590d1c49522214b5496621874729e4268c742e483688aad4d474a64a24b3176c2d470d)
(br 134
(br 76
(k 8 13 0x7b18a910953daeca39474f95a26cad2929f13e4455a95094bb692243114a494c2494bb52abba198c92a5694a3a12b5684317d227f2766b45894cfc31d0c35ced77030f64587b1ac35a2d22c31161f55226c2a6526f4a9374963a2a4d1488cd2d52529c53aa42b8f6277292434331a55761da7d494954fa8c569a228d114a888a1276a56860613f91695222cd4d84555a8b116519095da5442b451a0ed949118e8a1a7f1190d548e830d26430512b82a22345118ed144ed2976c555258d2d2a33728a96ced432228e8856891d76cfe1683)
(k 9 15 0x12b0fe5b85dc650a22d5b3b10b4a8bb20d0b4295b590c6214b54953e49451a4a42a74a48a3a8ad43186361b1502186850a353916ad0b5988a340cd12d6a24dc56a0e133b1866898d1a54451a07313442e9555150ac30b798aa3253ac744550611a58a0d0a13746a2d5a15195a4b4715a2e2a142a4b1d3192b49427c8b2850a2169f2168b56cc4ea13f41c2d0e12a8aa0ca29768511945ab43a9065d883256bbb08752ec68a0d0a2a2832622a4bba898d5a8d12b475521d4ad45ade76ed16a76890a8c4ea0d1a14e8527aa8a628fad53e2b49d1944f9169f876cad3a8515a3f976275da61a55253187b08325642a8caca290b9fcc427d6b2d494ea26296d0c5a90a20d2556cfd0f111159588aaa50620c2d57654d0cf644475454950955dad546344ed4841d48345c5428c83689db3f0c69d863a1c250a1d43fa12952d420da22edf684a15621169fa84af075908b59faa4a1a6e8f0755487546a8c50d474ea1213a8d16a76aa453b167e8561830d3b3f484818a19fa431d1862069d76881a764a7508122c4ecfe4a84a456f2913f3d87b5d890a14bb256ed494c628a4f636851625d92b5a9da538fb3b53f43398162859fbb5064dc50a149faec88a42a91da929258e922b71113ee5a90a4a9f5189fa4414ea99fc740f6a953cad8705))
(br 104
(k 7 11 0x22a2c65a46ad48a8ea469014cb141472ea662a25a8d2644ccac2e65a27ea95c68a9f88b3413aa71d58a146b53353e14588b34c54c881b148189f399032036751ad51b1d0f622aa945896a2a7d09fc451a49515445324556355418318834c9fc556228d2221e28b8aaa65619a81a74a90ea0c6a32a473a2a344590651a663a25aa2c445c66719075a2c74292a2a83335492d4ce171513385c953eed)
(br 129
(k 8 12 0x948988817da66bb12b4f9022d49f172bb46cf622cd0b7568819485db34ad88888b34ad64c944dd3b64864ab68210f3d28a2367acd2b62217d62a3461899284f2204b726516cd94c54618c3318ea24a6298d3207f459d4c30a74ea7c486128d152153014ea64669015a89962a068a2d4c594c745145092a5ad5451b265212b550b93c67b2b0bb5cca42c92b31888a08478c91c4e72950d549d84c96ea194d244acc62a28495102369425692a9913e2826364a6c4f8dab792850d249fc942a48f56839adc9ea349f24a811029950d14274a93e89e873aaa349eaa44d95231adc258c74350ca63aed)
(k 9 16 0x2e53e4655a27cc99eb3421e7a21478d563232485514b594bb4276029484e99b495553d8d8b72025d19a769c4515724ec445c902768c313e6320d3a858cc14318894188893780ad494bb54620a892d5871d20227acd496228e95326c2d4e6b78a83c4b93daa6751458e8f12e62223cf18a9539298dda073a9a6ca49115cd0c4cce6b782925404ac88d0a146932cd948c326cc564c5430c752643ecc331cf5256689b8ac44494fb4d911a189922ac362c1413e731ee22133513f81cce31126315469250c63d8f14ccb438906898c7154dbb52a405111313142e8c54cb3652266712be23152821cd6a4051161c743d85d2de8a0f63998671504cd16e1cd3f3d8d8c54045bcf4a4b362a186a1314a2c063a13b3d88c1428aa128ab99485aa0b3d889458e8aa8a13c6928b8abb5532b13d2ec752349913d54b2430d171d6284cc542862a92b251d0c930c9f3189f4384fa664a27d731166839c0430ce25b925465014285bc05e29d05919d42cd11509d29ce2cd28e7346932c5266618cd17280a3430ce242a74e61333ab0ca8911aaa3512a913395976132bb9685190ac34e850c318e7335ddb51a951539588324a7da8e7e3ee861fe1cd728d2742e56e4c9254650acd99a7e0b21)))))
(br 146
(br 94
(k 9 16 0x4342ad224fc1448a3a64c2440e0240c9120e1a1f282a0671a184e94386a7e4e27c86a2c838591b1f485a06d140464a3640bec428b52153e2a32340e0248c35362743f93b0162a643e8f73e4ea3e5054888abe41729f76c2c48c25a21229b22a829c5f62646924685a6c214951f68685a7c4c5513f896cc536751054da461a20613ad185bb48189fc0e86f9049d51899c50b48c1410a8368847c81cdd3f37a6d230daa90b2067112240d0b98c344c902488f216b277c84ead612d18e8f942484c2c7c9c44d89fa6cae454e2fb649231234e9cc97c0c4dc7dcbe06504ad98e3e2a67326f0391a6c59d3726f0926f0d9192f7d92110b3f8f93f3ec3587f86cde073523a4dc9bcc51f43507270692e50db394127e3e4c46b43435c0e6f0b80a8c7c90924ef92e4fa3e58a22a7c9c4c57d8991471f24e8193328e3e7d98aab14647cfe1ec96a8e16b980862828a150b518a3c2d16425473fcc44190a42d1626461132533f93549d0b51c049aaa2156452168625b01545038598a9186ab4429054e9574884e946c92b4a9a0691a183a99265045a2522ab2e4ad9888b19248a6c2e522a33e84ea6c56aad8a1d4ad2071d28e414514fc848ea04257133d8e6458be3b8269a45f0d2819bd363e9133dd0b29a461a21b2742c85d4c2049b9cc9d2e4d6989374b4854561a136811cc4b4e69d62c8c2e47312b59ce69d358ab0e69d62ccc0c54e91684cdee61170d9593f43442e6ec54dc0e02b7)
(br 134
(br 91
(k 8 13 0x891e29d089a56634ea8426d8a3c51120a2063aa35a9313c485c4498a8e48656c54c8a3c149b90385c742147f3bbb54228445c44f11e22ae811dd431d10590a225c92950cad3a7509b81882c0ce640d021323a8d2a33b84167f033c5161332b3dd110811473b2accb1d07d2e5022a3371473f51cee227475251705668458ef1d22661a070562a443aa0a28c5198c959dc81a2d32244214ee21502a120654cc63b90345a658a246752e695956206771d3e485a57054ec041e29d9d89d40c5a93a630faa34c84e972285db4310ba1a770382a7c76a764ec89a06994583f98c429133f9dc4460689a2d56ad)
(br 76
(k 9 13 0x2845da5451a7448d1f5d91348d2b8eb3444e8e918f17694b47e22ad13a2868e95877254d141866b45220a140b3481a3e955d87726278be4a8877255e2ed12b1156d0c2ed0e3d9562b49d418831bd461ac4ea0ca34f85da84819f276a22ad0ea8ea025da8cfe51c13b01ac8b5242cd1469da3c149584ed46871d14628ead898bb958b52b42aeca9da1c4455951568ab42976485462aca34ebb4c72711d51d1f4dd460b747899372545dad4959ee88a0a142458eb36a20da4a93eb522228e81828810b69f1b4638eb348ea06959764fbb6869b0a5c4ca324f0140e3a203371068985d1bd4747828818a647d474b0f651d1c4fa07438890351c8327c4f91545ab4bb28c28c83278a32153e5da074376c2c2d4a1959035d8834ac98ab4a9a47012a691aedf24049faec334bb4d91337d1e0a515510a1458a5d450369083819a32728652c8561a0652d03919de3ac5)
(k 9 15 0x48b341545d9e4a1a169f26d729513eb50f18e84fbc60a4fca1a9c4887b8f2955caac50d0b5aa7c4d455c9eae1568327e869d88a141d53a47542094b166ea10a598e3e23a829da9a9b4348ea952028ea566393a758612a9119a216a162c7454d8b015591f2869b19a0aa735a8789a239244834ec9c275070b4fa3c80922142631fcea3b480a047513731880a0616b50a13a88b3463a9d03f937473a82aa05764d434c2e029567885ae44754248b345da4e2ecb394e169507550845c7483ab9229d558a1a5434a749093b27106414eda1c2d3ea309d41946444ed23f3531869444a890eed8584fc445d93a51be44f89d31bb41446131cd4185da405f213b471473f10e4ed0e2224ef9509fc1ecee1a53e88c2d9e14480922690691e58a938919abe49aa869392d3dc5322e17110f2308284ef433f87f0f24e98e4e544a2a96a89dca1a7c8b85bb556ad)))
(br 104
(k 7 11 0xea10b40a8e0228c8b0733aa3e3a4244ebe48593b11047c9e022761228e171d4fad47ca022071d405560a78193af913a55c0532c523a0a19763af14c91d3de22cd1434a839d0d3a1069d93a2a254990eaa124e9d899134adee1332b1421d5320554c87f55d0c55c9c9b4ec760651c51a6f1d0609d68e40e3aab1564184a99aab51a7e16ed)
(br 124
(k 8 13 0x425273042dd3224f151328e99228cab0da2bcc69b3ac4d4244c5dc9c51b252aed20628cabc0c5bbc441c9e2640cf1203350c3479324051d51c9c93861c9e02b782a744f92a225014e8808c38ea3c8e93aa30e63189d51a7c9693a8e89d474aa999388f0da8ea653608b8ea7427533015bad48d8ab46e12132f10fe31aae2613a8da7c23e068711e4ea36cf122a597644cfb81aae6a11e519ec8711e4e98c3688f274c6cf2364e9e29f0f64188f3c49d31a64899357daae4e44c89aad6ead13a10245c75562269d6489d60855c74c913b015b8989822ed0349e031d20641841c9d0380a753222cb70c645a1c40d16992265b9039aaad5ac5)
(k 9 14 0x3eca13244156e1d47dc04832167dbb50a78a74418fb64b348293264b14829111e2ed4168e4144455644532fb5d89693b0580884a0222e1676a84669daa364894a2a1db2988bec6488f88c0426cbb3190616a5d98d322152761c1656952168488da4f432a72b828479432742c3c451c9cd647a742e622828f18e8609d447c14819aad45c9e2508c947851c7cb924e8f24e8faae6aad80849e0a732228298c28c49c851c4e651a760a1cca376c841cca34e90144451c156a76888a126323284a36a356cd5f69f1426083e94f4313e29d6f2b0abca416e876f5b8a30a7a1add031d4e85c92b1105d558a30d28f4f8ab2e49d5bc144eb259a2ac4ae0a136818eadcc96280833ea748f6794355c444ed16c9568ad0c967a8c4455aab18a649535b9534d8c933d472f11620c8b09d28e3a5698d32415113b4ad1031d558569469514251a059357898c50a32660a9d20acd051a4f054e8c176a7c414ed4f8cd3b5332b1824fca32656a62888aac2a3114150299668a32a293a64c176aec445514d5daad045982a107350a52a3768a34e8a356b25f605191e5bc74ea23c9d99ea32dd021031d4cad4648992ac4d94e4e85ad153255a063ac508f4f96e558cf1f6ab8889196e49cdb1d445321325753545a74f164ab60303)))))
(br 136
(br 134
(br 86
(k 8 13 0x42c3a90f232072b28f1325644e5a2c6624fd4344eaa1fcaf27432aa48b24e808a922e276ba291319b431633115e45885cc429c9ed7454aa6454a4640e5627e8dcc52b2369fd550a133234aca1cc52a44d1f48e8a50c45c4c9fc0e6aa727a14f3f98829cb991cfc4593b2b49eaa23e95cf49fcc52a22d1f0a98590b45c8c54a3ea184c9de261ec755cc9e8aed0999f90318e5646cafcfc21e7e959891311a58863a5a565a2be874b453a8f23a28a340ca5a3622e8f139abec2e4ea51c6b2871f319130c63aa2d6e28c632e46117289c2d1a22642d467b678891a42a646a715791a070111713438919ec6309faa27b22e4681c0447cc645c4d32b5)
(br 74
(k 8 13 0x9f3dc89a9c5dbb4558ab1e67e20d017b8834594c29d864f9560ed31a7cab3c839a7c5955d76a0d3a0c69f7bd0c618ab488734fc6c4f94e1fc3cbb448b0d7210143a42fb1761e321a38cf95bb448a0241b0d5230cbb2469f5a9eca190646d1f0b530ea23ac9eaa49d1f808619fd1f13acf95a3c93a3e18c98a4eed3ed3e27c4190b4f9a44f9768d1da4fdf675aa89d42e0230c49dda7da7c61927769f6ab23691a26cfa3a8c50d3622c5499a9b28e8e22ca924ea188b2a4a39fd545187b9fc8b589312429897d5347418b50c6a34f82a4a31fe4f4510b4d92742e973180847d474b24647d474711f4aea293a173f0f617c574192b0f3032d8aacfca621d5d26293bb44ae7efb31d0d7699)
(k 9 15 0xa72ed0112b539072116eb10a74295e1873f0af3d90b4390ae493a569904fa368a27d0a22caf3a83d9650509991a3e93841c9d2b829f449d3faa820cb27ba29d42f89f2ec83539471073f45927475ee855487d1942a48ba393e27d7685588a2a3c82a7c1ee1682a34aa8a324e919ee8a755cbb47d9862dd4e22641a57051f6755489f13655becd15c851cb44fa149f921a3c1429d3e5dd1451c9f428ead14cb3489a0230c3aa2c49eae83a388346e7e27d0124e49eae83a283baac2a475aa8d1a29271db2b82a0e8627c83286990ea8083cd0d06d122c405a245b0d1e4044ca9c8ea0213f45a34419163ba66aa651da52df67522644c4897241d0e4f0528e405866888d53cd5461564cc744c9169125a93c04404cb451134592744d2b769d4a1947898ed20639a9cc395c156e44c44c3bd0d56a711a29d8629cc33b461c156f2b1453ec8b899a2136d15c9d416e4ad1da19cd4e9f1239e868c9e8a3ecd19ac04a28a2a4ea355e8e5acd121691a8e7e0fa2f927b5a642fb0cb2a8aed252a2a6a17275aab46868342a745d9431ec82add3e26a1ec519dc8ba38679ee56758988f28c46aec4ace648cf60ea35a05469f5c8a726c81a7c938c340e568f10b408ea46a8c9388d2982bd1b13a29ecafa0a4fd31514eab7081cfe3a2073f24e85d2e6244d3147c1dcf628ccb27a2a6602b5)))
(br 104
(k 8 11 0x27e7a08733df69f0cf5cc065a1cca32027f93a6311e7514e18c7580a7c4593a47b3e3ab507d131a2a3e266ab7d9d68e2e45567f0b28a132a385895455f31f232918b68953da2b7199bed3e51489a329d8e8992a4679329d12a7c8ea4cd4c099aa9d55329081d54eab995bb43fe7a9a87ba0cab28a99145455331f1324c53555bee8e13e9d11340cffaf8ea8d11e4eaac5163e998e88326ca91063da9c5387538ad454b0c047cccc7357fa7c8aa6656cd)
(k 9 15 0x12b54c1481ad46682c5da5a98ccf047ac51705959929507caa63a40cf925664a559a1125a92b031625a956f976cc4234ed818ed0b5478fb0595ae467a564bd334c455cd53d27a0449fd172faa88b98bb45553a265e255c760619e55cd44c532ae96b1d16a2ac97bc6aaed7cab426695a760a7696a143819f2ed0b57c952cd9885dcb45da5628d92cd12b4febe2532ba1bb466a0a33867ad4ed12b99c153e3b5052accd3043fcc64f956a35d854946cd64cf52a19e9aa7c14663a195581846d55524b5334f96d13b5d13e5dcb657050f6818828ea9f254a995bb433cab4a851cd43dcad52cd5c82e52a6324698a7a22c9576a2b03097a630376a5a8abe46490e21c99a289d2e5da46e2aa919e5d89998d0328e2a1eccf21cab66cd55afb013ac9a2bed9a1f4fb2547dd55da4ccbb08393d5499bee0a27c8b09f46899a7d3b0523a11ef7648478ab56ccd3ecd9a81ccc34cc61a549f9ab345490a2a7334fd2aed1da49ea6334aea746693b359989fbb438b344fd333ea755209d99a7f5d4ac16562154511a2dd2b44cea55a2c55a9c4a8b92b45c8ad14e9d2ca14a90fb64a568a1f645d7d574fe6acd13a3ed299f8c393a6633414f5da1aae4a67e9d95c1607190558ab45cd45488f81d145053229c990ab9abed2a2ad3e549234ac47c0c7f9573545c555a2549f2469595f4d6668b256af2663fc678cf1d53eb9959f32d04c995f25560623c9faa489be4aac0e8a27c24e9961be461cadff1d5a899bec16a45a3cfb999330fb23d0e8d1f647a75533505ccb52a2e471468999cd2727aa94ecae0b01)))
(br 141
(br 134
(k 9 14 0xa782adc469625e8b782a4420aa75b9469f1054fa3a3c44a8957c840bee0a9f475464147516a53a7c898a74f8eb1d5b924618d119e7ca0ac3958c38e9134244ae0ac35b87dd447ca0a9a88bb1a443ed3a415723ed2a9f0f14e848a9cd166c75465d1221cd3e2449190b4aa7d7a2f4789d4558f16183c546bd689f684a444252a0fba9909a19cd4e9f9a8c324275061cd632910a37da7e0a3c428d1378ad495a620ff3778b0c1650248846cdd43098ea14545494852b8282351623546454cd4dd1df21e25564298cdc5499b49257138e89d23a7cb4451de284a5a4fd539891519b05a49f44d9865b94ec5488b529c950a93e92aa34fa6484a8e2466a55909172fb1159b89510e5e93337849f68b9191d17a46cd43baac8e884cde8e2f48d11ab19aa2e2624446a1253c744f9355588aa9c45cdd1af91234d5f611b1584af546ad)
(k 9 12 0xbd42d1518630e2af925a7f9f28480e2a37ca7e2a4d43366af91871d0c5265871595b4466884ab4d14ae2a066a13355192121253cd49994ecda1a7c6682dd9aa711a66ccce62549d335872b82c6415a9a9a3158484ccb75c89962a3abd1325a85896e31532334594155c4a8b93e8715098b473dcae0a0b7459372b3246095a192a32ac55ab59b3514204b4584cd04f72b62c145e9426286698a99689351374d5174156c5498866cc49aab445b154e2f27b146771e28b5a8bd2d4c118a9968c75f31310a4c42ac55a8d9a19e55b355b350ad66cb5f213f27314af95a5058b5319a9488b27c62d4d7ad10d12168e146bd6487328d3e2f49f161a3a2d5b350e24c94217a9127da2629352274156be42be5ea16a657d4761cae2a3344d8e651be40e33566838933495e838d25f2910b9a9885305622e57a29d872b2be12cc124285a188ca14c1a9919135389534926ab951a7e0afb))
(br 151
(k 9 15 0x62a641fdda8ec0c3b60715056947157fa131f1218a92b14721769a2346122a52b82c64324bb7684ab24389724aab6321924d55abd8486789928d77210a35da571982bec1e2ad5e9a212751542c123a9922a78ab5f226457c5457c165604e98ccef908684af42451d7c8a2c550595a06994d884d253540cf10d1848aac14c52a4cd13247c55f281931314992b5e24320a4e98a608c518a75245322831504ca3e2af922b0911d283157cbc55a7f4590520a84af4d113176a6a82a2a2ab054552214268c563a22ccf22abd6490911e78c555af91923463a08d769a24c97b1d3f87f2d6671024b23a6367c0d471313542499064a2c995489aa3e062dc997cc555a0e6f90ad9a846a64acab5f315068b04ad4689d8a322ceaa93e56e146479d447a359e1464dbe430d1e4dc0d331d5a9351a31d0102634e9371d818b57cadc9a952455f2ad1f246a5a14981a2c54b0c22d52b51ff238ea658a0e6a1314399f69d121609329523a4693f2428d113459869d5b932a91f62d43ecb5a2a3493a7626f98290513645c54af115438f6458a9bfd36b50f64c51642439aaa4758a8b4e8919acc54c8a0a12850855a9646b31536b717222aff18a8aa3af145ab478a4e234991d48510a2dd274c93f40ce2b58e890bee0a2dd278a8c342489ace472b60df03898ea21323b39648aaf28483990942953565418ac8ecead9ac58e2a3c65aa8c7c4889d13a855c9fefb9aa8d7b01)
(br 161
(k 9 15 0x82a12bd031bb5928ebe4949928ec0c1ee4fa15da6287d13348c243982e9cd22a70f729e5627ecd488f742aa4399da0e67d29d9a3b4519f4a74e82754e999db2b11b215ca7e0b1924e429860fa4d98c774c92149dda13639bb4c313a76ae4819862242ea74e6142ed42a9e5629c750ed548ed3154230c40a9d3a5d0f227586274a93c44ea85da102909e29d2073f5382f4b553a04a184a145089b13a7790a622aca310c9ba891378a663a1747ba148ec244250ac313628cee9948898a42ed0a34c9da2656b4912b49ddab90bd09d9588590c14e6a74fc342260e69f84b463a23e89c758a49c3163b0322609f5ca3427d1a62a0642fb0a32849d84851a05f60ab8e97481538ff40cfb1354ace61448181a9c48535848ff7da353e24429e6a9f07da3502bb0ffaecad2b198283d9567718c6489aa0a8ea2507030f98990590bec38a4e4691d8991d8191d85b45dac1226207138e8628b576a6a3b4b540e3b137c93528a9a9357ca0713848426071d13f350b927442556859a8851729fcd55226258cd52b4abb6320ff3a98af910b2bd42a8a621dde31d0ee5d8f617a49df28e97498bfd076b1ee315f2156913c63a1f29ac7c4890378c76d6a7081cc4f18e9132ec7fa8c1ee26a13c5f2b50a3989621629544df2146a728eb944e6afb24610aa2ab3235e846c7c27977237c8918e830af4f917a9111a3f891a276f51cc6b19ac242d4bd07941a7c3c96a9516a2f5460839f9ee774294423d564c83f8aea35e84666a4650b42a0d3e1e53f3dc5ec252a6198898a461fc9d93a6e5f13721c9d31c4d4224e8326a5e8614a9fc4188321d2abb13e4c50931a15624649fc7c0aa7fa8a7e4ec9c51d072b0539dd561dd331d78bb61aad)
(k 7 11 0x95a74ff15a629271cd6af908d39847a7e4e62b449ec0e3b010ed688ed18b1d2568ec160616eb51038e85ba865293bb48ea5693c148294b40e3ac57cc4c84a064758a4cc4d6672b0de1233744d164ad4e2769bc243897250ccd1a22ca762895ccca74ac0e0b19)))))))
(br 93
(br 102
(br 131
(k 9 15 0x8788a543bdda252ef22a92a52829fd02a11111d4ed4a8819fd0b10994bbd02a30712128528d029b11653881a1c25afb145495f676c0d72814d89b088bed093b536810f14450d4854e7b26686a2e81a1d2ad513309b92a05422066a92b3bcf6a70c68b9173b59e29ced3d91543486beced3aa8d2ac90f916a76bbc6a909222fb0ce38bb573034d8d548446d8af911b4868699bbc2e50b0353898bbd460e21c517171164d94e5cc0caa9297e81ce67298a885253452062be6639c55daef5081df29849daa110946542324f998894c24f93b6c2a32124b41cdf68b91791d15f23bd2b769c43b4e248d1720685ca542fd0e6518f7111da45d5e2426353b552a8d1fe495e2276c98690d21a7fb15f243523266ef0fe4382bbb537033690313643c8c252ef99bfc24b454ee0642cef48666f1091ba6422172386b551610f3322264c0c8493723098be64664c6c42430be6460f6a1649212a30388c347e87e9861a4c5dad523e8690d136a36492522f3176bc4859de22486a4323318ef1ed4641bfd2a1f66321617c876288b77ccc8598a4d94326cc531c8c142ef0bec54590e4dc0c83018e073ba183fc3517858ff7788695d36a340a648ea0a475de47505909f28b8c923a82ad5172628ea2aed958812e484a2e3559245d0940c6c3b5723b5aa631da3b65a908f94147cad48e9f30927b178d9ce8612a469cd3b3fc4ab243b68633c2d4612a629454f5fb1712a5c88ba85faed09f099188abfc96a4af11fe78972ed24a8c8ff0b97e9669290c14315e2242c57f9731112a18c735c9177e839ae439a55218cb5666284f932464a230d13b7782fa2c676293681062cce2232676f106721ddab92862f90e9d92324b3b4db56069f)
(br 116
(k 8 14 0xff42daab51fe496163ed0b3fddaa11f67f8989c4834961699076cadfa0754ec879a91931643237f9351572524224c5328e6ab985a7c42d328a91b1330b6784cc26470d099848224ea4c5331b1411b50d4cc8dfa2671d4d42e53e3f4c54cc8dfe22aab1fe84a2228d118a890a92a391a65f6c722a18e3a14315769311db153a885c56524551d3b53e27ca32167da12a10a385ca48da1a22e1684c7442542ed67894a831b1028dbec8a82ec7637093fd0d1298699e988a5ca62b0b4cbbc4953e435324d48ca4ad5448ab16a889d4ed24aa4a4246d293b4da999884d98a888b52e5da4edaa9f0fb90822e4240d15557688dc85119e9fa53e1a2048742e4a999180e233946a19aa043c8ab4890311040aad42ed0715a8fb49522d521654c6d484859de81769254c55528e522054f88a662b03)
(br 119
(k 9 13 0x475091294cc34f908945612819f6207153e51a0ed424cf03678f933d5a0c57cc5c4c6071d27a31e630913d18f3181c5498a42325310becf456070d4ccbc768894099212981a16812b59e296456064c4a184ca442e2a1ee12c723af1121859434ed3f81c353325142448a16791d8683c4ea679159489aa44a19c5f2935693f11b3111d4a502284712631d4a51b1512a8695af91094350242d0994a3a4350911240ad5f2cf5189284d9b49598c0cff27a4c464b3e4b09192908c96782a8ea1b52ac998c34314a1a4a629487f93c24cda1ad1353a0c544354612b554c4c543526f94cc6c46862c753246592142ed1da9f25231d038ea124a6368d21a1bc5d4a51d8da66623b49f076cc4769f69998d174a5428d25229ec74351b988c713d99bfc49889a986fb1c6e82998a824d8b1712a28317499924694118b314cc6df2424fb25278c0c8e9f22629f26d1a3c53264c6d9efd)
(br 125
(k 9 15 0x31c31d5a19d8b1126a868716387140c6c519fa2e622648a326ca76a8814850d4cc8c40d0d142c90ed4aaadfa086b1d569114e42d1927f1143556956a8fd4451522a91c848a911559aa45637031da88a2a91b1c256622544f91c35325f093c55050c776c948da5f0d4c95a20a9aa831b23228592435332315640d722adda31d0d4ccc5fa4650d23286cfc246922b683152328b91b31dfa31e2a1548b10e64c6e1b316a9b40a128d8efd46849502a382845e3646d2586a8c81a1a26aa0a8d8efd648439364a88b93662c5462c15031b3fc28d1b8a84ad05fac724693a5e4be4242d43988a782c35320c63fc342632f46e1a63a069b10d4c838c6d26ad22e2661aa704cc352a4c498a34996388bc150d29292c5502a36aa24828b92549b8880e3354aaadfa11b4fd030d1223f50d07338c452aab6a892a2e811093f69292c0c4091622d370d1fa8aa1a434ab88a553209321d2b1104990f114ab555acf10d4a833c858a3fd0d97896a62951370d09b81a4649b163607124e368921a262389d4ab0ce998da229551911244a712288a54889fe8aa5a286ab9a9c55af9)
(k 9 14 0x2662a8da22ff1fe8da2b051234f891a658efd07ea228348d1b4cbe4246fd1e2ad3562e444a7a2ed503dcfd236abb50911b35646ff0d5918889d48d1264c556ed0a72ae6291b5656fd4a882848c164aa31e2829ff111152c72395bf422e91bf491bfd2a243053f4ff5cb553e3f46a851b55da848b9244a182cfc355da7ecc48d95a7e9ab15146146d57f89f28cad192a110e957ec8d8e444369171d09f4491a4452a32542670fd44662192fd446468504ac459e444933aab491882a4c8d3251219288a6a9567a8c28650cfa9f5c83e8cfa1a4d5a26a892cf232229ab3d2ad581c640815ca7d6a494ab488ff4a84892b11122f9142c97e91d151818b9498a126d9f053f498a462559f114289119f050958b96a7521681a2a91892cd4f112792c159e8102a9371b4abe41964a495422128bc6d114952ac9518f11fb2926214f81cc5562559f110f144853aad22f95690324681c4433c43cfd0981d0c918494d62fd0e3648d1146c318c9446634381a6c8291b2228323688a55f220c9489faa25f88a542a31167c9607271fe2632f44417c87a194f1b7c92344444d0cb1a432f0be35c6e06c523620c3d94327ef167a562229e9da870392c2c12b113c59e42d1198911554f128a98c6df212b110a33112a64a8646fd4c88c8909b5371b1065cc2c5ab3c2333b26646ff10a44867c448dcc52a4c846d171522f2348bf449d3542d19b0899a884cd44da05140a8c1ae769f0a3a8a6646204918a83ea7c51ad4ad24a45a5449d0b40a429967c0dab0d)))))
(br 92
(br 106
(k 9 15 0x10120e48e027da9c85a0249df6a30cf3f636244768ed9fa4c98a8e1628e46212830af8399e932760639dc8e1248e36a72762432b24263839096787d94e7e9b0fb4493b151b1c5e46a340c3485884a347d829237f9333b491c5dfa267054247e833a6ddb2b14348cfe2bd063b50f178388d133319fb2b27a48e6a7e8a38f88d98c5e0219e6090b3f60e8da4c8da7e33a6c5185192d58d8cfe2250f177d85187b48ccf3c92357c9c91bf48b849d627f13f29a6c83a4ca32a6877dcb48b87317c877dc6c18e0e112631ee470986a54256909f48d829237f84a89598a472b7e8ff748fd1fb1b2ae7e9db23868fd49c9322e2263a369177e92146ccc9aa127e8fd2288d90c8e021fa3f5db2b0fd95a4c485173992625a909fa769cc889da6395d0c8b92d86a4233c8c18c909cd1a0e2734863245dfb3383846c155d232ed0ab33c638894349e0b2d13188a46fd1199692d7e8ed48e4f1710946e6245c8da86cf2c70748e5a26ca8c667e4c52393c342f8670c6a344893cc5230a73f1fb1b36848bf5094cc4994757ce71b67cd5f69f061a18813ea024249aab5f625f015445ac461a23292a3b010fa7d96b0d11d4fbb4da1f641a54468ea40a6c7da1a435193ec9b28a8c8ea329d8fb8ba7e46434fb0874a9194251b49ab449a02424ed869f6ab0c23e861a19558081aeaf4f2769acac88aa290d0e1a4cd2523653ccf357da7d9e061a1a7c24cfaa31464fc0449d46465414953efb60841876ab50e9506321d62930ce4383ca5486a248d11a4ee867d31a7c8687ed15f65a8369c46776a6e0f03)
(br 118
(k 8 13 0x8ca1b0b216a310d1358cd0e16ad13ee9099a7e1642d46434c710386888a4b0b3da555a4d4235f6c740c46bbc19cbe3da55fa0ea9331d0316a3aa7dd3310b15690d3ee222568ba544f90e46bedfa033c0cea9f74c8c11177a4c0f30388a555a2068bbec4692aef7e8a943484bbdd2cf092a4c9f819031254091146a7df610384a1688a35dec10a130484a8e2e26c519264693681818a294e40d368d099c5c228b2409943988e869d68a2056a937780f745889428d5491710f2507b19e5699c1482a3417c714091a48d0eb523a435259881f657634cc4cd025f26691a1c33a6e8a754f83dc244acf64c4789630d569177ed8c419464ecf70b15a3da1d2b07)
(k 9 14 0x19eb110a58c1c2130794a8c3d99e92a2e46ca37dc44558fb435464248da167d3d88da159e46d3f22e42e574548445e3699cf451cb492c360e174a189f8f89f7dcb58233c4ccf7112428b831927457d895a4288aa45153d54a16670714328721287038491947caea7aa18b857a54287213392139a7df6c146c1424c98aad11348cf82836a856245c4c51267bec848fa21df678974222cf305f624d1783c142f86721d179192945c874160e26b6346c819de6767ac52a1f7350679aa7c26df6c7222589829526240480a62858e84acc4849f643a2f231174ab062241c4f91f28afb4ab060a490858e88dbec8bc8c848533be2ec19a85919484a5442a6a7120f0b9484ce928bc1e0aa146bf4214ef558ef498871de1752aab24a869de4947d9a52a938890d0fb1f72588a5481878bbe3a3c48b9f71186a4cea2224268683c0c28b1f54c0480a22ef0ce63892fd020e6b2341d221458ecbe0240cfb48d071f67588c351a1f6950773bd224994f1094190f234abf43b9034c5071060da4543c8d224992d0cf968538dc5c43bed094ac3562ad111778415118691177a8c869dead9f91d0a37785d4ac46624148691d436168123aef83882c9420491c34f7110873e8ea82ba421c4cdfe7596a1a21c40aa49b82888aa4ef24c9b2124d9c63b074f90523a2a60b070f62667b4fc4443877c4526ad67847602ad133475124ac91c34f7110754362248c7324d038e9014452182c1d1ab5)))
(br 127
(br 131
(k 9 15 0x354ed41482a3a4065ac50993894e1da7535458d4305a4bf48e880d160a7e9da296fd918a2bf5053b50631494bf4ed0a098eb70599aa4445aa324f115115131b1667119685493d4b58b63829da4c43a9234cd04ed093a091fa4c148da67297ea54959f6998fb4cd1a42c4a4e2889d280cb5050a33894e4149980c756a136b51d29927c26731969339ea55aa2643ed23099b6a63339692b4cd239ea54b1a465b4506da829f6669f62c84a584ccb54b4ee162a27e8732be43639586a9faa71454ca5afb3b43f6970991c347d9238495a254ad404469371d10e26e130d5a884c8dda23e86d8c29e6224d5a425414a52b1b28a56898bb4ea15ba2c25414ac8dfa27afb2367da4c908997ec8d8af90ed2665a9d84f58a5163b639585a84cd8e829316aa38d890a52c51622aaad94c54a099228c8d32652fd056d54a12af318abb666ef)
(br 96
(k 8 13 0x4cced202d51058c9058089311b057d896c4480b545151a2bcc62bd270508d1aa94a0a93126b18cbf6569511a235196a9da1f72d4758a46c8dc6429d8ae918a4edab019a84b622c518a8c91d80b5449dd2ed0a72658a4a8e93149533bf423439b160a18a4a9cdfb1b95a7c2b446b15f623ac580be49d93ba78fd4146a9f6563f50510a95bb5d3031165895623488cb4122fb1f51a4cc558a23446932a30e72b26a22d22504fb0326223495848992c494a628d8accdfa2670942c0e68d2b4ab9f6921327d98c55daef)
(br 124
(k 7 12 0x77a8486a5416131a561a809deb50af5bd36438fb1094ac35da0fb96a3b0110f0d5a91540d8a99077a3a999898b1b12d25495c050d5a895a3681a658b11146455225796224e62c8d034c90349893c04fb40d0e4b493a5b2b40e2225a24e6afb1412134949bbe36ad1234c91d15a42450ab6922a6959898b1b778539ec4c94e0f7094ac8e1afd)
(k 9 15 0x74a227dc9d092128285a98a56cd6224446ac04ef1dee98eccc778a4a82a8c751124f1995bf44d4fb20a9ac644d5fa5263aef49c6c8e8ef7695386893569463b4568ef4cc360604cc75deb5316360fb51cb5032061170b86ab496a6a8191b1332d7792740e1ab5077a068eaa5358d92b3be5ac588888a4277ad42d5264753e2232d0a999c7532c518e5883bd33215abb5d249c26ac751899a98a99c5df1b1d222e1b0b1d246d1d77ccc99a9e436a219d3322286cbd1627c4ca2637037e880ad4b120299041cb6a70d20219d1b95851cb50986a5495a7648666485358da7c3166620c93588870c599a0d5a4043da5546c76acc44d521809de2b4991414cbbe060b53153e4598f01206ef0a38f863a8e66fb88833a027da7c2b60228df6c72170d233036a811a3e99c8b2bddf3310d97c0dfa16158ce69f31c4f98e81c6428cd53153e314a363bec23b314682fa4d622b42b5162127b50a34b1948b14cc3e8937dab41c662b53a884c9d5755931282a9cf45698b494cbbe3715098a0276a1cb15691d3b48aa3ac523a49ddb0d4c8ad3ee364350b2a4b120286ad48e890c7532c511d4b4ea1d5425a88b26c875890d20686c9c86a3aa92930b4cbb5d2162234b1ad8b13b52a5165616264d3c5392b4181c6462843a1499a829a9d56240c36b1c4ae82a94cba429c95948a8a5532589930d7e91926228e930d0ad1214abb6323b49ac25217489527e023b495106a312a11a8b41d5e1b3b1f64744f4fa54ca34f537217488eb1c4be3b21808951da4aa8c98d5c358c737916524c72f86a65ab23))))
(br 132
(br 106
(k 8 13 0x19efb202838ed2148d20e7d4f901305074ac844f95a4a88d099a86b14f9f4ad11260a46958c88a95a47e3a12a8fb05fa234fd83ccc7ec8e03170e91027ec05320933eac480a6491ab62a4041f64e80a6442d2380ab4f624701246fb216918877dab512c71317e8cf14383ca424c631cc878390167cbdf6204a727c9b122ad20248b244dac4329273e95e1ac6f18d36990e650d4b31831a65121cc913da56470d1438689f24e9974858a7c23582a32563241c67ab495182a3276a1a7c3064e99928ad4942555b0715ae90d64d51a33d0756c0449e7e9aa8641e770d48897d3c8ca1a511354555a89202c12028691b15b2f7db3c3b50d5893e56c1d0e43501132494b59fa2449451c367e4ed2fa7c542bf499788d4750d9f895a190d1024abb48d9dc1d3703)
(k 9 15 0x4343bdd23f491ba58e246e986ac474a0e0e940d15de28c991238aba61aa11564062e0e7331d22ca6b1b77891ac61a07350bbd1910b90a0677956e91430d76a14609290e72f50a322661a24645cef39a8450ca4516470d838247458ca03170c1285299988b1319aa8636ef11991a62c715507332cc5def920e3e467cd6360a164a9d0191c35fa0c73e4993f692a1042c6cfd509831982a34235823e424d5e286f939b05f60f6ef0779cd4307768ef2248d91b8bc1c2648707324d421ce86ef8dbe47c9173e51a45d6224e99bbe523e51713239bbe36c17e831ac418c8b8c6f964a8c4ecc6578634d91248c9b21df2990a1c1d924c8c98d9ee1a9512a41e062aa92c8c21e4afb7c955494592865552532a44256864c926af778589154693243c0c255fa9aa2a49caf21e4af91112931d469320fa57c544c963252e912ef8d90140cf912585a3649606a1bbc306067ca1d561428d26441ccf77ac41567b9aa524c907588930833bccab1264ab7ca4446d4312b2346932af0772550341a1e1a454b12647c92f4462a3e562216999ec38c5488a8692be55649485c553291097c0d238a93310d40533233d8f94d492c45128763ab48389dc1dde438ef4951122e7c9df071354f9dee93990315af90e21fc438e68d4a9034dc1e5223a92d7d4323af920a4692127e93c0e7a56bec2c4998193d4fba426536234e63e64a224ad1027d132a18ebbe3628c8d2c411a77c1d0a0c67799e8112a44a3546749cc41d0a7495a4ca1c41d1a18d4674849c6c9dc0c8092b234ca6e1ab5))
(br 87
(k 9 16 0x50c1c83a0286a64266a13ee02c120e8ca021430724719405527c92922a80a328bd141ce4efb2533313550c6dde454f91f2244a13dd161afd04cc5c3daa460bbcfa1fa60bec7ebbc8e8f9266efa2c1d421e288aa4a128697a164560e29d2591a661a2a50d10d4cbbdd2ed093aaca28f955a8421b233e439a1b07a2ac5fa3ec3186324e8b0720e3ed0191bf483bb441cc61846d1f5265149b28a6391c353213320e7346a845163343162fb1f624c7d8fa738d895a2e779f65d48c4d51a589ce8afd60a5429e1a50dde08d5389392be449a66ef4343c5927c9113e47ca368a23446e2e938e9c60e4348908988a5446d12f9142475124adf2ab12222d421d4871167b54b25fa055a2526ef11d2eaa5d21f681090becfd88a0a951f6f908b28a957d90728afb7c883ca50122e8dbe51177a34222fb45846d1afb7c87ca228d77aad82c51de7d8ed83a36203231019198c488c283868fb3e50720f231f291c6ca1bc4a192529c95406470d4c91b3c480a0e26b1b7da547d915859338387ea2b414d51d22b118d91d78bbc8dbe442e02789f676a2a4760e133012451d7cc3526ad0c5838c5809052470111a8ec1c48e024cca2c8e0f174587eb052318245c9991c04919da07378cb65618c1860a92a4d2309395a8691c843190639a4717a2c1d2a11676c2c589da809b51509125493a660323031a65024889126476a556224299126918ec1e1ad5)
(br 142
(k 9 15 0x1330d4648398301156256e919250bbe3628a53855a0699a2c45e931b77a843bce655c6425699a2d570146bf47c8f90f977c6cf1435260f932bbc4594977c6c81881a2e768bc34454f977b1d1a3e5031d224ddf1b0f988bc442de232c3491a0648d164951150d06c74c846d26ef26b03133809f281a16c710d8d91185a068b55ab477a0e1330114e4fc1c4cc0d0220eef40e5227c5395307099818a14993e39bbe3613f252068da14ad23681a661a444e9206ad22a4064648d0b287032fa658ec520a18a9f838c774899a4628e16c71233898a9f0993598b0380905203270ad459330386b544a440d234cb1c24c9974a4b1b12946cc750a35fa41c838551961a9921a21b0748ccf74aa47ea464961610b77c560e43494a1b0781a85da224c908b1032513ea781a1448d0731c82c6d3ee920e4a50d31e164347eb1e461f32324e3609298eaf114bd1b223010c63264b0781a658a3bc2370338a344c4508bf0d8d91b4360e9f10383850bbe3622485a8501789233c4495119f92183c0c2fa4a77c6e1a995a841d2340c7e888c9606894fb1448d3e4058e41c82c6e1a4950d406069910d406064fad5aa9b)
(k 9 16 0x8c8c180a3413f057498213ec146841a46991f6808e93060a9f96b148aa02495f23bc4d49507f7d9164af955888c94808a37dc547d8ab21c41a664af963ab40b18da1445cfb64a8d2a41422e9f88a1499628ab1de8d24a7d91577ac45595214391a0d8e9924a286ef255257d9254cbe55b0d132132831f2ad28e5a254ef60887086be55a930eea38d8c528c919f6a92c4325de4ac91a7cef7da2e324b192c6c22e43ac52a20aa11f6953153ec1399031de5f2a4388a142a7c7ca5a22e738da5556fd20a495037484f845d3ec14abf428d8e2365f4953f150c192c15f63ec20a9328df681c9492a2e28c64cc5237da561a2ac4fa342549f60bf44cc349a8ee14d2a4fc51a475163ab602d503eceac95189311b589f32310b96a371121640e220bf039783195440cbe319e60e17e36c94c90b40c7d040cef3eba5624c9074448191177c6d1b151113e6372d11a3e511519033bc81ca448e36f91df114cc356a08d88993033a480a067c8f920e4bd0746d9218c7588c0e1a99628c518af90f9679424458a751235488b4461a0c62f8af234a9232067cc6c428aa329113ac34186462547588b1d8a991238d8e686ac446df21c4ef948951cd0d58a35fa22afd22297bec7ea1b231434c9467898f0b22a779f2257159492b78821677a66c71586c1c7e8c7434c9519d2324b53c442c360e2a3232d4f131c2c72f77841d8e86a8c3533037690b41c4bdf685a362c480a66470d12380a0e16248d32fd21683bb6563f42c5f72d1f71b86a5450511222ed83896caca1cfdf62229abed0d26afd8d890c1d01132fd91a7c7e87ec8e028591b1fa8aa1a997db1daa9b)))))))
(br 97
(br 149
(br 87
(k 9 15 0x7d85d82c5421a953f8cd414e24352962be45e8c98a84ec6c3991b7885d2f62ac51054dd6a62882974691d4634e82c471399757b277cc94314cd8a89d24e952d48ab15f208b469221f48924552c52d4f7111257c84464ef907f24e4f056892544505093abe7b24e37157d87c9e34b1f3274448acbc4588ec84c93da2a7cc6e1a454918f916a5ec564f2524e8ac460299062c75fe17a54c167e2a4b522241516c53362ae907125418ac93daa6364a511868bd2545ed744c97a4ab349f9454a501ab90d404f6a99191b17a3a5524a90d405324512a4a646404952866b6318a43501284c526552c98a84e9928f0a1a2c6df2fd0bd788d120abd2559a1d2cd4689520b1b4cc3e4ce3a929444b2cd086be5056891727b2940893458915ebc423e2e1ec8f3248d948958297b156289512a5e9931517af10f14c9424ab35fa1d222495389cc18a71ad8bd222cd4541bce22ec147fbf6668b053a8652514a78294526475143294159a28ae912153c357a1d4912b689629ed5307)
(br 129
(k 9 15 0x839ad0a2227ea0e6b48a9c1da88a3b07122f938a3c64825adc62a652220ea72c50a11d62c1cb75aa4c0852660e6b538991f2b721a62886d7d6e7ec1d2621a76ca5110d149c74444d649be51e9d083a849d998fd122e946d5616e7516e38ca48d9f3050a282ac42163a1fb1d3a8c53f462a14629c4b7948c53f4712ddf29d498f90fd23a9eb16530725e17b57119316ae9bc56363160e850839f29d94a0ab7539cc62aa24e899889fa749230691d5362a93a850714dba4489924ea665e0e2e9105498324ea434d85ecc4cf45556851f23a992998d91b25f51101b191b9bc545a89534562f904ac363620b1b2a31138b3c414a8c36362a29492e4a4d6224d51d20258c94fd26eabc45f29d47929265050b594a0a4fd5224a8098af94e92d6e7f25e4787e935263297484cc56235722a8f2dc3b4fd5de530799820f291f30538a84414e2b11fa9913f3b84e8cb071053ebe49eb7498455055495617a82aa45eaace2e911548992991574ddf24de2a8f051225521c4894c923202f94eadcfe21b1b1d446d1119b1938935223194ea3c80a6423a9d76a1a1c46f54c1d9e8b1115585ea4488d3c88a3a5ea25361112f4ed4dac48e99a3a60a7e9daa10717e9d288aac7c88ed460e9d3588aa0ea125288a7418b1117ae93f5523b483b14fd5093a8b04688d76ba4fd4462aab9983a57ab10e93456299101314329e2e9458fd3a536a924a7e91574a22ab246494d1404fb20ac57ca74fe1da2059aa117a2a2abc951131a74334ed50876c1d5228476b45194ea2c829196684d5424cb349d92838b349d88aad9e67)
(br 69
(k 9 16 0x1110c92761afd21a2a5e22153a3889d1453a8b2f1ad85093acd454acbc4d61fb1518af149c1c4042a63aff74823e2b013fe227e8ed44441542c5059828733c51558bf4335324eadc18abd788bd80862cb6222b3118a9fa3fc3e86f629a42e9fe5bd160a415292b294c542c9d31176aa60f33115549fe8391541d0d7e84e96b291527521abd265f211aa11d2a90a97e8f14e87d23c715e84e8e24f6698a910a94d60a344c57c8e9175fa0714e93dfe750c57c8b1284429d2a91193890a9d828414baa105f2eaa5fa591fac9ad8d13a4315e24a62b0719a549191a274aa4c52de7e174749bcc52de0e2a4c514574cd4b74462b050949c4c954a3a254889c6621f4953262a4144aac47f8e9379412eaa4b783bf6663144360e7ca74b51d23e4c97e83e4e2910f1389660a4ca848288d86871255fab1498749644493f7885e98ad10a92c51ae98ac14589524c61afd16a4e97a1c459628bd275a23243c53a4a9661af93f88e9d4592528ec1c1661af9046a84b58a9e24659a1751121a850ce5651ae954c159f1b)
(k 9 15 0x34441cf933d7a9d20a7c8f93f44490b05549ec2f62a6786698a8f7c8911725e9a28d19a7ea84f6ab0b57899a20af14547cb35a20e95abc43a56acd26a9bc557a3fd1120e8a9fa7cd1c3fc862f4c52d4f620a7c9fe8890cfa428829f2bd1d5135b54a6c748bd7ea2228454942fd4452512d54ade2a22e9d157111054eadc16f0d4ebf5f215255b145594ebd19afb14e78c3414e91235521d52a0e24aaaca75ebf45e84aaac58a4ca77d87490aab29cbd0cd479564994ed122242a560a05f5594ea917a2460a17d6288a55fb1510d4994e14ec5048c154ecd275a21928e89182a9d5243494bf47ea3e1feac9754e314fd1d527054ac1c2d5422d43f4ea5ea745ea544ac7d1e2d4c53f4b11053896e9d498a918a7e97a24495669c42765282add4e12a7b55be636731f25455610d58be53a13b012c4829f2ab4c83459b0513b01162558f64cbe62220a86ac4a9748952a43dc3486be5fa152fd414202634153a4cbe56e324b511d67a74a8af44d498b25118684c89958a22953262afb0b7549e24344ec9c68bc4888ea4356ea99f92717a68bc44350a74aa59e314e92f49516ed18ac145c98a74898ba57a223150eb314a9114549aa233186bf444d6a23a3ead4bd929052f4fd4a89d22a4caf5a216a2f46d4e92a8f09d82adc254ea998688f152fd1054eadc548ce9962be6367f))))
(br 100
(k 9 15 0x1177b91b3c44c4a18d8b792c560622446d46957c88893145637038c8254a912a998a9317cc6c8ba07251f25483da8d2b117d851a5427efb8aaa425aa34abe4519f65249fa6f1506b40c95370383b34485f63ee0644d035b822caf89be42dd1626c9d4a5f7039289fbe44551d4a5310cf254dc0e0eed13a808a4c6c1cd1ba4c5507022d0a9d07d10a71a2c6e7f1913b015492514e8ac644d53b0129226d5307819f2fd1ee4587ebdc3f516a110747abe2e1f71b1357b9f63dd0122afb4c93f3dc4446c8b9181ec7549e371913a1ee36fb9fbf4398fb1ed5f07548578875493b112dd073f445e3a7ec6df223683942850852028b5088b54bf441e3a4762a405077ea6441d138d91622d36b781b141fb3f45845a64b72222744da564aa314645bf6962222749592d2c444f6af109454f1a389388a2c22c7b88bde260a94d9172f41c4d92f4dc92cfd16b713f0a192a2d9a22d3a4dd3f8389fa6c92a2d12a3818f70759fabc3f93a57a3c13c7f819117b87f0f6a957a645493f2250746818cf6a12649fa4a89668894950724ef94e93f127849214c67f250891ee7f110279ec6f9fc1d2aa37d848d24519322dc999191d8392545c8711e757ca7409951a6c4cadd022dc2656f134588b45c489361f313459d48726552cd13a50952284a93a89d204a922d0e2be2e14e7f0fe3daa489a2d32c50ea0fef9479314552341c54be47d87f2a5f283c5d464453122c3da8c90a22a94ca56370d)
(br 128
(k 9 14 0xaf08ba04b95a849cd68112ab95e93aa315e3d811a815a88ba053a1fa9d5e9ad474b26c2a57a2f62a17a7128c993f55e2f499495110815eba4fda588eb142a5d2bd3f5ee8b0a35ea2e93812d3aaf536a31528aa2e0e13186d2c8b896aa54b86845be4459ed8af720a628a318a4eaac7b86c9e231326a4461a7e9114d62a2d49d7c9153e57a3e5158b9175790d26a98c7c435471717a7ec8dee2f45ea0a86a6415e6d2762e8688aa8d7a2d4af22e9d7cc944155228d7ae91358b9175ebf64efb20a28c5a98a6b2ae2e28c4443148dadba4fd9a9ec749faab548558a341d1b0504ec455ec5688a920f051118aa0e7ea549190583a7482a2e1d3159a935415112231d54ad48a89d266464450583b151648c315171506b23e2aa31273898b2508b8a88b146b991bf445d5e4755222e62116a9116a391ba41ed4618a409ff153c462a62a945c1d7b330cf888994e824e26d6e9d92be449d3a49e1b110f9116cf5188d74cd441e5e9988f0cf9aa8e962345ba4a839d4994dc756a0ab46ba48aa1a1332541d3b1104594f374d53af90f948c4c6971122b2f4c96e83c758a19f11055a2e628eb142e499aae3a0675cc8c50c5445972cf9aa34438ea22d324760e9d7e8cf10d918818aa644dcfe4dd364e93213727537233e4a5b3d472508b9a8accbd3329f358a91d19c86a668b988b91367da969d91bf48b819c8b36a3455a266a22c9b28e46e924a97a462833345c1d7b03)
(br 142
(k 9 14 0xf70c5889fa3dcfd5ea2f190c52062e1fe7b9ec7f8837baac7b9fe8b5483c6b6f7262ff5eba40b751c7e0a22dfed10997c8a3688f72bc3da8d7a2f4f9092a8df27fb443dd4e3f4ff51ba424a35a655e1325e9ad470da587e9ef3f4d9191ee7eba507232425d283cdc3f63283a747ea0e2a499146bd74bfca5c351723117518d145483c8516434f909d7cc9424af17cc469622a92a228b998a5c342de9678be45487b2acee4842643daad8af926e98c3517117bc4c3898a33d237e82ea24cf136a5adc4da968514e990ab9f93f48e97118693f4cc0b78698a9d9f93321a628e33f55dac28cb9ade7e918a30bd51a6cb71f2c568d2e4a4ccb799e3149d7cd2ca58559334b7c94b67c444dcbe262a475264bd04ca4d3b3f26e0f0314326c81b15f204d96f5b44b34449f2c582842c84cf1214453145bdc264fe26662174bd2aa752659ef11365487f26cc54785d5b89129d32f916f9099e13a7f0ea4c8bd3fcc45183aa74fecf7885e8a95a93a1d5327f044b349d53a8df3438684fd42a94342a59e9fb444fc48e7f4354bf43dcfd8ba1a3fda21d5312b6f73fd52cd08ac15a23f4ff41552c520a45c48dfa82cfe8633482aa41d5ff3520a789133f11317adaf5d2344f14147b99f0d1522a56a434d166be49a85461af1989353462a18aa5cdc4c6962868e51d8b2916a4458a597ca2c4c915af8f91333133c1c6da92d7e963e4264715e8a5a64712158b31abc0e261ec9312117a68952713d8d11fabd136a937a8c334a95184496abd2a5366712628693204e71708aa4c43536cfa2840b14bd3e43159ad10ca234b23a4ea3a4d167aa6b68b13d4c4a931498bf42f4812b94e49a6eae22c38a4c19d3a2d4e29b9fc0e0f1b)
(br 72
(br 170
(k 9 13 0x22266bec3a666336363ed1b9fc148d87dcd646fd1fe4b4cd83a120997f9f6cd8a91f41c9fa4efb11a20e7166c6e0ad12363153f9291b7f88dc550778845c4cfb2264fe4f2508b99c1c3ba7e27e713459a113134589f9bc67cd64b1b8288d867c6df6732367f9194e973237eaf42472d08b3fd0538c6c8dc957a27f071073ed354c4e31b66854c8b8dc8dfaf9049626f91d2495117ca122f5fb23a587dc8e4e4444c97afd053a655e24af94153544546fb9f8264bda3bec5ec545ea0b0717a1ee6a2749588849a3f2723f5982cfc7e9255e843c445597a43bf52af98dc3420e2362b2913b116288ca4a8d9f67d22a67a3444cfb67a760a2529a9d32512394c6449440ba6523a4d1315331513538a264a60ef9038bec67c4e361b4cf92c159a41515047b3df63e51589c6d0708aa3d56454f911b38b3d2351c957a4648ca0e275f67304daf63246e0e14f1b2e42e57a4aa75f7237e89286d8dc15354444a4bd5196e1fca71ad332312f94c5497a2294c1e1b03)
(k 9 14 0xfb8a9073ec5599f3588b3433e3619f1b7d88da471947d0707155972fb9fbf44b60e41d9a2647f9f6cd8ab4446dfa3f489a0f3120ed166be44a9724d8fd459111117cc9c889257cbde263f43e5110de9d9fa8c7ea22f77d84cc8d1541c455573544492895494fd3a83f9169d4cbe6370d08b7f8a37d87dc2496be428df69bc543ed378a9f30d8d82ac9b8d9ee4351551bec4d87193be64a0f13dabc4b515435258d896a4a8aa1afb9fa8c464c596a4a4c48f3162a86a2e0e136458b9316370708b8391519f534fe36274b991c644d8f91f29d8dc341c492ae4738d9ee254710574a8e33f1dd46fb7eaf48c9f63c60e425199a841e525e87da06e99ac6426afb8d88dcb60ef96690720e4d5d319629031fe216068fc6c28c994c62efb11a1330366845a07193157b0708d459f6818d1102fb40d9ae98a833cf93bc6c345035b8548cd6891f5e92b158dc648b8958a9f24d59efb117344c5465167d85098a8b0e649c5e370718a1065c9f68da355246c2ae6633e368d6891581ba60a45cbd10524622f430b946cc6373554a06e91360a9254e7178d89b8191740c5052dadc6c62a632345c1c55a468b9238193f4548da0611e8b2ec1c5c98b235ec649f871254b9146775e8bd1724a9743a59f350e7238b839ca425683310b967cd439c8e06fb7e8e908b4dbf41332f41d370315e8192307b9f8af8aa0e25647290b93dcd5fafb20e1169991a2a22b171f7235e85d172fd0bd3b8fb81a2e8548c7dc566a127378289512d14d2aa1bf4a194e997cc6e1b63))
(k 9 13 0x92bb47488c9a31b8abfc2f428d7acd8c8f71271533f51c65da076a8e7e68ba428d7b1b8abec3459a27e45aa42a5a2cd8a89b12196a8c22e5af114654937155e899a2c8c8f6af15ed10a97d9173f76c1c8da3e838b6c6c51becf748e329888dba66a3ed2511a47936e94544fe360e71b3dc9fa8df627647190a9c6d3f5187b578989c517075ebf43dcaf22c939e226dda49cf14e9271c57aa38988a8a366bec2f62a4553566c4c2741c546bd89c96367e8af22c62a5a929257ec6e0ef91363f5163c44e95f2707722e4af7898fd3dc9f9312864a48dfa83a8df633ca2c8c7d8b978927516463ecfdb8af43c62a10af73f4f167cd4928a9b691326a690a340a559a204b1132d10e6a1a2be6370d11616e8b7b89b0f75b9fa83a2e462f41dad1316227e8d11daa91527eaf60e8b0d1888f7749197eaae6622283abc1fb3f45c8c3a507578e9246fd19a4e846ac4b7688fd5e874a04829cd530745cceaa83))))))
(br 129
(br 77
(br 131
(k 9 16 0x1aa2dcb12628eb264a4756a1ab0113b6aa446ab26122f501324849325ac75462c444af48ec448e99a255ab2311d91b24ce1da64a24508cd48884ca53a54c8c4c54149509488b54260221276d2c504eb238e91d19a76cc44dd4331c25927313224a915e899262bd8087695992b349299a5e9db3164925264a5a464ebb4b58ea8ede57099919623258a2229f5a95127cc97689122c919238088564a8d7a17b2516b2b2224464a495da9f1da204bd0a34097b3b92b259a17a1cd6a6aa7c8aa1a0a340a74bd92b246a97b01848429322353aa107689d92a05922050d4c891c957aa310d285de80a424e88b1b5012649f2f4e2b58e9ac439224f8872f4be334ed13ebd0815e93ab7318b127c8519a6286498c64d4e521028531458992379dadce6264bd11a4ca44264bd2b8c71d132102571bc6348d7b0109921a98af4ae455252748d2544699a4ea24c6c951a9c3a92b948a09115a9da7516a3a8853152264ca6623245a9da51086d0d93298487124a84b545ca141c4b9aba7424285288854849d3aad63a9317280922474b93a90e21a7e8494e25176cad624748ec348123a15d06ed12280d4c15dfa76a1a1da83668953b4cd848d58ec8d32212a090992c04488914044960353379554254125d644ac98c744ec064a23afda0a13231e29887119c57071a292e56ed5e84cc348aa4abd10aa8bb41aa4cc35f64c498c55da276812f64acd071214d540851d057a4cc7427485355024a8854957b0964895354475da1031d6aa846a9dab92028ead5267f)
(br 124
(k 7 14 0x4744fc9fa9e3ab720a8a8712663b1b23a76a2b110c52d45aaf451a763b2511d324b71554881fe893398c938ea665e22c6723a8f1928ea8c849a271067669221276f57e3a998d868b344c63a54656ed11e0cf1d4cb16222f45b91f2b145508996296a2dd3a28cb75ec74c992c4c38a2257e4a1da5e8bd92b2546236cd19a6727c66a4532fb11a4757a2d4bd5b91d4c82658a2756b1d8885e89962c764b01)
(br 138
(k 9 17 0x48c76cac98a02b723c4addae90a1668fed515253880d04ed1925ea9ce6344ff2f2ae95880cf541979410cd64c948c9f6d53a676256809013463a6495c958e9496766b15251c2e9e2dcef40450632266027dbf47685152995bb59ae9202285193ec48ba59ad5b199c6a89296d1e14e85cad6e24b3b42cce26b0d4a4d54044ab244c9016ac765e3348690d769aa988992050d4a4d566cac6ac04436269899ac9081354ef508d5809a31dba901202404913261a9916221a932dd32769018e8c93b486a659afd0cd9493176ba4508b58091943476ba4fb66b56c679064cac7e8a366a3b232022c4bd3b466b264a46464c95016a90174cecd63f4e917a18d92a32762f4a2469022f495a6e9f0815e98ac931add4e25e40a6464a8c8f12f8989dc063ad53f87e9aa4951e21ac9475474f1da649fa88cde168b05baf4625a846932fd3286717ab755899192a312564ade1a1d2990fed51aa64cbc18d4e1d26a9be16b71a2328b744556122e913e64a85aa6710d1aafb64a8d9a4a5111faef1570114231602d58ecfc4c96248d7a142cd2f5923ecd188866cd4829db3b21a669db23748c909164c34e9494868da46935277255ec05aa1330d4741b4996a844add7b012022dc46b5498a661ac997c241f6cd8283eb3532469131ded13ec4dd135bc957a434a086ac261a68cdc6a97a4ca1216ebd21a9998bbcfbb19251099a888d5e62ef3ec9287d28519a0a221325ed04a0cd511988bd354ef43613374f8435275f08d1d4992f65f3122253868cbc7d9a24cd7d26cd958fd050627558c8991c662bd14224b5f7d95312a29d13571aa38d7e32cd24a4956e495096a9314cc3592262b52bf410b558c5e96b57989092d49950bbc2f4e2889234cb463b1b)
(br 145
(br 81
(k 7 11 0x11d35419b25649aa811d26aa34469aa8e992631da808fb3b5928e9d474a1a8090d64a3a991da7e9aa27ee93f485c957a334fd1fa8491b22d0986b5486a32bd4887ea347e881274d192af41aca727492c2e1a918e888a3446932fd11a4cad48e89984b545d551988d53a49ac344293b258492f8eaf6024947e97b1911d6a835a627dc957b011326693a494ed3a8993f432a63255ec359251)
(k 9 14 0x474bd13e8e89f4757b0d1723b50d316522d4c6648c54f8669da8690d0f1117a1d4bda79da1728e88b46e62bd929f646c7686d7da347fa3a54b244760229e1a97898a3b253ee36bd428b9284a791bb7cc45e892ac4c92b87d23b25b7c64469924c57b0102bae51a6489fa9eb95ebeccefd162234b17e884cd59a55cb120c9f7689f24a834057a3150d3f47d96a84cd4ed27c1cd3e53d314260241af50a2c44d51acd172588c72e53eed043a2945779724ae4a42d062e602bd33ba48097b5461a2224051d3261ac592892b34ed0bd336a30d7490112b98c35fa0948cb550a34576ba43459a5ec943298e7fbf4ce1fc5e99c3398c31dd2244c9868c723a84c3602439790d24a495fa86a444959a495fa86b2477c7636992764242b93f3b28835a7c6f5e90d405322d45e9166b1725e90c7e4351d0863fa64358febd9790d2135516f3dce69f21ac916f77c76361d2ed07146bec4693e10cf73191d3aa8476a3274ac450a647d86b42cb18c9194252574a02bd33b5413a5a8fd4957a6298d4e129669aa2663a6f8586490980d5c42464c95026888123ad14483ac74db6f16264840c74b1324c61930d314cd28862a0c6698a9118ac9948372628692b21301212c9928749468a13ab98ed5d7aa73986d35468b34688db6f2021a337669296a874cfd375ec2cce46480cf480c7435462af49d80c95eeb7))
(br 152
(k 9 15 0x750e68d216bd17a3b4fb55a1667111669da4d419e6acd3b4c51dab5469192344699d7ae922246cfd4746891b5a9d52626ae91f6fd0b97d9a23456b114685a9429f7699242c3fe323b616e95ea1474a2244488c35fa3b5253f44fd57113388ec9488a4ae90c992a230da18932d448a0224d930d97834622cd1a31d3f50d8da646884f9a28d3c89d9a2c507568b347ea4abd488669fa0869f86a6450bb466a1a435dad114e4fc6785af50a11b4fcea9310d4fbdd6ab71d27e892b34fd4c8c507523cb7266562d6030d11a3a93262bf6223343151651842d8a8b4cc359216ab71c42d4695b992850b53a993251166884fd4b5b9d56b1112655bf41a2f10eb0d6690d1fc8b628889fe8b5aa663a24a9f16e749fa88cac88824e5f833aa76558b53dc8b4cc744c8855ba4ac9769093fcc92120df013b64a8f1927f9da99042a7d2b4066a76ba48da3a09677c74b7c6d0b9a91d7f9dafd236848194c6a742d1611942dbd0b33add7a890b58e8499d491869da2570d0ed4293f5ac74485da264bd132ed2d63a0914cc761b2f5b90d0eb1d1c41fe9f4d57a868b58ea142d63a16b1d86a66363b411e752dc995a97a2e485a65db1d085a3d7b0192808f5a97335469254cb3453a52c50a762921084dbd3f1b08f5ac2e6a46d0b4064abd24aed749414a44ae5223e6b0d10192c2c429de24c8d09637af49980c744c8850b777af44ca5682216bd4764a4d4932ab2f7dc6dfa6d)
(k 8 11 0x236e94347496f253f45ab54748fd41636929290992de532b8683a66a67354949aa82a82b78cb3435632434429aa7d8b974a1a9f8d9051ab3512f6ac064b091012030d21b1b127254c919143017e86896aef20a7ec642d5a2508bd388a14ec94859254ec356e4650d21b0116e1fd025aae5ab1d0d58c833cae224453b929054346aa0a43593250e928cd59a8d564c659a13f1b033ade0a9a9ab190813566a276224d60325848b71fabd2ac519253456eb90677e8b54c82053b255bbc424e4a77c6c3250b458932dc55c450a4bd1b2dcc94453251c3442cce518b5494910de4ca175116b11869254f50b7782ad3a64dcc591470d09933946a180b563a89))))))
(br 85
(br 102
(k 9 15 0x21afd1254cab4a1a1a7db54354fd8c843bee4a6712b8c8ad122d52661a21df71b09192955123433163226445a461ab723a8698a4755a2650d053a7d0a56cd489c76362b4bd3b442cb74cc764a4a51d26afb0ea9ac35fa4451d19c554c50cf354691148ba47e8e943652494c524e3a495da1d4a593ec52169588a64236934c8488e28b0859e61a42d2a9988ab42b4869d421a0d324451d468689d45ec9522b72fcc44ae223ec92a85aa53d3727ea7cadd22b42661afd21ad526e26a83b1aaa9595558d2b2fba6ae1fefd1639ba56434794f0b2474e24d5068b26e418e33f1070951845ab48321a849634886d56cdc92c4c494e2468674fc79b091d1a311a5cad6e29cad264a0d542be888a79a90dd24d61b7314e2b51d49c4c56a7efb2be252476bed14994f2b8dc5423c7111a93a66364f5158891d2aa6898b1b0539a223c8ba7c758b1113553893a7935315eead89911053c6e6aad7dbe44151e8d9aa888489b447ae44d64aa18e84ebb53553c49d331b212d5aa909286f914b98a87115687ec747ec149294656cd447526484f11173c916a19ab544593a549355689acad2b118c893c151d3f453c4445a3c8ea8c2568b4a895a2d42d51aa29e22ad0ad94a3a2562299868828679ab54a7c444960a494fd3566a88a4453e221dc4792a4899c889f27f9aab5f6cf)
(br 92
(k 9 15 0x354ad1269da1444505476861aa7f2161ab71054461a7e95a434fb6a927495da1de86914ed3463aa3092bb56e4951d1f642686436373512292a1ab7569173eced26a1750b1d7e90d3ec7f21a7da45aa6d22212b111253ec46a9e6a3ed2594a230d08553c755a111475354689aa366d42a9c2373f9aa22fb7e87e8fd92d648ebfc929d27d8fd3a4a330820d128553cd46881cd1285538aaa3aa0a248e8452f8da84a464ab75e8889fa74a344356e749d444ab44955a495113aa8ddb31088a160a495da29c46d179abeced0ed3ecce95127809f6857e91d11b434fd46842c343ee6293bf563351f653c44ed5688d2026110d406127da147792580909415113f5f6916ab3c06b22d551326ae9849337d8959cc95a669e9438e99da23edfa4942294f1d56833c148e8e633cd4aa92982898d56224d45b94f49d1f2b9287111e46b463a750ea44cef9a93592ab5da042c663a46c2480a7a4d5fa611fafb256369f677bb5aac1)
(br 72
(k 9 14 0x33c6d03edef3584ac4458890ce41b3d2b1124e1c47f2de26f902255b098d819d0998c044247bc4d6ef992af4283138d86d3e56e46c46ba66a2271b7f8ff8887d87f89c6d7b150d10d160c64e9469553ec24ecfaa9090c1aac9df72519e575255558319182e94e8b71435bb445b9f3255ec140dafb9288b9f725446022541b6ab2522ae90e99aa4e8a90b19f3592c06120e236c950121288a02cf1412dd3556a031589b5428df6689324642b4d536cd529848b2a6a94ab4214ad9ac6c4a55a5ec942548ca168b56c466235485c9408d56c266b1b8ac340f992c6c2f4b192cfcc24050d4c9350fe49cfc35926c17d8256233145494a62e912b53c644ad168ac35fefd068a1b1b1a28cb048c8a180bf51a16f2544419cb78ca022dd12fd3e4cf040aab058ca02555430eaa192b053a344555a31b0898ca02fd08f449a24c535388f9098914d2114ae2fa256f255e90d495013bc1b526213434950650d17494fe45067a4cdaa711e499151fd8e991f2a288d26246c44f99a895bbd138a886c44f992a2d5a2648b08aab467a8516ef08a4c850aab3333d15059aa9433f45c0485c35ab1d)
(k 8 13 0x1d28d2543b5829d0a12562a7c886a759e1d246c1445dd2ed355829f06ab063277a1b1d17a2762366ac16ac04428fd3b47ea36bdaa90d1d2bd3b47694efd9591b444fd8e8fd46e2a7c9193a4c516d8288b29dfa76cac29d8a14f2b8cc758214ee913588b14568ad88c342b6529a8b3aaa952b682fd053bf57a5698b1d00cf1d4c95ac589be4538c53a60a314e97e83458b138eb04d2ff13a354224e9849a28d275824342f4ed98ba442a4a88889749aa1d30514374bb4d560c253e43444bb476c549a9daf913176b0443467769154c516ff0833c8e222a92a1ab11f68ab54da495f21da88b1c889fd123bc4651333c547cc95830956822d82d517a11b1511ac16ac260287))))
(br 69
(br 102
(br 86
(k 8 14 0x22a9321c988ef22731788ff44c4c4a2454c278ade5245507889d4628515b894ade0e7dbe49888596a2d4a3312865221c8597d07888548f96296f3b0b74466f134787cd053a474e94343a6167e9135bcc488c1c2de26f9788e9434f9129505df157fa648a93a3c5237789abe450c56261d4872227ca75f624af125253c8ca174588c8c10ea79a91b0cb2585cc4496169a93550c561ac9212324b724d358c8c92a30b868fb3a44f927191230d3685bd338c9de9f1de9910d9dade4627c7da1c93061a089f21d422847149c64218fe4d5291f74149bbca0891a4a1ab70e99aa8a21c99b0c2e2a2e333266ef2a27f13b4a4fe99ade0ed5)
(br 100
(k 7 13 0x264d51158d877c8c7dc55aa11b8abedfaa12264c9135b8ef8da233116e2166746ccf508f1456261326a9faa128df725051c563604e9f4fba2a4a4ac8ccf888a733c19d43153fdfa274a32465042e8e3498aa85ab192522366aa167ea85322843286f4d543151fa8593b18c759aa249db3d460fa275253294f23454264ea8a9aa4c51316153a173b92a256f0d)
(br 79
(k 8 13 0x41cef3dc839decf23a74a9c98a7e3a52541e9626ee985dcc5191e285aa0bd7ea4aa32649da6ed58685f29c4d4d54551a62cdc9288d3166f55748993542851a629cc6aaaa8711d356324758b3b8387fa8c7f915a09334ee3a9911d3fe362764641e76d5779ac8c93a9989ba7ee92761619f0d4643551262c94496468aba48ca2a92a3b079da0c4c96e314a13fcf17e889285aa10b1b2dc8ea0afd4444492326b1533d42d58c88ea0a67a149910b4c96f253f49899f111267b91967b561a142549decf8388aa4c8cbdc9fa2a4ec2dd32b)
(k 9 16 0x83a347e89923291af5d2a906ad3c8abfe162a48d4648c89d59e468aba45e9332519ed59da8c16c549327f11aa79d84edd2a911574a4a86a6616b7216509d23e5052f4e2478f90713f52535a16bd1f2932322f64acf5189288d2667574ca4f923286a4abd24b050e292c4d6e20a8ab448aba4c5435323f505087509135bc94519430d6a8e935453c6d0b1153a4d59d8b785a0c7c97a4c8e93f4d5918fd3a4d59abeec69104460e8d2f42ca154e19ed5063415aa3544966a6767a044d529233057e88acd5d20b233c550722a8cb3daa8d5089aba41c60e4650d7e8750869aa0dd2bd07183a22cf548cf20a62a444a9d421a0c74a1a4151162ad4a14c8a58b25122a7c9da82a24629d220e1a3dd1e3e5fe991258690d4650544a0e315f29d10a0ca62ca5054884296a3e58b29414b2a75bcac5e9074e91320d32264bd488b7354ef17a409326ac1ca8a828d8a36a9e3251265b8a75e93216e9978cc5121fe78a9c83a7488aa4789aa898c88f13b839074957a49a8c448592762360a91539070ba8954adc455de8588f548891e2714c48f5ba65a2122b703c64a895ba745ea0e6790748885adc89a4d12a30d15ba22a90ea2dc8344a661a29c9311a235223e53ab713b1f244c4d6e46d074456a996282454693113216361c485839197ea34a49133391342c96454cf49b541bdde89a65431d))))
(br 127
(k 8 13 0x6088aa7cc922aad42dab3b0515930b6a9fb3709f42441c65aa42dda465fa24284bb48cc15822b42b48385bf44c93e56bb662e911d3265e4dcfd0fd64cbe2a29c147194d5d24d451c65aa7e9ac4ddd24a53153dfb0b91c344756a324e97691d7e886b5413321435aa28c6776ba4fd9190b13d8e95b1b8a856c542b612485094569255cc998bb42629f324d699bf582ef12f16b5752e3a869da1271b8a888c7453d4b8ea2a9aab5f21dac922aad47583131aa42cf77490b29dfa0eb112b4bd26a88c344c9d2ed266498bd538b114ebd2d88d2c49913374af4e253ce985bf6622f4ed345f216a6ac744c5de1d5a274bb4126758c848aaa9a9d5d2fd0958c8d18e8d23a4256bb1948c15832b)
(br 132
(k 9 16 0x9d16a4e8d52f49d284ce274a1258bd275071d1620ef2de4a8123d0d5a9252168f5e8b523b25233054e8b7044d057a58c65aa9f1da6a8ed355263e4a0a22d55b89da532523285c54859418cb55623e529182653551a1196aac57aad1da3e45baf64a2de1a4648cc8c5ba32c16ab2416eb52f4306328682cade0e9d11aa18e85bad49d23491a0ed50b74eaf60244482ba482b0480b544e9072f44eb5632276b5275de3a4d5142c1469ac6093a5ea0c464afc953347a3683bed3e3045e91586adc495014f93a8a91960b559273232235d2868235d283ad4d5aa8afc1df61d283af42669a9ad3e4eb560226476b0486b559246c26a6d8aa0ed510d58a464f5111b60e7c9351932560a755a871f68c9377490d4a880a4aa326441d258c96e496168f5e8f920e869174a4878aa3477a169910d23285c55624646f5e8b742d328f568589325ec9480955839078c94f1ccb3cee4b1d15a4c96e44874c6492ade460bd929331d03fdfe772983c34495f6748b73a4cf1258eaaac18cc153a2b421d5a3a5633521a4d6022a30756a34569234951d2b6030b155568a4c55257493b86841cee0240423e2aaaab50d89addaa91)
(k 9 16 0x11b46498a32809318d8a912682a84e6fd434839014c847c65017e886a7ca392af41f29312341e1a8d1263589386a64ca2f480a0e9947ab460a0e3f507304e62031507338c1e8a4ac56932ef297078d88f2b49986b1448ccf7786099f250c148e56fd19f118c8f124a88dbcc13e42864aaa98b23808b72b49913b92946569514cc8e1a2352324c4ad267308d3f90d1d492ca5266792c2dcfe234b75399f3b83a74629234444d542cf92850c56922b4a1839115450b07fa889985c8d07869234fca5cbc1470ba7ccc24d234c94112d7a67cac408c591a6a2756f3b80b5425e60a0ea16a8d5435923e5151827c82ab551b8aa848d91b7cbed0d0ca78a1b31568bd2dc3051a5e9110818a87f76c1cd51dac1588319643b50d44aa4609f29d5b9413e4ed354275da629ab111da4296e6aca45bc14495827549cac28d7a20e88a8cc1468bd30444aa4304b2a70fe7c9829d5b86aa8460a742d49d5b98b4b0d5609073053a591823053a7549c74315f22c486a8a6aa36220ca6aa34455aa86bbdda1c486a2a7694e99cdca0a52889f29d5b919222c53044a5aa1ab7188844dc495d25db0723aa08654365216329505ab15065274f162be526ad16e3c50d56878c9492addf2354274d57789d5bbb582c93e878c7423e22c51e2bd0ad264ca47c342b622274ad13b11928bd28ac514226526d507f259269d8ec1c929255e8d155468c6c5bc960af911d628893149ac05aa474629428d18a24c9acceaa9d82b042658a25243a349956860b150218a2dd5a5eccc5b9627f47831677331fc519625089921d5a936ac552313))))
(br 81
(br 125
(k 8 13 0x1fa3e51548d9a41d2386a64388e61827135a34839f21cc6b91af4469aa46d9a20ac14ea4c26a9d355fa4960a2261a414d5274bd4346aa2a7d1113e56a2760a305ab5584876c1c4c5dac120a1d5da6aa241ad220c67eb5493bb512414fd3b583555ca7c304494eda0a25720c7130d691469132e437a457a2e43b5827cc9c8a9827cc4d26ad11a6a9235e84ea349926a7ea4a7caf427646449274ed82d548849c4460b54bd5cc04305aa27507868f95e84aaf4fd0d5288754ed130d4893b1224ee0e49646244859894446d2af924a3f58e456364951911ba4c55aa27f230ff3b22b3586a259ac9)
(br 133
(k 8 14 0x74bfd4f24a6a8e94957a4b092af69e244246aae91fa6ac064e3f4469325eba5fe6b23627c838489b864a064a779ac444e99f94f84a0d9a17b0948c548aa1a4d4c9474d51d427e128ec1632808b921b1d1924ccc53b23aff0c99885ccc4918e92e860ed9893586ae49f9098a8ea829154cb35062640ff4cc75de7d19291086a3a769d505498ad3f5053b53eb91aa34499868717488ea0a9f32464a664a475decd35a24929de24a4463b1924a1ab4f8ebbc7e9096ac052250c1bd3a6ad3c20e9f0d0d5a7bbd9acf11d3e8d541480bf48c8d580c75223f4ed13ead4041d6022b4d58cc7572c1)
(br 141
(k 9 14 0x9d33502226715e89d849a2cf24a415a284a269322619a86a654e44d261256697b136796c41c86a653a20a7ca4c68a659a19eef6a86a89d86c2482b451a12738c94454e2d15e9ac0891f59acfa18932d9194344e97a3e8d586c2477bfc4d43e9134177b34414d544982b90bd928d51aa82a743e4fab5848e93bdfe1231541ccf22a67bbd9a1f4b55cd54d69f1aa244b95e83e66e6b4686a9f26b2347caf46aa22495827ca4c425decf9388c9adfe2124b0f941cdebd09612cdecf0cf2da4e26ad095869fe24a33c84c6467c952abd3f435c352250c4552539c1c2650967893b3cde33d27130de29ce70d24a86884a3485226326b66b2433e4e24c4ba18a1a242a59acf868549fb4b24b5f0974319e2ff5157c760c9849c4d73b838751263462a919443a8669acff4ca241a24e97b57398f11cd9a494929a27348b3dde1fccf16a68a4c9d99e3bd265b0cf928bd127413e86f0bd3e9fd6a1275f6892e271d)
(k 9 14 0x101399fe3b21298a3a245f224b093fd1d60d0c4ca2a0ada1a4df20ad5c8ad3b4e2936088911ead24a911f59f1309d83a1a2f48d3f60221a4e9aa9f2b43550d469de9112520f0d8ea0227467ad53e4359247467c057a738487e93e6aa247e9da6aa3ac15c8b93bcad2520bd92a0e9d91d543f64a86b248689d344a71fb2583c759a4547ec8c91ba4183154fbbdfe6b125224c18e91541c9d0896a9075eae44e95a3e44ec4c5ec1e3a3b52543592cd2025b8ad4051a2b5015e993093f874a0c64d0c649257c91d3b4478fad560c4dee274bd0d58c91d899f441c274e3255e9aa9109d324a19c464c660e2f481102418dec989b359e14e80adc4256f250992459ae91d2a18cd4c9156a8cd64a2489a8650d0917a3ec4e4af9226a19d23883eb563220c911f56ec10d580935928cd2f4d58c86ac64a989b3cb62451d24627cc908384a35123359f0d19e2b482b34bd3245eb3e4a1929aab41a29146c15820fa4688144c2484c54cf0fac16ac644f97a424bd0cd2d66a6aa2a9fb89152442b49f8499a48a242451ac1aaba433c9f6a8cf5e8ad3548aa4a6aaf52213e60b54bd5cc046488ed0c3261a5150d8ea2a8d0915ec66122328aa348caf4ad27c8c868a35194e8ed38c748ea1a8aa4ac966c1cd73b))))
(br 73
(br 125
(k 8 14 0x7120ac13541829d3564ab109d92a1a6a9f2ad0c1275921fc435194459e8a98222b1b24a9d7c9f55a274d506a9b4f92dab5231317133d05399224bc97b560207d92a1ad56483e64b115044968677a4f2919e4e9aa910da2aa6d41cfe8756c247e90a10a48ab51220295a3c2348548a02fd111237354fb5494a6a279133fab59e354ad2329391b0524eed20a4abf5824950d3b494bf47f0ed3f6567383ae44bca11f29d14e50c6d222646aa8592454212d59aa22cf1416a9b43f93a8dbe55acd)
(br 141
(k 9 15 0xb56a99e4cd244ccc49e9315cc1c4e8ef2d8b93fab484931213191330d66b244c4c15c8ad2644c91964cc439c54f96689f10ead32612214d52644c4ea67a7c84b246a8a7428914cc75de13e649cc42498a7b4b39c760e6b20a6a882c5d3a182e94356a45d05849fe3e48ba4acf6683a612d513b0522e92932539255cbf484c3468a4a26662679f2cd489251116790d989175064eb922e1d499989354459e7cb34ff07ca1e6a436e309568fd4344955a86c24848cf8ca1acd64845c9929cbe212689c4a7398fd5cc1c9294f0d042cc507948ea16d3212d9eef8ed0c3bc997ea1a3e64a13b25828ef0c149d4256c9456a6439a9c14ec12658a4eb463a16b1d135868d18e9d47eca5050569fcef49d6a929a2cf5c868a14af96c3dcb60b6b5344976324a68ad6266627c8b54959f270ea29cb53462a7c9cd9a1a2c13e5ff2b10d5c90d3e5053e90d16acd07d6aa0a66a1a9d3a8c520a9d14e31532cd4344693a29c22b253e98a9966a1b554886096c5a8ea1aa7d258c13547148a84494d17c8d167a74668b616d22998e89d0fa315331d1aa4cc342654e50b359224a6d10a4dd221826787d7cc95092653a4f087369094760e425418a888a6b096791d049a1c95f27f22a2652a3e49ac64ef13271252c53696d5b13)
(br 133
(k 7 11 0x21a88a528cb35090ad36c747e8b1749322648756cc4829da24ab98e884c148ba0b1d8c894bfc495da27e0ab974b044296a3fc56a1cda8a8ad202871d28cbfc4148174a0268ae5828f22a4445cbb6620d59f9832b26260d0e3a474fd0e93f52536cc44899a84c543a4da68b065205f8ca1b3f183278288e9313064e91131939154c4becd16a48a2a60bfd32b7)
(k 9 16 0x53d5b2f2dc253091225cc74569928ecc61a4253174d0c7c8c909e9f56a5cc7582304f9569010fe62ab51f1318a3163a1928ecc497c561a45d371834322a4a5835574846c243551a45d1d7eae60210139a340e2a1274e71d839ac284f2354c76086295a5bbe494a7a8e9dac112962c1d3a33cc1182f913b2f2d86a9fb11125266230d24a5090d5bc146a9621f2b7304d14e8949f55a2dc4c3058a10563b043aa0a67b554229cd11a2751824ec14995b87bbc467b549499e1dd329d56c752215a751622dcb53c9ef290b12dd0a5a9229911168be48c897c85da253197e96d18a690e9344c5aea460a44453c644458a5ab463ac17f876adc5a8c63aa0a8911d5a94113b11474c6222ed0868ed3b1d3a87f2d4431fa7696a791da5a8ed435a29d94c1c495da23a8d5a9113f44056b1d0fa5ab54354b58e8ad92bb4c6444d50635ac7460c16d6f414c43453b518e8b788bb4ea1354e88d5abb46a92afd949193a4d182b04428b52224456a495117684b68a751e4748e91a4ec144a5354ebb5822aa53889a4e9d5ac444453a47529444feed5682d9f4ed12944521278ef2dad5aacf5c91920b0d0d58c86894e4cc75051a329869b43a5da8885aab4ea3a4b70b53a992ad948ed50489ca43c4c7979fb1d21b114ccc4768b71fe7e252e93549914f2f23cb73cc545b95a444b768be44a5114bd3250c4ec452f5680b53b6ee4b27d0d2f6a892a232713b190b64453b1347b3d9b2b))))
(k 0 0 0x0))))))
(br 125
(br 81
(br 100
(k 9 15 0x90bb493c34455da4552786863bf441cf94e849e4a633e424a63a5c1d2b0d0fd49602494f94aaf61273109235aa24b1507b929f2465270f71b41e2a955e8389422f64b277e8839f2448f993a74bd0f644b5424b1549caa54a561a9117a86a2a4850d839f23e42170d929fb1514791c6d160a94552b0d23686af42561a24b150574aa02855ec267e24a8dc3486a12d53b449646fd12a7697a889fa51d5f8dc558e9b1f244883a4b0d22aa2c5dda11aed22a7ca1aad4594924aed12544a741d516449454d488c551a24a38a248d3dab58e4052524b1522b0715a38a4af904fcca92a04918695a24f2f31e022032520248c54e27b5eabc90a1a484ad08b8d9aa1c58f310ea4e926488bd42c6490881638715ec94284912654e284489333192c34a21278dcfc215255091b4ac848aa321193892b3f8daf49a8855691b4452a1325e9c42ba564ac7092af5024c9221749f9954222c1fe9693c251b0bd264754ee629092288cfd2b0d3d88dc947e8818a84ac5637171274864a20521127465353dc6e2a495357eb1c8a92f7e8930c63d9fe4e29c958c88b4fc18e7f270aa4dc6e620ea4aa648582ad96772590c35124f53545440922448a988c34454ea18f3538ab4838712f486c5e361d47b88a55f2cd)
(br 128
(k 9 13 0x4e9255a8e92124d91557bf51b3503a9332d5a94b224f715f3f8684f956b97e8af23eff8ac441ff2d5a8af3fc4c93a92c9e1a49d118abe4938ff4c8489732792889454c18889b13240abc4fae56a2649f3e493b053a3049fa6c8a9f234582910e94467e305114a916af46c147f9724365e24f0d2e5fa4264a15efd8a863a547ba7e2553163a6c7e90949e4a9126a49493cbd024bc92b1e46af21a49e6a909de4867e212854152d749232669fa4e4cd3f49e3f357e831ccd274fe4ab93d9271362be4f257caf42e5fa2e6662babd8490b1229d93923297090fd2773591bdc244b95e98e77ccc17b1f42d373f1fa4fd0d31ec617b3f04748b1e17273d8779fa9121a7eae42e49b7e834cc52386a1499a127e9174e9cc7f87793f353f50d5c89d3f4a4c352327449271fac724eef608c12f45ec247798e5ea6c4688b7ea1a5ea462ad5)
(br 86
(k 9 14 0x2e4455de41e1a9313f41e1a4fd15778b90eaff4f87fa269110ab90f6cd55c4418327455fe3bc9392aab11944666224c193a7d724349557bb498a22608ef129445deff1157798e86c4cfa20f0d1de8695288c543d8a91568b31e2b354890d22260a541d5293dbbc449821c50b8a91543438cd4f6c757a341f4914682559a48b1c49e323fe22ef22644e127ba36918b93367e2635f93c34f62671325a8dbfc86c243bd225c92d7f8c7436126109ab1e1217248d7e1b2726a8484ee7e146627b86b3512434ef21a638a177b348590b6384ccb27b77a462ad525a8da4e46d1324b0911a8991b7fc548aa4b273e92726a8aa3493a2aab4894b49c4b6969393f4462a8d5788aa4e8d9d51708dcd54338aad9af91f244c42e27310f97f9c4fa1848a9f2715784790b070919850a7b5c837c343bd258a944f906b2325786830ae4d591893cb525575353bcf924e549df0d1aa929df152e9ed22bd)
(br 79
(k 9 14 0x1f30d3f48a9157c8957ea4abd1193a4f9388fd4aa4b050957ea0a8a8ef2561ad517a42d2a6a90d2f4d5a590a354bd8a87ea1a950f982a744aa4abd3564e224f91118ad3c8aa1a22b05748f9929ab3b1255e87125525829256a905495f3273e8bd24e7e87eaf4d5999ee49a5411a6b24e8a6a893868f948d7a4950724af94e944355054e8d11c51a3549d9ee49a67054ab04e7090d52f5d22f5223b505354fa2930524683982ed0a5c860e7caf4e21aa8ac6c1826aa7692454d551d33272128accdde3e4d51f31111a8ca17071aa82b052aff07d6a9255e8869dab512293b5448dfa92af4889255e9da6a9f44cc889fb23398d5494fd93a54f6267053b43fd7a4c52d495db4b17a5aaa60e3f43f52a575174853b053544e9114b52540bb5821ff113f496aba7e87fa6b274ec14a79fe4964eed2327e91921aef3f4c2434338552d8ff504c76393b5512b9)
(k 9 14 0xef1258dbe42a5ee8dc345e9aa31d828dc544554244982989073e463b05314a911455de25a60bbcf926283a4f0d348262d58ab1c93a0e8ac3438be43e4c196a2aef3ebfc222c746e2a1aa8dc56263b454a2b0d1fa31e2a8d10d4558e4b51577b54779156390d9faf6629b1aa12a55bbcc7768890ef6a9ed07868869bc869ec86c1d7ab921a1524dc6e2a4351517a4566b19b083b5059fc6491a0f0da89052469fc6515a093f1de9abf45e9de31cef74a0e112ef6ac545c57a5c4516ac3662172c724683c36220e31b4c4265029891b44e230d7cb3420e23493a65f29d8688d1564c88b46c3455909469322664eef7e822d12951f29d1827c8d14367e3450d458f90ca38b058e8d8291511546cd42e5256385ccb61a172c7434a31110768a1a3450d9f98f050d146816cfb0d4cbe59a2848903d9f4898586695d37250ab4450585a540eb2d888225162ccc49699b253a62aef2464489fa4eef2e43a8ae953dc35aa4c50d15c2bc942bc1c6a86f3e8494df235c9447789b6890545489c34d51de31e33253e8fd494751fa8595d2a3bcc74fd721fa1ce4a4f1f28a95ce27b5e8255564cbf441e1a82a744553209938c6df2344f931c6895649cfe0acd066bbc3060ac78c8c719aef74846d9a93c15a20df0b3449d86a349292a3f460c45de49c49e173f86b54869152467fc6df23f4859f4379fab92890d24b151fa779aa2369f95c6b869bc42e1a3bd1946e2a27eb97ec8cf6bdaa90d2747cb3482bf47e9056683ba9e1a9911513568be59a4d5fa22a8b116639ec639a27182a34434f63be2a254717c815d2a5c9edfa0ea8f27e672324a9175c9bc571ee0ebd0b95e8b9828b945dfa8a8b9246a78692345d0d0ce379571577b56c691)))))
(br 73
(br 87
(k 8 14 0xd118a455faef1330d28a869fa0957e8b93449582b06ba3e4182958891b7cb143a87512af9478954cc36963f40ead12560ac13e64e23d1b09526636839d21f48d609fb458a88a8997cc6cfd0d1389724ac459b2b0999293f1a3331f34b45622748c51174a9f22560a8d609157ec040712264eef7e88f2424861a991253eb05da23c22a819288986a659a1d5294347e9c58ac923620315868991118da248dc5442e8252e2307115949294462ec14a89ea6b1b129434f649ccd8dcfc4a4f64a541446371577886b3484a2b4b26a4d53f8a92d4d59b1b10d8d90d23c9d92c9df2ad)
(k 9 14 0xea953bc3550dafa7c489354f91920a8d12afd608fd4360e3550d13efd98ae43e58a6a89f3be2a3047512160a7c60b460aff21a7c9de0f9a3c153e3bd93091f2988d133c68c54f94889528592cd0b17e89f3bc64c35aa46ce921a84b556a12584a3c4f8509c52264c6e2a7c8ff1fe951722e52b0522a8293f211438291576b4476a0a62be47ea0a10549656ed5cc5d832714232562304f956884c542e62e68b04848ad66be51e21a39a84ad3d8b51fa2852782ae45aa26414889ab0d5c9d45c8d53f450c55de7c9056885f2642fa147b86a4486a4e254ef84b24778ef368b906d84a2aef434f99384459f0d0872461a8abe626ad8d9fc2b47b036ab50f2f668d533474a22ff0c17f901326123259b2f12256876a2b0b7fc1e66244c915a64a1c6a90d3e58a3e55a434d52b4c2428ad10d48d1e2b13088bbdaa13b1909160a360a2462a3bcf91df1556bfc5a8711aaa11aa3e4e2a74887b3546a932a1648d5325111aa21d92a718a9abe55acd8da2c356566888f4351b15f8db553e3f40e29f92a0268c14929ab0d938ad354ed16a22d5a649363552267c362635521344116d589c36123f48535435636890a645c2dcad1e35448a57058db3c20224e9d95c1495bf4ad4a83f4ed416564f49c49c8d829fa26292c5dda734f888a0aed68b057226a98c345a8d55ccac7ea0a444d5869a29100f73185c35aa44c4ab3e22ad0fd8b85395b3186b259af7))
(br 69
(br 137
(k 8 12 0x1478a84895a5e99a0bd85a3e2b4792866d1e22c72325e848c566a455de4d45ea6b47928354f647a2468a42c18890110a68b065f3307586885c355a2929ac2452e16a39930d405aa2a6a3c8c4c90d2a51e8924252e1a7b88bdc4d88aac49d2a4fa3e515668c14545e99af922497c347ca2a4561b47489150ff8abbc988710a728a1d478acd4a3c3497a6a4352521a913368ef95696f2b4bd0f6cd0f6a726a86bdd931b)
(k 9 16 0x20283cfcff22e15b2f15b079f92b7bb34889114555a4551180888c559217a569fa6113e2b4c943a142468e64a164451b9a8ad77c56122f442c85353bc3b60f0b1aa4055a09f245a227e930785856b55df157f8a92ac4453221cef6aab48a8fd444a167b259a10a8aa1c226228abfc888ea4455a64b34c7331ee0c94290d2f4fd54d4e364351541c2f5224344c97a6531d5a17a769114355a6110d8883d995faa92371564d155e31c80a2b331355e9aa7c93d8ac6dfe494fd3544355a4d57a434c77e8aea45aa6124a19280af4ad9a84daf5fa2b50186a14889d22449b6a851d7b198dc561218e33dab3f3dc274f74693f3ddaa5908aba5113f4d59f9ee2227ea36a9a39d44c9aa204a129a447f9113e53a12b1127ea3c6d8e26a38cec77a1a996aab40f7099fa6642499c95aa19c6aa1a7b8893f354c77e9594242bca733978f7132cf2de9f9ac49531adac6979253bede538db259b23097b254e6384f898c946697a7164d4c5588297aff4253e1567118a7eb044f9534393155b552210ed51fac121a7e99a5e9ed92a713e6484f6c7478489a8f9a389a9f331b1a444d53d4c552c966b3e361c4c933c578a3bf5111fac9668fd84c8dee11a5ec04444fd8a982c91da8084f490d2553078289ea03053562240464a0311152354bd4f66a77c6c76c1e2aff1aa4e97a0e246c14bd41d111358cb5477bf43889d1f6ab254f87eaf49a9254557ad580877bf4bd64c245589d3bc88a54ea19e98a0efd4643a66a5e8a72adab151aa455fa83a4b05257114882a62b1b22ad515250bf429cf62a59f1164b366673))
(br 85
(k 9 16 0x1fa86d8c90a4e21266c2ec6c727e4f8ff26c6a97a86a4435b358e57c6c7f8bd2a42a53eb9335ee344bd4055e2bc56a1c88b346a915568d54957a20a889ed9a9163ccc668b93dc2b59ac7b18bd2a4cd31e66631ee40493ab58e135568ada1b1e6622acd2f43fc348ab1c3e50d3f88ad1d8e77a447c9de3348a9f27f21d8ead8dc4c1da3065a84848b35096a84d63f317ed8c96a4284d0d8e183171aa7e9832b7b884cd51550c84884a1a91b1a2ad51de505497e85cc14829ab091fe86c1939353dc869f2a0877a6ad5a4a44292919397222a86d64434fd2f52223efd5ccd66223f35454f9668f97fcac4550d1098acd53f470a74f8cd9582ccac77a44829aa62a7d8218ac17c8868ef27dfab93359f4319e4443561a4d5117eae66235448c54f9122cf66d4e3618e5ec5495a02e9081829da9ac949abf453e563fd3180c441db313063235490b06122632b88d0c2f4d148888a8e4566b091825ebfd3e3fc0952f66a88a459b151ff3195c6e6673)
(k 8 13 0x4fcef23e9f44c262ef918f9454ef899fc9885ecc4f910264c1ea612ad532498af4f615f6a97a67a44a9abec97788fcc46aa2a4c61b5f163a3aa70509ac7e627ca46bd21205ea16bf354452398b3d3e7307ec8dde1333f8088a9faa94fc3363628b237ebbd921ec3da9e56af2567492b6aa364fc3b4d598a7c8ca1a3b4e72ba190189876b44910fd5e8736ac04232cd748a90851ce8abd7e9ab2b1726a8fd3b4bd17ad539a7e46f7111356162447697a9f326627c88ac7d433185e8f76a9fa88a2b2b1da235fa6a97a4b62a7cc7ce613347324264f9a3c6ca399a7cc4428f1b8ab562619a76c443dd7ae917ad50fe405ee3f4f739880ba45c8b980bf6c67b2de7b9113f46a97b09484c921288bdce743017d32cda3c6e46c7)))))
(br 133
(br 81
(br 102
(k 9 16 0x17a4d5414f93745ba4346222a4d1106bd74a4aed0652e57a1174f1325ec961afd24a3a6424752543636ef0a16a826506fd8690d1daa93449f748d12f64a434c72f52589874a34435318d8a91aa91749d46aa4abd778505558ca62ef444fd0e2419319b84991a65132d526e8177ba44c84ca2e1a688489f57a122ef40c94a3150b9262c77689aa521a31d485db3f27e2a478af4e20fabd5ccc4909a25ec95d227c91c8478a9ed10fa78a0a7fb1c63972255aa17343142d582cfe321258a86a9e28b98c843c68ed189892bf51518e8d94f7ecc41a290d0cd55c94f12a997ecfe1a24b4750c1e24ccc5aa748bd2664b4b06ac56267f8a387495a50b569f1557ccd1b23a476364a4bd265d222a8ed3ced0ed989d21d61a996acfdde7b0d5789253a4d50e9495a263c7463b25da2323561a74a2c4c5de47498b561a74ad48c8d5989d2ed3a88d3b4358ef4953e46cfd3a48dc95271d15140b544c525769fac98b892b1c475aa92bbc4951d7791d90ba48a9257688dc563ad1131648f18ec35321728d9ab1924ad12366ac360a8909f3c6321431d20cf1222788f164bf61a2a49f0cabd135435165e93ef17484097a56c9446d332b65212548a066ae90f1455222555ad521a5749942437ccdd292a371d77b3c86a426894717b4377a2e24afd24a22e631521a779598bcb44fa3a64c869623a4fc850d3bc4c61a909df2522a5844fd557a0531ae769f8288b3be3ad116356d1654464d6d5935c5e3620c1fe9f2981d281aa93c6f41a2c2aa8312ac927e421fe57d543a8af5ed1dde7b0ff4f8ef3442bd064faf6aa24abd649ae664749d8c92c264af55f3310220a9fac993171298a963828adaab054563ad123a968889a32d4e89f5cbb67f07)
(br 92
(k 8 14 0x10d6aadc93a7c74893a0c7f7e8772026192af45a9aa76877b56521534f49d7a2d44d53e63ab463bf47798e1e2939d53eed2969392a77b542147eccd25308a7bbcfa3c5a23c52776af6621d2bd3548897a2d5ab0111915242c36862f45ac35aa4343eaf5d3052662f612fd0ea27cc250d5293bb67e7b0ab8889f3f45598e4f952ad1258bad63a45cd11fb3f8285496e83078a5556ad15278a4a434ef889d41d622255174143be66969d68692a7dda0c242a4e7720440c5c96bbdaa89202869da203174a91d3b5de3b50568854bb56e16b1d3b43c677054f8998a99fa0c8ba4a475a21e2752b5da7f20a20a27e8a6199a4a3c4856889f769ed7b0725a7e892a7dda2b427d6b1d3f423a75408754fbb43b5ded5a589520a474ed415d29f10580b1c4760a76b464ec1)
(br 77
(k 8 13 0x49467a2a33d1586a54a920ad11324041bd330d4a880ad48688374a0285212614557a2030d1d2bd10b051d3156883a56abd54cfc3a5255e90a3b4fd548811e2549d4769a23247586a651223a82c84245330d08e8690a549e2bd838fd3543c592bd17b0914f78c759e2648e8e94691376c8444e6292867236718caf4769255eb4490a6241892af4d54892564c362a8b07533d3a4748d9d288a3496a1a2a63a995a83fe5a99768cf2648da14266624759ef11da46e3a5a89123a814cc55aa454809253d9013fd2c74cfc868aacfd6356e3b1b5ebbc338688bd8ca4b231253b4eb0d8a8c9354769d433a65121a286a02991dac90649230d40532d50ed8ca1a809152126192af4f6c7)
(br 87
(k 9 15 0x20b191da345070d0e95e96a2f5aa86c04568e95e86113daaef0ef1de7b6a99231c1edaaef434ea4043b4f6ef344328d63ec35323f43e90935c948ca021f64a53e1a7b5ec8c86863c95da21a7e9da82d1c4e9255ac74c9278b543505192ed309254349520a76b4486a4ac7938ed1a2639df1d78a24828d1769458683a50d3dd157a203254748e9930d0c9254d196bb4a28e98e874d1492c34f6bda59293b50524268a1a9932494a421ee5a28e431ee8abd78c1c749194044696ae948516464469323f5ab014a905464569ab01638b53b5a22d4d50ea56bb5dec10569031725492af48eb460e31cd123683a4abd8c8d515a8ea428b345d24dc9515a495926b1926a8fd4957a8386886a8443516ad1a307090a1b6f45c96264346a97a7d17a830e9435aa1f444eab255ea445a97a3554229ed574c741ec3da2d1a2543a965265eab5df15)
(br 72
(k 9 16 0x494a59ef1717ad11fa3a4fd54a2a1a30746445a2e68ba6b62f48c8934d5d3170bd788bd82b44e20818bba478b450d41899ba448d7a8bbf507808ad2368519ef1236749174c5ab1577d8c2f4d12a602355de2f480aa5fa1d2a97b8749fa6acc4689decf7885d5aa88bbe2b4f24a3c49fc14d5749158392580cec09d74c14fd3567e3f480b5492a0a6ab1cc24d45e8bd6ac04efa58890d6cf1a25eced0a08b31d1a4957aef8ac2417b059289f1fa82aa4d174833c99549354962efd24b0524abd0990d69d2b58e19c7b1dc6b5eb56021ab4f1926aa2420e4b3113280c8c8d9257ec561b272022b4d5749150996ac058e4545262a80c1d7a2f4889e2d51aa20c46cfa6b5ec55de3dd151aa7e8fd91a0e3f4d58aa2c91a0e3562a9986bfc48d1586846b45171a286c9cc782822d57111175491663a355a48ccf0f79199e8ac9422cefb2845c5697075e93125478ab5012124490540582284ad4962ac71e24cd2780c5c4c5e28abbc3de4e8ac35ab13)
(k 9 14 0x434a92d476a544f98ead1da212c7568c73bc475de86a65aa0ee45c34ef5aa242d4c9b88ad948e94048ec353220d710e945c74418e945cd57b232624668a908ed778ed86c1c4042d4e280cd53e4058e3b4d577b0411267a2b0524a42a2abd22ad58c846903173449195a48ccf8eaf42f51e33d3a9f7487698476a144466e2b6524c63663c55de09f76ba44a51d5ac1c6ab1c8a8a4c75d216a4cc674fc548aa5aed83af43a9aa3b4d58a888cb5273de6e1d5074a89f3dd070d115888f115b158e93352d1576860cc5aa11546ab652262ed23a8a91b98b55323c422a9f35cc57aef7f86abbcbd1328288b49d7a3548abb476bbc6aa0ac72628ac3476907789318a9eebd3ad1c6892529ed5778d58b8bd0d5988f1688f18697a8b1e317a588ab54c163911495ef1d08aa2e1a45ccf54894a343051a679ab337798e24b1541ccf1ec838f6f15eab6267d))))))
(br 73
(br 99
(k 7 10 0x10d3f48ca0286b543b5321330d8d899405fa202992442461ab16acc4669da494ed868ed4153e465013150d579ec6299a15e997687b172ed316221df0d132cd8d84cc44c9405fa26424636ab6aa24768ed3be22284869ec2655e8f6a9fa4348ebbe37151da8288ec148ebb64a18a6abfc8ec1632454f74162623a88b142863a4eb5493bf602c1)
(k 9 14 0x1820f660ae602950f63f4368b93da56628ac3445622455d20fa5cbb582d122e475d22451d689154c417de283c743448ec5e0eb9868b90b1ab62b0915ab19371d77c6c789aa355823346ac4cff3d8ef1a277a4490925689decd1d277a02ff16b98c4d6e404912b42b5322b652ff838ef1df152226abc435603091422b4a177a1a888957eb367e41d0d3bc8c9de2b50f0921a988ad43b3468a0e77bfe368b0ad446323551d252889aa20c95a1b346aae61a2564895ae944c172ed74866972e98ba7c9292b22daa88888b36329519a2b499488991fe44d9a5cab56a3b456c5d3e1568b9328525226d328b9fc2b62e4cad52a1532de9ecd3fc51d6f1345c34222929d56a444889d45ba659a1d49976b4662494e90ed1731774a7c929fa5ca542e5dad160bdc92a2222f091a327749fa3444de3aef8d83b4fd36c34d13bc77a1b1b1a233488b14a7a524cb55de3f45ac14a4a0277a661a7b9f83f6524cc3474b44ef22e4a8e9495a28f26e475a22c4f1868d504891ae92666f1d2e6b1ab6a9ab5df1b8a9053b4c518a76ba4629d28b0fd11f059591780a54479012871d5a893c1482c758a76b458241496bb4a2c348e91d9088725a92a661a20274a1b1d8bd2c6291d18a56c5d164ad174a8488b1c5e3ac518a5a932d503ad04b2ad778ff155629115ac75a25161b15242779a2898c522c8ba5456bbc8b9db0da2bc60eaf))
(br 77
(k 9 16 0x2122d4d18ecfc3f662214b583a7c19ad19484d51116a5cbb4ea1db0d4ccc4cf4fbdc688cd848889ab19222768ed4a8c9929253b5730d98b1c809016a91d4050974901435fa3bc296757797a90c1c5491622d7afd1de949150e240b357ad5086c1ec61170d344869957876c4480a4a76a12d524a17a64c961a2629942602fd63884c94476231912b1fed12a4214be9f2187152495c9516e97b90d11d13ecd2f5d34109f2f5d3091535e98e17b4786c949aa4a7fb445ea1a34525668cd25a5e99a674f992345410d1adadf374fe3aef8dc8c479aa4c925444d53d842499448c5336971124278a121f5094962ad5638bd3551110d6aa231d13219a86a3a998890d4243364b1d6ab1c868cd3c5ab2b7bc4c868ce7e9aa19dd23a50d5060e0c56aa1a8518a3a5aa86c546297af11a28c98a0eaf1355d286b356e354e91fa7497a4b5db07101435fa0fb4f4250d6a84257a89435d33f578e9434435d2d10669da7eaa4f62c4548cd689dae92644ab56863456f2b0852da7c6a9d23c468a1acd5ba2dee83)
(k 8 12 0xff0ff4fb343c4ed2fa123b4265db316688da548521a9118a76b05fec705ed3ce9345013582233f579fe7b0ed5c91557a3e561d25483dba4c168abc3b63292b1e861da569152231d489724dd4f31cf766c642f4a9245ee2b44751a5693766a4516e9125446626098f0129ccc5e925689252de1a2dc7e9d25bb344c4e91fe8f4893166ccd16125489255c92566c3454972668897fba5ee19a629fa31477d0d0d6a83b509469edd33f1d2495a258e1b15116779a2c157a0c09998bc5093058e2f45e982af1da5ea1af731c7b8c128e76cc6668b18f436a851e4e99c141d4832b4c1939150ef3aa3ac157bb4568c14c5da51ccf86bde4a22c3451649c896390d31def3133c24aad63899a96c545b062313))))
(br 137
(br 81
(br 100
(k 8 12 0x119255aa76c843dddaf90ed54c3411a7b8689d2b5f22b58e1428d10d46886c5542d522e4566a7c93586ab516494f911f1b22a8b07ca361a7b5eabc6a878a2a7ca557a1167b48d1522e888bd92be61a9108ab5484bb642262a18952764aed7c9071f3252463b5094960e263538ad5c7cc6d7a3c46a8bd2564b151156aa223c64a2a478cc492c56ae6311b8a8f11ab1553a2e1a1e289101435aa4957b151255ebe58e9b1aa54d178391b17a8bc1de231c4550750c850d7f915212888898da548d9278ba130d135456828b87184ab5f2cd)
(br 128
(k 7 11 0x7c9a263c143c63a15af98a95749e1a4b460ccd2708d9a88d7cc560a4b53349c45935578566f6a9d5d37155ecbc2428b45e3a4b5338292d455331534b5ec1c5a89d4b4679823dc9e0a33c67bdc558993dc9e1b1119e49c55cd44499e818b91515f27868cf15e7b5e98e304609214d62aaf10d5ba451622c90a1222e2b0d0f66790922e2abd17a4cb1d36d5)
(br 142
(k 8 13 0xbd4b4449827cc85151a2779fe3460a2628919a5e96af97886acc4c141c9ea62f9908ad48441516d131c60be4ef8ad5c8b8c72232111663c55fe3353116aa1455f24850d15a4e96a888ad2d426e869d92be5e34b06acc6422ad8e778c124a60b44679831782ccc9893531e2a2d4bd788d131e0a15145bc61a17a9107b549f424d6a68b342f5a292a2a16ab7545e2434ad548ad3450d66a2c66952c77c8f12f4b507babc550728a16a4d5a2cda1be450ebe132929eeae7c99f0d77c6c5ea2e4c58e22c631eccf8688698f3128a4dd315aa4af97885a99f0d16af915a4c50d5ac4552f7)
(k 9 15 0x48482a0ebd17a22d9af91f28aa4e99bbc3060a5e877b044da25aac724e55df28a99f0d19a1aa8abfc60c158e33488b55de7c88cbfcf122a4959f05077abd1b92be57a17b1503d9267d8da2292be61a910cd3550d778f72123e64299dad162128ad5cf74d8f922b0d484928d544a0e60cccf70cd4c97a224c16ab1e7622a60abc868957697ab919ecd55863c1433c92c55f23bdaa31e0a7d0679f5f26a8f982a7426c939f5f246caf083c6525578f98d9f62abd11941e2a41de231e0a4c5f2cd08ac1cf75e8c11423ea62f79088b09b92d2d271273c64af77c84d973311564d972a124220e81354ff8a9f5deed0f2578f94e8d53b52333e420ef6689d3ebe5e219a354fa8b0ef6aa4aaf8a8b5116ed33c92be5ee136668775a89b92be6370d3a83e430542c73451a3e53b051154d8a1469ded50ff8a9e220ed131e0a22a49d1b82b45f2cd135496121a292c6d3333e0a23693c95f21171924aef262929538c9de7d1ded111b4d4ef999a2929c62abd212788d57ba4624a2bc8b6abbe2a46c3ac442dd3a5ec946887796c7b3ea65f30d48d1c354f10a97b88b84bb62e22aff2358e234d51aaf11293da4e8abb422d253ec444551a1167d284ab76c25de18c49ddaab234459ed231da6ac54cf869073dc9899f0d20e67c243895e3bd231508b46d0d8a917454ed83bc57a1ee78a4eed212788ab938b526a93c26370d067bbc33cabaac26962ade2122cf2f4ab93c941c6124364e4d63649d1b67956cd08d1ec8b978ef1423e9c64a0e28d4d5251562457b418dc55f2ad))))
(br 85
(k 9 16 0x4048097434602848ad7cd942b5722b4d51f282a12bd48a24768ad7c8789f325344ed264f20c52b62282c94d12665a2b4b74e8d584c340b723523016a8316033188887245828b0ed8a8ed18a8f7c849e1a52d2762be62218abd3bc245de80c35aa3e48e8d13bc50be4eaed1ded51339a82363af911b01a5b1582af11d86a0a7c83fe62f1424f91e28493524e917cc955a25ac5334ad15a8912762892c9d0956be62208b80a1331105426af156a87f9157cab4889274b60215b272af157cb144744ecd602d508e8f91549c4e91b33509274cd8b0560b1c2bd8a1f2ed09aab5f2cd0ed22e963d89d4049aab5f2132cd67c34448c76089ac0445c75f2c5888ed31cbd0ee6391667c3476866bb542628a5be61b2b1724353a31cf9628f95e8cf66c746397a49df222c93be61a4357244486b3d9aad9288b31c26c914a8613c4cd458c54d58f313043b52acf6abdc3362a7b8d127468b360a3dd1586868c1482a74cd2f45e860c158e2f5de335f3550997cc3522262f71a2678c53458234449abc48a2d130513a5e84cb14d166be48287f22c8f26a889ec8888d48a65f30d958c73bc3e50d3b9dea70f9436567790d0f94db158e99054a258a8a862cac60b1e0a17a4558a897c8f986b442f4d14347c952c51f26a9655e2f4d5435223dd151a2f966a2e3a1e28aa2c44a2ac7424f70ef3c64a84c343c63a49cf124ef79288b135848f10ff2792a461a22c44a1a918a8c729d0918a8b66be55b1b)
(k 9 16 0x424425012130d4c9ab23256778ef84894a0a5ecade22a4cd3c6430717a4944957a5a9c60e1e24360292a0f2b21a489928b3bd3211931656bd2328098a90a1a8b3bdab1522a78a12434911928f7c87ca421daef649ec3259a5a9c432521494f6202b5494e2bd1da488bd64a029983818df28f0ef46854b35927b19a76a1a998890d405090f15e8752f6423c5df071013157a4061a435df156ad2c8aa1a3450d828b5345251c4868af66a65f219af9435222a4bd43492be5924c464a3a3a9326a8752661a5ebc44c8ce254a9838d1678b514262b462b0520a4c87d2d47b1c42d51e3daf48ea1a993f89933be65622a7ca62bd0b73249933b342853178b546a8cd17a7f988d550a247c8f98ead47c9922655f55e3b0d778b543412d1ebd16a6297a86a647791d78b5448992a711a23a8d2c8bd2346898a86a652255c7f22a7ca1b473a91516ef96490d171b296436222f486d2e3a3150d21a26a855eb56024348f1f25ec74133318e90d16e4cc75f31b10d98a462dc3b6624c5378698a997cc441e331908cd86b55164750d26a8ea1af9246678f17cc942f6028685ec050d4290d669e2d595bdc3a9923e57a41484a4af912682a2a858d862be6224243e59a4698a77901bdc545e8c96691d325432510d989053fe2a334911271d7cc6c4343de1a66cc466be553114c8cd23280a1a62c5422e6241636405ee788434ef4cabd1b09921cfe8b8aa85aac7)))
(br 85
(br 81
(k 8 13 0xff2e4cd1fee94344693a4a8e93bdfe4650d3f449d12d52f57212b1512acf12af966a7c24abd335f23345e99b1f8283fe0a8d3344d53e54bf5d22124ec14fd05498f3322ad182b342135b8aaf632212495f2bd163989d222d42355353e4bd35bf5de1ec4d6c7311fa9aa3e9b9df1505e93a6b7792af986a4477a2a1df091f3259390d42572222fd3e59a4d4f93bdfead1f2829053fc9f925292938b89294d0915e8b9a9317fbf5d233c7c8fe3e56f252e61a3a4a1494929a2f9434b922a284d17cabc3992515aa193a2b0922a98bfddf1d)
(k 9 18 0x34466c253133c335a2f92122128726dfa24e5ea44cd7c8ef424d17fb1c1a27b8e8d160abc74a125c8c73dd9a11f2ab3f66c1474c250e19b4313e08dadc558f1f19a2a48b749a32b7f8232bd48972305155789f6682eba63b0526a2f45d23e9f438e957bf45c99a57bdc0918a9829f22ac78fbfca7331162130d3448a9827c8e9436e68b22a4c5aa3447ea0aa920a8174c5c7e9fe1f2fd848435317cbf42de127c8d18aaf498a1ad5b1bbd2226a6ac347789ba86a747e6afd3fc2fc4419a849d3354461a21a7496335445fa3f5091625cc35aa12a46ae5093360acf24a8494e3349568866bf66e778d11fb311357eb34ffb9c541d29d2360a0b96abbc5c94274cd5fa4d4ef11ad162b043463e3345092a4958afd18ac1a1be53e07e9a284cdc4c5ff434f890a6b37459054d4fd105acd0e2ee91ee11ae9222853559e7cc3446a4e9ba7a678c52ddf22449b988fd3fc2e5facf14e688bd27612f9a1bbe3a1177bc34ff12a4cd1602ea225bb55235f53bf47f862a7c7fa2c2e51ad18284cd1a9f1fe8b7eb0445c2449566ccdfa18acd45ca724e8e99ad182c549291d18aff12acd5382457a23e8d2459ab711d4693ac168be656731a23361a3448b90d4c9a2414fd30486be68aaf09535485869fab9068b060a265faff11574a1a4544cbe5a2cd95860a327493b051ded5050a2ddefd0fd31dd222b053e5a2cd19a84877b56623562a1a2cd265f30d488c145462860a2b497e8c590a2c3064ac70ff0e6f966839be58a13292b344ace6c582b44429e23c662274cd6781169d92adc997cc3422a8b508e9284429330d4e8a1435aa3e468bfd8aef8e90d3e45c893b3cf945612ef08a9f2878490d3e59a22aef7fa2d5a93))
(br 100
(k 7 11 0x92af445de27cb34929525ebf433515212bd7f8494e2bd7ec6466844abc7eb344555e2a59b372562e3547883c5f29598a6c4562eaf22e449163db354e334509e27eabc255f278a6e4a3e5451fb35355151432511545a9c57e4e4da56130d)
(br 142
(k 9 14 0x1365ebe42856a1373f66c144c49ad0dfe4548a846b464e54cfc2a66e27b27ad88124e8717828334b99aa7c22ecf3a93146932a9152266622654223582c7246788733fe62bd7eba424b5148512214a90fe5b936f198a460a93344c8eaf145a6d9e264578b7668994dcdc688fe2f56e4dc945b9524fd362a4cd26e86a77cc344299a7c8af10a494b566a2a9b5e8bd2d51511acd6889b54868c5490a1a850994d8f97e90d2c6d15bb34539367faa51619ecd19e454cd35cec144cf84a4a5a85133d05689cc7ca42ff4f8fd08aaf48aa3497590fe22a4b469528110a2462a234fd398d115a5a91b4b4555e938bc1cb19258685e93341495fa0991327166c2474942176929293350d5b98bf43a9315e9330d3d85a9fa7fcc55b04f91acd3f6b7170b51fb411ff57988b53f692526b6751fe57898c34adc24ff668cd4da65123a499cc48b8a1a0d242925d688d12859a5697b090892b4a1a4bfe2a0ea9d2d43993d2df417f93685136a9109346b627e6f1ed4e2aaacdbd5757d5b35b342455a205d2127375089b3fc3a9325ed8e622f5a315839151a27b27c68a4b2922a3468a2635b4f949515271724a444ad27c5799a935a9d498a862d4cdaa8b545468b36929924a78925989452d5252ab1568af5f2143270d525943143093452593a4445922448a11f286bc64ecd1f25a97a3a47116a8966845d9ae917b253452273246868bd142cd848bd928bd68a6d9eef)
(br 86
(k 7 11 0x20eef11786915778cd45c669d4ff4f8ef67c443fe0e0a327292a1bfcaab35de1deff26e4aa0e77b353e0ef8ac244a9521c60e77b359ef912743477848bbdf31584888a52ef08ad25def97f83a9113e62f0d21a444a1222757790d7cc555e8d063c65fe49e1a19f2722aff77b548ba4a1844552593a46122127b277075c884a1a7b4544568278c1c77a1a92be55e1fa84c1c77a13153e5febd)
(br 79
(k 9 14 0x8aa4af917a74a322764b0509998a32265d227450ce2bd92bf477a4a6886a8f94e9ad330d1aa0ef7cc34d53f4fa4ed0a234bd04b778ef298afa326b9d9f62a274bd1d29292afd17a6a8f94ac34af8f9356922f4b53d90545482d54d67d939071054a97a7b0fa3447d5e93a4abe43f52a355054e8d13a49546b041f5fa1ac7d46905274b53893577b3ce7091173f41ee1ab588893a2439a4ec11523c4a99dc1e0a41477c3486a668bbf5aa424fd1257ea0a3bcfd4a9ec3c4a99dc1d7ab924626efd4162a49468cce0e1de7d08d9b9ded1255f23a49ba4a779f47e9f2956784ec1c8fa2a5251983c1486937688d14abe676246990ef67bc50922a5069233de2224954cbf486a321e28933e4b051a24dcef0aa9586be64e09aa2e7367bbc2f4998a99f0908b9f497072668b9313c66a0fa4acc682fd19e1a3198a83e912d123e99ae60f050fa22454cdc12cfaef868448fa5b91b3722aef6887791b6121a991e2fd4abe6c6cd0ea8290522abd8494917b31305d2267051339886b426921ae42bd3e60e22acd2d48accc2628ab54d6990d699af5deff)
(k 9 14 0x66aa47eaf4414cd9087ec95f22e5414957b071fa3f59a3fcfd3358e41cff5eba4136cd2e56a1214dced2792c343e62a286bd3345e8f966c7e0a0cd82b4468a4af91fa425724151568a4abd838fd084a358e335a30520e4ed27829fa7fa12bd8c882b1c82b45d23e5070bd22e0e530f992a134317241cf99d8d52f4996691584a6e1a11a4ec14445ded5262939f21cc499aa75212cf26274a65defd1157f86abbdfa31c8a87183b460a1324abbc41532d17cb3426333505fa7c89583839c15418c89a9312e646fd20f0526238be64a24a8abe449c8e33ce70568af45e868af4994d91141466be68a20b073e6760d63d87b77a664e234d53e6130daa866c14689310cdaa853bf662f922a82b45161f2cd455053f62f0719a7e8639168d829aae9107669fa19ad182923455075ec64345f209998be59a6a8e917aa0c24509d33546433df21d4cf6a932425335ecc5fa23499132345f2cd1d298b546887398af62aef0ef46a0a1df1522e45c1d7a45422dfa24ddf316a8953bc5ebf41954e997cc36c691)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [95] [89, 107] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
