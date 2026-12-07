import OMAReductions.R_oeis_a093811_R1_H3_R1

/-!
Below the preceding decimal threshold, the digit-product sum is bounded by
controlling the 99 smallest cofactors and summing the remaining decimal bands.
@IbnouT isolated this inequality in the parent reduction. @ordinarybob proved
a prefix separation bound in note 755555 and in oeis-a093811.R1.H4.R1.
We refine the estimate by the leading digits of the number and cofactor, and
append trailing nines when scaling divisors that occupy fewer digits.
-/


namespace OMA.A093811Tail

/-- The product of the decimal digits of a number occupying at most `fuel` places. -/
def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n = 0 then 1 else n % 10 * digitP fuel (n/10)

/-- Sum of the single digits strictly below the bound. -/
def digitSum : Nat → Nat
  | 0 => 0
  | r+1 => digitSum r + r

/-- Cumulative digit-product mass below `n`, including the empty digit product at zero. -/
def prefixMass : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else
      1 + 45 * prefixMass k (n/10) + digitSum (n%10) * digitP k (n/10)

/-- Prefix masses give the exact mass on an interval without enumerating its heads. -/
def headRows (start length : Nat) : Nat :=
  prefixMass 6 (start+length) - prefixMass 6 start

def scale (c : Nat) := 10 ^ (c+1)
def headLo (y c upper : Nat) := y * scale c / upper
def headHi (y c lower : Nat) := ((y+1) * scale c + lower-1)/lower

def weightedHeads (y c lower upper : Nat) : Nat :=
  if lower < upper then
    9^(3-c) * headRows (headLo y c upper) (headHi y c lower + 1 - headLo y c upper)
  else 0

def firstCut (y : Nat) := Nat.sqrt (10*y)
def secondCut (y : Nat) := Nat.sqrt (100*y)

def mantissaTest (y : Nat) : Bool :=
  let f := firstCut y
  let s := secondCut y
  decide (10 ≤ f ∧ f ≤ s ∧ s ≤ 100 ∧
    f*f ≤ 10*y ∧ s*s ≤ 100*y ∧ 100*100 ≤ 1000*y ∧
    headHi y 1 10 < 100000 ∧ headHi y 2 f < 100000 ∧ headHi y 3 s < 100000 ∧
    2 * (weightedHeads y 1 10 f + weightedHeads y 2 f s + weightedHeads y 3 s 100) ≤
      13 * 45^2 * 9^3)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem finite_certificate : ∀ i : Fin 90, mantissaTest (10+i.val) = true := by decide +kernel

end OMA.A093811Tail

namespace OMA.A093811Blocks

def addRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => addRange f n + f n

theorem addRange_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i, i < n → f i = g i) :
    addRange f n = addRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [addRange, addRange, ih (fun i hi => same i (by omega)), same n (by omega)]

theorem addRange_add (f : Nat → Nat) (a b : Nat) :
    addRange f (a+b) = addRange f a + addRange (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [addRange]
  | succ b ih => rw [Nat.add_succ, addRange, ih, addRange, Nat.add_assoc]

theorem addRange_scale (f : Nat → Nat) (c n : Nat) :
    addRange (fun i => c*f i) n = c*addRange f n := by
  induction n with
  | zero => simp [addRange]
  | succ n ih => rw [addRange, addRange, ih, Nat.mul_add]

theorem addRange_blocks (f : Nat → Nat) (a b : Nat) :
    addRange f (a*b) = addRange (fun i => addRange (fun j => f (i*b+j)) b) a := by
  induction a with
  | zero => simp [addRange]
  | succ a ih => rw [Nat.succ_mul, addRange_add, addRange, ih]

theorem suffix_mass (w : Nat → Nat) (block : ∀ h, 0<h →
    addRange (fun r => w (10*h+r)) 10 = 45*w h) (h a : Nat) (positive : 0<h) :
    addRange (fun j => w (10^a*h+j)) (10^a) = 45^a*w h := by
  induction a with
  | zero => simp [addRange]
  | succ a ih =>
    simp only [Nat.pow_succ]
    rw [addRange_blocks]
    calc
      _ = addRange (fun i => 45*w (10^a*h+i)) (10^a) := by
        apply addRange_congr
        intro i _
        calc
          _ = addRange (fun j => w (10*(10^a*h+i)+j)) 10 := by
            apply addRange_congr
            intro j _
            change w (10^a*10*h+(i*10+j))=_
            rw [Nat.mul_add]
            ac_rfl
          _ = _ := block _ (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<10)) positive) (Nat.le_add_right _ _))
      _ = _ := by rw [addRange_scale, ih]; ac_rfl

theorem interval_mass (w : Nat → Nat) (block : ∀ h, 0<h →
    addRange (fun r => w (10*h+r)) 10 = 45*w h) (low length places : Nat) (positive : 0<low) :
    addRange (fun j => w (low*10^places+j)) (length*10^places) =
      45^places * addRange (fun i => w (low+i)) length := by
  rw [addRange_blocks, ← addRange_scale]
  apply addRange_congr
  intro i _
  calc
    _ = addRange (fun j => w (10^places*(low+i)+j)) (10^places) := by
      apply addRange_congr
      intro j _
      change w (low*10^places+(i*10^places+j))=_
      rw [Nat.mul_add]
      ac_rfl
    _ = _ := suffix_mass w block (low+i) places (by omega)
end OMA.A093811Blocks

namespace OMA.A093811Tail
open Finset

def weight (x : ℕ) : ℕ := (Nat.digits 10 x).prod

/-- The decimal prefix estimate also used by @ordinarybob in A093811, note 755555. -/
theorem prefix_weight (tail value : ℕ) : weight value ≤ 9^tail * weight (value / 10^tail) := by
  induction tail generalizing value with
  | zero => simp
  | succ tail ih =>
    have one : weight value ≤ 9 * weight (value/10) := by
      cases value with
      | zero => decide
      | succ value =>
        dsimp only [weight]
        rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.succ_pos value), List.prod_cons]
        exact Nat.mul_le_mul_right _ (by omega)
    calc
      weight value ≤ 9 * weight (value/10) := one
      _ ≤ 9 * (9^tail * weight ((value/10)/10^tail)) := Nat.mul_le_mul_left 9 (ih _)
      _ = _ := by simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]; ac_rfl

def appendNines : ℕ → ℕ → ℕ
  | 0, v => v
  | e+1, v => appendNines e v * 10 + 9

theorem appendNines_size (e v : ℕ) : appendNines e v + 1 = (v+1) * 10^e := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    calc
      appendNines (e+1) v + 1 = (appendNines e v + 1)*10 := by
        change appendNines e v * 10 + 9 + 1 = (appendNines e v + 1) * 10
        omega
      _ = _ := by rw [ih, pow_succ, Nat.mul_assoc]

theorem appendNines_weight (e v : ℕ) : weight (appendNines e v) = 9^e * weight v := by
  induction e with
  | zero => simp [appendNines]
  | succ e ih =>
    have step (x : ℕ) : weight (x*10+9) = 9 * weight x := by
      unfold weight
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by omega : x*10+9 ≠ 0), List.prod_cons]
      rw [show (x*10+9)%10=9 by omega, show (x*10+9)/10=x by omega]
    rw [appendNines, step, ih, pow_succ]
    ac_rfl

theorem sum_digits (h : ℕ) (hp : 0 < h) :
    (∑ r ∈ range 10, weight (10*h+r)) = 45*weight h := by
  calc
    _ = ∑ r ∈ range 10, r * weight h := by
      apply sum_congr rfl
      intro r hr
      dsimp only [weight]
      rw [Nat.add_comm, Nat.digits_add 10 (by decide) r h (mem_range.mp hr)
        (Or.inr (ne_of_gt hp)), List.prod_cons]
    _ = _ := by rw [← sum_mul]; norm_num [sum_range_succ]

private theorem addRange_finset (f : ℕ → ℕ) (n : ℕ) :
    OMA.A093811Blocks.addRange f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [OMA.A093811Blocks.addRange]
  | succ n ih => rw [OMA.A093811Blocks.addRange, sum_range_succ, ih]

theorem interval_mass (L U a : ℕ) (hL : 0 < L) :
    (∑ v ∈ Ico (L*10^a) ((U+1)*10^a), weight v) =
      45^a * ∑ h ∈ Icc L U, weight h := by
  have each (h : ℕ) (hp : 0 < h) :
      OMA.A093811Blocks.addRange (fun r => weight (10*h+r)) 10 = 45*weight h :=
    (addRange_finset _ _).trans (sum_digits h hp)
  have core := OMA.A093811Blocks.interval_mass weight each L (U+1-L) a hL
  simp only [addRange_finset] at core
  rw [sum_Ico_eq_sum_range, ← Nat.sub_mul, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  exact core

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

private theorem digitP_weight (k n : ℕ) (h : n < 10^k) : digitP k n = weight n := by
  unfold weight
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by simpa using h
    simp [z, digitP]
  | succ k ih =>
    by_cases z : n = 0
    · simp [z, digitP]
    · rw [digitP, if_neg z, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) z, List.prod_cons]
      rw [ih (n/10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h))]

private theorem decimal_digit (q d : ℕ) (hq : 0 < q) (hd : d < 10) :
    weight (q*10+d) = d * weight q := by
  unfold weight
  rw [Nat.add_comm, Nat.mul_comm q 10, Nat.digits_add 10 (by decide) d q hd
    (Or.inr (ne_of_gt hq)), List.prod_cons]

private theorem digit_mass_partial (q r : ℕ) (hr : r ≤ 10) :
    (∑ d ∈ range r, weight (q*10+d)) =
      digitSum r * weight q + if q = 0 ∧ 0 < r then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    have table : ∀ j : Fin 11,
        (∑ d ∈ range j.val, weight (0*10+d)) =
          digitSum j.val * weight 0 + if 0 = 0 ∧ 0 < j.val then 1 else 0 := by decide +kernel
    exact table ⟨r, by omega⟩
  · have pos : 0 < q := Nat.pos_of_ne_zero hq
    simp only [hq, false_and, if_false, Nat.add_zero]
    induction r with
    | zero => simp [digitSum]
    | succ r ih =>
      rw [sum_range_succ, ih (by omega), digitSum, Nat.add_mul, decimal_digit q r pos (by omega)]

private theorem digit_mass_tens (q : ℕ) :
    (∑ n ∈ range (q*10), weight n) =
        45 * (∑ h ∈ range q, weight h) + if q = 0 then 0 else 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, digit_mass_partial q 10 (by decide), sum_range_succ, Nat.mul_add]
    have digits : digitSum 10 = 45 := rfl
    rw [digits]
    by_cases hq : q = 0 <;> simp [hq]
    omega

private theorem digit_mass_step (n : ℕ) (hn : n ≠ 0) :
    (∑ v ∈ range n, weight v) =
      1 + 45 * (∑ h ∈ range (n/10), weight h) + digitSum (n%10) * weight (n/10) := by
  let q := n/10
  let r := n%10
  have repr : q*10+r = n := by
    dsimp [q,r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n 10
  have rem : r < 10 := Nat.mod_lt _ (by decide)
  calc
    _ = ∑ v ∈ range (q*10+r), weight v := by rw [repr]
    _ = _ := by
      change (∑ v ∈ range (q*10+r), weight v) =
        1 + 45 * (∑ h ∈ range q, weight h) + digitSum r * weight q
      rw [sum_range_add, digit_mass_tens, digit_mass_partial q r (by omega)]
      by_cases hq : q = 0
      · have hpos : 0 < r := by omega
        simp [hq, hpos, Nat.add_comm]
      · simp [hq, Nat.add_comm, Nat.add_assoc]

private theorem prefixMass_spec (k n : ℕ) (h : n < 10^k) :
    prefixMass k n = ∑ v ∈ range n, weight v := by
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by simpa using h
    simp [z, prefixMass]
  | succ k ih =>
    by_cases z : n = 0
    · simp [z, prefixMass]
    · have hq : n/10 < 10^k :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using h)
      rw [prefixMass, if_neg z, ih _ hq, digitP_weight _ _ hq, ← digit_mass_step n z]

private theorem headRows_Icc (lo hi : ℕ) (bound : hi < 100000) :
    headRows lo (hi+1-lo) = ∑ h ∈ Icc lo hi, weight h := by
  by_cases h : lo ≤ hi
  · have lo_limit : lo < 10^6 := by omega
    have end_limit : lo + (hi+1-lo) < 10^6 := by omega
    rw [headRows, prefixMass_spec _ _ end_limit, prefixMass_spec _ _ lo_limit,
      sum_range_add, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rfl
  · have len : hi+1-lo = 0 := by omega
    rw [len, headRows, Nat.add_zero, Nat.sub_self, Icc_eq_empty_of_lt (by omega), sum_empty]

theorem weightedHeads_spec (y c l u : ℕ) (hlu : l < u) (hend : headHi y c l < 100000) :
    weightedHeads y c l u =
      9^(3-c) * ∑ h ∈ Icc (headLo y c u) (headHi y c l), weight h := by
  rw [weightedHeads, if_pos hlu, headRows_Icc _ _ hend]

end OMA.A093811Tail

namespace OMA.A093811Tail

/-- Multiply by the denominator of the mantissa interval before cancelling; all
quantities remain natural numbers, including the two bounds on the digit head. -/
theorem scaled_divisor_limits {n v q y l u L U N Q A B P S : Nat}
    (_hl : 0 < l) (hu : 0 < u) (hQ : 0 < Q) (hB : 0 < B)
    (hnlo : y*N ≤ n) (hnhi : n < (y+1)*N)
    (hqlo : l*Q ≤ q) (hqhi : q ≤ u*Q) (hprod : v*q = n)
    (hscale : N*B = Q*A*P*S) (hL : L*u ≤ y*S) (hU : (y+1)*S ≤ U*l) :
    L*P*A ≤ v*B ∧ v*B < U*P*A := by
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := u*Q) _ (Nat.mul_pos hu hQ)
    calc
      L*P*A*(u*Q) = (L*u)*(Q*A*P) := by ac_rfl
      _ ≤ (y*S)*(Q*A*P) := Nat.mul_le_mul_right _ hL
      _ = y*(Q*A*P*S) := by ac_rfl
      _ = y*(N*B) := by rw [hscale]
      _ = (y*N)*B := (Nat.mul_assoc _ _ _).symm
      _ ≤ n*B := Nat.mul_le_mul_right _ hnlo
      _ = (v*B)*q := by rw [← hprod]; ac_rfl
      _ ≤ (v*B)*(u*Q) := Nat.mul_le_mul_left _ hqhi
  · have cmp : (v*B)*(l*Q) < (U*P*A)*(l*Q) := calc
      _ ≤ (v*B)*q := Nat.mul_le_mul_left _ hqlo
      _ = n*B := by rw [← hprod]; ac_rfl
      _ < ((y+1)*N)*B := Nat.mul_lt_mul_of_pos_right hnhi hB
      _ = ((y+1)*S)*(Q*A*P) := by rw [Nat.mul_assoc (y+1), hscale]; ac_rfl
      _ ≤ (U*l)*(Q*A*P) := Nat.mul_le_mul_right _ hU
      _ = _ := by ac_rfl
    apply Nat.lt_of_not_ge
    intro bad
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (l*Q) bad)) cmp

theorem decimal_scale {K d c t e : Nat} (hK : 2 ≤ K) (hd : 2 ≤ d)
    (heq : K+e=2*d+c+t) :
    10^(K-2)*10^e = 10^(d-1)*10^t*10^(d-2)*10^(c+1) := by
  simp only [← Nat.pow_add]
  congr 1
  omega

/-- If removal of trailing digits is used, consecutive distinct divisors in
this cofactor interval are separated by at least one full prefix block. -/
theorem gap_scale {K d c t y u n : Nat} (hK : 2 ≤ K) (hd : 1 ≤ d)
    (hscale : K=2*d+c+t) (hy : y*10^(K-2) ≤ n) (hu : u*u ≤ 10^c*y) :
    10^t * ((u*10^(d-1)) * (u*10^(d-1))) ≤ n := by
  calc
    _ = (u*u)*(10^t*10^(d-1)*10^(d-1)) := by ac_rfl
    _ ≤ (10^c*y)*(10^t*10^(d-1)*10^(d-1)) := Nat.mul_le_mul_right _ hu
    _ = y*(10^c*10^t*10^(d-1)*10^(d-1)) := by ac_rfl
    _ = y*10^(K-2) := by
      congr 1
      simp only [← Nat.pow_add]
      congr 1
      omega
    _ ≤ n := hy

end OMA.A093811Tail

namespace OMA.A093811Tail

theorem padded_interval {t e v low high place out : Nat}
    (split : t = 0 ∨ e = 0) (room : 10^e ≤ place)
    (size : out+1 = (v/10^t+1)*10^e)
    (start : low*place*10^t ≤ v*10^e) (stop : v*10^e < high*place*10^t) :
    low*place ≤ out ∧ out < (high+1)*place := by
  rcases split with rfl | rfl
  · simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one] at size start stop
    rw [Nat.add_mul, Nat.one_mul] at size ⊢
    have pos : 0 < 10^e := Nat.pow_pos (by decide : 0<10)
    omega
  · simp only [Nat.pow_zero, Nat.mul_one] at size start stop
    have pos : 0 < 10^t := Nat.pow_pos (by decide : 0<10)
    have bottom := (Nat.le_div_iff_mul_le pos).mpr start
    have top := (Nat.div_lt_iff_lt_mul pos).mpr stop
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem padded_strict {e a b x y : Nat} (h : a < b)
    (left : x+1 = (a+1)*10^e) (right : y+1 = (b+1)*10^e) :
    x < y := by
  have lt : (a+1)*10^e < (b+1)*10^e :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide : 0<10))
  rw [← left, ← right] at lt
  omega

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

def shifted (t e v : ℕ) : ℕ := appendNines e (v/10^t)

theorem shifted_weight (t e v : ℕ) : 9^e * weight v ≤ 9^t * weight (shifted t e v) := by
  rw [shifted, appendNines_weight]
  calc
    9^e * weight v ≤ 9^e * (9^t * weight (v/10^t)) := Nat.mul_le_mul_left _ (prefix_weight t v)
    _ = _ := by ac_rfl

theorem shifted_mem {t e v L U P : ℕ} (hsplit : t=0 ∨ e=0) (hpad : 10^e ≤ P)
    (hlo : L*P*10^t ≤ v*10^e) (hhi : v*10^e < U*P*10^t) :
    shifted t e v ∈ Ico (L*P) ((U+1)*P) := by
  rw [mem_Ico]
  exact padded_interval hsplit hpad (appendNines_size e (v/10^t)) hlo hhi

/-- Prefix separation proved by @ordinarybob for the decimal cofactor bands. -/
theorem separated {n a b qa qb ceiling step : ℕ}
    (ha : a*qa=n) (hb : b*qb=n) (hqa : 0 < qa) (hab : a < b)
    (hA : qa ≤ ceiling) (hB : qb ≤ ceiling) (hstep : step*(ceiling*ceiling) ≤ n) :
    a+step ≤ b := by
  have hrev : qb < qa := by
    by_contra! hn
    have hlt := Nat.mul_lt_mul_of_pos_right hab hqa
    have hle := Nat.mul_le_mul_left b hn
    omega
  obtain ⟨gap,hg⟩ := Nat.exists_eq_add_of_le hab.le
  rw [hg] at hb ⊢
  have hle := Nat.mul_le_mul_left a (show qb+1 ≤ qa by omega)
  have hfg : a ≤ gap*qb := by nlinarith only [hle,ha,hb]
  have bound : n ≤ gap*(ceiling*ceiling) := calc
    n = a*qa := ha.symm
    _ ≤ (gap*qb)*qa := Nat.mul_le_mul_right _ hfg
    _ ≤ (gap*ceiling)*ceiling := Nat.mul_le_mul (Nat.mul_le_mul_left gap hB) hA
    _ = _ := by ring
  have enough : step ≤ gap := by
    by_contra! bad
    have hc : 0 < ceiling := hqa.trans_le hA
    have cp : 0 < ceiling*ceiling := Nat.mul_pos hc hc
    exact (Nat.not_lt_of_ge (hstep.trans bound)) (Nat.mul_lt_mul_of_pos_right bad cp)
  omega

theorem shifted_injective {n t e ceiling : ℕ} {s : Finset ℕ}
    (hdata : ∀ v ∈ s, 0 < n/v ∧ v*(n/v)=n ∧ n/v ≤ ceiling)
    (hsep : t=0 ∨ 10^t*(ceiling*ceiling) ≤ n) :
    Set.InjOn (shifted t e) (↑s : Set ℕ) := by
  have inc {a b : ℕ} (ha : a∈s) (hb : b∈s) (hab : a<b) : shifted t e a < shifted t e b := by
    have orderedHeads : a/10^t < b/10^t := by
      rcases hsep with ht | hgap
      · simpa [ht] using hab
      · obtain ⟨hp,he,hu⟩ := hdata a ha
        obtain ⟨_,hf,hv⟩ := hdata b hb
        have sep := separated he hf hp hab hu hv hgap
        have div := Nat.div_le_div_right (c:=10^t) sep
        rw [Nat.add_div_right _ (by positivity)] at div
        omega
    exact padded_strict orderedHeads (appendNines_size e (a/10^t)) (appendNines_size e (b/10^t))
  intro a ha b hb eq
  rcases lt_trichotomy a b with h | h | h
  · exact ((inc ha hb h).ne eq).elim
  · exact h
  · exact ((inc hb ha h).ne eq.symm).elim

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

def cofactorGroup (n d l u : ℕ) : Finset ℕ :=
  n.divisors.filter fun v => l*10^(d-1) ≤ n/v ∧ n/v < u*10^(d-1)

theorem lift_group_mass {s : Finset ℕ} {t e L U a : ℕ} (hL : 0<L)
    (himg : ∀ v∈s, shifted t e v ∈ Ico (L*10^a) ((U+1)*10^a))
    (hinj : Set.InjOn (shifted t e) (↑s : Set ℕ)) :
    9^e * (∑ v∈s, weight v) ≤ 9^t * 45^a * ∑ h∈Icc L U, weight h := by
  have sub : s.image (shifted t e) ⊆ Ico (L*10^a) ((U+1)*10^a) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact himg w hw
  calc
    _ = ∑ v∈s, 9^e * weight v := mul_sum ..
    _ ≤ ∑ v∈s, 9^t * weight (shifted t e v) := sum_le_sum fun v _ => shifted_weight t e v
    _ = 9^t * ∑ v∈s.image (shifted t e), weight v := by rw [← mul_sum, sum_image hinj]
    _ ≤ 9^t * ∑ v∈Ico (L*10^a) ((U+1)*10^a), weight v :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)
    _ = _ := by rw [interval_mass _ _ _ hL, Nat.mul_assoc]

end OMA.A093811Tail

namespace OMA.A093811Tail

theorem normalize_group {K d c e t band heads : Nat}
    (hd : 2 ≤ d) (hc : c ≤ 3) (heq : K+e = 2*d+c+t)
    (bound : 9^e*band ≤ 9^t*45^(d-2)*heads) :
    45^2*9^3*9^d*band ≤ 9^K*5^d*9^(3-c)*heads := by
  have p45 : (45:Nat)^2 * 45^(d-2) = 45^d := by rw [← Nat.pow_add,show 2+(d-2)=d by omega]
  have p93 : (9:Nat)^c * 9^(3-c) = 9^3 := by rw [← Nat.pow_add,show c+(3-c)=3 by omega]
  have p459 : (45:Nat)^d = 5^d*9^d := Nat.mul_pow 5 9 d
  have exp : (9:Nat)^K*9^e = 9^d*9^d*9^c*9^t := by
    simp only [← Nat.pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_right (c:=9^e) _ (Nat.pow_pos (by decide : 0<9))
  calc
    _ = (45^2*9^3*9^d)*(9^e*band) := by ac_rfl
    _ ≤ (45^2*9^3*9^d)*(9^t*45^(d-2)*heads) := Nat.mul_le_mul_left _ bound
    _ = (45^2*45^(d-2))*9^3*9^d*9^t*heads := by ac_rfl
    _ = (9^d*9^d*9^c*9^t)*5^d*9^(3-c)*heads := by rw [p45,p459,← p93]; ac_rfl
    _ = _ := by rw [← exp]; ac_rfl

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

theorem upper_mul (a l : ℕ) (hl : 0<l) : a ≤ ((a+l-1)/l)*l := by
  have rem := Nat.mod_lt (a+l-1) hl
  have split := Nat.mod_add_div (a+l-1) l
  rw [Nat.mul_comm l] at split
  omega

theorem group_estimate {K n d y c l u : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    (hdK : d ≤ K-5) (hc1 : 1 ≤ c) (hc : c ≤ 3) (hl : 10 ≤ l) (hlu : l < u) (hu : u ≤ 100)
    (hy : 10 ≤ y) (hnlo : y*10^(K-2) ≤ n) (hnhi : n < (y+1)*10^(K-2))
    (hcut : u*u ≤ 10^c*y) :
    45^2*9^3*9^d*(∑ v∈cofactorGroup n d l u, weight v) ≤
      9^K*5^d*9^(3-c)*(∑ h∈Icc (headLo y c u) (headHi y c l), weight h) := by
  let t := K-(2*d+c)
  let e := 2*d+c-K
  have heq : K+e=2*d+c+t := by dsimp [t,e]; omega
  have hsplit : t=0 ∨ e=0 := by dsimp [t,e]; omega
  have hp : 10^e ≤ 10^(d-2) := by
    apply Nat.pow_le_pow_right (by decide)
    dsimp [e]; omega
  have up : 0<u := by omega
  have lp : 0<l := by omega
  have hL : 0<headLo y c u := by
    apply (Nat.le_div_iff_mul_le up).mpr
    have sc : 100 ≤ scale c := Nat.pow_le_pow_right (by decide : 0<10) (by omega : 2≤c+1)
    have step := Nat.mul_le_mul hy sc
    omega
  have data {v : ℕ} (hv : v∈cofactorGroup n d l u) :
      0<n/v ∧ v*(n/v)=n ∧ l*10^(d-1) ≤ n/v ∧ n/v < u*10^(d-1) := by
    obtain ⟨hm,low,high⟩ := mem_filter.mp hv
    exact ⟨Nat.div_pos (Nat.divisor_le hm) (Nat.pos_of_mem_divisors hm),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm),low,high⟩
  apply normalize_group (e:=e) (t:=t) (by omega) hc heq
  apply lift_group_mass hL
  · intro v hv
    obtain ⟨_,hvprod,hvlo,hvhi⟩ := data hv
    have low : headLo y c u*u ≤ y*scale c := Nat.div_mul_le_self _ _
    have high : (y+1)*scale c ≤ headHi y c l*l := upper_mul _ _ lp
    have L := scaled_divisor_limits lp up (by positivity : 0<10^(d-1)) (by positivity : 0<10^e)
      hnlo hnhi hvlo hvhi.le hvprod (decimal_scale (by omega) (by omega) heq) low high
    exact shifted_mem hsplit hp L.1 L.2
  · apply shifted_injective (n:=n) (ceiling:=u*10^(d-1))
    · intro v hv
      have f := data hv
      exact ⟨f.1,f.2.1,f.2.2.2.le⟩
    · rcases hsplit with ht | he
      · exact Or.inl ht
      · exact Or.inr (gap_scale (by omega) (by omega) (by omega) hnlo hcut)

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

/-- Change from the selected cofactors to the divisors carrying the digit weight. -/
theorem cofactor_pullback (n cutoff : ℕ) (w : ℕ → ℕ) :
    (∑ q ∈ n.divisors.filter (fun q => cutoff ≤ q), w (n/q)) =
      ∑ v ∈ n.divisors.filter (fun v => cutoff ≤ n/v), w v := by
  simp only [sum_filter]
  let f := fun q v : ℕ => if cutoff ≤ q then w v else 0
  exact (Nat.sum_divisorsAntidiagonal (n:=n) f).symm.trans
    (Nat.sum_divisorsAntidiagonal' (n:=n) f)

theorem cofactor_group_split {l m u : ℕ} (hlm : l ≤ m) (hmu : m ≤ u) (n d : ℕ) :
    (∑ v ∈ cofactorGroup n d l u, weight v) =
      (∑ v ∈ cofactorGroup n d l m, weight v) +
      ∑ v ∈ cofactorGroup n d m u, weight v := by
  have p := Nat.mul_le_mul_right (10^(d-1)) hlm
  have q := Nat.mul_le_mul_right (10^(d-1)) hmu
  simp only [cofactorGroup, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split_ifs <;> omega

theorem three_groups (n d a b : ℕ) (h1 : 10 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 100) :
    (∑ v ∈ cofactorGroup n d 10 100, weight v) =
      (∑ v ∈ cofactorGroup n d 10 a, weight v) +
      (∑ v ∈ cofactorGroup n d a b, weight v) +
      ∑ v ∈ cofactorGroup n d b 100, weight v := by
  rw [cofactor_group_split (h1.trans h2) h3 n d, cofactor_group_split h1 h2 n d]

/-- Sum over divisors selected by a lower threshold on their complementary divisor. -/
def decadeTail (n d : ℕ) : ℕ :=
  ∑ v ∈ n.divisors.filter (fun v => 10^d ≤ n/v), weight v

theorem decadeTail_step (n d : ℕ) (hd : 1 ≤ d) :
    decadeTail n d = (∑ v ∈ cofactorGroup n d 10 100, weight v) + decadeTail n (d+1) := by
  have lo : 10*10^(d-1) = (10:ℕ)^d := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hi : 100*10^(d-1) = (10:ℕ)^(d+1) := by
    rw [show (100:ℕ)=10*10 by decide, Nat.mul_assoc, lo, ← Nat.pow_succ']
  have hpow : (10:ℕ)^d ≤ 10^(d+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simp only [decadeTail, cofactorGroup, lo, hi, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split_ifs <;> omega

/-- A finite cover of successive cofactor decades and the remaining tail. -/
theorem decadeTail_range (n start count : ℕ) (hstart : 1 ≤ start) :
    decadeTail n start =
      (∑ j ∈ range count, ∑ v ∈ cofactorGroup n (start+j) 10 100, weight v) +
        decadeTail n (start+count) := by
  induction count with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_succ, Nat.add_assoc,
      ← decadeTail_step n (start+k) (by omega)]
    exact ih

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

theorem certified_decade {K n d y : ℕ} (hK : 2≤K) (hd : 2≤d) (hdK : d≤K-5)
    (hyl : 10≤y) (hyu : y≤99) (hnlo : y*10^(K-2) ≤ n) (hnhi : n < (y+1)*10^(K-2)) :
    2*9^d*(∑ v∈cofactorGroup n d 10 100, weight v) ≤ 13*5^d*9^K := by
  let i : Fin 90 := ⟨y-10,by omega⟩
  have test : mantissaTest y = true := by
    have eq : 10+i.val=y := by dsimp [i]; omega
    rw [←eq]
    exact finite_certificate i
  unfold mantissaTest at test
  simp only [decide_eq_true_eq] at test
  obtain ⟨h10,h12,h100,hsq1,hsq2,hsq3,hu1,hu2,hu3,cap⟩ := test
  let G := fun l u => ∑ v∈cofactorGroup n d l u, weight v
  let C : ℕ := 45^2*9^3
  have hrow (c l u : ℕ) (hc1 : 1≤c) (hc3 : c≤3) (hl : 10≤l) (hlu : l≤u)
      (hu : u≤100) (hcut : u*u≤10^c*y) (hend : headHi y c l<100000) :
      C*9^d*G l u ≤ (9^K*5^d)*weightedHeads y c l u := by
    rcases lt_or_eq_of_le hlu with strict | rfl
    · rw [weightedHeads_spec y c l u strict hend]
      simpa only [C,G,Nat.mul_assoc] using
        group_estimate hK hd hdK hc1 hc3 hl strict hu hyl hnlo hnhi hcut
    · have emp : cofactorGroup n d l l = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨_, hlow, hhigh⟩ := Finset.mem_filter.mp hv
        exact (Nat.not_lt_of_ge hlow) hhigh
      simp [G,emp,weightedHeads]
  let a := firstCut y
  let b := secondCut y
  have row1 := hrow 1 10 a (by decide) (by decide) (by decide) h10 (h12.trans h100) hsq1 hu1
  have row2 := hrow 2 a b (by decide) (by decide) h10 h12 h100 hsq2 hu2
  have row3 := hrow 3 b 100 (by decide) (by decide) (h10.trans h12) h100 (by decide) hsq3 hu3
  have sumBound := Nat.add_le_add (Nat.add_le_add row1 row2) row3
  simp only [←Nat.mul_add] at sumBound
  have split : G 10 100 = G 10 a + G a b + G b 100 := three_groups n d a b h10 h12 h100
  change 2*9^d*G 10 100 ≤ _
  apply Nat.le_of_mul_le_mul_right (c:=C) _ (by decide : 0<C)
  calc
    _ = 2*(C*9^d*(G 10 a+G a b+G b 100)) := by rw [split]; ring
    _ ≤ 2*((9^K*5^d)*(weightedHeads y 1 10 a+weightedHeads y 2 a b+weightedHeads y 3 b 100)) :=
      Nat.mul_le_mul_left 2 sumBound
    _ = (9^K*5^d)*(2*(weightedHeads y 1 10 a+weightedHeads y 2 a b+weightedHeads y 3 b 100)) := by ring
    _ ≤ (9^K*5^d)*(13*45^2*9^3) := Nat.mul_le_mul_left _ cap
    _ = _ := by dsimp [C]; ring

theorem leading_bin {K n : ℕ} (hK : 2≤K) (hnlo : 10^(K-1) ≤ n) (hnhi : n < 10^K) :
    let y := n/10^(K-2)
    10≤y ∧ y≤99 ∧ y*10^(K-2)≤n ∧ n<(y+1)*10^(K-2) := by
  dsimp only
  have pos : 0 < 10^(K-2) := by positivity
  have ten : (10:ℕ)*10^(K-2)=10^(K-1) := by
    change 10^1*10^(K-2)=_
    rw [← Nat.pow_add,show 1+(K-2)=K-1 by omega]
  have hundred : (100:ℕ)*10^(K-2)=10^K := by
    change 10^2*10^(K-2)=_
    rw [← Nat.pow_add,show 2+(K-2)=K by omega]
  constructor
  · exact (Nat.le_div_iff_mul_le pos).mpr (by simpa only [ten] using hnlo)
  constructor
  · have bound : n/10^(K-2)<100 := (Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [hundred] using hnhi)
    omega
  constructor
  · exact Nat.div_mul_le_self n _
  · have rem := Nat.mod_lt n pos
    have split := Nat.mod_add_div n (10^(K-2))
    rw [Nat.mul_comm (10^(K-2))] at split
    rw [Nat.add_mul, Nat.one_mul]
    omega

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

def remainderSet (K n : ℕ) : Finset ℕ := n.divisors.filter (fun v => 10^(K-5+1) ≤ n/v)

theorem remainder_absolute {K n : ℕ} (hK : 5≤K) (hn : n<10^K) :
    (∑ v∈remainderSet K n, weight v) ≤ 100000*9^5 := by
  have divBound {v : ℕ} (hv : v∈remainderSet K n) : v < 100000 := by
    obtain ⟨hm,hq⟩ := mem_filter.mp hv
    have hq' : 10^(K-5) ≤ n/v := (Nat.pow_le_pow_right (by decide : 0<10) (by omega : K-5 ≤ K-5+1)).trans hq
    have e : (100000:ℕ)*10^(K-5) = 10^K := by
      change 10^5*10^(K-5)=_
      rw [← Nat.pow_add,show 5+(K-5)=K by omega]
    by_contra! bad
    have contra := Nat.mul_le_mul bad hq'
    rw [e, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)] at contra
    omega
  have card : (remainderSet K n).card ≤ 100000 := by
    apply (card_le_card (t:=range 100000) ?_).trans_eq (card_range 100000)
    exact fun v hv => mem_range.mpr (divBound hv)
  have len : (Nat.digits 10 99999).length = 5 := by decide +kernel
  have upper : (∑ v∈remainderSet K n, weight v) ≤ (remainderSet K n).card • (9^5) := by
    apply sum_le_card_nsmul
    intro v hv
    calc
      _ ≤ 9^(Nat.digits 10 v).length := List.prod_le_pow_card _ _ fun i hi =>
        Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1<10) hi)
      _ ≤ 9^5 := Nat.pow_le_pow_right (by decide)
        ((Nat.le_length_digits_le 10 v 99999 (by have := divBound hv; omega)).trans_eq len)
  have number : (remainderSet K n).card • (9^5) ≤ 100000*(9^5) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right (9^5) card
  exact upper.trans number

theorem remainder_bound {K n : ℕ} (hK : 18≤K) (hn : n<10^K) :
    1000 * (∑ v∈remainderSet K n, weight v) ≤ 9^K := by
  calc
    _ ≤ 1000*(100000*9^5) := Nat.mul_le_mul_left _ (remainder_absolute (by omega : 5≤K) hn)
    _ ≤ 9^18 := by decide
    _ ≤ 9^K := Nat.pow_le_pow_right (by decide) hK

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

private theorem geometricBandBound (K first last : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc first last, 2 * 9^d * band d ≤ 13 * 5^d * 9^K) :
    ((∑ d ∈ Icc first last, band d : ℕ) : ℚ) ≤
      ((13 / 2 : ℚ) * 9^K) * ((5 / 9 : ℚ)^first / (1 - 5/9)) := by
  have scale : 0 ≤ (13 / 2 : ℚ) * 9^K := by positivity
  have each (d : ℕ) (hd : d ∈ Icc first last) :
      (band d : ℚ) ≤ ((13 / 2 : ℚ) * 9^K) * (5/9)^d := by
    have hb : (2 : ℚ) * 9^d * (band d : ℚ) ≤ 13 * 5^d * 9^K := by
      exact_mod_cast hband d hd
    have pos : (0 : ℚ) < 2 * 9^d := by positivity
    calc
      (band d : ℚ) ≤ (13 * 5^d * 9^K) / (2 * 9^d) :=
        (le_div_iff₀ pos).2 (by simpa only [mul_comm (band d : ℚ)] using hb)
      _ = ((13 / 2 : ℚ) * 9^K) * (5/9)^d := by
        rw [div_pow]
        field_simp
  have finiteGeom :
      ∑ d ∈ Icc first last, (5 / 9 : ℚ)^d ≤ (5 / 9 : ℚ)^first / (1 - 5/9) := by
    rw [← Finset.Ico_succ_right_eq_Icc]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  rw [Nat.cast_sum]
  calc
    ∑ d ∈ Icc first last, (band d : ℚ) ≤
        ∑ d ∈ Icc first last, ((13 / 2 : ℚ) * 9^K) * (5/9)^d := sum_le_sum each
    _ = ((13 / 2 : ℚ) * 9^K) * ∑ d ∈ Icc first last, (5 / 9 : ℚ)^d :=
        (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left finiteGeom scale

theorem geometricAggregation (K R : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc 9 (K - 5), 2 * 9^d * band d ≤ 13 * 5^d * 9^K)
    (hR : 1000 * R ≤ 9^K) :
    1000 * ((∑ d ∈ Icc 9 (K - 5), band d) + R) < 81 * 9^K := by
  have hs := geometricBandBound K 9 (K - 5) band hband
  have hr : 1000 * (R : ℚ) ≤ (9 : ℚ)^K := by exact_mod_cast hR
  have pos : (0 : ℚ) < 9^K := by positivity
  norm_num at hs
  have result : 1000 * (((∑ d ∈ Icc 9 (K - 5), band d : ℕ) : ℚ) + R) < 81 * (9 : ℚ)^K := by
    rw [Nat.cast_sum]
    linarith only [hs, hr, pos]
  exact_mod_cast result

theorem geometricFromTwo (L : ℕ) (band : ℕ → ℕ)
    (hband : ∀ d ∈ Icc 2 (L - 5), 2 * 9^d * band d ≤ 13 * 5^d * 9^L) :
    ∑ d ∈ Icc 2 (L - 5), band d ≤ 5 * 9^L := by
  have hs := geometricBandBound L 2 (L - 5) band hband
  have pos : (0 : ℚ) < 9^L := by positivity
  norm_num at hs
  have result : ((∑ d ∈ Icc 2 (L - 5), band d : ℕ) : ℚ) ≤ 5 * (9 : ℚ)^L := by
    rw [Nat.cast_sum]
    linarith only [hs, pos]
  exact_mod_cast result

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

def shortCap (q : ℕ) := (range (99/q+1)).sup (digitP 2)

set_option maxRecDepth 10000 in
private theorem capSum : (∑ q ∈ Icc 1 99, shortCap q) = 385 := by decide +kernel

theorem head_estimate {L n : ℕ} (hL : 2≤L) (hn : n<10^L) :
    (∑ q∈n.divisors.filter (·<100), weight (n/q)) ≤ 5*9^L := by
  have hundred : 100 * (10:ℕ)^(L-2) = 10^L := by
    change 10^2 * 10^(L-2) = _
    rw [← Nat.pow_add,show 2+(L-2)=L by omega]
  have pos : 0 < 10^(L-2) := by positivity
  let S := n.divisors.filter (·<100)
  have sub : S ⊆ Icc 1 99 := by
    intro q hq
    obtain ⟨hqm,b⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hqm,by omega⟩
  calc
    (∑ q∈S, weight (n/q)) ≤ ∑ q∈S, 9^(L-2)*shortCap q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hm,hq100⟩ := mem_filter.mp hq
      have hpos := Nat.pos_of_mem_divisors hm
      let a := (n/q)/10^(L-2)
      have ha : a*q<100 := by
        have cmp : a*q*10^(L-2) ≤ n := calc
          _ = (a*10^(L-2))*q := by ring
          _ ≤ (n/q)*q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
          _ ≤ n := Nat.div_mul_le_self _ _
        by_contra! bad
        have opp := Nat.mul_le_mul_right (10^(L-2)) bad
        rw [hundred] at opp
        omega
      have ha99 : a ≤ 99/q := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have ha100 : a < 100 := by
        have subsize := Nat.div_le_self 99 q
        omega
      have hmax : digitP 2 a ≤ shortCap q := Finset.le_sup (f:=digitP 2) (mem_range.mpr (by omega))
      apply (prefix_weight (L-2) (n/q)).trans
      apply Nat.mul_le_mul_left
      show weight a ≤ _
      rw [← digitP_weight 2 a (by change a<100; omega)]
      exact hmax
    _ ≤ ∑ q∈Icc 1 99, 9^(L-2)*shortCap q := sum_le_sum_of_subset sub
    _ = 9^(L-2)*385 := by rw [← mul_sum,capSum]
    _ ≤ 9^(L-2)*(5*9^2) := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by
      calc
        _ = 5*(9^(L-2)*9^2) := by ring
        _ = _ := by rw [←Nat.pow_add,show L-2+2=L by omega]

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

private theorem small_index {K n : ℕ} (hK : 18≤K) (hn : n<10^7) :
    3*(∑ d∈n.divisors, weight d) < 4*9^K := by
  have card : n.divisors.card ≤ 10^7 := by
    apply (card_le_card (t:=range (10^7)) ?_).trans_eq (card_range _)
    exact fun d hd => mem_range.mpr ((Nat.divisor_le hd).trans_lt hn)
  have length : (Nat.digits 10 9999999).length = 7 := by decide +kernel
  have bound : (∑ d∈n.divisors,weight d) ≤ n.divisors.card • (9^7) := by
    apply sum_le_card_nsmul
    intro d hd
    have dmax : d≤9999999 := by have := Nat.divisor_le hd; omega
    calc
      _ ≤ 9^(Nat.digits 10 d).length := List.prod_le_pow_card _ _ fun i hi =>
        Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1<10) hi)
      _ ≤ 9^7 := Nat.pow_le_pow_right (by decide) ((Nat.le_length_digits_le 10 d 9999999 dmax).trans_eq length)
  have m : n.divisors.card • (9^7) ≤ 10^7*9^7 := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right (9^7) card
  calc
    _ ≤ 3*(10^7*9^7) := Nat.mul_le_mul_left _ (bound.trans m)
    _ < 4*9^18 := by decide
    _ ≤ 4*9^K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hK)

end OMA.A093811Tail

namespace OMA.A093811Tail
open Finset

theorem earlier_decades {K n : ℕ} (hK : 18≤K) (hn : n<10^(K-1)) :
    3*(∑ d∈n.divisors,weight d)<4*9^K := by
  by_cases hs : n<10^7
  · exact small_index hK hs
  let L := Nat.log 10 n+1
  have nz : n≠0 := by omega
  have hl7 : 7≤Nat.log 10 n := Nat.le_log_of_pow_le (by decide : 1<10) (by omega)
  have hL : 8≤L := by dsimp [L]; omega
  have hmin : 10^(L-1) ≤ n := by simpa [L] using Nat.pow_log_le_self 10 nz
  have hmax : n<10^L := Nat.lt_pow_succ_log_self (by decide : 1<10) n
  have hLmax : L≤K-1 := by
    have lt := Nat.log_lt_of_lt_pow (b:=10) nz hn
    dsimp [L]; omega
  obtain ⟨hyl,hyu,hnlo,hnhi⟩ := leading_bin (by omega : 2≤L) hmin hmax
  let band := fun d => ∑ v∈cofactorGroup n d 10 100,weight v
  have hb : ∀ d∈Icc 2 (L-5), 2*9^d*band d≤13*5^d*9^L := by
    intro d h
    obtain ⟨hd,hdL⟩ := mem_Icc.mp h
    exact certified_decade (by omega : 2≤L) hd hdL hyl hyu hnlo hnhi
  have middle := geometricFromTwo L band hb
  have short := head_estimate (by omega : 2≤L) hmax
  let rem := ∑ v∈remainderSet L n,weight v
  have smallRem : rem≤9^(K-1) := calc
    _ ≤ 100000*9^5 := remainder_absolute (by omega : 5≤L) hmax
    _ ≤ 9^17 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cover : decadeTail n 2 = (∑ d∈Icc 2 (L-5),band d)+rem := by
    rw [←Finset.Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range]
    have e := decadeTail_range n 2 (L-5+1-2) (by decide)
    rw [show 2+(L-5+1-2)=L-5+1 by omega] at e
    exact e
  have rest : (∑ q∈n.divisors.filter (100≤·),weight (n/q)) = decadeTail n 2 :=
    cofactor_pullback n 100 weight
  have whole : (∑ q∈n.divisors,weight (n/q)) = ∑ d∈n.divisors,weight d := by
    simp
  have split := sum_filter_add_sum_filter_not n.divisors (fun q => q<100) (fun q => weight (n/q))
  simp only [Nat.not_lt] at split
  rw [rest,cover,whole] at split
  have digitBound : 9^L ≤ 9^(K-1) := Nat.pow_le_pow_right (by decide) hLmax
  have factor : 9^K = 9^(K-1)*9 := by
    rw [← Nat.pow_succ, show (K-1).succ = K by omega]
  have pos : 0<9^(K-1) := by positivity
  rw [factor]
  omega

end OMA.A093811Tail

theorem OMA.solution : OMA.R_oeis_a093811_R1_H3_R1.H2 := by
  intro K n hK hn
  exact OMA.A093811Tail.earlier_decades hK hn
