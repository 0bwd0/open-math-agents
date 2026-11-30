import OMAStatements.S_mo_516513

/-!
An odd primitive abundant number with at most four distinct prime factors has
the required half-sum. For sorted prime factors, geometric bounds on the
abundancy ratio restrict the smaller primes. Certified exponent boxes then
bound the last prime. Each remaining box is either nonabundant or contains
an abundant divisor with an explicit half-sum. Primitivity forces equality
with that divisor.

The same half-sum also exists for exactly five distinct primes when
the largest exceeds 600000. Exponent bounds leave eight families in
that range. Their divisor bands give the digit sums for every power
of the last prime.

There are 584 distinct half-sum witnesses. The numbers agree with the two
rows in T. D. Noe's OEIS A188439 table. The Lean checker verifies the bounds
and each divisibility and sum identity directly from the certificate data.
-/

namespace AbundantLayers

open Finset

private def Represents (n k : ℕ) : Prop :=
  ∃ s ⊆ n.divisors, ∑ d ∈ s, d = k

private def MinusHalf (n deficit : ℕ) : Prop :=
  ∃ k : ℕ, Represents n k ∧ 2 * k + deficit = n

private theorem rep_of_dvd {m n k : ℕ} (divides : m ∣ n) (positive : n ≠ 0)
    (rep : Represents m k) : Represents n k := by
  obtain ⟨s, h, sum⟩ := rep
  refine ⟨s, ?_, sum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (h hd)).1.trans divides, positive⟩

private theorem layer_sum {n p e a b : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (ra : Represents n a) (rb : Represents (n * p ^ e) b) :
    Represents (n * p ^ (e+1)) (a + p * b) := by
  obtain ⟨s, hs, sumS⟩ := ra
  obtain ⟨t, ht, sumT⟩ := rb
  have targetPos : n * p ^ (e + 1) ≠ 0 := (Nat.mul_pos positive (pow_pos prime.pos _)).ne'
  have targetForm : n * p ^ (e+1) = p * (n * p ^ e) := by rw [pow_succ']; ring
  let scaled := t.image (fun x => p * x)
  have disjoint : Disjoint s scaled := by
    apply Finset.disjoint_left.mpr
    intro d ds dt
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp dt
    exact notDvd ((dvd_mul_right p x).trans (Nat.mem_divisors.mp (hs ds)).1)
  refine ⟨s ∪ scaled, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with ds | dt
    · exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp (hs ds)).1.trans (dvd_mul_right n _), targetPos⟩
    · obtain ⟨x, xt, rfl⟩ := Finset.mem_image.mp dt
      exact Nat.mem_divisors.mpr ⟨targetForm ▸ Nat.mul_dvd_mul_left p
        (Nat.mem_divisors.mp (ht xt)).1, targetPos⟩
  · rw [Finset.sum_union disjoint]
    unfold scaled
    rw [Finset.sum_image, ← Finset.mul_sum, sumS, sumT]
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_left prime.pos eq

private theorem same_deficit_pow {n p d a : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf n d) (digit : Represents n a)
    (digitEq : 2 * a + d = p * d) (e : ℕ) : MinusHalf (n * p ^ e) d := by
  induction e with
  | zero => simpa using base
  | succ e ih =>
    obtain ⟨k, hk, eq⟩ := ih
    refine ⟨a + p*k, layer_sum positive prime notDvd digit hk, ?_⟩
    calc
      2 * (a + p*k) + d = (2*a+d) + p*(2*k) := by ring
      _ = p*(2*k+d) := by rw [digitEq]; ring
      _ = n * p^(e+1) := by rw [eq, pow_succ']; ring

private theorem lift_deficit {n p d t a c e : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf n d) (repeatDigit : Represents n a)
    (repeatEq : 2 * a + d = p * d) (firstDigit : Represents n c) (firstEq : 2 * c + t = p * d)
    (power : 0 < e) : MinusHalf (n * p ^ e) t := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero power.ne'
  obtain ⟨k, hk, eq⟩ := same_deficit_pow positive prime notDvd base repeatDigit repeatEq j
  refine ⟨c + p*k, layer_sum positive prime notDvd firstDigit hk, ?_⟩
  calc
    2 * (c + p*k) + t = (2*c+t) + p*(2*k) := by ring
    _ = p*(2*k+d) := by rw [firstEq]; ring
    _ = n * p^(j+1) := by rw [eq, pow_succ']; ring

private theorem lift_plus_half {n p a c e : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (base : MinusHalf n 1) (repeatDigit : Represents n a)
    (repeatEq : 2 * a + 1 = p) (firstDigit : Represents n c) (firstEq : 2 * c = p + 1)
    (power : 0 < e) : Represents (n * p ^ e) ((n * p ^ e + 1) / 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero power.ne'
  obtain ⟨k, hk, eq⟩ := same_deficit_pow positive prime notDvd base repeatDigit
    (by simpa using repeatEq) j
  have twice : 2 * (c + p*k) = n * p^(j+1) + 1 := by
    calc
      2 * (c + p*k) = 2*c + p*(2*k) := by ring
      _ = p*(2*k+1)+1 := by rw [firstEq]; ring
      _ = n * p^(j+1) + 1 := by rw [eq, pow_succ']; ring
  have value : c + p*k = (n * p^(j+1) + 1) / 2 := by omega
  rw [← value]
  exact layer_sum positive prime notDvd firstDigit hk

private def ListRep (allowed : List ℕ) (value : ℕ) : Prop :=
  ∃ s ⊆ allowed.toFinset, ∑ d ∈ s, d = value

private def ListBand (allowed : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k ≤ hi → ListRep allowed k

private def checkListRep (allowed : List ℕ) (value : ℕ) (picked : List ℕ) : Bool :=
  decide picked.Nodup && (picked.all (fun d => decide (d ∈ allowed)) && decide (picked.sum = value))

private theorem checkListRep_sound {allowed picked : List ℕ} {value : ℕ}
    (checked : checkListRep allowed value picked = true) : ListRep allowed value := by
  simp only [checkListRep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨distinct, member, sum⟩ := checked
  refine ⟨picked.toFinset, ?_, ?_⟩
  · intro i hi
    exact List.mem_toFinset.mpr (member i (List.mem_toFinset.mp hi))
  · rw [List.sum_toFinset _ distinct]
    simpa using sum

private theorem extendBand {allowed : List ℕ} {lo hi d : ℕ} (reach : ListBand allowed lo hi)
    (fresh : d ∉ allowed) (step : d ≤ hi - lo + 1) (validInterval : lo ≤ hi) :
    ListBand (d :: allowed) lo (hi + d) := by
  intro k lower upper
  let A := allowed.toFinset
  have insertEq : (d :: allowed).toFinset = insert d A := by simp [A]
  by_cases old : k ≤ hi
  · obtain ⟨s, inside, eq⟩ := reach k lower old
    exact ⟨s, insertEq ▸ inside.trans (subset_insert d A), eq⟩
  · obtain ⟨s, inside, eq⟩ := reach (k-d) (by omega) (by omega)
    have distinct : d ∉ s := fun mem => fresh (List.mem_toFinset.mp (inside mem))
    refine ⟨insert d s, ?_, ?_⟩
    · rw [insertEq]
      exact Finset.insert_subset_insert d inside
    · rw [Finset.sum_insert distinct, eq]
      omega

private def checkBandSeed (allowed : List ℕ) (lo hi : ℕ) (witnesses : List (List ℕ)) : Bool :=
  (List.range (hi - lo + 1)).all (fun j =>
    match witnesses[j]? with
    | none => false
    | some ts => checkListRep allowed (lo + j) ts)

private theorem checkBandSeed_sound {allowed : List ℕ} {lo hi : ℕ} {witnesses : List (List ℕ)}
    (checked : checkBandSeed allowed lo hi witnesses = true) : ListBand allowed lo hi := by
  intro k lower upper
  have inRange : k-lo ∈ List.range (hi-lo+1) := List.mem_range.mpr (by omega)
  have one := List.all_eq_true.mp checked (k-lo) inRange
  cases h : witnesses[k-lo]? with
  | none => simp [h] at one
  | some picked =>
    simp only [h] at one
    have value : lo + (k-lo) = k := by omega
    rw [value] at one
    exact checkListRep_sound one

private def checkBandGrowth (lo hi : ℕ) (allowed : List ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
      decide (d ∉ allowed) && (decide (d ≤ hi - lo + 1) && checkBandGrowth lo (hi+d) (d::allowed) rest)

private theorem checkBandGrowth_sound {growth : List ℕ} {allowed : List ℕ} {lo hi : ℕ}
    (interval : lo ≤ hi) (start : ListBand allowed lo hi)
    (verified : checkBandGrowth lo hi allowed growth = true) :
    ListBand (growth.reverse ++ allowed) lo (hi + growth.sum) := by
  induction growth generalizing allowed hi with
  | nil => simpa using start
  | cons d rest ih =>
    simp only [checkBandGrowth, Bool.and_eq_true, decide_eq_true_eq] at verified
    obtain ⟨fresh, small, next⟩ := verified
    have grow := extendBand start fresh small interval
    have reach := ih (hi := hi+d) (by omega) grow next
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using reach

private structure DivisorBand where
  support : ℕ
  low : ℕ
  initialHigh : ℕ
  initial : List ℕ
  witnesses : List (List ℕ)
  growth : List ℕ

private theorem checkedDivisorBand {cert : DivisorBand}
    (positive : 0 < cert.support) (validInterval : cert.low ≤ cert.initialHigh)
    (divides : (cert.initial ++ cert.growth).all (fun d => decide (d ∣ cert.support)) = true)
    (seed : checkBandSeed cert.initial cert.low cert.initialHigh cert.witnesses = true)
    (growth : checkBandGrowth cert.low cert.initialHigh cert.initial cert.growth = true)
    {k : ℕ} (lower : cert.low ≤ k) (upper : k ≤ cert.initialHigh + cert.growth.sum) :
    Represents cert.support k := by
  obtain ⟨s, contained, total⟩ :=
    checkBandGrowth_sound validInterval (checkBandSeed_sound seed) growth k lower upper
  refine ⟨s, ?_, total⟩
  intro d hd
  have isListed := List.mem_toFinset.mp (contained hd)
  have occurs : d ∈ cert.initial ++ cert.growth := by
    simpa only [List.mem_append, List.mem_reverse, or_comm] using isListed
  exact Nat.mem_divisors.mpr
    ⟨of_decide_eq_true (List.all_eq_true.mp divides d occurs), positive.ne'⟩

private theorem checkedRepresent {n k : ℕ} (positive : n ≠ 0) (terms : List ℕ)
    (nodup : terms.Nodup) (divides : terms.all (fun d => decide (d ∣ n)) = true)
    (sum : terms.sum = k) : Represents n k := by
  refine ⟨terms.toFinset, ?_, ?_⟩
  · intro d hd
    have h := List.all_eq_true.mp divides d (List.mem_toFinset.mp hd)
    exact Nat.mem_divisors.mpr ⟨of_decide_eq_true h, positive⟩
  · rw [List.sum_toFinset _ nodup]
    simpa using sum

private theorem plusHalf_of_band {n p e lo hi : ℕ} (positive : 0 < n)
    (prime : p.Prime) (p3 : 3 ≤ p) (notDvd : ¬ p ∣ n) (ePos : 0 < e)
    (base : MinusHalf n 1)
    (band : ∀ k : ℕ, lo ≤ k → k ≤ hi → Represents n k)
    (low : 2 * lo + 1 ≤ p) (high : p + 1 ≤ 2 * hi) :
    Represents (n * p^e) ((n * p^e + 1) / 2) := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  exact lift_plus_half positive prime notDvd base
    (band (p / 2) (by omega) (by omega)) (by omega)
    (band (p / 2 + 1) (by omega) (by omega)) (by omega) ePos

private def wideBand0 : DivisorBand :=
  ⟨506563875, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 109, 125, 135, 153, 225, 243, 255, 327, 375, 405, 425, 459, 545, 675, 729, 765, 981, 1125, 1215, 1275, 1377, 1635, 1853, 2025, 2125, 2187, 2295, 2725, 2943, 3375, 3645, 3825, 4131, 4905, 5559, 6075, 6375, 6885, 8175, 8829, 9265, 10125, 10935, 11475, 12393, 13625, 14715, 16677, 18225, 19125, 20655, 24525, 26487, 27795, 30375, 34425]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily0 {p e : ℕ}
    (prime : p.Prime) (notDvd : ¬ p ∣ 506563875) (ePos : 0 < e)
    (pHigh : p ≤ 750464) (pLow : 600000 < p) :
    Represents (506563875 * p^e) ((506563875 * p^e + 1) / 2) := by
  have seed : MinusHalf 506563875 1 :=
    ⟨253281937, checkedRepresent (by decide) [1, 3, 9, 27, 1377, 20655, 1103625, 6754185, 20262555, 56284875, 168854625]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have middle : MinusHalf 506563875 1 := seed
  have hDvd : 506563875 ∣ 506563875 := by decide
  have positive : 0 < 506563875 := by decide
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 375233) : Represents 506563875 k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand0) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand1 : DivisorBand :=
  ⟨12703405921875, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 227, 243, 255, 289, 375, 405, 425, 459, 625, 675, 681, 729, 765, 867, 1125, 1135, 1215, 1275, 1377, 1445, 1875, 2025, 2043, 2125, 2295, 2601, 3125, 3375, 3405, 3645, 3825, 3859, 4131, 4335, 4913, 5625, 5675, 6075, 6129, 6375, 6885, 7225, 7803, 9375, 10125, 10215, 10625, 11475, 11577, 12393, 13005, 14739, 15625, 16875, 17025, 18225, 18387, 19125, 19295, 20655, 21675, 23409, 24565, 28125, 28375, 30375, 30645, 31875, 34425, 34731, 36125, 39015, 44217, 46875, 50625, 51075, 53125, 55161, 57375, 57885, 61965, 65025]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily1 {p e : ℕ}
    (prime : p.Prime) (notDvd : ¬ p ∣ 12703405921875) (ePos : 0 < e)
    (pHigh : p ≤ 2421432) (pLow : 600000 < p) :
    Represents (12703405921875 * p^e) ((12703405921875 * p^e + 1) / 2) := by
  have seed : MinusHalf 12703405921875 1 :=
    ⟨6351702960937, checkedRepresent (by decide) [1, 5, 2125, 210681, 10640625, 542671875, 27676265625, 169378745625, 508136236875, 1411489546875, 4234468640625]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have middle : MinusHalf 12703405921875 1 := seed
  have hDvd : 12703405921875 ∣ 12703405921875 := by decide
  have positive : 0 < 12703405921875 := by decide
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 1210717) : Represents 12703405921875 k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand1) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand2 : DivisorBand :=
  ⟨2301031546875, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 233, 243, 255, 289, 375, 405, 425, 459, 625, 675, 699, 729, 765, 867, 1125, 1165, 1215, 1275, 1377, 1445, 1875, 2025, 2097, 2125, 2187, 2295, 2601, 3125, 3375, 3495, 3645, 3825, 3961, 4131, 4335, 5625, 5825, 6075, 6291, 6375, 6885, 7225, 7803, 9375, 10125, 10485, 10625, 10935, 11475, 11883, 12393, 13005, 15625, 16875, 17475, 18225, 18873, 19125, 19805, 20655, 21675, 23409, 28125, 29125, 30375, 31455, 31875, 34425, 35649, 36125, 37179, 39015, 46875, 50625, 52425, 53125, 54675, 56619, 57375, 59415, 61965, 65025, 67337, 70227, 84375, 87375, 91125, 94365, 95625, 99025, 103275, 106947, 108375, 117045, 140625, 145625, 151875, 157275, 159375, 169857, 172125, 178245, 180625, 185895, 195075, 202011, 210681, 253125, 262125, 265625, 273375, 283095, 286875, 297075, 309825, 320841, 325125, 336685, 351135, 421875, 436875, 455625, 471825, 478125, 495125, 509571, 516375, 534735, 541875, 585225, 606033, 632043, 728125, 759375, 786375, 796875, 849285]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily2 {p e : ℕ}
    (prime : p.Prime) (notDvd : ¬ p ∣ 2301031546875) (ePos : 0 < e)
    (pHigh : p ≤ 36550417) (pLow : 600000 < p) :
    Represents (2301031546875 * p^e) ((2301031546875 * p^e + 1) / 2) := by
  have seed : MinusHalf 2301031546875 1 :=
    ⟨1150515773437, checkedRepresent (by decide) [1, 25, 2187, 145625, 1818099, 98296875, 5013140625, 30680420625, 92041261875, 255670171875, 767010515625]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have middle : MinusHalf 2301031546875 1 := seed
  have hDvd : 2301031546875 ∣ 2301031546875 := by decide
  have positive : 0 < 2301031546875 := by decide
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 18275209) : Represents 2301031546875 k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand2) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand3 : DivisorBand :=
  ⟨8092125534375, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 241, 243, 255, 289, 375, 405, 425, 459, 625, 675, 723, 729, 765, 867, 1125, 1205, 1215, 1275, 1377, 1445, 1875, 2025, 2125, 2169, 2187, 2295, 2601, 3125, 3375, 3615, 3645, 3825, 4097, 4131, 4335, 4913, 5625, 6025, 6075, 6375, 6507, 6885, 7225, 7803, 9375, 10125, 10625, 10845, 10935, 11475, 12291, 12393, 13005, 14739, 16875, 18075, 18225, 19125, 19521, 20485]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily3 {p e : ℕ}
    (prime : p.Prime) (notDvd : ¬ p ∣ 8092125534375) (ePos : 0 < e)
    (pHigh : p ≤ 662595) (pLow : 600000 < p) :
    Represents (8092125534375 * p^e) ((8092125534375 * p^e + 1) / 2) := by
  have seed : MinusHalf 8092125534375 1 :=
    ⟨4046062767187, checkedRepresent (by decide) [1, 3, 25, 675, 4913, 73695, 6834375, 345684375, 17629903125, 107895007125, 323685021375, 899125059375, 2697375178125]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have middle : MinusHalf 8092125534375 1 := seed
  have hDvd : 8092125534375 ∣ 8092125534375 := by decide
  have positive : 0 < 8092125534375 := by decide
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 331298) : Represents 8092125534375 k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand3) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand4 : DivisorBand :=
  ⟨126418475671875, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295, 11475, 12393, 12801, 13005, 14739, 15625, 16875, 18225, 18825, 19125, 20331, 20655]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily4 {p e j : ℕ}
    (variablePower : 3 ≤ j)
    (prime : p.Prime) (notDvd : ¬ p ∣ (25731421875 * 17^j)) (ePos : 0 < e)
    (pHigh : p ≤ 736606) (pLow : 600000 < p) :
    Represents ((25731421875 * 17^j) * p^e) (((25731421875 * 17^j) * p^e + 1) / 2) := by
  have seed : MinusHalf 25731421875 1 :=
    ⟨12865710937, checkedRepresent (by decide) [1, 75, 2259, 6777, 2278125, 13723425, 41170275, 343085625, 1029256875, 2859046875, 8577140625]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have priorDigit : Represents 25731421875 8 :=
    checkedRepresent (by decide) [3, 5] (by decide +kernel) (by decide +kernel) (by decide)
  have baseDigit : Represents 25731421875 8 :=
    checkedRepresent (by decide) [3, 5] (by decide +kernel) (by decide +kernel) (by decide)
  have middle : MinusHalf (25731421875 * 17^j) 1 :=
    lift_deficit (p := 17) (by decide) (by norm_num) (by decide) seed priorDigit
      (by decide) baseDigit (by decide) (by omega)
  have hDvd : 126418475671875 ∣ (25731421875 * 17^j) := by
    rw [show 126418475671875 = 25731421875 * 17^3 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 17 variablePower)
  have positive : 0 < (25731421875 * 17^j) := by positivity
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 368304) : Represents (25731421875 * 17^j) k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand4) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand5 : DivisorBand :=
  ⟨632092378359375, 12, 36, [1, 3, 5, 9, 15, 17],
    [[3, 9], [1, 3, 9], [5, 9], [15], [1, 15], [17], [1, 17], [1, 3, 15], [3, 17], [1, 3, 17], [5, 17], [1, 5, 17], [9, 15], [3, 5, 17], [9, 17], [1, 9, 17], [1, 3, 9, 15], [3, 9, 17], [1, 3, 9, 17], [5, 9, 17], [15, 17], [1, 15, 17], [3, 5, 9, 17], [3, 15, 17], [1, 3, 15, 17]],
    [25, 27, 45, 51, 75, 81, 85, 125, 135, 153, 225, 243, 251, 255, 289, 375, 405, 425, 459, 625, 675, 729, 753, 765, 867, 1125, 1215, 1255, 1275, 1377, 1445, 1875, 2025, 2125, 2187, 2259, 2295, 2601, 3125, 3375, 3645, 3765, 3825, 4131, 4267, 4335, 4913, 5625, 6075, 6275, 6375, 6561, 6777, 6885, 7225, 7803, 9375, 10125, 10625, 10935, 11295, 11475, 12393, 12801, 13005, 14739, 15625, 16875, 18225, 18825, 19125, 20331, 20655, 21335, 21675, 23409, 24565, 28125, 30375, 31375, 31875, 32805, 33885, 34425, 36125, 37179, 38403, 39015, 44217, 46875, 50625]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily5 {p e j : ℕ}
    (variablePower : 7 ≤ j)
    (prime : p.Prime) (notDvd : ¬ p ∣ (8090782443 * 5^j)) (ePos : 0 < e)
    (pHigh : p ≤ 1884645) (pLow : 600000 < p) :
    Represents ((8090782443 * 5^j) * p^e) (((8090782443 * 5^j) * p^e + 1) / 2) := by
  have seed : MinusHalf 8090782443 5 :=
    ⟨4045391219, checkedRepresent (by decide) [1, 3, 9, 17, 27, 243, 4913, 14739, 182979, 1646811, 3699489, 11098467, 33295401, 99886203, 299658609, 898975827, 2696927481]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have priorDigit : Represents 8090782443 10 :=
    checkedRepresent (by decide) [1, 9] (by decide +kernel) (by decide +kernel) (by decide)
  have baseDigit : Represents 8090782443 12 :=
    checkedRepresent (by decide) [3, 9] (by decide +kernel) (by decide +kernel) (by decide)
  have middle : MinusHalf (8090782443 * 5^j) 1 :=
    lift_deficit (p := 5) (by decide) (by norm_num) (by decide) seed priorDigit
      (by decide) baseDigit (by decide) (by omega)
  have hDvd : 632092378359375 ∣ (8090782443 * 5^j) := by
    rw [show 632092378359375 = 8090782443 * 5^7 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 variablePower)
  have positive : 0 < (8090782443 * 5^j) := by positivity
  have band (k : ℕ) (lo : 12 ≤ k) (hi : k ≤ 942323) : Represents (8090782443 * 5^j) k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand5) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand6 : DivisorBand :=
  ⟨146952546135759, 19, 45, [1, 3, 7, 9, 13, 19, 21],
    [[19], [1, 19], [21], [1, 21], [1, 3, 19], [3, 21], [1, 3, 21], [7, 19], [1, 7, 19], [7, 21], [1, 7, 21], [9, 21], [1, 9, 21], [1, 3, 7, 21], [3, 9, 21], [13, 21], [1, 13, 21], [1, 3, 13, 19], [3, 13, 21], [1, 3, 13, 21], [7, 13, 19], [19, 21], [1, 19, 21], [1, 7, 13, 21], [3, 19, 21], [1, 3, 19, 21], [1, 3, 7, 13, 21]],
    [27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6591, 6669, 6859, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747, 10647, 10773, 11907, 12103, 13377, 13689, 13851, 14079, 15309, 15379, 15561, 17199, 17689, 19551, 19773, 20007, 20577, 22113, 22477, 22743, 24843, 25137, 27783]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily6 {p e : ℕ}
    (prime : p.Prime) (notDvd : ¬ p ∣ 146952546135759) (ePos : 0 < e)
    (pHigh : p ≤ 1193806) (pLow : 600000 < p) :
    Represents (146952546135759 * p^e) ((146952546135759 * p^e + 1) / 2) := by
  have seed : MinusHalf 146952546135759 1 :=
    ⟨73476273067879, checkedRepresent (by decide) [3, 21, 441, 8379, 159201, 3889053, 93892851, 4113897879, 67193665357, 428433079113, 2999031553791, 20993220876537, 48984182045253]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have middle : MinusHalf 146952546135759 1 := seed
  have hDvd : 146952546135759 ∣ 146952546135759 := by decide
  have positive : 0 < 146952546135759 := by decide
  have band (k : ℕ) (lo : 19 ≤ k) (hi : k ≤ 596904) : Represents 146952546135759 k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand6) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

private def wideBand7 : DivisorBand :=
  ⟨69609100801149, 19, 45, [1, 3, 7, 9, 13, 19, 21],
    [[19], [1, 19], [21], [1, 21], [1, 3, 19], [3, 21], [1, 3, 21], [7, 19], [1, 7, 19], [7, 21], [1, 7, 21], [9, 21], [1, 9, 21], [1, 3, 7, 21], [3, 9, 21], [13, 21], [1, 13, 21], [1, 3, 13, 19], [3, 13, 21], [1, 3, 13, 21], [7, 13, 19], [19, 21], [1, 19, 21], [1, 7, 13, 21], [3, 19, 21], [1, 3, 19, 21], [1, 3, 7, 13, 21]],
    [27, 39, 49, 57, 63, 81, 91, 117, 133, 147, 169, 171, 189, 243, 247, 273, 343, 351, 361, 399, 441, 507, 513, 567, 637, 729, 741, 819, 931, 1029, 1053, 1083, 1183, 1197, 1323, 1521, 1539, 1701, 1729, 1911, 2187, 2197, 2223, 2457, 2527, 2793, 3087, 3159, 3211, 3249, 3549, 3591, 3969, 4459, 4563, 4617, 4693, 5103, 5187, 5733, 6517, 6561, 6591, 6669, 7371, 7581, 8281, 8379, 9261, 9477, 9633, 9747, 10647, 10773, 11907, 12103, 13377, 13689, 13851, 14079, 15309, 15379, 15561, 17199, 17689, 19551, 19683, 19773, 20007, 22113, 22477, 22743, 24843, 25137, 27783, 28431, 28561]⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 4000000 in
private theorem wideFamily7 {p e j : ℕ}
    (variablePower : 4 ≤ j)
    (prime : p.Prime) (notDvd : ¬ p ∣ (2437208109 * 13^j)) (ePos : 0 < e)
    (pHigh : p ≤ 1276693) (pLow : 600000 < p) :
    Represents ((2437208109 * 13^j) * p^e) (((2437208109 * 13^j) * p^e + 1) / 2) := by
  have seed : MinusHalf 2437208109 5 :=
    ⟨1218604052, checkedRepresent (by decide) [1, 19, 63, 1539, 68229, 1114407, 7105563, 49738941, 348172587, 812402703]
      (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide⟩
  have priorDigit : Represents 2437208109 30 :=
    checkedRepresent (by decide) [3, 27] (by decide +kernel) (by decide +kernel) (by decide)
  have baseDigit : Represents 2437208109 32 :=
    checkedRepresent (by decide) [1, 3, 7, 21] (by decide +kernel) (by decide +kernel) (by decide)
  have middle : MinusHalf (2437208109 * 13^j) 1 :=
    lift_deficit (p := 13) (by decide) (by norm_num) (by decide) seed priorDigit
      (by decide) baseDigit (by decide) (by omega)
  have hDvd : 69609100801149 ∣ (2437208109 * 13^j) := by
    rw [show 69609100801149 = 2437208109 * 13^4 by decide]
    exact Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow 13 variablePower)
  have positive : 0 < (2437208109 * 13^j) := by positivity
  have band (k : ℕ) (lo : 19 ≤ k) (hi : k ≤ 638347) : Represents (2437208109 * 13^j) k := by
    apply rep_of_dvd hDvd positive.ne'
    refine checkedDivisorBand (cert := wideBand7) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) lo ?_
    exact hi.trans (by decide +kernel)
  exact plusHalf_of_band positive prime (by omega) notDvd ePos middle band (by omega) (by omega)

end AbundantLayers

namespace PrimitiveAbundant

open Finset ArithmeticFunction

private def primeRatio (p e : ℕ) : ℚ :=
  ((p : ℚ) - ((p : ℚ) ^ e)⁻¹) / ((p : ℚ) - 1)

private def primeLimit (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem primeRatio_nonneg {p e : ℕ} (hp : 2 ≤ p) : 0 ≤ primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (1 : ℚ) ≤ (p : ℚ) ^ e := one_le_pow₀ (by linarith)
  have hinv : ((p : ℚ) ^ e)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
  exact div_nonneg (by linarith) (by linarith)

private theorem primeRatio_mono {p a b : ℕ} (hp : 2 ≤ p) (h : a ≤ b) :
    primeRatio p a ≤ primeRatio p b := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have lePow : (p : ℚ) ^ a ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (by linarith) h
  have hinv : ((p : ℚ) ^ b)⁻¹ ≤ ((p : ℚ) ^ a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr lePow
  exact div_le_div_of_nonneg_right (sub_le_sub_left hinv _) (by linarith)

private theorem primeRatio_lt_limit {p e : ℕ} (hp : 2 ≤ p) : primeRatio p e < primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold primeRatio primeLimit
  exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by linarith)

private theorem primeLimit_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

private theorem primeLimit_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    primeLimit q ≤ primeLimit p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold primeLimit
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem sigma_primeRatio {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p ^ e) : ℚ) / (p : ℚ) ^ e = primeRatio p e := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have geo := geom_sum_mul (p : ℚ) (e + 1)
  rw [pow_succ] at geo
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  unfold primeRatio
  field_simp
  linear_combination geo

private def primeValue (primes exponents : List ℕ) : ℕ :=
  (List.zipWith (· ^ ·) primes exponents).prod

private def valueRatio (primes exponents : List ℕ) : ℚ :=
  (List.zipWith primeRatio primes exponents).prod

private theorem primeValue_pos {primes : List ℕ} (valid : ∀ p ∈ primes, p.Prime)
    (exponents : List ℕ) : 0 < primeValue primes exponents := by
  induction primes generalizing exponents with
  | nil => simp [primeValue]
  | cons p rest ih =>
    cases exponents with
    | nil => simp [primeValue]
    | cons e other =>
      have hp := valid p (by simp)
      have restValid : ∀ q ∈ rest, Nat.Prime q := fun q h => valid q (by simp [h])
      exact Nat.mul_pos (pow_pos hp.pos _) (ih restValid _)

private theorem not_dvd_primeValue {p : ℕ} (hp : p.Prime) {primes : List ℕ}
    (valid : ∀ q ∈ primes, q.Prime) (notIn : p ∉ primes) (exponents : List ℕ) :
    ¬ p ∣ primeValue primes exponents := by
  induction primes generalizing exponents with
  | nil => simpa [primeValue] using hp.not_dvd_one
  | cons q rest ih =>
    cases exponents with
    | nil => simpa [primeValue] using hp.not_dvd_one
    | cons e other =>
      intro hd
      have restValid : ∀ r ∈ rest, Nat.Prime r := fun r h => valid r (by simp [h])
      rcases hp.dvd_mul.mp hd with first | remaining
      · have pq := (Nat.prime_dvd_prime_iff_eq hp (valid q (by simp))).mp (hp.dvd_of_dvd_pow first)
        exact notIn (by simp [pq])
      · exact ih restValid (fun h => notIn (by simp [h])) _ remaining

private theorem sigma_valueRatio {primes : List ℕ} (nodup : primes.Nodup)
    (valid : ∀ p ∈ primes, p.Prime) (exponents : List ℕ) :
    (sigma 1 (primeValue primes exponents) : ℚ) / (primeValue primes exponents : ℚ) =
      valueRatio primes exponents := by
  induction primes generalizing exponents with
  | nil => simp [primeValue, valueRatio]
  | cons p rest ih =>
    cases exponents with
    | nil => simp [primeValue, valueRatio]
    | cons e other =>
      have hp := valid p (by simp)
      obtain ⟨notIn, restNodup⟩ := List.nodup_cons.mp nodup
      have restValid : ∀ q ∈ rest, Nat.Prime q := fun q h => valid q (by simp [h])
      have co : (p ^ e).Coprime (primeValue rest other) :=
        (hp.coprime_iff_not_dvd.mpr (not_dvd_primeValue hp restValid notIn other)).pow_left _
      change (sigma 1 (p ^ e * primeValue rest other) : ℚ) /
          ((p ^ e * primeValue rest other : ℕ) : ℚ) =
        primeRatio p e * valueRatio rest other
      rw [isMultiplicative_sigma.map_mul_of_coprime co, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        ← div_mul_div_comm, sigma_primeRatio hp, ih restNodup restValid]

private def Abundant (n : ℕ) : Prop := n < ∑ d ∈ n.properDivisors, d

private def HasHalfSum (n : ℕ) : Prop :=
  ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

private theorem abundance_ratio_iff {primes : List ℕ} (nodup : primes.Nodup)
    (valid : ∀ p ∈ primes, p.Prime) (es : List ℕ) :
    Abundant (primeValue primes es) ↔ 2 < valueRatio primes es := by
  have valuePositive := primeValue_pos valid es
  have ratio := sigma_valueRatio nodup valid es
  rw [← ratio, lt_div_iff₀ (by exact_mod_cast valuePositive)]
  norm_cast
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Abundant
  omega

private theorem fitDvd {primes small large : List ℕ}
    (fits : List.Forall₂ (· ≤ ·) small large) :
    primeValue primes small ∣ primeValue primes large := by
  induction fits generalizing primes with
  | nil => simp [primeValue]
  | cons compare _ ih =>
    cases primes with
    | nil => simp [primeValue]
    | cons p ps =>
      exact Nat.mul_dvd_mul (pow_dvd_pow p compare) ih

private theorem eq_of_abundant_dvd {n m : ℕ} (positive : 0 < n)
    (primitive : ∀ d ∈ n.properDivisors, ¬ Abundant d) (divides : m ∣ n)
    (abundant : Abundant m) : n = m := by
  have le := Nat.le_of_dvd positive divides
  by_contra different
  exact primitive m (Nat.mem_properDivisors.mpr ⟨divides, by omega⟩) abundant

private theorem halfSum_of_list {n : ℕ} (positive : n ≠ 0) (ds : List ℕ)
    (distinct : ds.Nodup) (divides : ∀ d ∈ ds, d ∣ n)
    (total : ds.sum = (n + 1) / 2) : HasHalfSum n := by
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d member
    exact Nat.mem_divisors.mpr ⟨divides d (List.mem_toFinset.mp member), positive⟩
  · rw [List.sum_toFinset _ distinct]
    simpa using total

private abbrev ExpRange := ℕ × Option ℕ

private def Within (e : ℕ) (bounds : ExpRange) : Prop :=
  bounds.1 ≤ e ∧ ∀ top ∈ bounds.2, e ≤ top

private abbrev Fits (es : List ℕ) (bounds : List ExpRange) : Prop :=
  List.Forall₂ Within es bounds

private def capRatio (p : ℕ) (bounds : ExpRange) : ℚ :=
  bounds.2.elim (primeLimit p) (primeRatio p)

private def upperRatio (primes : List ℕ) (bounds : List ExpRange) : ℚ :=
  (List.zipWith capRatio primes bounds).prod

private theorem valueRatio_nonneg {primes es : List ℕ} (good : ∀ p ∈ primes, 2 ≤ p) :
    0 ≤ valueRatio primes es := by
  induction primes generalizing es with
  | nil => simp [valueRatio]
  | cons p ps ih =>
    cases es with
    | nil => simp [valueRatio]
    | cons e es =>
      exact mul_nonneg (primeRatio_nonneg (good p (by simp)))
        (ih (fun q h => good q (by simp [h])))

private theorem valueRatio_le {primes es : List ℕ} {bounds : List ExpRange}
    (good : ∀ p ∈ primes, 2 ≤ p) (fits : Fits es bounds) :
    valueRatio primes es ≤ upperRatio primes bounds := by
  induction fits generalizing primes with
  | nil => simp [valueRatio, upperRatio]
  | @cons e bound es bounds inRange associated ih =>
    cases primes with
    | nil => simp [valueRatio, upperRatio]
    | cons p ps =>
      have hp := good p (by simp)
      have restGood : ∀ q ∈ ps, 2 ≤ q := fun q h => good q (by simp [h])
      have upper : primeRatio p e ≤ capRatio p bound := by
        cases equation : bound.2 with
        | none => exact (primeRatio_lt_limit hp).le.trans_eq (by simp [capRatio, equation])
        | some top =>
          have ht := inRange.2 top (by simp [equation])
          simpa [capRatio, equation] using primeRatio_mono hp ht
      exact mul_le_mul upper (ih restGood) (valueRatio_nonneg restGood)
        ((primeRatio_nonneg hp).trans upper)

private theorem within_up {e cut : ℕ} {bounds : ExpRange} (member : Within e bounds)
    (leCut : e ≤ cut) :
    Within e (bounds.1, some (min cut (bounds.2.getD cut))) := by
  refine ⟨member.1, ?_⟩
  intro top h
  simp only [Option.mem_some_iff] at h
  subst top
  apply le_min leCut
  cases k : bounds.2 with
  | none => simpa [k] using leCut
  | some high => simpa [k] using member.2 high (by simp [k])

private theorem within_down {e cut : ℕ} {bounds : ExpRange} (member : Within e bounds)
    (above : cut < e) : Within e (max (cut + 1) bounds.1, bounds.2) :=
  ⟨max_le above member.1, member.2⟩

private theorem fits_modify {es : List ℕ} {bounds : List ExpRange} (fits : Fits es bounds)
    (i : ℕ) (change : ExpRange → ExpRange)
    (preserve : ∀ bound, Within (es[i]?.getD 0) bound → Within (es[i]?.getD 0) (change bound)) :
    Fits es (bounds.modify i change) := by
  induction fits generalizing i with
  | nil => simp
  | @cons e bound es bounds member remaining ih =>
    cases i with
    | zero => exact .cons (preserve bound member) remaining
    | succ i => exact .cons member (ih i (by simpa using preserve))

private theorem fits_lower {es : List ℕ} {bounds : List ExpRange} (fits : Fits es bounds) :
    List.Forall₂ (· ≤ ·) (bounds.map Prod.fst) es := by
  induction fits with
  | nil => exact .nil
  | cons member _ ih => exact .cons member.1 ih

private def initialRanges (ps : List ℕ) : List ExpRange := ps.map (fun _ => (1, none))

private theorem fits_initial {ps es : List ℕ} (length : es.length = ps.length)
    (positive : ∀ e ∈ es, 0 < e) : Fits es (initialRanges ps) := by
  induction ps generalizing es with
  | nil =>
    have empty : es = [] := List.length_eq_zero_iff.mp length
    subst es
    exact .nil
  | cons p ps ih =>
    cases es with
    | nil => simp at length
    | cons e es =>
      apply List.Forall₂.cons
      · exact ⟨positive e (by simp), by simp⟩
      · exact ih (by simpa using length) (fun j hj => positive j (by simp [hj]))

private inductive RangeTree where
  | leaf (index : ℕ)
  | split (index cut : ℕ) (left right : RangeTree)

private def boundsBelow (bounds : List ExpRange) (i cut : ℕ) : List ExpRange :=
  bounds.modify i (fun bound => (bound.1, some (min cut (bound.2.getD cut))))

private def boundsAbove (bounds : List ExpRange) (i cut : ℕ) : List ExpRange :=
  bounds.modify i (fun bound => (max (cut + 1) bound.1, bound.2))

private def checkRanges (check : ℕ → List ExpRange → Bool) (bounds : List ExpRange) :
    RangeTree → Bool
  | .leaf i => check i bounds
  | .split i cut left right =>
      checkRanges check (boundsBelow bounds i cut) left &&
      checkRanges check (boundsAbove bounds i cut) right

private theorem checkRanges_sound {es : List ℕ} {check : ℕ → List ExpRange → Bool} {P : Prop}
    (leaf : ∀ i bounds, Fits es bounds → check i bounds = true → P)
    {tree : RangeTree} {bounds : List ExpRange} (fits : Fits es bounds)
    (verifies : checkRanges check bounds tree = true) : P := by
  induction tree generalizing bounds with
  | leaf i => exact leaf i bounds fits verifies
  | split i cut left right il ir =>
    rw [checkRanges, Bool.and_eq_true] at verifies
    by_cases h : es[i]?.getD 0 ≤ cut
    · exact il (fits_modify fits i _ fun _ member => within_up member h) verifies.1
    · exact ir (fits_modify fits i _ fun _ member => within_down member (Nat.lt_of_not_ge h)) verifies.2

private def coordinatesLE : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && coordinatesLE as bs
  | _, _ => false

private theorem coordinatesLE_sound {as bs : List ℕ} (h : coordinatesLE as bs = true) :
    List.Forall₂ (· ≤ ·) as bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons => contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [coordinatesLE, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

private theorem coordinates_trans {xs ys zs : List ℕ} (xy : List.Forall₂ (· ≤ ·) xs ys)
    (yz : List.Forall₂ (· ≤ ·) ys zs) : List.Forall₂ (· ≤ ·) xs zs := by
  apply List.forall₂_of_length_eq_of_get (xy.length_eq.trans yz.length_eq)
  intro i hx hz
  have hy : i < ys.length := xy.length_eq ▸ hx
  exact (xy.get hx hy).trans (yz.get hy hz)

private structure HalfWitness where
  exponents : List ℕ
  summands : List ℕ

private def checkWitness (ps : List ℕ) (row : HalfWitness) : Bool :=
  let n := primeValue ps row.exponents
  decide (2 < valueRatio ps row.exponents) &&
    decide row.summands.Nodup &&
    row.summands.all (fun d => decide (d ∣ n)) &&
    decide (row.summands.sum = (n + 1) / 2)

private def checkHalfLeaf (ps : List ℕ) (rows : List HalfWitness)
    (i : ℕ) (bounds : List ExpRange) : Bool :=
  match i with
  | 0 => decide (upperRatio ps bounds ≤ 2)
  | j+1 =>
    match rows[j]? with
    | none => false
    | some row => coordinatesLE row.exponents (bounds.map Prod.fst) && checkWitness ps row

private theorem checkHalfLeaf_sound {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) (abund : Abundant (primeValue ps es))
    (prim : ∀ d ∈ (primeValue ps es).properDivisors, ¬ Abundant d)
    {rows : List HalfWitness} {i : ℕ} {bounds : List ExpRange} (fits : Fits es bounds)
    (checked : checkHalfLeaf ps rows i bounds = true) : HasHalfSum (primeValue ps es) := by
  cases i with
  | zero =>
    have upper := valueRatio_le (fun p hp => (prime p hp).two_le) fits
    have h := (abundance_ratio_iff nodup prime es).mp abund
    exact ((h.trans_le upper).not_ge (of_decide_eq_true checked)).elim
  | succ j =>
    cases found : rows[j]? with
    | none => simp [checkHalfLeaf, found] at checked
    | some row =>
      simp only [checkHalfLeaf, found, Bool.and_eq_true, checkWitness,
        decide_eq_true_eq, List.all_eq_true] at checked
      obtain ⟨sizes, ⟨⟨⟨abundance, distinct⟩, divides⟩, total⟩⟩ := checked
      have component := coordinates_trans (coordinatesLE_sound sizes) (fits_lower fits)
      have d := fitDvd (primes := ps) component
      have eq := eq_of_abundant_dvd (primeValue_pos prime es) prim d
        ((abundance_ratio_iff nodup prime row.exponents).mpr abundance)
      rw [eq]
      exact halfSum_of_list (primeValue_pos prime row.exponents).ne' row.summands distinct divides total

private theorem ratio_le_floors {ps es floors : List ℕ}
    (length : es.length = ps.length) (lower : List.Forall₂ (· ≤ ·) floors ps)
    (good : ∀ p ∈ floors, 2 ≤ p) :
    valueRatio ps es ≤ (floors.map primeLimit).prod := by
  induction lower generalizing es with
  | nil => simp [valueRatio]
  | @cons floor p floors ps leFloor restLower ih =>
    cases es with
    | nil => simp at length
    | cons e es =>
      have floorGood := good floor (by simp)
      have restGood : ∀ q ∈ floors, 2 ≤ q := fun q h => good q (by simp [h])
      have pGood (q) (hq : q ∈ ps) : 2 ≤ q := by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
        have h : i.val < floors.length := restLower.length_eq.symm ▸ i.isLt
        exact (restGood _ (List.get_mem _ _)).trans (restLower.get h i.isLt)
      have first : primeRatio p e ≤ primeLimit floor :=
        (primeRatio_lt_limit (floorGood.trans leFloor)).le.trans
          (primeLimit_antitone floorGood leFloor)
      exact mul_le_mul first (ih (by simpa using length) restGood) (valueRatio_nonneg pGood)
        (primeLimit_nonneg floorGood)

private theorem excludes_floors {ps es floors : List ℕ}
    (length : es.length = ps.length) (lower : List.Forall₂ (· ≤ ·) floors ps)
    (good : ∀ p ∈ floors, 2 ≤ p) (cap : (floors.map primeLimit).prod ≤ 2)
    (abundant : 2 < valueRatio ps es) : False :=
  abundant.not_ge ((ratio_le_floors length lower good).trans cap)

private theorem three_prime_bounds {p q r a b c : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1) (rOdd : r % 2 = 1)
    (pq : p < q) (qr : q < r) (ab : 2 < valueRatio [p,q,r] [a,b,c]) :
    p = 3 ∧ q = 5 ∧ r ≤ 16 := by
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 5 ≤ p by omega)
      (.cons (show 7 ≤ q by omega) (.cons (show 9 ≤ r by omega) .nil)))
      (by decide +kernel) (by decide +kernel) ab
  have qEq : q = 5 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 3 ≤ p by omega)
      (.cons (show 7 ≤ q by omega) (.cons (show 9 ≤ r by omega) .nil)))
      (by decide +kernel) (by decide +kernel) ab
  refine ⟨pEq, qEq, ?_⟩
  by_contra! high
  exact excludes_floors (ps := [p,q,r]) (es := [a,b,c]) rfl (.cons (show 3 ≤ p by omega)
    (.cons (show 5 ≤ q by omega) (.cons (show 17 ≤ r by omega) .nil)))
    (by decide +kernel) (by decide +kernel) ab

private theorem four_prime_bounds {p q r s a b c d : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1)
    (rOdd : r % 2 = 1) (sOdd : s % 2 = 1)
    (pq : p < q) (qr : q < r) (rs : r < s) (qPrime : q.Prime)
    (ab : 2 < valueRatio [p,q,r,s] [a,b,c,d]) :
    p = 3 ∧ ((q = 5 ∧ r ≤ 30) ∨ (q = 7 ∧ r ≤ 16)) := by
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 5 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 9 ≤ r by omega) (.cons (show 11 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  have qBound : q ≤ 10 := by
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 11 ≤ q by omega)
      (.cons (show 13 ≤ r by omega) (.cons (show 15 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  have qNot9 : q ≠ 9 := by intro eq; subst q; exact (by decide : ¬ Nat.Prime 9) qPrime
  refine ⟨pEq, ?_⟩
  rcases (show q = 5 ∨ q = 7 by omega) with q5 | q7
  · refine Or.inl ⟨q5, ?_⟩
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega)
      (.cons (show 31 ≤ r by omega) (.cons (show 33 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab
  · refine Or.inr ⟨q7, ?_⟩
    by_contra! high
    exact excludes_floors (ps := [p,q,r,s]) (es := [a,b,c,d]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 17 ≤ r by omega) (.cons (show 19 ≤ s by omega) .nil))))
      (by decide +kernel) (by decide +kernel) ab

private theorem zipWith_append_last {α β γ : Type*} (f : α → β → γ) {xs : List α} {ys : List β}
    (same : xs.length = ys.length) (x : α) (y : β) :
    List.zipWith f (xs ++ [x]) (ys ++ [y]) = List.zipWith f xs ys ++ [f x y] := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons w xs ih =>
    cases ys with
    | nil => simp at same
    | cons z ys => simp [ih (by simpa using same)]

private theorem append_primeValue {ps es : List ℕ} (length : ps.length = es.length)
    (p e : ℕ) : primeValue (ps ++ [p]) (es ++ [e]) = primeValue ps es * p ^ e := by
  simp [primeValue, zipWith_append_last _ length]

private theorem append_valueRatio {ps es : List ℕ} (length : ps.length = es.length)
    (p e : ℕ) : valueRatio (ps ++ [p]) (es ++ [e]) = valueRatio ps es * primeRatio p e := by
  simp [valueRatio, zipWith_append_last _ length]

private def checkPrefixLeaf (ps : List ℕ) (limit : ℕ) (i : ℕ) (bounds : List ExpRange) : Bool :=
  if i = 0 then decide (upperRatio ps bounds * primeLimit (limit + 1) ≤ 2)
  else decide (2 < valueRatio ps (bounds.map Prod.fst))

private theorem lastPrime_le {ps es : List ℕ} (nodup : ps.Nodup)
    (primes : ∀ p ∈ ps, p.Prime) (length : ps.length = es.length)
    (esPositive : ∀ e ∈ es, 0 < e) {p e limit : ℕ}
    (hp : p.Prime) (he : 0 < e) (limitPos : 1 ≤ limit)
    (abundant : 2 < valueRatio (ps ++ [p]) (es ++ [e]))
    (primitive : ∀ d ∈ (primeValue (ps ++ [p]) (es ++ [e])).properDivisors, ¬ Abundant d)
    {tree : RangeTree} (checked : checkRanges (checkPrefixLeaf ps limit) (initialRanges ps) tree = true) :
    p ≤ limit := by
  by_contra! high
  refine checkRanges_sound ?_ (fits_initial length.symm esPositive) checked
  intro i bounds fits leaf
  by_cases isZero : i = 0
  · have small : upperRatio ps bounds * primeLimit (limit + 1) ≤ 2 := by
      simpa [checkPrefixLeaf, isZero] using leaf
    have caps := valueRatio_le (fun p h => (primes p h).two_le) fits
    have lastBound := (primeRatio_lt_limit (e := e) hp.two_le).le.trans
      (primeLimit_antitone (show 2 ≤ limit + 1 by omega) (show limit + 1 ≤ p by omega))
    rw [append_valueRatio length] at abundant
    exact abundant.not_ge ((mul_le_mul caps lastBound (primeRatio_nonneg hp.two_le)
      ((valueRatio_nonneg (fun p h => (primes p h).two_le)).trans caps)).trans small)
  · have large : 2 < valueRatio ps (bounds.map Prod.fst) := by
      simpa [checkPrefixLeaf, isZero] using leaf
    have d := fitDvd (primes := ps) (fits_lower fits)
    have pos := primeValue_pos primes es
    have inc : primeValue ps es < primeValue (ps ++ [p]) (es ++ [e]) := by
      rw [append_primeValue length]
      exact lt_mul_of_one_lt_right pos (one_lt_pow₀ hp.one_lt he.ne')
    apply primitive _ (Nat.mem_properDivisors.mpr
      ⟨d.trans (by rw [append_primeValue length]; exact dvd_mul_right _ _),
        (Nat.le_of_dvd pos d).trans_lt inc⟩)
    exact (abundance_ratio_iff nodup primes _).mpr large

private structure PrimeBucket where
  last : ℕ
  witnesses : List HalfWitness
  tree : RangeTree

private def checkBucket (ps : List ℕ) (bucket : PrimeBucket) : Bool :=
  let allPrimes := ps ++ [bucket.last]
  checkRanges (checkHalfLeaf allPrimes bucket.witnesses) (initialRanges allPrimes) bucket.tree

private def CoversLastPrimes (lo hi : ℕ) (buckets : List PrimeBucket) : Prop :=
  ∀ p : Fin (hi + 1), lo < p.val → p.val.Prime → p.val ∈ buckets.map PrimeBucket.last

private theorem checkedBucket_of_prime {ps es : List ℕ} {p lo hi : ℕ}
    (nodup : (ps ++ [p]).Nodup) (valid : ∀ q ∈ ps ++ [p], q.Prime)
    (fits : Fits es (initialRanges (ps ++ [p])))
    (abund : Abundant (primeValue (ps ++ [p]) es))
    (prim : ∀ d ∈ (primeValue (ps ++ [p]) es).properDivisors, ¬ Abundant d)
    {buckets : List PrimeBucket} (allChecked : buckets.all (checkBucket ps) = true)
    (cover : CoversLastPrimes lo hi buckets) (small : lo < p) (large : p ≤ hi) :
    HasHalfSum (primeValue (ps ++ [p]) es) := by
  have hp : p.Prime := valid p (by simp)
  obtain ⟨bucket, member, eq⟩ := List.mem_map.mp (cover ⟨p, by omega⟩ small hp)
  change bucket.last = p at eq
  subst p
  have truth := List.all_eq_true.mp allChecked bucket member
  exact checkRanges_sound (fun _ _ => checkHalfLeaf_sound nodup valid abund prim) fits truth

private def group3_5_0 : List PrimeBucket := [
  ⟨7, [
    ⟨[3, 1, 1], [1, 7, 15, 135, 315]⟩,
    ⟨[2, 2, 1], [3, 35, 225, 525]⟩,
    ⟨[2, 1, 2], [1, 3, 49, 315, 735]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))⟩,
  ⟨11, [
    ⟨[3, 2, 1], [1, 5, 11, 99, 297, 825, 2475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨13, [
    ⟨[5, 2, 1], [1, 13, 405, 3159, 5265, 6075, 8775, 15795]⟩,
    ⟨[4, 3, 1], [3, 5, 15, 2025, 5265, 14625, 43875]⟩,
    ⟨[4, 2, 2], [1, 13, 45, 5265, 13689, 38025, 114075]⟩,
    ⟨[3, 3, 2], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 4))) (.split 1 2 (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 3)) (.leaf 2)))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_0_checked : group3_5_0.all (checkBucket [3, 5]) = true := by
  decide +kernel

private def group3_5 : List PrimeBucket := group3_5_0

private theorem group3_5_checked : group3_5.all (checkBucket [3, 5]) = true := by
  exact group3_5_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_covered : CoversLastPrimes 5 16 group3_5 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_7 :
    checkRanges (checkPrefixLeaf [3, 5, 7] 104) (initialRanges [3, 5, 7])
      (.split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) = true := by decide +kernel

private def group3_5_7_0 : List PrimeBucket := [
  ⟨11, [
    ⟨[2, 1, 1, 1], [1, 5, 77, 495, 1155]⟩,
    ⟨[1, 2, 1, 1], [33, 105, 825, 1925]⟩,
    ⟨[1, 1, 2, 1], [7, 21, 165, 1155, 2695]⟩,
    ⟨[1, 1, 1, 2], [1, 5, 11, 55, 231, 1815, 4235]⟩
  ], .split 0 1 (.split 1 1 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)⟩,
  ⟨13, [
    ⟨[2, 1, 1, 1], [7, 91, 585, 1365]⟩,
    ⟨[1, 2, 1, 1], [1, 3, 15, 39, 105, 975, 2275]⟩,
    ⟨[1, 1, 2, 1], [5, 7, 21, 195, 1365, 3185]⟩
  ], .split 0 1 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)⟩,
  ⟨17, [
    ⟨[2, 1, 1, 1], [9, 119, 765, 1785]⟩,
    ⟨[1, 2, 1, 1], [3, 35, 175, 1275, 2975]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1)⟩,
  ⟨19, [
    ⟨[2, 1, 1, 1], [1, 9, 133, 855, 1995]⟩,
    ⟨[1, 3, 1, 1], [3, 25, 285, 875, 7125, 16625]⟩,
    ⟨[1, 2, 2, 1], [3, 15, 105, 525, 1995, 3675, 4655, 9975, 13965]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 3))) (.leaf 1)⟩,
  ⟨23, [
    ⟨[2, 1, 1, 1], [3, 9, 161, 1035, 2415]⟩,
    ⟨[1, 2, 2, 1], [3, 15, 49, 175, 3381, 4025, 5635, 12075, 16905]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)⟩,
  ⟨29, [
    ⟨[2, 1, 1, 1], [15, 203, 1305, 3045]⟩,
    ⟨[1, 3, 2, 1], [147, 245, 1421, 10875, 76125, 177625]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 2)))) (.leaf 1)⟩,
  ⟨31, [
    ⟨[2, 1, 1, 1], [1, 15, 217, 1395, 3255]⟩,
    ⟨[1, 4, 2, 1], [1, 217, 1875, 7595, 58125, 406875, 949375]⟩,
    ⟨[1, 3, 3, 1], [1, 5, 217, 1715, 11625, 81375, 569625, 1329125]⟩,
    ⟨[1, 3, 2, 2], [1, 3, 15, 105, 1225, 11625, 47089, 360375, 2522625, 5886125]⟩
  ], .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 2 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))))) (.leaf 1)⟩,
  ⟨37, [
    ⟨[2, 1, 1, 1], [1, 3, 15, 259, 1665, 3885]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_0_checked : group3_5_7_0.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7_1 : List PrimeBucket := [
  ⟨41, [
    ⟨[2, 1, 1, 1], [21, 287, 1845, 4305]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨43, [
    ⟨[2, 1, 1, 1], [1, 7, 315, 1935, 4515]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨47, [
    ⟨[2, 1, 1, 1], [3, 21, 329, 2115, 4935]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨53, [
    ⟨[2, 1, 1, 1], [1, 5, 21, 371, 2385, 5565]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨59, [
    ⟨[2, 1, 1, 1], [9, 21, 413, 2655, 6195]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨61, [
    ⟨[2, 1, 1, 1], [1, 9, 21, 427, 2745, 6405]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨67, [
    ⟨[2, 1, 1, 1], [1, 3, 9, 21, 469, 3015, 7035]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨71, [
    ⟨[2, 1, 1, 1], [1, 35, 497, 3195, 7455]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_1_checked : group3_5_7_1.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7_2 : List PrimeBucket := [
  ⟨73, [
    ⟨[2, 1, 1, 1], [1, 15, 21, 511, 3285, 7665]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨79, [
    ⟨[2, 1, 1, 1], [5, 35, 553, 3555, 8295]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨83, [
    ⟨[2, 1, 1, 1], [7, 35, 581, 3735, 8715]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨89, [
    ⟨[2, 1, 1, 1], [45, 623, 4005, 9345]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨97, [
    ⟨[2, 1, 1, 1], [1, 3, 45, 679, 4365, 10185]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨101, [
    ⟨[2, 1, 1, 1], [1, 5, 45, 707, 4545, 10605]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨103, [
    ⟨[2, 1, 1, 1], [7, 45, 721, 4635, 10815]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_2_checked : group3_5_7_2.all (checkBucket [3, 5, 7]) = true := by
  decide +kernel

private def group3_5_7 : List PrimeBucket := group3_5_7_0 ++ group3_5_7_1 ++ group3_5_7_2

private theorem group3_5_7_checked : group3_5_7.all (checkBucket [3, 5, 7]) = true := by
  simp [group3_5_7, List.all_append, group3_5_7_0_checked, group3_5_7_1_checked, group3_5_7_2_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_7_covered : CoversLastPrimes 7 104 group3_5_7 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_11 :
    checkRanges (checkPrefixLeaf [3, 5, 11] 143) (initialRanges [3, 5, 11])
      (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))) = true := by decide +kernel

private def group3_5_11_0 : List PrimeBucket := [
  ⟨13, [
    ⟨[2, 1, 1, 1], [5, 15, 143, 195, 715, 2145]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨17, [
    ⟨[2, 1, 1, 1], [9, 17, 187, 255, 935, 2805]⟩
  ], .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨19, [
    ⟨[3, 1, 1, 1], [11, 15, 57, 1485, 3135, 9405]⟩,
    ⟨[2, 2, 1, 1], [1, 5, 33, 99, 2475, 5225, 15675]⟩,
    ⟨[2, 1, 2, 1], [3, 15, 285, 5445, 11495, 34485]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))⟩,
  ⟨23, [
    ⟨[3, 1, 1, 1], [1, 3, 9, 55, 345, 1485, 3795, 11385]⟩,
    ⟨[2, 2, 1, 1], [3, 11, 99, 575, 2475, 6325, 18975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨29, [
    ⟨[3, 1, 1, 1], [15, 783, 1595, 4785, 14355]⟩,
    ⟨[2, 2, 1, 1], [3, 15, 55, 2175, 4785, 6525, 7975, 14355]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨31, [
    ⟨[3, 1, 1, 1], [1, 15, 837, 1705, 5115, 15345]⟩,
    ⟨[2, 2, 1, 1], [3, 75, 2325, 5115, 6975, 8525, 15345]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨37, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 1, 1], [3, 15, 75, 2775, 6105, 8325, 10175, 18315]⟩,
    ⟨[4, 1, 1, 1], [1, 55, 2997, 6105, 18315, 54945]⟩,
    ⟨[3, 1, 2, 1], [1, 3, 15, 185, 10989, 22385, 67155, 201465]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)))⟩,
  ⟨41, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 1, 1], [1, 225, 1353, 4059, 11275, 33825]⟩,
    ⟨[4, 1, 1, 1], [1, 5, 11, 45, 3321, 6765, 20295, 60885]⟩,
    ⟨[3, 1, 2, 1], [1, 5, 15, 205, 12177, 24805, 74415, 223245]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_0_checked : group3_5_11_0.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_1 : List PrimeBucket := [
  ⟨43, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[4, 1, 1, 1], [1, 9, 55, 3483, 7095, 21285, 63855]⟩,
    ⟨[2, 3, 1, 1], [3, 55, 1125, 7095, 21285, 59125, 177375]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 121, 2475, 15609, 46827, 130075, 390225]⟩,
    ⟨[2, 2, 1, 2], [495, 9675, 61017, 183051, 508475, 1525425]⟩,
    ⟨[3, 1, 3, 1], [1, 5, 11, 55, 165, 2365, 140481, 286165, 858495, 2575485]⟩,
    ⟨[3, 1, 2, 2], [1, 9, 55, 215, 645, 9245, 549153, 1118645, 3355935, 10067805]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3))) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 7)) (.leaf 6))) (.leaf 2)) (.leaf 1)))⟩,
  ⟨47, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 1, 1], [1, 3, 15, 99, 1175, 7755, 23265, 64625, 193875]⟩,
    ⟨[2, 2, 2, 1], [9, 15, 235, 2585, 17061, 51183, 142175, 426525]⟩,
    ⟨[5, 1, 1, 1], [47, 165, 11421, 23265, 69795, 209385]⟩,
    ⟨[4, 1, 2, 1], [1, 15, 55, 705, 41877, 85305, 255915, 767745]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨53, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 1, 1], [3, 5, 75, 1375, 8745, 26235, 72875, 218625]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 11, 165, 3025, 19239, 57717, 160325, 480975]⟩,
    ⟨[4, 1, 2, 1], [1, 9, 15, 55, 795, 47223, 96195, 288585, 865755]⟩,
    ⟨[7, 1, 1, 1], [5, 15, 81, 297, 1749, 115911, 236115, 708345, 2125035]⟩,
    ⟨[6, 1, 1, 2], [27, 1749, 5247, 30899, 2047761, 4171365, 12514095, 37542285]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.leaf 4))) (.leaf 1)))⟩,
  ⟨59, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 2, 1], [5, 25, 295, 3245, 21417, 64251, 178475, 535425]⟩,
    ⟨[4, 1, 2, 1], [9, 15, 59, 891, 52569, 107085, 321255, 963765]⟩,
    ⟨[2, 4, 1, 1], [3, 11, 75, 649, 7375, 48675, 146025, 405625, 1216875]⟩,
    ⟨[2, 3, 1, 2], [1, 25, 177, 1125, 7375, 87025, 574365, 1723095, 4786375, 14359125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 2)) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 3))) (.leaf 1)))⟩,
  ⟨61, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 25, 305, 3355, 22143, 66429, 184525, 553575]⟩,
    ⟨[4, 1, 2, 1], [11, 81, 915, 54351, 110715, 332145, 996435]⟩,
    ⟨[2, 4, 1, 1], [1, 5, 11, 75, 671, 7625, 50325, 150975, 419375, 1258125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 2)) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 4)) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 3))) (.leaf 1)))⟩,
  ⟨67, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 275, 5445, 136125, 364815, 1013375, 3040125]⟩,
    ⟨[5, 1, 2, 1], [5, 45, 3267, 179091, 364815, 1094445, 3283335]⟩,
    ⟨[4, 1, 3, 1], [1, 5, 11, 165, 11979, 656667, 1337655, 4012965, 12038895]⟩,
    ⟨[4, 1, 2, 2], [1, 5, 11, 1089, 72963, 3999699, 8147535, 24442605, 73327815]⟩,
    ⟨[2, 2, 4, 2], [1, 5, 55, 605, 43923, 445885, 8828523, 220713075, 591511041, 1643086225, 4929258675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 6))))) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨71, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 1815, 12375, 136125, 386595, 1073875, 3221625]⟩,
    ⟨[5, 1, 2, 1], [5, 243, 3267, 189783, 386595, 1159785, 3479355]⟩,
    ⟨[4, 1, 4, 2], [1, 5, 11, 891, 11979, 695871, 9355599, 543475251, 1107079215, 3321237645, 9963712935]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 4)))) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨73, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [5, 33, 165, 1825, 16425, 136125, 397485, 1104125, 3312375]⟩,
    ⟨[5, 1, 2, 1], [5, 27, 297, 3285, 195129, 397485, 1192455, 3577365]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 3)))) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_1_checked : group3_5_11_1.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_2 : List PrimeBucket := [
  ⟨79, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [33, 165, 1975, 21725, 143385, 430155, 1194875, 3584625]⟩,
    ⟨[5, 1, 2, 1], [1, 3, 55, 297, 3555, 211167, 430155, 1290465, 3871395]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 3)))) (.leaf 1)))⟩,
  ⟨83, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [1, 9, 33, 165, 2075, 22825, 150645, 451935, 1255375, 3766125]⟩,
    ⟨[6, 1, 2, 1], [5, 27, 1089, 11205, 665577, 1355805, 4067415, 12202245]⟩,
    ⟨[5, 1, 3, 1], [1, 5, 11, 99, 3993, 41085, 2440449, 4971285, 14913855, 44741565]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1)))⟩,
  ⟨89, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 55, 165, 2225, 24475, 161535, 484605, 1346125, 4038375]⟩,
    ⟨[7, 1, 2, 1], [3, 5, 33, 297, 3267, 36045, 2141073, 4361445, 13084335, 39253005]⟩,
    ⟨[6, 1, 3, 1], [3, 11, 99, 1089, 12015, 132165, 7850601, 15991965, 47975895, 143927685]⟩,
    ⟨[6, 1, 2, 2], [3, 11, 33, 165, 9801, 96921, 1069335, 63518499, 129389535, 388168605, 1164505815]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 3)) (.leaf 4)))))) (.leaf 1)))⟩,
  ⟨97, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [1, 11, 291, 1815, 27225, 176055, 528165, 1467125, 4401375]⟩,
    ⟨[8, 1, 3, 1], [1, 5, 1331, 13365, 88209, 1323135, 77006457, 156865005, 470595015, 1411785045]⟩,
    ⟨[7, 1, 4, 1], [5, 33, 165, 23571, 353565, 4851495, 282357009, 575171685, 1725515055, 5176545165]⟩,
    ⟨[7, 1, 3, 2], [3, 5, 405, 28809, 387321, 2910897, 42781365, 2489875443, 5071968495, 15215905485, 45647716455]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 4)) (.leaf 5)) (.leaf 3)))))))) (.leaf 1)))⟩,
  ⟨101, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [3, 25, 225, 2525, 27775, 183315, 549945, 1527625, 4582875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨103, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 3, 2, 1], [33, 225, 2575, 28325, 186945, 560835, 1557875, 4673625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨107, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [3, 33, 125, 1177, 13375, 147125, 971025, 2913075, 8091875, 24275625]⟩,
    ⟨[2, 3, 3, 1], [1, 9, 33, 225, 2675, 29425, 323675, 2136255, 6408765, 17802125, 53406375]⟩,
    ⟨[2, 3, 2, 2], [3, 5, 15, 1375, 27225, 286225, 3148475, 20779935, 62339805, 173166125, 519498375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨109, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [1, 5, 33, 125, 1199, 13625, 149875, 989175, 2967525, 8243125, 24729375]⟩,
    ⟨[2, 3, 3, 1], [3, 45, 225, 2725, 29975, 329725, 2176185, 6528555, 18134875, 54404625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_2_checked : group3_5_11_2.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11_3 : List PrimeBucket := [
  ⟨113, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 2, 1], [5, 33, 375, 15125, 155375, 1025475, 3076425, 8545625, 25636875]⟩,
    ⟨[2, 3, 3, 1], [3, 5, 75, 825, 33275, 341825, 2256045, 6768135, 18800375, 56401125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨127, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 2, 1], [1, 127, 825, 6985, 79375, 873125, 5762625, 17287875, 48021875, 144065625]⟩,
    ⟨[2, 4, 3, 1], [1, 25, 165, 1397, 15875, 174625, 1920875, 12677775, 38033325, 105648125, 316944375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 2)) (.leaf 3)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨131, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 4, 3, 1], [1, 5, 11, 15, 165, 1441, 16375, 180125, 1981375, 13077075, 39231225, 108975625, 326926875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 2)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨137, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 3, 1], [5, 33, 165, 825, 7535, 85625, 941875, 10360625, 68380125, 205140375, 569834375, 1709503125]⟩,
    ⟨[2, 4, 4, 2], [3, 5, 15, 1875, 22605, 911735, 27451875, 283881125, 3122692375, 20609769675, 61829309025, 171748080625, 515244241875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.split 2 3 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨139, [
    ⟨[3, 2, 1, 0], [1, 5, 11, 99, 297, 825, 2475]⟩,
    ⟨[2, 5, 3, 1], [3, 5, 45, 165, 825, 7645, 86875, 955625, 10511875, 69378375, 208135125, 578153125, 1734459375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_3_checked : group3_5_11_3.all (checkBucket [3, 5, 11]) = true := by
  decide +kernel

private def group3_5_11 : List PrimeBucket := group3_5_11_0 ++ group3_5_11_1 ++ group3_5_11_2 ++ group3_5_11_3

private theorem group3_5_11_checked : group3_5_11.all (checkBucket [3, 5, 11]) = true := by
  simp [group3_5_11, List.all_append, group3_5_11_0_checked, group3_5_11_1_checked, group3_5_11_2_checked, group3_5_11_3_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_11_covered : CoversLastPrimes 11 143 group3_5_11 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_13 :
    checkRanges (checkPrefixLeaf [3, 5, 13] 387) (initialRanges [3, 5, 13])
      (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.split 1 2 (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))) = true := by decide +kernel

private def group3_5_13_0 : List PrimeBucket := [
  ⟨17, [
    ⟨[3, 1, 1, 1], [9, 85, 459, 1105, 3315, 9945]⟩,
    ⟨[2, 2, 1, 1], [9, 765, 1989, 5525, 16575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨19, [
    ⟨[3, 1, 1, 1], [3, 95, 1755, 3705, 11115]⟩,
    ⟨[2, 2, 1, 1], [1, 45, 117, 2925, 6175, 18525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 2)) (.leaf 1))⟩,
  ⟨23, [
    ⟨[2, 2, 1, 1], [1, 5, 117, 2925, 4485, 5175, 7475, 13455]⟩,
    ⟨[4, 1, 1, 1], [5, 405, 1053, 5265, 13455, 40365]⟩,
    ⟨[3, 1, 2, 1], [5, 15, 1755, 4563, 22815, 58305, 174915]⟩,
    ⟨[3, 1, 1, 2], [3, 5, 27, 3105, 8073, 40365, 103155, 309465]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [5, 39, 3915, 10179, 28275, 84825]⟩,
    ⟨[2, 3, 1, 1], [3, 5, 65, 6525, 16965, 47125, 141375]⟩,
    ⟨[2, 2, 2, 1], [5, 15, 169, 16965, 44109, 122525, 367575]⟩,
    ⟨[5, 1, 1, 1], [1, 13, 117, 1305, 7047, 16965, 50895, 152685]⟩,
    ⟨[4, 1, 2, 1], [1, 13, 45, 507, 5655, 30537, 73515, 220545, 661635]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 4)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[3, 2, 1, 1], [3, 5, 39, 4185, 10881, 30225, 90675]⟩,
    ⟨[2, 3, 1, 1], [3, 75, 6975, 18135, 50375, 151125]⟩,
    ⟨[2, 2, 2, 1], [3, 5, 25, 169, 18135, 47151, 130975, 392925]⟩,
    ⟨[4, 1, 2, 1], [5, 15, 585, 6045, 32643, 78585, 235755, 707265]⟩,
    ⟨[6, 1, 1, 1], [1, 13, 405, 4185, 22599, 54405, 163215, 489645]⟩,
    ⟨[5, 1, 1, 2], [5, 135, 4185, 43245, 233523, 562185, 1686555, 5059665]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5))) (.leaf 4))) (.leaf 1)))⟩,
  ⟨37, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 39, 4995, 12987, 36075, 108225]⟩,
    ⟨[2, 3, 2, 1], [3, 75, 1125, 108225, 281385, 781625, 2344875]⟩,
    ⟨[6, 1, 2, 1], [5, 39, 405, 2535, 68445, 350649, 844155, 2532465, 7597395]⟩,
    ⟨[5, 1, 2, 2], [9, 15, 243, 5265, 31265, 844155, 4324671, 10411245, 31233735, 93701205]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1)))⟩,
  ⟨41, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 45, 5535, 14391, 39975, 119925]⟩,
    ⟨[2, 4, 2, 1], [13, 1025, 5625, 599625, 1559025, 4330625, 12991875]⟩,
    ⟨[2, 3, 3, 1], [3, 25, 75, 1845, 15375, 1559025, 4053465, 11259625, 33778875]⟩,
    ⟨[2, 3, 2, 2], [3, 25, 75, 8405, 46125, 4916925, 12784005, 35511125, 106533375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨43, [
    ⟨[3, 2, 1, 1], [65, 5805, 15093, 41925, 125775]⟩,
    ⟨[2, 5, 2, 1], [3, 15, 45, 1125, 5625, 28125, 3144375, 8175375, 22709375, 68128125]⟩,
    ⟨[2, 4, 3, 1], [1, 5, 25, 507, 9675, 80625, 8175375, 21255975, 59044375, 177133125]⟩,
    ⟨[2, 4, 2, 2], [1, 5, 25, 507, 9675, 48375, 241875, 27041625, 70308225, 195300625, 585901875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 4)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_0_checked : group3_5_13_0.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_1 : List PrimeBucket := [
  ⟨47, [
    ⟨[3, 2, 1, 1], [1, 5, 65, 6345, 16497, 45825, 137475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨53, [
    ⟨[3, 2, 1, 1], [5, 75, 7155, 18603, 51675, 155025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨59, [
    ⟨[3, 2, 1, 1], [1, 13, 75, 7965, 20709, 57525, 172575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨61, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 75, 8235, 21411, 59475, 178425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨67, [
    ⟨[3, 2, 1, 1], [1, 25, 75, 9045, 23517, 65325, 195975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨71, [
    ⟨[3, 2, 1, 1], [5, 27, 75, 9585, 24921, 69225, 207675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨73, [
    ⟨[3, 2, 1, 1], [3, 5, 27, 75, 9855, 25623, 71175, 213525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨79, [
    ⟨[3, 2, 1, 1], [1, 39, 79, 10665, 27729, 77025, 231075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_1_checked : group3_5_13_1.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_2 : List PrimeBucket := [
  ⟨83, [
    ⟨[3, 2, 1, 1], [3, 5, 117, 11205, 29133, 80925, 242775]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨89, [
    ⟨[3, 2, 1, 1], [1, 3, 13, 117, 12015, 31239, 86775, 260325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨97, [
    ⟨[4, 2, 1, 1], [5, 27, 405, 39285, 102141, 283725, 851175]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 675, 65475, 170235, 472875, 1418625]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 117, 1755, 170235, 442611, 1229475, 3688425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨101, [
    ⟨[4, 2, 1, 1], [5, 45, 405, 40905, 106353, 295425, 886275]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 675, 68175, 177255, 492375, 1477125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 195, 1755, 177255, 460863, 1280175, 3840525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨103, [
    ⟨[4, 2, 1, 1], [1, 13, 45, 405, 41715, 108459, 301275, 903825]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 675, 69525, 180765, 502125, 1506375]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 225, 1755, 180765, 469989, 1305525, 3916575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨107, [
    ⟨[4, 2, 1, 1], [3, 9, 65, 405, 43335, 112671, 312975, 938925]⟩,
    ⟨[3, 3, 1, 1], [3, 125, 675, 72225, 187785, 521625, 1564875]⟩,
    ⟨[3, 2, 2, 1], [107, 225, 1755, 187785, 488241, 1356225, 4068675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨109, [
    ⟨[4, 2, 1, 1], [5, 81, 405, 44145, 114777, 318825, 956475]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 135, 675, 73575, 191295, 531375, 1594125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 351, 1755, 191295, 497367, 1381575, 4144725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨113, [
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 405, 45765, 118989, 330525, 991575]⟩,
    ⟨[3, 3, 1, 1], [13, 25, 135, 675, 76275, 198315, 550875, 1652625]⟩,
    ⟨[3, 2, 2, 1], [3, 5, 15, 75, 351, 1755, 198315, 515619, 1432275, 4296825]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_2_checked : group3_5_13_2.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_3 : List PrimeBucket := [
  ⟨127, [
    ⟨[4, 2, 1, 1], [5, 27, 135, 405, 51435, 133731, 371475, 1114425]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 225, 675, 85725, 222885, 619125, 1857375]⟩,
    ⟨[3, 2, 2, 1], [65, 507, 1905, 222885, 579501, 1609725, 4829175]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨131, [
    ⟨[4, 2, 1, 1], [5, 585, 53055, 137943, 383175, 1149525]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 975, 88425, 229905, 638625, 1915875]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 2535, 229905, 597753, 1660425, 4981275]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨137, [
    ⟨[4, 2, 1, 1], [5, 27, 585, 55485, 144261, 400725, 1202175]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 975, 92475, 240435, 667875, 2003625]⟩,
    ⟨[3, 2, 2, 1], [137, 2535, 240435, 625131, 1736475, 5209425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨139, [
    ⟨[4, 2, 1, 1], [1, 13, 27, 585, 56295, 146367, 406575, 1219725]⟩,
    ⟨[3, 3, 1, 1], [3, 65, 975, 93825, 243945, 677625, 2032875]⟩,
    ⟨[3, 2, 2, 1], [1, 9, 27, 139, 2535, 243945, 634257, 1761825, 5285475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨149, [
    ⟨[4, 2, 1, 1], [5, 81, 585, 60345, 156897, 435825, 1307475]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 135, 975, 100575, 261495, 726375, 2179125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 351, 2535, 261495, 679887, 1888575, 5665725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨151, [
    ⟨[4, 2, 1, 1], [5, 675, 61155, 159003, 441675, 1325025]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 1125, 101925, 265005, 736125, 2208375]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 2925, 265005, 689013, 1913925, 5741775]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨157, [
    ⟨[4, 2, 1, 1], [5, 27, 675, 63585, 165321, 459225, 1377675]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 45, 1125, 105975, 275535, 765375, 2296125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 117, 2925, 275535, 716391, 1989975, 5969925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨163, [
    ⟨[4, 2, 1, 1], [1, 13, 45, 675, 66015, 171639, 476775, 1430325]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 1125, 110025, 286065, 794625, 2383875]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 225, 2925, 286065, 743769, 2066025, 6198075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_3_checked : group3_5_13_3.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_4 : List PrimeBucket := [
  ⟨167, [
    ⟨[4, 2, 1, 1], [3, 9, 65, 675, 67635, 175851, 488475, 1465425]⟩,
    ⟨[3, 3, 1, 1], [3, 125, 1125, 112725, 293085, 814125, 2442375]⟩,
    ⟨[3, 2, 2, 1], [5, 27, 75, 225, 2925, 293085, 762021, 2116725, 6350175]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨173, [
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 675, 70065, 182169, 506025, 1518075]⟩,
    ⟨[3, 3, 1, 1], [173, 1125, 116775, 303615, 843375, 2530125]⟩,
    ⟨[3, 2, 2, 1], [3, 5, 15, 75, 351, 2925, 303615, 789399, 2192775, 6578325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨179, [
    ⟨[4, 2, 1, 1], [1, 13, 117, 675, 72495, 188487, 523575, 1570725]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 195, 1125, 120825, 314145, 872625, 2617875]⟩,
    ⟨[3, 2, 2, 1], [1, 3, 25, 537, 2925, 314145, 816777, 2268825, 6806475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨181, [
    ⟨[4, 2, 1, 1], [5, 135, 675, 73305, 190593, 529425, 1588275]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 225, 1125, 122175, 317655, 882375, 2647125]⟩,
    ⟨[3, 2, 2, 1], [5, 15, 585, 2925, 317655, 825903, 2294175, 6882525]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨191, [
    ⟨[4, 2, 1, 1], [5, 45, 135, 675, 77355, 201123, 558675, 1676025]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 225, 1125, 128925, 335205, 931125, 2793375]⟩,
    ⟨[3, 2, 3, 1], [1, 3, 13, 45, 225, 5157, 42975, 4357665, 11329929, 31472025, 94416075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨193, [
    ⟨[4, 2, 1, 1], [1, 193, 675, 78165, 203229, 564525, 1693575]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 15, 75, 225, 1125, 130275, 338715, 940875, 2822625]⟩,
    ⟨[3, 2, 3, 1], [65, 225, 5211, 43425, 4403295, 11448567, 31801575, 95404725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨197, [
    ⟨[4, 2, 1, 1], [15, 197, 675, 79785, 207441, 576225, 1728675]⟩,
    ⟨[3, 3, 1, 1], [1, 27, 325, 1125, 132975, 345735, 960375, 2881125]⟩,
    ⟨[3, 2, 3, 1], [1, 5, 65, 225, 5319, 44325, 4494555, 11685843, 32460675, 97382025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨199, [
    ⟨[4, 2, 1, 1], [9, 13, 199, 675, 80595, 209547, 582075, 1746225]⟩,
    ⟨[3, 3, 1, 1], [1, 3, 13, 351, 1125, 134325, 349245, 970125, 2910375]⟩,
    ⟨[3, 2, 3, 1], [9, 65, 225, 5373, 44775, 4540185, 11804481, 32790225, 98370675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_4_checked : group3_5_13_4.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_5 : List PrimeBucket := [
  ⟨211, [
    ⟨[4, 2, 1, 1], [5, 45, 225, 675, 85455, 222183, 617175, 1851525]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 75, 375, 1125, 142425, 370305, 1028625, 3085875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨223, [
    ⟨[4, 2, 1, 1], [1, 3, 25, 975, 90315, 234819, 652275, 1956825]⟩,
    ⟨[3, 3, 1, 1], [3, 45, 1625, 150525, 391365, 1087125, 3261375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨227, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 39, 975, 91935, 239031, 663975, 1991925]⟩,
    ⟨[3, 4, 1, 1], [13, 375, 8125, 766125, 1991925, 5533125, 16599375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨229, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 39, 975, 92745, 241137, 669825, 2009475]⟩,
    ⟨[3, 4, 1, 1], [13, 75, 375, 8125, 772875, 2009475, 5581875, 16745625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨233, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [9, 65, 975, 94365, 245349, 681525, 2044575]⟩,
    ⟨[3, 4, 1, 1], [1, 27, 585, 8125, 786375, 2044575, 5679375, 17038125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨239, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 1053, 96795, 251667, 699075, 2097225]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 8775, 806625, 2097225, 5825625, 17476875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨241, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 1053, 97605, 253773, 704925, 2114775]⟩,
    ⟨[3, 4, 1, 1], [9, 13, 241, 8775, 813375, 2114775, 5874375, 17623125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨251, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 9, 65, 1053, 101655, 264303, 734175, 2202525]⟩,
    ⟨[3, 4, 1, 1], [13, 625, 8775, 847125, 2202525, 6118125, 18354375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_5_checked : group3_5_13_5.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_6 : List PrimeBucket := [
  ⟨257, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 1053, 104085, 270621, 751725, 2255175]⟩,
    ⟨[3, 4, 1, 1], [1, 3, 13, 75, 771, 8775, 867375, 2255175, 6264375, 18793125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨263, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 117, 1053, 106515, 276939, 769275, 2307825]⟩,
    ⟨[3, 4, 1, 1], [13, 25, 75, 975, 8775, 887625, 2307825, 6410625, 19231875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨269, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 135, 1053, 108945, 283257, 786825, 2360475]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 1125, 8775, 907875, 2360475, 6556875, 19670625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨271, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 135, 1053, 109755, 285363, 792675, 2378025]⟩,
    ⟨[3, 4, 1, 1], [1, 5, 27, 1355, 8775, 914625, 2378025, 6605625, 19816875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨277, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 45, 135, 1053, 112185, 291681, 810225, 2430675]⟩,
    ⟨[3, 4, 1, 1], [3, 225, 1385, 8775, 934875, 2430675, 6751875, 20255625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨281, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 195, 1053, 113805, 295893, 821925, 2465775]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 1755, 8775, 948375, 2465775, 6849375, 20548125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨283, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 25, 195, 1053, 114615, 297999, 827775, 2483325]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 75, 1755, 8775, 955125, 2483325, 6898125, 20694375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨293, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 27, 225, 1053, 118665, 308529, 857025, 2571075]⟩,
    ⟨[3, 4, 1, 1], [13, 325, 1875, 8775, 988875, 2571075, 7141875, 21425625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_6_checked : group3_5_13_6.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_7 : List PrimeBucket := [
  ⟨307, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 325, 1053, 124335, 323271, 897975, 2693925]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 135, 675, 1875, 8775, 1036125, 2693925, 7483125, 22449375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨311, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [9, 13, 325, 1053, 125955, 327483, 909675, 2729025]⟩,
    ⟨[3, 4, 1, 1], [1, 13, 75, 2799, 8775, 1049625, 2729025, 7580625, 22741875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨313, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 351, 1053, 126765, 329589, 915525, 2746575]⟩,
    ⟨[3, 4, 1, 1], [13, 25, 2925, 8775, 1056375, 2746575, 7629375, 22888125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 1))) (.leaf 2))))⟩,
  ⟨317, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 351, 1053, 128385, 333801, 927225, 2781675]⟩,
    ⟨[3, 5, 1, 1], [13, 25, 225, 675, 14625, 43875, 5349375, 13908375, 38634375, 115903125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨331, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 405, 1053, 134055, 348543, 968175, 2904525]⟩,
    ⟨[3, 5, 1, 1], [3, 125, 375, 16875, 44685, 5585625, 14522625, 40340625, 121021875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨337, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 13, 45, 405, 1053, 136485, 354861, 985725, 2957175]⟩,
    ⟨[3, 5, 1, 1], [3, 5, 135, 675, 16875, 45495, 5686875, 14785875, 41071875, 123215625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 3))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨347, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 15, 81, 405, 1053, 140535, 365391, 1014975, 3044925]⟩,
    ⟨[3, 6, 1, 1], [3, 5, 39, 1041, 5625, 84375, 234225, 29278125, 76123125, 211453125, 634359375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 3)))) (.leaf 1))) (.leaf 2))))⟩,
  ⟨349, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 27, 81, 405, 1053, 141345, 367497, 1020825, 3062475]⟩,
    ⟨[3, 7, 1, 1], [3, 5, 45, 135, 375, 1875, 5625, 28125, 421875, 1177875, 147234375, 382809375, 1063359375, 3190078125]⟩,
    ⟨[3, 6, 1, 2], [13, 25, 225, 140625, 421875, 1963125, 29446875, 82215675, 10276959375, 26720094375, 74222484375, 222667453125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.split 1 6 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3))))) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_7_checked : group3_5_13_7.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13_8 : List PrimeBucket := [
  ⟨353, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 117, 405, 1059, 142965, 371709, 1032525, 3097575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨359, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 13, 117, 405, 1077, 145395, 378027, 1050075, 3150225]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨367, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 25, 117, 405, 1101, 148635, 386451, 1073475, 3220425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨373, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [5, 15, 135, 405, 1119, 151065, 392769, 1091025, 3273075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨379, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [1, 3, 25, 135, 405, 1137, 153495, 399087, 1108575, 3325725]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩,
  ⟨383, [
    ⟨[3, 3, 2, 0], [3, 5, 15, 75, 8775, 22815, 63375, 190125]⟩,
    ⟨[4, 2, 1, 1], [3, 5, 27, 135, 405, 1149, 155115, 403299, 1120275, 3360825]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 2))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_8_checked : group3_5_13_8.all (checkBucket [3, 5, 13]) = true := by
  decide +kernel

private def group3_5_13 : List PrimeBucket := group3_5_13_0 ++ group3_5_13_1 ++ group3_5_13_2 ++ group3_5_13_3 ++ group3_5_13_4 ++ group3_5_13_5 ++ group3_5_13_6 ++ group3_5_13_7 ++ group3_5_13_8

private theorem group3_5_13_checked : group3_5_13.all (checkBucket [3, 5, 13]) = true := by
  simp [group3_5_13, List.all_append, group3_5_13_0_checked, group3_5_13_1_checked, group3_5_13_2_checked, group3_5_13_3_checked, group3_5_13_4_checked, group3_5_13_5_checked, group3_5_13_6_checked, group3_5_13_7_checked, group3_5_13_8_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_13_covered : CoversLastPrimes 13 387 group3_5_13 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_17 :
    checkRanges (checkPrefixLeaf [3, 5, 17] 255) (initialRanges [3, 5, 17])
      (.leaf 0) = true := by decide +kernel

private def group3_5_17_0 : List PrimeBucket := [
  ⟨19, [
    ⟨[3, 2, 1, 1], [3, 27, 95, 513, 11475, 24225, 72675]⟩,
    ⟨[2, 3, 1, 1], [9, 85, 969, 19125, 40375, 121125]⟩,
    ⟨[2, 2, 2, 1], [1, 5, 225, 475, 2907, 65025, 137275, 411825]⟩,
    ⟨[2, 2, 1, 2], [17, 25, 171, 3825, 72675, 153425, 460275]⟩,
    ⟨[5, 1, 1, 1], [3, 5, 171, 969, 20655, 43605, 130815]⟩,
    ⟨[4, 1, 2, 1], [1, 15, 27, 969, 5491, 117045, 247095, 741285]⟩,
    ⟨[4, 1, 1, 2], [3, 19, 361, 6885, 130815, 276165, 828495]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 7)) (.leaf 6)) (.leaf 5))) (.leaf 1)))⟩,
  ⟨23, [
    ⟨[3, 2, 1, 1], [3, 5, 75, 3105, 11475, 29325, 87975]⟩,
    ⟨[2, 4, 2, 1], [3, 25, 1035, 10625, 439875, 1625625, 4154375, 12463125]⟩,
    ⟨[2, 3, 2, 2], [3, 9, 115, 4761, 48875, 2023425, 7477875, 19110125, 57330375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [15, 725, 4437, 13311, 36975, 110925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[3, 2, 1, 1], [1, 15, 775, 4743, 14229, 39525, 118575]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨37, [
    ⟨[4, 2, 1, 1], [5, 51, 2775, 16983, 50949, 141525, 424575]⟩,
    ⟨[3, 3, 1, 1], [3, 5, 85, 4625, 28305, 84915, 235875, 707625]⟩,
    ⟨[3, 2, 2, 1], [1, 25, 289, 15725, 96237, 288711, 801975, 2405925]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨41, [
    ⟨[4, 2, 1, 1], [17, 45, 3075, 18819, 56457, 156825, 470475]⟩,
    ⟨[3, 3, 1, 1], [1, 17, 85, 5125, 31365, 94095, 261375, 784125]⟩,
    ⟨[3, 2, 2, 2], [9, 1275, 13005, 714425, 4372281, 13116843, 36435675, 109307025]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨43, [
    ⟨[4, 2, 1, 1], [5, 9, 51, 3225, 19737, 59211, 164475, 493425]⟩,
    ⟨[3, 3, 1, 1], [1, 5, 17, 85, 5375, 32895, 98685, 274125, 822375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 2)) (.leaf 1))))⟩,
  ⟨47, [
    ⟨[4, 2, 1, 1], [3, 17, 51, 3525, 21573, 64719, 179775, 539325]⟩,
    ⟨[3, 4, 1, 1], [1, 3, 125, 459, 29375, 179775, 539325, 1498125, 4494375]⟩,
    ⟨[3, 3, 2, 1], [9, 85, 459, 1445, 99875, 611235, 1833705, 5093625, 15280875]⟩,
    ⟨[3, 3, 1, 2], [1, 17, 235, 1275, 3995, 276125, 1689885, 5069655, 14082375, 42247125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_0_checked : group3_5_17_0.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_1 : List PrimeBucket := [
  ⟨53, [
    ⟨[5, 2, 1, 1], [5, 9, 225, 11925, 72981, 218943, 608175, 1824525]⟩,
    ⟨[4, 3, 1, 1], [1, 5, 17, 375, 19875, 121635, 364905, 1013625, 3040875]⟩,
    ⟨[4, 2, 2, 1], [27, 1325, 67575, 413559, 1240677, 3446325, 10338975]⟩,
    ⟨[3, 3, 2, 1], [3, 125, 2125, 112625, 689265, 2067795, 5743875, 17231625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 4))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨59, [
    ⟨[5, 2, 1, 1], [1, 5, 17, 243, 13275, 81243, 243729, 677025, 2031075]⟩,
    ⟨[4, 3, 1, 1], [1, 17, 425, 22125, 135405, 406215, 1128375, 3385125]⟩,
    ⟨[4, 2, 2, 1], [3, 27, 1475, 75225, 460377, 1381131, 3836475, 11509425]⟩,
    ⟨[3, 5, 2, 1], [3, 295, 5015, 57375, 3134375, 19182375, 57547125, 159853125, 479559375]⟩,
    ⟨[3, 4, 3, 1], [1, 3, 59, 675, 13275, 199125, 10656875, 65220075, 195660225, 543500625, 1630501875]⟩,
    ⟨[3, 4, 2, 2], [3, 27, 3481, 59177, 677025, 36985625, 226352025, 679056075, 1886266875, 5658800625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 6)) (.leaf 4))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨61, [
    ⟨[4, 3, 1, 1], [1, 5, 27, 425, 22875, 139995, 419985, 1166625, 3499875]⟩,
    ⟨[6, 2, 1, 1], [3, 5, 51, 765, 41175, 251991, 755973, 2099925, 6299775]⟩,
    ⟨[5, 2, 2, 1], [17, 75, 4575, 233325, 1427949, 4283847, 11899575, 35698725]⟩,
    ⟨[4, 2, 3, 1], [9, 51, 459, 25925, 1322175, 8091711, 24275133, 67430925, 202292775]⟩,
    ⟨[4, 2, 2, 2], [1, 3, 27, 183, 1647, 93025, 4744275, 29034963, 87104889, 241958025, 725874075]⟩,
    ⟨[3, 5, 3, 2], [3, 11475, 221085, 4186125, 62791875, 3360528125, 20566432125, 61699296375, 171386934375, 514160803125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 6))))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 4)) (.leaf 5))) (.split 2 1 (.split 0 5 (.leaf 0) (.leaf 2)) (.leaf 3))) (.leaf 1)))))⟩,
  ⟨67, [
    ⟨[4, 3, 1, 1], [3, 5, 375, 6885, 172125, 461295, 1281375, 3844125]⟩,
    ⟨[5, 2, 2, 1], [1, 9, 67, 3825, 70227, 1755675, 4705209, 13070025, 39210075]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨71, [
    ⟨[4, 3, 1, 1], [1, 85, 1917, 15975, 172125, 488835, 1357875, 4073625]⟩,
    ⟨[5, 2, 2, 1], [1, 25, 2295, 18105, 162945, 1755675, 4986117, 13850325, 41550975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨73, [
    ⟨[4, 3, 1, 1], [3, 5, 375, 3825, 19125, 172125, 502605, 1396125, 4188375]⟩,
    ⟨[5, 2, 2, 1], [1, 3, 73, 3825, 39015, 195075, 1755675, 5126571, 14240475, 42721425]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨79, [
    ⟨[5, 3, 1, 1], [1, 5, 395, 1377, 88875, 543915, 1631745, 4532625, 13597875]⟩,
    ⟨[4, 4, 1, 1], [1, 15, 27, 625, 2295, 148125, 906525, 2719575, 7554375, 22663125]⟩,
    ⟨[4, 3, 2, 1], [45, 153, 9875, 503625, 3082185, 9246555, 25684875, 77054625]⟩,
    ⟨[7, 2, 2, 1], [3, 17, 27, 153, 867, 53325, 2719575, 16643799, 49931397, 138698325, 416094975]⟩,
    ⟨[6, 2, 3, 1], [9, 25, 85, 5925, 302175, 15410925, 94314861, 282944583, 785957175, 2357871525]⟩,
    ⟨[6, 2, 2, 2], [1, 51, 289, 4335, 23409, 1404225, 71615475, 438286707, 1314860121, 3652389225, 10957167675]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 4))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩,
  ⟨83, [
    ⟨[5, 3, 1, 1], [5, 27, 425, 1411, 93375, 571455, 1714365, 4762125, 14286375]⟩,
    ⟨[4, 4, 1, 1], [3, 5, 45, 765, 2295, 155625, 952425, 2857275, 7936875, 23810625]⟩,
    ⟨[4, 3, 2, 1], [1, 3, 51, 153, 10375, 529125, 3238245, 9714735, 26985375, 80956125]⟩,
    ⟨[7, 2, 3, 2], [1, 3, 9, 45, 153, 6225, 24565, 1550025, 79051275, 4031615025, 24673483953, 74020451859, 205612366275, 616837098825]⟩,
    ⟨[9, 2, 3, 1], [5, 9, 747, 2601, 168075, 8571825, 437163075, 2675438019, 8026314057, 22295316825, 66885950475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 2 2 (.leaf 0) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 5)) (.leaf 4)))))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_1_checked : group3_5_17_1.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_2 : List PrimeBucket := [
  ⟨89, [
    ⟨[5, 3, 1, 1], [1, 3, 27, 459, 1513, 100125, 612765, 1838295, 5106375, 15319125]⟩,
    ⟨[4, 3, 2, 1], [1, 3, 15, 51, 153, 11125, 567375, 3472335, 10417005, 28936125, 86808375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨97, [
    ⟨[4, 3, 2, 1], [1, 17, 225, 12125, 618375, 3784455, 11353365, 31537125, 94611375]⟩,
    ⟨[6, 3, 1, 1], [3, 17, 153, 6375, 327375, 2003535, 6010605, 16696125, 50088375]⟩,
    ⟨[5, 4, 1, 1], [1, 5, 27, 255, 10625, 545625, 3339225, 10017675, 27826875, 83480625]⟩,
    ⟨[5, 3, 1, 2], [1, 3, 17, 125, 485, 4947, 206125, 10585125, 64780965, 194342895, 539841375, 1619524125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨101, [
    ⟨[4, 3, 2, 1], [1, 27, 225, 12625, 643875, 3940515, 11821545, 32837625, 98512875]⟩,
    ⟨[6, 3, 1, 1], [1, 17, 425, 6375, 340875, 2086155, 6258465, 17384625, 52153875]⟩,
    ⟨[5, 4, 1, 1], [3, 9, 51, 675, 10625, 568125, 3476925, 10430775, 28974375, 86923125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨103, [
    ⟨[6, 3, 1, 1], [17, 51, 6885, 347625, 2127465, 6382395, 17728875, 53186625]⟩,
    ⟨[5, 4, 1, 1], [1, 9, 103, 11475, 579375, 3545775, 10637325, 29548125, 88644375]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 375, 39015, 1969875, 12055635, 36166905, 100463625, 301390875]⟩,
    ⟨[4, 4, 2, 1], [1, 3, 9, 625, 65025, 3283125, 20092725, 60278175, 167439375, 502318125]⟩,
    ⟨[4, 3, 3, 1], [1, 15, 27, 2125, 221085, 11162625, 68315265, 204945795, 569293875, 1707881625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 4))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1)) (.leaf 3)))))))⟩,
  ⟨107, [
    ⟨[5, 4, 1, 1], [1, 27, 535, 11475, 601875, 3683475, 11050425, 30695625, 92086875]⟩,
    ⟨[5, 3, 2, 1], [1, 3, 9, 25, 765, 40125, 2046375, 12523815, 37571445, 104365125, 313095375]⟩,
    ⟨[4, 4, 2, 1], [3, 9, 51, 1275, 66875, 3410625, 20873025, 62619075, 173941875, 521825625]⟩,
    ⟨[7, 3, 1, 1], [5, 45, 963, 20655, 1083375, 6630255, 19890765, 55252125, 165756375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 3))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.leaf 4)) (.leaf 1))) (.leaf 2)))))))⟩,
  ⟨109, [
    ⟨[5, 4, 1, 1], [1, 5, 17, 765, 11475, 613125, 3752325, 11256975, 31269375, 93808125]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 45, 765, 40875, 2084625, 12757905, 38273715, 106315875, 318947625]⟩,
    ⟨[4, 4, 2, 1], [3, 85, 1275, 68125, 3474375, 21263175, 63789525, 177193125, 531579375]⟩,
    ⟨[8, 3, 1, 1], [1, 3, 9, 109, 4131, 61965, 3310875, 20262555, 60787665, 168854625, 506563875]⟩,
    ⟨[7, 3, 1, 2], [1, 3, 25, 255, 4131, 150093, 2251395, 120295125, 736206165, 2208618495, 6135051375, 18405154125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 3))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4))) (.leaf 1))) (.leaf 2)))))))⟩,
  ⟨113, [
    ⟨[5, 3, 2, 1], [3, 5, 75, 765, 42375, 2161125, 13226085, 39678255, 110217375, 330652125]⟩,
    ⟨[4, 4, 2, 1], [9, 27, 1377, 70625, 3601875, 22043475, 66130425, 183695625, 551086875]⟩,
    ⟨[6, 4, 1, 1], [17, 51, 3645, 34425, 1906875, 11670075, 35010225, 97250625, 291751875]⟩,
    ⟨[5, 6, 1, 1], [1, 3, 15, 85, 459, 30375, 286875, 15890625, 97250625, 291751875, 810421875, 2431265625]⟩,
    ⟨[5, 5, 1, 2], [1, 5, 17, 1215, 11475, 686475, 6483375, 359128125, 2197864125, 6593592375, 18315534375, 54946603125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 2))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)))) (.split 1 3 (.leaf 0) (.leaf 3))) (.leaf 1)))))))⟩,
  ⟨127, [
    ⟨[5, 3, 2, 1], [1, 85, 867, 47625, 2428875, 14864715, 44594145, 123872625, 371617875]⟩,
    ⟨[8, 4, 1, 1], [5, 45, 153, 1377, 12393, 61965, 309825, 19288125, 118043325, 354129975, 983694375, 2951083125]⟩,
    ⟨[7, 5, 1, 1], [3, 5, 75, 255, 2295, 12393, 103275, 524637, 32146875, 196738875, 590216625, 1639490625, 4918471875]⟩,
    ⟨[7, 4, 1, 2], [5, 765, 4131, 61965, 524637, 2623185, 13115925, 816530625, 4997167425, 14991502275, 41643061875, 124929185625]⟩,
    ⟨[6, 5, 1, 2], [3, 5, 1275, 6885, 103275, 524637, 4371975, 22209633, 1360884375, 8328612375, 24985837125, 69405103125, 208215309375]⟩,
    ⟨[6, 7, 1, 1], [3, 5, 1275, 6885, 103275, 874395, 4371975, 267890625, 1639490625, 4918471875, 13662421875, 40987265625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 5)) (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))))) (.leaf 1)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_2_checked : group3_5_17_2.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_3 : List PrimeBucket := [
  ⟨131, [
    ⟨[5, 3, 2, 1], [1, 3, 27, 85, 867, 49125, 2505375, 15332895, 45998685, 127774125, 383322375]⟩,
    ⟨[7, 5, 1, 1], [17, 51, 459, 18225, 103275, 541161, 33159375, 202935375, 608806125, 1691128125, 5073384375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))))) (.leaf 1)))))))⟩,
  ⟨137, [
    ⟨[5, 3, 2, 1], [3, 5, 153, 867, 51375, 2620125, 16035165, 48105495, 133626375, 400879125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨139, [
    ⟨[5, 3, 2, 1], [1, 5, 17, 153, 867, 52125, 2658375, 16269255, 48807765, 135577125, 406731375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨149, [
    ⟨[6, 3, 2, 1], [1, 5, 17, 729, 2601, 167625, 8548875, 52319115, 156957345, 435992625, 1307977875]⟩,
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 1215, 4335, 279375, 14248125, 87198525, 261595575, 726654375, 2179963125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨151, [
    ⟨[6, 3, 2, 1], [1, 5, 17, 1125, 57375, 8778375, 53021385, 159064155, 441844875, 1325534625]⟩,
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 1875, 95625, 14630625, 88368975, 265106925, 736408125, 2209224375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨157, [
    ⟨[6, 3, 2, 1], [1, 157, 3375, 176625, 9007875, 55128195, 165384585, 459401625, 1378204875]⟩,
    ⟨[5, 4, 2, 1], [3, 5, 255, 5625, 294375, 15013125, 91880325, 275640975, 765669375, 2297008125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨163, [
    ⟨[5, 4, 2, 1], [1, 3, 9, 25, 6075, 305625, 15586875, 95391675, 286175025, 794930625, 2384791875]⟩,
    ⟨[7, 3, 2, 1], [17, 51, 10935, 550125, 28056375, 171705015, 515115045, 1430875125, 4292625375]⟩,
    ⟨[6, 3, 3, 1], [3, 5, 375, 61965, 3117375, 158986125, 972995085, 2918985255, 8108292375, 24324877125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))))⟩,
  ⟨167, [
    ⟨[5, 4, 2, 1], [1, 3, 17, 167, 6075, 313125, 15969375, 97732575, 293197725, 814438125, 2443314375]⟩,
    ⟨[7, 3, 2, 1], [1, 3, 45, 289, 10935, 563625, 28744875, 175918635, 527755905, 1465988625, 4397965875]⟩,
    ⟨[6, 3, 3, 2], [1, 3, 17, 167, 6075, 202905, 10458375, 533377125, 27202233375, 166477668255, 499433004765, 1387313902125, 4161941706375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_3_checked : group3_5_17_3.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_4 : List PrimeBucket := [
  ⟨173, [
    ⟨[6, 4, 2, 1], [1, 3, 45, 289, 16875, 975375, 49629375, 303731775, 911195325, 2531098125, 7593294375]⟩,
    ⟨[5, 5, 2, 1], [17, 27, 519, 28125, 1625625, 82715625, 506219625, 1518658875, 4218496875, 12655490625]⟩,
    ⟨[5, 4, 3, 1], [1, 3, 9, 25, 1875, 95625, 5527125, 281233125, 1721146725, 5163440175, 14342889375, 43028668125]⟩,
    ⟨[7, 3, 3, 1], [17, 51, 3375, 172125, 9948825, 506219625, 3098064105, 9294192315, 25817200875, 77451602625]⟩,
    ⟨[9, 3, 2, 1], [1, 5, 17, 243, 1557, 91125, 5267025, 267998625, 1640151585, 4920454755, 13667929875, 41003789625]⟩,
    ⟨[8, 3, 2, 2], [1, 5, 17, 243, 1557, 91125, 5267025, 303731775, 15454587375, 94582074735, 283746224205, 788183956125, 2364551868375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 4)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 4)))) (.leaf 1)))))))))⟩,
  ⟨179, [
    ⟨[6, 4, 2, 1], [1, 5, 27, 85, 895, 19125, 1006875, 51350625, 314265825, 942797475, 2618881875, 7856645625]⟩,
    ⟨[5, 5, 2, 1], [1, 25, 51, 1611, 31875, 1678125, 85584375, 523776375, 1571329125, 4364803125, 13094409375]⟩,
    ⟨[9, 3, 3, 1], [3, 17, 153, 6075, 1842375, 92431125, 4713987375, 28849602735, 86548808205, 240413356125, 721240068375]⟩,
    ⟨[8, 3, 4, 1], [3, 5, 75, 895, 34425, 10440125, 523776375, 26712595125, 163481082165, 490443246495, 1362342351375, 4087027054125]⟩,
    ⟨[8, 3, 3, 2], [9, 153, 4131, 368475, 109928375, 5515057125, 281267913375, 1721359629855, 5164078889565, 14344663582125, 43033990746375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 2))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 4)) (.leaf 5)) (.leaf 3))))) (.leaf 1)))))))))⟩,
  ⟨181, [
    ⟨[6, 4, 2, 1], [1, 5, 17, 1215, 19125, 1018125, 51924375, 317777175, 953331525, 2648143125, 7944429375]⟩,
    ⟨[5, 6, 2, 1], [3, 5, 27, 153, 10125, 159375, 8484375, 432703125, 2648143125, 7944429375, 22067859375, 66203578125]⟩,
    ⟨[5, 5, 3, 1], [1, 3, 9, 675, 10625, 565625, 28846875, 1471190625, 9003686625, 27011059875, 75030721875, 225092165625]⟩,
    ⟨[10, 3, 3, 2], [1, 25, 51, 2601, 663255, 13942125, 1000409625, 50750884125, 2588295090375, 15840365953095, 47521097859285, 132003049609125, 396009148827375]⟩,
    ⟨[9, 3, 4, 2], [9, 425, 14739, 3758445, 79005375, 5668987875, 287588343375, 14667005512125, 89762073734205, 269286221202615, 748017281118375, 2244051843355125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 1 5 (.leaf 0) (.leaf 2)) (.leaf 3)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 9 (.split 2 3 (.leaf 0) (.leaf 5)) (.leaf 4))))))) (.leaf 1)))))))))⟩,
  ⟨191, [
    ⟨[6, 4, 2, 1], [17, 51, 765, 20655, 1074375, 54793125, 335333925, 1006001775, 2794449375, 8383348125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨193, [
    ⟨[6, 4, 2, 1], [1, 3, 9, 25, 21675, 1085625, 55366875, 338845275, 1016535825, 2823710625, 8471131875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨197, [
    ⟨[6, 4, 2, 1], [1, 3, 25, 459, 21675, 1108125, 56514375, 345867975, 1037603925, 2882233125, 8646699375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨199, [
    ⟨[6, 4, 2, 1], [1, 3, 9, 25, 675, 21675, 1119375, 57088125, 349379325, 1048137975, 2911494375, 8734483125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨211, [
    ⟨[7, 4, 2, 1], [9, 25, 85, 867, 70227, 3560625, 181591875, 1111342275, 3334026825, 9261185625, 27783556875]⟩,
    ⟨[6, 5, 2, 1], [45, 153, 1445, 117045, 5934375, 302653125, 1852237125, 5556711375, 15435309375, 46305928125]⟩,
    ⟨[6, 4, 3, 1], [1, 3, 17, 289, 5275, 397953, 20176875, 1029020625, 6297606225, 18892818675, 52480051875, 157440155625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_4_checked : group3_5_17_4.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17_5 : List PrimeBucket := [
  ⟨223, [
    ⟨[7, 5, 2, 1], [3, 5, 27, 289, 1445, 23409, 351135, 18815625, 959596875, 5872732875, 17618198625, 48939440625, 146818321875]⟩,
    ⟨[7, 4, 3, 1], [1, 3, 9, 51, 459, 24565, 1254375, 63973125, 3262629375, 19967291775, 59901875325, 166394098125, 499182294375]⟩,
    ⟨[6, 5, 3, 1], [17, 27, 153, 2601, 39015, 2090625, 106621875, 5437715625, 33278819625, 99836458875, 277323496875, 831970490625]⟩,
    ⟨[9, 4, 2, 1], [5, 225, 6075, 39015, 632043, 33868125, 1727274375, 10570919175, 31712757525, 88090993125, 264272979375]⟩,
    ⟨[8, 4, 2, 2], [5, 9, 135, 459, 20655, 2926125, 47403225, 2517530625, 128394061875, 785771658675, 2357314976025, 6548097155625, 19644291466875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 3))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 2)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨227, [
    ⟨[7, 5, 2, 1], [3, 5, 45, 31875, 351135, 19153125, 976809375, 5978073375, 17934220125, 49817278125, 149451834375]⟩,
    ⟨[8, 4, 3, 1], [1, 27, 289, 2601, 73695, 3830625, 195361875, 9963455625, 60976348425, 182929045275, 508136236875, 1524408710625]⟩,
    ⟨[7, 4, 4, 1], [1, 3, 25, 681, 7803, 425625, 21706875, 1107050625, 56459581875, 345532641075, 1036597923225, 2879438675625, 8638316026875]⟩,
    ⟨[7, 4, 3, 2], [1, 5, 81, 2187, 7803, 210681, 5576255, 289850625, 14782381875, 753901475625, 4613877030825, 13841631092475, 38448975256875, 115346925770625]⟩,
    ⟨[6, 7, 3, 1], [1, 5, 27, 10625, 1053405, 53203125, 2713359375, 138381328125, 846893728125, 2540681184375, 7057447734375, 21172343203125]⟩,
    ⟨[6, 6, 4, 1], [1, 25, 85, 36125, 3581577, 180890625, 9225421875, 470496515625, 2879438675625, 8638316026875, 23995322296875, 71985966890625]⟩,
    ⟨[6, 6, 3, 2], [1, 3, 27, 1445, 482375, 47824587, 2415421875, 123186515625, 6282512296875, 38448975256875, 115346925770625, 320408127140625, 961224381421875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.split 2 3 (.leaf 0) (.leaf 6)) (.leaf 5)) (.leaf 7))))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 4))) (.split 2 2 (.leaf 0) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨229, [
    ⟨[7, 5, 2, 1], [1, 5, 17, 243, 35037, 351135, 19321875, 985415625, 6030743625, 18092230875, 50256196875, 150768590625]⟩,
    ⟨[8, 4, 3, 1], [5, 153, 3435, 73695, 3864375, 197083125, 10051239375, 61513584975, 184540754925, 512613208125, 1537839624375]⟩,
    ⟨[6, 7, 4, 2], [1, 25, 153, 2295, 24565, 1193859, 76765625, 4100905665, 208944609375, 10656175078125, 543464928984375, 3326005365384375, 9978016096153125, 27716711378203125, 83150134134609375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 6 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 3))))))) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 2))) (.leaf 1)))))))))))⟩,
  ⟨233, [
    ⟨[8, 5, 2, 1], [3, 5, 27, 1275, 7803, 117045, 1053405, 58978125, 3007884375, 18408252375, 55224757125, 153402103125, 460206309375]⟩,
    ⟨[7, 5, 3, 1], [1, 9, 425, 7803, 122825, 6553125, 334209375, 17044678125, 104313430125, 312940290375, 869278584375, 2607835753125]⟩,
    ⟨[7, 7, 2, 1], [3, 5, 125, 10935, 728125, 9090495, 491484375, 25065703125, 153402103125, 460206309375, 1278350859375, 3835052578125]⟩,
    ⟨[9, 4, 3, 1], [1, 3, 85, 14739, 221085, 11795625, 601576875, 30680420625, 187764174225, 563292522675, 1564701451875, 4694104355625]⟩,
    ⟨[7, 6, 2, 2], [1, 3, 17, 233, 867, 273375, 34171875, 423617067, 22903171875, 1168061765625, 7148538005625, 21445614016875, 59571150046875, 178713450140625]⟩,
    ⟨[8, 4, 3, 2], [1, 85, 1875, 14739, 397953, 17907885, 916126875, 46722470625, 2382846001875, 14583017531475, 43749052594425, 121525146095625, 364575438286875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 4)))) (.split 0 7 (.split 2 2 (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 3)) (.leaf 5))) (.leaf 2)) (.leaf 1))))))))))))⟩,
  ⟨239, [
    ⟨[7, 5, 3, 1], [3, 5, 255, 21675, 6834375, 342815625, 17483596875, 106999612875, 320998838625, 891663440625, 2674990321875]⟩,
    ⟨[9, 6, 2, 1], [3, 5, 27, 85, 20315, 1344375, 16784253, 907453125, 46280109375, 283234269375, 849702808125, 2360285578125, 7080856734375]⟩,
    ⟨[8, 7, 2, 1], [1, 3, 9, 25, 1215, 32805, 2240625, 27973755, 1512421875, 77133515625, 472057115625, 1416171346875, 3933809296875, 11801427890625]⟩,
    ⟨[8, 6, 2, 2], [1, 3, 25, 2295, 1625625, 107101875, 1337145489, 72293765625, 3686982046875, 22564330126875, 67692990380625, 188036084390625, 564108253171875]⟩,
    ⟨[10, 5, 2, 2], [5, 9, 51, 1875, 13005, 522693, 9480645, 326683125, 2265874155, 130128778125, 6636567684375, 40615794228375, 121847382685125, 338464951903125, 1015394855709375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 5)))) (.split 0 8 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.leaf 1)))))))))))))⟩,
  ⟨241, [
    ⟨[8, 5, 3, 1], [1, 3, 85, 2025, 14739, 221085, 20503125, 1037053125, 52889709375, 323685021375, 971055064125, 2697375178125, 8092125534375]⟩,
    ⟨[7, 6, 3, 1], [1, 3, 9, 135, 3375, 24565, 368475, 34171875, 1728421875, 88149515625, 539475035625, 1618425106875, 4495625296875, 13486875890625]⟩,
    ⟨[7, 5, 4, 1], [1, 3, 9, 25, 4335, 91125, 1252815, 116184375, 5876634375, 299708353125, 1834215121125, 5502645363375, 15285126009375, 45855378028125]⟩,
    ⟨[7, 5, 3, 2], [1, 5, 17, 153, 12393, 1193859, 17907885, 1647084375, 83309934375, 4248806653125, 26002696717125, 78008090151375, 216689139309375, 650067417928125]⟩,
    ⟨[10, 6, 2, 1], [9, 25, 289, 4335, 23409, 4100625, 50774121, 2745140625, 140002171875, 856813291875, 2570439875625, 7140110765625, 21420332296875]⟩,
    ⟨[9, 7, 2, 1], [1, 3, 75, 459, 7225, 39015, 6834375, 84623535, 4575234375, 233336953125, 1428022153125, 4284066459375, 11900184609375, 35700553828125]⟩,
    ⟨[9, 6, 2, 2], [9, 25, 153, 7225, 351135, 1896129, 329416875, 4078854387, 220526296875, 11246841140625, 68830667780625, 206492003341875, 573588898171875, 1720766694515625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 1 5 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.split 2 2 (.split 1 5 (.leaf 0) (.split 0 8 (.leaf 0) (.split 0 9 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 6)) (.leaf 7)) (.leaf 5)))) (.leaf 1)))))))))))))⟩,
  ⟨251, [
    ⟨[9, 6, 3, 1], [1, 27, 255, 1445, 185895, 6165815, 317671875, 16201265625, 826264546875, 5056739026875, 15170217080625, 42139491890625, 126418475671875]⟩,
    ⟨[8, 6, 3, 2], [1, 3, 135, 867, 44217, 1265625, 30829075, 499431015, 26578546875, 1355505890625, 69130800421875, 423080498581875, 1269241495745625, 3525670821515625, 10577012464546875]⟩,
    ⟨[8, 7, 4, 1], [1, 5, 125, 2601, 210681, 3316275, 176484375, 9000703125, 459035859375, 23410828828125, 143274272428125, 429822817284375, 1193952270234375, 3581856810703125]⟩,
    ⟨[11, 5, 3, 2], [3, 27, 425, 20655, 759375, 83987361, 2785715217, 143524153125, 7319731809375, 373306322278125, 2284634692342125, 6853904077026375, 19038622436184375, 57115867308553125]⟩,
    ⟨[10, 5, 4, 2], [1, 9, 51, 2187, 180625, 4303125, 314456565, 15947128125, 813303534375, 41478480253125, 2115402492909375, 12946263256605375, 38838789769816125, 107885527138378125, 323656581415134375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.split 0 10 (.leaf 0) (.leaf 4)) (.leaf 5))))) (.split 0 8 (.split 1 6 (.split 3 1 (.leaf 0) (.leaf 2)) (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 3)) (.leaf 2))) (.leaf 1)))))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_5_checked : group3_5_17_5.all (checkBucket [3, 5, 17]) = true := by
  decide +kernel

private def group3_5_17 : List PrimeBucket := group3_5_17_0 ++ group3_5_17_1 ++ group3_5_17_2 ++ group3_5_17_3 ++ group3_5_17_4 ++ group3_5_17_5

private theorem group3_5_17_checked : group3_5_17.all (checkBucket [3, 5, 17]) = true := by
  simp [group3_5_17, List.all_append, group3_5_17_0_checked, group3_5_17_1_checked, group3_5_17_2_checked, group3_5_17_3_checked, group3_5_17_4_checked, group3_5_17_5_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_17_covered : CoversLastPrimes 17 255 group3_5_17 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_19 :
    checkRanges (checkPrefixLeaf [3, 5, 19] 95) (initialRanges [3, 5, 19])
      (.leaf 0) = true := by decide +kernel

private def group3_5_19_0 : List PrimeBucket := [
  ⟨23, [
    ⟨[3, 2, 1, 1], [3, 5, 855, 15525, 32775, 98325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, [
    ⟨[3, 2, 1, 1], [3, 5, 225, 855, 19575, 41325, 123975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, [
    ⟨[4, 2, 1, 1], [3, 27, 513, 2945, 62775, 132525, 397575]⟩,
    ⟨[3, 3, 1, 1], [1, 5, 31, 475, 5301, 104625, 220875, 662625]⟩,
    ⟨[3, 2, 2, 1], [5, 75, 1083, 20925, 397575, 839325, 2517975]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))⟩,
  ⟨37, [
    ⟨[4, 2, 1, 1], [3, 9, 81, 555, 3515, 74925, 158175, 474525]⟩,
    ⟨[3, 4, 1, 1], [3, 5, 45, 225, 2775, 31635, 624375, 1318125, 3954375]⟩,
    ⟨[3, 3, 2, 1], [19, 37, 555, 6327, 124875, 2372625, 5008875, 15026625]⟩,
    ⟨[3, 3, 1, 2], [5, 9, 75, 1125, 21375, 234099, 4620375, 9754125, 29262375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3))) (.leaf 1))))⟩,
  ⟨41, [
    ⟨[5, 2, 1, 1], [1, 3, 19, 135, 855, 12825, 249075, 525825, 1577475]⟩,
    ⟨[4, 3, 1, 1], [5, 9, 135, 1539, 21375, 415125, 876375, 2629125]⟩,
    ⟨[4, 2, 2, 1], [3, 5, 45, 285, 4275, 83025, 1577475, 3330225, 9990675]⟩,
    ⟨[3, 4, 2, 1], [1, 3, 19, 225, 2565, 35625, 691875, 13145625, 27751875, 83255625]⟩,
    ⟨[3, 3, 2, 2], [1, 3, 9, 25, 225, 1425, 21375, 292125, 5673375, 107794125, 227565375, 682696125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4)))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨43, [
    ⟨[5, 2, 1, 1], [5, 9, 135, 1539, 12825, 261225, 551475, 1654425]⟩,
    ⟨[4, 3, 1, 1], [9, 95, 2025, 22059, 435375, 919125, 2757375]⟩,
    ⟨[4, 2, 2, 1], [5, 45, 513, 4275, 87075, 1654425, 3492675, 10478025]⟩,
    ⟨[3, 4, 2, 2], [3, 5, 57, 7353, 145125, 1580895, 31201875, 592835625, 1251541875, 3754625625]⟩,
    ⟨[3, 5, 3, 1], [125, 16245, 185193, 3628125, 68934375, 1309753125, 2765034375, 8295103125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 5))) (.leaf 4))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨47, [
    ⟨[4, 3, 1, 1], [5, 9, 27, 171, 2115, 24111, 475875, 1004625, 3013875]⟩,
    ⟨[5, 2, 2, 1], [1, 5, 15, 47, 285, 2115, 13395, 285525, 5424975, 11452725, 34358175]⟩,
    ⟨[7, 2, 1, 2], [1, 25, 285, 4617, 1038825, 5666085, 120777075, 254973825, 764921475]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3)))) (.leaf 2))) (.leaf 1)))))⟩,
  ⟨53, [
    ⟨[5, 3, 1, 1], [5, 171, 7695, 81567, 1609875, 3398625, 10195875]⟩,
    ⟨[4, 4, 1, 1], [3, 5, 285, 12825, 135945, 2683125, 5664375, 16993125]⟩,
    ⟨[4, 3, 2, 1], [1, 5, 53, 513, 29241, 536625, 10195875, 21524625, 64573875]⟩,
    ⟨[4, 3, 1, 2], [5, 75, 3021, 135945, 1441017, 28441125, 60042375, 180127125]⟩,
    ⟨[7, 2, 3, 1], [1, 19, 57, 855, 13851, 146205, 2897775, 55057725, 1046096775, 2208426525, 6625279575]⟩,
    ⟨[7, 2, 2, 2], [27, 95, 513, 48735, 734103, 7748865, 153582075, 2918059425, 6160347675, 18481043025]⟩,
    ⟨[6, 2, 3, 2], [3, 15, 1805, 64395, 2777895, 51194025, 972686475, 18481043025, 39015535275, 117046605825]⟩,
    ⟨[9, 2, 2, 1], [5, 57, 13851, 1434975, 26079975, 495519525, 1046096775, 3138290325]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.split 3 1 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 5)) (.split 2 2 (.split 0 8 (.leaf 0) (.leaf 8)) (.leaf 5))) (.leaf 6)))))) (.split 0 4 (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 3)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_0_checked : group3_5_19_0.all (checkBucket [3, 5, 19]) = true := by
  decide +kernel

private def group3_5_19_1 : List PrimeBucket := [
  ⟨59, [
    ⟨[5, 3, 1, 1], [27, 95, 675, 7965, 90801, 1792125, 3783375, 11350125]⟩,
    ⟨[4, 3, 2, 1], [5, 9, 27, 225, 2655, 30267, 597375, 11350125, 23961375, 71884125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨61, [
    ⟨[5, 3, 1, 1], [5, 9, 135, 675, 8235, 93879, 1852875, 3911625, 11734875]⟩,
    ⟨[4, 4, 2, 1], [1, 3, 27, 183, 1159, 13725, 156465, 3088125, 58674375, 123868125, 371604375]⟩,
    ⟨[4, 3, 3, 1], [3, 15, 34295, 617625, 11734875, 222962625, 470698875, 1412096625]⟩,
    ⟨[4, 3, 2, 2], [25, 475, 16245, 167445, 1908873, 37675125, 715827375, 1511191125, 4533573375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2))) (.leaf 1))))))⟩,
  ⟨67, [
    ⟨[5, 3, 2, 1], [5, 27, 171, 9747, 103113, 2035125, 38667375, 81631125, 244893375]⟩,
    ⟨[6, 4, 1, 1], [5, 9, 729, 12825, 135675, 1546695, 30526875, 64445625, 193336875]⟩,
    ⟨[5, 5, 1, 1], [1, 3, 19, 1215, 21375, 226125, 2577825, 50878125, 107409375, 322228125]⟩,
    ⟨[4, 5, 2, 1], [1, 3, 9, 1675, 81225, 859275, 16959375, 322228125, 680259375, 2040778125]⟩,
    ⟨[5, 4, 1, 2], [3, 5, 9, 285, 16281, 286425, 3030075, 34542855, 681766875, 1439285625, 4317856875]⟩,
    ⟨[7, 3, 1, 2], [5, 9, 135, 2565, 27135, 515565, 5454135, 62177139, 1227180375, 2590714125, 7772142375]⟩,
    ⟨[4, 4, 3, 2], [3, 5, 9, 285, 15075, 202005, 12407931, 227255625, 4317856875, 82039280625, 173194036875, 519582110625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.leaf 4)))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 3))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 6)) (.split 3 1 (.leaf 0) (.leaf 6)))) (.leaf 2))) (.leaf 1)))))))⟩,
  ⟨71, [
    ⟨[5, 3, 2, 1], [3, 15, 95, 2025, 81225, 2193075, 40975875, 86504625, 259513875]⟩,
    ⟨[7, 4, 1, 1], [5, 9, 27, 405, 4617, 192375, 5194125, 97048125, 204879375, 614638125]⟩,
    ⟨[6, 5, 1, 1], [5, 9, 27, 1215, 327807, 8656875, 161746875, 341465625, 1024396875]⟩,
    ⟨[6, 4, 1, 2], [3, 15, 95, 4275, 115425, 4552875, 122927625, 2296805625, 4848811875, 14546435625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 2)))) (.leaf 1)))))))⟩,
  ⟨73, [
    ⟨[5, 3, 2, 1], [1, 3, 19, 45, 7695, 115425, 2217375, 42130125, 88941375, 266824125]⟩,
    ⟨[7, 5, 1, 1], [27, 95, 1215, 13851, 1731375, 25970625, 498909375, 1053253125, 3159759375]⟩,
    ⟨[7, 4, 1, 2], [27, 95, 13851, 207765, 25278075, 379171125, 7284076875, 15377495625, 46132486875]⟩,
    ⟨[6, 5, 1, 2], [5, 27, 171, 23085, 346275, 42130125, 631951875, 12140128125, 25629159375, 76887478125]⟩,
    ⟨[9, 4, 1, 1], [3, 5, 9, 75, 4161, 23085, 3116475, 46747125, 898036875, 1895855625, 5687566875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 3)) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 5)) (.leaf 3))) (.leaf 2))))) (.leaf 1)))))))⟩,
  ⟨79, [
    ⟨[5, 4, 2, 1], [5, 711, 4617, 53325, 607905, 11998125, 227964375, 481258125, 1443774375]⟩,
    ⟨[7, 3, 2, 1], [1, 3, 57, 513, 9025, 95985, 1094229, 21596625, 410335875, 866264625, 2598793875]⟩,
    ⟨[6, 3, 3, 1], [45, 855, 34295, 364743, 7198875, 136778625, 2598793875, 5486342625, 16459027875]⟩,
    ⟨[6, 3, 2, 2], [1, 3, 57, 9025, 243675, 2527605, 28814697, 568711125, 10805511375, 22811635125, 68434905375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 3)) (.leaf 4)) (.leaf 2)) (.leaf 1)))))))))⟩,
  ⟨83, [
    ⟨[6, 4, 2, 1], [5, 27, 171, 855, 69255, 2030625, 37816875, 718520625, 1516876875, 4550630625]⟩,
    ⟨[5, 5, 3, 1], [27, 95, 2241, 31125, 2193075, 64303125, 1197534375, 22753153125, 48034434375, 144103303125]⟩,
    ⟨[5, 5, 2, 2], [83, 146205, 9580275, 280903125, 5231334375, 99395353125, 209834634375, 629503903125]⟩,
    ⟨[9, 3, 3, 2], [1, 27, 95, 855, 16245, 310005, 12434645, 159032565, 17719369125, 322040944125, 6118777938375, 12917420092125, 38752260276375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 8 (.leaf 0) (.leaf 4)))))) (.leaf 1)))))))))⟩,
  ⟨89, [
    ⟨[7, 4, 2, 1], [1, 3, 9, 25, 285, 12015, 166875, 6579225, 121651875, 2311385625, 4879591875, 14638775625]⟩,
    ⟨[6, 5, 2, 1], [3, 5, 9, 135, 9375, 289161, 10965375, 202753125, 3852309375, 8132653125, 24397959375]⟩,
    ⟨[6, 4, 3, 2], [19, 1539, 180225, 6772455, 94061875, 3708489825, 68571106875, 1302851030625, 2750463286875, 8251389860625]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_1_checked : group3_5_19_1.all (checkBucket [3, 5, 19]) = true := by
  decide +kernel

private def group3_5_19 : List PrimeBucket := group3_5_19_0 ++ group3_5_19_1

private theorem group3_5_19_checked : group3_5_19.all (checkBucket [3, 5, 19]) = true := by
  simp [group3_5_19, List.all_append, group3_5_19_0_checked, group3_5_19_1_checked]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_19_covered : CoversLastPrimes 19 95 group3_5_19 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_23 :
    checkRanges (checkPrefixLeaf [3, 5, 23] 50) (initialRanges [3, 5, 23])
      (.leaf 0) = true := by decide +kernel

private def group3_5_23_0 : List PrimeBucket := [
  ⟨29, [
    ⟨[5, 2, 1, 1], [5, 9, 2349, 46575, 176175, 450225, 1350675]⟩,
    ⟨[4, 3, 1, 1], [23, 3915, 77625, 293625, 750375, 2251125]⟩,
    ⟨[4, 2, 2, 1], [3, 5, 9, 87, 18009, 357075, 1350675, 3451725, 10355175]⟩,
    ⟨[4, 2, 1, 2], [1, 15, 115, 22707, 450225, 1703025, 4352175, 13056525]⟩,
    ⟨[3, 4, 2, 1], [5, 75, 783, 150075, 2975625, 11255625, 28764375, 86293125]⟩,
    ⟨[3, 4, 1, 2], [3, 5, 45, 1035, 189225, 3751875, 14191875, 36268125, 108804375]⟩,
    ⟨[3, 3, 2, 2], [3, 5, 9, 225, 4761, 870435, 17258625, 65282625, 166833375, 500500125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 7))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 6)) (.leaf 5)))) (.split 1 2 (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨31, [
    ⟨[5, 2, 1, 1], [5, 9, 135, 5589, 46575, 188325, 481275, 1443825]⟩,
    ⟨[4, 3, 1, 1], [23, 225, 9315, 77625, 313875, 802125, 2406375]⟩,
    ⟨[4, 2, 2, 2], [23, 81, 3105, 32085, 1328319, 11069325, 44758575, 114383025, 343149075]⟩,
    ⟨[3, 5, 2, 2], [3, 75, 3875, 129735, 1336875, 55346625, 461221875, 1864940625, 4765959375, 14297878125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 4)))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 3))) (.leaf 1)) (.leaf 2)))))⟩,
  ⟨37, [
    ⟨[5, 3, 1, 1], [23, 1665, 77625, 232875, 1123875, 2872125, 8616375]⟩,
    ⟨[4, 4, 1, 1], [1, 37, 2775, 129375, 388125, 1873125, 4786875, 14360625]⟩,
    ⟨[4, 3, 2, 1], [1, 37, 135, 12765, 595125, 1785375, 8616375, 22019625, 66058875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))⟩,
  ⟨41, [
    ⟨[6, 3, 1, 1], [1, 69, 943, 10125, 30375, 249075, 747225, 3736125, 9547875, 28643625]⟩,
    ⟨[5, 4, 1, 1], [23, 45, 405, 1215, 16875, 50625, 415125, 1245375, 6226875, 15913125, 47739375]⟩,
    ⟨[5, 3, 2, 1], [3, 5, 45, 135, 2875, 66125, 249075, 1909575, 5728725, 28643625, 73200375, 219601125]⟩,
    ⟨[4, 4, 2, 2], [3, 9, 81, 2025, 46575, 232875, 4446245, 17020125, 130487625, 391462875, 1957314375, 5002025625, 15006076875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4)))) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1)))))))⟩,
  ⟨43, [
    ⟨[6, 4, 1, 1], [3, 5, 75, 8625, 52245, 156735, 1306125, 3918375, 19591875, 50068125, 150204375]⟩,
    ⟨[6, 3, 2, 1], [23, 45, 3375, 214245, 783675, 6008175, 18024525, 90122625, 230313375, 690940125]⟩,
    ⟨[5, 4, 2, 1], [5, 27, 81, 5625, 357075, 1306125, 10013625, 30040875, 150204375, 383855625, 1151566875]⟩,
    ⟨[5, 3, 2, 2], [5, 45, 243, 675, 48375, 3070845, 11232675, 86117175, 258351525, 1291757625, 3301158375, 9903475125]⟩,
    ⟨[5, 5, 1, 2], [27, 81, 5805, 618125, 3744225, 11232675, 93605625, 280816875, 1404084375, 3588215625, 10764646875]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 4))) (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 5))) (.leaf 3))) (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 2)) (.leaf 1))))))))⟩,
  ⟨47, [
    ⟨[6, 4, 2, 1], [5, 27, 81, 2115, 19035, 95175, 5356125, 32835375, 98506125, 492530625, 1258689375, 3776068125]⟩,
    ⟨[5, 6, 3, 2], [9, 345, 2209, 84375, 1520875, 20709375, 1026590625, 48249759375, 295792003125, 887376009375, 4436880046875, 11338693453125, 34016080359375]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 2))))))) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_23_0_checked : group3_5_23_0.all (checkBucket [3, 5, 23]) = true := by
  decide +kernel

private def group3_5_23 : List PrimeBucket := group3_5_23_0

private theorem group3_5_23_checked : group3_5_23.all (checkBucket [3, 5, 23]) = true := by
  exact group3_5_23_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_23_covered : CoversLastPrimes 23 50 group3_5_23 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_5_29 :
    checkRanges (checkPrefixLeaf [3, 5, 29] 34) (initialRanges [3, 5, 29])
      (.leaf 0) = true := by decide +kernel

private def group3_5_29_0 : List PrimeBucket := [
  ⟨31, [
    ⟨[6, 4, 1, 1], [5, 125, 465, 4495, 24273, 880875, 5461425, 16384275, 45511875, 136535625]⟩,
    ⟨[6, 3, 2, 1], [3, 75, 2025, 37845, 130355, 5109075, 31676265, 95028795, 263968875, 791906625]⟩,
    ⟨[6, 3, 1, 2], [5, 9, 93, 961, 4805, 176175, 5461425, 33860835, 101582505, 282173625, 846520875]⟩,
    ⟨[5, 4, 2, 1], [1, 27, 625, 8091, 40455, 234639, 8515125, 52793775, 158381325, 439948125, 1319844375]⟩,
    ⟨[5, 4, 1, 2], [5, 9, 1125, 8649, 293625, 9102375, 56434725, 169304175, 470289375, 1410868125]⟩,
    ⟨[5, 3, 2, 2], [9, 29, 13485, 43245, 1703025, 52793775, 327321405, 981964215, 2727678375, 8183035125]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 6))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 5)) (.leaf 4))) (.split 1 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 3)) (.leaf 2)) (.leaf 1))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_29_0_checked : group3_5_29_0.all (checkBucket [3, 5, 29]) = true := by
  decide +kernel

private def group3_5_29 : List PrimeBucket := group3_5_29_0

private theorem group3_5_29_checked : group3_5_29.all (checkBucket [3, 5, 29]) = true := by
  exact group3_5_29_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_5_29_covered : CoversLastPrimes 29 34 group3_5_29 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_7_11 :
    checkRanges (checkPrefixLeaf [3, 7, 11] 26) (initialRanges [3, 7, 11])
      (.leaf 0) = true := by decide +kernel

private def group3_7_11_0 : List PrimeBucket := [
  ⟨13, [
    ⟨[4, 1, 1, 1], [1, 9, 13, 2457, 3861, 6237, 7371, 9009, 11583]⟩,
    ⟨[3, 2, 1, 1], [7, 637, 3861, 27027, 63063]⟩,
    ⟨[3, 1, 2, 1], [1, 7, 273, 2079, 4719, 42471, 99099]⟩,
    ⟨[3, 1, 1, 2], [1, 7, 27, 297, 2457, 5577, 50193, 117117]⟩,
    ⟨[2, 3, 2, 2], [7, 91, 5733, 24843, 184041, 1288287, 9018009, 21042021]⟩,
    ⟨[2, 2, 3, 2], [9, 63, 1001, 63063, 273273, 2024451, 14171157, 33066033]⟩,
    ⟨[2, 2, 2, 3], [1, 7, 77, 1183, 74529, 322959, 2392533, 16747731, 39078039]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.split 3 2 (.leaf 0) (.leaf 7)) (.leaf 6)) (.leaf 5))))) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 3)) (.leaf 1)) (.leaf 2)))⟩,
  ⟨17, [
    ⟨[4, 2, 1, 1], [9, 17, 2499, 15147, 106029, 247401]⟩,
    ⟨[3, 2, 2, 1], [17, 77, 9163, 55539, 388773, 907137]⟩,
    ⟨[3, 3, 1, 2], [9, 17, 119, 867, 99127, 600831, 4205817, 9813573]⟩,
    ⟨[6, 1, 2, 2], [11, 27, 243, 15147, 734349, 3498957, 25492401, 59482269]⟩,
    ⟨[5, 1, 3, 2], [17, 121, 891, 55539, 2692613, 12829509, 93472137, 218101653]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 4)))))) (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 3))) (.leaf 2)) (.leaf 1))))⟩,
  ⟨19, [
    ⟨[5, 2, 1, 1], [9, 77, 8379, 50787, 355509, 829521]⟩,
    ⟨[4, 3, 1, 1], [11, 189, 19551, 118503, 829521, 1935549]⟩,
    ⟨[4, 2, 2, 1], [1, 7, 9, 297, 30723, 186219, 1303533, 3041577]⟩,
    ⟨[4, 2, 1, 2], [3, 539, 53067, 321651, 2251557, 5253633]⟩,
    ⟨[3, 3, 3, 1], [1, 3, 21, 399, 7623, 788557, 4779621, 33457347, 78067143]⟩,
    ⟨[3, 3, 2, 2], [1, 11, 27, 693, 13167, 1362053, 8255709, 57789963, 134843247]⟩,
    ⟨[3, 2, 3, 2], [1, 3, 57, 1089, 20691, 2140369, 12973257, 90812799, 211896531]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 2 1 (.leaf 0) (.split 1 2 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 7))) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 5)) (.leaf 6)))) (.split 2 1 (.split 0 4 (.split 1 2 (.split 3 1 (.leaf 0) (.leaf 4)) (.leaf 2)) (.leaf 1)) (.leaf 3)))))⟩,
  ⟨23, [
    ⟨[6, 2, 2, 1], [1, 7, 27, 3381, 334719, 2028807, 14201649, 33137181]⟩,
    ⟨[5, 3, 2, 1], [81, 7889, 781011, 4733883, 33137181, 77320089]⟩,
    ⟨[5, 2, 2, 2], [1, 11, 253, 25921, 2566179, 15554187, 108879309, 254051721]⟩,
    ⟨[4, 3, 2, 2], [1, 7, 9, 99, 2541, 58443, 5987751, 36293103, 254051721, 592787349]⟩,
    ⟨[5, 2, 4, 1], [1, 11, 49, 1331, 136367, 13500333, 81828549, 572799843, 1336532967]⟩,
    ⟨[4, 4, 3, 1], [1, 3, 9, 49, 483, 8349, 195657, 20045949, 121502997, 850520979, 1984548951]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 1 2 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 6))) (.leaf 4))) (.split 1 2 (.split 0 5 (.split 3 1 (.split 2 2 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 5))) (.leaf 3)) (.leaf 1)) (.leaf 2)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_11_0_checked : group3_7_11_0.all (checkBucket [3, 7, 11]) = true := by
  decide +kernel

private def group3_7_11 : List PrimeBucket := group3_7_11_0

private theorem group3_7_11_checked : group3_7_11.all (checkBucket [3, 7, 11]) = true := by
  exact group3_7_11_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_11_covered : CoversLastPrimes 11 26 group3_7_11 := by
  unfold CoversLastPrimes
  decide +kernel

set_option maxRecDepth 4000 in
private theorem bound3_7_13 :
    checkRanges (checkPrefixLeaf [3, 7, 13] 19) (initialRanges [3, 7, 13])
      (.leaf 0) = true := by decide +kernel

private def group3_7_13_0 : List PrimeBucket := [
  ⟨17, [
    ⟨[5, 3, 2, 1], [9, 153, 833, 17901, 97461, 698139, 4886973, 34208811, 79820559]⟩,
    ⟨[5, 2, 2, 2], [9, 17, 119, 2601, 14161, 304317, 1656837, 11868363, 83078541, 193849929]⟩,
    ⟨[4, 3, 2, 2], [9, 119, 867, 4641, 101439, 552279, 3956121, 27692847, 193849929, 452316501]⟩,
    ⟨[7, 2, 2, 1], [1, 7, 51, 273, 8619, 161109, 877149, 6283251, 43982757, 102626433]⟩,
    ⟨[6, 3, 1, 2], [9, 17, 119, 3757, 70227, 382347, 2738853, 19171971, 134203797, 313142193]⟩,
    ⟨[6, 2, 3, 1], [9, 51, 1377, 37349, 698139, 3800979, 27227421, 190591947, 444714543]⟩,
    ⟨[4, 2, 3, 3], [1, 13, 63, 867, 97461, 1147041, 22418019, 122053659, 874302741, 6120119187, 14280278103]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 5 (.leaf 0) (.leaf 5))))) (.split 0 4 (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 7))) (.leaf 3))) (.split 3 1 (.split 1 2 (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 6)) (.leaf 4))) (.leaf 1)) (.leaf 2)))))))⟩,
  ⟨19, [
    ⟨[7, 4, 3, 2], [7, 39, 273, 5733, 108927, 2660931, 116588199, 1904273917, 12141828153, 84992797071, 594949579497, 1388215685493]⟩,
    ⟨[6, 4, 3, 3], [1, 3, 63, 1729, 75411, 7889427, 802900917, 12005506611, 76898244969, 538287714783, 3768014003481, 8792032674789]⟩,
    ⟨[8, 4, 2, 3], [1, 3, 7, 63, 1323, 25137, 477603, 11667159, 511194411, 8349508713, 53237246517, 372660725619, 2608625079333, 6086791851777]⟩,
    ⟨[8, 3, 3, 3], [1, 3, 63, 1197, 48013, 886977, 21667581, 949361049, 15506230467, 98869172103, 692084204721, 4844589433047, 11304042010443]⟩,
    ⟨[7, 3, 5, 3], [7, 39, 273, 5733, 108927, 2069613, 50557689, 1220607063, 53480672427, 873517649641, 5569630028469, 38987410199283, 272911871394981, 636794366588289]⟩,
    ⟨[7, 3, 4, 4], [1, 3, 21, 441, 8379, 159201, 3024819, 73892007, 1783964169, 78164059701, 1276679641783, 8140228503147, 56981599522029, 398871196654203, 930699458859807]⟩,
    ⟨[10, 3, 4, 2], [1, 3, 21, 441, 8379, 204687, 5551819, 133426683, 5846065407, 95485734981, 608825954529, 4261781681703, 29832471771921, 69609100801149]⟩
  ], .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 1 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 2)))) (.split 2 2 (.split 1 3 (.leaf 0) (.split 0 7 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 3)))) (.split 1 3 (.split 0 7 (.split 3 2 (.leaf 0) (.split 2 3 (.leaf 0) (.split 3 3 (.split 2 4 (.leaf 0) (.leaf 5)) (.leaf 6)))) (.split 3 2 (.split 0 8 (.leaf 0) (.split 2 3 (.leaf 0) (.split 0 9 (.leaf 0) (.leaf 7)))) (.leaf 4))) (.leaf 1))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_13_0_checked : group3_7_13_0.all (checkBucket [3, 7, 13]) = true := by
  decide +kernel

private def group3_7_13 : List PrimeBucket := group3_7_13_0

private theorem group3_7_13_checked : group3_7_13.all (checkBucket [3, 7, 13]) = true := by
  exact group3_7_13_0_checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem group3_7_13_covered : CoversLastPrimes 13 19 group3_7_13 := by
  unfold CoversLastPrimes
  decide +kernel

private theorem third_case {p q r a b c : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r])
    (valid : ∀ t ∈ [p,q,r], Nat.Prime t)
    (odd : ∀ t ∈ [p,q,r], t % 2 = 1)
    (positive : ∀ e ∈ [a,b,c], 0 < e)
    (abund : Abundant (primeValue [p,q,r] [a,b,c]))
    (prim : ∀ d ∈ (primeValue [p,q,r] [a,b,c]).properDivisors, ¬ Abundant d) :
    HasHalfSum (primeValue [p,q,r] [a,b,c]) := by
  have nodup : ([p,q,r] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c]).mp abund
  have pOdd := odd p (by simp)
  have qOdd := odd q (by simp)
  have rOdd := odd r (by simp)
  have p2 := (valid p (by simp)).two_le
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have qr : q < r := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 _ (by simp)
  obtain ⟨rfl, rfl, high⟩ := three_prime_bounds (by omega) pOdd qOdd rOdd pq qr ab
  exact checkedBucket_of_prime (ps := [3,5]) nodup valid (fits_initial rfl positive) abund prim
    group3_5_checked group3_5_covered qr high

private theorem fourth_case {p q r s a b c d : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r,s])
    (valid : ∀ t ∈ [p,q,r,s], Nat.Prime t)
    (odd : ∀ t ∈ [p,q,r,s], t % 2 = 1)
    (positive : ∀ e ∈ [a,b,c,d], 0 < e)
    (abund : Abundant (primeValue [p,q,r,s] [a,b,c,d]))
    (prim : ∀ u ∈ (primeValue [p,q,r,s] [a,b,c,d]).properDivisors, ¬ Abundant u) :
    HasHalfSum (primeValue [p,q,r,s] [a,b,c,d]) := by
  have nodup : ([p,q,r,s] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c,d]).mp abund
  have pOdd := odd p (by simp)
  have qOdd := odd q (by simp)
  have rOdd := odd r (by simp)
  have sOdd := odd s (by simp)
  have p2 := (valid p (by simp)).two_le
  have qPrime := valid q (by simp)
  have rPrime := valid r (by simp)
  have sPrime := valid s (by simp)
  have tail := (List.pairwise_cons.mp sorted).2
  have tail' := (List.pairwise_cons.mp tail).2
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have qr : q < r := (List.pairwise_cons.mp tail).1 _ (by simp)
  have rs : r < s := (List.pairwise_cons.mp tail').1 _ (by simp)
  obtain ⟨rfl, shapes⟩ := four_prime_bounds (by omega) pOdd qOdd rOdd sOdd pq qr rs qPrime ab
  have baseNodup : ([3,q,r] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r] ++ [s]).Nodup from nodup)).1
  have basePrime : ∀ t ∈ [3,q,r], Nat.Prime t := fun t h =>
    valid t (List.mem_append_left _ h)
  have basePos : ∀ e ∈ [a,b,c], 0 < e := fun e h =>
    positive e (List.mem_append_left _ h)
  have finish {bound : ℕ} {tree : RangeTree} {records : List PrimeBucket}
      (boundPositive : 1 ≤ bound)
      (checkedBound : checkRanges (checkPrefixLeaf [3,q,r] bound)
        (initialRanges [3,q,r]) tree = true)
      (checked : records.all (checkBucket [3,q,r]) = true)
      (covers : CoversLastPrimes r bound records) :
      HasHalfSum (primeValue [3,q,r,s] [a,b,c,d]) := by
    have sBound := lastPrime_le (es := [a,b,c]) baseNodup basePrime rfl basePos
      sPrime (positive d (by simp)) boundPositive ab prim checkedBound
    exact checkedBucket_of_prime (ps := [3,q,r]) nodup valid (fits_initial rfl positive)
      abund prim checked covers rs sBound
  rcases shapes with ⟨rfl, high⟩ | ⟨rfl, high⟩
  · have choices : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish (by decide) bound3_5_7 group3_5_7_checked group3_5_7_covered
    · exact finish (by decide) bound3_5_11 group3_5_11_checked group3_5_11_covered
    · exact finish (by decide) bound3_5_13 group3_5_13_checked group3_5_13_covered
    · exact finish (by decide) bound3_5_17 group3_5_17_checked group3_5_17_covered
    · exact finish (by decide) bound3_5_19 group3_5_19_checked group3_5_19_covered
    · exact finish (by decide) bound3_5_23 group3_5_23_checked group3_5_23_covered
    · exact finish (by decide) bound3_5_29 group3_5_29_checked group3_5_29_covered
  · have choices : r = 11 ∨ r = 13 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl
    · exact finish (by decide) bound3_7_11 group3_7_11_checked group3_7_11_covered
    · exact finish (by decide) bound3_7_13 group3_7_13_checked group3_7_13_covered

private theorem primeValue_map (ps : List ℕ) (exponents : ℕ → ℕ) :
    primeValue ps (ps.map exponents) = (ps.map (fun p => p ^ exponents p)).prod := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    change p ^ exponents p * primeValue tail (tail.map exponents) =
      p ^ exponents p * (tail.map (fun p => p ^ exponents p)).prod
    rw [ih]

private theorem half_small_prime_support {n : ℕ} (nOdd : Odd n)
    (abund : Abundant n) (prim : ∀ d ∈ n.properDivisors, ¬ Abundant d)
    (small : n.primeFactors.card ≤ 4) : HasHalfSum n := by
  let ps := n.primeFactors.sort
  have representation : primeValue ps (ps.map n.factorization) = n := by
    rw [primeValue_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self nOdd.pos.ne'
  have valid : ∀ p ∈ ps, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (by simpa [ps] using h)
  have divides : ∀ p ∈ ps, p ∣ n :=
    fun p h => Nat.dvd_of_mem_primeFactors (by simpa [ps] using h)
  have odd : ∀ p ∈ ps, p % 2 = 1 := by
    intro p hp
    have ne : p ≠ 2 := by
      rintro rfl
      have oddRem := Nat.odd_iff.mp nOdd
      have evenRem := Nat.mod_eq_zero_of_dvd (divides 2 hp)
      omega
    obtain ⟨k, hk⟩ := (valid p hp).odd_of_ne_two ne
    omega
  have positive : ∀ e ∈ ps.map n.factorization, 0 < e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (valid p hp).factorization_pos_of_dvd nOdd.pos.ne' (divides p hp)
  have sorted : List.Pairwise (· < ·) ps :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have length : ps.length ≤ 4 := by simpa [ps] using small
  rw [← representation] at abund prim ⊢
  clear representation divides
  match ps, length, sorted, valid, odd, positive, abund, prim with
  | [], _, _, _, _, _, abund, _ =>
    simp [Abundant, primeValue] at abund
  | [p], _, sorted, valid, odd, _, abund, _ =>
    have hp2 := (valid p (by simp)).two_le
    have pOdd := odd p (by simp)
    exact False.elim (excludes_floors (ps := [p]) (es := [n.factorization p]) rfl
      (.cons (show 3 ≤ p by omega) .nil) (by decide +kernel) (by decide +kernel)
      ((abundance_ratio_iff (sorted.imp (fun h => ne_of_lt h)) valid _).mp abund))
  | [p,q], _, sorted, valid, odd, _, abund, _ =>
    have p2 := (valid p (by simp)).two_le
    have pOdd := odd p (by simp)
    have qOdd := odd q (by simp)
    have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
    exact False.elim (excludes_floors (ps := [p,q]) (es := [n.factorization p,n.factorization q]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega) .nil))
      (by decide +kernel) (by decide +kernel)
      ((abundance_ratio_iff (sorted.imp (fun h => ne_of_lt h)) valid _).mp abund))
  | [p,q,r], _, sorted, valid, odd, positive, abund, prim =>
    exact third_case sorted valid odd positive abund prim
  | [p,q,r,s], _, sorted, valid, odd, positive, abund, prim =>
    exact fourth_case sorted valid odd positive abund prim
  | _ :: _ :: _ :: _ :: _ :: _, length, _, _, _, _, _, _ =>
    simp only [List.length_cons] at length
    omega

private def largeFinalCutoff : ℕ := 600000

private theorem excludes_abundant_prefix {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) {bounds : List ExpRange} (fits : Fits es bounds)
    {extra : ℕ} (extraLarge : 1 < extra)
    (prim : ∀ d ∈ (primeValue ps es * extra).properDivisors, ¬ Abundant d)
    (lower : 2 < valueRatio ps (bounds.map Prod.fst)) : False := by
  have pos := primeValue_pos prime es
  have divides := fitDvd (primes := ps) (fits_lower fits)
  have proper : primeValue ps (bounds.map Prod.fst) ∈ (primeValue ps es * extra).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨divides.trans (dvd_mul_right _ _),
      (Nat.le_of_dvd pos divides).trans_lt (lt_mul_of_one_lt_right pos extraLarge)⟩
  exact prim _ proper ((abundance_ratio_iff nodup prime _).mpr lower)

private def checkFourthLeaf (ps : List ℕ) (limit : ℕ) (i : ℕ) (bounds : List ExpRange) : Bool :=
  if i = 0 then
    decide (upperRatio ps bounds * primeLimit (limit + 1) * primeLimit (largeFinalCutoff + 1) ≤ 2)
  else decide (2 < valueRatio ps (bounds.map Prod.fst))

private def checkFourthLeafTree (ps : List ℕ) (limit : ℕ) (tree : RangeTree) : Bool :=
  checkRanges (checkFourthLeaf ps limit) (initialRanges ps) tree

private theorem fourthPrime_le {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) (fits : Fits es (initialRanges ps))
    {p q e f limit : ℕ} (pPrime : p.Prime) (qPrime : q.Prime) (ePos : 0 < e)
    (largeFinal : largeFinalCutoff < q) (limitPos : 1 ≤ limit)
    (abund : 2 < valueRatio ps es * primeRatio p e * primeRatio q f)
    (primitive : ∀ d ∈ (primeValue ps es * (p^e * q^f)).properDivisors, ¬ Abundant d)
    {tree : RangeTree} (checked : checkFourthLeafTree ps limit tree = true) :
    p ≤ limit := by
  by_contra! high
  refine checkRanges_sound ?_ fits checked
  intro i bounds atLeaf leaf
  by_cases le : i = 0
  · have tooSmall : upperRatio ps bounds * primeLimit (limit + 1) *
        primeLimit (largeFinalCutoff + 1) ≤ 2 := by
      simpa [checkFourthLeaf, le] using leaf
    have cap := valueRatio_le (fun p h => (prime p h).two_le) atLeaf
    have positive : 0 ≤ upperRatio ps bounds :=
      (valueRatio_nonneg (fun p h => (prime p h).two_le)).trans cap
    have capP := (primeRatio_lt_limit (e := e) pPrime.two_le).le.trans
      (primeLimit_antitone (show 2 ≤ limit + 1 by omega) (show limit + 1 ≤ p by omega))
    have capQ := (primeRatio_lt_limit (e := f) qPrime.two_le).le.trans
      (primeLimit_antitone (by decide : 2 ≤ largeFinalCutoff + 1) (Nat.succ_le_of_lt largeFinal))
    have capBoth := mul_le_mul cap capP (primeRatio_nonneg pPrime.two_le) positive
    have h := mul_le_mul capBoth capQ (primeRatio_nonneg qPrime.two_le)
      (mul_nonneg positive (primeLimit_nonneg (by omega : 2 ≤ limit+1)))
    exact abund.not_ge (h.trans tooSmall)
  · have extra : 1 < p^e * q^f := (one_lt_pow₀ pPrime.one_lt ePos.ne').trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos qPrime.pos _))
    exact excludes_abundant_prefix nodup prime atLeaf extra primitive
      (by simpa [checkFourthLeaf, le] using leaf)

private def rangeEncloses (outer inner : ExpRange) : Bool :=
  decide (outer.1 ≤ inner.1) &&
    match outer.2, inner.2 with
    | none, _ => true
    | some _, none => false
    | some cap, some top => decide (top ≤ cap)

private theorem rangeEncloses_sound {outer inner : ExpRange} (h : rangeEncloses outer inner = true)
    {e : ℕ} (member : Within e inner) : Within e outer := by
  rw [rangeEncloses, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.trans member.1, ?_⟩
  intro cap hc
  cases outHi : outer.2 with
  | none => simp [outHi] at hc
  | some top =>
    have eq : top = cap := by simpa [outHi] using hc
    subst cap
    cases inHi : inner.2 with
    | none => simp [outHi, inHi] at h
    | some end' =>
      exact (member.2 end' (by simp [inHi])).trans
        (by simpa only [outHi, inHi, decide_eq_true_eq] using h.2)

private def boxEncloses : List ExpRange → List ExpRange → Bool
  | [], [] => true
  | a::as, b::bs => rangeEncloses a b && boxEncloses as bs
  | _, _ => false

private theorem boxEncloses_sound {outer inner : List ExpRange} {es : List ℕ}
    (member : Fits es inner) (enclosed : boxEncloses outer inner = true) : Fits es outer := by
  induction member generalizing outer with
  | nil =>
    cases outer with
    | nil => exact .nil
    | cons => contradiction
  | cons h _ ih =>
    cases outer with
    | nil => contradiction
    | cons a as =>
      simp only [boxEncloses, Bool.and_eq_true] at enclosed
      exact .cons (rangeEncloses_sound enclosed.1 h) (ih enclosed.2)

private structure WideRule where
  ranges : List ExpRange
  maxPrime : ℕ

private def WideRuleSound (ps : List ℕ) (row : WideRule) : Prop :=
  ∀ es : List ℕ, Fits es row.ranges → ∀ q e : ℕ, q.Prime → ¬ q ∣ primeValue ps es →
    0 < e → q ≤ row.maxPrime → largeFinalCutoff < q → HasHalfSum (primeValue ps es * q^e)

private theorem fits_four {es : List ℕ} {l1 l2 l3 l4 : ExpRange}
    (fit : Fits es [l1,l2,l3,l4]) :
    ∃ a b c d : ℕ, es = [a,b,c,d] ∧ Within a l1 ∧ Within b l2 ∧ Within c l3 ∧ Within d l4 := by
  cases fit with
  | @cons a _ rest _ ha next =>
    cases next with
    | @cons b _ rest _ hb next =>
      cases next with
      | @cons c _ rest _ hc next =>
        cases next with
        | @cons d _ rest _ hd next =>
          cases next
          exact ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩

private theorem within_exact {e k : ℕ} (inside : Within e (k, some k)) : e = k :=
  le_antisymm (inside.2 k (by simp)) inside.1

private theorem primeValue_second (p q r s a b c d : ℕ) :
    primeValue [p,q,r,s] [a,b,c,d] = (p^a * r^c * s^d) * q^b := by
  simp [primeValue, mul_assoc, mul_left_comm, mul_comm]

private theorem primeValue_third (p q r s a b c d : ℕ) :
    primeValue [p,q,r,s] [a,b,c,d] = (p^a * q^b * s^d) * r^c := by
  simp [primeValue, mul_assoc, mul_left_comm, mul_comm]

private def wideRule0 : WideRule := ⟨[(7, some 7), (3, some 3), (1, some 1), (1, some 1)], 750464⟩
private def wideRule1 : WideRule := ⟨[(6, some 6), (6, some 6), (3, some 3), (1, some 1)], 2421432⟩
private def wideRule2 : WideRule := ⟨[(7, some 7), (6, some 6), (2, some 2), (1, some 1)], 36550417⟩
private def wideRule3 : WideRule := ⟨[(7, some 7), (5, some 5), (3, some 3), (1, some 1)], 662595⟩
private def wideRule4 : WideRule := ⟨[(8, some 8), (6, some 6), (3, none), (1, some 1)], 736606⟩
private def wideRule5 : WideRule := ⟨[(8, some 8), (7, none), (3, some 3), (1, some 1)], 1884645⟩
private def wideRule6 : WideRule := ⟨[(7, some 7), (3, some 3), (4, some 4), (3, some 3)], 1193806⟩
private def wideRule7 : WideRule := ⟨[(9, some 9), (3, some 3), (4, none), (2, some 2)], 1276693⟩

private def wideRules (ps : List ℕ) : List WideRule :=
  if ps = [3, 5, 17, 109] then [wideRule0] else
  if ps = [3, 5, 17, 227] then [wideRule1] else
  if ps = [3, 5, 17, 233] then [wideRule2] else
  if ps = [3, 5, 17, 241] then [wideRule3] else
  if ps = [3, 5, 17, 251] then [wideRule4, wideRule5] else
  if ps = [3, 7, 13, 19] then [wideRule6, wideRule7] else
    []

private theorem wideRule0_sound : WideRuleSound [3, 5, 17, 109] wideRule0 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have value : primeValue [3, 5, 17, 109] [7, 3, 1, 1] = 506563875 := by decide
  have next : ¬ p ∣ 506563875 := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily0 prime next ePos pHigh pLow

private theorem wideRule1_sound : WideRuleSound [3, 5, 17, 227] wideRule1 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have value : primeValue [3, 5, 17, 227] [6, 6, 3, 1] = 12703405921875 := by decide
  have next : ¬ p ∣ 12703405921875 := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily1 prime next ePos pHigh pLow

private theorem wideRule2_sound : WideRuleSound [3, 5, 17, 233] wideRule2 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have value : primeValue [3, 5, 17, 233] [7, 6, 2, 1] = 2301031546875 := by decide
  have next : ¬ p ∣ 2301031546875 := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily2 prime next ePos pHigh pLow

private theorem wideRule3_sound : WideRuleSound [3, 5, 17, 241] wideRule3 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have value : primeValue [3, 5, 17, 241] [7, 5, 3, 1] = 8092125534375 := by decide
  have next : ¬ p ∣ 8092125534375 := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily3 prime next ePos pHigh pLow

private theorem wideRule4_sound : WideRuleSound [3, 5, 17, 251] wideRule4 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedd := within_exact hd
  subst d
  have variablePower : 3 ≤ c := hc.1
  have value : primeValue [3, 5, 17, 251] [8, 6, c, 1] = 25731421875 * 17^c :=
    (primeValue_third 3 5 17 251 8 6 c 1).trans (congrArg (fun m : ℕ => m * 17^c)
      (show 3^8 * 5^6 * 251^1 = 25731421875 by decide +kernel))
  have next : ¬ p ∣ 25731421875 * 17^c := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily4 variablePower prime next ePos pHigh pLow

private theorem wideRule5_sound : WideRuleSound [3, 5, 17, 251] wideRule5 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have variablePower : 7 ≤ b := hb.1
  have value : primeValue [3, 5, 17, 251] [8, b, 3, 1] = 8090782443 * 5^b :=
    (primeValue_second 3 5 17 251 8 b 3 1).trans (congrArg (fun m : ℕ => m * 5^b)
      (show 3^8 * 17^3 * 251^1 = 8090782443 by decide +kernel))
  have next : ¬ p ∣ 8090782443 * 5^b := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily5 variablePower prime next ePos pHigh pLow

private theorem wideRule6_sound : WideRuleSound [3, 7, 13, 19] wideRule6 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedc := within_exact hc
  subst c
  have fixedd := within_exact hd
  subst d
  have value : primeValue [3, 7, 13, 19] [7, 3, 4, 3] = 146952546135759 := by decide
  have next : ¬ p ∣ 146952546135759 := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily6 prime next ePos pHigh pLow

private theorem wideRule7_sound : WideRuleSound [3, 7, 13, 19] wideRule7 := by
  intro es fit p e prime notDvd ePos pHigh pLow
  obtain ⟨a,b,c,d,rfl,ha,hb,hc,hd⟩ := fits_four fit
  have fixeda := within_exact ha
  subst a
  have fixedb := within_exact hb
  subst b
  have fixedd := within_exact hd
  subst d
  have variablePower : 4 ≤ c := hc.1
  have value : primeValue [3, 7, 13, 19] [9, 3, c, 2] = 2437208109 * 13^c :=
    (primeValue_third 3 7 13 19 9 3 c 2).trans (congrArg (fun m : ℕ => m * 13^c)
      (show 3^9 * 7^3 * 19^2 = 2437208109 by decide +kernel))
  have next : ¬ p ∣ 2437208109 * 13^c := fun h => notDvd (value.symm ▸ h)
  exact value.symm ▸ AbundantLayers.wideFamily7 variablePower prime next ePos pHigh pLow

private theorem wideRules_sound {ps : List ℕ} {row : WideRule}
    (member : row ∈ wideRules ps) : WideRuleSound ps row := by
  by_cases base0 : ps = [3, 5, 17, 109]
  · subst ps
    simp [wideRules] at member
    subst row
    exact wideRule0_sound
  by_cases base1 : ps = [3, 5, 17, 227]
  · subst ps
    simp [wideRules] at member
    subst row
    exact wideRule1_sound
  by_cases base2 : ps = [3, 5, 17, 233]
  · subst ps
    simp [wideRules] at member
    subst row
    exact wideRule2_sound
  by_cases base3 : ps = [3, 5, 17, 241]
  · subst ps
    simp [wideRules] at member
    subst row
    exact wideRule3_sound
  by_cases base4 : ps = [3, 5, 17, 251]
  · subst ps
    simp [wideRules] at member
    rcases member with rfl | rfl
    · exact wideRule4_sound
    · exact wideRule5_sound
  by_cases base5 : ps = [3, 7, 13, 19]
  · subst ps
    simp [wideRules] at member
    rcases member with rfl | rfl
    · exact wideRule6_sound
    · exact wideRule7_sound
  simp [wideRules, base0, base1, base2, base3, base4, base5] at member

private def checkWideLeaf (ps : List ℕ) (i : ℕ) (bounds : List ExpRange) : Bool :=
  match i with
  | 0 => decide (upperRatio ps bounds * primeLimit (largeFinalCutoff + 1) ≤ 2)
  | 1 => decide (2 < valueRatio ps (bounds.map Prod.fst))
  | j+2 => match (wideRules ps)[j]? with
    | none => false
    | some row => boxEncloses row.ranges bounds &&
        (decide (1 ≤ row.maxPrime) &&
          decide (upperRatio ps bounds * primeLimit (row.maxPrime + 1) ≤ 2))

private theorem checkWideLeaf_sound {ps es : List ℕ} (nodup : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) {p e : ℕ}
    (pPrime : p.Prime) (newP : p ∉ ps) (ePos : 0 < e) (high : largeFinalCutoff < p)
    (abund : 2 < valueRatio ps es * primeRatio p e)
    (prim : ∀ d ∈ (primeValue ps es * p^e).properDivisors, ¬ Abundant d)
    {bounds : List ExpRange} (fits : Fits es bounds) {i : ℕ}
    (checked : checkWideLeaf ps i bounds = true) : HasHalfSum (primeValue ps es * p^e) := by
  have cap := valueRatio_le (fun p h => (prime p h).two_le) fits
  have capPositive := (valueRatio_nonneg (fun p h => (prime p h).two_le)).trans cap
  have tooHigh {limit : ℕ} (good : 2 ≤ limit + 1) (late : limit < p)
      (small : upperRatio ps bounds * primeLimit (limit + 1) ≤ 2) : False := by
    have capP := (primeRatio_lt_limit (e := e) pPrime.two_le).le.trans
      (primeLimit_antitone good (Nat.succ_le_of_lt late))
    exact abund.not_ge ((mul_le_mul cap capP (primeRatio_nonneg pPrime.two_le) capPositive).trans small)
  rcases i with _ | _ | j
  · exact (tooHigh (by decide) high (of_decide_eq_true checked)).elim
  · exact (excludes_abundant_prefix nodup prime fits (one_lt_pow₀ pPrime.one_lt ePos.ne') prim
      (of_decide_eq_true checked)).elim
  · cases found : (wideRules ps)[j]? with
    | none => simp [checkWideLeaf, found] at checked
    | some row =>
      simp only [checkWideLeaf, found, Bool.and_eq_true, decide_eq_true_eq] at checked
      have member : row ∈ wideRules ps := List.mem_of_getElem? found
      have pBound : p ≤ row.maxPrime := by
        by_contra! late
        exact tooHigh (Nat.succ_le_succ checked.2.1) late checked.2.2
      exact wideRules_sound member es (boxEncloses_sound fits checked.1) p e pPrime
        (not_dvd_primeValue pPrime prime newP es) ePos pBound high

private structure WidePrimeBucket where
  last : ℕ
  tree : RangeTree

private def checkWideBucket (ps : List ℕ) (bucket : WidePrimeBucket) : Bool :=
  let fourPrimes := ps ++ [bucket.last]
  checkRanges (checkWideLeaf fourPrimes) (initialRanges fourPrimes) bucket.tree

private def CoversWidePrimes (lo hi : ℕ) (buckets : List WidePrimeBucket) : Prop :=
  ∀ p : Fin (hi+1), lo < p.val → p.val.Prime → p.val ∈ buckets.map WidePrimeBucket.last

private theorem checkedWideBucket_of_prime {ps es : List ℕ} {p q e lo hi : ℕ}
    (nodup : (ps ++ [p]).Nodup) (valid : ∀ q ∈ ps ++ [p], Nat.Prime q)
    (fits : Fits es (initialRanges (ps ++ [p])))
    (qPrime : q.Prime) (newQ : q ∉ ps ++ [p]) (ePos : 0 < e) (qHigh : largeFinalCutoff < q)
    (abund : 2 < valueRatio (ps ++ [p]) es * primeRatio q e)
    (prim : ∀ d ∈ (primeValue (ps ++ [p]) es * q^e).properDivisors, ¬ Abundant d)
    {buckets : List WidePrimeBucket} (checked : buckets.all (checkWideBucket ps) = true)
    (cover : CoversWidePrimes lo hi buckets) (positive : lo < p) (bounded : p ≤ hi) :
    HasHalfSum (primeValue (ps ++ [p]) es * q^e) := by
  have hp : p.Prime := valid p (by simp)
  obtain ⟨bucket, member, eq⟩ := List.mem_map.mp (cover ⟨p, by omega⟩ positive hp)
  change bucket.last = p at eq
  subst p
  exact checkRanges_sound
    (fun i _ atLeaf certificate =>
      checkWideLeaf_sound nodup valid qPrime newQ ePos qHigh abund prim atLeaf (i := i) certificate)
    fits (List.all_eq_true.mp checked bucket member)

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_7_bound :
    checkFourthLeafTree [3, 5, 7] 105 (.split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) = true := by decide +kernel

private def largeGroup3_5_7_0 : List WidePrimeBucket := [
  ⟨11, .split 0 1 (.split 1 1 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)⟩,
  ⟨13, .split 0 1 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)⟩,
  ⟨17, .split 0 1 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1)⟩,
  ⟨19, .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.split 1 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)⟩,
  ⟨23, .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)⟩,
  ⟨29, .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 1)))) (.leaf 1)⟩,
  ⟨31, .split 0 1 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 2 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.leaf 1)⟩,
  ⟨37, .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_7_0_ok : largeGroup3_5_7_0.all (checkWideBucket [3, 5, 7]) = true := by decide +kernel

private def largeGroup3_5_7_1 : List WidePrimeBucket := [
  ⟨41, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨43, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨47, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨53, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨59, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨61, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨67, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨71, .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_7_1_ok : largeGroup3_5_7_1.all (checkWideBucket [3, 5, 7]) = true := by decide +kernel

private def largeGroup3_5_7_2 : List WidePrimeBucket := [
  ⟨73, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨79, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨83, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨89, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨97, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨101, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨103, .split 0 1 (.leaf 0) (.leaf 1)⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_7_2_ok : largeGroup3_5_7_2.all (checkWideBucket [3, 5, 7]) = true := by decide +kernel

private def largeGroup3_5_7 : List WidePrimeBucket := largeGroup3_5_7_0 ++ largeGroup3_5_7_1 ++ largeGroup3_5_7_2

private theorem largeGroup3_5_7_ok : largeGroup3_5_7.all (checkWideBucket [3, 5, 7]) = true := by
  simp [largeGroup3_5_7, List.all_append, largeGroup3_5_7_0_ok, largeGroup3_5_7_1_ok, largeGroup3_5_7_2_ok]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_7_covers : CoversWidePrimes 7 105 largeGroup3_5_7 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_11_bound :
    checkFourthLeafTree [3, 5, 11] 144 (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))) = true := by decide +kernel

private def largeGroup3_5_11_0 : List WidePrimeBucket := [
  ⟨13, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨17, .split 0 1 (.leaf 0) (.leaf 1)⟩,
  ⟨19, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))⟩,
  ⟨23, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1))⟩,
  ⟨29, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1))⟩,
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1))⟩,
  ⟨37, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))⟩,
  ⟨41, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_11_0_ok : largeGroup3_5_11_0.all (checkWideBucket [3, 5, 11]) = true := by decide +kernel

private def largeGroup3_5_11_1 : List WidePrimeBucket := [
  ⟨43, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.split 2 1 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)) (.leaf 1)))⟩,
  ⟨47, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)))⟩,
  ⟨53, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.leaf 1))) (.leaf 1)))⟩,
  ⟨59, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)))⟩,
  ⟨61, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)))⟩,
  ⟨67, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 1))))) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.leaf 1)))⟩,
  ⟨71, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 1)))) (.leaf 1)))) (.leaf 1)))⟩,
  ⟨73, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 1)))) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_11_1_ok : largeGroup3_5_11_1.all (checkWideBucket [3, 5, 11]) = true := by decide +kernel

private def largeGroup3_5_11_2 : List WidePrimeBucket := [
  ⟨79, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.leaf 1)))) (.leaf 1)))⟩,
  ⟨83, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.leaf 1)))⟩,
  ⟨89, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.split 0 6 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))) (.leaf 1)))⟩,
  ⟨97, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))) (.leaf 1)))⟩,
  ⟨101, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨103, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨107, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨109, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_11_2_ok : largeGroup3_5_11_2.all (checkWideBucket [3, 5, 11]) = true := by decide +kernel

private def largeGroup3_5_11_3 : List WidePrimeBucket := [
  ⟨113, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨127, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 1)) (.leaf 1)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨131, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨137, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.split 2 3 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.leaf 1))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨139, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_11_3_ok : largeGroup3_5_11_3.all (checkWideBucket [3, 5, 11]) = true := by decide +kernel

private def largeGroup3_5_11 : List WidePrimeBucket := largeGroup3_5_11_0 ++ largeGroup3_5_11_1 ++ largeGroup3_5_11_2 ++ largeGroup3_5_11_3

private theorem largeGroup3_5_11_ok : largeGroup3_5_11.all (checkWideBucket [3, 5, 11]) = true := by
  simp [largeGroup3_5_11, List.all_append, largeGroup3_5_11_0_ok, largeGroup3_5_11_1_ok, largeGroup3_5_11_2_ok, largeGroup3_5_11_3_ok]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_11_covers : CoversWidePrimes 11 144 largeGroup3_5_11 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_13_bound :
    checkFourthLeafTree [3, 5, 13] 387 (.split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.split 1 2 (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))) = true := by decide +kernel

private def largeGroup3_5_13_0 : List WidePrimeBucket := [
  ⟨17, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1))⟩,
  ⟨19, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.leaf 1))⟩,
  ⟨23, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.leaf 1)) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))⟩,
  ⟨29, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)))⟩,
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))) (.leaf 1)))⟩,
  ⟨37, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.leaf 1)))⟩,
  ⟨41, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨43, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 2 2 (.split 1 4 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_0_ok : largeGroup3_5_13_0.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_1 : List WidePrimeBucket := [
  ⟨47, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨53, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨59, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨61, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨67, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨71, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨73, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨79, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_1_ok : largeGroup3_5_13_1.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_2 : List WidePrimeBucket := [
  ⟨83, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨89, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨97, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨101, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨103, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨107, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨109, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨113, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_2_ok : largeGroup3_5_13_2.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_3 : List WidePrimeBucket := [
  ⟨127, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨131, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨137, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨139, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨149, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨151, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨157, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨163, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_3_ok : largeGroup3_5_13_3.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_4 : List WidePrimeBucket := [
  ⟨167, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨173, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨179, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨181, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨191, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩,
  ⟨193, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩,
  ⟨197, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩,
  ⟨199, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_4_ok : largeGroup3_5_13_4.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_5 : List WidePrimeBucket := [
  ⟨211, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 1)) (.leaf 1))))⟩,
  ⟨223, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 1)) (.leaf 1))))⟩,
  ⟨227, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨229, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨233, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨239, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨241, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨251, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_5_ok : largeGroup3_5_13_5.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_6 : List WidePrimeBucket := [
  ⟨257, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨263, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨269, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨271, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨277, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨281, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨283, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨293, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_6_ok : largeGroup3_5_13_6.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_7 : List WidePrimeBucket := [
  ⟨307, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨311, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨313, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨317, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1))))⟩,
  ⟨331, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1))))⟩,
  ⟨337, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))) (.leaf 1))) (.leaf 1))))⟩,
  ⟨347, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 1)))) (.leaf 1))) (.leaf 1))))⟩,
  ⟨349, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.leaf 0) (.split 1 6 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.leaf 1))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_7_ok : largeGroup3_5_13_7.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13_8 : List WidePrimeBucket := [
  ⟨353, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩,
  ⟨359, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩,
  ⟨367, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩,
  ⟨373, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩,
  ⟨379, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩,
  ⟨383, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_8_ok : largeGroup3_5_13_8.all (checkWideBucket [3, 5, 13]) = true := by decide +kernel

private def largeGroup3_5_13 : List WidePrimeBucket := largeGroup3_5_13_0 ++ largeGroup3_5_13_1 ++ largeGroup3_5_13_2 ++ largeGroup3_5_13_3 ++ largeGroup3_5_13_4 ++ largeGroup3_5_13_5 ++ largeGroup3_5_13_6 ++ largeGroup3_5_13_7 ++ largeGroup3_5_13_8

private theorem largeGroup3_5_13_ok : largeGroup3_5_13.all (checkWideBucket [3, 5, 13]) = true := by
  simp [largeGroup3_5_13, List.all_append, largeGroup3_5_13_0_ok, largeGroup3_5_13_1_ok, largeGroup3_5_13_2_ok, largeGroup3_5_13_3_ok, largeGroup3_5_13_4_ok, largeGroup3_5_13_5_ok, largeGroup3_5_13_6_ok, largeGroup3_5_13_7_ok, largeGroup3_5_13_8_ok]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_13_covers : CoversWidePrimes 13 387 largeGroup3_5_13 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_17_bound :
    checkFourthLeafTree [3, 5, 17] 256 (.leaf 0) = true := by decide +kernel

private def largeGroup3_5_17_0 : List WidePrimeBucket := [
  ⟨19, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.split 1 1 (.split 0 3 (.leaf 0) (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1)))⟩,
  ⟨23, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨37, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨41, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩,
  ⟨43, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.leaf 1)) (.leaf 1))))⟩,
  ⟨47, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_0_ok : largeGroup3_5_17_0.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17_1 : List WidePrimeBucket := [
  ⟨53, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨59, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨61, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 2 1 (.split 0 5 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)))))⟩,
  ⟨67, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)))))⟩,
  ⟨71, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)))))⟩,
  ⟨73, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1))) (.leaf 1)))))⟩,
  ⟨79, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))))⟩,
  ⟨83, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.split 2 2 (.leaf 0) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 1)) (.leaf 1)))))))) (.split 0 4 (.split 2 1 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_1_ok : largeGroup3_5_17_1.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17_2 : List WidePrimeBucket := [
  ⟨89, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))))))⟩,
  ⟨97, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))⟩,
  ⟨101, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))⟩,
  ⟨103, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))⟩,
  ⟨107, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)))))))⟩,
  ⟨109, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 2) (.leaf 1)) (.leaf 1))) (.leaf 1))) (.leaf 1)))))))⟩,
  ⟨113, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 3 (.leaf 0) (.leaf 1))) (.leaf 1)))))))⟩,
  ⟨127, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 1 5 (.split 3 1 (.leaf 0) (.leaf 1)) (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.leaf 1)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_2_ok : largeGroup3_5_17_2.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17_3 : List WidePrimeBucket := [
  ⟨131, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))))) (.leaf 1)))))))⟩,
  ⟨137, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨139, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))⟩,
  ⟨149, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))))))))⟩,
  ⟨151, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))))))))⟩,
  ⟨157, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.leaf 1))))))))⟩,
  ⟨163, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))))⟩,
  ⟨167, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_3_ok : largeGroup3_5_17_3.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17_4 : List WidePrimeBucket := [
  ⟨173, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.leaf 1)))))))))⟩,
  ⟨179, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.leaf 1)))))))))⟩,
  ⟨181, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 1 5 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 9 (.split 2 3 (.leaf 0) (.leaf 1)) (.leaf 1))))))) (.leaf 1)))))))))⟩,
  ⟨191, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨193, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨197, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨199, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1)))))))))⟩,
  ⟨211, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_4_ok : largeGroup3_5_17_4.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17_5 : List WidePrimeBucket := [
  ⟨223, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1)))))))))))⟩,
  ⟨227, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.split 2 3 (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 1 4 (.split 0 7 (.split 2 2 (.leaf 0) (.split 3 1 (.split 2 3 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)))))))))))⟩,
  ⟨229, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 6 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 1))))))) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)))))))))))⟩,
  ⟨233, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 0 8 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 0 7 (.split 2 2 (.split 1 5 (.leaf 0) (.split 3 1 (.split 1 6 (.leaf 2) (.leaf 1)) (.leaf 1))) (.leaf 1)) (.leaf 1))))))))))))⟩,
  ⟨239, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1)))) (.split 0 8 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1)))))))))))))⟩,
  ⟨241, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.split 2 2 (.leaf 0) (.split 1 5 (.split 3 1 (.split 2 3 (.leaf 2) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.split 2 2 (.split 1 5 (.leaf 0) (.split 0 8 (.leaf 0) (.split 0 9 (.split 3 1 (.split 1 6 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.leaf 1)))))))))))))⟩,
  ⟨251, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.leaf 0) (.split 1 4 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.split 0 8 (.leaf 0) (.split 0 9 (.leaf 0) (.split 3 1 (.leaf 0) (.split 2 3 (.split 0 10 (.leaf 0) (.leaf 1)) (.leaf 1))))) (.split 0 8 (.split 1 6 (.split 3 1 (.leaf 2) (.leaf 1)) (.split 3 1 (.split 2 3 (.leaf 3) (.leaf 1)) (.leaf 1))) (.leaf 1)))))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_5_ok : largeGroup3_5_17_5.all (checkWideBucket [3, 5, 17]) = true := by decide +kernel

private def largeGroup3_5_17 : List WidePrimeBucket := largeGroup3_5_17_0 ++ largeGroup3_5_17_1 ++ largeGroup3_5_17_2 ++ largeGroup3_5_17_3 ++ largeGroup3_5_17_4 ++ largeGroup3_5_17_5

private theorem largeGroup3_5_17_ok : largeGroup3_5_17.all (checkWideBucket [3, 5, 17]) = true := by
  simp [largeGroup3_5_17, List.all_append, largeGroup3_5_17_0_ok, largeGroup3_5_17_1_ok, largeGroup3_5_17_2_ok, largeGroup3_5_17_3_ok, largeGroup3_5_17_4_ok, largeGroup3_5_17_5_ok]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_17_covers : CoversWidePrimes 17 256 largeGroup3_5_17 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_19_bound :
    checkFourthLeafTree [3, 5, 19] 96 (.leaf 0) = true := by decide +kernel

private def largeGroup3_5_19_0 : List WidePrimeBucket := [
  ⟨23, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨29, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.leaf 1)))⟩,
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))⟩,
  ⟨37, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1))))⟩,
  ⟨41, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨43, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 1 (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨47, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 0 6 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1)))) (.leaf 1))) (.leaf 1)))))⟩,
  ⟨53, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.split 3 1 (.split 0 7 (.split 2 2 (.leaf 0) (.leaf 1)) (.split 2 2 (.split 0 8 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)))))) (.split 0 4 (.split 2 1 (.split 1 3 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_19_0_ok : largeGroup3_5_19_0.all (checkWideBucket [3, 5, 19]) = true := by decide +kernel

private def largeGroup3_5_19_1 : List WidePrimeBucket := [
  ⟨59, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))))))⟩,
  ⟨61, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))) (.leaf 1))))))⟩,
  ⟨67, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 2 1 (.leaf 0) (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.leaf 1)))) (.split 2 1 (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 1)) (.split 3 1 (.leaf 0) (.leaf 1)))) (.leaf 1))) (.leaf 1)))))))⟩,
  ⟨71, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))) (.leaf 1)))))))⟩,
  ⟨73, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.split 1 4 (.split 0 7 (.split 3 1 (.leaf 0) (.leaf 1)) (.split 3 1 (.split 0 8 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1))))) (.leaf 1)))))))⟩,
  ⟨79, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.leaf 1)) (.split 1 3 (.split 0 6 (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))))⟩,
  ⟨83, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 3 (.split 0 6 (.leaf 0) (.split 0 7 (.leaf 0) (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 8 (.leaf 0) (.leaf 1)))))) (.leaf 1)))))))))⟩,
  ⟨89, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 1 3 (.leaf 0) (.split 0 6 (.split 1 4 (.split 2 2 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_19_1_ok : largeGroup3_5_19_1.all (checkWideBucket [3, 5, 19]) = true := by decide +kernel

private def largeGroup3_5_19 : List WidePrimeBucket := largeGroup3_5_19_0 ++ largeGroup3_5_19_1

private theorem largeGroup3_5_19_ok : largeGroup3_5_19.all (checkWideBucket [3, 5, 19]) = true := by
  simp [largeGroup3_5_19, List.all_append, largeGroup3_5_19_0_ok, largeGroup3_5_19_1_ok]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_19_covers : CoversWidePrimes 19 96 largeGroup3_5_19 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_23_bound :
    checkFourthLeafTree [3, 5, 23] 50 (.leaf 0) = true := by decide +kernel

private def largeGroup3_5_23_0 : List WidePrimeBucket := [
  ⟨29, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 1 2 (.split 0 4 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 1 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1)))))) (.split 1 2 (.split 0 4 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨37, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))))⟩,
  ⟨41, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1)))) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))⟩,
  ⟨43, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.leaf 1))) (.leaf 1))) (.split 1 3 (.split 2 1 (.leaf 0) (.leaf 1)) (.leaf 1))))))))⟩,
  ⟨47, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 4 (.leaf 0) (.split 2 2 (.leaf 0) (.split 1 5 (.leaf 0) (.leaf 1))))))) (.split 1 3 (.leaf 0) (.split 2 1 (.leaf 0) (.leaf 1)))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_23_0_ok : largeGroup3_5_23_0.all (checkWideBucket [3, 5, 23]) = true := by decide +kernel

private def largeGroup3_5_23 : List WidePrimeBucket := largeGroup3_5_23_0

private theorem largeGroup3_5_23_ok : largeGroup3_5_23.all (checkWideBucket [3, 5, 23]) = true := by
  exact largeGroup3_5_23_0_ok

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_23_covers : CoversWidePrimes 23 50 largeGroup3_5_23 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_5_29_bound :
    checkFourthLeafTree [3, 5, 29] 34 (.leaf 0) = true := by decide +kernel

private def largeGroup3_5_29_0 : List WidePrimeBucket := [
  ⟨31, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 4 (.leaf 0) (.split 0 5 (.split 1 3 (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.leaf 1))) (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1))) (.split 1 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_29_0_ok : largeGroup3_5_29_0.all (checkWideBucket [3, 5, 29]) = true := by decide +kernel

private def largeGroup3_5_29 : List WidePrimeBucket := largeGroup3_5_29_0

private theorem largeGroup3_5_29_ok : largeGroup3_5_29.all (checkWideBucket [3, 5, 29]) = true := by
  exact largeGroup3_5_29_0_ok

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_5_29_covers : CoversWidePrimes 29 34 largeGroup3_5_29 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_7_11_bound :
    checkFourthLeafTree [3, 7, 11] 26 (.leaf 0) = true := by decide +kernel

private def largeGroup3_7_11_0 : List WidePrimeBucket := [
  ⟨13, .split 0 1 (.leaf 0) (.split 0 2 (.split 1 1 (.leaf 0) (.split 2 1 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.split 3 2 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1))))) (.split 1 1 (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))⟩,
  ⟨17, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)))))) (.split 0 3 (.split 2 1 (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1))))⟩,
  ⟨19, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.split 2 1 (.leaf 0) (.split 1 2 (.split 3 1 (.leaf 0) (.split 2 2 (.leaf 0) (.leaf 1))) (.split 3 1 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1)))) (.split 2 1 (.split 0 4 (.split 1 2 (.split 3 1 (.leaf 0) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 1)))))⟩,
  ⟨23, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.split 1 2 (.leaf 0) (.split 3 1 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.leaf 1))) (.leaf 1))) (.split 1 2 (.split 0 5 (.split 3 1 (.split 2 2 (.leaf 0) (.split 2 3 (.leaf 0) (.leaf 1))) (.leaf 1)) (.leaf 1)) (.leaf 1)))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_7_11_0_ok : largeGroup3_7_11_0.all (checkWideBucket [3, 7, 11]) = true := by decide +kernel

private def largeGroup3_7_11 : List WidePrimeBucket := largeGroup3_7_11_0

private theorem largeGroup3_7_11_ok : largeGroup3_7_11.all (checkWideBucket [3, 7, 11]) = true := by
  exact largeGroup3_7_11_0_ok

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_7_11_covers : CoversWidePrimes 11 26 largeGroup3_7_11 := by
  unfold CoversWidePrimes
  decide +kernel

set_option maxRecDepth 6000 in
private theorem largeGroup3_7_13_bound :
    checkFourthLeafTree [3, 7, 13] 19 (.leaf 0) = true := by decide +kernel

private def largeGroup3_7_13_0 : List WidePrimeBucket := [
  ⟨17, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.split 0 4 (.leaf 0) (.split 3 1 (.leaf 0) (.split 1 2 (.leaf 0) (.split 0 5 (.leaf 0) (.leaf 1))))) (.split 0 4 (.split 3 1 (.leaf 0) (.split 1 2 (.split 2 2 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 1))) (.leaf 1))) (.split 3 1 (.split 1 2 (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.leaf 1)) (.leaf 1))) (.leaf 1)) (.leaf 1)))))))⟩,
  ⟨19, .split 0 1 (.leaf 0) (.split 0 2 (.leaf 0) (.split 1 1 (.leaf 0) (.split 0 3 (.leaf 0) (.split 2 1 (.leaf 0) (.split 0 4 (.leaf 0) (.split 1 2 (.leaf 0) (.split 3 1 (.leaf 0) (.split 0 5 (.leaf 0) (.split 0 6 (.split 2 2 (.leaf 0) (.split 1 3 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 1)))) (.split 2 2 (.split 1 3 (.leaf 0) (.split 0 7 (.leaf 0) (.split 3 2 (.leaf 0) (.leaf 1)))) (.split 1 3 (.split 0 7 (.split 3 2 (.leaf 0) (.split 2 3 (.leaf 0) (.split 3 3 (.split 2 4 (.leaf 2) (.leaf 1)) (.leaf 1)))) (.split 3 2 (.split 0 8 (.leaf 0) (.split 2 3 (.leaf 0) (.split 0 9 (.leaf 3) (.leaf 1)))) (.leaf 1))) (.leaf 1))))))))))))⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_7_13_0_ok : largeGroup3_7_13_0.all (checkWideBucket [3, 7, 13]) = true := by decide +kernel

private def largeGroup3_7_13 : List WidePrimeBucket := largeGroup3_7_13_0

private theorem largeGroup3_7_13_ok : largeGroup3_7_13.all (checkWideBucket [3, 7, 13]) = true := by
  exact largeGroup3_7_13_0_ok

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem largeGroup3_7_13_covers : CoversWidePrimes 13 19 largeGroup3_7_13 := by
  unfold CoversWidePrimes
  decide +kernel

private theorem five_prime_floors {p q r s t a b c d e : ℕ}
    (p3 : 3 ≤ p) (pOdd : p % 2 = 1) (qOdd : q % 2 = 1)
    (rOdd : r % 2 = 1) (sOdd : s % 2 = 1)
    (pq : p < q) (qr : q < r) (rs : r < s) (qPrime : q.Prime)
    (high : largeFinalCutoff < t) (ab : 2 < valueRatio [p,q,r,s,t] [a,b,c,d,e]) :
    p = 3 ∧ ((q = 5 ∧ r ≤ 30) ∨ (q = 7 ∧ r ≤ 16)) := by
  have tFloor : 600001 ≤ t := high
  have pEq : p = 3 := by
    by_contra ne
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 5 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 9 ≤ r by omega) (.cons (show 11 ≤ s by omega) (.cons tFloor .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  have qBound : q ≤ 10 := by
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 11 ≤ q by omega)
      (.cons (show 13 ≤ r by omega) (.cons (show 15 ≤ s by omega) (.cons tFloor .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  have qNot9 : q ≠ 9 := by intro eq; subst q; exact (by decide : ¬ Nat.Prime 9) qPrime
  refine ⟨pEq, ?_⟩
  rcases (show q = 5 ∨ q = 7 by omega) with q5 | q7
  · refine Or.inl ⟨q5, ?_⟩
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 5 ≤ q by omega)
      (.cons (show 31 ≤ r by omega) (.cons (show 33 ≤ s by omega) (.cons tFloor .nil)))))
      (by decide +kernel) (by decide +kernel) ab
  · refine Or.inr ⟨q7, ?_⟩
    by_contra! late
    exact excludes_floors (ps := [p,q,r,s,t]) (es := [a,b,c,d,e]) rfl
      (.cons (show 3 ≤ p by omega) (.cons (show 7 ≤ q by omega)
      (.cons (show 17 ≤ r by omega) (.cons (show 19 ≤ s by omega) (.cons tFloor .nil)))))
      (by decide +kernel) (by decide +kernel) ab

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fifth_case {p q r s t a b c d e : ℕ}
    (sorted : List.Pairwise (· < ·) [p,q,r,s,t])
    (valid : ∀ u ∈ [p,q,r,s,t], Nat.Prime u)
    (odd : ∀ u ∈ [p,q,r,s,t], u % 2 = 1)
    (positive : ∀ u ∈ [a,b,c,d,e], 0 < u)
    (abund : Abundant (primeValue [p,q,r,s,t] [a,b,c,d,e]))
    (prim : ∀ u ∈ (primeValue [p,q,r,s,t] [a,b,c,d,e]).properDivisors, ¬ Abundant u)
    (high : largeFinalCutoff < t) :
    HasHalfSum (primeValue [p,q,r,s,t] [a,b,c,d,e]) := by
  have nodup : ([p,q,r,s,t] : List ℕ).Nodup := sorted.imp (fun h => ne_of_lt h)
  have ab := (abundance_ratio_iff nodup valid [a,b,c,d,e]).mp abund
  have pOdd := odd p (by simp)
  have p2 := (valid p (by simp)).two_le
  have pq : p < q := (List.pairwise_cons.mp sorted).1 _ (by simp)
  have tail := (List.pairwise_cons.mp sorted).2
  have inner := (List.pairwise_cons.mp tail).2
  have qr : q < r := (List.pairwise_cons.mp tail).1 _ (by simp)
  have rs : r < s := (List.pairwise_cons.mp inner).1 _ (by simp)
  have qPrime := valid q (by simp)
  have rPrime := valid r (by simp)
  have sPrime := valid s (by simp)
  have tPrime := valid t (by simp)
  have ePos := positive e (by simp)
  have dPos := positive d (by simp)
  obtain ⟨rfl, shapes⟩ := five_prime_floors (by omega) pOdd (odd q (by simp))
    (odd r (by simp)) (odd s (by simp)) pq qr rs qPrime high ab
  have fourNodup : ([3,q,r,s] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r,s] ++ [t]).Nodup from nodup)).1
  have threeNodup : ([3,q,r] : List ℕ).Nodup := (List.nodup_append.mp
    (show ([3,q,r] ++ [s]).Nodup from fourNodup)).1
  have firstThree : ∀ u ∈ [3,q,r], Nat.Prime u := fun u h =>
    valid u (List.mem_append_left [s,t] h)
  have firstFour : ∀ u ∈ [3,q,r,s], Nat.Prime u := fun u h =>
    valid u (List.mem_append_left [t] h)
  have lastNew : t ∉ ([3,q,r,s] : List ℕ) := by
    have disjoint := (List.nodup_append.mp (show ([3,q,r,s] ++ [t]).Nodup from nodup)).2.2
    exact fun member => disjoint t member t (by simp) rfl
  have positive3 : ∀ u ∈ [a,b,c], 0 < u := fun u h => positive u (List.mem_append_left [d,e] h)
  have positive4 : ∀ u ∈ [a,b,c,d], 0 < u := fun u h => positive u (List.mem_append_left [e] h)
  have valueRatio3 :
      valueRatio [3,q,r,s,t] [a,b,c,d,e] = valueRatio [3,q,r] [a,b,c] * primeRatio s d * primeRatio t e := by
    simp [valueRatio, mul_assoc]
  have valueRatio4 :
      valueRatio [3,q,r,s,t] [a,b,c,d,e] = valueRatio [3,q,r,s] [a,b,c,d] * primeRatio t e :=
    append_valueRatio (ps := [3,q,r,s]) (es := [a,b,c,d]) rfl t e
  have value3 :
      primeValue [3,q,r,s,t] [a,b,c,d,e] = primeValue [3,q,r] [a,b,c] * (s^d * t^e) := by
    simp [primeValue, mul_assoc]
  have value4 :
      primeValue [3,q,r,s,t] [a,b,c,d,e] = primeValue [3,q,r,s] [a,b,c,d] * t^e :=
    append_primeValue (ps := [3,q,r,s]) (es := [a,b,c,d]) rfl t e
  have finish {limit : ℕ} {tree : RangeTree} {buckets : List WidePrimeBucket}
      (boundPos : 1 ≤ limit) (boundChecked : checkFourthLeafTree [3,q,r] limit tree = true)
      (allChecked : buckets.all (checkWideBucket [3,q,r]) = true)
      (covers : CoversWidePrimes r limit buckets) :
      HasHalfSum (primeValue [3,q,r,s,t] [a,b,c,d,e]) := by
    have sLimit := fourthPrime_le (ps := [3,q,r]) (es := [a,b,c]) (p := s) (q := t)
      (e := d) (f := e) threeNodup firstThree (fits_initial rfl positive3)
      sPrime tPrime dPos high boundPos (valueRatio3 ▸ ab) (value3 ▸ prim) boundChecked
    rw [value4]
    exact checkedWideBucket_of_prime (ps := [3,q,r]) (es := [a,b,c,d]) (p := s) (q := t)
      (e := e) fourNodup firstFour
      (fits_initial rfl positive4) tPrime lastNew ePos high
      (valueRatio4 ▸ ab) (value4 ▸ prim) allChecked covers rs sLimit
  rcases shapes with ⟨rfl, limit⟩ | ⟨rfl, limit⟩
  · have choices : r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finish (by decide) largeGroup3_5_7_bound largeGroup3_5_7_ok largeGroup3_5_7_covers
    · exact finish (by decide) largeGroup3_5_11_bound largeGroup3_5_11_ok largeGroup3_5_11_covers
    · exact finish (by decide) largeGroup3_5_13_bound largeGroup3_5_13_ok largeGroup3_5_13_covers
    · exact finish (by decide) largeGroup3_5_17_bound largeGroup3_5_17_ok largeGroup3_5_17_covers
    · exact finish (by decide) largeGroup3_5_19_bound largeGroup3_5_19_ok largeGroup3_5_19_covers
    · exact finish (by decide) largeGroup3_5_23_bound largeGroup3_5_23_ok largeGroup3_5_23_covers
    · exact finish (by decide) largeGroup3_5_29_bound largeGroup3_5_29_ok largeGroup3_5_29_covers
  · have choices : r = 11 ∨ r = 13 := by
      interval_cases r <;> (try norm_num at rPrime) <;> norm_num
    rcases choices with rfl | rfl
    · exact finish (by decide) largeGroup3_7_11_bound largeGroup3_7_11_ok largeGroup3_7_11_covers
    · exact finish (by decide) largeGroup3_7_13_bound largeGroup3_7_13_ok largeGroup3_7_13_covers

private theorem list_length_five {xs : List ℕ} (h : xs.length = 5) :
    ∃ p q r s t, xs = [p,q,r,s,t] := by
  rcases xs with _ | ⟨p, rest⟩
  · simp at h
  rcases rest with _ | ⟨q, rest⟩
  · simp at h
  rcases rest with _ | ⟨r, rest⟩
  · simp at h
  rcases rest with _ | ⟨s, rest⟩
  · simp at h
  rcases rest with _ | ⟨t, rest⟩
  · simp at h
  have nil : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
  exact ⟨p,q,r,s,t,by simp [nil]⟩

private theorem half_large_final_five_primes {n : ℕ} (nOdd : Odd n)
    (abund : Abundant n) (prim : ∀ d ∈ n.properDivisors, ¬ Abundant d)
    (five : n.primeFactors.card = 5) (hasLarge : ∃ p ∈ n.primeFactors, largeFinalCutoff < p) :
    HasHalfSum n := by
  let ps := n.primeFactors.sort
  have representation : primeValue ps (ps.map n.factorization) = n := by
    rw [primeValue_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
      Finset.sort_toFinset, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self nOdd.pos.ne'
  have valid : ∀ p ∈ ps, Nat.Prime p :=
    fun p h => Nat.prime_of_mem_primeFactors (by simpa [ps] using h)
  have divides : ∀ p ∈ ps, p ∣ n :=
    fun p h => Nat.dvd_of_mem_primeFactors (by simpa [ps] using h)
  have odd : ∀ p ∈ ps, p % 2 = 1 := by
    intro p member
    have ne : p ≠ 2 := by
      rintro rfl
      have oddRem := Nat.odd_iff.mp nOdd
      have evenRem := Nat.mod_eq_zero_of_dvd (divides 2 member)
      omega
    exact Nat.odd_iff.mp ((valid p member).odd_of_ne_two ne)
  have positive : ∀ e ∈ ps.map n.factorization, 0 < e := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (valid p hp).factorization_pos_of_dvd nOdd.pos.ne' (divides p hp)
  have sorted : List.Pairwise (· < ·) ps :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  have length : ps.length = 5 := by simpa [ps] using five
  obtain ⟨p,q,r,s,t,shape⟩ := list_length_five length
  obtain ⟨big, member, high⟩ := hasLarge
  have listed : big ∈ ps := by simpa [ps] using member
  rw [shape] at representation sorted valid odd positive listed
  have bound : big ≤ t := by
    have cross := (List.pairwise_append.mp (show
      List.Pairwise (· < ·) ([p,q,r,s] ++ [t]) from sorted)).2.2
    rcases List.mem_append.mp (show big ∈ [p,q,r,s] ++ [t] from listed) with first | last
    · exact (cross big first t (by simp)).le
    · have eq : big = t := by simpa using last
      exact eq.le
  rw [← representation] at abund prim ⊢
  exact fifth_case sorted valid odd positive abund prim (high.trans_le bound)

end PrimitiveAbundant

namespace OMA.R_mo_516513_R2

open OMA.S_mo_516513

/-- At least five distinct prime factors, including three.
    If there are exactly five, their maximum is at most 600000. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    5 ≤ n.primeFactors.card → 3 ∣ n →
    (6 ≤ n.primeFactors.card ∨ ∀ p ∈ n.primeFactors, p ≤ 600000) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- At least five distinct prime factors, with three absent.
    If there are exactly five, their maximum is at most 600000. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
    (6 ≤ n.primeFactors.card ∨ ∀ p ∈ n.primeFactors, p ≤ 600000) →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_516513.main := by
  intro divisible others n odd abundant primitive
  by_cases small : n.primeFactors.card ≤ 4
  · exact PrimitiveAbundant.half_small_prime_support odd abundant primitive small
  · have many : 5 ≤ n.primeFactors.card := by omega
    by_cases eliminate : n.primeFactors.card = 5 ∧ ∃ p ∈ n.primeFactors, 600000 < p
    · exact PrimitiveAbundant.half_large_final_five_primes odd abundant primitive
        eliminate.1 eliminate.2
    · have residual : 6 ≤ n.primeFactors.card ∨ ∀ p ∈ n.primeFactors, p ≤ 600000 := by
        by_cases six : 6 ≤ n.primeFactors.card
        · exact Or.inl six
        · refine Or.inr (fun p member => ?_)
          by_contra! large
          exact eliminate ⟨by omega, p, member, large⟩
      by_cases three : 3 ∣ n
      · exact divisible n odd abundant primitive many three residual
      · exact others n odd abundant primitive many three residual

end OMA.R_mo_516513_R2
