import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1

-- Credit: @altock
/-! Every eligible n has a squarefree difference among n-2, n-4, ..., n-128.
   For n = 6u+3 each difference is 6y+r with r = 1 or 5. Since p² = 1 mod 6
   for primes p > 3, the differences divisible by p² occur exactly at
   y = r*(p²-1)/6 mod p². Each bitmask represents those positions in a block.
   We include every integer 6k+5 and 6k+7 up to the bound, including composites.
   Extra marks are harmless when the intersection of the seven masks is empty. -/

namespace MP11

def stripe (q : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let s := stripe q k
    s ||| (s <<< (q * 2^k))
def localMask (lo w q residue : Nat) : Nat :=
  let start := (residue + q - lo%q)%q
  if start ≥ w then 0 else
    let cnt := (w-1-start)/q + 1
    let k := Nat.log2 (2*cnt-1)
    (stripe q k) <<< start
def addQ (lo w r p acc : Nat) : Nat :=
  let q := p*p
  let residue := r*((q-1)/6)
  let start := (residue + q - lo%q)%q
  if start ≥ w then acc else acc ||| localMask lo w q residue
def full (lo w r : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1,x =>
    let x := addQ lo w r (6*k+5) x
    let x := addQ lo w r (6*k+7) x
    full lo w r k x
def check (lo b : Nat) : Bool :=
  let s := full lo (b+32) 1 5462 0
  let t := full lo (b+32) 5 5462 0
  let survivors := (s >>> 32) &&& (t >>> 31) &&& (s >>> 31) &&& (t >>> 29) &&& (s >>> 27) &&& (t >>> 21) &&& (s >>> 11)
  (survivors &&& ((1 <<< b)-1)) == 0

private theorem stripe_mark (q k j : ℕ) (hj : j < 2^k) :
    (stripe q k).testBit (q*j) = true := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [this, stripe]
  | succ k ih =>
    simp only [stripe, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2^k
    · exact Or.inl (ih j h)
    · right
      have hj' : j - 2^k < 2^k := by rw [pow_succ] at hj; omega
      have hh : q * 2^k ≤ q*j := Nat.mul_le_mul_left q (by omega)
      simpa [Nat.testBit_shiftLeft, hh, ← Nat.mul_sub] using ih (j - 2^k) hj'

private theorem local_mark {lo w q r z : ℕ} (hq : 0 < q) (hz : z < w)
    (hm : lo + z ≡ r [MOD q]) : (localMask lo w q r).testBit z = true := by
  let s := (r + q - lo%q)%q
  have hzmod : z % q = s := by
    have h : z + lo%q ≡ r + q - lo%q + lo%q [MOD q] := by
      change _ % q = _ % q
      rw [Nat.sub_add_cancel (by have := Nat.mod_lt lo hq; omega : lo%q ≤ r+q)]
      simpa [Nat.ModEq, Nat.add_mod_mod, Nat.add_comm] using hm
    exact Nat.ModEq.add_right_cancel' _ h
  have hparts := Nat.mod_add_div z q
  rw [hzmod] at hparts
  have hs : s < w := by omega
  have hs' : s ≤ z := by omega
  let cnt := (w-1-s)/q + 1
  have hj : z/q < cnt := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hq).2
    rw [Nat.mul_comm]
    omega
  have hc : 0 < cnt := Nat.zero_lt_succ _
  have he := (Nat.log2_lt (by omega : 2*cnt-1 ≠ 0)).1
    (Nat.lt_succ_self (2*cnt-1).log2)
  rw [pow_succ] at he
  have hmark := stripe_mark q (2*cnt-1).log2 (z/q) (by omega)
  change (if s ≥ w then 0 else stripe q (2*cnt-1).log2 <<< s).testBit z = true
  rw [if_neg (by omega), Nat.testBit_shiftLeft, decide_eq_true hs', Bool.true_and,
      show z-s = q * (z/q) by omega]
  exact hmark

private theorem addQ_eq (lo w r p acc : ℕ) : addQ lo w r p acc =
    acc ||| localMask lo w (p*p) (r*((p*p-1)/6)) := by
  simp only [addQ, localMask]
  split <;> simp_all

private theorem full_keep {lo w r k acc z : ℕ} (h : acc.testBit z = true) :
    (full lo w r k acc).testBit z = true := by
  induction k generalizing acc with
  | zero => exact h
  | succ k ih =>
    apply ih
    simp [addQ_eq, Nat.testBit_or, h]

private theorem full_mark {lo w r k v p z acc : ℕ} (hv : v < k)
    (hp : p = 6*v+5 ∨ p = 6*v+7)
    (h : (localMask lo w (p*p) (r*((p*p-1)/6))).testBit z = true) :
    (full lo w r k acc).testBit z = true := by
  induction k generalizing acc with
  | zero => omega
  | succ k ih =>
    change (full lo w r k _).testBit z = true
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | rfl
    · exact ih hlt
    · apply full_keep
      rcases hp with rfl | rfl <;> simp [addQ_eq, Nat.testBit_or, h]


private theorem prime_mark {lo w r z p : ℕ} (hr : r < 6) (hz : z < w)
    (hp : p.Prime) (hl : 3 < p) (hu : p < 32768)
    (hd : p*p ∣ 6*(lo+z)+r) : (full lo w r 5462 0).testBit z = true := by
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have hp6 : p%6 = 1 ∨ p%6 = 5 := by omega
  have hidx : ∃ v < 5462, p = 6*v+5 ∨ p = 6*v+7 := by
    rcases hp6 with h | h
    · exact ⟨p/6-1, by omega, Or.inr (by omega)⟩
    · exact ⟨p/6, by omega, Or.inl (by omega)⟩
  obtain ⟨v,hv,hpv⟩ := hidx
  apply full_mark hv hpv
  apply local_mark (by positivity) hz
  obtain ⟨c,hc⟩ := hd
  have hq : (p*p)%6=1 := by
    rw [Nat.mul_mod]; rcases hp6 with h | h <;> rw [h]
  have hcr : c%6=r := by
    have he := congrArg (· % 6) hc
    simpa [Nat.add_mod, Nat.mul_mod (p*p) c, hq, Nat.mod_eq_of_lt hr] using he.symm
  have ec : c = 6*(c/6)+r := by omega
  have eq : p*p = 6*((p*p-1)/6)+1 := by omega
  have hqr : (p*p)*r = 6*(r*((p*p-1)/6))+r := by
    calc
      _ = (6*((p*p-1)/6)+1)*r := congrArg (· * r) eq
      _ = _ := by ring
  have hprod : 6*(lo+z)+r = 6*((p*p)*(c/6)+r*((p*p-1)/6))+r := by
    calc
      _ = (p*p)*c := hc
      _ = (p*p)*(6*(c/6)+r) := congrArg ((p*p) * ·) ec
      _ = 6*((p*p)*(c/6)) + (p*p)*r := by ring
      _ = _ := by rw [hqr]; ring
  have hsum : lo+z = (p*p)*(c/6)+r*((p*p-1)/6) := by omega
  simp [hsum, Nat.ModEq]

private theorem excluded {n lo j b : ℕ} (hj : j < b) (hrep : n = 6*(lo+32+j)+3)
    (hn : n ≤ 2^30) (hok : check lo b = true)
    (p : Fin 7 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) : False := by
  have mark (i : Fin 7) (r t : ℕ) (hr : r = 1 ∨ r = 5) (ht : t ≤ 32)
      (hoff : 6*t+r+2^(i.val+1) = 195) :
      (full lo (b+32) r 5462 0).testBit (t+j) = true := by
    obtain ⟨hpr,hlarge,hd⟩ := hp i
    have hpos := Nat.two_pow_pos (i.val+1)
    have hx : n-2^(i.val+1) = 6*(lo+(t+j))+r := by omega
    have hdiff : 0 < n-2^(i.val+1) := by omega
    have hle := Nat.le_of_dvd hdiff hd
    have hu : p i < 32768 := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left h 2
      norm_num at hsq hn
      omega
    exact prime_mark (by omega) (by omega) hpr hlarge hu (by simpa only [← pow_two, ← hx] using hd)
  have hmask : ((1 <<< b)-1 : ℕ).testBit j = true := by
    simpa [Nat.shiftLeft_eq] using (show decide (j < b) = true from decide_eq_true hj)
  have hb := congrArg (fun m : ℕ => m.testBit j) (beq_iff_eq.mp hok)
  simp only [Nat.testBit_and, Nat.testBit_shiftRight,
    mark 0 1 32 (by decide) (by decide) (by decide),
    mark 1 5 31 (by decide) (by decide) (by decide),
    mark 2 1 31 (by decide) (by decide) (by decide),
    mark 3 5 29 (by decide) (by decide) (by decide),
    mark 4 1 27 (by decide) (by decide) (by decide),
    mark 5 5 21 (by decide) (by decide) (by decide),
    mark 6 1 11 (by decide) (by decide) (by decide), hmask,
    Bool.true_and, Nat.zero_testBit] at hb
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan0 : ((List.range 8).all fun j => check ((0+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan8 : ((List.range 8).all fun j => check ((8+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan16 : ((List.range 8).all fun j => check ((16+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan24 : ((List.range 8).all fun j => check ((24+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan32 : ((List.range 8).all fun j => check ((32+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan40 : ((List.range 8).all fun j => check ((40+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan48 : ((List.range 8).all fun j => check ((48+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan56 : ((List.range 8).all fun j => check ((56+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan64 : ((List.range 8).all fun j => check ((64+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan72 : ((List.range 8).all fun j => check ((72+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan80 : ((List.range 8).all fun j => check ((80+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan88 : ((List.range 8).all fun j => check ((88+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan96 : ((List.range 8).all fun j => check ((96+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan104 : ((List.range 8).all fun j => check ((104+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan112 : ((List.range 8).all fun j => check ((112+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan120 : ((List.range 8).all fun j => check ((120+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan128 : ((List.range 8).all fun j => check ((128+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan136 : ((List.range 8).all fun j => check ((136+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan144 : ((List.range 8).all fun j => check ((144+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan152 : ((List.range 8).all fun j => check ((152+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan160 : ((List.range 8).all fun j => check ((160+j)*1048576) 1048576) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem scan168 : ((List.range 3).all fun j => check ((168+j)*1048576) 1048576) = true := by decide +kernel


private theorem allBlocks (k : ℕ) (hk : k < 171) : check (k*1048576) 1048576 = true := by
  have take (base size : ℕ) (h : ((List.range size).all fun j =>
      check ((base+j)*1048576) 1048576) = true) (hlo : base ≤ k)
      (hhi : k < base+size) : check (k*1048576) 1048576 = true := by
    have he := List.all_eq_true.mp h (k-base) (List.mem_range.mpr (by omega))
    simpa only [show base+(k-base)=k by omega] using he
  by_cases h0 : k < 8
  · exact take 0 8 scan0 (by omega) (by omega)
  by_cases h8 : k < 16
  · exact take 8 8 scan8 (by omega) (by omega)
  by_cases h16 : k < 24
  · exact take 16 8 scan16 (by omega) (by omega)
  by_cases h24 : k < 32
  · exact take 24 8 scan24 (by omega) (by omega)
  by_cases h32 : k < 40
  · exact take 32 8 scan32 (by omega) (by omega)
  by_cases h40 : k < 48
  · exact take 40 8 scan40 (by omega) (by omega)
  by_cases h48 : k < 56
  · exact take 48 8 scan48 (by omega) (by omega)
  by_cases h56 : k < 64
  · exact take 56 8 scan56 (by omega) (by omega)
  by_cases h64 : k < 72
  · exact take 64 8 scan64 (by omega) (by omega)
  by_cases h72 : k < 80
  · exact take 72 8 scan72 (by omega) (by omega)
  by_cases h80 : k < 88
  · exact take 80 8 scan80 (by omega) (by omega)
  by_cases h88 : k < 96
  · exact take 88 8 scan88 (by omega) (by omega)
  by_cases h96 : k < 104
  · exact take 96 8 scan96 (by omega) (by omega)
  by_cases h104 : k < 112
  · exact take 104 8 scan104 (by omega) (by omega)
  by_cases h112 : k < 120
  · exact take 112 8 scan112 (by omega) (by omega)
  by_cases h120 : k < 128
  · exact take 120 8 scan120 (by omega) (by omega)
  by_cases h128 : k < 136
  · exact take 128 8 scan128 (by omega) (by omega)
  by_cases h136 : k < 144
  · exact take 136 8 scan136 (by omega) (by omega)
  by_cases h144 : k < 152
  · exact take 144 8 scan144 (by omega) (by omega)
  by_cases h152 : k < 160
  · exact take 152 8 scan152 (by omega) (by omega)
  by_cases h160 : k < 168
  · exact take 160 8 scan160 (by omega) (by omega)
  exact take 168 3 scan168 (by omega) (by omega)


private theorem noSeven {n : ℕ} (hodd : Odd n) (hlo : 2^13 < n) (hhi : n ≤ 2^30) (hthree : 3 ∣ n)
    (p : Fin 7 → ℕ) (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ (p i)^2 ∣ n-2^(i.val+1)) : False := by
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨d, hd⟩ := hthree
  have bounds : 8192 < n ∧ n ≤ 1073741824 := ⟨hlo,hhi⟩
  let k := (n/6-32)/1048576
  let j := (n/6-32)%1048576
  have hj : j < 1048576 := Nat.mod_lt _ (by decide)
  have hk : k < 171 := by dsimp [k]; omega
  have hrep : n = 6*(k*1048576+32+j)+3 := by dsimp [j,k]; omega
  exact excluded hj hrep hhi (allBlocks k hk) p hp

/-- For odd multiples of three in this range, one of the first seven shifts is squarefree. -/
theorem squarefree_shift {n : ℕ} (hodd : Odd n) (hlo : 2^13 < n) (hhi : n ≤ 2^30)
    (hthree : 3 ∣ n) : ∃ i : Fin 7, Squarefree (n-2^(i.val+1)) := by
  by_contra! bad
  have witness (i : Fin 7) : ∃ q : ℕ, q.Prime ∧ q^2 ∣ n-2^(i.val+1) := by
    have h := bad i
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    simpa only [pow_two] using h
  choose p hp hd using witness
  apply noSeven hodd hlo hhi hthree p
  intro i
  refine ⟨hp i, ?_, hd i⟩
  have hshift : 2^(i.val+1) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i.val+1 ≤ 13)).trans hlo.le
  have hdiv := (dvd_pow_self (p i) (by decide : 2 ≠ 0)).trans (hd i)
  have h2 : p i ≠ 2 := by
    intro he
    rw [he] at hdiv
    have hh := Nat.dvd_add hdiv (dvd_pow_self 2 (Nat.succ_ne_zero i.val))
    rw [Nat.sub_add_cancel hshift] at hh
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hh)
  have h3 : p i ≠ 3 := by
    intro he
    rw [he] at hdiv
    have hh := Nat.dvd_sub hthree hdiv
    rw [Nat.sub_sub_self hshift] at hh
    exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have := (hp i).two_le
  omega

end MP11

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H1 := by
  intro n hodd hlo hhi hthree p _ hp
  obtain ⟨i, hs⟩ := MP11.squarefree_shift hodd hlo hhi hthree
  let j : Fin 13 := ⟨i.val, by omega⟩
  exact (Nat.squarefree_iff_prime_squarefree.mp hs (p j) (hp j).1)
    (by simpa only [← pow_two] using (hp j).2.2.2)
