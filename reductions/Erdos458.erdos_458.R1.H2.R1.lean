import OMAReductions.R_Erdos458_erdos_458_R1
import Mathlib

/-!
# Prime squares and crowded gaps in Erdős 458

In a prime gap the exponential of its von Mangoldt mass is an integer:
multiply the least prime factors of all the prime powers in the gap.
Two distinct prime squares already give a product exceeding the lower
endpoint. This separates a necessary weak form of Brocard's conjecture.
Bertrand's postulate and exact finite arithmetic eliminate every remaining
gap containing at most two prime powers.
-/

namespace Erdos458Weight
open Finset

/-- Binary exponentiation keeps all intermediate residues reduced. -/
private def fast {M : Type} [Monoid M] (a : M) : ℕ→ℕ→M
  | 0,_ => 1
  | k+1,n =>
    let h := fast a k (n/2)
    h*h*(if n%2=1 then a else 1)

private theorem fast_eq {M : Type} [Monoid M] (a : M) (k n : ℕ) (bound : n<2^k) :
    fast a k n=a^n := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at bound;have eq : n=0 := by omega
            simp [fast,eq]
  | succ k ih =>
    rw [pow_succ] at bound
    have small : n/2<2^k := by omega
    simp only [fast,ih _ small,←pow_add]
    split_ifs with odd
    · rw [←pow_succ];congr 1;omega
    · rw [mul_one];congr 1;omega

/-- A Lucas primality certificate with the factorization of p-1 supplied. -/
private structure PrimeCert where
  p : ℕ
  base : ℕ
  factors : List ℕ

private def PrimeCert.valid (w : PrimeCert) : Bool :=
  decide (1<w.p ∧ w.p<2^44 ∧ w.factors.prod=w.p-1) &&
  w.factors.all (fun r=>decide r.Prime) &&
  decide (fast (w.base:ZMod w.p) 44 (w.p-1)=1) &&
  w.factors.all (fun r=>decide (fast (w.base:ZMod w.p) 44 ((w.p-1)/r)≠1))

private theorem PrimeCert.sound (w : PrimeCert) (ok : w.valid=true) : w.p.Prime := by
  simp only [PrimeCert.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_,bound,prod⟩,primes⟩,fermat⟩,tests⟩ := ok
  have small : w.p-1<2^44 := by omega
  apply lucas_primality w.p (w.base:ZMod w.p)
  · rwa [fast_eq _ _ _ small] at fermat
  · intro q prime div
    rw [←prod] at div
    obtain ⟨r,mem,dv⟩ := (Nat.prime_iff.mp prime).exists_mem_multiset_dvd (s:=(w.factors:Multiset ℕ)) (by simpa using div)
    have hr := primes r mem
    have same := (Nat.prime_dvd_prime_iff_eq prime hr).1 dv
    subst r
    have t := tests q mem
    rwa [fast_eq _ _ _ ((Nat.div_le_self ..).trans_lt small)] at t

/-- Each listed prime extends the certified interval of starting points. -/
private def covers : ℕ→List PrimeCert→Bool
  | a,[] => decide (2^41≤a)
  | a,w::ws => w.valid && decide (a<w.p ∧ (w.p-1)^41<a^42) && covers w.p ws

private theorem chain {a b : ℕ} (gap : ∀ n∈Ioc a b,¬n.Prime)
    (short : b<2*a) (low : ℕ) (ws : List PrimeCert) (ok : covers low ws=true) (start : low≤a) :
    b^41<a^42 := by
  induction ws generalizing low with
  | nil =>
    have bound : 2^41≤low := of_decide_eq_true ok
    calc b^41 < (2*a)^41 := Nat.pow_lt_pow_left short (by decide)
         _ = 2^41*a^41 := mul_pow .. 
         _ ≤ a*a^41 := Nat.mul_le_mul_right _ (bound.trans start)
         _ = a^42 := by ring
  | cons w ws ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases h : w.p≤a
    · exact ih _ ok.2 h
    · have endLt : b<w.p := lt_of_not_ge (fun l=>gap w.p (mem_Ioc.mpr ⟨lt_of_not_ge h,l⟩) (w.sound ok.1.1))
      exact ((Nat.pow_le_pow_left (by omega : b≤w.p-1) 41).trans_lt ok.1.2.2).trans_le (Nat.pow_le_pow_left start 42)

private def primeChain : List PrimeCert := [
  ⟨59,2,[2,29]⟩,
  ⟨61,2,[2,2,3,5]⟩,
  ⟨67,2,[2,3,11]⟩,
  ⟨73,5,[2,2,2,3,3]⟩,
  ⟨79,3,[2,3,13]⟩,
  ⟨83,2,[2,41]⟩,
  ⟨89,3,[2,2,2,11]⟩,
  ⟨97,5,[2,2,2,2,2,3]⟩,
  ⟨109,6,[2,2,3,3,3]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨127,3,[2,3,3,7]⟩,
  ⟨139,2,[2,3,23]⟩,
  ⟨157,5,[2,2,3,13]⟩,
  ⟨173,2,[2,2,43]⟩,
  ⟨197,2,[2,2,7,7]⟩,
  ⟨223,3,[2,3,37]⟩,
  ⟨251,6,[2,5,5,5]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨317,2,[2,2,79]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨409,21,[2,2,2,3,17]⟩,
  ⟨467,2,[2,233]⟩,
  ⟨541,2,[2,2,3,3,3,5]⟩,
  ⟨631,3,[2,3,3,5,7]⟩,
  ⟨739,3,[2,3,3,41]⟩,
  ⟨863,5,[2,431]⟩,
  ⟨1013,3,[2,2,11,23]⟩,
  ⟨1193,3,[2,2,2,149]⟩,
  ⟨1409,3,[2,2,2,2,2,2,2,11]⟩,
  ⟨1669,2,[2,2,3,139]⟩,
  ⟨1999,3,[2,3,3,3,37]⟩,
  ⟨2399,11,[2,11,109]⟩,
  ⟨2897,3,[2,2,2,2,181]⟩,
  ⟨3517,2,[2,2,3,293]⟩,
  ⟨4289,3,[2,2,2,2,2,2,67]⟩,
  ⟨5237,3,[2,2,7,11,17]⟩,
  ⟨6451,3,[2,3,5,5,43]⟩,
  ⟨7951,6,[2,3,5,5,53]⟩,
  ⟨9883,2,[2,3,3,3,3,61]⟩,
  ⟨12343,7,[2,3,11,11,17]⟩,
  ⟨15511,3,[2,3,5,11,47]⟩,
  ⟨19609,13,[2,2,2,3,19,43]⟩,
  ⟨24923,2,[2,17,733]⟩,
  ⟨31883,2,[2,19,839]⟩,
  ⟨41051,2,[2,5,5,821]⟩,
  ⟨53173,18,[2,2,3,3,7,211]⟩,
  ⟨69317,3,[2,2,13,31,43]⟩,
  ⟨90971,2,[2,5,11,827]⟩,
  ⟨120157,2,[2,2,3,17,19,31]⟩,
  ⟨159811,11,[2,3,5,7,761]⟩,
  ⟨214033,5,[2,2,2,2,3,7,7,7,13]⟩,
  ⟨288697,10,[2,2,2,3,23,523]⟩,
  ⟨392299,2,[2,3,151,433]⟩,
  ⟨537041,3,[2,2,2,2,5,7,7,137]⟩,
  ⟨740897,3,[2,2,2,2,2,13,13,137]⟩,
  ⟨1030201,11,[2,2,2,3,5,5,17,101]⟩,
  ⟨1444007,5,[2,739,977]⟩,
  ⟨2040791,7,[2,5,19,23,467]⟩,
  ⟨2908673,5,[2,2,2,2,2,2,2,2,2,13,19,23]⟩,
  ⟨4181633,3,[2,2,2,2,2,2,2,7,13,359]⟩,
  ⟨6065093,2,[2,2,11,307,449]⟩,
  ⟨8877097,5,[2,2,2,3,3,139,887]⟩,
  ⟨13114159,3,[2,3,73,79,379]⟩,
  ⟨19558807,3,[2,3,17,337,569]⟩,
  ⟨29456369,3,[2,2,2,2,41,83,541]⟩,
  ⟨44807837,2,[2,2,191,223,263]⟩,
  ⟨68860801,17,[2,2,2,2,2,2,2,3,3,3,5,5,797]⟩,
  ⟨106940461,2,[2,2,3,5,11,311,521]⟩,
  ⟨167870623,3,[2,3,181,331,467]⟩,
  ⟨266430121,7,[2,2,2,3,5,11,17,31,383]⟩,
  ⟨427646861,3,[2,2,5,31,733,941]⟩,
  ⟨694383631,7,[2,3,5,197,293,401]⟩,
  ⟨1140901477,2,[2,2,3,11,13,23,137,211]⟩,
  ⟨1897389121,7,[2,2,2,2,2,2,3,5,11,353,509]⟩,
  ⟨3194867873,3,[2,2,2,2,2,7,83,239,719]⟩,
  ⟨5448397907,2,[2,7,7,7,89,233,383]⟩,
  ⟨9413232221,2,[2,2,5,7,7,113,167,509]⟩,
  ⟨16481649913,5,[2,2,2,3,7,13,43,223,787]⟩,
  ⟨29254709389,6,[2,2,3,59,101,569,719]⟩,
  ⟨52658544583,6,[2,3,3,3,7,17,71,211,547]⟩,
  ⟨96154160777,3,[2,2,2,19,19,47,67,97,109]⟩,
  ⟨178174417231,12,[2,3,3,3,5,37,79,401,563]⟩,
  ⟨335163106151,11,[2,5,5,61,229,541,887]⟩,
  ⟨640265373929,3,[2,2,2,71,101,113,283,349]⟩,
  ⟨1242567572321,3,[2,2,2,2,2,5,19,37,149,151,491]⟩,
  ⟨2450774937151,6,[2,3,3,5,5,23,53,127,127,277]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked_chain : covers 53 primeChain=true := by decide +kernel

/-- Bertrand's postulate at large arguments and a certified chain of primes
give a uniform power bound for every gap starting at or beyond 53. -/
theorem gap_power {a b : ℕ} (start : 53≤a) (gap : ∀ n∈Ioc a b,¬n.Prime) : b^41<a^42 := by
  obtain ⟨z,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  exact chain gap (lt_of_not_ge (fun h=>gap z (mem_Ioc.mpr ⟨lo,hi.trans h⟩) pr)) 53 primeChain checked_chain start

/-- The reciprocal-exponent sum is computed from the unique primary
factorization of each prime power. -/
private def degree (n : ℕ) := n.factorization n.minFac
private def weight (S : Finset ℕ) : ℚ := ∑ n∈S,(1:ℚ)/(degree n)

private theorem full_degree {a b n : ℕ} (ha : 1≤a) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (mem : n∈(Ioc a b).filter IsPrimePow) : 2≤degree n := by
  obtain ⟨hi,hp⟩ := mem_filter.mp mem
  have eq := hp.minFac_pow_factorization_eq
  change n.minFac^(degree n)=n at eq
  have hn := (mem_Ioc.mp hi).1
  by_contra! h
  interval_cases degree n
  · rw [pow_zero] at eq;omega
  · rw [pow_one] at eq
    exact gap n hi (eq ▸ (Nat.minFac_prime (by omega : n≠1)))

private theorem log_sum {a b : ℕ} (ha : 1≤a) (gap : ∀ z∈Ioc a b,¬z.Prime) :
    let S := (Ioc a b).filter IsPrimePow
    Real.log ((∏ n∈S,n.minFac : ℕ):ℝ) = ∑ n∈S, ((1:ℝ)/degree n)*Real.log n := by
  intro S
  push_cast
  rw [Real.log_prod (fun n _ => by exact_mod_cast (Nat.minFac_pos n).ne')]
  apply sum_congr rfl
  intro n hn
  have deg := full_degree ha gap hn
  have hn' := (mem_filter.mp hn).2.minFac_pow_factorization_eq
  change n.minFac^(degree n)=n at hn'
  have ll := congrArg (fun t:ℕ => Real.log (t:ℝ)) hn'
  simp only [Nat.cast_pow,Real.log_pow] at ll
  have pos : (0:ℝ)<degree n := by exact_mod_cast (show 0<degree n by omega)
  field_simp
  linarith

/-- A subcritical reciprocal-exponent sum forces the prime-gap product bound
at any multiplicity. -/
theorem sufficient {a b : ℕ} (start : 53≤a) (ab : a≤b) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (h : weight ((Ioc a b).filter IsPrimePow)≤41/42) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a := by
  let S := (Ioc a b).filter IsPrimePow
  have eqw : ((weight S:ℚ):ℝ)=∑ n∈S,(1:ℝ)/degree n := by simp [weight]
  have castWeight : (∑ n∈S, (1:ℝ)/degree n) ≤ 41/42 := by
    rw [←eqw]
    have casted : (weight S:ℝ) ≤ ((41/42:ℚ):ℝ) := Rat.cast_le.mpr h
    norm_num at casted ⊢
    exact casted
  have bb : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have aa : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have lb : 0≤Real.log b := Real.log_nonneg (by exact_mod_cast (show 1≤b by omega))
  have ineq : (b:ℝ)^41<(a:ℝ)^42 := by exact_mod_cast gap_power start gap
  have elog := Real.log_lt_log (pow_pos bb 41) ineq
  rw [Real.log_pow,Real.log_pow] at elog
  have lim : (41/42:ℝ)*Real.log b<Real.log a := by norm_num at elog ⊢;linarith
  have posprod : (0:ℝ)<((∏ n∈S,n.minFac:ℕ):ℝ) := by exact_mod_cast prod_pos (fun n _=>Nat.minFac_pos n)
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (Real.log_lt_log_iff posprod aa).mp
  rw [log_sum (by omega : 1≤a) gap]
  change (∑ n∈S, ((1:ℝ)/degree n)*Real.log n)<_
  apply lt_of_le_of_lt _ lim
  refine le_trans ?_ (mul_le_mul_of_nonneg_right castWeight lb)
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)) (by positivity)

/-- A supercritical reciprocal-exponent sum is a strict obstruction. -/
theorem obstruction {a b : ℕ} (start : 2≤a) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (h : 1≤weight ((Ioc a b).filter IsPrimePow)) :
    a<(∏ n∈(Ioc a b).filter IsPrimePow,n.minFac) := by
  let S := (Ioc a b).filter IsPrimePow
  have eqw : ((weight S:ℚ):ℝ)=∑ n∈S,(1:ℝ)/degree n := by simp [weight]
  have castWeight : 1 ≤ (∑ n∈S, (1:ℝ)/degree n) := by rw [←eqw];exact_mod_cast h
  have ne : S.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at castWeight
    linarith
  have aa : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have la : 0≤Real.log a := Real.log_nonneg (by exact_mod_cast (show 1≤a by omega))
  have posprod : (0:ℝ)<((∏ n∈S,n.minFac:ℕ):ℝ) := by exact_mod_cast prod_pos (fun n _=>Nat.minFac_pos n)
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (Real.log_lt_log_iff aa posprod).mp
  rw [log_sum (by omega : 1≤a) gap]
  change Real.log (a:ℝ)<∑ n∈S, ((1:ℝ)/degree n)*Real.log n
  apply lt_of_le_of_lt (show Real.log (a:ℝ)≤(∑ n∈S, (1:ℝ)/degree n)*Real.log a by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right castWeight la)
  rw [sum_mul]
  apply sum_lt_sum_of_nonempty ne
  intro n hn
  have hi := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have e := full_degree (by omega : 1≤a) gap hn
  apply mul_lt_mul_of_pos_left (Real.log_lt_log aa (by exact_mod_cast hi))
  exact div_pos zero_lt_one (by exact_mod_cast (show 0<degree n by omega))

private def upper (i : Fin 8) : ℚ := 1/(i.val:ℚ)
private def lower (i : Fin 8) : ℚ := if i.val=7 then 0 else upper i

set_option maxHeartbeats 2000000 in
private theorem three_table : ∀ (i j k : Fin 8), (2 : ℕ) ≤ (i : ℕ) → (2 : ℕ) ≤ (j : ℕ) → (2 : ℕ) ≤ (k : ℕ) →
    upper i+upper j+upper k≤41/42 ∨ 1≤lower i+lower j+lower k := by decide +kernel

private theorem three_reciprocals {u v w : ℕ} (hu : 2≤u) (hv : 2≤v) (hw : 2≤w)
    (h : (1:ℚ)/u+1/v+1/w<1) : (1:ℚ)/u+1/v+1/w≤41/42 := by
  let cap (d : ℕ) : Fin 8 := ⟨min d 7,by omega⟩
  have lo (d : ℕ) (hd : 2≤d) : lower (cap d)≤(1:ℚ)/d := by
    dsimp [lower,cap,upper]
    split_ifs with full
    · positivity
    · rw [min_eq_left (by omega : d≤7)]
  have hi (d : ℕ) (hd : 2≤d) : (1:ℚ)/d≤upper (cap d) := by
    dsimp [upper,cap];apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast min_le_left d 7
  obtain low|high := three_table (cap u) (cap v) (cap w) (by dsimp [cap];omega)
    (by dsimp [cap];omega) (by dsimp [cap];omega)
  · linarith only [low,hi u hu,hi v hv,hi w hw]
  · linarith only [high,lo u hu,lo v hv,lo w hw,h]

/-- Three reciprocals below one can sum to at most 41/42. -/
theorem triple_weight {a b : ℕ} (start : 1≤a) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (three : ((Ioc a b).filter IsPrimePow).card=3)
    (h : weight ((Ioc a b).filter IsPrimePow)<1) : weight ((Ioc a b).filter IsPrimePow)≤41/42 := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp three
  have dx := full_degree start gap (show x∈(Ioc a b).filter IsPrimePow by simp [eq])
  have dy := full_degree start gap (show y∈(Ioc a b).filter IsPrimePow by simp [eq])
  have dz := full_degree start gap (show z∈(Ioc a b).filter IsPrimePow by simp [eq])
  simp only [weight,eq,sum_insert (by simp [xy,xz] : x∉({y,z}:Finset ℕ)),sum_insert (by simp [yz] :
    y∉({z}:Finset ℕ)),sum_singleton,←add_assoc] at h ⊢
  exact three_reciprocals dx dy dz h

/-- For three prime powers the reciprocal test decides the original
product inequality exactly on every gap starting at or beyond 53. -/
theorem triple_iff {a b : ℕ} (start : 53≤a) (ab : a≤b) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (three : ((Ioc a b).filter IsPrimePow).card=3) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a ↔ weight ((Ioc a b).filter IsPrimePow)<1 := by
  constructor
  · intro lt
    exact lt_of_not_ge (fun h=>(lt_asymm lt (obstruction (by omega) gap h)))
  · exact fun h=>sufficient start ab gap (triple_weight (by omega) gap three h)



private def exceptional (u v w : ℕ) :=
    (u=2 ∧ (v=2 ∨ (v=3 ∧ w≤6) ∨ (v=4 ∧ w=4))) ∨ (u=3 ∧ v=3 ∧ w=3)
private instance (u v w : ℕ) : Decidable (exceptional u v w) := by unfold exceptional;infer_instance

private def capLo (d : Fin 8) : ℚ := if d.val=7 then 0 else (1:ℚ)/d.val
private def capHi (d : Fin 8) : ℚ := 1/(d.val:ℚ)

set_option maxHeartbeats 2000000 in
private theorem sorted_cases : ∀ (i j k : Fin 8), 2 ≤ (i:ℕ) → i≤j → j≤k →
    (1≤capHi i+capHi j+capHi k → exceptional i j k) ∧
    (exceptional i j k → 1≤capLo i+capLo j+capLo k) := by decide +kernel

/-- The ordered exponent profiles with reciprocal sum at least one. -/
theorem triple_profiles {u v w : ℕ} (hu : 2≤u) (uv : u≤v) (vw : v≤w) :
    1≤(1:ℚ)/u+1/v+1/w ↔
    (u=2 ∧ (v=2 ∨ (v=3 ∧ w≤6) ∨ (v=4 ∧ w=4))) ∨ (u=3 ∧ v=3 ∧ w=3) := by
  let cap (n : ℕ) : Fin 8 := ⟨min n 7,by omega⟩
  have eq : exceptional (cap u) (cap v) (cap w) ↔ exceptional u v w := by
    simp only [exceptional,cap];omega
  have lo (n : ℕ) : capLo (cap n)≤(1:ℚ)/n := by
    dsimp [capLo,cap];split_ifs
    · positivity
    · rw [min_eq_left (by omega : n≤7)]
  have hi (n : ℕ) (hn : 2≤n) : (1:ℚ)/n≤capHi (cap n) := by
    dsimp [capHi,cap];apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast min_le_left n 7
  obtain ⟨a,b⟩ := sorted_cases (cap u) (cap v) (cap w) (by dsimp [cap];omega)
    (by change min u 7 ≤ min v 7;omega) (by change min v 7 ≤ min w 7;omega)
  change _ ↔ exceptional u v w
  constructor
  · intro h;apply eq.mp;apply a;linarith only [h,hi u hu,hi v (by omega),hi w (by omega)]
  · intro h;have g := b (eq.mpr h);linarith only [g,lo u,lo v,lo w]

/-- For a gap with three prime powers, the product exceeds its starting
point exactly for the listed profiles, with exponents in increasing order. -/
theorem triple_obstructions {a b x y z : ℕ} (start : 53≤a) (ab : a≤b)
    (gap : ∀ n∈Ioc a b,¬n.Prime) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (eq : (Ioc a b).filter IsPrimePow={x,y,z}) (ord : degree x≤degree y) (ord' : degree y≤degree z) :
    let u := degree x
    let v := degree y
    let w := degree z
    a<(∏ n∈(Ioc a b).filter IsPrimePow,n.minFac) ↔
      (u=2 ∧ (v=2 ∨ (v=3 ∧ w≤6) ∨ (v=4 ∧ w=4))) ∨ (u=3 ∧ v=3 ∧ w=3) := by
  intro u v w
  have dx := full_degree (by omega : 1≤a) gap (show x∈(Ioc a b).filter IsPrimePow by simp [eq])
  have sum : weight ((Ioc a b).filter IsPrimePow)=(1:ℚ)/u+1/v+1/w := by simp [weight,eq,xy,xz,yz,u,v,w,add_assoc]
  have tri : ((Ioc a b).filter IsPrimePow).card=3 := by simp [eq,xy,xz,yz]
  rw [←triple_profiles dx ord ord',←sum]
  constructor
  · intro lt
    by_contra! low
    have h := sufficient start ab gap (triple_weight (by omega) gap tri low)
    exact (lt_asymm lt h)
  · exact obstruction (by omega) gap

end Erdos458Weight

namespace Erdos458Egyptian
open Finset
/-- A uniform denominator bound for a one-sided gap in a sum of at
most r positive unit fractions. D bounds the target denominator. -/
private def bound : ℕ → ℕ → ℕ
  | 0,D => 2*D
  | r+1,D => bound r (2*(r+1)*D^2)

private theorem bound_leading (r D:ℕ) (pos:0<D) : 2*D≤bound r D := by
  induction r generalizing D with
  | zero => rfl
  | succ r ih =>
    change _≤bound r (2*(r+1)*D^2)
    apply le_trans _ (ih _ (by positivity))
    nlinarith [Nat.le_mul_self D,Nat.mul_le_mul_right (D^2) (show 1≤r+1 by omega)]

/-- A closed upper bound for the recursive denominator estimate. -/
private theorem bound_power (r D B k:ℕ) (base:2*(r+1)≤B) (size:D≤B^k) :
    bound r D≤B^((k+1)*2^r) := by
  induction r generalizing D k with
  | zero =>
    change 2*D≤_
    simpa [pow_succ,mul_comm] using (Nat.mul_le_mul (by omega : 2≤B) size)
  | succ r ih =>
    have cap : 2*(r+1)*D^2≤B^(2*k+1) := calc
      _ ≤ B*(B^k)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left size _)
      _ = _ := by rw [←pow_mul,pow_succ];ring_nf
    have h := ih _ (2*k+1) (by omega) cap
    change bound r (2*(r+1)*D^2)≤_
    rw [show (k+1)*2^(r+1)=(2*k+1+1)*2^r by rw [pow_succ];ring]
    exact h

/-- For any positive rational target with denominator at most D, every
sum of at most r unit fractions strictly below it misses it by at least
1 / bound r D. Repetitions of denominators are allowed. -/
theorem separated {ι:Type*} [DecidableEq ι] (r D:ℕ) (S:Finset ι) (d:ι→ℕ)
    {A M:ℕ} (pos:0<M) (cap:M≤D) (count:S.card≤r)
    (live:∀ i∈S,0<d i) (below:(∑ i∈S,(1:ℚ)/d i)<(A:ℚ)/M) :
    (∑ i∈S,(1:ℚ)/d i)+1/(bound r D:ℚ)≤(A:ℚ)/M := by
  have dpos : 0<D := pos.trans_le cap
  have qm : (0:ℚ)<M := by exact_mod_cast pos
  have non : 0≤∑ i∈S,(1:ℚ)/d i := sum_nonneg (fun _ _=>by positivity)
  have ap : (0:ℚ)<A := (div_pos_iff_of_pos_right qm).mp (non.trans_lt below)
  have aa : (1:ℚ)≤A := by exact_mod_cast (show 1≤A by exact_mod_cast ap)
  have step := bound_leading r D dpos
  have slack : (1:ℚ)/bound r D≤1/(2*M) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (Nat.mul_le_mul_left 2 cap).trans step
  cases r with
  | zero =>
    have hs : S=∅ := card_eq_zero.mp (by omega)
    subst S
    simp only [sum_empty,zero_add]
    exact slack.trans ((one_div_le_one_div_of_le qm (by linarith)).trans
      (div_le_div_of_nonneg_right aa qm.le))
  | succ r =>
    by_cases ex : ∃ i∈S,d i≤2*(r+1)*M
    · obtain ⟨i,hi,small⟩ := ex
      have di := live i hi
      have qi : (0:ℚ)<d i := by exact_mod_cast di
      let U := S.erase i
      let L : ℚ := ∑ j∈U,(1:ℚ)/d j
      have part : (∑ j∈S,(1:ℚ)/d j)=L+1/d i := (sum_erase_add _ _ hi).symm
      rw [part] at below ⊢
      have ln : 0≤L := sum_nonneg (fun _ _=>by positivity)
      have ai : M≤A*d i := by
        have h : (1:ℚ)/d i < (A:ℚ)/M := by linarith
        rw [div_lt_div_iff₀ qi qm] at h
        exact_mod_cast (show (M:ℚ)≤A*d i by linarith)
      have sub : ((A*d i-M:ℕ):ℚ)/(M*d i)=(A:ℚ)/M-1/d i := by
        rw [Nat.cast_sub ai,Nat.cast_mul]
        field_simp
      have bd : M*d i≤2*(r+1)*D^2 := calc
        _ ≤ M*(2*(r+1)*M) := Nat.mul_le_mul_left _ small
        _ = 2*(r+1)*M^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
      have card : U.card≤r := by rw [show U=S.erase i from rfl,card_erase_of_mem hi];omega
      have hyp : L<((A*d i-M:ℕ):ℚ)/(M*d i) := by rw [sub];linarith
      have res := separated r (2*(r+1)*D^2) U d (A:=A*d i-M) (M:=M*d i) (by positivity) bd card
        (fun j hj=>live j (mem_of_mem_erase hj)) (by simpa only [Nat.cast_mul] using hyp)
      change L+1/(bound r (2*(r+1)*D^2):ℚ)≤((A*d i-M:ℕ):ℚ)/((M*d i:ℕ):ℚ) at res
      rw [Nat.cast_mul,sub] at res
      change L+1/d i+1/(bound r (2*(r+1)*D^2):ℚ)≤_
      linarith
    · have each (i:ι) (hi:i∈S) : (1:ℚ)/d i≤1/(2*(r+1)*M) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show 2*(r+1)*M≤d i by have := not_le.mp (fun h=>ex ⟨i,hi,h⟩);omega)
      have tot := sum_le_sum each
      rw [sum_const,nsmul_eq_mul] at tot
      have c : (S.card:ℚ)≤(r:ℚ)+1 := by exact_mod_cast count
      have small : (∑ i∈S,(1:ℚ)/d i) ≤ 1/(2*M) := by
        apply le_trans tot
        calc
          _ ≤ ((r:ℚ)+1)*(1/(2*(r+1)*M)) := mul_le_mul_of_nonneg_right c (by positivity)
          _ = _ := by field_simp
      have base : 1/(2*(M:ℚ))+1/(2*M)=1/M := by field_simp <;> ring
      linarith [div_le_div_of_nonneg_right aa qm.le]
termination_by r
end Erdos458Egyptian

namespace Erdos458Egyptian
open Finset
/-- Enclose the sum of the remaining reciprocals by r / lo. If this
does not decide the interval, branch on the smallest denominator. -/
private def passes (c:ℚ) : ℕ → ℕ → ℚ → Bool
  | 0,_,s => decide (s ≤ c ∨ 1 ≤ s)
  | r+1,lo,s =>
    if 1 ≤ s ∨ s+(r+1)/lo ≤ c then true else
    let stop := max lo ⌈((r+1):ℚ)/(c-s)⌉₊
    let first := max lo (⌊(1:ℚ)/(1-s)⌋₊+1)
    decide (s+(r+1)/stop ≤ c) &&
      (List.range' first (stop-first)).all (fun d=>passes c r d (s+1/d))

private theorem passes_sound {ι:Type*} [DecidableEq ι] (c:ℚ) (r lo:ℕ) (s:ℚ)
    (S:Finset ι) (d:ι→ℕ) (size:S.card=r) (pos:0<lo) (least:∀ i∈S,lo ≤ d i)
    (cert:passes c r lo s=true) :
    s+(∑ i∈S,(1:ℚ)/d i) ≤ c ∨ 1 ≤ s+∑ i∈S,(1:ℚ)/d i := by
  induction r generalizing lo s S with
  | zero =>
    rw [card_eq_zero.mp size,sum_empty,add_zero]
    exact of_decide_eq_true cert
  | succ r ih =>
    let W := ∑ i∈S,(1:ℚ)/d i
    change s+W ≤ c ∨ 1 ≤ s+W
    have non : 0 ≤ W := sum_nonneg (fun _ _=>by positivity)
    have bound (t:ℕ) (tp:0<t) (h:∀ i∈S,t ≤ d i) : W ≤ (r+1)/t := by
      have he (i:ι) (hi:i∈S) : (1:ℚ)/d i ≤ 1/t := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h i hi)
      have b := sum_le_sum he
      rw [sum_const,nsmul_eq_mul,size,Nat.cast_add_one] at b
      simpa [W,div_eq_mul_inv] using b
    dsimp only [passes] at cert
    split_ifs at cert with cut
    · rcases cut with a|b
      · exact Or.inr (by linarith)
      · exact Or.inl ((add_le_add (le_refl s) (bound lo pos least)).trans b)
    · let stop := max lo ⌈((r+1):ℚ)/(c-s)⌉₊
      obtain ⟨tail,children⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨i,hi,minimal⟩ := S.exists_min_image d (card_pos.mp (by omega))
      by_cases large : stop ≤ d i
      · have all j hj := large.trans (minimal j hj)
        exact Or.inl ((add_le_add (le_refl s) (bound stop (pos.trans_le (le_max_left ..)) all)).trans (of_decide_eq_true tail))
      · have part : W=(∑ j∈S.erase i,(1:ℚ)/d j)+1/d i := (sum_erase_add _ _ hi).symm
        by_cases done : 1 ≤ s+1/d i
        · have nonrest : 0 ≤ ∑ j∈S.erase i,(1:ℚ)/d j := sum_nonneg (fun _ _=>by positivity)
          exact Or.inr (by linarith)
        let first := max lo (⌊(1:ℚ)/(1-s)⌋₊+1)
        have di := pos.trans_le (least i hi)
        have qi : (0:ℚ)<d i := by exact_mod_cast di
        have sp : 0<1-s := by have := div_pos (by norm_num : (0:ℚ)<1) qi;linarith
        have floorLt : ⌊(1:ℚ)/(1-s)⌋₊<d i := by
          apply (Nat.floor_lt (by positivity)).mpr
          apply (div_lt_iff₀ sp).mpr
          have h := (div_lt_iff₀ qi).mp (show (1:ℚ)/d i<1-s by linarith)
          linarith [mul_comm (1-s) (d i:ℚ)]
        have left : first ≤ d i := max_le (least i hi) floorLt
        have mem : d i∈List.range' first (stop-first) := by
          rw [List.mem_range'_1];constructor <;> omega
        have h := ih (d i) (s+1/d i) (S.erase i) (by rw [card_erase_of_mem hi,size];omega)
          (pos.trans_le (least i hi)) (fun j hj=>minimal j (mem_of_mem_erase hj))
          (List.all_eq_true.mp children _ mem)
        have eq : s+W=(s+1/d i)+∑ j∈S.erase i,(1:ℚ)/d j := by
          dsimp only [W];rw [←sum_erase_add _ _ hi];ring
        rwa [eq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem four_check : passes (1805/1806) 4 2 0=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem five_check : passes (3263441/3263442) 5 2 0=true := by decide +kernel

end Erdos458Egyptian

namespace Erdos458Egyptian
open Finset Erdos458Weight

/-- Inside a prime gap, a positive logarithmic margin at the left
endpoint suffices for the least-common-multiple inequality. -/
theorem of_margin {a b:ℕ} (start:2≤a) (ab:a≤b)
    (gap:∀ n∈Ioc a b,¬n.Prime) (sub:weight ((Ioc a b).filter IsPrimePow)<1)
    (margin:Real.log 2≤(1-(weight ((Ioc a b).filter IsPrimePow):ℝ))*Real.log a) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a := by
  let S := (Ioc a b).filter IsPrimePow
  let W := ∑ n∈S,(1:ℝ)/degree n
  have castW : (weight S:ℝ)=W := by unfold weight W;push_cast;rfl
  have w0 : 0≤W := sum_nonneg (fun _ _=>by positivity)
  have lt : W<1 := by rw [←castW];exact_mod_cast sub
  change Real.log 2≤(1-(weight S:ℝ))*Real.log a at margin
  rw [castW] at margin
  have aa : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have bb : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  obtain ⟨q,pq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have bnd : b<2*a := lt_of_not_ge (fun h=>gap q (mem_Ioc.mpr ⟨lo,hi.trans h⟩) pq)
  have lbound := Real.log_lt_log bb (show (b:ℝ)<2*a by exact_mod_cast bnd)
  rw [Real.log_mul (by norm_num) aa.ne'] at lbound
  have log2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have target : W*Real.log b<Real.log a := by
    nlinarith only [margin,mul_lt_mul_of_pos_right lt log2,
      mul_le_mul_of_nonneg_left lbound.le w0]
  have pp : (0:ℝ)<((∏ n∈S,n.minFac:ℕ):ℝ) := by exact_mod_cast prod_pos (fun n _=>Nat.minFac_pos n)
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (Real.log_lt_log_iff pp aa).mp
  rw [log_sum (by omega : 1≤a) gap]
  apply lt_of_le_of_lt _ target
  dsimp only [W]
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)) (by positivity)

end Erdos458Egyptian

namespace Erdos458Egyptian
open Finset Erdos458Weight

private def threshold (r:ℕ) : ℕ :=
  if r=4 then 1806 else if r=5 then 3263442 else (2*(r+1))^(2^r)

private theorem weight_margin {a b:ℕ} (start:2≤a) (gap:∀ n∈Ioc a b,¬n.Prime)
    (sub:weight ((Ioc a b).filter IsPrimePow)<1) :
    let S := (Ioc a b).filter IsPrimePow
    weight S+1/(threshold S.card:ℚ)≤1 := by
  intro S
  have den i (hi:i∈S) : 2≤degree i := full_degree (by omega : 1≤a) gap hi
  have below : (∑ i∈S,(1:ℚ)/degree i)<1 := sub
  by_cases four : S.card=4
  · have h := passes_sound (1805/1806) 4 2 0 S degree four (by decide) den four_check
    simp only [zero_add] at h
    have upper := h.resolve_right below.not_ge
    simp only [threshold,if_pos four]
    change (∑ i∈S,(1:ℚ)/degree i)+1/(1806:ℚ)≤1
    linarith
  by_cases five : S.card=5
  · have h := passes_sound (3263441/3263442) 5 2 0 S degree five (by decide) den five_check
    simp only [zero_add] at h
    have upper := h.resolve_right below.not_ge
    simp only [threshold,if_neg four,if_pos five]
    change (∑ i∈S,(1:ℚ)/degree i)+1/(3263442:ℚ)≤1
    linarith
  have sep := separated S.card 1 S degree (A:=1) (M:=1) (by decide) (by decide) le_rfl
    (fun i hi=>lt_of_lt_of_le (by decide : 0<2) (den i hi)) (by simpa using below)
  have bd := bound_power S.card 1 (2*(S.card+1)) 0 le_rfl (by simp)
  simp only [zero_add,one_mul] at bd
  have bp : 0<bound S.card 1 := (show 0<2*1 by decide).trans_le (bound_leading _ _ (by decide))
  have compare : (1:ℚ)/(threshold S.card)≤1/(bound S.card 1) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast bp)
    simpa only [threshold,if_neg four,if_neg five] using (show (bound S.card 1:ℚ)≤((2*(S.card+1))^(2^S.card):ℕ) by exact_mod_cast bd)
  change (∑ i∈S,(1:ℚ)/degree i)+_≤_
  simp only [Nat.cast_one,div_one] at sep
  linarith

/-- At four and five prime powers the denominator estimates can be
taken to be 1806 and 3263442. At any multiplicity this gives a
closed finite threshold for the exact reciprocal-exponent test. -/
theorem threshold_iff {a b:ℕ} (start:2≤a) (ab:a≤b)
    (gap:∀ n∈Ioc a b,¬n.Prime)
    (large:2^(threshold ((Ioc a b).filter IsPrimePow).card)≤a) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a ↔ weight ((Ioc a b).filter IsPrimePow)<1 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun bad=>(obstruction start gap bad).not_ge h.le)
  intro sub
  apply of_margin start ab gap sub
  let S := (Ioc a b).filter IsPrimePow
  let B := threshold S.card
  have bp : (0:ℝ)<B := by
    have h : 0<B := by dsimp only [B,threshold];split_ifs <;> positivity
    exact_mod_cast h
  have rat : weight S+1/(B:ℚ)≤1 := weight_margin start gap sub
  have casted : (weight S:ℝ)+1/(B:ℝ)≤1 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr rat
  have logs := Real.log_le_log (by positivity : (0:ℝ)<2^B) (show (2:ℝ)^B≤a by exact_mod_cast large)
  rw [Real.log_pow] at logs
  have la : 0≤Real.log a := Real.log_nonneg (by exact_mod_cast (show 1≤a by omega))
  calc
    Real.log 2 ≤ Real.log a/B := (le_div_iff₀ bp).mpr (by simpa [mul_comm] using logs)
    _ = (1/(B:ℝ))*Real.log a := by ring
    _ ≤ (1-(weight S:ℝ))*Real.log a := mul_le_mul_of_nonneg_right (by linarith) la

end Erdos458Egyptian


namespace Erdos458ShortGaps
open Finset
private def squareMod (n:ℕ) : ℕ → ℕ → ℕ
  | 0,x => x%n
  | e+1,x => let z := squareMod n e x; z*z%n

private def binaryMod (n a:ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%n
  | e+1,k => let z := binaryMod n a e (k/2); ((z*z%n)*(if k%2=1 then a else 1))%n

private theorem cast_mod {n q:ℕ} (h:q∣n) (a:ℕ) : ((a%n:ℕ):ZMod q)=a :=
  (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq a n).of_dvd h)

private theorem squareMod_eq {n q:ℕ} (h:q∣n) (e x:ℕ) :
    ((squareMod n e x:ℕ):ZMod q)=(x:ZMod q)^(2^e) := by
  induction e with
  | zero => simpa [squareMod] using cast_mod h x
  | succ e ih =>
    simp only [squareMod,cast_mod h,Nat.cast_mul,ih,pow_succ (2:ℕ),pow_mul,pow_two]

private theorem binaryMod_eq {n q:ℕ} (h:q∣n) (a e k:ℕ) (small:k<2^e) :
    ((binaryMod n a e k:ℕ):ZMod q)=(a:ZMod q)^k := by
  induction e generalizing k with
  | zero =>
    rw [pow_zero] at small
    simp [binaryMod,show k=0 by omega,cast_mod h]
  | succ e ih =>
    rw [pow_succ] at small
    have lo : k/2<2^e := by omega
    simp only [binaryMod,cast_mod h,Nat.cast_mul,ih _ lo,←pow_add]
    split_ifs with odd
    · rw [←pow_succ];congr 1;omega
    · rw [Nat.cast_one,mul_one];congr 1;omega

/-- Proth certificate. The represented number is k * 2^(e+1) + 1.
One modular exponentiation suffices, regardless of the size of e. -/
private structure Proth where
  k : ℕ
  e : ℕ
  base : ℕ

private def Proth.num (w:Proth) := w.k*2^(w.e+1)+1
private def Proth.valid (w:Proth) : Bool :=
  decide (0<w.k ∧ w.k<2^(w.e+1) ∧ w.k<2^20 ∧
    squareMod w.num w.e (binaryMod w.num w.base 20 w.k)=w.num-1)

private theorem Proth.prime (w:Proth) (ok:w.valid=true) : w.num.Prime := by
  obtain ⟨kp,ks,small,test⟩ : 0<w.k ∧ w.k<2^(w.e+1) ∧ w.k<2^20 ∧
      squareMod w.num w.e (binaryMod w.num w.base 20 w.k)=w.num-1 := of_decide_eq_true ok
  let n := w.num
  let q := n.minFac
  have n1 : 1<n := by
    change 1<w.k*2^(w.e+1)+1
    have : 0<w.k*2^(w.e+1) := by positivity
    omega
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have qd : q∣n := Nat.minFac_dvd n
  letI : Fact q.Prime := ⟨pq⟩
  have q2 : 2<q := by
    have np : ¬2∣n := by
      dsimp [n,Proth.num]
      rw [pow_succ,←mul_assoc]
      omega
    have ne : q≠2 := fun h=>np (h ▸ qd)
    have := pq.two_le
    omega
  letI : Fact (2<q) := ⟨q2⟩
  let z : ZMod q := (w.base:ZMod q)^w.k
  have eq : z^(2^w.e)=-1 := by
    have h := congrArg (fun x:ℕ=>(x:ZMod q)) test
    rw [squareMod_eq qd,binaryMod_eq qd _ _ _ small,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at h
    have zn : (n:ZMod q)=0 := (ZMod.natCast_eq_zero_iff n q).mpr qd
    simpa only [zn,zero_sub] using h
  have high : z^(2^(w.e+1))=1 := by rw [pow_succ,pow_mul,eq];ring
  have ord : orderOf z=2^(w.e+1) := by
    obtain ⟨j,le,oj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one high)
    by_cases same : j=w.e+1
    · rwa [same] at oj
    have kill := orderOf_dvd_iff_pow_eq_one.mp (oj ▸ pow_dvd_pow 2 (show j≤w.e by omega))
    exact (ZMod.neg_one_ne_one (eq.symm.trans kill)).elim
  have nz : z≠0 := by intro h;rw [h,zero_pow (by positivity : 2^(w.e+1)≠0)] at high;exact zero_ne_one high
  have divides := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at divides
  have qq := Nat.le_of_dvd (show 0<q-1 by omega) divides
  by_contra composite
  have impossible := Nat.minFac_sq_le_self (n:=n) (by omega) composite
  change q^2≤w.k*2^(w.e+1)+1 at impossible
  have qbig : 2^(w.e+1)+1≤q := by omega
  nlinarith only [impossible,Nat.pow_le_pow_left qbig 2,Nat.mul_le_mul_right (2^(w.e+1)) ks.le,show 0<2^(w.e+1) by positivity]

end Erdos458ShortGaps

namespace Erdos458ShortGaps
open Finset

/-- The spacing comparison for a prime table requires only a
multiplication by the bit length, even at the largest endpoints. -/
private theorem spacing {p q:ℕ} (pp:0<p) (edge:q*2605≤p*(2605+p.log2)) :
    q^1805≤p^1806 := by
  let t := p.log2
  have near : (q:ℚ)≤p*(1+(t:ℚ)*(1/2605)) := by
    have casted : (q:ℚ)*2605≤p*(2605+(t:ℚ)) := by exact_mod_cast edge
    linarith
  have grow := one_add_mul_le_pow (show (-2:ℚ)≤1/2605 by norm_num) t
  have base : (1+(1:ℚ)/2605)^1805≤2 := by decide +kernel
  have bin : (2:ℕ)^t≤p := (Nat.le_log2 pp.ne').mp le_rfl
  have upper : (q:ℚ)≤p*(1+1/2605)^t := near.trans (mul_le_mul_of_nonneg_left grow (by positivity))
  have power := pow_le_pow_left₀ (show 0≤(q:ℚ) by positivity) upper 1805
  rw [mul_pow,←pow_mul,mul_comm t 1805,pow_mul] at power
  have result : (q:ℚ)^1805≤(p:ℚ)^1805*p := power.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) base t).trans (by exact_mod_cast bin)) (by positivity))
  rw [←pow_succ] at result
  exact_mod_cast result

private def checks (finish:ℕ) : ℕ → List Proth → Bool
  | p,[] => decide (finish≤p)
  | p,w::ws => w.valid && decide (p<w.num ∧ w.num*2605≤p*(2605+p.log2)) && checks finish w.num ws

private abbrev Covers (start finish:ℕ) := ∀ a b:ℕ,start≤a → a<finish →
  (∀ n∈Ioc a b,¬n.Prime) → b^1805<a^1806

private theorem certified (finish:ℕ) (ws:List Proth) (p:ℕ) (pos:0<p)
    (ok:checks finish p ws=true) : Covers p finish := by
  intro a b lo hi gap
  induction ws generalizing p with
  | nil =>
    exact (hi.not_ge ((of_decide_eq_true ok).trans lo)).elim
  | cons w ws ih =>
    obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨prime,near⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨inc,edge⟩ : p<w.num ∧ w.num*2605≤p*(2605+p.log2) := of_decide_eq_true near
    by_cases small : a<w.num
    · have short : b<w.num := lt_of_not_ge (fun h=>gap w.num (mem_Ioc.mpr ⟨small,h⟩) (w.prime prime))
      exact (Nat.pow_lt_pow_left short (by decide : 1805≠0)).trans_le
        ((spacing pos edge).trans (Nat.pow_le_pow_left lo _))
    · exact ih w.num (pos.trans inc) tail (le_of_not_gt small)

private theorem covers_append {p q r:ℕ} (l:Covers p q) (h:Covers q r) : Covers p r := by
  intro a b lo hi gap
  by_cases left : a<q
  · exact l a b lo left gap
  · exact h a b (le_of_not_gt left) hi gap

end Erdos458ShortGaps

namespace Erdos458ShortGaps

private def primes0 : List Proth := [
  ⟨6157,13,3⟩,⟨6213,13,5⟩,⟨3137,14,3⟩,⟨6325,13,3⟩,⟨3185,14,3⟩,⟨6423,13,5⟩,
  ⟨1621,15,3⟩,⟨409,17,3⟩,⟨1651,15,3⟩,⟨3329,14,3⟩,⟨6717,13,7⟩,⟨53,20,3⟩,
  ⟨3425,14,3⟩,⟨27,21,7⟩,⟨3489,14,5⟩,⟨7045,13,3⟩,⟨7099,13,3⟩,⟨7165,13,3⟩,
  ⟨1807,15,3⟩,⟨1825,15,3⟩,⟨115,19,3⟩,⟨7429,13,3⟩,⟨3749,14,3⟩,⟨945,16,19⟩,
  ⟨477,17,11⟩,⟨963,16,5⟩,⟨3881,14,3⟩,⟨7839,13,5⟩,⟨7905,13,13⟩,⟨1995,15,13⟩,
  ⟨2013,15,13⟩,⟨8107,13,3⟩,⟨4085,14,3⟩,⟨1031,16,3⟩,⟨2083,15,3⟩,⟨8407,13,3⟩,
  ⟨8487,13,7⟩,⟨8569,13,3⟩,⟨2163,15,17⟩,⟨8715,13,13⟩,⟨8805,13,17⟩,⟨8893,13,3⟩,
  ⟨8985,13,7⟩,⟨9043,13,3⟩,⟨4565,14,3⟩,⟨4611,14,7⟩,⟨9307,13,3⟩,⟨9403,13,3⟩,
  ⟨2373,15,11⟩,⟨4791,14,11⟩,⟨9667,13,3⟩,⟨9757,13,3⟩,⟨9855,13,11⟩,⟨4971,14,11⟩,
  ⟨5019,14,5⟩,⟨10137,13,7⟩,⟨5,24,3⟩,⟨5159,14,3⟩,⟨2605,15,3⟩,⟨5261,14,3⟩,
  ⟨2653,15,3⟩,⟨335,18,3⟩,⟨1353,16,5⟩,⟨10935,13,7⟩,⟨11043,13,5⟩,⟨11155,13,3⟩,
  ⟨11259,13,5⟩,⟨5685,14,13⟩,⟨2871,15,5⟩,⟨5801,14,3⟩,⟨11715,13,7⟩,⟨11817,13,7⟩,
  ⟨2983,15,3⟩,⟨12055,13,3⟩,⟨95,20,3⟩,⟨12285,13,11⟩,⟨12403,13,3⟩,⟨12517,13,3⟩,
  ⟨12643,13,3⟩,⟨6387,14,5⟩,⟨6449,14,3⟩,⟨6515,14,3⟩,⟨6581,14,3⟩,⟨6647,14,3⟩,
  ⟨6707,14,3⟩,⟨847,17,3⟩,⟨13687,13,3⟩,⟨13827,13,13⟩,⟨1745,16,3⟩,⟨3525,15,11⟩,
  ⟨7115,14,3⟩,⟨14377,13,3⟩,⟨14515,13,3⟩,⟨14659,13,3⟩,⟨14793,13,5⟩,⟨467,18,3⟩,
  ⟨15093,13,5⟩,⟨15247,13,3⟩,⟨15403,13,3⟩,⟨7779,14,5⟩,⟨15709,13,3⟩,⟨15817,13,3⟩,
  ⟨7989,14,5⟩,⟨4033,15,3⟩,⟨16297,13,3⟩,⟨1027,17,3⟩,⟨8279,14,3⟩,⟨8351,14,3⟩,
  ⟨2109,16,11⟩,⟨8519,14,3⟩,⟨4305,15,13⟩,⟨8697,14,5⟩,⟨4393,15,3⟩,⟨277,19,3⟩,
  ⟨4471,15,3⟩,⟨4507,15,3⟩,⟨9107,14,3⟩,⟨9201,14,11⟩,⟨9291,14,7⟩,⟨4695,15,13⟩,
  ⟨9471,14,13⟩,⟨2393,16,3⟩,⟨9669,14,5⟩,⟨9765,14,19⟩,⟨1233,17,5⟩,⟨9959,14,3⟩,
  ⟨629,18,3⟩,⟨1269,17,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked0 : checks (Proth.num ⟨1269,17,5⟩) 100000000 primes0=true := by decide +kernel

private theorem interval0 : Covers 100000000 (Proth.num ⟨1269,17,5⟩) := certified _ _ _ (by decide +kernel) checked0

private def primes1 : List Proth := [
  ⟨641,18,3⟩,⟨10365,14,7⟩,⟨10469,14,3⟩,⟨10557,14,5⟩,⟨5331,15,5⟩,⟨10769,14,3⟩,
  ⟨10865,14,3⟩,⟨343,19,3⟩,⟨2769,16,7⟩,⟨5593,15,3⟩,⟨11301,14,11⟩,⟨11421,14,7⟩,
  ⟨11537,14,3⟩,⟨11651,14,3⟩,⟨11769,14,5⟩,⟨11895,14,7⟩,⟨12015,14,23⟩,⟨12141,14,13⟩,
  ⟨3063,16,5⟩,⟨12359,14,3⟩,⟨6235,15,3⟩,⟨6301,15,3⟩,⟨795,18,11⟩,⟨12845,14,3⟩,
  ⟨12947,14,3⟩,⟨3269,16,3⟩,⟨6607,15,3⟩,⟨3339,16,11⟩,⟨13491,14,7⟩,⟨6811,15,3⟩,
  ⟨6883,15,3⟩,⟨13899,14,5⟩,⟨7023,15,7⟩,⟨7095,15,13⟩,⟨7,25,3⟩,⟨3621,16,5⟩,
  ⟨7315,15,3⟩,⟨14781,14,7⟩,⟨1867,17,3⟩,⟨3773,16,3⟩,⟨7623,15,19⟩,⟨3849,16,13⟩,
  ⟨15551,14,3⟩,⟨15717,14,5⟩,⟨15867,14,5⟩,⟨16035,14,7⟩,⟨16205,14,3⟩,⟨16377,14,5⟩,
  ⟨8275,15,3⟩,⟨8367,15,5⟩,⟨8455,15,3⟩,⟨17097,14,5⟩,⟨17279,14,3⟩,⟨17445,14,11⟩,
  ⟨8811,15,5⟩,⟨2227,17,3⟩,⟨17999,14,3⟩,⟨18191,14,3⟩,⟨18369,14,5⟩,⟨4641,16,5⟩,
  ⟨9385,15,3⟩,⟨18977,14,3⟩,⟨19187,14,3⟩,⟨303,20,5⟩,⟨19605,14,7⟩,⟨19821,14,7⟩,
  ⟨20039,14,3⟩,⟨5061,16,5⟩,⟨10227,15,5⟩,⟨20669,14,3⟩,⟨20889,14,5⟩,⟨21119,14,3⟩,
  ⟨21351,14,13⟩,⟨21585,14,7⟩,⟨341,20,3⟩,⟨22065,14,11⟩,⟨11155,15,3⟩,⟨11277,15,5⟩,
  ⟨22799,14,3⟩,⟨23045,14,3⟩,⟨23285,14,3⟩,⟨2943,17,5⟩,⟨5951,16,3⟩,⟨12031,15,3⟩,
  ⟨24299,14,3⟩,⟨24567,14,5⟩,⟨12417,15,5⟩,⟨12553,15,3⟩,⟨12691,15,3⟩,⟨25637,14,3⟩,
  ⟨12957,15,5⟩,⟨26201,14,3⟩,⟨3309,17,5⟩,⟨13377,15,5⟩,⟨13515,15,19⟩,⟨1707,18,5⟩,
  ⟨27609,14,5⟩,⟨13957,15,3⟩,⟨441,20,5⟩,⟨7125,16,11⟩,⟨28817,14,3⟩,⟨14565,15,11⟩,
  ⟨29445,14,17⟩,⟨465,20,11⟩,⟨235,21,3⟩,⟨7601,16,3⟩,⟨30719,14,3⟩,⟨31055,14,3⟩,
  ⟨31391,14,3⟩,⟨7935,16,7⟩,⟨32091,14,11⟩,⟨16221,15,5⟩,⟨2049,18,5⟩,⟨8289,16,7⟩,
  ⟨16767,15,5⟩,⟨16953,15,7⟩,⟨8571,16,5⟩,⟨8669,16,3⟩,⟨17511,15,5⟩,⟨8849,16,3⟩,
  ⟨2237,18,3⟩,⟨1131,19,5⟩,⟨4575,17,7⟩,⟨18505,15,3⟩,⟨2339,18,3⟩,⟨18927,15,5⟩,
  ⟨9569,16,3⟩,⟨19353,15,13⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked1 : checks (Proth.num ⟨19353,15,13⟩) (Proth.num ⟨1269,17,5⟩) primes1=true := by decide +kernel

private theorem interval1 : Covers (Proth.num ⟨1269,17,5⟩) (Proth.num ⟨19353,15,13⟩) := certified _ _ _ (by decide +kernel) checked1

private def primes2 : List Proth := [
  ⟨19573,15,3⟩,⟨9891,16,5⟩,⟨20005,15,3⟩,⟨5055,17,11⟩,⟨20445,15,13⟩,⟨20677,15,3⟩,
  ⟨20911,15,3⟩,⟨10569,16,19⟩,⟨10689,16,11⟩,⟨21613,15,3⟩,⟨1365,19,11⟩,⟨11045,16,3⟩,
  ⟨22327,15,3⟩,⟨11291,16,3⟩,⟨22803,15,17⟩,⟨23065,15,3⟩,⟨23317,15,3⟩,⟨23583,15,17⟩,
  ⟨23853,15,11⟩,⟨24127,15,3⟩,⟨24403,15,3⟩,⟨24681,15,5⟩,⟨3119,18,3⟩,⟨25225,15,3⟩,
  ⟨25501,15,3⟩,⟨12893,16,3⟩,⟨815,20,3⟩,⟨26361,15,5⟩,⟨13325,16,3⟩,⟨26955,15,11⟩,
  ⟨13629,16,13⟩,⟨13785,16,13⟩,⟨13943,16,3⟩,⟨28195,15,3⟩,⟨891,20,5⟩,⟨14409,16,7⟩,
  ⟨7285,17,3⟩,⟨921,20,5⟩,⟨1863,19,7⟩,⟨15075,16,7⟩,⟨953,20,3⟩,⟨30835,15,3⟩,
  ⟨3897,18,5⟩,⟨31527,15,5⟩,⟨249,22,5⟩,⟨32233,15,3⟩,⟨16295,16,3⟩,⟨32947,15,3⟩,
  ⟨2083,19,3⟩,⟨33717,15,5⟩,⟨17055,16,7⟩,⟨34515,15,11⟩,⟨34911,15,5⟩,⟨35323,15,3⟩,
  ⟨17871,16,5⟩,⟨18083,16,3⟩,⟨4571,18,3⟩,⟨37003,15,3⟩,⟨37443,15,17⟩,⟨37,25,3⟩,
  ⟨9583,17,3⟩,⟨19391,16,3⟩,⟨4905,18,11⟩,⟨39697,15,3⟩,⟨5019,18,5⟩,⟨10155,17,7⟩,
  ⟨41101,15,3⟩,⟨10393,17,3⟩,⟨42055,15,3⟩,⟨5319,18,5⟩,⟨43057,15,3⟩,⟨43561,15,3⟩,
  ⟨44065,15,3⟩,⟨44571,15,5⟩,⟨45087,15,5⟩,⟨45613,15,3⟩,⟨23069,16,3⟩,⟨23339,16,3⟩,
  ⟨47217,15,5⟩,⟨47775,15,11⟩,⟨48333,15,13⟩,⟨12225,17,11⟩,⟨6185,18,3⟩,⟨25025,16,3⟩,
  ⟨3165,19,7⟩,⟨6405,18,11⟩,⟨25923,16,5⟩,⟨26231,16,3⟩,⟨53085,15,13⟩,⟨53713,15,3⟩,
  ⟨13585,17,3⟩,⟨859,21,3⟩,⟨27813,16,5⟩,⟨56275,15,3⟩,⟨56943,15,17⟩,⟨28793,16,3⟩,
  ⟨58255,15,3⟩,⟨14737,17,3⟩,⟨29819,16,3⟩,⟨30173,16,3⟩,⟨15265,17,3⟩,⟨7719,18,5⟩,
  ⟨62481,15,5⟩,⟨31599,16,7⟩,⟨63943,15,3⟩,⟨32351,16,3⟩,⟨16363,17,3⟩,⟨16549,17,3⟩,
  ⟨33501,16,5⟩,⟨33903,16,5⟩,⟨34313,16,3⟩,⟨17367,17,11⟩,⟨35151,16,5⟩,⟨17787,17,13⟩,
  ⟨36005,16,3⟩,⟨9111,18,11⟩,⟨9221,18,3⟩,⟨2333,20,3⟩,⟨37761,16,5⟩,⟨9555,18,11⟩,
  ⟨38685,16,7⟩,⟨39143,16,3⟩,⟨39621,16,5⟩,⟨40071,16,5⟩,⟨40559,16,3⟩,⟨20527,17,3⟩,
  ⟨10385,18,3⟩,⟨21025,17,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked2 : checks (Proth.num ⟨21025,17,3⟩) (Proth.num ⟨19353,15,13⟩) primes2=true := by decide +kernel

private theorem interval2 : Covers (Proth.num ⟨19353,15,13⟩) (Proth.num ⟨21025,17,3⟩) := certified _ _ _ (by decide +kernel) checked2

private def primes3 : List Proth := [
  ⟨21283,17,3⟩,⟨21537,17,7⟩,⟨43593,16,5⟩,⟨22059,17,5⟩,⟨22327,17,3⟩,⟨45195,16,7⟩,
  ⟨22873,17,3⟩,⟨23149,17,3⟩,⟨46853,16,3⟩,⟨23707,17,3⟩,⟨47981,16,3⟩,⟨48561,16,5⟩,
  ⟨24577,17,3⟩,⟨49751,16,3⟩,⟨25179,17,5⟩,⟨25485,17,7⟩,⟨25797,17,7⟩,⟨52221,16,5⟩,
  ⟨52859,16,3⟩,⟨53501,16,3⟩,⟨423,23,13⟩,⟨27403,17,3⟩,⟨27723,17,5⟩,⟨56115,16,7⟩,
  ⟨14195,18,3⟩,⟨28735,17,3⟩,⟨58163,16,3⟩,⟨29419,17,3⟩,⟨59553,16,5⟩,⟨30123,17,5⟩,
  ⟨30487,17,3⟩,⟨61719,16,19⟩,⟨15615,18,17⟩,⟨63225,16,7⟩,⟨31999,17,3⟩,⟨4049,20,3⟩,
  ⟨65573,16,3⟩,⟨66401,16,3⟩,⟨67229,16,3⟩,⟨68069,16,3⟩,⟨17231,18,3⟩,⟨69789,16,13⟩,
  ⟨35329,17,3⟩,⟨35775,17,7⟩,⟨9057,19,5⟩,⟨36685,17,3⟩,⟨74295,16,7⟩,⟨18807,18,5⟩,
  ⟨76175,16,3⟩,⟨38565,17,7⟩,⟨39043,17,3⟩,⟨79059,16,7⟩,⟨20015,18,3⟩,⟨40537,17,3⟩,
  ⟨82095,16,17⟩,⟨41559,17,5⟩,⟨21039,18,5⟩,⟨42607,17,3⟩,⟨86291,16,3⟩,⟨10923,19,7⟩,
  ⟨88475,16,3⟩,⟨44797,17,3⟩,⟨90719,16,3⟩,⟨5741,20,3⟩,⟨46509,17,5⟩,⟨47097,17,11⟩,
  ⟨95375,16,3⟩,⟨48289,17,3⟩,⟨24449,18,3⟩,⟨99009,16,7⟩,⟨50125,17,3⟩,⟨25379,18,3⟩,
  ⟨51397,17,3⟩,⟨52039,17,3⟩,⟨52693,17,3⟩,⟨53359,17,3⟩,⟨54033,17,5⟩,⟨13677,19,5⟩,
  ⟨110793,16,5⟩,⟨56095,17,3⟩,⟨56805,17,13⟩,⟨115023,16,5⟩,⟨58233,17,5⟩,⟨117929,16,3⟩,
  ⟨119415,16,31⟩,⟨120903,16,5⟩,⟨61215,17,17⟩,⟨30995,18,3⟩,⟨125541,16,5⟩,⟨15891,19,5⟩,
  ⟨64369,17,3⟩,⟨65179,17,3⟩,⟨16495,19,3⟩,⟨66837,17,17⟩,⟨67699,17,3⟩,⟨34287,18,5⟩,
  ⟨69469,17,3⟩,⟨2199,22,5⟩,⟨71277,17,31⟩,⟨36101,18,3⟩,⟨73117,17,3⟩,⟨18517,19,3⟩,
  ⟨37517,18,3⟩,⟨75979,17,3⟩,⟨76933,17,3⟩,⟨38967,18,5⟩,⟨19735,19,3⟩,⟨79969,17,3⟩,
  ⟨40499,18,3⟩,⟨41019,18,5⟩,⟨2597,22,3⟩,⟨10523,20,3⟩,⟨42641,18,3⟩,⟨43175,18,3⟩,
  ⟨21865,19,3⟩,⟨11075,20,3⟩,⟨22425,19,7⟩,⟨90865,17,3⟩,⟨46025,18,3⟩,⟨93247,17,3⟩,
  ⟨47229,18,5⟩,⟨11961,20,5⟩,⟨48467,18,3⟩,⟨49089,18,5⟩,⟨49725,18,23⟩,⟨25185,19,11⟩,
  ⟨102037,17,3⟩,⟨1615,23,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked3 : checks (Proth.num ⟨1615,23,3⟩) (Proth.num ⟨21025,17,3⟩) primes3=true := by decide +kernel

private theorem interval3 : Covers (Proth.num ⟨21025,17,3⟩) (Proth.num ⟨1615,23,3⟩) := certified _ _ _ (by decide +kernel) checked3

private def primes4 : List Proth := [
  ⟨104709,17,5⟩,⟨106059,17,5⟩,⟨107439,17,5⟩,⟨3401,22,3⟩,⟨55125,18,19⟩,⟨55839,18,5⟩,
  ⟨56567,18,3⟩,⟨114597,17,29⟩,⟨116077,17,3⟩,⟨117589,17,3⟩,⟨7443,21,5⟩,⟨120613,17,3⟩,
  ⟨61091,18,3⟩,⟨3867,22,5⟩,⟨62675,18,3⟩,⟨15873,20,5⟩,⟨64317,18,5⟩,⟨32577,19,5⟩,
  ⟨131989,17,3⟩,⟨133753,17,3⟩,⟨135529,17,3⟩,⟨68669,18,3⟩,⟨139177,17,3⟩,⟨141037,17,3⟩,
  ⟨142927,17,3⟩,⟨144835,17,3⟩,⟨146779,17,3⟩,⟨148729,17,3⟩,⟨37681,19,3⟩,⟨38187,19,5⟩,
  ⟨154795,17,3⟩,⟨78437,18,3⟩,⟨39745,19,3⟩,⟨161109,17,5⟩,⟨81635,18,3⟩,⟨82731,18,17⟩,
  ⟨167679,17,5⟩,⟨5309,22,3⟩,⟨172165,17,3⟩,⟨174477,17,7⟩,⟨176803,17,3⟩,⟨44793,19,11⟩,
  ⟨90789,18,5⟩,⟨184009,17,3⟩,⟨11655,21,13⟩,⟨11809,21,3⟩,⟨191479,17,3⟩,⟨97011,18,11⟩,
  ⟨12289,21,3⟩,⟨49815,19,7⟩,⟨201915,17,13⟩,⟨51153,19,7⟩,⟨103671,18,7⟩,⟨210123,17,5⟩,
  ⟨212943,17,5⟩,⟨107889,18,5⟩,⟨218653,17,3⟩,⟨221545,17,3⟩,⟨224515,17,3⟩,⟨28439,20,3⟩,
  ⟨28821,20,5⟩,⟨233649,17,5⟩,⟨14799,21,5⟩,⟨239965,17,3⟩,⟨243187,17,3⟩,⟨123227,18,3⟩,
  ⟨249765,17,7⟩,⟨126539,18,3⟩,⟨128231,18,3⟩,⟨259899,17,5⟩,⟨131675,18,3⟩,⟨66745,19,3⟩,
  ⟨33833,20,3⟩,⟨137171,18,3⟩,⟨139059,18,5⟩,⟨140975,18,3⟩,⟨142917,18,5⟩,⟨72435,19,13⟩,
  ⟨146867,18,3⟩,⟨37223,20,3⟩,⟨150921,18,7⟩,⟨152999,18,3⟩,⟨155099,18,3⟩,⟨157241,18,3⟩,
  ⟨159401,18,3⟩,⟨2525,24,3⟩,⟨163829,18,3⟩,⟨83037,19,5⟩,⟨84183,19,7⟩,⟨85345,19,3⟩,
  ⟨86517,19,5⟩,⟨2741,24,3⟩,⟨88921,19,3⟩,⟨45071,20,3⟩,⟨45689,20,3⟩,⟨46319,20,3⟩,
  ⟨46959,20,29⟩,⟨190425,18,17⟩,⟨193041,18,7⟩,⟨195659,18,3⟩,⟨99171,19,5⟩,⟨100537,19,3⟩,
  ⟨101923,19,3⟩,⟨206661,18,17⟩,⟨209511,18,7⟩,⟨6637,23,3⟩,⟨215315,18,3⟩,⟨109137,19,5⟩,
  ⟨221277,18,5⟩,⟨224289,18,5⟩,⟨14211,22,7⟩,⟨230511,18,7⟩,⟨116847,19,5⟩,⟨236909,18,3⟩,
  ⟨240179,18,3⟩,⟨243495,18,11⟩,⟨246855,18,13⟩,⟨125127,19,5⟩,⟨63425,20,3⟩,⟨64299,20,7⟩,
  ⟨260745,18,7⟩,⟨66083,20,3⟩,⟨268071,18,7⟩,⟨531,27,5⟩,⟨68925,20,11⟩,⟨279581,18,3⟩,
  ⟨141771,19,5⟩,⟨287565,18,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked4 : checks (Proth.num ⟨287565,18,11⟩) (Proth.num ⟨1615,23,3⟩) primes4=true := by decide +kernel

private theorem interval4 : Covers (Proth.num ⟨1615,23,3⟩) (Proth.num ⟨287565,18,11⟩) := certified _ _ _ (by decide +kernel) checked4

private def primes5 : List Proth := [
  ⟨291617,18,3⟩,⟨147877,19,3⟩,⟨299945,18,3⟩,⟨304179,18,5⟩,⟨1205,26,3⟩,⟨312845,18,3⟩,
  ⟨158643,19,11⟩,⟨321777,18,5⟩,⟨326345,18,3⟩,⟨330965,18,3⟩,⟨20979,22,5⟩,⟨42553,21,3⟩,
  ⟨172627,19,3⟩,⟨350147,18,3⟩,⟨177555,19,17⟩,⟨22509,22,5⟩,⟨365259,18,5⟩,⟨370425,18,7⟩,
  ⟨375675,18,7⟩,⟨381009,18,5⟩,⟨386399,18,3⟩,⟨195927,19,5⟩,⟨397419,18,5⟩,⟨50379,21,5⟩,
  ⟨25547,22,3⟩,⟨414539,18,3⟩,⟨210205,19,3⟩,⟨426375,18,19⟩,⟨13513,23,3⟩,⟨109635,20,11⟩,
  ⟨444765,18,7⟩,⟨225535,19,3⟩,⟨457461,18,13⟩,⟨463955,18,3⟩,⟨117633,20,5⟩,⟨477195,18,13⟩,
  ⟨120993,20,5⟩,⟨490845,18,11⟩,⟨497811,18,7⟩,⟨252423,19,7⟩,⟨256005,19,7⟩,⟨129819,20,7⟩,
  ⟨263311,19,3⟩,⟨267151,19,3⟩,⟨135521,20,3⟩,⟨274995,19,11⟩,⟨139499,20,3⟩,⟨141533,20,3⟩,
  ⟨287157,19,5⟩,⟨145671,20,5⟩,⟨295585,19,3⟩,⟨149945,20,3⟩,⟨152129,20,3⟩,⟨308685,19,41⟩,
  ⟨313183,19,3⟩,⟨317727,19,5⟩,⟨322351,19,3⟩,⟨40881,22,7⟩,⟨41475,22,11⟩,⟨336631,19,3⟩,
  ⟨170759,20,3⟩,⟨21655,23,3⟩,⟨87883,21,3⟩,⟨22291,23,3⟩,⟨361837,19,3⟩,⟨183545,20,3⟩,
  ⟨93109,21,3⟩,⟨188931,20,5⟩,⟨191681,20,3⟩,⟨388947,19,5⟩,⟨394597,19,3⟩,⟨400353,19,13⟩,
  ⟨406191,19,5⟩,⟨412111,19,3⟩,⟨418111,19,3⟩,⟨212105,20,3⟩,⟨53799,22,5⟩,⟨218331,20,5⟩,
  ⟨221513,20,3⟩,⟨28093,23,3⟩,⟨114007,21,3⟩,⟨462655,19,3⟩,⟨469393,19,3⟩,⟨476203,19,3⟩,
  ⟨483135,19,13⟩,⟨490165,19,3⟩,⟨497305,19,3⟩,⟨252275,20,3⟩,⟨63987,22,5⟩,⟨519357,19,5⟩,
  ⟨526927,19,3⟩,⟨267395,20,3⟩,⟨271391,20,3⟩,⟨275441,20,3⟩,⟨279561,20,5⟩,⟨567463,19,3⟩,
  ⟨143989,21,3⟩,⟨584565,19,31⟩,⟨593313,19,11⟩,⟨301089,20,7⟩,⟨305595,20,13⟩,⟨620335,19,3⟩,
  ⟨629607,19,5⟩,⟨319515,20,11⟩,⟨648595,19,3⟩,⟨329145,20,7⟩,⟨668131,19,3⟩,⟨339063,20,5⟩,
  ⟨344139,20,7⟩,⟨349281,20,5⟩,⟨709011,19,5⟩,⟨719623,19,3⟩,⟨182599,21,3⟩,⟨370665,20,11⟩,
  ⟨752427,19,5⟩,⟨763687,19,3⟩,⟨775105,19,3⟩,⟨393351,20,5⟩,⟨399225,20,13⟩,⟨810393,19,7⟩,
  ⟨205627,21,3⟩,⟨834813,19,11⟩,⟨423651,20,5⟩,⟨859987,19,3⟩,⟨872841,19,5⟩,⟨110735,22,3⟩,
  ⟨224785,21,3⟩,⟨912601,19,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked5 : checks (Proth.num ⟨912601,19,3⟩) (Proth.num ⟨287565,18,11⟩) primes5=true := by decide +kernel

private theorem interval5 : Covers (Proth.num ⟨287565,18,11⟩) (Proth.num ⟨912601,19,3⟩) := certified _ _ _ (by decide +kernel) checked5

private def primes6 : List Proth := [
  ⟨926227,19,3⟩,⟨940083,19,7⟩,⟨954123,19,11⟩,⟨968401,19,3⟩,⟨491433,20,5⟩,⟨997573,19,3⟩,
  ⟨1012501,19,3⟩,⟨1027627,19,3⟩,⟨1043011,19,3⟩,⟨529305,20,29⟩,⟨537405,20,37⟩,⟨545645,20,3⟩,
  ⟨554019,20,7⟩,⟨140631,22,7⟩,⟨571155,20,7⟩,⟨289959,21,5⟩,⟨588815,20,3⟩,⟨149457,22,5⟩,
  ⟨607005,20,11⟩,⟨616311,20,5⟩,⟨625763,20,3⟩,⟨317683,21,3⟩,⟨315,31,11⟩,⟨655005,20,11⟩,
  ⟨166265,22,3⟩,⟨675269,20,3⟩,⟨685623,20,5⟩,⟨696143,20,3⟩,⟨353415,21,7⟩,⟨358825,21,3⟩,
  ⟨364327,21,3⟩,⟨369909,21,5⟩,⟨187791,22,17⟩,⟨762675,20,7⟩,⟨193587,22,5⟩,⟨786233,20,3⟩,
  ⟨798303,20,5⟩,⟨405273,21,5⟩,⟨822969,20,13⟩,⟨208901,22,3⟩,⟨106051,23,3⟩,⟨861431,20,3⟩,
  ⟨874655,20,3⟩,⟨888069,20,11⟩,⟨901703,20,3⟩,⟨228885,22,11⟩,⟨464797,21,3⟩,⟨943859,20,3⟩,
  ⟨479173,21,3⟩,⟨973061,20,3⟩,⟨246999,22,5⟩,⟨125395,23,3⟩,⟨509277,21,7⟩,⟨258545,22,3⟩,
  ⟨131253,23,11⟩,⟨133317,23,5⟩,⟨135415,23,3⟩,⟨275087,22,3⟩,⟨558789,21,5⟩,⟨567583,21,3⟩,
  ⟨288245,22,3⟩,⟨292779,22,5⟩,⟨594769,21,3⟩,⟨604113,21,5⟩,⟨613617,21,11⟩,⟨311637,22,5⟩,
  ⟨158265,23,7⟩,⟨321507,22,5⟩,⟨326567,22,3⟩,⟨331691,22,3⟩,⟨673819,21,3⟩,⟨684415,21,3⟩,
  ⟨695179,21,3⟩,⟨176523,23,7⟩,⟨717205,21,3⟩,⟨91061,24,3⟩,⟨92493,24,5⟩,⟨751545,21,11⟩,
  ⟨763363,21,3⟩,⟨775369,21,3⟩,⟨787507,21,3⟩,⟨49993,25,3⟩,⟨812475,21,7⟩,⟨412617,22,5⟩,
  ⟨209553,23,13⟩,⟨425685,22,7⟩,⟨864763,21,3⟩,⟨878365,21,3⟩,⟨892189,21,3⟩,⟨906219,21,5⟩,
  ⟨920473,21,3⟩,⟨233737,23,3⟩,⟨949653,21,5⟩,⟨964599,21,5⟩,⟨489875,22,3⟩,⟨995169,21,5⟩,
  ⟨505407,22,5⟩,⟨513351,22,13⟩,⟨1042857,21,19⟩,⟨529619,22,3⟩,⟨538155,22,11⟩,⟨267,33,7⟩,
  ⟨555627,22,5⟩,⟨141143,24,3⟩,⟨71707,25,3⟩,⟨582899,22,3⟩,⟨592287,22,5⟩,⟨300913,23,3⟩,
  ⟨305763,23,23⟩,⟨310681,23,3⟩,⟨39461,26,3⟩,⟨40097,26,3⟩,⟨651885,22,7⟩,⟨331195,23,3⟩,
  ⟨673065,22,7⟩,⟨341955,23,7⟩,⟨694935,22,7⟩,⟨176531,24,3⟩,⟨358753,23,3⟩,⟨45567,26,5⟩,
  ⟨740819,22,3⟩,⟨376381,23,3⟩,⟨764871,22,11⟩,⟨777179,22,3⟩,⟨789695,22,3⟩,⟨802385,22,3⟩,
  ⟨815285,22,3⟩,⟨414213,23,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked6 : checks (Proth.num ⟨414213,23,7⟩) (Proth.num ⟨912601,19,3⟩) primes6=true := by decide +kernel

private theorem interval6 : Covers (Proth.num ⟨912601,19,3⟩) (Proth.num ⟨414213,23,7⟩) := certified _ _ _ (by decide +kernel) checked6

private def primes7 : List Proth := [
  ⟨841767,22,5⟩,⟨855315,22,31⟩,⟨108637,25,3⟩,⟨883107,22,5⟩,⟨897317,22,3⟩,⟨113973,25,5⟩,
  ⟨115809,25,5⟩,⟨941399,22,3⟩,⟨956559,22,5⟩,⟨242993,24,3⟩,⟨987629,22,3⟩,⟨1003551,22,7⟩,
  ⟨254925,24,7⟩,⟨518035,23,3⟩,⟨526377,23,5⟩,⟨33441,27,5⟩,⟨135969,25,5⟩,⟨34551,27,5⟩,
  ⟨35121,27,5⟩,⟨571203,23,31⟩,⟨567,33,29⟩,⟨590187,23,5⟩,⟨149979,25,5⟩,⟨609807,23,5⟩,
  ⟨309933,24,5⟩,⟨630091,23,3⟩,⟨640435,23,3⟩,⟨650991,23,5⟩,⟨165433,25,3⟩,⟨336309,24,7⟩,
  ⟨10683,29,5⟩,⟨347493,24,5⟩,⟨88305,26,11⟩,⟨359049,24,13⟩,⟨729927,23,5⟩,⟨741975,23,17⟩,
  ⟨754171,23,3⟩,⟨766615,23,3⟩,⟨779251,23,3⟩,⟨396053,24,3⟩,⟨805177,23,3⟩,⟨818461,23,3⟩,
  ⟨831967,23,3⟩,⟨845685,23,29⟩,⟨859623,23,7⟩,⟨873811,23,3⟩,⟨222057,25,7⟩,⟨451439,24,3⟩,
  ⟨458879,24,3⟩,⟨932895,23,7⟩,⟨237073,25,3⟩,⟨240985,25,3⟩,⟨979843,23,3⟩,⟨995991,23,5⟩,
  ⟨1012425,23,19⟩,⟨1029127,23,3⟩,⟨523053,24,5⟩,⟨531671,24,3⟩,⟨540605,24,3⟩,⟨549695,24,3⟩,
  ⟨139739,26,3⟩,⟨284197,25,3⟩,⟨577983,24,5⟩,⟨293859,25,5⟩,⟨149411,26,3⟩,⟨607733,24,3⟩,
  ⟨308997,25,7⟩,⟨314209,25,3⟩,⟨159755,26,3⟩,⟨162449,26,3⟩,⟨660765,24,11⟩,⟨671921,24,3⟩,
  ⟨683265,24,7⟩,⟨694785,24,37⟩,⟨353257,25,3⟩,⟨718443,24,5⟩,⟨365263,25,3⟩,⟨11607,30,5⟩,
  ⟨755391,24,5⟩,⟨768149,24,3⟩,⟨390559,25,3⟩,⟨794301,24,5⟩,⟨807689,24,3⟩,⟨821315,24,3⟩,
  ⟨208791,26,7⟩,⟨849263,24,3⟩,⟨431799,25,5⟩,⟨219545,26,3⟩,⟨893009,24,3⟩,⟨227019,26,5⟩,
  ⟨115423,27,3⟩,⟨469483,25,3⟩,⟨954821,24,3⟩,⟨60683,28,3⟩,⟨987303,24,5⟩,⟨1003973,24,3⟩,
  ⟨1020923,24,3⟩,⟨1038165,24,7⟩,⟨65979,28,7⟩,⟨268457,26,3⟩,⟨546165,25,7⟩,⟨277791,26,11⟩,
  ⟨35323,29,3⟩,⟨71865,28,7⟩,⟨292421,26,3⟩,⟨148735,27,3⟩,⟨302607,26,5⟩,⟨615645,25,11⟩,
  ⟨156567,27,5⟩,⟨637059,25,5⟩,⟨648063,25,5⟩,⟨659257,25,3⟩,⟨335321,26,3⟩,⟨341099,26,3⟩,
  ⟨173493,27,17⟩,⟨88245,28,7⟩,⟨718147,25,3⟩,⟨730543,25,3⟩,⟨371577,26,5⟩,⟨47247,29,7⟩,
  ⟨768985,25,3⟩,⟨782245,25,3⟩,⟨795739,25,3⟩,⟨809455,25,3⟩,⟨823425,25,7⟩,⟨837595,25,3⟩,
  ⟨852043,25,3⟩,⟨866743,25,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked7 : checks (Proth.num ⟨866743,25,3⟩) (Proth.num ⟨414213,23,7⟩) primes7=true := by decide +kernel

private theorem interval7 : Covers (Proth.num ⟨414213,23,7⟩) (Proth.num ⟨866743,25,3⟩) := certified _ _ _ (by decide +kernel) checked7

private def primes8 : List Proth := [
  ⟨440849,26,3⟩,⟨896919,25,5⟩,⟨456171,26,7⟩,⟨464045,26,3⟩,⟨944119,25,3⟩,⟨960399,25,5⟩,
  ⟨122123,28,3⟩,⟨993799,25,3⟩,⟨1010949,25,5⟩,⟨257101,27,3⟩,⟨1046145,25,11⟩,⟨532049,26,3⟩,
  ⟨541391,26,3⟩,⟨275475,27,11⟩,⟨280327,27,3⟩,⟨71317,29,3⟩,⟨290295,27,19⟩,⟨590801,26,3⟩,
  ⟨601217,26,3⟩,⟨611819,26,3⟩,⟨622577,26,3⟩,⟨316771,27,3⟩,⟨322357,27,3⟩,⟨656037,26,5⟩,
  ⟨166905,28,7⟩,⟨339703,27,3⟩,⟨691401,26,7⟩,⟨703601,26,3⟩,⟨358005,27,13⟩,⟨364323,27,7⟩,
  ⟨741507,26,5⟩,⟨188639,28,3⟩,⟨767865,26,13⟩,⟨781415,26,3⟩,⟨198803,28,3⟩,⟨202313,28,3⟩,
  ⟨51471,30,13⟩,⟨52379,30,3⟩,⟨852839,26,3⟩,⟨867879,26,5⟩,⟨1725,35,17⟩,⟨898761,26,11⟩,
  ⟨457291,27,3⟩,⟨465361,27,3⟩,⟨118393,29,3⟩,⟨481923,27,7⟩,⟨490425,27,23⟩,⟨499063,27,3⟩,
  ⟨1015739,26,3⟩,⟨1033655,26,3⟩,⟨131485,29,3⟩,⟨535417,27,3⟩,⟨136269,29,5⟩,⟨138717,29,7⟩,
  ⟨282431,28,3⟩,⟨287525,28,3⟩,⟨585415,27,3⟩,⟨291,38,7⟩,⟨606715,27,3⟩,⟨19301,32,3⟩,
  ⟨628747,27,3⟩,⟨640065,27,7⟩,⟨162895,29,3⟩,⟨331661,28,3⟩,⟨84411,30,11⟩,⟨687471,27,5⟩,
  ⟨349931,28,3⟩,⟨22265,32,3⟩,⟨181333,29,3⟩,⟨369209,28,3⟩,⟨46983,31,19⟩,⟨382643,28,3⟩,
  ⟨779053,27,3⟩,⟨793101,27,5⟩,⟨807375,27,7⟩,⟨205485,29,11⟩,⟨836737,27,3⟩,⟨106479,30,5⟩,
  ⟨216799,29,3⟩,⟨882837,27,5⟩,⟨898735,27,3⟩,⟨457473,28,5⟩,⟨232863,29,5⟩,⟨118529,30,3⟩,
  ⟨965313,27,7⟩,⟨982717,27,3⟩,⟨1000423,27,3⟩,⟨509231,28,3⟩,⟨518415,28,11⟩,⟨527739,28,11⟩,
  ⟨537453,28,5⟩,⟨273675,29,11⟩,⟨278709,29,5⟩,⟨567669,28,7⟩,⟨578123,28,3⟩,⟨588765,28,11⟩,
  ⟨299803,29,3⟩,⟨152661,30,11⟩,⟨621893,28,3⟩,⟨633341,28,3⟩,⟨645009,28,7⟩,⟨328443,29,5⟩,
  ⟨668979,28,7⟩,⟨42581,32,3⟩,⟨693833,28,3⟩,⟨353305,29,3⟩,⟨2811,36,5⟩,⟨366429,29,5⟩,
  ⟨746349,28,11⟩,⟨47505,32,11⟩,⟨12095,34,3⟩,⟨788319,28,13⟩,⟨401413,29,3⟩,⟨51101,32,3⟩,
  ⟨104083,31,3⟩,⟨847995,28,7⟩,⟨863601,28,5⟩,⟨879509,28,3⟩,⟨895713,28,5⟩,⟨912213,28,5⟩,
  ⟨929001,28,5⟩,⟨946109,28,3⟩,⟨963531,28,5⟩,⟨490639,29,3⟩,⟨999323,28,3⟩,⟨1017719,28,3⟩,
  ⟨1036449,28,7⟩,⟨131943,31,17⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked8 : checks (Proth.num ⟨131943,31,17⟩) (Proth.num ⟨866743,25,3⟩) primes8=true := by decide +kernel

private theorem interval8 : Covers (Proth.num ⟨866743,25,3⟩) (Proth.num ⟨131943,31,17⟩) := certified _ _ _ (by decide +kernel) checked8

private def primes9 : List Proth := [
  ⟨537687,29,11⟩,⟨547797,29,7⟩,⟨558069,29,5⟩,⟨568537,29,3⟩,⟨579205,29,3⟩,⟨295037,30,3⟩,
  ⟨300585,30,11⟩,⟨612463,29,3⟩,⟨623943,29,5⟩,⟨635679,29,5⟩,⟨647599,29,3⟩,⟨329879,30,3⟩,
  ⟨672163,29,3⟩,⟨684805,29,3⟩,⟨348839,30,3⟩,⟨355397,30,3⟩,⟨362075,30,3⟩,⟨737739,29,5⟩,
  ⟨751569,29,5⟩,⟨765705,29,11⟩,⟨780039,29,5⟩,⟨397355,30,3⟩,⟨809637,29,23⟩,⟨412431,30,11⟩,
  ⟨840375,29,7⟩,⟨856159,29,3⟩,⟨218065,31,3⟩,⟨222163,31,3⟩,⟨905353,29,3⟩,⟨230593,31,3⟩,
  ⟨939717,29,7⟩,⟨957379,29,3⟩,⟨975357,29,7⟩,⟨496851,30,11⟩,⟨1012393,29,3⟩,⟨1031419,29,3⟩,
  ⟨262693,31,3⟩,⟨267735,31,17⟩,⟨68217,33,7⟩,⟨556185,30,11⟩,⟨566847,30,5⟩,⟨144429,32,7⟩,
  ⟨588771,30,7⟩,⟨600021,30,7⟩,⟨305763,31,7⟩,⟨623249,30,3⟩,⟨635175,30,7⟩,⟨647339,30,3⟩,
  ⟨329877,31,5⟩,⟨336207,31,5⟩,⟨342643,31,3⟩,⟨698385,30,7⟩,⟨22243,35,3⟩,⟨725421,30,13⟩,
  ⟨739275,30,11⟩,⟨753449,30,3⟩,⟨383953,31,3⟩,⟨391321,31,3⟩,⟨398827,31,3⟩,⟨812957,30,3⟩,
  ⟨414261,31,5⟩,⟨422205,31,11⟩,⟨107575,33,3⟩,⟨219279,32,7⟩,⟨893949,30,5⟩,⟨911085,30,11⟩,
  ⟨464281,31,3⟩,⟨473187,31,5⟩,⟨482265,31,11⟩,⟨245759,32,3⟩,⟨500941,31,3⟩,⟨255269,32,3⟩,
  ⟨1040669,30,3⟩,⟨530281,31,3⟩,⟨540655,31,3⟩,⟨8613,37,5⟩,⟨140499,33,5⟩,⟨572995,31,3⟩,
  ⟨146053,33,3⟩,⟨595627,31,3⟩,⟨75909,34,5⟩,⟨309569,32,3⟩,⟨631197,31,5⟩,⟨160885,33,3⟩,
  ⟨656091,31,5⟩,⟨668935,31,3⟩,⟨42625,35,3⟩,⟨347663,32,3⟩,⟨354449,32,3⟩,⟨722761,31,3⟩,
  ⟨736911,31,5⟩,⟨751335,31,7⟩,⟨47875,35,3⟩,⟨390485,32,3⟩,⟨398111,32,3⟩,⟨405899,32,3⟩,
  ⟨25865,36,3⟩,⟨843871,31,3⟩,⟨215097,33,7⟩,⟨877213,31,3⟩,⟨894355,31,3⟩,⟨455925,32,11⟩,
  ⟨929701,31,3⟩,⟨947893,31,3⟩,⟨966441,31,5⟩,⟨985347,31,5⟩,⟨1004551,31,3⟩,⟨1024183,31,3⟩,
  ⟨130529,34,3⟩,⟨266155,33,3⟩,⟨271459,33,3⟩,⟨553721,32,3⟩,⟨564771,32,5⟩,⟨144011,34,3⟩,
  ⟨587535,32,7⟩,⟨299619,33,5⟩,⟨152799,34,5⟩,⟨311695,33,3⟩,⟨158957,34,3⟩,⟨81063,35,17⟩,
  ⟨82677,35,5⟩,⟨674591,32,3⟩,⟨344007,33,7⟩,⟨87717,35,5⟩,⟨357853,33,3⟩,⟨182489,34,3⟩,
  ⟨186131,34,3⟩,⟨759369,32,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked9 : checks (Proth.num ⟨759369,32,7⟩) (Proth.num ⟨131943,31,17⟩) primes9=true := by decide +kernel

private theorem interval9 : Covers (Proth.num ⟨131943,31,17⟩) (Proth.num ⟨759369,32,7⟩) := certified _ _ _ (by decide +kernel) checked9

private def primes10 : List Proth := [
  ⟨387249,33,5⟩,⟨197487,34,5⟩,⟨402837,33,7⟩,⟨821751,32,5⟩,⟨419073,33,5⟩,⟨213717,34,5⟩,
  ⟨871925,32,3⟩,⟨889319,32,3⟩,⟨453535,33,3⟩,⟨462573,33,5⟩,⟨471799,33,3⟩,⟨481185,33,11⟩,
  ⟨981555,32,19⟩,⟨1001145,32,7⟩,⟨1021119,32,13⟩,⟨1041465,32,7⟩,⟨531117,33,7⟩,⟨67739,36,3⟩,
  ⟨276441,34,7⟩,⟨564129,33,5⟩,⟨575565,33,11⟩,⟨73409,36,3⟩,⟨74901,36,5⟩,⟨611389,33,3⟩,
  ⟨155955,35,7⟩,⟨159127,35,3⟩,⟨649447,33,3⟩,⟨165663,35,11⟩,⟨676125,33,7⟩,⟨689869,33,3⟩,
  ⟨175975,35,3⟩,⟨718219,33,3⟩,⟨366405,34,7⟩,⟨747697,33,3⟩,⟨190725,35,29⟩,⟨194605,35,3⟩,
  ⟨198555,35,11⟩,⟨810363,33,5⟩,⟨826845,33,11⟩,⟨843667,33,3⟩,⟨107603,36,3⟩,⟨439167,34,5⟩,
  ⟨896187,33,17⟩,⟨457209,34,5⟩,⟨933007,33,3⟩,⟨59497,37,3⟩,⟨971319,33,5⟩,⟨495531,34,7⟩,
  ⟨1011219,33,5⟩,⟨1031779,33,3⟩,⟨131595,36,7⟩,⟨134321,36,3⟩,⟨34275,38,11⟩,⟨139931,36,3⟩,
  ⟨71415,37,7⟩,⟨583145,34,3⟩,⟨18601,39,3⟩,⟨75945,37,17⟩,⟨310065,35,11⟩,⟨79123,37,3⟩,
  ⟨646079,34,3⟩,⟨659421,34,11⟩,⟨673067,34,3⟩,⟨686991,34,7⟩,⟨350595,35,11⟩,⟨715725,34,7⟩,
  ⟨730535,34,3⟩,⟨745661,34,3⟩,⟨380517,35,5⟩,⟨194195,36,3⟩,⟨792875,34,3⟩,⟨404653,35,3⟩,
  ⟨826065,34,19⟩,⟨843149,34,3⟩,⟨215153,36,3⟩,⟨878445,34,7⟩,⟨7005,41,7⟩,⟨3575,42,3⟩,
  ⟨934151,34,3⟩,⟨953499,34,5⟩,⟨973251,34,11⟩,⟨993339,34,5⟩,⟨506965,35,3⟩,⟨517465,35,3⟩,
  ⟨264095,36,3⟩,⟨539341,35,3⟩,⟨550725,35,13⟩,⟨281175,36,7⟩,⟨574185,35,13⟩,⟨293151,36,5⟩,
  ⟨598677,35,5⟩,⟨611317,35,3⟩,⟨624195,35,7⟩,⟨318683,36,3⟩,⟨325401,36,5⟩,⟨332253,36,5⟩,
  ⟨169633,37,3⟩,⟨692857,35,3⟩,⟨707467,35,3⟩,⟨722317,35,3⟩,⟨368781,36,5⟩,⟨753133,35,3⟩,
  ⟨768973,35,3⟩,⟨785157,35,5⟩,⟨801727,35,3⟩,⟨818643,35,11⟩,⟨835927,35,3⟩,⟨853575,35,7⟩,
  ⟨871507,35,3⟩,⟨889893,35,7⟩,⟨908677,35,3⟩,⟨231955,37,3⟩,⟨947401,35,3⟩,⟨241849,37,3⟩,
  ⟨987813,35,11⟩,⟨504323,36,3⟩,⟨1029927,35,5⟩,⟨1027,45,3⟩,⟨537125,36,3⟩,⟨548669,36,3⟩,
  ⟨280203,37,5⟩,⟨572423,36,3⟩,⟨584709,36,7⟩,⟨298633,37,3⟩,⟨152525,38,3⟩,⟨623211,36,5⟩,
  ⟨318297,37,13⟩,⟨650273,36,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked10 : checks (Proth.num ⟨650273,36,3⟩) (Proth.num ⟨759369,32,7⟩) primes10=true := by decide +kernel

private theorem interval10 : Covers (Proth.num ⟨759369,32,7⟩) (Proth.num ⟨650273,36,3⟩) := certified _ _ _ (by decide +kernel) checked10

private def primes11 : List Proth := [
  ⟨166049,38,3⟩,⟨84807,39,5⟩,⟨693021,36,5⟩,⟨176979,38,5⟩,⟨723059,36,3⟩,⟨738569,36,3⟩,
  ⟨377217,37,7⟩,⟨770651,36,3⟩,⟨393579,37,5⟩,⟨402037,37,3⟩,⟨821331,36,5⟩,⟨838979,36,3⟩,
  ⟨428493,37,5⟩,⟨875403,36,5⟩,⟨894221,36,3⟩,⟨228357,38,5⟩,⟨933053,36,3⟩,⟨953093,36,3⟩,
  ⟨3803,44,3⟩,⟨497247,37,11⟩,⟨507933,37,5⟩,⟨1037691,36,5⟩,⟨132495,39,7⟩,⟨541573,37,3⟩,
  ⟨276705,38,7⟩,⟨565513,37,3⟩,⟨577885,37,3⟩,⟨590505,37,11⟩,⟨603415,37,3⟩,⟨616609,37,3⟩,
  ⟨630097,37,3⟩,⟨643857,37,7⟩,⟨657937,37,3⟩,⟨672303,37,5⟩,⟨343497,38,5⟩,⟨702009,37,5⟩,
  ⟨717325,37,3⟩,⟨183253,39,3⟩,⟨749035,37,3⟩,⟨382709,38,3⟩,⟨48885,41,7⟩,⟨399635,38,3⟩,
  ⟨816733,37,3⟩,⟨208635,39,11⟩,⟨852795,37,11⟩,⟨217851,39,5⟩,⟨890469,37,5⟩,⟨7109,44,3⟩,
  ⟨232465,39,3⟩,⟨950205,37,7⟩,⟨970957,37,3⟩,⟨496085,38,3⟩,⟨1013865,37,11⟩,⟨1036045,37,3⟩,
  ⟨529335,38,7⟩,⟨541115,38,3⟩,⟨8643,44,5⟩,⟨282717,39,5⟩,⟨577965,38,11⟩,⟨590807,38,3⟩,
  ⟨603911,38,3⟩,⟨308677,39,3⟩,⟨631061,38,3⟩,⟨645101,38,3⟩,⟨164865,40,7⟩,⟨674129,38,3⟩,
  ⟨689105,38,3⟩,⟨176109,40,7⟩,⟨720099,38,5⟩,⟨736095,38,13⟩,⟨376233,39,17⟩,⟨769211,38,3⟩,
  ⟨786327,38,5⟩,⟨200945,40,3⟩,⟨821675,38,3⟩,⟨839939,38,3⟩,⟨858587,38,3⟩,⟨877695,38,59⟩,
  ⟨897209,38,3⟩,⟨917177,38,3⟩,⟨468787,39,3⟩,⟨958445,38,3⟩,⟨244943,40,3⟩,⟨500793,39,7⟩,
  ⟨255971,40,3⟩,⟨65417,42,3⟩,⟨267491,40,3⟩,⟨273543,40,5⟩,⟨559473,39,23⟩,⟨572143,39,3⟩,
  ⟨292533,40,5⟩,⟨598257,39,5⟩,⟨611805,39,11⟩,⟨156409,41,3⟩,⟨319889,40,3⟩,⟨40891,43,3⟩,
  ⟨669067,39,3⟩,⟨684217,39,3⟩,⟨10933,45,3⟩,⟨357753,40,5⟩,⟨365855,40,3⟩,⟨187065,41,7⟩,
  ⟨765207,39,5⟩,⟨782527,39,3⟩,⟨800191,39,3⟩,⟨204573,41,5⟩,⟨836787,39,5⟩,⟨427865,40,3⟩,
  ⟨875037,39,5⟩,⟨894853,39,3⟩,⟨114389,42,3⟩,⟨467919,40,7⟩,⟨239257,41,3⟩,⟨489339,40,7⟩,
  ⟨1000833,39,7⟩,⟨511739,40,3⟩,⟨1046625,39,7⟩,⟨133791,42,11⟩,⟨17109,45,5⟩,⟨280039,41,3⟩,
  ⟨286489,41,3⟩,⟨586113,40,5⟩,⟨599573,40,3⟩,⟨613361,40,3⟩,⟨627483,40,5⟩,⟨641913,40,5⟩,
  ⟨656681,40,3⟩,⟨671789,40,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked11 : checks (Proth.num ⟨671789,40,3⟩) (Proth.num ⟨650273,36,3⟩) primes11=true := by decide +kernel

private theorem interval11 : Covers (Proth.num ⟨650273,36,3⟩) (Proth.num ⟨671789,40,3⟩) := certified _ _ _ (by decide +kernel) checked11

private def primes12 : List Proth := [
  ⟨85905,43,7⟩,⟨175761,42,19⟩,⟨359599,41,3⟩,⟨735741,40,5⟩,⟨752681,40,3⟩,⟨770015,40,3⟩,
  ⟨787739,40,3⟩,⟨805853,40,3⟩,⟨412195,41,3⟩,⟨843341,40,3⟩,⟨862743,40,5⟩,⟨110323,43,3⟩,
  ⟨902855,40,3⟩,⟨923645,40,3⟩,⟨472437,41,17⟩,⟨966573,40,5⟩,⟨988829,40,3⟩,⟨63225,44,13⟩,
  ⟨1034895,40,7⟩,⟨264665,42,3⟩,⟨541707,41,7⟩,⟨4331,48,3⟩,⟨141831,43,5⟩,⟨580569,41,5⟩,
  ⟨297051,42,7⟩,⟨608013,41,5⟩,⟨622237,41,3⟩,⟨79599,44,7⟩,⟨651687,41,11⟩,⟨333459,42,5⟩,
  ⟨341255,42,3⟩,⟨698485,41,3⟩,⟨178707,43,5⟩,⟨731547,41,7⟩,⟨187153,43,3⟩,⟨766137,41,13⟩,
  ⟨784059,41,5⟩,⟨50149,45,3⟩,⟨821173,41,3⟩,⟨840379,41,3⟩,⟨215007,43,5⟩,⟨110019,44,17⟩,
  ⟨450381,42,7⟩,⟨921849,41,5⟩,⟨943435,41,3⟩,⟨965503,41,3⟩,⟨61755,45,7⟩,⟨126399,44,17⟩,
  ⟨1034869,41,3⟩,⟨529517,42,3⟩,⟨542105,42,3⟩,⟨554999,42,3⟩,⟨568197,42,5⟩,⟨581709,42,5⟩,
  ⟨595515,42,11⟩,⟨38105,46,3⟩,⟨624167,42,3⟩,⟨319491,43,5⟩,⟨327091,43,3⟩,⟨669729,42,5⟩,
  ⟨685659,42,5⟩,⟨175493,44,3⟩,⟨718655,42,3⟩,⟨735747,42,5⟩,⟨753239,42,3⟩,⟨771155,42,3⟩,
  ⟨12335,48,3⟩,⟨808221,42,7⟩,⟨413721,43,5⟩,⟨423565,43,3⟩,⟨108409,45,3⟩,⟨221975,44,3⟩,
  ⟨909017,42,3⟩,⟨232659,44,17⟩,⟨476371,43,3⟩,⟨121927,45,3⟩,⟨499311,43,5⟩,⟨1022357,42,3⟩,
  ⟨261663,44,5⟩,⟨133945,45,3⟩,⟨4287,50,5⟩,⟨70245,46,17⟩,⟨143887,45,3⟩,⟨589467,43,5⟩,
  ⟨603687,43,5⟩,⟨309135,44,11⟩,⟨633213,43,11⟩,⟨648525,43,7⟩,⟨664203,43,7⟩,⟨680257,43,3⟩,
  ⟨348351,44,5⟩,⟨713511,43,5⟩,⟨365381,44,3⟩,⟨748413,43,7⟩,⟨383253,44,5⟩,⟨98127,46,5⟩,
  ⟨803973,43,31⟩,⟨823383,43,7⟩,⟨52705,47,3⟩,⟨431831,44,3⟩,⟨221127,45,11⟩,⟨226473,45,5⟩,
  ⟨463899,44,7⟩,⟨14847,49,13⟩,⟨486593,44,3⟩,⟨249177,45,11⟩,⟨31899,48,11⟩,⟨261363,45,5⟩,
  ⟨267675,45,7⟩,⟨548405,44,3⟩,⟨561873,44,5⟩,⟨71953,47,3⟩,⟨589745,44,3⟩,⟨604229,44,3⟩,
  ⟨309517,45,3⟩,⟨158547,46,5⟩,⟨162437,46,3⟩,⟨665705,44,3⟩,⟨682059,44,11⟩,⟨698793,44,5⟩,
  ⟨715953,44,5⟩,⟨733509,44,23⟩,⟨751529,44,3⟩,⟨769991,44,3⟩,⟨98613,47,7⟩,⟨202071,46,11⟩,
  ⟨828075,44,11⟩,⟨848403,44,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked12 : checks (Proth.num ⟨848403,44,5⟩) (Proth.num ⟨671789,40,3⟩) primes12=true := by decide +kernel

private theorem interval12 : Covers (Proth.num ⟨671789,40,3⟩) (Proth.num ⟨848403,44,5⟩) := certified _ _ _ (by decide +kernel) checked12

private def primes13 : List Proth := [
  ⟨217311,46,7⟩,⟨445293,45,5⟩,⟨912441,44,5⟩,⟨467425,45,3⟩,⟨239435,46,3⟩,⟨981261,44,5⟩,
  ⟨1005359,44,3⟩,⟨257511,46,11⟩,⟨527673,45,5⟩,⟨540745,45,3⟩,⟨554217,45,7⟩,⟨568045,45,3⟩,
  ⟨582199,45,3⟩,⟨298355,46,3⟩,⟨611599,45,3⟩,⟨626845,45,3⟩,⟨40155,49,7⟩,⟨164623,47,3⟩,
  ⟨337421,46,3⟩,⟨172915,47,3⟩,⟨354459,46,5⟩,⟨363299,46,3⟩,⟨744723,45,5⟩,⟨381647,46,3⟩,
  ⟨782329,45,3⟩,⟨400919,46,3⟩,⟨821823,45,5⟩,⟨842307,45,13⟩,⟨863217,45,11⟩,⟨442371,46,11⟩,
  ⟨28337,50,3⟩,⟨464691,46,7⟩,⟨238141,47,3⟩,⟨976303,45,3⟩,⟨62539,49,3⟩,⟨128195,48,3⟩,
  ⟨32847,50,5⟩,⟨269425,47,3⟩,⟨276243,47,7⟩,⟨283231,47,3⟩,⟨290395,47,3⟩,⟨595497,46,5⟩,
  ⟨38159,50,3⟩,⟨625985,46,3⟩,⟨641829,46,5⟩,⟨20565,51,7⟩,⟨674681,46,3⟩,⟨691755,46,7⟩,
  ⟨709269,46,5⟩,⟨363603,47,7⟩,⟨745607,46,3⟩,⟨382245,47,11⟩,⟨783815,46,3⟩,⟨803625,46,7⟩,
  ⟨411987,47,5⟩,⟨844827,46,5⟩,⟨433113,47,7⟩,⟨111019,49,3⟩,⟨227663,48,3⟩,⟨933719,46,3⟩,
  ⟨957371,46,3⟩,⟨981611,46,3⟩,⟨125803,49,3⟩,⟨515953,47,3⟩,⟨132253,49,3⟩,⟨67827,50,5⟩,
  ⟨278273,48,3⟩,⟨285419,48,3⟩,⟨585517,47,3⟩,⟨600567,47,5⟩,⟨616005,47,7⟩,⟨631713,47,7⟩,
  ⟨647941,47,3⟩,⟨664603,47,3⟩,⟨681691,47,3⟩,⟨699223,47,3⟩,⟨89639,50,3⟩,⟨735543,47,7⟩,
  ⟨754395,47,7⟩,⟨386895,48,11⟩,⟨24801,52,5⟩,⟨814041,47,5⟩,⟨834955,47,3⟩,⟨428175,48,7⟩,
  ⟨219589,49,3⟩,⟨450455,48,3⟩,⟨462021,48,5⟩,⟨236949,49,5⟩,⟨972135,47,23⟩,⟨997137,47,5⟩,
  ⟨511383,48,5⟩,⟨131127,50,5⟩,⟨269083,49,3⟩,⟨276105,49,7⟩,⟨283303,49,3⟩,⟨581393,48,3⟩,
  ⟨596553,48,5⟩,⟨153021,50,13⟩,⟨628061,48,3⟩,⟨322225,49,3⟩,⟨165317,50,3⟩,⟨42405,52,13⟩,
  ⟨87021,51,5⟩,⟨714315,48,19⟩,⟨366477,49,11⟩,⟨752051,48,3⟩,⟨385833,49,5⟩,⟨791781,48,5⟩,
  ⟨812435,48,3⟩,⟨104203,51,3⟩,⟨855351,48,5⟩,⟨877661,48,3⟩,⟨225141,50,13⟩,⟨462025,49,3⟩,
  ⟨948159,48,7⟩,⟨30403,53,3⟩,⟨124777,51,3⟩,⟨512103,49,5⟩,⟨262727,50,3⟩,⟨269685,50,11⟩,
  ⟨276819,50,5⟩,⟨284105,50,3⟩,⟨145815,51,11⟩,⟨299349,50,5⟩,⟨614545,49,3⟩,⟨157687,51,3⟩,
  ⟨2529,57,5⟩,⟨664555,49,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked13 : checks (Proth.num ⟨664555,49,3⟩) (Proth.num ⟨848403,44,5⟩) primes13=true := by decide +kernel

private theorem interval13 : Covers (Proth.num ⟨848403,44,5⟩) (Proth.num ⟨664555,49,3⟩) := certified _ _ _ (by decide +kernel) checked13

private def primes14 : List Proth := [
  ⟨21317,54,3⟩,⟨175053,51,11⟩,⟨22461,54,11⟩,⟨23055,54,11⟩,⟨757287,49,13⟩,⟨777343,49,3⟩,
  ⟨199483,51,3⟩,⟨204763,51,3⟩,⟨840717,49,7⟩,⟨107873,52,3⟩,⟨885825,49,7⟩,⟨28415,54,3⟩,
  ⟨933339,49,5⟩,⟨958047,49,23⟩,⟨983415,49,17⟩,⟨1009443,49,5⟩,⟨1036165,49,3⟩,⟨531795,50,7⟩,
  ⟨136509,52,17⟩,⟨560691,50,7⟩,⟨575727,50,5⟩,⟨295575,51,11⟩,⟨151755,52,13⟩,⟨623315,50,3⟩,
  ⟨640059,50,5⟩,⟨328615,51,3⟩,⟨674775,50,19⟩,⟨346425,51,7⟩,⟨711455,50,3⟩,⟨365281,51,3⟩,
  ⟨46887,54,5⟩,⟨192579,52,11⟩,⟨791007,50,5⟩,⟨812255,50,3⟩,⟨417037,51,3⟩,⟨53529,54,5⟩,
  ⟨439731,51,5⟩,⟨451537,51,3⟩,⟨115915,53,3⟩,⟨952235,50,3⟩,⟨977775,50,19⟩,⟨501961,51,3⟩,
  ⟨1030887,50,5⟩,⟨264645,52,7⟩,⟨135927,53,13⟩,⟨279243,52,5⟩,⟨2241,59,5⟩,⟨294645,52,7⟩,
  ⟨605331,51,5⟩,⟨621787,51,3⟩,⟨159663,53,5⟩,⟨656055,51,7⟩,⟨673891,51,3⟩,⟨692235,51,11⟩,
  ⟨711087,51,5⟩,⟨730455,51,13⟩,⟨750355,51,3⟩,⟨770797,51,3⟩,⟨791805,51,11⟩,⟨813357,51,5⟩,
  ⟨835525,51,3⟩,⟨858285,51,7⟩,⟨881641,51,3⟩,⟨905665,51,3⟩,⟨930315,51,7⟩,⟨238917,53,11⟩,
  ⟨981693,51,7⟩,⟨1008435,51,7⟩,⟨258967,53,3⟩,⟨266023,53,3⟩,⟨273327,53,7⟩,⟨561753,52,5⟩,
  ⟨577271,52,3⟩,⟨296605,53,3⟩,⟨609605,52,3⟩,⟨626441,52,3⟩,⟨160935,54,11⟩,⟨330753,53,5⟩,
  ⟨42483,56,5⟩,⟨349245,53,23⟩,⟨717789,52,17⟩,⟨737621,52,3⟩,⟨757995,52,11⟩,⟨389469,53,5⟩,
  ⟨50025,56,11⟩,⟨411223,53,3⟩,⟨422587,53,3⟩,⟨868533,52,5⟩,⟨446259,53,5⟩,⟨917181,52,5⟩,
  ⟨471265,53,3⟩,⟨484285,53,3⟩,⟨124417,55,3⟩,⟨1022805,52,23⟩,⟨525519,53,5⟩,⟨67529,56,3⟩,
  ⟨138831,55,5⟩,⟨570829,53,3⟩,⟨586813,53,3⟩,⟨301625,54,3⟩,⟨38757,57,11⟩,⟨637473,53,5⟩,
  ⟨163831,55,3⟩,⟨336827,54,3⟩,⟨346257,54,5⟩,⟨711919,53,3⟩,⟨731847,53,7⟩,⟨752329,53,3⟩,
  ⟨773403,53,5⟩,⟨795063,53,5⟩,⟨817317,53,7⟩,⟨105021,56,5⟩,⟨215917,55,3⟩,⟨443907,54,5⟩,
  ⟨456285,54,11⟩,⟨7329,60,11⟩,⟨964359,53,5⟩,⟨247845,55,7⟩,⟨509579,54,3⟩,⟨1047657,53,7⟩,
  ⟨269251,55,3⟩,⟨17305,59,3⟩,⟨569487,54,5⟩,⟨585659,54,3⟩,⟨602249,54,3⟩,⟨154833,56,5⟩,
  ⟨636911,54,3⟩,⟨655001,54,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked14 : checks (Proth.num ⟨655001,54,3⟩) (Proth.num ⟨664555,49,3⟩) primes14=true := by decide +kernel

private theorem interval14 : Covers (Proth.num ⟨664555,49,3⟩) (Proth.num ⟨655001,54,3⟩) := certified _ _ _ (by decide +kernel) checked14

private def primes15 : List Proth := [
  ⟨673601,54,3⟩,⟨692735,54,3⟩,⟨712391,54,3⟩,⟨366313,55,3⟩,⟨188339,56,3⟩,⟨387373,55,3⟩,
  ⟨398367,55,5⟩,⟨819359,54,3⟩,⟨842631,54,7⟩,⟨866555,54,3⟩,⟨891165,54,7⟩,⟨916467,54,5⟩,
  ⟨117807,57,13⟩,⟨121153,57,3⟩,⟨996741,54,19⟩,⟨1025007,54,5⟩,⟨263513,56,3⟩,⟨542181,55,5⟩,
  ⟨557787,55,5⟩,⟨143439,57,5⟩,⟨590271,55,5⟩,⟨151813,57,3⟩,⟨156177,57,17⟩,⟨642673,55,3⟩,
  ⟨661153,55,3⟩,⟨680187,55,5⟩,⟨174939,57,5⟩,⟨359909,56,3⟩,⟨740533,55,3⟩,⟨380909,56,3⟩,
  ⟨783685,55,3⟩,⟨806247,55,5⟩,⟨829405,55,3⟩,⟨106659,58,5⟩,⟨438905,56,3⟩,⟨451503,56,5⟩,
  ⟨464501,56,3⟩,⟨955725,55,7⟩,⟨245809,57,3⟩,⟨1011541,55,3⟩,⟨65041,59,3⟩,⟨133827,58,5⟩,
  ⟨68863,59,3⟩,⟨283485,57,7⟩,⟨145875,58,13⟩,⟨300259,57,3⟩,⟨618021,56,5⟩,⟨636015,56,7⟩,
  ⟨327277,57,3⟩,⟨673583,56,3⟩,⟨693219,56,7⟩,⟨178359,58,5⟩,⟨91777,59,3⟩,⟨755589,56,7⟩,
  ⟨97197,59,5⟩,⟨800261,56,3⟩,⟨205901,58,3⟩,⟨211901,58,3⟩,⟨436155,57,7⟩,⟨897705,56,7⟩,
  ⟨461935,57,3⟩,⟨475389,57,5⟩,⟨489255,57,29⟩,⟨1007021,56,3⟩,⟨1036355,56,3⟩,⟨133323,59,23⟩,
  ⟨549049,57,3⟩,⟨282629,58,3⟩,⟨290979,58,5⟩,⟨599107,57,3⟩,⟨616795,57,3⟩,⟨317505,58,11⟩,
  ⟨653679,57,5⟩,⟨672999,57,5⟩,⟨346419,58,5⟩,⟨713287,57,3⟩,⟨367161,58,7⟩,⟨756013,57,3⟩,
  ⟨48645,61,11⟩,⟨100163,60,3⟩,⟨103115,60,3⟩,⟨849283,57,3⟩,⟨874377,57,11⟩,⟨225043,59,3⟩,
  ⟨926755,57,3⟩,⟨477071,58,3⟩,⟨982339,57,3⟩,⟨1011277,57,3⟩,⟨520571,58,3⟩,⟨33497,62,3⟩,
  ⟨137969,60,3⟩,⟨284187,59,5⟩,⟨585351,58,7⟩,⟨602835,58,11⟩,⟨310431,59,5⟩,⟨159863,60,3⟩,
  ⟨658589,58,3⟩,⟨339141,59,5⟩,⟨349281,59,5⟩,⟨719445,58,11⟩,⟨185231,60,3⟩,⟨190775,60,3⟩,
  ⟨785919,58,5⟩,⟨202349,60,3⟩,⟨416803,59,3⟩,⟨107319,61,5⟩,⟨442107,59,5⟩,⟨910689,58,5⟩,
  ⟨234485,60,3⟩,⟨120753,61,5⟩,⟨994949,58,3⟩,⟨1024719,58,5⟩,⟨131923,61,3⟩,⟨543691,59,3⟩,
  ⟨560175,59,13⟩,⟨577161,59,5⟩,⟨148665,61,13⟩,⟨306345,60,11⟩,⟨631261,59,3⟩,⟨325179,60,7⟩,
  ⟨669985,59,3⟩,⟨690301,59,3⟩,⟨711195,59,7⟩,⟨366363,60,5⟩,⟨754881,59,5⟩,⟨388883,60,3⟩,
  ⟨801277,59,3⟩,⟨25799,64,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked15 : checks (Proth.num ⟨25799,64,3⟩) (Proth.num ⟨655001,54,3⟩) primes15=true := by decide +kernel

private theorem interval15 : Covers (Proth.num ⟨655001,54,3⟩) (Proth.num ⟨25799,64,3⟩) := certified _ _ _ (by decide +kernel) checked15

private def primes16 : List Proth := [
  ⟨850593,59,7⟩,⟨876375,59,11⟩,⟨902947,59,3⟩,⟨930325,59,3⟩,⟨479261,60,3⟩,⟨246885,61,23⟩,
  ⟨508743,60,5⟩,⟨524169,60,7⟩,⟨135011,62,3⟩,⟨556599,60,7⟩,⟨286825,61,3⟩,⟨591263,60,3⟩,
  ⟨609419,60,3⟩,⟨157031,62,3⟩,⟨647351,60,3⟩,⟨333615,61,11⟩,⟨687695,60,3⟩,⟨354405,61,11⟩,
  ⟨730571,60,3⟩,⟨47061,64,5⟩,⟨776045,60,3⟩,⟨799875,60,7⟩,⟨824439,60,13⟩,⟨849735,60,13⟩,
  ⟨218939,62,3⟩,⟨225659,62,3⟩,⟨930335,60,3⟩,⟨958901,60,3⟩,⟨30885,65,11⟩,⟨31833,65,5⟩,
  ⟨524923,61,3⟩,⟨541227,61,7⟩,⟨17439,66,5⟩,⟨287697,62,5⟩,⟨593229,61,5⟩,⟨611635,61,3⟩,
  ⟨315317,62,3⟩,⟨650223,61,5⟩,⟨167601,63,5⟩,⟨691207,61,3⟩,⟨712695,61,7⟩,⟨367421,62,3⟩,
  ⟨189417,63,5⟩,⟨390605,62,3⟩,⟨402749,62,3⟩,⟨830535,61,23⟩,⟨107039,64,3⟩,⟨882909,61,5⟩,
  ⟨455147,62,3⟩,⟨938589,61,5⟩,⟨967737,61,7⟩,⟨997797,61,7⟩,⟨1028803,61,3⟩,⟨265197,63,5⟩,
  ⟨547085,62,3⟩,⟨564281,62,3⟩,⟨36377,66,3⟩,⟨75033,65,5⟩,⟨619119,62,5⟩,⟨638577,62,5⟩,
  ⟨329313,63,13⟩,⟨679355,62,3⟩,⟨700667,62,3⟩,⟨180659,64,3⟩,⟨745349,62,3⟩,⟨24025,67,3⟩,
  ⟨792971,62,3⟩,⟨102237,65,7⟩,⟨421813,63,3⟩,⟨870179,62,3⟩,⟨448761,63,5⟩,⟨925769,62,3⟩,
  ⟨954899,62,3⟩,⟨492445,63,3⟩,⟨507945,63,11⟩,⟨523915,63,3⟩,⟨270203,64,3⟩,⟨278795,64,3⟩,
  ⟨575355,63,23⟩,⟨296841,64,5⟩,⟨306293,64,3⟩,⟨632091,63,5⟩,⟨326103,64,5⟩,⟨672981,63,5⟩,
  ⟨86801,66,3⟩,⟨716527,63,3⟩,⟨369671,64,3⟩,⟨190723,65,3⟩,⟨24599,68,3⟩,⟨203059,65,3⟩,
  ⟨838107,63,5⟩,⟨864807,63,5⟩,⟨892297,63,3⟩,⟨460359,64,7⟩,⟨950053,63,3⟩,⟨980323,63,3⟩,
  ⟨1011541,63,3⟩,⟨1043701,63,3⟩,⟨269217,65,7⟩,⟨555773,64,3⟩,⟨143411,66,3⟩,⟨592073,64,3⟩,
  ⟨76395,67,7⟩,⟨630825,64,19⟩,⟨651149,64,3⟩,⟨672071,64,3⟩,⟨693731,64,3⟩,⟨715941,64,5⟩,
  ⟨369493,65,3⟩,⟨762791,64,3⟩,⟨787335,64,7⟩,⟨406347,65,7⟩,⟨13107,70,5⟩,⟨865889,64,3⟩,
  ⟨446899,65,3⟩,⟨461305,65,3⟩,⟨238085,66,3⟩,⟨491503,65,3⟩,⟨126835,67,3⟩,⟨523699,65,3⟩,
  ⟨67569,68,7⟩,⟨558177,65,7⟩,⟨576357,65,7⟩,⟨297581,66,3⟩,⟨614493,65,5⟩,⟨634509,65,5⟩,
  ⟨163803,67,7⟩,⟨676579,65,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked16 : checks (Proth.num ⟨676579,65,3⟩) (Proth.num ⟨25799,64,3⟩) primes16=true := by decide +kernel

private theorem interval16 : Covers (Proth.num ⟨25799,64,3⟩) (Proth.num ⟨676579,65,3⟩) := certified _ _ _ (by decide +kernel) checked16

private def primes17 : List Proth := [
  ⟨174645,67,11⟩,⟨360669,66,5⟩,⟨744837,65,7⟩,⟨769065,65,23⟩,⟨794109,65,5⟩,⟨409985,66,3⟩,
  ⟨423351,66,13⟩,⟨218581,67,3⟩,⟨14107,71,3⟩,⟨932307,65,7⟩,⟨962719,65,3⟩,⟨994119,65,5⟩,
  ⟨128319,68,7⟩,⟨132491,68,3⟩,⟨547409,66,3⟩,⟨565457,66,3⟩,⟨584075,66,3⟩,⟨603245,66,3⟩,
  ⟨155789,68,3⟩,⟨321843,67,7⟩,⟨664935,66,11⟩,⟨686855,66,3⟩,⟨88689,69,5⟩,⟨732897,66,5⟩,
  ⟨47315,70,3⟩,⟨391005,67,13⟩,⟨403911,67,5⟩,⟨834461,66,3⟩,⟨861995,66,3⟩,⟨222611,68,3⟩,
  ⟨57485,70,3⟩,⟨950097,66,5⟩,⟨490731,67,5⟩,⟨253451,68,3⟩,⟨32727,71,5⟩,⟨270449,68,3⟩,
  ⟨279459,68,7⟩,⟨577555,67,3⟩,⟨596833,67,3⟩,⟨616735,67,3⟩,⟨318663,68,5⟩,⟨41163,71,13⟩,
  ⟨340299,68,11⟩,⟨87915,70,11⟩,⟨90849,70,5⟩,⟨751041,67,5⟩,⟨194007,69,7⟩,⟨400965,68,7⟩,
  ⟨207163,69,3⟩,⟨214075,69,3⟩,⟨884887,67,3⟩,⟨914433,67,11⟩,⟨944965,67,3⟩,⟨488253,68,5⟩,
  ⟨504549,68,11⟩,⟨1042777,67,3⟩,⟨538731,68,5⟩,⟨556871,68,3⟩,⟨143909,70,3⟩,⟨595079,68,3⟩,
  ⟨307585,69,3⟩,⟨635933,68,3⟩,⟨657393,68,5⟩,⟨169875,70,19⟩,⟨175605,70,7⟩,⟨726083,68,3⟩,
  ⟨93825,71,7⟩,⟨387975,69,11⟩,⟨401079,69,5⟩,⟨414619,69,3⟩,⟨214311,70,11⟩,⟨221547,70,5⟩,
  ⟨114513,71,11⟩,⟨473523,69,5⟩,⟨978989,68,3⟩,⟨1012011,68,5⟩,⟨523095,69,7⟩,⟨270369,70,5⟩,
  ⟨69899,72,3⟩,⟨144565,71,3⟩,⟨149481,71,5⟩,⟨618279,69,5⟩,⟨159817,71,3⟩,⟨330521,70,3⟩,
  ⟨683599,69,3⟩,⟨706953,69,5⟩,⟨365537,70,3⟩,⟨756033,69,5⟩,⟨390909,70,5⟩,⟨808525,69,3⟩,
  ⟨836127,69,11⟩,⟨432345,70,7⟩,⟨223555,71,3⟩,⟨462377,70,3⟩,⟨956325,69,7⟩,⟨988995,69,11⟩,
  ⟨255685,71,3⟩,⟨528807,70,5⟩,⟨547059,70,5⟩,⟨8843,76,3⟩,⟨585489,70,5⟩,⟨605717,70,3⟩,
  ⟨626619,70,5⟩,⟨81033,73,5⟩,⟨10479,76,11⟩,⟨693825,70,13⟩,⟨358885,71,3⟩,⟨742559,70,3⟩,
  ⟨96025,73,3⟩,⟨24835,75,3⟩,⟨822171,70,11⟩,⟨850551,70,11⟩,⟨879915,70,7⟩,⟨28447,75,3⟩,
  ⟨941739,70,5⟩,⟨974247,70,5⟩,⟨503953,71,3⟩,⟨130339,73,3⟩,⟨269681,72,3⟩,⟨139549,73,3⟩,
  ⟨288839,72,3⟩,⟨298913,72,3⟩,⟨618705,71,11⟩,⟨320153,72,3⟩,⟨5177,78,3⟩,⟨85725,74,11⟩,
  ⟨354863,72,3⟩,⟨183627,73,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked17 : checks (Proth.num ⟨183627,73,7⟩) (Proth.num ⟨676579,65,3⟩) primes17=true := by decide +kernel

private theorem interval17 : Covers (Proth.num ⟨676579,65,3⟩) (Proth.num ⟨183627,73,7⟩) := certified _ _ _ (by decide +kernel) checked17

private def primes18 : List Proth := [
  ⟨380055,72,11⟩,⟨786643,71,3⟩,⟨407031,72,5⟩,⟨6581,78,3⟩,⟨435873,72,5⟩,⟨902137,71,3⟩,
  ⟨233407,73,3⟩,⟨966213,71,13⟩,⟨249985,73,3⟩,⟨517425,72,7⟩,⟨267739,73,3⟩,⟨138597,74,5⟩,
  ⟨71745,75,7⟩,⟨2321,80,3⟩,⟨307555,73,3⟩,⟨318405,73,7⟩,⟨41205,76,7⟩,⟨341275,73,3⟩,
  ⟨706643,72,3⟩,⟨365749,73,3⟩,⟨757301,72,3⟩,⟨784001,72,3⟩,⟨202919,74,3⟩,⟨210081,74,7⟩,
  ⟨869985,72,19⟩,⟨900663,72,5⟩,⟨932423,72,3⟩,⟨965343,72,5⟩,⟨249849,74,5⟩,⟨16167,78,5⟩,
  ⟨133903,75,3⟩,⟨554725,73,3⟩,⟨71813,76,3⟩,⟨595009,73,3⟩,⟨308105,74,3⟩,⟨638197,73,3⟩,
  ⟨330489,74,5⟩,⟨684573,73,5⟩,⟨44313,77,5⟩,⟨22947,78,5⟩,⟨190125,75,11⟩,⟨196911,75,5⟩,
  ⟨815755,73,3⟩,⟨211201,75,3⟩,⟨874959,73,5⟩,⟨453089,74,3⟩,⟨469247,74,3⟩,⟨971989,73,3⟩,
  ⟨1006677,73,11⟩,⟨521297,74,3⟩,⟨539907,74,5⟩,⟨559337,74,3⟩,⟨36215,78,3⟩,⟨300165,75,11⟩,
  ⟨621965,74,3⟩,⟨644399,74,3⟩,⟨667511,74,3⟩,⟨691587,74,5⟩,⟨89565,77,11⟩,⟨742319,74,3⟩,
  ⟨192275,76,3⟩,⟨796847,74,3⟩,⟨825527,74,3⟩,⟨3341,82,3⟩,⟨27691,79,3⟩,⟨918075,74,7⟩,
  ⟨29725,79,3⟩,⟨985335,74,11⟩,⟨510427,75,3⟩,⟨132177,77,13⟩,⟨136983,77,5⟩,⟨283949,76,3⟩,
  ⟨588523,75,3⟩,⟨609985,75,3⟩,⟨316109,76,3⟩,⟨655261,75,3⟩,⟨679131,75,5⟩,⟨703857,75,5⟩,
  ⟨729483,75,7⟩,⟨756075,75,11⟩,⟨783615,75,11⟩,⟨203037,77,7⟩,⟨210435,77,19⟩,⟨218107,77,3⟩,
  ⟨904227,75,5⟩,⟨468593,76,3⟩,⟨971287,75,3⟩,⟨1006665,75,7⟩,⟨260835,77,11⟩,⟨270333,77,5⟩,
  ⟨8759,82,3⟩,⟨581231,76,3⟩,⟨37665,80,7⟩,⟨312403,77,3⟩,⟨647789,76,3⟩,⟨671649,76,31⟩,
  ⟨174099,78,5⟩,⟨90255,79,7⟩,⟨23395,81,3⟩,⟨776169,76,29⟩,⟨804743,76,3⟩,⟨834339,76,13⟩,
  ⟨865049,76,3⟩,⟨896919,76,11⟩,⟨929903,76,3⟩,⟨964169,76,3⟩,⟨999623,76,3⟩,⟨1036461,76,5⟩,
  ⟨537285,77,13⟩,⟨139321,79,3⟩,⟨288999,78,5⟩,⟨299745,78,13⟩,⟨621787,77,3⟩,⟨161233,79,3⟩,
  ⟨668859,77,5⟩,⟨693709,77,3⟩,⟨359765,78,3⟩,⟨746289,77,5⟩,⟨387009,78,5⟩,⟨802813,77,3⟩,
  ⟨13011,83,5⟩,⟨107955,80,17⟩,⟨895773,77,5⟩,⟨929083,77,3⟩,⟨15057,83,5⟩,⟨999525,77,7⟩,
  ⟨518355,78,11⟩,⟨537629,78,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked18 : checks (Proth.num ⟨537629,78,3⟩) (Proth.num ⟨183627,73,7⟩) primes18=true := by decide +kernel

private theorem interval18 : Covers (Proth.num ⟨183627,73,7⟩) (Proth.num ⟨537629,78,3⟩) := certified _ _ _ (by decide +kernel) checked18

private def primes19 : List Proth := [
  ⟨278905,79,3⟩,⟨289395,79,7⟩,⟨600509,78,3⟩,⟨155775,80,7⟩,⟨646515,78,7⟩,⟨670829,78,3⟩,
  ⟨348027,79,5⟩,⟨361105,79,3⟩,⟨11709,84,11⟩,⟨194391,80,5⟩,⟨806729,78,3⟩,⟨837005,78,3⟩,
  ⟨868455,78,13⟩,⟨901095,78,7⟩,⟨934985,78,3⟩,⟨970155,78,11⟩,⟨1006629,78,5⟩,⟨1044399,78,5⟩,
  ⟨67725,82,11⟩,⟨8787,85,23⟩,⟨583695,79,13⟩,⟨605871,79,5⟩,⟨314445,80,7⟩,⟨652777,79,3⟩,
  ⟨84695,82,3⟩,⟨703275,79,11⟩,⟨364995,80,17⟩,⟨378855,80,13⟩,⟨393215,80,3⟩,⟨204079,81,3⟩,
  ⟨105917,82,3⟩,⟨879507,79,5⟩,⟨912927,79,5⟩,⟨473805,80,17⟩,⟨983607,79,5⟩,⟨1020963,79,11⟩,
  ⟨132467,82,3⟩,⟨68761,83,3⟩,⟨142781,82,3⟩,⟨37065,84,11⟩,⟨307899,81,5⟩,⟨639411,80,5⟩,
  ⟨331945,81,3⟩,⟨689333,80,3⟩,⟨715745,80,3⟩,⟨46451,84,3⟩,⟨385825,81,3⟩,⟨801249,80,11⟩,
  ⟨831983,80,3⟩,⟨431949,81,5⟩,⟨448477,81,3⟩,⟨931361,80,3⟩,⟨483483,81,5⟩,⟨502039,81,3⟩,
  ⟨260637,82,5⟩,⟨270627,82,5⟩,⟨562237,81,3⟩,⟨584029,81,3⟩,⟨151665,83,11⟩,⟨78765,84,7⟩,
  ⟨163635,83,11⟩,⟨679905,81,7⟩,⟨706227,81,11⟩,⟨366789,82,5⟩,⟨761977,81,3⟩,⟨791317,81,3⟩,
  ⟨821995,81,3⟩,⟨853815,81,13⟩,⟨110861,84,3⟩,⟨921237,81,7⟩,⟨956929,81,3⟩,⟨993987,81,7⟩,
  ⟨1032487,81,3⟩,⟨536255,82,3⟩,⟨139311,84,5⟩,⟨579047,82,3⟩,⟨601707,82,5⟩,⟨625251,82,7⟩,
  ⟨649721,82,3⟩,⟨675149,82,3⟩,⟨175391,84,3⟩,⟨11391,88,5⟩,⟨757557,82,5⟩,⟨196799,84,3⟩,
  ⟨817989,82,5⟩,⟨849965,82,3⟩,⟨110403,85,5⟩,⟨917795,82,3⟩,⟨238431,84,5⟩,⟨991059,82,5⟩,
  ⟨514921,83,3⟩,⟨535041,83,5⟩,⟨556155,83,7⟩,⟨289071,84,5⟩,⟨600831,83,5⟩,⟨624577,83,3⟩,
  ⟨324615,84,11⟩,⟨674875,83,3⟩,⟨21923,88,3⟩,⟨91155,86,13⟩,⟨758047,83,3⟩,⟨787983,83,11⟩,
  ⟨819093,83,7⟩,⟨851401,83,3⟩,⟨221265,85,13⟩,⟨460025,84,3⟩,⟨956427,83,5⟩,⟨497111,84,3⟩,
  ⟨1033425,83,11⟩,⟨268563,85,5⟩,⟨279283,85,3⟩,⟨145215,86,11⟩,⟨604013,84,3⟩,⟨78507,87,5⟩,
  ⟨326565,85,7⟩,⟨679203,84,5⟩,⟨706313,84,3⟩,⟨734475,84,11⟩,⟨190947,86,5⟩,⟨794273,84,3⟩,
  ⟨825951,84,5⟩,⟨214721,86,3⟩,⟨446583,85,5⟩,⟨464397,85,7⟩,⟨965811,84,5⟩,⟨1004315,84,3⟩,
  ⟨522193,85,3⟩,⟨271509,86,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked19 : checks (Proth.num ⟨271509,86,5⟩) (Proth.num ⟨537629,78,3⟩) primes19=true := by decide +kernel

private theorem interval19 : Covers (Proth.num ⟨537629,78,3⟩) (Proth.num ⟨271509,86,5⟩) := certified _ _ _ (by decide +kernel) checked19

private def primes20 : List Proth := [
  ⟨564865,85,3⟩,⟨146883,87,7⟩,⟨38199,89,5⟩,⟨158941,87,3⟩,⟨41335,89,3⟩,⟨687933,85,5⟩,
  ⟨715659,85,5⟩,⟨744283,85,3⟩,⟨96785,88,3⟩,⟨201367,87,3⟩,⟨418947,86,5⟩,⟨871665,85,7⟩,
  ⟨453399,86,5⟩,⟨943327,85,3⟩,⟨981339,85,5⟩,⟨255217,87,3⟩,⟨530987,86,3⟩,⟨4317,93,13⟩,
  ⟨575019,86,5⟩,⟨74793,89,5⟩,⟨155645,88,3⟩,⟨323943,87,11⟩,⟨337033,87,3⟩,⟨701471,86,3⟩,
  ⟨730005,86,11⟩,⟨379797,87,5⟩,⟨197595,88,11⟩,⟨822519,86,5⟩,⟨213993,88,5⟩,⟨111349,89,3⟩,
  ⟨927015,86,7⟩,⟨482365,87,3⟩,⟨1003947,86,5⟩,⟨1044795,86,11⟩,⟨16985,92,3⟩,⟨565783,87,3⟩,
  ⟨588975,87,7⟩,⟨613153,87,3⟩,⟨638325,87,7⟩,⟨332241,88,5⟩,⟨691725,87,7⟩,⟨720127,87,3⟩,
  ⟨374843,88,3⟩,⟨780417,87,5⟩,⟨101549,90,3⟩,⟨845721,87,5⟩,⟨880431,87,5⟩,⟨916587,87,5⟩,
  ⟨954093,87,13⟩,⟨15519,93,5⟩,⟨1033923,87,7⟩,⟨538103,88,3⟩,⟨560333,88,3⟩,⟨291777,89,19⟩,
  ⟨303859,89,3⟩,⟨316449,89,5⟩,⟨659033,88,3⟩,⟨343173,89,5⟩,⟨714725,88,3⟩,⟨372177,89,23⟩,
  ⟨387525,89,7⟩,⟨807141,88,5⟩,⟨840549,88,7⟩,⟨875373,88,5⟩,⟨911591,88,3⟩,⟨949361,88,3⟩,
  ⟨494349,89,5⟩,⟨64349,92,3⟩,⟨536119,89,3⟩,⟨279257,90,3⟩,⟨145455,91,19⟩,⟨606147,89,13⟩,
  ⟨631429,89,3⟩,⟨657795,89,7⟩,⟨685239,89,5⟩,⟨89223,92,5⟩,⟨185905,91,3⟩,⟨96839,92,3⟩,
  ⟨403559,90,3⟩,⟨210217,91,3⟩,⟨876033,89,5⟩,⟨912675,89,11⟩,⟨950815,89,3⟩,⟨990595,89,3⟩,
  ⟨515975,90,3⟩,⟨67195,93,3⟩,⟨140063,92,3⟩,⟨145973,92,3⟩,⟨304263,91,7⟩,⟨634215,90,7⟩,
  ⟨330435,91,17⟩,⟨688767,90,5⟩,⟨44865,94,13⟩,⟨374065,91,3⟩,⟨779699,90,3⟩,⟨812589,90,5⟩,
  ⟨423441,91,5⟩,⟨882615,90,7⟩,⟨919841,90,3⟩,⟨958617,90,5⟩,⟨999087,90,5⟩,⟨520603,91,3⟩,
  ⟨271283,92,3⟩,⟨565635,91,11⟩,⟨589723,91,3⟩,⟨614847,91,5⟩,⟨640971,91,5⟩,⟨334113,92,5⟩,
  ⟨348309,92,11⟩,⟨181563,93,5⟩,⟨5915,98,3⟩,⟨789361,91,3⟩,⟨822993,91,7⟩,⟨214507,93,3⟩,
  ⟨111819,94,5⟩,⟨932661,91,5⟩,⟨972337,91,3⟩,⟨1013767,91,3⟩,⟨264229,93,3⟩,⟨551175,92,7⟩,
  ⟨71853,95,7⟩,⟨299755,93,3⟩,⟨625263,92,5⟩,⟨81513,95,7⟩,⟨680129,92,3⟩,⟨709349,92,3⟩,
  ⟨184961,94,3⟩,⟨1507,101,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked20 : checks (Proth.num ⟨1507,101,3⟩) (Proth.num ⟨271509,86,5⟩) primes20=true := by decide +kernel

private theorem interval20 : Covers (Proth.num ⟨271509,86,5⟩) (Proth.num ⟨1507,101,3⟩) := certified _ _ _ (by decide +kernel) checked20

private def primes21 : List Proth := [
  ⟨804675,92,7⟩,⟨419629,93,3⟩,⟨875333,92,3⟩,⟨114117,95,5⟩,⟨119023,95,3⟩,⟨993105,92,13⟩,
  ⟨1035725,92,3⟩,⟨540105,93,7⟩,⟨563509,93,3⟩,⟨146967,95,5⟩,⟨306665,94,3⟩,⟨79989,96,11⟩,
  ⟨333815,94,3⟩,⟨696583,93,3⟩,⟨726679,93,3⟩,⟨94773,96,5⟩,⟨98883,96,5⟩,⟨825325,93,3⟩,
  ⟨861109,93,3⟩,⟨449201,94,3⟩,⟨234321,95,5⟩,⟨244485,95,13⟩,⟨255087,95,5⟩,⟨133071,96,5⟩,
  ⟨555515,94,3⟩,⟨579777,94,5⟩,⟨302563,95,3⟩,⟨631605,94,17⟩,⟨82399,97,3⟩,⟨344017,95,3⟩,
  ⟨359065,95,3⟩,⟨187385,96,3⟩,⟨391141,95,3⟩,⟨816495,94,7⟩,⟨426073,95,3⟩,⟨889437,94,5⟩,
  ⟨116043,97,5⟩,⟨968937,94,5⟩,⟨1011305,94,3⟩,⟨527755,95,3⟩,⟨550977,95,5⟩,⟨575257,95,3⟩,
  ⟨600597,95,5⟩,⟨313545,96,7⟩,⟨654727,95,3⟩,⟨683523,95,11⟩,⟨713661,95,5⟩,⟨186285,97,7⟩,
  ⟨778011,95,5⟩,⟨812355,95,7⟩,⟨848053,95,3⟩,⟨885441,95,5⟩,⟨231127,97,3⟩,⟨965317,95,3⟩,
  ⟨125987,98,3⟩,⟨526173,96,5⟩,⟨34343,100,3⟩,⟨143487,98,5⟩,⟨299685,97,7⟩,⟨156507,98,5⟩,
  ⟨653891,96,3⟩,⟨341457,97,7⟩,⟨713301,96,5⟩,⟨745005,96,7⟩,⟨778175,96,3⟩,⟨812799,96,7⟩,
  ⟨424467,97,7⟩,⟨27709,101,3⟩,⟨926079,96,23⟩,⟨967293,96,5⟩,⟨1010351,96,3⟩,⟨65949,100,17⟩,
  ⟨551079,97,5⟩,⟨575779,97,3⟩,⟨300807,98,5⟩,⟨628629,97,5⟩,⟨164215,99,3⟩,⟨686337,97,7⟩,
  ⟨717159,97,5⟩,⟨749337,97,7⟩,⟨97869,100,13⟩,⟨818065,97,3⟩,⟨427397,98,3⟩,⟨893029,97,3⟩,
  ⟨933075,97,7⟩,⟨974845,97,3⟩,⟨1018545,97,7⟩,⟨532121,98,3⟩,⟨278077,99,3⟩,⟨581331,98,7⟩,
  ⟨607635,98,23⟩,⟨158759,100,3⟩,⟨663791,98,3⟩,⟨693851,98,3⟩,⟨725175,98,13⟩,⟨94749,101,5⟩,
  ⟨792305,98,3⟩,⟨828167,98,3⟩,⟨216411,100,5⟩,⟨904835,98,3⟩,⟨945815,98,3⟩,⟨988629,98,5⟩,
  ⟨516705,99,17⟩,⟨540105,99,7⟩,⟨282369,100,7⟩,⟨590535,99,7⟩,⟨617511,99,5⟩,⟨10089,105,5⟩,
  ⟨10549,105,3⟩,⟨705871,99,3⟩,⟨738037,99,3⟩,⟨192927,101,13⟩,⟨403473,100,5⟩,⟨843807,99,5⟩,
  ⟨441123,100,5⟩,⟨115311,102,11⟩,⟨964627,99,3⟩,⟨31521,104,5⟩,⟨263643,101,5⟩,⟨551543,100,3⟩,
  ⟨576881,100,3⟩,⟨603425,100,3⟩,⟨631149,100,7⟩,⟨660219,100,11⟩,⟨690609,100,7⟩,⟨722393,100,3⟩,
  ⟨377823,101,5⟩,⟨790409,100,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked21 : checks (Proth.num ⟨790409,100,3⟩) (Proth.num ⟨1507,101,3⟩) primes21=true := by decide +kernel

private theorem interval21 : Covers (Proth.num ⟨1507,101,3⟩) (Proth.num ⟨790409,100,3⟩) := certified _ _ _ (by decide +kernel) checked21

private def primes22 : List Proth := [
  ⟨826799,100,3⟩,⟨864861,100,5⟩,⟨904691,100,3⟩,⟨946299,100,7⟩,⟨123733,103,3⟩,⟨1035441,100,5⟩,
  ⟨270765,102,19⟩,⟨283295,102,3⟩,⟨37053,105,5⟩,⟨155095,103,3⟩,⟨162291,103,5⟩,⟨339647,102,3⟩,
  ⟨355419,102,5⟩,⟨743853,101,5⟩,⟨389159,102,3⟩,⟨203583,103,13⟩,⟨213025,103,3⟩,⟨891675,101,11⟩,
  ⟨933073,101,3⟩,⟨976395,101,29⟩,⟨1021687,101,3⟩,⟨267267,103,5⟩,⟨559545,102,11⟩,⟨585695,102,3⟩,
  ⟨613101,102,7⟩,⟨320893,103,3⟩,⟨671799,102,5⟩,⟨351597,103,5⟩,⟨184019,104,3⟩,⟨96315,105,7⟩,
  ⟨806595,102,7⟩,⟨844335,102,7⟩,⟨883649,102,3⟩,⟨28903,107,3⟩,⟨968205,102,11⟩,⟨126685,105,3⟩,
  ⟨265223,104,3⟩,⟨555463,103,3⟩,⟨581665,103,3⟩,⟨304553,104,3⟩,⟨637861,103,3⟩,⟨667953,103,17⟩,
  ⟨699441,103,5⟩,⟨366231,104,5⟩,⟨191755,105,3⟩,⟨803187,103,5⟩,⟨420551,104,3⟩,⟨440391,104,5⟩,
  ⟨922285,103,3⟩,⟨120725,106,3⟩,⟨505695,104,13⟩,⟨529413,104,5⟩,⟨554603,104,3⟩,⟨580991,104,3⟩,
  ⟨304323,105,5⟩,⟨39849,108,11⟩,⟨667895,104,3⟩,⟨699585,104,7⟩,⟨366415,105,3⟩,⟨95961,107,5⟩,
  ⟨804183,104,5⟩,⟨52653,108,5⟩,⟨220637,106,3⟩,⟨462277,105,3⟩,⟨968523,104,5⟩,⟨31707,109,7⟩,
  ⟨66425,108,3⟩,⟨556879,105,3⟩,⟨583555,105,3⟩,⟨611505,105,7⟩,⟨80105,108,3⟩,⟨167895,107,11⟩,
  ⟨175945,107,3⟩,⟨368747,106,3⟩,⟨772843,105,3⟩,⟨809887,105,3⟩,⟨848749,105,3⟩,⟨889399,105,3⟩,
  ⟨466025,106,3⟩,⟨488379,106,5⟩,⟨1023579,105,5⟩,⟨268131,107,5⟩,⟨281095,107,3⟩,⟨36821,110,3⟩,
  ⟨617495,106,3⟩,⟨647339,106,3⟩,⟨678449,106,3⟩,⟨711201,106,7⟩,⟨745581,106,7⟩,⟨781617,106,5⟩,
  ⟨819405,106,11⟩,⟨429507,107,5⟩,⟨900545,106,3⟩,⟨944085,106,13⟩,⟨989661,106,7⟩,⟨1037337,106,5⟩,
  ⟨271859,108,3⟩,⟨142549,109,3⟩,⟨298985,108,3⟩,⟨627081,107,5⟩,⟨328775,108,3⟩,⟨689563,107,3⟩,
  ⟨45187,111,3⟩,⟨758115,107,11⟩,⟨397485,108,13⟩,⟨833725,107,3⟩,⟨437175,108,11⟩,⟨916917,107,5⟩,
  ⟨480755,108,3⟩,⟨1008375,107,7⟩,⟨264349,109,3⟩,⟨138665,110,3⟩,⟨290935,109,3⟩,⟨610409,108,3⟩,
  ⟨640395,108,13⟩,⟨83973,111,7⟩,⟨704631,108,5⟩,⟨5775,115,13⟩,⟨387753,109,5⟩,⟨813579,108,19⟩,
  ⟨853523,108,3⟩,⟨895383,108,5⟩,⟨469665,109,11⟩,⟨985475,108,3⟩,⟨1033869,108,11⟩,⟨542307,109,7⟩,
  ⟨71145,112,7⟩,⟨597247,109,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked22 : checks (Proth.num ⟨597247,109,3⟩) (Proth.num ⟨790409,100,3⟩) primes22=true := by decide +kernel

private theorem interval22 : Covers (Proth.num ⟨790409,100,3⟩) (Proth.num ⟨597247,109,3⟩) := certified _ _ _ (by decide +kernel) checked22

private def primes23 : List Proth := [
  ⟨313407,110,5⟩,⟨328881,110,11⟩,⟨172575,111,11⟩,⟨724447,109,3⟩,⟨760045,109,3⟩,⟨398819,110,3⟩,
  ⟨418551,110,29⟩,⟨219633,111,7⟩,⟨230487,111,5⟩,⟨967467,109,7⟩,⟨1015333,109,3⟩,⟨133179,112,7⟩,
  ⟨559275,110,17⟩,⟨293553,111,7⟩,⟨154095,112,7⟩,⟨646997,110,3⟩,⟨169799,112,3⟩,⟨712971,110,11⟩,
  ⟨748527,110,5⟩,⟨785817,110,5⟩,⟨825009,110,5⟩,⟨216545,112,3⟩,⟨909365,110,3⟩,⟨477363,111,11⟩,
  ⟨1002365,110,3⟩,⟨263043,112,5⟩,⟨276255,112,13⟩,⟨580287,111,5⟩,⟨152349,113,5⟩,⟨319985,112,3⟩,
  ⟨672151,111,3⟩,⟨705927,111,5⟩,⟨185323,113,3⟩,⟨194635,113,3⟩,⟨102201,114,7⟩,⟨429339,112,7⟩,
  ⟨901797,111,5⟩,⟨947133,111,19⟩,⟨497375,112,3⟩,⟨1044771,111,5⟩,⟨548655,112,11⟩,⟨576449,112,3⟩,
  ⟨605583,112,5⟩,⟨159051,114,11⟩,⟨334213,113,3⟩,⟨87787,115,3⟩,⟨737871,112,5⟩,⟨193815,114,7⟩,
  ⟨407263,113,3⟩,⟨427893,113,5⟩,⟨899145,112,11⟩,⟨472335,113,13⟩,⟨496239,113,5⟩,⟨1042761,112,5⟩,
  ⟨547753,113,3⟩,⟨575703,113,5⟩,⟨302471,114,3⟩,⟨635793,113,5⟩,⟨83531,116,3⟩,⟨175585,115,3⟩,
  ⟨738019,113,3⟩,⟨775687,113,3⟩,⟨815235,113,19⟩,⟨428411,114,3⟩,⟨900567,113,11⟩,⟨236631,115,5⟩,
  ⟨994717,113,3⟩,⟨16335,119,7⟩,⟨549371,114,3⟩,⟨577497,114,5⟩,⟨607199,114,3⟩,⟨638141,114,3⟩,
  ⟨20967,119,5⟩,⟨705401,114,3⟩,⟨741675,114,17⟩,⟨779795,114,3⟩,⟨409935,115,7⟩,⟨862041,114,11⟩,
  ⟨906375,114,7⟩,⟨952965,114,7⟩,⟨1001961,114,7⟩,⟨263331,116,5⟩,⟨138487,117,3⟩,⟨291303,116,5⟩,
  ⟨612781,115,3⟩,⟨644527,115,3⟩,⟨677905,115,3⟩,⟨713007,115,5⟩,⟨374969,116,3⟩,⟨788743,115,3⟩,
  ⟨103701,118,7⟩,⟨109071,118,7⟩,⟨458829,116,11⟩,⟨482541,116,5⟩,⟨507509,116,3⟩,⟨133427,118,3⟩,
  ⟨140387,118,3⟩,⟨590763,116,5⟩,⟨621545,116,3⟩,⟨81741,119,5⟩,⟨688065,116,11⟩,⟨180977,118,3⟩,
  ⟨761633,116,3⟩,⟨400665,117,7⟩,⟨210785,118,3⟩,⟨887145,116,11⟩,⟨933429,116,29⟩,⟨491079,117,5⟩,
  ⟨1033415,116,3⟩,⟨543613,117,3⟩,⟨572187,117,17⟩,⟨301137,118,5⟩,⟨633925,117,3⟩,⟨333627,118,5⟩,
  ⟨702339,117,5⟩,⟨184801,119,3⟩,⟨777987,117,13⟩,⟨818829,117,5⟩,⟨861853,117,3⟩,⟨453585,118,13⟩,
  ⟨954867,117,13⟩,⟨1005043,117,3⟩,⟨528879,118,5⟩,⟨556889,118,3⟩,⟨146579,120,3⟩,⟨617361,118,7⟩,
  ⟨325021,119,3⟩,⟨342225,119,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked23 : checks (Proth.num ⟨342225,119,7⟩) (Proth.num ⟨597247,109,3⟩) primes23=true := by decide +kernel

private theorem interval23 : Covers (Proth.num ⟨597247,109,3⟩) (Proth.num ⟨342225,119,7⟩) := certified _ _ _ (by decide +kernel) checked23

private def primes24 : List Proth := [
  ⟨720689,118,3⟩,⟨758849,118,3⟩,⟨12485,124,3⟩,⟨841305,118,7⟩,⟨442897,119,3⟩,⟨932667,118,5⟩,
  ⟨981975,118,7⟩,⟨1033995,118,7⟩,⟨272169,120,7⟩,⟨573345,119,13⟩,⟨603841,119,3⟩,⟨318021,120,5⟩,
  ⟨669961,119,3⟩,⟨705687,119,5⟩,⟨743145,119,7⟩,⟨782695,119,3⟩,⟨412229,120,3⟩,⟨868381,119,3⟩,
  ⟨914587,119,3⟩,⟨963387,119,5⟩,⟨1014603,119,7⟩,⟨534245,120,3⟩,⟨70365,123,7⟩,⟨296545,121,3⟩,
  ⟨78117,123,5⟩,⟨658445,120,3⟩,⟨346899,121,5⟩,⟨731079,120,7⟩,⟨385153,121,3⟩,⟨811689,120,11⟩,
  ⟨427629,121,5⟩,⟨450585,121,11⟩,⟨949551,120,5⟩,⟨250139,122,3⟩,⟨65885,124,3⟩,⟨555579,121,5⟩,
  ⟨585543,121,5⟩,⟨617145,121,7⟩,⟨325265,122,3⟩,⟨85715,124,3⟩,⟨90353,124,3⟩,⟨761947,121,3⟩,
  ⟨803179,121,3⟩,⟨846649,121,3⟩,⟨892459,121,3⟩,⟨470381,122,3⟩,⟨991629,121,5⟩,⟨522651,122,11⟩,
  ⟨550937,122,3⟩,⟨72613,125,3⟩,⟨612521,122,3⟩,⟨40367,126,3⟩,⟨681051,122,11⟩,⟨179531,124,3⟩,
  ⟨378627,123,5⟩,⟨798501,122,7⟩,⟨841989,122,5⟩,⟨887801,122,3⟩,⟨936167,122,3⟩,⟨493585,123,3⟩,
  ⟨130107,125,7⟩,⟨548745,123,7⟩,⟨578827,123,3⟩,⟨152643,125,5⟩,⟨643875,123,7⟩,⟨679167,123,5⟩,
  ⟨89549,126,3⟩,⟨755671,123,3⟩,⟨24911,128,3⟩,⟨840807,123,5⟩,⟨886881,123,5⟩,⟨467775,124,17⟩,
  ⟨986901,123,5⟩,⟨65067,127,5⟩,⟨137271,126,7⟩,⟨579405,124,7⟩,⟨611423,124,3⟩,⟨645161,124,3⟩,
  ⟨340383,125,5⟩,⟨718383,124,5⟩,⟨758093,124,3⟩,⟨399877,125,3⟩,⟨421965,125,7⟩,⟨111321,127,5⟩,
  ⟨939779,124,3⟩,⟨495855,125,11⟩,⟨1046481,124,5⟩,⟨276077,126,3⟩,⟨582859,125,3⟩,⟨615259,125,3⟩,
  ⟨20297,130,3⟩,⟨685639,125,3⟩,⟨180945,127,11⟩,⟨763975,125,3⟩,⟨100809,128,7⟩,⟨106415,128,3⟩,
  ⟨224673,127,7⟩,⟨948705,125,7⟩,⟨1001485,125,3⟩,⟨132143,128,3⟩,⟨558195,126,7⟩,⟨589475,126,3⟩,
  ⟨622397,126,3⟩,⟨657227,126,3⟩,⟨694055,126,3⟩,⟨366475,127,3⟩,⟨193463,128,3⟩,⟨817191,126,11⟩,
  ⟨431491,127,3⟩,⟨455655,127,7⟩,⟨240591,128,5⟩,⟨508113,127,7⟩,⟨268271,128,3⟩,⟨141687,129,11⟩,
  ⟨598675,127,3⟩,⟨632383,127,3⟩,⟨668007,127,5⟩,⟨705697,127,3⟩,⟨186373,129,3⟩,⟨787555,127,3⟩,
  ⟨415991,128,3⟩,⟨439461,128,5⟩,⟨928503,127,11⟩,⟨980893,127,3⟩,⟨129527,130,3⟩,⟨273609,129,5⟩,
  ⟨289137,129,7⟩,⟨152771,130,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked24 : checks (Proth.num ⟨152771,130,3⟩) (Proth.num ⟨342225,119,7⟩) primes24=true := by decide +kernel

private theorem interval24 : Covers (Proth.num ⟨342225,119,7⟩) (Proth.num ⟨152771,130,3⟩) := certified _ _ _ (by decide +kernel) checked24

private def primes25 : List Proth := [
  ⟨645773,128,3⟩,⟨85303,131,3⟩,⟨721061,128,3⟩,⟨95245,131,3⟩,⟨201309,130,5⟩,⟨212739,130,5⟩,
  ⟨899285,128,3⟩,⟨475179,129,5⟩,⟨502059,129,5⟩,⟨265269,130,5⟩,⟨560859,129,5⟩,⟨592929,129,5⟩,
  ⟨626835,129,7⟩,⟨82835,132,3⟩,⟨700539,129,5⟩,⟨740493,129,5⟩,⟨782805,129,7⟩,⟨103445,132,3⟩,
  ⟨437381,130,3⟩,⟨924733,129,3⟩,⟨244401,131,5⟩,⟨516749,130,3⟩,⟨136575,132,13⟩,⟨577677,130,5⟩,
  ⟨610719,130,5⟩,⟨322921,131,3⟩,⟨42689,134,3⟩,⟨361155,131,7⟩,⟨190941,132,5⟩,⟨201903,132,5⟩,
  ⟨427047,131,5⟩,⟨225815,132,3⟩,⟨477615,131,7⟩,⟨63137,134,3⟩,⟨534067,131,3⟩,⟨564985,131,3⟩,
  ⟨597511,131,3⟩,⟨79011,134,7⟩,⟨668721,131,5⟩,⟨88431,134,11⟩,⟨374225,132,3⟩,⟨197913,133,5⟩,
  ⟨837517,131,3⟩,⟨55377,135,5⟩,⟨117161,134,3⟩,⟨991555,131,3⟩,⟨262249,133,3⟩,⟨277533,133,5⟩,
  ⟨587439,132,7⟩,⟨155417,134,3⟩,⟨328965,133,11⟩,⟨696285,132,7⟩,⟨92107,135,3⟩,⟨779835,132,31⟩,
  ⟨206277,134,5⟩,⟨109155,135,11⟩,⟨57759,136,29⟩,⟨978051,132,5⟩,⟨1035075,132,7⟩,⟨547653,133,5⟩,
  ⟨579763,133,3⟩,⟨613755,133,11⟩,⟨324899,134,3⟩,⟨343931,134,3⟩,⟨182053,135,3⟩,⟨770979,133,5⟩,
  ⟨816249,133,5⟩,⟨864187,133,3⟩,⟨914889,133,5⟩,⟨968523,133,5⟩,⟨512699,134,3⟩,⟨542781,134,13⟩,
  ⟨287433,135,7⟩,⟨76093,137,3⟩,⟨322315,135,3⟩,⟨42671,138,3⟩,⟨723041,134,3⟩,⟨382837,135,3⟩,
  ⟨101365,137,3⟩,⟨429421,135,3⟩,⟨227369,136,3⟩,⟨120397,137,3⟩,⟨1019907,134,5⟩,⟨269993,136,3⟩,
  ⟨572055,135,7⟩,⟨606057,135,5⟩,⟨642031,135,3⟩,⟨680205,135,7⟩,⟨180169,137,3⟩,⟨95435,138,3⟩,
  ⟨808861,135,3⟩,⟨856945,135,3⟩,⟨453935,136,3⟩,⟨961807,135,3⟩,⟨1019017,135,3⟩,⟨269893,137,3⟩,
  ⟨286045,137,3⟩,⟨4737,143,5⟩,⟨321319,137,3⟩,⟨681099,136,11⟩,⟨360943,137,3⟩,⟨382497,137,17⟩,
  ⟨810783,136,5⟩,⟨429663,137,5⟩,⟨910773,136,5⟩,⟨482647,137,3⟩,⟨511543,137,3⟩,⟨542157,137,17⟩,
  ⟨574773,137,5⟩,⟨4761,144,5⟩,⟨323045,138,3⟩,⟨342491,138,3⟩,⟨90779,140,3⟩,⟨384969,138,5⟩,
  ⟨816313,137,3⟩,⟨865387,137,3⟩,⟨114683,140,3⟩,⟨486351,138,13⟩,⟨1031223,137,5⟩,⟨546641,138,3⟩,
  ⟨144939,140,7⟩,⟨614849,138,3⟩,⟨652097,138,3⟩,⟨691611,138,13⟩,⟨733509,138,5⟩,⟨777917,138,3⟩,
  ⟨825021,138,7⟩,⟨437503,139,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked25 : checks (Proth.num ⟨437503,139,3⟩) (Proth.num ⟨152771,130,3⟩) primes25=true := by decide +kernel

private theorem interval25 : Covers (Proth.num ⟨152771,130,3⟩) (Proth.num ⟨437503,139,3⟩) := certified _ _ _ (by decide +kernel) checked25

private def primes26 : List Proth := [
  ⟨927989,138,3⟩,⟨984257,138,3⟩,⟨1043877,138,5⟩,⟨553591,139,3⟩,⟨587367,139,5⟩,⟨623157,139,5⟩,
  ⟨165295,141,3⟩,⟨701497,139,3⟩,⟨372131,140,3⟩,⟨394835,140,3⟩,⟨418931,140,3⟩,⟨888957,139,5⟩,
  ⟨29475,144,11⟩,⟨1000635,139,11⟩,⟨530853,140,5⟩,⟨140861,142,3⟩,⟨149489,142,3⟩,⟨317323,141,3⟩,
  ⟨42099,144,7⟩,⟨714935,140,3⟩,⟨94851,143,5⟩,⟨805379,140,3⟩,⟨854813,140,3⟩,⟨226815,142,7⟩,
  ⟨120333,143,11⟩,⟨1021625,140,3⟩,⟨542173,141,3⟩,⟨575635,141,3⟩,⟨611203,141,3⟩,⟨324485,142,3⟩,
  ⟨344529,142,5⟩,⟨365819,142,3⟩,⟨194211,143,5⟩,⟨412407,142,5⟩,⟨875775,141,11⟩,⟨116219,144,3⟩,
  ⟨30845,146,3⟩,⟨1047925,141,3⟩,⟨556341,142,11⟩,⟨295447,143,3⟩,⟨627617,142,3⟩,⟨333207,143,5⟩,
  ⟨353881,143,3⟩,⟨751745,142,3⟩,⟨399213,143,11⟩,⟨848061,142,7⟩,⟨450385,143,3⟩,⟨239159,144,3⟩,
  ⟨254021,144,3⟩,⟨539565,143,7⟩,⟨573255,143,7⟩,⟨304533,144,5⟩,⟨647151,143,5⟩,⟨687577,143,3⟩,
  ⟨182619,145,5⟩,⟨776155,143,3⟩,⟨412323,144,5⟩,⟨876115,143,3⟩,⟨58177,147,3⟩,⟨989047,143,3⟩,
  ⟨262725,145,7⟩,⟨558489,144,7⟩,⟨593633,144,3⟩,⟨630995,144,3⟩,⟨670599,144,7⟩,⟨22275,149,13⟩,
  ⟨757565,144,3⟩,⟨805211,144,3⟩,⟨855749,144,3⟩,⟨454749,145,5⟩,⟨966581,144,3⟩,⟨513699,145,5⟩,
  ⟨272981,146,3⟩,⟨580533,145,5⟩,⟨308645,146,3⟩,⟨656313,145,5⟩,⟨87233,148,3⟩,⟨185515,147,3⟩,
  ⟨789033,145,5⟩,⟨209731,147,3⟩,⟨892033,145,3⟩,⟨948495,145,17⟩,⟨1008525,145,11⟩,⟨536151,146,13⟩,
  ⟨71289,149,5⟩,⟨18957,151,5⟩,⟨40329,150,5⟩,⟨686345,146,3⟩,⟨182513,148,3⟩,⟨194069,148,3⟩,
  ⟨825731,146,3⟩,⟨878165,146,3⟩,⟨934077,146,5⟩,⟨993549,146,5⟩,⟨528423,147,13⟩,⟨70287,150,5⟩,
  ⟨299159,148,3⟩,⟨636663,147,7⟩,⟨677331,147,5⟩,⟨720577,147,3⟩,⟨383361,148,5⟩,⟨407883,148,5⟩,
  ⟨868051,147,3⟩,⟨923683,147,3⟩,⟨982891,147,3⟩,⟨522909,148,11⟩,⟨278163,149,5⟩,⟨592185,148,43⟩,
  ⟨315177,149,7⟩,⟨167739,150,5⟩,⟨714225,148,7⟩,⟨190065,150,7⟩,⟨809231,148,3⟩,⟨430675,149,3⟩,
  ⟨458449,149,3⟩,⟨487923,149,5⟩,⟨519277,149,3⟩,⟨276381,150,11⟩,⟨294279,150,5⟩,⟨626683,149,3⟩,
  ⟨667333,149,3⟩,⟨710509,149,3⟩,⟨756577,149,3⟩,⟨402815,150,3⟩,⟨26807,154,3⟩,⟨913419,149,5⟩,
  ⟨972445,149,3⟩,⟨1035507,149,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked26 : checks (Proth.num ⟨1035507,149,7⟩) (Proth.num ⟨437503,139,3⟩) primes26=true := by decide +kernel

private theorem interval26 : Covers (Proth.num ⟨437503,139,3⟩) (Proth.num ⟨1035507,149,7⟩) := certified _ _ _ (by decide +kernel) checked26

private def primes27 : List Proth := [
  ⟨551331,150,17⟩,⟨73413,153,5⟩,⟨625539,150,5⟩,⟨333111,151,5⟩,⟨354825,151,13⟩,⟨755921,150,3⟩,
  ⟨402613,151,3⟩,⟨857765,150,3⟩,⟨456865,151,3⟩,⟨973341,150,11⟩,⟨1036817,150,3⟩,⟨276095,152,3⟩,
  ⟨588367,151,3⟩,⟨78369,154,5⟩,⟨83505,154,11⟩,⟨88971,154,7⟩,⟨5925,158,11⟩,⟨808135,151,3⟩,
  ⟨861081,151,5⟩,⟨917395,151,3⟩,⟨244399,153,3⟩,⟨260437,153,3⟩,⟨554951,152,3⟩,⟨591579,152,7⟩,
  ⟨39411,156,5⟩,⟨168021,154,29⟩,⟨358215,153,23⟩,⟨381859,153,3⟩,⟨814041,152,5⟩,⟨867753,152,5⟩,
  ⟨925043,152,3⟩,⟨985931,152,3⟩,⟨131373,155,7⟩,⟨560317,153,3⟩,⟨1167,162,5⟩,⟨637153,153,3⟩,
  ⟨679453,153,3⟩,⟨724569,153,5⟩,⟨96585,156,7⟩,⟨205975,155,3⟩,⟨878595,153,13⟩,⟨936889,153,3⟩,
  ⟨999105,153,7⟩,⟨266341,155,3⟩,⟨17757,159,5⟩,⟨151535,156,3⟩,⟨646547,154,3⟩,⟨689685,154,7⟩,
  ⟨735749,154,3⟩,⟨392437,155,3⟩,⟨837045,154,13⟩,⟨892875,154,7⟩,⟨238113,156,5⟩,⟨1016067,154,5⟩,
  ⟨541935,155,7⟩,⟨578313,155,17⟩,⟨77135,158,3⟩,⟨658437,155,5⟩,⟨351329,156,3⟩,⟨749805,155,11⟩,
  ⟨200043,157,5⟩,⟨106739,158,3⟩,⟨911181,155,5⟩,⟨486123,156,5⟩,⟨1037467,155,3⟩,⟨553463,156,3⟩,
  ⟨147705,158,7⟩,⟨630729,156,7⟩,⟨336657,157,11⟩,⟨718691,156,3⟩,⟨767213,156,3⟩,⟨819015,156,7⟩,
  ⟨874299,156,7⟩,⟨933279,156,11⟩,⟨498127,157,3⟩,⟨531745,157,3⟩,⟨283929,158,5⟩,⟨151603,159,3⟩,
  ⟨80949,160,7⟩,⟨172885,159,3⟩,⟨369251,158,3⟩,⟨788673,157,5⟩,⟨210543,159,19⟩,⟨899355,157,11⟩,
  ⟨60025,161,3⟩,⟨512811,158,7⟩,⟨273795,159,11⟩,⟨146231,160,3⟩,⟨156219,160,11⟩,⟨667479,158,5⟩,
  ⟨713069,158,3⟩,⟨380757,159,5⟩,⟨813501,158,11⟩,⟨54315,162,7⟩,⟨116043,161,5⟩,⟨495867,159,5⟩,
  ⟨529723,159,3⟩,⟨283061,160,3⟩,⟨302511,160,5⟩,⟨646591,159,3⟩,⟨86375,162,3⟩,⟨92309,162,3⟩,
  ⟨789115,159,3⟩,⟨843333,159,7⟩,⟨450605,160,3⟩,⟨963127,159,3⟩,⟨128645,162,3⟩,⟨549875,160,3⟩,
  ⟨587843,160,3⟩,⟨157107,162,5⟩,⟨335863,161,3⟩,⟨718095,160,13⟩,⟨767595,160,7⟩,⟨205151,162,3⟩,
  ⟨438555,161,7⟩,⟨234395,162,3⟩,⟨1002339,160,11⟩,⟨535755,161,13⟩,⟨143235,163,7⟩,⟨612699,161,5⟩,
  ⟨327629,162,3⟩,⟨175183,163,3⟩,⟨749385,161,11⟩,⟨801439,161,3⟩,⟨428457,162,5⟩,⟨916359,161,5⟩,
  ⟨979963,161,3⟩,⟨1047907,161,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked27 : checks (Proth.num ⟨1047907,161,3⟩) (Proth.num ⟨1035507,149,7⟩) primes27=true := by decide +kernel

private theorem interval27 : Covers (Proth.num ⟨1035507,149,7⟩) (Proth.num ⟨1047907,161,3⟩) := certified _ _ _ (by decide +kernel) checked27

private def primes28 : List Proth := [
  ⟨70033,165,3⟩,⟨299655,163,11⟩,⟨20035,167,3⟩,⟨685899,162,5⟩,⟨733775,162,3⟩,⟨6133,169,3⟩,
  ⟨839687,162,3⟩,⟨898161,162,13⟩,⟨30025,167,3⟩,⟨513937,163,3⟩,⟨274919,164,3⟩,⟨588427,163,3⟩,
  ⟨629611,163,3⟩,⟨168447,165,7⟩,⟨45061,167,3⟩,⟨96449,166,3⟩,⟨412851,164,5⟩,⟨220917,165,17⟩,
  ⟨29553,168,5⟩,⟨1012111,163,3⟩,⟨541571,164,3⟩,⟨579771,164,5⟩,⟨620721,164,5⟩,⟨664419,164,13⟩,
  ⟨711335,164,3⟩,⟨761559,164,13⟩,⟨12737,170,3⟩,⟨872739,164,11⟩,⟨934371,164,5⟩,⟨500073,165,5⟩,
  ⟨535327,165,3⟩,⟨286667,166,3⟩,⟨614005,165,3⟩,⟨657547,165,3⟩,⟨704235,165,17⟩,⟨754153,165,3⟩,
  ⟨807613,165,3⟩,⟨216235,167,3⟩,⟨463131,166,7⟩,⟨247975,167,3⟩,⟨531159,166,5⟩,⟨569069,166,3⟩,
  ⟨609605,166,3⟩,⟨326565,167,13⟩,⟨349813,167,3⟩,⟨46841,170,3⟩,⟨401481,167,5⟩,⟨430147,167,3⟩,
  ⟨460857,167,5⟩,⟨246875,168,3⟩,⟨264501,168,5⟩,⟨283469,168,3⟩,⟨303755,168,3⟩,⟨651115,167,3⟩,
  ⟨348909,168,7⟩,⟨747843,167,7⟩,⟨801487,167,3⟩,⟨214749,169,5⟩,⟨460251,168,5⟩,⟨246645,169,13⟩,
  ⟨528653,168,3⟩,⟨566721,168,5⟩,⟨151895,170,3⟩,⟨651173,168,3⟩,⟨698111,168,3⟩,⟨93561,171,5⟩,
  ⟨802389,168,13⟩,⟨215061,170,23⟩,⟨461157,169,7⟩,⟨988853,168,3⟩,⟨33127,173,3⟩,⟨568455,169,17⟩,
  ⟨304817,170,3⟩,⟨653815,169,3⟩,⟨701143,169,3⟩,⟨751989,169,5⟩,⟨50409,173,5⟩,⟨432455,170,3⟩,
  ⟨927655,169,3⟩,⟨994855,169,3⟩,⟨533447,170,3⟩,⟨572157,170,5⟩,⟨613811,170,3⟩,⟨164643,172,5⟩,
  ⟨706547,170,3⟩,⟨758045,170,3⟩,⟨203303,172,3⟩,⟨109063,173,3⟩,⟨936089,170,3⟩,⟨125533,173,3⟩,
  ⟨269373,172,5⟩,⟨578185,171,3⟩,⟨620491,171,3⟩,⟨332975,172,3⟩,⟨714693,171,17⟩,⟨767067,171,5⟩,
  ⟨823207,171,3⟩,⟨883551,171,5⟩,⟨948283,171,3⟩,⟨1017795,171,7⟩,⟨273073,173,3⟩,⟨293169,173,5⟩,
  ⟨629421,172,5⟩,⟨675741,172,5⟩,⟨725523,172,5⟩,⟨778955,172,3⟩,⟨209039,174,3⟩,⟨448843,173,3⟩,
  ⟨963795,172,11⟩,⟨1034735,172,3⟩,⟨277725,174,13⟩,⟨298209,174,5⟩,⟨320271,174,11⟩,⟨85995,176,11⟩,
  ⟨46183,177,3⟩,⟨793615,173,3⟩,⟨426197,174,3⟩,⟨228871,175,3⟩,⟨491637,174,5⟩,⟨65955,177,7⟩,
  ⟨283431,175,5⟩,⟨152259,176,7⟩,⟨327187,175,3⟩,⟨703019,174,3⟩,⟨755319,174,5⟩,⟨405667,175,3⟩,
  ⟨435801,175,5⟩,⟨936465,174,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked28 : checks (Proth.num ⟨936465,174,11⟩) (Proth.num ⟨1047907,161,3⟩) primes28=true := by decide +kernel

private theorem interval28 : Covers (Proth.num ⟨1047907,161,3⟩) (Proth.num ⟨936465,174,11⟩) := certified _ _ _ (by decide +kernel) checked28

private def primes29 : List Proth := [
  ⟨1006091,174,3⟩,⟨270231,176,5⟩,⟨36307,179,3⟩,⟨624325,175,3⟩,⟨671055,175,13⟩,⟨721273,175,3⟩,
  ⟨387569,176,3⟩,⟨833161,175,3⟩,⟨447759,176,7⟩,⟨962551,175,3⟩,⟨1034601,175,5⟩,⟨555971,176,3⟩,
  ⟨597795,176,7⟩,⟨642639,176,7⟩,⟨690963,176,5⟩,⟨371449,177,3⟩,⟨199625,178,3⟩,⟨214631,178,3⟩,
  ⟨922965,176,13⟩,⟨7753,183,3⟩,⟨266729,178,3⟩,⟨573799,177,3⟩,⟨617055,177,19⟩,⟨331817,178,3⟩,
  ⟨713727,177,11⟩,⟨767689,177,3⟩,⟨825687,177,7⟩,⟨888127,177,3⟩,⟨955227,177,11⟩,⟨1027453,177,3⟩,
  ⟨276237,179,5⟩,⟨148605,180,7⟩,⟨319797,179,5⟩,⟨688187,178,3⟩,⟨740391,178,7⟩,⟨398281,179,3⟩,
  ⟨214269,180,7⟩,⟨922071,178,7⟩,⟨992117,178,3⟩,⟨2085,187,11⟩,⟨287219,180,3⟩,⟨618231,179,5⟩,
  ⟨332729,180,3⟩,⟨716271,179,5⟩,⟨192745,181,3⟩,⟨414839,180,3⟩,⟨446523,180,5⟩,⟨961255,179,3⟩,
  ⟨1034607,179,5⟩,⟨556763,180,3⟩,⟨299743,181,3⟩,⟨10085,186,3⟩,⟨694811,180,3⟩,⟨187001,182,3⟩,
  ⟨805379,180,3⟩,⟨867165,180,17⟩,⟨933503,180,3⟩,⟨1005069,180,7⟩,⟨33819,185,5⟩,⟨291387,182,5⟩,
  ⟨156913,183,3⟩,⟨42253,185,3⟩,⟨45505,185,3⟩,⟨196063,183,3⟩,⟨844677,181,7⟩,⟨909843,181,5⟩,
  ⟨490007,182,3⟩,⟨527657,182,3⟩,⟨568509,182,5⟩,⟨612311,182,3⟩,⟨659781,182,13⟩,⟨710909,182,3⟩,
  ⟨765845,182,3⟩,⟨825225,182,7⟩,⟨444561,183,5⟩,⟨957941,182,3⟩,⟨1032095,182,3⟩,⟨556057,183,3⟩,
  ⟨299681,184,3⟩,⟨646035,183,19⟩,⟨696253,183,3⟩,⟨750225,183,23⟩,⟨404321,184,3⟩,⟨217903,185,3⟩,
  ⟨1835,192,3⟩,⟨253153,185,3⟩,⟨545705,184,3⟩,⟨18387,189,11⟩,⟨634421,184,3⟩,⟨342049,185,3⟩,
  ⟨368809,185,3⟩,⟨795333,184,5⟩,⟨428799,185,5⟩,⟨924755,184,3⟩,⟨997121,184,3⟩,⟨537579,185,5⟩,
  ⟨72473,188,3⟩,⟨312699,186,5⟩,⟨674563,185,3⟩,⟨90939,188,7⟩,⟨784753,185,3⟩,⟨52899,189,5⟩,
  ⟨912957,185,11⟩,⟨984775,185,3⟩,⟨531101,186,3⟩,⟨572945,186,3⟩,⟨618251,186,3⟩,⟨333537,187,5⟩,
  ⟨359911,187,3⟩,⟨776645,186,3⟩,⟨837827,186,3⟩,⟨903947,186,3⟩,⟨975387,186,5⟩,⟨263103,188,5⟩,
  ⟨567997,187,3⟩,⟨613071,187,5⟩,⟨661683,187,7⟩,⟨714163,187,3⟩,⟨770907,187,5⟩,⟨832071,187,5⟩,
  ⟨898165,187,3⟩,⟨60595,191,3⟩,⟨523271,188,3⟩,⟨282405,189,17⟩,⟨152429,190,3⟩,⟨658319,188,3⟩,
  ⟨710883,188,5⟩,⟨767621,188,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked29 : checks (Proth.num ⟨767621,188,3⟩) (Proth.num ⟨936465,174,11⟩) primes29=true := by decide +kernel

private theorem interval29 : Covers (Proth.num ⟨936465,174,11⟩) (Proth.num ⟨767621,188,3⟩) := certified _ _ _ (by decide +kernel) checked29

private def primes30 : List Proth := [
  ⟨207195,190,11⟩,⟨447445,189,3⟩,⟨483057,189,7⟩,⟨1043123,188,3⟩,⟨563149,189,3⟩,⟨304161,190,7⟩,
  ⟨657025,189,3⟩,⟨709665,189,29⟩,⟨191647,191,3⟩,⟨828069,189,5⟩,⟨447239,190,3⟩,⟨241537,191,3⟩,
  ⟨1043653,189,3⟩,⟨563681,190,3⟩,⟨609101,190,3⟩,⟨329101,191,3⟩,⟨177795,192,7⟩,⟨768351,190,7⟩,
  ⟨415117,191,3⟩,⟨897137,190,3⟩,⟨969335,190,3⟩,⟨1047431,190,3⟩,⟨70719,194,5⟩,⟨152875,193,3⟩,
  ⟨165243,193,5⟩,⟨89267,194,3⟩,⟨771937,191,3⟩,⟨417083,192,3⟩,⟨901675,191,3⟩,⟨974593,191,3⟩,
  ⟨263367,193,23⟩,⟨35595,196,13⟩,⟨615785,192,3⟩,⟨20809,197,3⟩,⟨719931,192,5⟩,⟨97311,195,5⟩,
  ⟨420903,193,5⟩,⟨227537,194,3⟩,⟨492085,193,3⟩,⟨133027,195,3⟩,⟨143865,195,7⟩,⟨311217,194,5⟩,
  ⟨42079,197,3⟩,⟨364131,194,7⟩,⟨196951,195,3⟩,⟨852085,193,3⟩,⟨921705,193,7⟩,⟨498515,194,3⟩,
  ⟨539247,194,5⟩,⟨291723,195,11⟩,⟨78919,197,3⟩,⟨683187,194,5⟩,⟨739275,194,7⟩,⟨399981,195,5⟩,
  ⟨216369,196,23⟩,⟨117063,197,5⟩,⟨506715,195,7⟩,⟨137085,197,7⟩,⟨593587,195,3⟩,⟨642535,195,3⟩,
  ⟨347745,196,19⟩,⟨94107,198,5⟩,⟨814713,195,23⟩,⟨440951,196,3⟩,⟨954655,195,3⟩,⟨1033435,195,3⟩,
  ⟨279675,197,7⟩,⟨302785,197,3⟩,⟨655743,196,5⟩,⟨177521,198,3⟩,⟨12015,202,7⟩,⟨104085,199,17⟩,
  ⟨450859,197,3⟩,⟨122035,199,3⟩,⟨528553,197,3⟩,⟨572523,197,5⟩,⟨620175,197,11⟩,⟨671787,197,7⟩,
  ⟨22737,202,5⟩,⟨788145,197,11⟩,⟨853777,197,3⟩,⟨231193,199,3⟩,⟨125225,200,3⟩,⟨67825,201,3⟩,
  ⟨36747,202,5⟩,⟨159273,200,5⟩,⟨345177,199,5⟩,⟨374041,199,3⟩,⟨810675,198,13⟩,⟨439231,199,3⟩,
  ⟨475923,199,31⟩,⟨257843,200,3⟩,⟨279393,200,5⟩,⟨151425,201,7⟩,⟨656571,199,5⟩,⟨355845,200,11⟩,
  ⟨771507,199,5⟩,⟨209067,201,13⟩,⟨906481,199,3⟩,⟨491229,200,7⟩,⟨133125,202,23⟩,⟨577445,200,3⟩,
  ⟨626139,200,11⟩,⟨169751,202,3⟩,⟨736173,200,5⟩,⟨798315,200,19⟩,⟨108207,203,5⟩,⟨938655,200,7⟩,
  ⟨1017825,200,7⟩,⟨275859,202,5⟩,⟨598515,201,7⟩,⟨20289,206,5⟩,⟨22005,206,7⟩,⟨763845,201,11⟩,
  ⟨828643,201,3⟩,⟨449451,202,11⟩,⟨243777,203,5⟩,⟨528737,202,3⟩,⟨573791,202,3⟩,⟨311341,203,3⟩,
  ⟨168935,204,3⟩,⟨366661,203,3⟩,⟨795747,202,5⟩,⟨13493,208,3⟩,⟨468531,203,5⟩,⟨1016817,202,5⟩,
  ⟨137889,205,5⟩,⟨149673,205,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked30 : checks (Proth.num ⟨149673,205,5⟩) (Proth.num ⟨767621,188,3⟩) primes30=true := by decide +kernel

private theorem interval30 : Covers (Proth.num ⟨767621,188,3⟩) (Proth.num ⟨149673,205,5⟩) := certified _ _ _ (by decide +kernel) checked30

private def primes31 : List Proth := [
  ⟨324965,204,3⟩,⟨705481,203,3⟩,⟨765711,203,5⟩,⟨25973,208,3⟩,⟨112779,206,5⟩,⟨979351,203,3⟩,
  ⟨531579,204,7⟩,⟨577131,204,5⟩,⟨156681,206,11⟩,⟨340299,205,5⟩,⟨739109,204,3⟩,⟨401325,205,7⟩,
  ⟨871649,204,3⟩,⟨118321,207,3⟩,⟨513969,205,5⟩,⟨558117,205,13⟩,⟨606237,205,11⟩,⟨329289,206,5⟩,
  ⟨357719,206,3⟩,⟨777205,205,3⟩,⟨422129,206,3⟩,⟨114641,208,3⟩,⟨996313,205,3⟩,⟨33821,210,3⟩,
  ⟨588029,206,3⟩,⟨319515,207,11⟩,⟨694319,206,3⟩,⟨47157,210,5⟩,⟨409983,207,11⟩,⟨222765,208,7⟩,
  ⟨968357,206,3⟩,⟨526057,207,3⟩,⟨571863,207,11⟩,⟨621691,207,3⟩,⟨675837,207,5⟩,⟨734715,207,7⟩,
  ⟨399365,208,3⟩,⟨217047,209,7⟩,⟨943833,207,7⟩,⟨128259,210,5⟩,⟨557645,208,3⟩,⟨606249,208,19⟩,
  ⟨659235,208,7⟩,⟨179229,210,5⟩,⟨779619,208,7⟩,⟨847839,208,11⟩,⟨460989,209,5⟩,⟨125295,211,11⟩,
  ⟨136261,211,3⟩,⟨592929,209,5⟩,⟨161251,211,3⟩,⟨701635,209,3⟩,⟨763275,209,7⟩,⟨415155,210,7⟩,
  ⟨903205,209,3⟩,⟨245647,211,3⟩,⟨33405,214,7⟩,⟨581631,210,7⟩,⟨632867,210,3⟩,⟨344337,211,5⟩,
  ⟨749417,210,3⟩,⟨407751,211,5⟩,⟨110917,213,3⟩,⟨965501,210,3⟩,⟨262665,212,7⟩,⟨285939,212,11⟩,
  ⟨311253,212,5⟩,⟨677697,211,5⟩,⟨737667,211,5⟩,⟨803067,211,5⟩,⟨109281,214,7⟩,⟨475881,212,5⟩,
  ⟨1036051,211,3⟩,⟨563921,212,3⟩,⟨613971,212,5⟩,⟨668601,212,5⟩,⟨728141,212,3⟩,⟨99115,215,3⟩,
  ⟨215855,214,3⟩,⟨58763,216,3⟩,⟨1023941,212,3⟩,⟨139335,215,13⟩,⟨607165,213,3⟩,⟨661435,213,3⟩,
  ⟨180073,215,3⟩,⟨392357,214,3⟩,⟨854895,213,7⟩,⟨931327,213,3⟩,⟨507311,214,3⟩,⟨552657,214,5⟩,
  ⟨37641,218,7⟩,⟨163989,216,11⟩,⟨714839,214,3⟩,⟨194753,216,3⟩,⟨106123,217,3⟩,⟨925061,214,3⟩,
  ⟨504033,215,7⟩,⟨549237,215,5⟩,⟨299369,216,3⟩,⟨652683,215,13⟩,⟨711543,215,11⟩,⟨387813,216,5⟩,
  ⟨845535,215,7⟩,⟨921811,215,3⟩,⟨1004967,215,5⟩,⟨68461,219,3⟩,⟨597275,216,3⟩,⟨651263,216,3⟩,
  ⟨177557,218,3⟩,⟨774219,216,11⟩,⟨422155,217,3⟩,⟨460299,217,5⟩,⟨501987,217,7⟩,⟨547453,217,3⟩,
  ⟨298419,218,5⟩,⟨325559,218,3⟩,⟨355175,218,3⟩,⟨774943,217,3⟩,⟨211351,219,3⟩,⟨461139,218,5⟩,
  ⟨1006167,217,7⟩,⟨68605,221,3⟩,⟨299425,219,3⟩,⟨653241,218,13⟩,⟨712911,218,11⟩,⟨777845,218,3⟩,
  ⟨848909,218,3⟩,⟨115803,221,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked31 : checks (Proth.num ⟨115803,221,5⟩) (Proth.num ⟨149673,205,5⟩) primes31=true := by decide +kernel

private theorem interval31 : Covers (Proth.num ⟨149673,205,5⟩) (Proth.num ⟨115803,221,5⟩) := certified _ _ _ (by decide +kernel) checked31

private def primes32 : List Proth := [
  ⟨1010951,218,3⟩,⟨551647,219,3⟩,⟨150553,221,3⟩,⟨657171,219,5⟩,⟨717451,219,3⟩,⟨783237,219,5⟩,
  ⟨855061,219,3⟩,⟨466749,220,7⟩,⟨509571,220,5⟩,⟨8691,226,7⟩,⟨607371,220,5⟩,⟨165759,222,5⟩,
  ⟨724095,220,7⟩,⟨98847,223,5⟩,⟨107947,223,3⟩,⟨943109,220,3⟩,⟨1029923,220,3⟩,⟨35145,225,23⟩,
  ⟨614139,221,5⟩,⟨167727,223,5⟩,⟨366485,222,3⟩,⟨200193,223,11⟩,⟨27339,226,5⟩,⟨238935,223,7⟩,
  ⟨522069,222,5⟩,⟨71293,225,3⟩,⟨38945,226,3⟩,⟨680811,222,17⟩,⟨744017,222,3⟩,⟨406557,223,5⟩,
  ⟨444291,223,5⟩,⟨121389,225,5⟩,⟨530601,223,5⟩,⟨579987,223,5⟩,⟨634071,223,5⟩,⟨693175,223,3⟩,
  ⟨757753,223,3⟩,⟨103547,226,3⟩,⟨452775,224,11⟩,⟨989971,223,3⟩,⟨67641,227,5⟩,⟨591803,224,3⟩,
  ⟨647139,224,19⟩,⟨707703,224,5⟩,⟨773949,224,23⟩,⟨211581,226,11⟩,⟨925503,224,5⟩,⟨506067,225,7⟩,
  ⟨553467,225,11⟩,⟨302681,226,3⟩,⟨331101,226,7⟩,⟨181093,227,3⟩,⟨198121,227,3⟩,⟨866943,225,5⟩,
  ⟨474231,226,17⟩,⟨518751,226,13⟩,⟨283725,227,11⟩,⟨620769,226,5⟩,⟨339505,227,3⟩,⟨371547,227,5⟩,
  ⟨813171,226,11⟩,⟨889869,226,5⟩,⟨973821,226,19⟩,⟨133203,229,5⟩,⟨583195,227,3⟩,⟨638433,227,7⟩,
  ⟨174703,229,3⟩,⟨765067,227,3⟩,⟨837567,227,5⟩,⟨916875,227,11⟩,⟨1003731,227,5⟩,⟨549423,228,5⟩,
  ⟨601713,228,5⟩,⟨41181,232,5⟩,⟨360747,229,13⟩,⟨789653,228,3⟩,⟨432403,229,3⟩,⟨947039,228,3⟩,
  ⟨259295,230,3⟩,⟨35497,233,3⟩,⟨621985,229,3⟩,⟨681319,229,3⟩,⟨373221,230,7⟩,⟨408881,230,3⟩,
  ⟨223971,231,5⟩,⟨981495,229,7⟩,⟨268821,231,5⟩,⟨589145,230,3⟩,⟨645681,230,11⟩,⟨353791,231,3⟩,
  ⟨775359,230,5⟩,⟨106215,233,7⟩,⟨232743,232,5⟩,⟨1020309,230,5⟩,⟨69885,234,11⟩,⟨612933,231,7⟩,
  ⟨167979,233,5⟩,⟨736617,231,5⟩,⟨201895,233,3⟩,⟨885297,231,5⟩,⟨485255,232,3⟩,⟨531939,232,13⟩,
  ⟨145809,234,5⟩,⟨639573,232,5⟩,⟨701369,232,3⟩,⟨769181,232,3⟩,⟨843401,232,3⟩,⟨115615,235,3⟩,
  ⟨1014185,232,3⟩,⟨278045,234,3⟩,⟨609933,233,5⟩,⟨669153,233,5⟩,⟨733993,233,3⟩,⟨3145,241,3⟩,
  ⟨883293,233,5⟩,⟨121121,236,3⟩,⟨265737,235,5⟩,⟨583269,234,5⟩,⟨640061,234,3⟩,⟨702387,234,5⟩,
  ⟨385423,235,3⟩,⟨422983,235,3⟩,⟨464221,235,3⟩,⟨1018389,234,5⟩,⟨558793,235,3⟩,⟨613483,235,3⟩,
  ⟨168369,237,5⟩,⟨739291,235,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked32 : checks (Proth.num ⟨739291,235,3⟩) (Proth.num ⟨115803,221,5⟩) primes32=true := by decide +kernel

private theorem interval32 : Covers (Proth.num ⟨115803,221,5⟩) (Proth.num ⟨739291,235,3⟩) := certified _ _ _ (by decide +kernel) checked32

private def primes33 : List Proth := [
  ⟨405819,236,11⟩,⟨890953,235,3⟩,⟨978141,235,5⟩,⟨268435,237,3⟩,⟨589629,236,7⟩,⟨323775,237,17⟩,
  ⟨177779,238,3⟩,⟨780689,236,3⟩,⟨857393,236,3⟩,⟨29425,241,3⟩,⟨129253,239,3⟩,⟨567697,237,3⟩,
  ⟨311831,238,3⟩,⟨685059,237,5⟩,⟨94079,240,3⟩,⟨51655,241,3⟩,⟨454007,238,3⟩,⟨498791,238,3⟩,
  ⟨273967,239,3⟩,⟨602081,238,3⟩,⟨661661,238,3⟩,⟨181781,240,3⟩,⟨799065,238,7⟩,⟨878039,238,3⟩,
  ⟨482485,239,3⟩,⟨132567,241,7⟩,⟨291459,240,11⟩,⟨160203,241,5⟩,⟨352205,240,3⟩,⟨48393,243,7⟩,
  ⟨106391,242,3⟩,⟨233859,241,5⟩,⟨257085,241,7⟩,⟨282633,241,5⟩,⟨621623,240,3⟩,⟨683649,240,7⟩,
  ⟨93973,243,3⟩,⟨103335,243,7⟩,⟨909105,240,7⟩,⟨31245,245,7⟩,⟨274895,242,3⟩,⟨604845,241,7⟩,
  ⟨41589,245,5⟩,⟨731907,241,7⟩,⟨402587,242,3⟩,⟨885819,241,5⟩,⟨487265,242,3⟩,⟨536061,242,11⟩,
  ⟨589925,242,3⟩,⟨649251,242,11⟩,⟨178593,244,5⟩,⟨786161,242,3⟩,⟨864749,242,3⟩,⟨118959,245,5⟩,
  ⟨1047335,242,3⟩,⟨36015,247,13⟩,⟨158583,245,5⟩,⟨174577,245,3⟩,⟨768717,243,5⟩,⟨846315,243,7⟩,
  ⟨931693,243,3⟩,⟨1025731,243,3⟩,⟨564629,244,3⟩,⟨155451,246,7⟩,⟨342405,245,11⟩,⟨754169,244,3⟩,
  ⟨830271,244,5⟩,⟨914379,244,7⟩,⟨1006961,244,3⟩,⟨554493,245,5⟩,⟨305405,246,3⟩,⟨21029,250,3⟩,
  ⟨741363,245,5⟩,⟨408387,246,5⟩,⟨449847,246,5⟩,⟨61947,249,11⟩,⟨545915,246,3⟩,⟨300787,247,3⟩,
  ⟨662975,246,3⟩,⟨22831,251,3⟩,⟨402543,247,7⟩,⟨887217,246,5⟩,⟨488863,247,3⟩,⟨134679,249,5⟩,
  ⟨296949,248,7⟩,⟨654763,247,3⟩,⟨721807,247,3⟩,⟨795553,247,3⟩,⟨877053,247,13⟩,⟨966861,247,5⟩,
  ⟨266473,249,3⟩,⟨146939,250,3⟩,⟨80985,251,7⟩,⟨714441,248,5⟩,⟨787889,248,3⟩,⟨868931,248,3⟩,
  ⟨958121,248,3⟩,⟨528267,249,17⟩,⟨582687,249,11⟩,⟨642787,249,3⟩,⟨709069,249,3⟩,⟨97785,252,7⟩,
  ⟨863023,249,3⟩,⟨238023,251,7⟩,⟨65649,253,5⟩,⟨144881,252,3⟩,⟨639549,250,5⟩,⟨352863,251,11⟩,
  ⟨97359,253,5⟩,⟨429781,251,3⟩,⟨474325,251,3⟩,⟨1046877,250,5⟩,⟨9025,257,3⟩,⟨637231,251,3⟩,
  ⟨175825,253,3⟩,⟨776461,251,3⟩,⟨214299,253,5⟩,⟨118281,254,7⟩,⟨522321,252,5⟩,⟨288253,253,3⟩,
  ⟨318327,253,11⟩,⟨43935,256,7⟩,⟨776355,252,7⟩,⟨214329,254,5⟩,⟨59145,256,17⟩,⟨522549,253,5⟩,
  ⟨288545,254,3⟩,⟨637557,253,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked33 : checks (Proth.num ⟨637557,253,7⟩) (Proth.num ⟨739291,235,3⟩) primes33=true := by decide +kernel

private theorem interval33 : Covers (Proth.num ⟨739291,235,3⟩) (Proth.num ⟨637557,253,7⟩) := certified _ _ _ (by decide +kernel) checked33

private def primes34 : List Proth := [
  ⟨704347,253,3⟩,⟨778107,253,7⟩,⟨859539,253,5⟩,⟨949579,253,3⟩,⟨262231,255,3⟩,⟨289771,255,3⟩,
  ⟨160089,256,11⟩,⟨707579,254,3⟩,⟨48875,258,3⟩,⟨864251,254,3⟩,⟨477553,255,3⟩,⟨263799,256,7⟩,
  ⟨583287,255,5⟩,⟨644757,255,5⟩,⟨178167,257,17⟩,⟨787803,255,7⟩,⟨870927,255,5⟩,⟨240699,257,5⟩,
  ⟨532025,256,3⟩,⟨588203,256,3⟩,⟨650399,256,3⟩,⟨719303,256,3⟩,⟨397699,257,3⟩,⟨439827,257,11⟩,
  ⟨486403,257,3⟩,⟨537757,257,3⟩,⟨594895,257,3⟩,⟨658135,257,3⟩,⟨90989,260,3⟩,⟨805309,257,3⟩,
  ⟨890769,257,5⟩,⟨985467,257,17⟩,⟨136259,260,3⟩,⟨301557,259,5⟩,⟨333735,259,7⟩,⟨369345,259,7⟩,
  ⟨817487,258,3⟩,⟨226181,260,3⟩,⟨1000901,258,3⟩,⟨276909,260,11⟩,⟨153235,261,3⟩,⟨678517,259,3⟩,
  ⟨751173,259,7⟩,⟨415779,260,19⟩,⟨460271,260,3⟩,⟨127361,262,3⟩,⟨140997,262,5⟩,⟨78033,263,7⟩,
  ⟨691329,260,7⟩,⟨382695,261,11⟩,⟨105945,263,11⟩,⟨117325,263,3⟩,⟨64959,264,7⟩,⟨575455,261,3⟩,
  ⟨637515,261,11⟩,⟨706279,261,3⟩,⟨782289,261,5⟩,⟨433335,262,17⟩,⟨480071,262,3⟩,⟨132935,264,3⟩,
  ⟨294585,263,7⟩,⟨1275,271,7⟩,⟨180843,264,5⟩,⟨400807,263,3⟩,⟨888099,262,5⟩,⟨123027,265,11⟩,
  ⟨545161,263,3⟩,⟨604321,263,3⟩,⟨669823,263,3⟩,⟨742537,263,3⟩,⟨823197,263,5⟩,⟨912621,263,5⟩,
  ⟨505853,264,3⟩,⟨4381,271,3⟩,⟨621803,264,3⟩,⟨689561,264,3⟩,⟨191181,266,7⟩,⟨424047,265,7⟩,
  ⟨940463,264,3⟩,⟨521443,265,3⟩,⟨289079,266,3⟩,⟨160327,267,3⟩,⟨355707,266,5⟩,⟨789063,265,5⟩,
  ⟨875389,265,3⟩,⟨121395,268,7⟩,⟨134673,268,5⟩,⟨597759,266,5⟩,⟨331651,267,3⟩,⟨736125,266,7⟩,
  ⟨816827,266,3⟩,⟨453027,267,5⟩,⟨7855,273,3⟩,⟨278769,268,7⟩,⟨154723,269,3⟩,⟨343529,268,3⟩,
  ⟨381293,268,3⟩,⟨846565,267,3⟩,⟨469745,268,3⟩,⟨260745,269,7⟩,⟨578531,268,3⟩,⟨160601,270,3⟩,
  ⟨44579,272,3⟩,⟨791883,268,5⟩,⟨219857,270,3⟩,⟨976641,268,5⟩,⟨271095,270,7⟩,⟨301155,270,7⟩,
  ⟨669037,269,3⟩,⟨23225,274,3⟩,⟨412649,270,3⟩,⟨458337,270,5⟩,⟨254587,271,3⟩,⟨282757,271,3⟩,
  ⟨628455,270,7⟩,⟨698385,270,7⟩,⟨388005,271,31⟩,⟨431185,271,3⟩,⟨958301,270,3⟩,⟨266199,272,17⟩,
  ⟨73979,274,3⟩,⟨328961,272,3⟩,⟨91409,274,3⟩,⟨812937,271,5⟩,⟨451853,272,3⟩,⟨1004503,271,3⟩,
  ⟨558323,272,3⟩,⟨620891,272,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked34 : checks (Proth.num ⟨620891,272,3⟩) (Proth.num ⟨637557,253,7⟩) primes34=true := by decide +kernel

private theorem interval34 : Covers (Proth.num ⟨637557,253,7⟩) (Proth.num ⟨620891,272,3⟩) := certified _ _ _ (by decide +kernel) checked34

private def primes35 : List Proth := [
  ⟨172577,274,3⟩,⟨191921,274,3⟩,⟨213389,274,3⟩,⟨949085,272,3⟩,⟨527715,273,7⟩,⟨587067,273,11⟩,
  ⟨653095,273,3⟩,⟨726517,273,3⟩,⟨808203,273,5⟩,⟨898897,273,3⟩,⟨124989,276,11⟩,⟨556167,274,5⟩,
  ⟨618657,274,5⟩,⟨43029,278,5⟩,⟨765989,274,3⟩,⟨26635,279,3⟩,⟨948507,274,5⟩,⟨263853,276,5⟩,
  ⟨587371,275,3⟩,⟨326933,276,3⟩,⟨727897,275,3⟩,⟨810141,275,5⟩,⟨225417,277,7⟩,⟨1003147,275,3⟩,
  ⟨558345,276,11⟩,⟨621485,276,3⟩,⟨692099,276,3⟩,⟨770709,276,7⟩,⟨858209,276,3⟩,⟨955611,276,5⟩,
  ⟨266045,278,3⟩,⟨592677,277,7⟩,⟨165057,279,5⟩,⟨367679,278,3⟩,⟨819097,277,3⟩,⟨912415,277,3⟩,
  ⟨1016383,277,3⟩,⟨566105,278,3⟩,⟨630855,278,13⟩,⟨702831,278,13⟩,⟨195755,280,3⟩,⟨436263,279,7⟩,
  ⟨60771,282,11⟩,⟨541743,279,7⟩,⟨603913,279,3⟩,⟨673191,279,5⟩,⟨750451,279,3⟩,⟨418221,280,5⟩,
  ⟨932335,279,3⟩,⟨1039281,279,5⟩,⟨36195,284,7⟩,⟨322753,281,3⟩,⟨719723,280,3⟩,⟨802571,280,3⟩,
  ⟨447475,281,3⟩,⟨997913,280,3⟩,⟨278165,282,3⟩,⟨620553,281,5⟩,⟨692083,281,3⟩,⟨193003,283,3⟩,
  ⟨861123,281,5⟩,⟨960573,281,5⟩,⟨535401,282,7⟩,⟨597455,282,3⟩,⟨333325,283,3⟩,⟨743547,282,5⟩,
  ⟨207401,284,3⟩,⟨925769,282,3⟩,⟨258261,284,5⟩,⟨576393,283,11⟩,⟨321675,284,7⟩,⟨359081,284,3⟩,
  ⟨801691,283,3⟩,⟨223717,285,3⟩,⟨499473,284,5⟩,⟨557321,284,3⟩,⟨311157,285,13⟩,⟨173729,286,3⟩,
  ⟨193949,286,3⟩,⟨433123,285,3⟩,⟨483655,285,3⟩,⟨67499,288,3⟩,⟨603205,285,3⟩,⟨336891,286,19⟩,
  ⟨752595,285,11⟩,⟨420345,286,17⟩,⟨469479,286,5⟩,⟨32769,290,5⟩,⟨292933,287,3⟩,⟨81829,289,3⟩,
  ⟨365677,287,3⟩,⟨817175,286,3⟩,⟨912855,286,13⟩,⟨1019745,286,11⟩,⟨142423,289,3⟩,⟨159205,289,3⟩,
  ⟨711855,287,7⟩,⟨397745,288,3⟩,⟨889113,287,13⟩,⟨993871,287,3⟩,⟨555461,288,3⟩,⟨155271,290,7⟩,
  ⟨346977,289,7⟩,⟨387999,289,5⟩,⟨867725,288,3⟩,⟨485155,289,3⟩,⟨542205,289,13⟩,⟨606393,289,5⟩,
  ⟨339147,290,5⟩,⟨379311,290,7⟩,⟨424301,290,3⟩,⟨949195,289,3⟩,⟨265341,291,5⟩,⟨9275,296,3⟩,
  ⟨82995,293,13⟩,⟨92857,293,3⟩,⟨51941,294,3⟩,⟨929801,290,3⟩,⟨520221,291,5⟩,⟨291045,292,11⟩,
  ⟨10173,297,5⟩,⟨182163,293,5⟩,⟨815583,291,7⟩,⟨912927,291,5⟩,⟨255475,293,3⟩,⟨571715,292,3⟩,
  ⟨640095,292,7⟩,⟨716645,292,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked35 : checks (Proth.num ⟨716645,292,3⟩) (Proth.num ⟨620891,272,3⟩) primes35=true := by decide +kernel

private theorem interval35 : Covers (Proth.num ⟨620891,272,3⟩) (Proth.num ⟨716645,292,3⟩) := certified _ _ _ (by decide +kernel) checked35

private def primes36 : List Proth := [
  ⟨802419,292,11⟩,⟨898331,292,3⟩,⟨1005735,292,7⟩,⟨281507,294,3⟩,⟨315197,294,3⟩,⟨706003,293,3⟩,
  ⟨790797,293,13⟩,⟨442805,294,3⟩,⟨991965,293,7⟩,⟨277753,295,3⟩,⟨622341,294,7⟩,⟨697257,294,5⟩,
  ⟨781139,294,3⟩,⟨437623,295,3⟩,⟨490371,295,5⟩,⟨137365,297,3⟩,⟨153957,297,7⟩,⟨690277,295,3⟩,
  ⟨193417,297,3⟩,⟨433563,296,5⟩,⟨971697,295,5⟩,⟨544565,296,3⟩,⟨305229,297,5⟩,⟨342253,297,3⟩,
  ⟨23985,301,7⟩,⟨53765,300,3⟩,⟨964545,296,19⟩,⟨270309,298,5⟩,⟨606247,297,3⟩,⟨84989,300,3⟩,
  ⟨762535,297,3⟩,⟨855217,297,3⟩,⟨959173,297,3⟩,⟨268947,299,5⟩,⟨301735,299,3⟩,⟨677109,298,5⟩,
  ⟨759629,298,3⟩,⟨852359,298,3⟩,⟨478173,299,13⟩,⟨536517,299,5⟩,⟨602197,299,3⟩,⟨675897,299,5⟩,
  ⟨758593,299,3⟩,⟨851151,299,5⟩,⟨955281,299,5⟩,⟨1047,309,13⟩,⟨150459,302,5⟩,⟨675761,300,3⟩,
  ⟨189659,302,3⟩,⟨212949,302,5⟩,⟨478183,301,3⟩,⟨268439,302,3⟩,⟨301379,302,3⟩,⟨676917,301,7⟩,
  ⟨380105,302,3⟩,⟨426869,302,3⟩,⟨958903,301,3⟩,⟨134585,304,3⟩,⟨302323,303,3⟩,⟨679311,302,13⟩,
  ⟨763227,302,5⟩,⟨428751,303,5⟩,⟨481717,303,3⟩,⟨135297,305,11⟩,⟨608185,303,3⟩,⟨683547,303,5⟩,
  ⟨384129,304,7⟩,⟨863391,303,5⟩,⟨485219,304,3⟩,⟨68155,307,3⟩,⟨306493,305,3⟩,⟨344593,305,3⟩,
  ⟨387367,305,3⟩,⟨435523,305,3⟩,⟨979313,304,3⟩,⟨137613,307,11⟩,⟨154773,307,7⟩,⟨348129,306,5⟩,
  ⟨391425,306,7⟩,⟨880423,305,3⟩,⟨247563,307,7⟩,⟨556877,306,3⟩,⟨626565,306,7⟩,⟨176169,308,13⟩,
  ⟨396321,307,5⟩,⟨445917,307,5⟩,⟨501621,307,5⟩,⟨564297,307,5⟩,⟨635001,307,5⟩,⟨357345,308,7⟩,
  ⟨402179,308,3⟩,⟨905271,307,5⟩,⟨1018881,307,5⟩,⟨573143,308,3⟩,⟨161325,310,7⟩,⟨363259,309,3⟩,
  ⟨817769,308,3⟩,⟨920715,308,7⟩,⟨1036509,308,7⟩,⟨36465,313,19⟩,⟨328497,310,5⟩,⟨92489,312,3⟩,
  ⟨208335,311,13⟩,⟨234645,311,7⟩,⟨528525,310,7⟩,⟨297715,311,3⟩,⟨670727,310,3⟩,⟨47219,314,3⟩,
  ⟨851117,310,3⟩,⟨958881,310,13⟩,⟨540057,311,5⟩,⟨608461,311,3⟩,⟨342861,312,5⟩,⟨386421,312,5⟩,
  ⟨871003,311,3⟩,⟨122685,314,11⟩,⟨553043,312,3⟩,⟨311755,313,3⟩,⟨351379,313,3⟩,⟨792315,312,7⟩,
  ⟨223317,314,5⟩,⟨1006863,312,5⟩,⟨567543,313,5⟩,⟨640039,313,3⟩,⟨721479,313,5⟩,⟨203413,315,3⟩,
  ⟨114705,316,7⟩,⟨1034665,313,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked36 : checks (Proth.num ⟨1034665,313,3⟩) (Proth.num ⟨716645,292,3⟩) primes36=true := by decide +kernel

private theorem interval36 : Covers (Proth.num ⟨716645,292,3⟩) (Proth.num ⟨1034665,313,3⟩) := certified _ _ _ (by decide +kernel) checked36

private def primes37 : List Proth := [
  ⟨583451,314,3⟩,⟨328857,315,5⟩,⟨92755,317,3⟩,⟨836711,314,3⟩,⟨235979,316,3⟩,⟨532435,315,3⟩,
  ⟨300449,316,3⟩,⟨678111,315,5⟩,⟨382599,316,11⟩,⟨215847,317,7⟩,⟨487119,316,7⟩,⟨549693,316,5⟩,
  ⟨310237,317,3⟩,⟨350245,317,3⟩,⟨197667,318,5⟩,⟨446283,317,5⟩,⟨1007483,316,3⟩,⟨568429,317,3⟩,
  ⟨320979,318,5⟩,⟨724983,317,5⟩,⟨818713,317,3⟩,⟨924459,317,5⟩,⟨1043989,317,3⟩,⟨294753,319,7⟩,
  ⟨83187,321,7⟩,⟨751811,318,3⟩,⟨212331,320,5⟩,⟨959391,318,7⟩,⟨270963,320,5⟩,⟨306099,320,13⟩,
  ⟨691747,319,3⟩,⟨781647,319,5⟩,⟨883213,319,3⟩,⟨997987,319,3⟩,⟨70491,323,5⟩,⟨318763,321,3⟩,
  ⟨720525,320,11⟩,⟨407245,321,3⟩,⟨920721,320,5⟩,⟨1040873,320,3⟩,⟨147087,323,5⟩,⟨665275,321,3⟩,
  ⟨752049,321,5⟩,⟨425195,322,3⟩,⟨961687,321,3⟩,⟨543687,322,5⟩,⟨615059,322,3⟩,⟨86967,325,11⟩,
  ⟨49191,326,7⟩,⟨111289,325,3⟩,⟨62937,326,5⟩,⟨284619,324,7⟩,⟨644115,323,11⟩,⟨728743,323,3⟩,
  ⟨824677,323,3⟩,⟨466545,324,7⟩,⟨527919,324,13⟩,⟨149345,326,3⟩,⟨676185,324,7⟩,⟨191369,326,3⟩,
  ⟨216639,326,5⟩,⟨122605,327,3⟩,⟨555073,325,3⟩,⟨628407,325,7⟩,⟨44473,329,3⟩,⟨805213,325,3⟩,
  ⟨28491,330,7⟩,⟨63,339,13⟩,⟨146033,328,3⟩,⟨661637,326,3⟩,⟨374715,327,19⟩,⟨848619,326,5⟩,
  ⟨961257,326,5⟩,⟨272223,328,5⟩,⟨308465,328,3⟩,⟨349493,328,3⟩,⟨49491,331,5⟩,⟨897223,327,3⟩,
  ⟨1016485,327,3⟩,⟨287955,329,17⟩,⟨652773,328,5⟩,⟨369987,329,7⟩,⟨104847,331,5⟩,⟨237705,330,7⟩,
  ⟨134715,331,17⟩,⟨611037,329,11⟩,⟨173221,331,3⟩,⟨785683,329,3⟩,⟨222723,331,7⟩,⟨1010235,329,7⟩,
  ⟨572769,330,5⟩,⟨649647,330,5⟩,⟨368421,331,5⟩,⟨835685,330,3⟩,⟨473953,331,3⟩,⟨537585,331,11⟩,
  ⟨152445,333,7⟩,⟨691803,331,13⟩,⟨784975,331,3⟩,⟨890691,331,5⟩,⟨126309,334,5⟩,⟨71647,335,3⟩,
  ⟨162651,334,11⟩,⟨738281,332,3⟩,⟨209457,334,5⟩,⟨950961,332,5⟩,⟨539617,333,3⟩,⟨612457,333,3⟩,
  ⟨173857,335,3⟩,⟨789609,333,5⟩,⟨224133,335,11⟩,⟨1018005,333,7⟩,⟨144485,336,3⟩,⟨328231,335,3⟩,
  ⟨372757,335,3⟩,⟨52925,338,3⟩,⟨240461,336,3⟩,⟨546021,335,5⟩,⟨620095,335,3⟩,⟨352233,336,5⟩,
  ⟨800433,335,7⟩,⟨909463,335,3⟩,⟨1033303,335,3⟩,⟨73381,339,3⟩,⟨166805,338,3⟩,⟨757379,336,3⟩,
  ⟨860679,336,7⟩,⟨978219,336,17⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked37 : checks (Proth.num ⟨978219,336,17⟩) (Proth.num ⟨1034665,313,3⟩) primes37=true := by decide +kernel

private theorem interval37 : Covers (Proth.num ⟨1034665,313,3⟩) (Proth.num ⟨978219,336,17⟩) := certified _ _ _ (by decide +kernel) checked37

private def primes38 : List Proth := [
  ⟨555897,337,17⟩,⟨632043,337,5⟩,⟨179655,339,19⟩,⟨816697,337,3⟩,⟨928483,337,3⟩,⟨65965,341,3⟩,
  ⟨149939,340,3⟩,⟨682049,338,3⟩,⟨775569,338,5⟩,⟨882089,338,3⟩,⟨1003311,338,11⟩,⟨285239,340,3⟩,
  ⟨162265,341,3⟩,⟨738453,339,7⟩,⟨420099,340,7⟩,⟨955975,339,3⟩,⟨271815,341,7⟩,⟨77317,343,3⟩,
  ⟨703935,340,7⟩,⟨800969,340,3⟩,⟨455655,341,7⟩,⟨1037073,340,5⟩,⟨590017,341,3⟩,⟨335847,342,5⟩,
  ⟨764703,341,5⟩,⟨435227,342,3⟩,⟨990645,341,7⟩,⟨563795,342,3⟩,⟨320973,343,11⟩,⟨365491,343,3⟩,
  ⟨208125,344,11⟩,⟨948179,342,3⟩,⟨539427,343,5⟩,⟨307295,344,3⟩,⟨175023,345,5⟩,⟨797511,343,5⟩,
  ⟨227155,345,3⟩,⟨1035217,343,3⟩,⟨589485,344,11⟩,⟨671655,344,7⟩,⟨95683,347,3⟩,⟨872375,344,3⟩,
  ⟨7767,351,5⟩,⟨566535,345,11⟩,⟨645883,345,3⟩,⟨184075,347,3⟩,⟨209857,347,3⟩,⟨957033,345,5⟩,
  ⟨545535,346,7⟩,⟨311073,347,11⟩,⟨709299,346,5⟩,⟨202235,348,3⟩,⟨461251,347,3⟩,⟨262845,348,7⟩,
  ⟨74961,350,7⟩,⟨684153,347,19⟩,⟨48781,351,3⟩,⟨445211,348,3⟩,⟨507795,348,7⟩,⟨579279,348,7⟩,
  ⟨330525,349,19⟩,⟨754419,348,7⟩,⟨215247,350,5⟩,⟨245619,350,5⟩,⟨560583,349,5⟩,⟨319889,350,3⟩,
  ⟨182541,351,5⟩,⟨416649,350,5⟩,⟨950929,349,3⟩,⟨271395,351,11⟩,⟨619839,350,5⟩,⟨353935,351,3⟩,
  ⟨404125,351,3⟩,⟨461461,351,3⟩,⟨131745,353,7⟩,⟨150495,353,7⟩,⟨687661,351,3⟩,⟨98181,354,7⟩,
  ⟨896881,351,3⟩,⟨256147,353,3⟩,⟨585209,352,3⟩,⟨167189,354,3⟩,⟨191015,354,3⟩,⟨54569,356,3⟩,
  ⟨997509,352,11⟩,⟨569949,353,5⟩,⟨651513,353,5⟩,⟨744777,353,7⟩,⟨851379,353,5⟩,⟨973213,353,3⟩,
  ⟨556281,354,13⟩,⟨158999,356,3⟩,⟨363565,355,3⟩,⟨415671,355,5⟩,⟨950637,354,5⟩,⟨271755,356,19⟩,
  ⟨38857,359,3⟩,⟨88887,358,5⟩,⟨406625,356,3⟩,⟨930075,355,11⟩,⟨265923,357,5⟩,⟨304285,357,3⟩,
  ⟨696255,356,13⟩,⟨796665,356,7⟩,⟨911649,356,7⟩,⟨521469,357,5⟩,⟨74583,360,5⟩,⟨682785,357,11⟩,
  ⟨781489,357,3⟩,⟨447255,358,7⟩,⟨1023555,357,7⟩,⟨585549,358,5⟩,⟨20943,363,7⟩,⟨383661,359,5⟩,
  ⟨878475,358,7⟩,⟨502807,359,3⟩,⟨575643,359,7⟩,⟨659211,359,5⟩,⟨754861,359,3⟩,⟨432275,360,3⟩,
  ⟨495105,360,7⟩,⟨17719,365,3⟩,⟨81205,363,3⟩,⟨186095,362,3⟩,⟨426463,361,3⟩,⟨122155,363,3⟩,
  ⟨559839,361,5⟩,⟨641547,361,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked38 : checks (Proth.num ⟨641547,361,7⟩) (Proth.num ⟨978219,336,17⟩) primes38=true := by decide +kernel

private theorem interval38 : Covers (Proth.num ⟨978219,336,17⟩) (Proth.num ⟨641547,361,7⟩) := certified _ _ _ (by decide +kernel) checked38

private def primes39 : List Proth := [
  ⟨183841,363,3⟩,⟨842757,361,11⟩,⟨965965,361,3⟩,⟨553427,362,3⟩,⟨634191,362,7⟩,⟨363097,363,3⟩,
  ⟨208169,364,3⟩,⟨477343,363,3⟩,⟨273585,364,7⟩,⟨627613,363,3⟩,⟨719811,363,5⟩,⟨825565,363,3⟩,
  ⟨473351,364,3⟩,⟨135695,366,3⟩,⟨622761,364,5⟩,⟨714333,364,5⟩,⟨819455,364,3⟩,⟨470115,365,7⟩,
  ⟨539257,365,3⟩,⟨309387,366,5⟩,⟨355079,366,3⟩,⟨815059,365,3⟩,⟨935277,365,11⟩,⟨134151,368,5⟩,
  ⟨77013,369,5⟩,⟨176789,368,3⟩,⟨811925,366,3⟩,⟨233045,368,3⟩,⟨535153,367,3⟩,⟨306945,368,7⟩,
  ⟨704973,367,7⟩,⟨809703,367,11⟩,⟨464945,368,3⟩,⟨533981,368,3⟩,⟨599,378,3⟩,⟨88083,371,7⟩,
  ⟨202377,370,5⟩,⟨929889,368,7⟩,⟨534057,369,7⟩,⟨613633,369,3⟩,⟨705235,369,3⟩,⟨810123,369,5⟩,
  ⟨116375,372,3⟩,⟨267477,371,5⟩,⟨615017,370,3⟩,⟨353395,371,3⟩,⟨812499,370,5⟩,⟨467031,371,5⟩,
  ⟨67107,374,5⟩,⟨617415,371,11⟩,⟨355035,372,7⟩,⟨204159,373,5⟩,⟨938985,371,7⟩,⟨269907,373,7⟩,
  ⟨621035,372,3⟩,⟨178595,374,3⟩,⟨821871,372,5⟩,⟨945543,372,5⟩,⟨135973,375,3⟩,⟨312935,374,3⟩,
  ⟨720163,373,3⟩,⟨828769,373,3⟩,⟨476837,374,3⟩,⟨274381,375,3⟩,⟨4935,381,11⟩,⟨727127,374,3⟩,
  ⟨418551,375,5⟩,⟨963687,374,5⟩,⟨554715,375,17⟩,⟨638755,375,3⟩,⟨367761,376,5⟩,⟨846745,375,3⟩,
  ⟨487451,376,3⟩,⟨280659,377,5⟩,⟨646565,376,3⟩,⟨744719,376,3⟩,⟨857151,376,5⟩,⟨246779,378,3⟩,
  ⟨284235,378,13⟩,⟨163773,379,7⟩,⟨754839,377,5⟩,⟨434915,378,3⟩,⟨501137,378,3⟩,⟨288663,379,7⟩,
  ⟨665457,378,5⟩,⟨767121,378,11⟩,⟨110529,381,5⟩,⟨254819,380,3⟩,⟨587407,379,3⟩,⟨169339,381,3⟩,
  ⟨390489,380,13⟩,⟨900535,379,3⟩,⟨1038351,379,5⟩,⟨598641,380,5⟩,⟨690531,380,5⟩,⟨199131,382,11⟩,
  ⟨229691,382,3⟩,⟨529825,381,3⟩,⟨152845,383,3⟩,⟨705439,381,3⟩,⟨406991,382,3⟩,⟨469637,382,3⟩,
  ⟨135441,384,5⟩,⟨625367,382,3⟩,⟨721689,382,5⟩,⟨208251,384,5⟩,⟨961551,382,7⟩,⟨277475,384,3⟩,
  ⟨320369,384,3⟩,⟨739791,383,5⟩,⟨427089,384,17⟩,⟨123231,386,13⟩,⟨284535,385,19⟩,⟨328657,385,3⟩,
  ⟨759059,384,3⟩,⟨876651,384,5⟩,⟨126567,387,5⟩,⟨36537,389,7⟩,⟨337689,386,5⟩,⟨780073,385,3⟩,
  ⟨901177,385,3⟩,⟨130101,388,5⟩,⟨601287,386,5⟩,⟨347461,387,3⟩,⟨100353,389,5⟩,⟨463845,387,23⟩,
  ⟨267921,388,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked39 : checks (Proth.num ⟨267921,388,5⟩) (Proth.num ⟨641547,361,7⟩) primes39=true := by decide +kernel

private theorem interval39 : Covers (Proth.num ⟨641547,361,7⟩) (Proth.num ⟨267921,388,5⟩) := certified _ _ _ (by decide +kernel) checked39

private def primes40 : List Proth := [
  ⟨77417,390,3⟩,⟨716071,387,3⟩,⟨413919,388,13⟩,⟨478475,388,3⟩,⟨276613,389,3⟩,⟨319897,389,3⟩,
  ⟨739659,388,7⟩,⟨213869,390,3⟩,⟨989423,388,3⟩,⟨572167,389,3⟩,⟨82731,392,5⟩,⟨765705,389,11⟩,
  ⟨885715,389,3⟩,⟨512349,390,5⟩,⟨592775,390,3⟩,⟨685845,390,7⟩,⟨198425,392,3⟩,⟨918495,390,11⟩,
  ⟨531475,391,3⟩,⟨615327,391,5⟩,⟨712147,391,3⟩,⟨206113,393,3⟩,⟨954285,391,7⟩,⟨552395,392,3⟩,
  ⟨639675,392,23⟩,⟨740709,392,7⟩,⟨857801,392,3⟩,⟨496627,393,3⟩,⟨287469,394,5⟩,⟨666087,393,7⟩,
  ⟨385835,394,3⟩,⟨893689,393,3⟩,⟨517679,394,3⟩,⟨149861,396,3⟩,⟨694701,394,13⟩,⟨402423,395,29⟩,
  ⟨466357,395,3⟩,⟨270179,396,3⟩,⟨312983,396,3⟩,⟨362549,396,3⟩,⟨840367,395,3⟩,⟨974137,395,3⟩,
  ⟨17643,401,5⟩,⟨654575,396,3⟩,⟨379513,397,3⟩,⟨880185,396,13⟩,⟨63795,400,7⟩,⟨295919,398,3⟩,
  ⟨171585,399,7⟩,⟨398051,398,3⟩,⟨923443,397,3⟩,⟨535419,398,5⟩,⟨621149,398,3⟩,⟨720605,398,3⟩,
  ⟨418107,399,5⟩,⟨242579,400,3⟩,⟨140697,401,7⟩,⟨652927,399,3⟩,⟨757617,399,5⟩,⟨439625,400,3⟩,
  ⟨510279,400,13⟩,⟨592343,400,3⟩,⟨687801,400,5⟩,⟨99795,403,7⟩,⟨57941,404,3⟩,⟨538167,401,11⟩,
  ⟨625087,401,3⟩,⟨725883,401,5⟩,⟨421559,402,3⟩,⟨244783,403,3⟩,⟨568371,402,7⟩,⟨164985,404,7⟩,
  ⟨383307,403,5⟩,⟨890621,402,3⟩,⟨64679,406,3⟩,⟨300605,404,3⟩,⟨87335,406,3⟩,⟨812127,403,5⟩,
  ⟨14749,409,3⟩,⟨274293,405,5⟩,⟨637829,404,3⟩,⟨185181,406,7⟩,⟨860979,404,13⟩,⟨500499,405,5⟩,
  ⟨581877,405,7⟩,⟨676725,405,11⟩,⟨786973,405,3⟩,⟨457629,406,5⟩,⟨266143,407,3⟩,⟨154785,408,7⟩,
  ⟨360175,407,3⟩,⟨209529,408,11⟩,⟨487575,407,7⟩,⟨566995,407,3⟩,⟨659415,407,11⟩,⟨767443,407,3⟩,
  ⟨893191,407,3⟩,⟨1039225,407,3⟩,⟨604275,408,11⟩,⟨703533,408,5⟩,⟨409455,409,7⟩,⟨476665,409,3⟩,
  ⟨138745,411,3⟩,⟨323135,410,3⟩,⟨376281,410,13⟩,⟨876469,409,3⟩,⟨127589,412,3⟩,⟨594389,410,3⟩,
  ⟨346165,411,3⟩,⟨12603,416,5⟩,⟨234849,412,19⟩,⟨547167,411,5⟩,⟨318765,412,11⟩,⟨742963,411,3⟩,
  ⟨432905,412,3⟩,⟨1009045,411,3⟩,⟨587945,412,3⟩,⟨685355,412,3⟩,⟨199725,414,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked40 : checks (Proth.num ⟨199725,414,7⟩) (Proth.num ⟨267921,388,5⟩) primes40=true := by decide +kernel

private theorem interval40 : Covers (Proth.num ⟨267921,388,5⟩) (Proth.num ⟨199725,414,7⟩) := certified _ _ _ (by decide +kernel) checked40

private def primes41 : List Proth := [
  ⟨931293,412,5⟩,⟨135681,415,5⟩,⟨632647,413,3⟩,⟨184437,415,5⟩,⟨859915,413,3⟩,⟨1002565,413,3⟩,
  ⟨584555,414,3⟩,⟨681879,414,5⟩,⟨397585,415,3⟩,⟨927537,414,5⟩,⟨135213,417,5⟩,⟨315563,416,3⟩,
  ⟨736483,415,3⟩,⟨429699,416,7⟩,⟨15669,421,5⟩,⟨585113,416,3⟩,⟨682979,416,3⟩,⟨398613,417,5⟩,
  ⟨465313,417,3⟩,⟨8485,423,3⟩,⟨316869,418,5⟩,⟨739885,417,3⟩,⟨107979,420,11⟩,⟨252093,419,7⟩,
  ⟨147135,420,7⟩,⟨343735,419,3⟩,⟨401527,419,3⟩,⟨468835,419,3⟩,⟨273785,420,3⟩,⟨79979,422,3⟩,
  ⟨373709,420,3⟩,⟨54585,423,7⟩,⟨255135,421,13⟩,⟨596255,420,3⟩,⟨696803,420,3⟩,⟨203501,422,3⟩,
  ⟨475509,421,5⟩,⟨555577,421,3⟩,⟨649533,421,5⟩,⟨759373,421,3⟩,⟨110975,424,3⟩,⟨1037883,421,5⟩,
  ⟨37917,426,5⟩,⟨44345,426,3⟩,⟨829557,422,5⟩,⟨970275,422,7⟩,⟨567433,423,3⟩,⟨331911,424,5⟩,
  ⟨776577,423,5⟩,⟨908403,423,7⟩,⟨531419,424,3⟩,⟨77727,427,5⟩,⟨727769,424,3⟩,⟨425877,425,7⟩,
  ⟨498459,425,5⟩,⟨583339,425,3⟩,⟨682753,425,3⟩,⟨199831,427,3⟩,⟨467765,426,3⟩,⟨34211,430,3⟩,
  ⟨640877,426,3⟩,⟨187649,428,3⟩,⟨878855,426,3⟩,⟨257283,428,5⟩,⟨150663,429,5⟩,⟨705925,427,3⟩,
  ⟨413435,428,3⟩,⟨968463,427,13⟩,⟨567281,428,3⟩,⟨166181,430,3⟩,⟨779033,428,3⟩,⟨912845,428,3⟩,
  ⟨534897,429,7⟩,⟨627003,429,5⟩,⟨367535,430,3⟩,⟨430205,430,3⟩,⟨504297,430,5⟩,⟨591215,430,3⟩,
  ⟨346587,431,5⟩,⟨203211,432,5⟩,⟨952931,430,3⟩,⟨279353,432,3⟩,⟨655155,431,7⟩,⟨768367,431,3⟩,
  ⟨112547,434,3⟩,⟨527735,432,3⟩,⟨619281,432,5⟩,⟨181665,434,23⟩,⟨426309,433,5⟩,⟨1000545,432,11⟩,
  ⟨586765,433,3⟩,⟨343991,434,3⟩,⟨807543,433,5⟩,⟨118491,436,5⟩,⟨555557,434,3⟩,⟨326025,435,13⟩,
  ⟨765681,434,11⟩,⟨899055,434,19⟩,⟨32985,439,7⟩,⟨619725,435,7⟩,⟨727923,435,37⟩,⟨855045,435,7⟩,
  ⟨1004373,435,7⟩,⟨294933,437,5⟩,⟨692853,436,5⟩,⟨407053,437,3⟩,⟨478227,437,11⟩,⟨140473,439,3⟩,
  ⟨330159,438,5⟩,⟨776137,437,3⟩,⟨114023,440,3⟩,⟨267973,439,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked41 : checks (Proth.num ⟨267973,439,3⟩) (Proth.num ⟨199725,414,7⟩) primes41=true := by decide +kernel

private theorem interval41 : Covers (Proth.num ⟨199725,414,7⟩) (Proth.num ⟨267973,439,3⟩) := certified _ _ _ (by decide +kernel) checked41

private def primes42 : List Proth := [
  ⟨629787,438,5⟩,⟨740129,438,3⟩,⟨217479,440,11⟩,⟨1022805,438,11⟩,⟨75137,442,3⟩,⟨176737,441,3⟩,
  ⟨207859,441,3⟩,⟨977631,439,5⟩,⟨574935,440,7⟩,⟨676259,440,3⟩,⟨795365,440,3⟩,⟨467797,441,3⟩,
  ⟨550233,441,5⟩,⟨80949,444,7⟩,⟨762133,441,3⟩,⟨896929,441,3⟩,⟨263877,443,5⟩,⟨310581,443,5⟩,
  ⟨357,453,19⟩,⟨1681,451,3⟩,⟨126589,445,3⟩,⟨298071,444,5⟩,⟨175483,445,3⟩,⟨826605,443,11⟩,
  ⟨973483,443,3⟩,⟨573195,444,17⟩,⟨337645,445,3⟩,⟨397783,445,3⟩,⟨234297,446,5⟩,⟨137995,447,3⟩,
  ⟨650505,445,13⟩,⟨766605,445,13⟩,⟨903219,445,5⟩,⟨33249,450,5⟩,⟨626931,446,7⟩,⟨369525,447,7⟩,
  ⟨435625,447,3⟩,⟨256733,448,3⟩,⟨605313,447,7⟩,⟨356909,448,3⟩,⟨841531,447,3⟩,⟨496101,448,5⟩,
  ⟨584613,448,5⟩,⟨689523,448,5⟩,⟨203331,450,7⟩,⟨479689,449,3⟩,⟨141397,451,3⟩,⟨667255,449,3⟩,
  ⟨393485,450,3⟩,⟨464325,450,7⟩,⟨547751,450,3⟩,⟨646337,450,3⟩,⟨762939,450,5⟩,⟨900471,450,23⟩,
  ⟨531465,451,7⟩,⟨627417,451,5⟩,⟨740497,451,3⟩,⟨874173,451,11⟩,⟨129027,454,5⟩,⟨609203,452,3⟩,
  ⟨359673,453,5⟩,⟨424765,453,3⟩,⟨1003395,452,11⟩,⟨592279,453,3⟩,⟨174933,455,13⟩,⟨103335,456,7⟩,
  ⟨488375,454,3⟩,⟨288457,455,3⟩,⟨170469,456,19⟩,⟨402927,455,5⟩,⟨476233,455,3⟩,⟨562737,455,5⟩,
  ⟨332493,456,5⟩,⟨785971,455,3⟩,⟨929157,455,5⟩,⟨548981,456,3⟩,⟨324513,457,5⟩,⟨767535,456,7⟩,
  ⟨907713,456,5⟩,⟨268331,458,3⟩,⟨634683,457,5⟩,⟨375207,458,5⟩,⟨55477,461,3⟩,⟨131225,460,3⟩,
  ⟨621209,458,3⟩,⟨22963,463,3⟩,⟨434665,459,3⟩,⟨257105,460,3⟩,⟨304151,460,3⟩,⟨359843,460,3⟩,
  ⟨851845,459,3⟩,⟨1008331,459,3⟩,⟨596789,460,3⟩,⟨706709,460,3⟩,⟨836619,460,11⟩,⟨495367,461,3⟩,
  ⟨586567,461,3⟩,⟨694813,461,3⟩,⟨823089,461,5⟩,⟨121845,464,13⟩,⟨2255,470,3⟩,⟨683855,462,3⟩,
  ⟨810051,462,13⟩,⟨959889,462,5⟩,⟨568725,463,7⟩,⟨336873,464,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked42 : checks (Proth.num ⟨336873,464,5⟩) (Proth.num ⟨267973,439,3⟩) primes42=true := by decide +kernel

private theorem interval42 : Covers (Proth.num ⟨267973,439,3⟩) (Proth.num ⟨336873,464,5⟩) := certified _ _ _ (by decide +kernel) checked42

private def primes43 : List Proth := [
  ⟨798541,463,3⟩,⟨473189,464,3⟩,⟨140211,466,7⟩,⟨332487,465,7⟩,⟨98563,467,3⟩,⟨934949,464,3⟩,
  ⟨138573,467,11⟩,⟨657433,465,3⟩,⟨779583,465,5⟩,⟨115571,468,3⟩,⟨273927,467,5⟩,⟨324961,467,3⟩,
  ⟨192633,468,5⟩,⟨457075,467,3⟩,⟨33891,471,5⟩,⟨321741,468,5⟩,⟨381851,468,3⟩,⟨906291,467,5⟩,
  ⟨268857,469,7⟩,⟨637599,468,17⟩,⟨756953,468,3⟩,⟨56141,472,3⟩,⟨532647,469,7⟩,⟨158073,471,7⟩,
  ⟨750907,469,3⟩,⟨891523,469,3⟩,⟨264717,471,5⟩,⟨628989,470,5⟩,⟨747195,470,11⟩,⟨443823,471,7⟩,
  ⟨527223,471,11⟩,⟨313215,472,13⟩,⟨372249,472,7⟩,⟨110597,474,3⟩,⟨262845,473,7⟩,⟨624851,472,3⟩,
  ⟨742839,472,11⟩,⟨883059,472,17⟩,⟨524815,473,3⟩,⟨312057,474,5⟩,⟨92751,476,5⟩,⟨882327,473,7⟩,
  ⟨262263,475,7⟩,⟨623399,474,3⟩,⟨185363,476,3⟩,⟨220505,476,3⟩,⟨262193,476,3⟩,⟨77979,478,5⟩,
  ⟨742311,475,5⟩,⟨55195,479,3⟩,⟨131279,478,3⟩,⟨312547,477,3⟩,⟨46485,480,11⟩,⟨885263,476,3⟩,
  ⟨263399,478,3⟩,⟨627159,477,5⟩,⟨373289,478,3⟩,⟨111125,480,3⟩,⟨264633,479,7⟩,⟨630107,478,3⟩,
  ⟨93765,481,13⟩,⟨13959,484,7⟩,⟨532017,479,5⟩,⟨633921,479,5⟩,⟨755223,479,11⟩,⟨899587,479,3⟩,
  ⟨535805,480,3⟩,⟨638549,480,3⟩,⟨760575,480,13⟩,⟨453177,481,7⟩,⟨135021,483,5⟩,⟨321951,482,17⟩,
  ⟨767479,481,3⟩,⟨915069,481,5⟩,⟨545429,482,3⟩,⟨162599,484,3⟩,⟨387841,483,3⟩,⟨924899,482,3⟩,
  ⟨137835,485,7⟩,⟨328829,484,3⟩,⟨784363,483,3⟩,⟨467903,484,3⟩,⟨558233,484,3⟩,⟨666203,484,3⟩,
  ⟨397545,485,11⟩,⟨948903,484,5⟩,⟨141547,487,3⟩,⟨675783,485,5⟩,⟨806505,485,17⟩,⟨962829,485,5⟩,
  ⟨574641,486,11⟩,⟨171563,488,3⟩,⟨409725,487,7⟩,⟨244569,488,23⟩,⟨145963,489,3⟩,⟨21791,492,3⟩,
  ⟨416339,488,3⟩,⟨994681,487,3⟩,⟨593895,488,19⟩,⟨709475,488,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked43 : checks (Proth.num ⟨709475,488,3⟩) (Proth.num ⟨336873,464,5⟩) primes43=true := by decide +kernel

private theorem interval43 : Covers (Proth.num ⟨336873,464,5⟩) (Proth.num ⟨709475,488,3⟩) := certified _ _ _ (by decide +kernel) checked43

private def primes44 : List Proth := [
  ⟨847649,488,3⟩,⟨1012865,488,3⟩,⟨604819,489,3⟩,⟨722923,489,3⟩,⟨864163,489,3⟩,⟨1032879,489,5⟩,
  ⟨617315,490,3⟩,⟨737519,490,3⟩,⟨440853,491,13⟩,⟨263559,492,7⟩,⟨315245,492,3⟩,⟨377063,492,3⟩,
  ⟨112697,494,3⟩,⟨539105,492,3⟩,⟨645041,492,3⟩,⟨385413,493,5⟩,⟨921971,492,3⟩,⟨551547,493,7⟩,
  ⟨659697,493,7⟩,⟨98631,496,5⟩,⟨944365,493,3⟩,⟨282457,495,3⟩,⟨42267,498,5⟩,⟨404587,495,3⟩,
  ⟨121089,497,5⟩,⟨289709,496,3⟩,⟨86727,498,5⟩,⟨25961,500,3⟩,⟨497459,496,3⟩,⟨595743,496,5⟩,
  ⟨356745,497,7⟩,⟨26713,501,3⟩,⟨512029,497,3⟩,⟨306707,498,3⟩,⟨735039,497,5⟩,⟨440145,498,7⟩,
  ⟨263557,499,3⟩,⟨157971,500,5⟩,⟨189345,500,7⟩,⟨226983,500,5⟩,⟨544131,499,5⟩,⟨652317,499,5⟩,
  ⟨97769,502,3⟩,⟨468945,500,13⟩,⟨562109,500,3⟩,⟨674313,500,5⟩,⟨202167,502,5⟩,⟨970023,500,5⟩,
  ⟨581817,501,11⟩,⟨697993,501,3⟩,⟨418721,502,3⟩,⟨502389,502,5⟩,⟨150683,504,3⟩,⟨722925,502,11⟩,
  ⟨27117,507,5⟩,⟨1041555,502,7⟩,⟨156253,505,3⟩,⟨750493,503,3⟩,⟨900723,503,7⟩,⟨135191,506,3⟩,
  ⟨324753,505,5⟩,⟨389955,505,11⟩,⟨936693,504,5⟩,⟨562507,505,3⟩,⟨337895,506,3⟩,⟨811503,505,5⟩,
  ⟨487431,506,13⟩,⟨292615,507,3⟩,⟨10985,512,3⟩,⟨422455,507,3⟩,⟨1015371,506,17⟩,⟨610113,507,11⟩,
  ⟨733105,507,3⟩,⟨440675,508,3⟩,⟨529785,508,7⟩,⟨636951,508,5⟩,⟨382965,509,7⟩,⟨921119,508,3⟩,
  ⟨138441,511,5⟩,⟨332709,510,5⟩,⟨400175,510,3⟩,⟨481385,510,3⟩,⟨289425,511,7⟩,⟨348307,511,3⟩,
  ⟨209573,512,3⟩,⟨252161,512,3⟩,⟨303411,512,5⟩,⟨91311,514,7⟩,⟨13737,517,7⟩,⟨529023,512,5⟩,
  ⟨318435,513,41⟩,⟨766923,512,5⟩,⟨923475,512,17⟩,⟨555835,513,3⟩,⟨669129,513,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked44 : checks (Proth.num ⟨669129,513,5⟩) (Proth.num ⟨709475,488,3⟩) primes44=true := by decide +kernel

private theorem interval44 : Covers (Proth.num ⟨709475,488,3⟩) (Proth.num ⟨669129,513,5⟩) := certified _ _ _ (by decide +kernel) checked44

private def primes45 : List Proth := [
  ⟨805963,513,3⟩,⟨970695,513,13⟩,⟨583779,514,5⟩,⟨703179,514,5⟩,⟨846785,514,3⟩,⟨63767,518,3⟩,
  ⟨19181,520,3⟩,⟨369875,516,3⟩,⟨111441,518,13⟩,⟨268537,517,3⟩,⟨80935,519,3⟩,⟨780635,516,3⟩,
  ⟨470523,517,5⟩,⟨283559,518,3⟩,⟨170953,519,3⟩,⟨824767,517,3⟩,⟨994695,517,11⟩,⟨599831,518,3⟩,
  ⟨723707,518,3⟩,⟨436473,519,7⟩,⟨526461,519,5⟩,⟨39703,523,3⟩,⟨191637,521,7⟩,⟨925047,519,5⟩,
  ⟨139547,522,3⟩,⟨336919,521,3⟩,⟨812889,520,13⟩,⟨490653,521,5⟩,⟨74019,524,19⟩,⟨44695,525,3⟩,
  ⟨863613,521,5⟩,⟨1042945,521,3⟩,⟨314881,523,3⟩,⟨190181,524,3⟩,⟨918531,522,11⟩,⟨138613,525,3⟩,
  ⟨335003,524,3⟩,⟨809301,523,5⟩,⟨977683,523,3⟩,⟨590279,524,3⟩,⟨44543,528,3⟩,⟨215319,526,5⟩,
  ⟨520533,525,5⟩,⟨78635,528,3⟩,⟨190167,527,5⟩,⟨919737,525,11⟩,⟨277947,527,5⟩,⟨336087,527,5⟩,
  ⟨101623,529,3⟩,⟨983195,526,3⟩,⟨297243,528,5⟩,⟨719247,527,5⟩,⟨217563,529,5⟩,⟨526353,528,5⟩,
  ⟨318513,529,5⟩,⟨385477,529,3⟩,⟨933123,528,5⟩,⟨564547,529,3⟩,⟨170857,531,3⟩,⟨103421,532,3⟩,
  ⟨1001617,529,3⟩,⟨606249,530,5⟩,⟨734207,530,3⟩,⟨444537,531,5⟩,⟨269033,532,3⟩,⟨81477,534,5⟩,
  ⟨394769,532,3⟩,⟨956415,531,17⟩,⟨144807,534,5⟩,⟨701943,532,5⟩,⟨53151,536,5⟩,⟨515287,533,3⟩,
  ⟨312095,534,3⟩,⟨756669,533,5⟩,⟨917175,533,13⟩,⟨555795,534,7⟩,⟨673965,534,11⟩,⟨408621,535,5⟩,
  ⟨991025,534,3⟩,⟨600585,535,17⟩,⟨182037,537,7⟩,⟨220815,537,23⟩,⟨535701,536,5⟩,⟨649821,536,5⟩,
  ⟨394245,537,13⟩,⟨478275,537,11⟩,⟨72521,540,3⟩,⟨703833,537,5⟩,⟨26685,542,13⟩,⟨64777,541,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked45 : checks (Proth.num ⟨64777,541,3⟩) (Proth.num ⟨669129,513,5⟩) primes45=true := by decide +kernel

private theorem interval45 : Covers (Proth.num ⟨669129,513,5⟩) (Proth.num ⟨64777,541,3⟩) := certified _ _ _ (by decide +kernel) checked45

private def primes46 : List Proth := [
  ⟨628851,538,11⟩,⟨763517,538,3⟩,⟨231669,540,11⟩,⟨562255,539,3⟩,⟨682885,539,3⟩,⟨829393,539,3⟩,
  ⟨1007293,539,3⟩,⟨305847,541,7⟩,⟨2903,548,3⟩,⟨56429,544,3⟩,⟨274107,542,5⟩,⟨666109,541,3⟩,
  ⟨202341,543,5⟩,⟨983539,541,3⟩,⟨597401,542,3⟩,⟨363115,543,3⟩,⟨882549,542,5⟩,⟨268229,544,3⟩,
  ⟨651607,543,3⟩,⟨198097,545,3⟩,⟨120455,546,3⟩,⟨73221,547,5⟩,⟨356115,545,7⟩,⟨216557,546,3⟩,
  ⟨526773,545,5⟩,⟨320475,546,7⟩,⟨389831,546,3⟩,⟨948567,545,7⟩,⟨144225,548,7⟩,⟨351057,547,5⟩,
  ⟨854495,546,3⟩,⟨1039871,546,3⟩,⟨632731,547,3⟩,⟨770181,547,5⟩,⟨937597,547,3⟩,⟨142571,550,3⟩,
  ⟨694559,548,3⟩,⟨211407,550,5⟩,⟨1029885,548,11⟩,⟨156795,551,7⟩,⟨381987,550,5⟩,⟨930339,549,5⟩,
  ⟨141675,552,7⟩,⟨172661,552,3⟩,⟨841715,550,3⟩,⟨256383,552,5⟩,⟨312323,552,3⟩,⟨95187,554,5⟩,
  ⟨928281,551,5⟩,⟨565685,552,3⟩,⟨172469,554,3⟩,⟨841329,552,7⟩,⟨1025991,552,5⟩,⟨625557,553,11⟩,
  ⟨190765,555,3⟩,⟨58147,557,3⟩,⟨283687,555,3⟩,⟨692331,554,11⟩,⟨844671,554,7⟩,⟨515197,555,3⟩,
  ⟨628173,555,17⟩,⟨766663,555,3⟩,⟨233877,557,11⟩,⟨570945,556,7⟩,⟨697031,556,3⟩,⟨850935,556,7⟩,
  ⟨1038869,556,3⟩,⟨634243,557,3⟩,⟨48393,561,5⟩,⟨945739,557,3⟩,⟨577577,558,3⟩,⟨705221,558,3⟩,
  ⟨215421,560,5⟩,⟨525973,559,3⟩,⟨642571,559,3⟩,⟨785385,559,11⟩,⟨479801,560,3⟩,⟨586215,560,11⟩,
  ⟨716681,560,3⟩,⟨876143,560,3⟩,⟨535179,561,5⟩,⟨653577,561,7⟩,⟨399507,562,5⟩,⟨244297,563,3⟩,
  ⟨597279,562,5⟩,⟨182673,564,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked46 : checks (Proth.num ⟨182673,564,5⟩) (Proth.num ⟨64777,541,3⟩) primes46=true := by decide +kernel

private theorem interval46 : Covers (Proth.num ⟨64777,541,3⟩) (Proth.num ⟨182673,564,5⟩) := certified _ _ _ (by decide +kernel) checked46

private def primes47 : List Proth := [
  ⟨893669,562,3⟩,⟨546465,563,13⟩,⟨83595,566,11⟩,⟨818275,563,3⟩,⟨500681,564,3⟩,⟨612585,564,7⟩,
  ⟨749909,564,3⟩,⟨917895,564,7⟩,⟨280905,566,7⟩,⟨687723,565,5⟩,⟨842163,565,5⟩,⟨515565,566,11⟩,
  ⟨315561,567,5⟩,⟨772931,566,3⟩,⟨473311,567,3⟩,⟨289835,568,3⟩,⟨177537,569,13⟩,⟨870165,567,7⟩,
  ⟨533021,568,3⟩,⟨326637,569,13⟩,⟨800615,568,3⟩,⟨981101,568,3⟩,⟨300587,570,3⟩,⟨368499,570,5⟩,
  ⟨225883,571,3⟩,⟨69193,573,3⟩,⟨678777,570,5⟩,⟨832445,570,3⟩,⟨31897,575,3⟩,⟨625821,571,5⟩,
  ⟨47967,575,5⟩,⟨14707,577,3⟩,⟨288555,573,7⟩,⟨707961,572,5⟩,⟨867905,572,3⟩,⟨532443,573,5⟩,
  ⟨163275,575,11⟩,⟨801493,573,3⟩,⟨983595,573,11⟩,⟨603707,574,3⟩,⟨741177,574,5⟩,⟨28441,579,3⟩,
  ⟨279279,576,17⟩,⟨85757,578,3⟩,⟨842641,575,3⟩,⟨258765,577,7⟩,⟨635531,576,3⟩,⟨390259,577,3⟩,
  ⟨239751,578,13⟩,⟨147033,579,11⟩,⟨722583,577,5⟩,⟨222025,579,3⟩,⟨545811,578,11⟩,⟨335451,579,5⟩,
  ⟨412437,579,5⟩,⟨126763,581,3⟩,⟨623217,579,5⟩,⟨382931,580,3⟩,⟨941833,579,3⟩,⟨579015,580,7⟩,
  ⟨712281,580,5⟩,⟨437823,581,5⟩,⟨538629,581,5⟩,⟨331331,582,3⟩,⟨203881,583,3⟩,⟨501809,582,3⟩,
  ⟨617565,582,19⟩,⟨760239,582,5⟩,⟨935907,582,5⟩,⟨287795,584,3⟩,⟨708621,583,5⟩,⟨109011,586,11⟩,
  ⟨134241,586,11⟩,⟨20649,589,5⟩,⟨406975,585,3⟩,⟨501187,585,3⟩,⟨77159,588,3⟩,⟨760555,585,3⟩,
  ⟨468419,586,3⟩,⟨72123,589,5⟩,⟨177753,588,5⟩,⟨876015,586,11⟩,⟨539497,587,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked47 : checks (Proth.num ⟨539497,587,3⟩) (Proth.num ⟨182673,564,5⟩) primes47=true := by decide +kernel

private theorem interval47 : Covers (Proth.num ⟨182673,564,5⟩) (Proth.num ⟨539497,587,3⟩) := certified _ _ _ (by decide +kernel) checked47

private def primes48 : List Proth := [
  ⟨332435,588,3⟩,⟨409691,588,3⟩,⟨505103,588,3⟩,⟨155669,590,3⟩,⟨384003,589,5⟩,⟨946941,588,5⟩,
  ⟨583405,589,3⟩,⟨719587,589,3⟩,⟨221937,591,5⟩,⟨136839,592,7⟩,⟨675327,590,5⟩,⟨833361,590,7⟩,
  ⟨1028297,590,3⟩,⟨317151,592,5⟩,⟨195715,593,3⟩,⟨483189,592,13⟩,⟨298215,593,13⟩,⟨736365,592,13⟩,
  ⟨454587,593,11⟩,⟨280319,594,3⟩,⟨346271,594,3⟩,⟨427727,594,3⟩,⟨528315,594,13⟩,⟨326283,595,11⟩,
  ⟨806127,594,5⟩,⟨249029,596,3⟩,⟨76931,598,3⟩,⟨190093,597,3⟩,⟨469871,596,3⟩,⟨290323,597,3⟩,
  ⟨358933,597,3⟩,⟨443763,597,5⟩,⟨548109,597,5⟩,⟨84741,600,5⟩,⟨837067,597,3⟩,⟨1034923,597,3⟩,
  ⟨639629,598,3⟩,⟨791265,598,11⟩,⟨489343,599,3⟩,⟨604657,599,3⟩,⟨93501,602,7⟩,⟨231433,601,3⟩,
  ⟨572793,600,5⟩,⟨708719,600,3⟩,⟨54819,604,11⟩,⟨271211,602,3⟩,⟨671715,601,13⟩,⟨831793,601,3⟩,
  ⟨1029919,601,3⟩,⟨637379,602,3⟩,⟨789555,602,7⟩,⟨977991,602,29⟩,⟨605625,603,7⟩,⟨93785,606,3⟩,
  ⟨232365,605,11⟩,⟨575861,604,3⟩,⟨713591,604,3⟩,⟨884435,604,3⟩,⟨547989,605,5⟩,⟨679159,605,3⟩,
  ⟨841969,605,3⟩,⟨1043907,605,7⟩,⟨647079,606,5⟩,⟨401185,607,3⟩,⟨248771,608,3⟩,⟨616993,607,3⟩,
  ⟨765435,607,13⟩,⟨948643,607,3⟩,⟨587879,608,3⟩,⟨729381,608,5⟩,⟨226251,610,7⟩,⟨561267,609,31⟩,
  ⟨10887,615,5⟩,⟨432357,610,5⟩,⟨134181,612,5⟩,⟨333193,611,3⟩,⟨827495,610,3⟩,⟨1027301,610,3⟩,
  ⟨318803,612,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked48 : checks (Proth.num ⟨318803,612,3⟩) (Proth.num ⟨539497,587,3⟩) primes48=true := by decide +kernel

private theorem interval48 : Covers (Proth.num ⟨539497,587,3⟩) (Proth.num ⟨318803,612,3⟩) := certified _ _ _ (by decide +kernel) checked48

private def primes49 : List Proth := [
  ⟨791791,611,3⟩,⟨245815,613,3⟩,⟨610671,612,5⟩,⟨758711,612,3⟩,⟨942725,612,3⟩,⟨585307,613,3⟩,
  ⟨181855,615,3⟩,⟨904065,613,7⟩,⟨561291,614,11⟩,⟨10901,620,3⟩,⟨6777,621,7⟩,⟨269643,616,5⟩,
  ⟨335171,616,3⟩,⟨833361,615,5⟩,⟨1035981,615,5⟩,⟨644255,616,3⟩,⟨801123,616,5⟩,⟨498267,617,13⟩,
  ⟨309701,618,3⟩,⟨96341,620,3⟩,⟨958903,617,3⟩,⟨596505,618,17⟩,⟨23203,623,3⟩,⟨115537,621,3⟩,
  ⟨575185,619,3⟩,⟨358005,620,7⟩,⟨891465,619,7⟩,⟨554523,620,5⟩,⟨345223,621,3⟩,⟨214809,622,5⟩,
  ⟨66885,624,11⟩,⟨666555,621,7⟩,⟨25949,626,3⟩,⟨64663,625,3⟩,⟨80539,625,3⟩,⟨802979,622,3⟩,
  ⟨250199,624,3⟩,⟨623655,623,7⟩,⟨388761,624,5⟩,⟨484701,624,5⟩,⟨151071,626,7⟩,⟨376719,625,5⟩,
  ⟨939675,624,7⟩,⟨585879,625,5⟩,⟨365391,626,7⟩,⟨455855,626,3⟩,⟨568521,626,7⟩,⟨354741,627,5⟩,
  ⟨884339,626,3⟩,⟨17223,632,5⟩,⟨343785,628,7⟩,⟨858295,627,3⟩,⟨535685,628,3⟩,⟨668201,628,3⟩,
  ⟨52151,632,3⟩,⟨260481,630,19⟩,⟨324575,630,3⟩,⟨405375,630,11⟩,⟨31647,634,5⟩,⟨631887,630,5⟩,
  ⟨789339,630,5⟩,⟨492807,631,5⟩,⟨307851,632,5⟩,⟨384515,632,3⟩,⟨960501,631,5⟩,⟨300129,633,5⟩,
  ⟨375103,633,3⟩,⟨468903,633,5⟩,⟨293121,634,7⟩,⟨732985,633,3⟩,⟨229143,635,7⟩,⟨35819,638,3⟩,
  ⟨716957,634,3⟩,⟨448407,635,5⟩,⟨140239,637,3⟩,⟨701347,635,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked49 : checks (Proth.num ⟨701347,635,3⟩) (Proth.num ⟨318803,612,3⟩) primes49=true := by decide +kernel

private theorem interval49 : Covers (Proth.num ⟨318803,612,3⟩) (Proth.num ⟨701347,635,3⟩) := certified _ _ _ (by decide +kernel) checked49

private def primes50 : List Proth := [
  ⟨877543,635,3⟩,⟨137271,638,11⟩,⟨687321,636,5⟩,⟨859985,636,3⟩,⟨538273,637,3⟩,⟨84249,640,7⟩,
  ⟨843819,637,5⟩,⟨528215,638,3⟩,⟨661509,638,5⟩,⟨12939,644,13⟩,⟨16205,644,3⟩,⟨324611,640,3⟩,
  ⟨813171,639,5⟩,⟨509271,640,5⟩,⟨638075,640,3⟩,⟨399817,641,3⟩,⟨501033,641,5⟩,⟨156955,643,3⟩,
  ⟨393051,642,7⟩,⟨984897,641,7⟩,⟨617355,642,11⟩,⟨387093,643,13⟩,⟨970745,642,3⟩,⟨608607,643,5⟩,
  ⟨381675,644,13⟩,⟨239343,645,5⟩,⟨599625,644,7⟩,⟨751751,644,3⟩,⟨471549,645,5⟩,⟨591609,645,5⟩,
  ⟨742399,645,3⟩,⟨465549,646,5⟩,⟨584327,646,3⟩,⟨366793,647,3⟩,⟨230265,648,11⟩,⟨578263,647,3⟩,
  ⟨45381,651,5⟩,⟨455979,648,7⟩,⟨572325,648,17⟩,⟨11229,654,5⟩,⟨451273,649,3⟩,⟨70863,652,5⟩,
  ⟨355947,650,5⟩,⟨447245,650,3⟩,⟨140469,652,17⟩,⟨176591,652,3⟩,⟨221991,652,5⟩,⟨69725,654,3⟩,
  ⟨685,661,3⟩,⟨440931,652,5⟩,⟨554505,652,13⟩,⟨697253,652,3⟩,⟨877059,652,7⟩,⟨34465,657,3⟩,
  ⟨86735,656,3⟩,⟨873097,653,3⟩,⟨549089,654,3⟩,⟨86367,657,7⟩,⟨434773,655,3⟩,⟨547191,655,5⟩,
  ⟨344451,656,5⟩,⟨433455,656,13⟩,⟨545553,656,5⟩,⟨686745,656,11⟩,⟨216219,658,5⟩,⟨34023,661,5⟩,
  ⟨685323,657,5⟩,⟨431529,658,5⟩,⟨543389,658,3⟩,⟨342043,659,3⟩,⟨862065,658,7⟩,⟨543067,659,3⟩,
  ⟨171133,661,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked50 : checks (Proth.num ⟨171133,661,3⟩) (Proth.num ⟨701347,635,3⟩) primes50=true := by decide +kernel

private theorem interval50 : Covers (Proth.num ⟨701347,635,3⟩) (Proth.num ⟨171133,661,3⟩) := certified _ _ _ (by decide +kernel) checked50

private def primes51 : List Proth := [
  ⟨862881,659,5⟩,⟨543281,660,3⟩,⟨684545,660,3⟩,⟨431563,661,3⟩,⟨544215,661,13⟩,⟨686469,661,5⟩,
  ⟨865417,661,3⟩,⟨136455,664,7⟩,⟨688349,662,3⟩,⟨108547,665,3⟩,⟨136957,665,3⟩,⟨345491,664,3⟩,
  ⟨872023,663,3⟩,⟨34389,668,7⟩,⟨347347,665,3⟩,⟨219221,666,3⟩,⟨553539,665,5⟩,⟨698953,665,3⟩,
  ⟨882513,665,5⟩,⟨278491,667,3⟩,⟨703575,666,11⟩,⟨222191,668,3⟩,⟨140323,669,3⟩,⟨708711,667,5⟩,
  ⟨895477,667,3⟩,⟨141417,670,5⟩,⟨22339,673,3⟩,⟨903513,668,5⟩,⟨570739,669,3⟩,⟨721287,669,11⟩,
  ⟨911905,669,3⟩,⟨288265,671,3⟩,⟨364543,671,3⟩,⟨230549,672,3⟩,⟨583077,671,5⟩,⟨368591,672,3⟩,
  ⟨932521,671,3⟩,⟨147465,674,11⟩,⟨373153,673,3⟩,⟨944405,672,3⟩,⟨596745,673,17⟩,⟨377429,674,3⟩,
  ⟨238867,675,3⟩,⟨604791,674,7⟩,⟨1495,683,3⟩,⟨30277,679,3⟩,⟨38331,679,5⟩,⟨194199,677,5⟩,
  ⟨983751,675,5⟩,⟨155745,678,7⟩,⟨98665,679,3⟩,⟨1000065,676,7⟩,⟨19769,682,3⟩,⟨400917,678,5⟩,
  ⟨1016089,677,3⟩,⟨643617,678,5⟩,⟨203963,680,3⟩,⟨258489,680,23⟩,⟨655185,679,17⟩,⟨207745,681,3⟩,
  ⟨263397,681,7⟩,⟨667851,680,5⟩,⟨847205,680,3⟩,⟨268647,682,5⟩,⟨681679,681,3⟩,⟨864733,681,3⟩,
  ⟨548687,682,3⟩,⟨696465,682,17⟩,⟨441963,683,7⟩,⟨70085,686,3⟩,⟨355923,684,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked51 : checks (Proth.num ⟨355923,684,5⟩) (Proth.num ⟨171133,661,3⟩) primes51=true := by decide +kernel

private theorem interval51 : Covers (Proth.num ⟨171133,661,3⟩) (Proth.num ⟨355923,684,5⟩) := certified _ _ _ (by decide +kernel) checked51

private def primes52 : List Proth := [
  ⟨451739,684,3⟩,⟨143397,686,5⟩,⟨728075,684,3⟩,⟨462415,685,3⟩,⟨587355,685,19⟩,⟨746263,685,3⟩,
  ⟨474087,686,5⟩,⟨601905,686,11⟩,⟨764925,686,11⟩,⟨486043,687,3⟩,⟨77211,690,7⟩,⟨784921,687,3⟩,
  ⟨498779,688,3⟩,⟨633263,688,3⟩,⟨805373,688,3⟩,⟨512013,689,5⟩,⟨325509,690,5⟩,⟨827995,689,3⟩,
  ⟨32895,694,11⟩,⟨669527,690,3⟩,⟨212955,692,13⟩,⟨541975,691,3⟩,⟨689217,691,5⟩,⟨877117,691,3⟩,
  ⟨558101,692,3⟩,⟨355293,693,5⟩,⟨904641,692,5⟩,⟨287751,694,11⟩,⟨732205,693,3⟩,⟨233143,695,3⟩,
  ⟨593855,694,3⟩,⟨756521,694,3⟩,⟨60191,698,3⟩,⟨306615,696,7⟩,⟨781131,695,5⟩,⟨497699,696,3⟩,
  ⟨158487,698,5⟩,⟨807693,696,5⟩,⟨1029371,696,3⟩,⟨655927,697,3⟩,⟨209085,699,7⟩,⟨266611,699,3⟩,
  ⟨680159,698,3⟩,⟨867567,698,5⟩,⟨553303,699,3⟩,⟨705747,699,5⟩,⟨900535,699,3⟩,⟨143589,702,5⟩,
  ⟨732963,700,5⟩,⟨116917,703,3⟩,⟨596695,701,3⟩,⟨761325,701,7⟩,⟨971467,701,3⟩,⟨155003,704,3⟩,
  ⟨791285,702,3⟩,⟨252639,704,7⟩,⟨322605,704,17⟩,⟨823945,703,3⟩,⟨262849,705,3⟩,⟨671783,704,3⟩,
  ⟨858323,704,3⟩,⟨547929,705,5⟩,⟨87533,708,3⟩,⟨895089,705,5⟩,⟨285807,707,5⟩,⟨365407,707,3⟩,
  ⟨467223,707,11⟩,⟨149349,709,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked52 : checks (Proth.num ⟨149349,709,5⟩) (Proth.num ⟨355923,684,5⟩) primes52=true := by decide +kernel

private theorem interval52 : Covers (Proth.num ⟨355923,684,5⟩) (Proth.num ⟨149349,709,5⟩) := certified _ _ _ (by decide +kernel) checked52

private def primes53 : List Proth := [
  ⟨764013,707,7⟩,⟨488493,708,5⟩,⟨312297,709,11⟩,⟨399039,709,5⟩,⟨510423,709,5⟩,⟨652927,709,3⟩,
  ⟨834913,709,3⟩,⟨267087,711,5⟩,⟨683505,710,7⟩,⟨874811,710,3⟩,⟨559915,711,3⟩,⟨716815,711,3⟩,
  ⟨229369,713,3⟩,⟨587135,712,3⟩,⟨375939,713,5⟩,⟨962805,712,7⟩,⟨616395,713,11⟩,⟨394907,714,3⟩,
  ⟨1011855,713,7⟩,⟨162003,716,5⟩,⟨830597,714,3⟩,⟨66531,718,7⟩,⟨682287,715,5⟩,⟨874783,715,3⟩,
  ⟨560459,716,3⟩,⟨359373,717,5⟩,⟨460887,717,11⟩,⟨295451,718,3⟩,⟨379031,718,3⟩,⟨486125,718,3⟩,
  ⟨623475,718,13⟩,⟨400005,719,7⟩,⟨1026141,718,7⟩,⟨164539,721,3⟩,⟨422375,720,3⟩,⟨33869,724,3⟩,
  ⟨695771,720,3⟩,⟨13959,726,5⟩,⟨17919,726,5⟩,⟨368147,722,3⟩,⟨59103,725,5⟩,⟨607029,722,5⟩,
  ⟨779637,722,5⟩,⟨1001087,722,3⟩,⟨643063,723,3⟩,⟨826477,723,3⟩,⟨531075,724,11⟩,⟨682503,724,5⟩,
  ⟨876945,724,29⟩,⟨563313,725,5⟩,⟨723793,725,3⟩,⟨232555,727,3⟩,⟨598119,726,5⟩,⟨768851,726,3⟩,
  ⟨989001,726,7⟩,⟨158809,729,3⟩,⟨817183,727,3⟩,⟨525401,728,3⟩,⟨338079,729,5⟩,⟨870293,728,3⟩,
  ⟨140007,731,5⟩,⟨22517,734,3⟩,⟨231901,731,3⟩,⟨298431,731,5⟩,⟨384351,731,5⟩,⟨247419,732,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked53 : checks (Proth.num ⟨247419,732,11⟩) (Proth.num ⟨149349,709,5⟩) primes53=true := by decide +kernel

private theorem interval53 : Covers (Proth.num ⟨149349,709,5⟩) (Proth.num ⟨247419,732,11⟩) := certified _ _ _ (by decide +kernel) checked53

private def primes54 : List Proth := [
  ⟨318633,732,5⟩,⟨820855,731,3⟩,⟨528459,732,7⟩,⟨340449,733,5⟩,⟨877325,732,3⟩,⟨282527,734,3⟩,
  ⟨728097,733,19⟩,⟨938557,733,3⟩,⟨302461,735,3⟩,⟨389893,735,3⟩,⟨251321,736,3⟩,⟨647955,735,13⟩,
  ⟨417795,736,11⟩,⟨134657,738,3⟩,⟨173727,738,5⟩,⟨896421,736,5⟩,⟨289055,738,3⟩,⟨186501,739,5⟩,
  ⟨962433,737,5⟩,⟨310473,739,11⟩,⟨400543,739,3⟩,⟨1034007,738,5⟩,⟨667401,739,5⟩,⟨861471,739,5⟩,
  ⟨278049,741,5⟩,⟨718331,740,3⟩,⟨927491,740,3⟩,⟨299397,742,5⟩,⟨773635,741,3⟩,⟨124935,744,7⟩,
  ⟨322851,743,5⟩,⟨834575,742,3⟩,⟨538675,743,3⟩,⟨174069,745,5⟩,⟨449939,744,3⟩,⟨581421,744,5⟩,
  ⟨751335,744,11⟩,⟨485463,745,5⟩,⟨627027,745,11⟩,⟨405519,746,5⟩,⟨262297,747,3⟩,⟨169709,748,3⟩,
  ⟨878025,746,13⟩,⟨567667,747,3⟩,⟨183657,749,7⟩,⟨475313,748,3⟩,⟨615015,748,13⟩,⟨24879,753,5⟩,
  ⟨1030833,748,5⟩,⟨333489,750,5⟩,⟨863725,749,3⟩,⟨559329,750,5⟩,⟨724631,750,3⟩,⟨938499,750,5⟩,
  ⟨607291,751,3⟩,⟨393509,752,3⟩,⟨63735,755,11⟩,⟨164997,754,5⟩,⟨427587,753,7⟩,⟨277007,754,3⟩,
  ⟨718323,753,5⟩,⟨232837,755,3⟩,⟨301803,755,7⟩,⟨391473,755,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked54 : checks (Proth.num ⟨391473,755,7⟩) (Proth.num ⟨247419,732,11⟩) primes54=true := by decide +kernel

private theorem interval54 : Covers (Proth.num ⟨247419,732,11⟩) (Proth.num ⟨391473,755,7⟩) := certified _ _ _ (by decide +kernel) checked54

private def primes55 : List Proth := [
  ⟨253889,756,3⟩,⟨658465,755,3⟩,⟨427139,756,3⟩,⟨276847,757,3⟩,⟨89761,759,3⟩,⟨116491,759,3⟩,
  ⟨604579,757,3⟩,⟨392331,758,7⟩,⟨1018549,757,3⟩,⟨330517,759,3⟩,⟨858387,758,5⟩,⟨69629,762,3⟩,
  ⟨180673,761,3⟩,⟨469385,760,3⟩,⟨609335,760,3⟩,⟨98895,763,13⟩,⟨64179,764,11⟩,⟨667023,761,5⟩,
  ⟨866937,761,11⟩,⟨563217,762,5⟩,⟨732269,762,3⟩,⟨475975,763,3⟩,⟨618075,763,7⟩,⟨803121,763,5⟩,
  ⟨1044273,763,11⟩,⟨678843,764,5⟩,⟨220781,766,3⟩,⟨286749,766,5⟩,⟨11661,771,5⟩,⟨60663,769,5⟩,
  ⟨631539,766,5⟩,⟨205505,768,3⟩,⟨534745,767,3⟩,⟨174037,769,3⟩,⟨905821,767,3⟩,⟨294823,769,3⟩,
  ⟨767613,768,5⟩,⟨499675,769,3⟩,⟨81353,772,3⟩,⟨423935,770,3⟩,⟨552069,770,5⟩,⟨719027,770,3⟩,
  ⟨936987,770,5⟩,⟨38151,775,5⟩,⟨795205,771,3⟩,⟨1036431,771,5⟩,⟨42215,776,3⟩,⟨220185,774,13⟩,
  ⟨574095,773,7⟩,⟨374357,774,3⟩,⟨976369,773,3⟩,⟨19897,779,3⟩,⟨830645,774,3⟩,⟨270863,776,3⟩,
  ⟨706243,775,3⟩,⟨921595,775,3⟩,⟨601389,776,7⟩,⟨785141,776,3⟩,⟨256131,778,7⟩,⟨334265,778,3⟩,
  ⟨872473,777,3⟩,⟨284667,779,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked55 : checks (Proth.num ⟨284667,779,5⟩) (Proth.num ⟨391473,755,7⟩) primes55=true := by decide +kernel

private theorem interval55 : Covers (Proth.num ⟨391473,755,7⟩) (Proth.num ⟨284667,779,5⟩) := certified _ _ _ (by decide +kernel) checked55

private def primes56 : List Proth := [
  ⟨743135,778,3⟩,⟨485383,779,3⟩,⟨316833,780,5⟩,⟨206889,781,5⟩,⟨270327,781,7⟩,⟨353277,781,7⟩,
  ⟨923523,780,5⟩,⟨301737,782,5⟩,⟨1541,790,3⟩,⟨1031257,781,3⟩,⟨674115,782,11⟩,⟨220305,784,7⟩,
  ⟨575953,783,3⟩,⟨753243,783,7⟩,⟨984655,783,3⟩,⟨643971,784,5⟩,⟨105295,787,3⟩,⟨550737,785,7⟩,
  ⟨360095,786,3⟩,⟨117639,788,7⟩,⟨615729,786,5⟩,⟨805979,786,3⟩,⟨263823,788,5⟩,⟨690451,787,3⟩,
  ⟨452001,788,5⟩,⟨18495,793,7⟩,⟨387675,789,7⟩,⟨126841,791,3⟩,⟨664689,789,5⟩,⟨435339,790,5⟩,
  ⟨71299,793,3⟩,⟨186869,792,3⟩,⟨489741,791,5⟩,⟨40105,795,3⟩,⟨26295,796,7⟩,⟨137921,794,3⟩,
  ⟨90451,795,3⟩,⟨948815,792,3⟩,⟨622143,793,5⟩,⟨102029,796,3⟩,⟨267051,795,5⟩,⟨700421,794,3⟩,
  ⟨229719,796,11⟩,⟨301445,796,3⟩,⟨790581,795,5⟩,⟨129731,798,3⟩,⟨681243,796,5⟩,⟨894321,796,5⟩,
  ⟨586947,797,7⟩,⟨770985,797,7⟩,⟨1012747,797,3⟩,⟨665097,798,5⟩,⟨218459,800,3⟩,⟨573915,799,11⟩,
  ⟨753595,799,3⟩,⟨494765,800,3⟩,⟨650099,800,3⟩,⟨53421,804,5⟩,⟨280947,802,5⟩,⟨11545,807,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked56 : checks (Proth.num ⟨11545,807,3⟩) (Proth.num ⟨284667,779,5⟩) primes56=true := by decide +kernel

private theorem interval56 : Covers (Proth.num ⟨284667,779,5⟩) (Proth.num ⟨11545,807,3⟩) := certified _ _ _ (by decide +kernel) checked56

private def primes57 : List Proth := [
  ⟨971383,801,3⟩,⟨79785,805,11⟩,⟨839055,802,11⟩,⟨34425,807,7⟩,⟨181203,805,5⟩,⟨7449,810,5⟩,
  ⟨313065,805,7⟩,⟨824031,804,5⟩,⟨542307,805,7⟩,⟨713259,805,5⟩,⟨234705,807,7⟩,⟨617699,806,3⟩,
  ⟨813449,806,3⟩,⟨535143,807,11⟩,⟨352451,808,3⟩,⟨464235,808,11⟩,⟨305739,809,5⟩,⟨805821,808,5⟩,
  ⟨530959,809,3⟩,⟨699567,809,23⟩,⟨922155,809,17⟩,⟨607451,810,3⟩,⟨800795,810,3⟩,⟨131955,813,11⟩,
  ⟨347939,812,3⟩,⟨229375,813,3⟩,⟨604833,812,5⟩,⟨199469,814,3⟩,⟨525883,813,3⟩,⟨693625,813,3⟩,
  ⟨457341,814,7⟩,⟨603239,814,3⟩,⟨397791,815,5⟩,⟨32817,819,5⟩,⟨693067,815,3⟩,⟨14295,821,13⟩,
  ⟨75475,819,3⟩,⟨99693,819,7⟩,⟨65811,820,5⟩,⟨695485,817,3⟩,⟨918627,817,7⟩,⟨606789,818,5⟩,
  ⟨801789,818,5⟩,⟨66231,822,29⟩,⟨700473,819,23⟩,⟨231457,821,3⟩,⟨305887,821,3⟩,⟨808961,820,3⟩,
  ⟨133617,823,5⟩,⟨88359,824,7⟩,⟨934837,821,3⟩,⟨617861,822,3⟩,⟨12773,828,3⟩,⟨67595,826,3⟩,
  ⟨89357,826,3⟩,⟨945997,823,3⟩,⟨312759,825,5⟩,⟨827895,824,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked57 : checks (Proth.num ⟨827895,824,7⟩) (Proth.num ⟨11545,807,3⟩) primes57=true := by decide +kernel

private theorem interval57 : Covers (Proth.num ⟨11545,807,3⟩) (Proth.num ⟨827895,824,7⟩) := certified _ _ _ (by decide +kernel) checked57

private def primes58 : List Proth := [
  ⟨4281,832,5⟩,⟨362831,826,3⟩,⟨960967,825,3⟩,⟨636245,826,3⟩,⟨842807,826,3⟩,⟨139503,829,5⟩,
  ⟨739411,827,3⟩,⟨979725,827,7⟩,⟨648603,828,5⟩,⟨859103,828,3⟩,⟨568483,829,3⟩,⟨753463,829,3⟩,
  ⟨998643,829,5⟩,⟨661481,830,3⟩,⟨876681,830,11⟩,⟨290549,832,3⟩,⟨770893,831,3⟩,⟨511239,832,7⟩,
  ⟨338565,833,13⟩,⟨224601,834,7⟩,⟨74501,836,3⟩,⟨790303,833,3⟩,⟨262255,835,3⟩,⟨21747,839,5⟩,
  ⟨923997,834,5⟩,⟨19163,840,3⟩,⟨814443,835,11⟩,⟨540731,836,3⟩,⟨359029,837,3⟩,⟨238475,838,3⟩,
  ⟨633445,837,3⟩,⟨841195,837,3⟩,⟨139725,840,11⟩,⟨185649,840,7⟩,⟨986679,838,5⟩,⟨655557,839,5⟩,
  ⟨3405,847,7⟩,⟨144879,842,5⟩,⟨770783,840,3⟩,⟨1025213,840,3⟩,⟨340701,842,7⟩,⟨453225,842,17⟩,
  ⟨602865,842,7⟩,⟨400741,843,3⟩,⟨533097,843,5⟩,⟨709675,843,3⟩,⟨472283,844,3⟩,⟨78565,847,3⟩,
  ⟨104587,847,3⟩,⟨34813,849,3⟩,⟨185487,847,5⟩,⟨494129,846,3⟩,⟨164445,848,13⟩,⟨876405,846,13⟩,
  ⟨583351,847,3⟩,⟨777427,847,3⟩,⟨258879,849,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked58 : checks (Proth.num ⟨258879,849,5⟩) (Proth.num ⟨827895,824,7⟩) primes58=true := by decide +kernel

private theorem interval58 : Covers (Proth.num ⟨827895,824,7⟩) (Proth.num ⟨258879,849,5⟩) := certified _ _ _ (by decide +kernel) checked58

private def primes59 : List Proth := [
  ⟨689483,848,3⟩,⟨919091,848,3⟩,⟨612229,849,3⟩,⟨816057,849,19⟩,⟨67897,853,3⟩,⟨723801,850,7⟩,
  ⟨482373,851,17⟩,⟨80417,854,3⟩,⟨857907,851,5⟩,⟨286077,853,7⟩,⟨763515,852,11⟩,⟨509287,853,3⟩,
  ⟨678535,853,3⟩,⟨905779,853,3⟩,⟨301957,855,3⟩,⟨806351,854,3⟩,⟨16803,860,5⟩,⟨359141,856,3⟩,
  ⟨479601,856,5⟩,⟨640481,856,3⟩,⟨855633,856,5⟩,⟨285699,858,5⟩,⟨95405,860,3⟩,⟨1019677,857,3⟩,
  ⟨340687,859,3⟩,⟨28435,863,3⟩,⟨607753,859,3⟩,⟨812563,859,3⟩,⟨543315,860,11⟩,⟨726213,860,5⟩,
  ⟨971411,860,3⟩,⟨324711,862,11⟩,⟨868765,861,3⟩,⟨145259,864,3⟩,⟨777581,862,3⟩,⟨520341,863,5⟩,
  ⟨174105,865,7⟩,⟨466139,864,3⟩,⟨312015,865,7⟩,⟨417783,865,5⟩,⟨559239,865,5⟩,⟨748807,865,3⟩,
  ⟨1003009,865,3⟩,⟨335907,867,5⟩,⟨224879,868,3⟩,⟨602533,867,3⟩,⟨50467,871,3⟩,⟨33813,872,5⟩,
  ⟨725081,868,3⟩,⟨486103,869,3⟩,⟨325679,870,3⟩,⟨436785,870,7⟩,⟨585465,870,7⟩,⟨784929,870,5⟩,
  ⟨263243,872,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked59 : checks (Proth.num ⟨263243,872,3⟩) (Proth.num ⟨258879,849,5⟩) primes59=true := by decide +kernel

private theorem interval59 : Covers (Proth.num ⟨258879,849,5⟩) (Proth.num ⟨263243,872,3⟩) := certified _ _ _ (by decide +kernel) checked59

private def primes60 : List Proth := [
  ⟨706303,871,3⟩,⟨118457,874,3⟩,⟨317829,873,5⟩,⟨852989,872,3⟩,⟨571843,873,3⟩,⟨767359,873,3⟩,
  ⟨1030395,873,7⟩,⟨43221,878,11⟩,⟨928655,874,3⟩,⟨623451,875,5⟩,⟨418649,876,3⟩,⟨562179,876,7⟩,
  ⟨47193,880,5⟩,⟨507153,877,5⟩,⟨340557,878,5⟩,⟨915525,877,11⟩,⟨153833,880,3⟩,⟨826955,878,3⟩,
  ⟨555825,879,11⟩,⟨747541,879,3⟩,⟨251337,881,7⟩,⟨676089,880,7⟩,⟨227415,882,7⟩,⟨152991,883,5⟩,
  ⟨205887,883,5⟩,⟨277011,883,5⟩,⟨745581,882,17⟩,⟨125449,885,3⟩,⟨675307,883,3⟩,⟨909387,883,5⟩,
  ⟨306129,885,5⟩,⟨824603,884,3⟩,⟨277635,886,7⟩,⟨747747,885,17⟩,⟨251745,887,7⟩,⟨339103,887,3⟩,
  ⟨913719,886,5⟩,⟨615715,887,3⟩,⟨829731,887,5⟩,⟨558843,888,5⟩,⟨188387,890,3⟩,⟨253835,890,3⟩,
  ⟨10693,895,3⟩,⟨922719,889,5⟩,⟨621609,890,5⟩,⟨104839,893,3⟩,⟨564603,891,19⟩,⟨380963,892,3⟩,
  ⟨514109,892,3⟩,⟨693855,892,7⟩,⟨468379,893,3⟩,⟨630415,893,3⟩,⟨851329,893,3⟩,⟨287343,895,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked60 : checks (Proth.num ⟨287343,895,11⟩) (Proth.num ⟨263243,872,3⟩) primes60=true := by decide +kernel

private theorem interval60 : Covers (Proth.num ⟨263243,872,3⟩) (Proth.num ⟨287343,895,11⟩) := certified _ _ _ (by decide +kernel) checked60

private def primes61 : List Proth := [
  ⟨194049,896,7⟩,⟨65517,898,5⟩,⟨707863,895,3⟩,⟨478221,896,5⟩,⟨40361,900,3⟩,⟨436345,897,3⟩,
  ⟨147343,899,3⟩,⟨398405,898,3⟩,⟨269185,899,3⟩,⟨728025,898,7⟩,⟨492067,899,3⟩,⟨83141,902,3⟩,
  ⟨224913,901,5⟩,⟨304165,901,3⟩,⟨102877,903,3⟩,⟨278349,902,5⟩,⟨753049,901,3⟩,⟨1019245,901,3⟩,
  ⟨344805,903,7⟩,⟨933539,902,3⟩,⟨157983,905,5⟩,⟨855715,903,3⟩,⟨579279,904,7⟩,⟨196167,906,5⟩,
  ⟨265725,906,19⟩,⟨719727,905,11⟩,⟨974929,905,3⟩,⟨660527,906,3⟩,⟨447495,907,11⟩,⟨303219,908,19⟩,
  ⟨102755,910,3⟩,⟨69541,911,3⟩,⟨11789,914,3⟩,⟨1023135,908,11⟩,⟨693693,909,5⟩,⟨470487,910,5⟩,
  ⟨318861,911,5⟩,⟨865007,910,3⟩,⟨293441,912,3⟩,⟨795915,911,11⟩,⟨269965,913,3⟩,⟨732485,912,3⟩,
  ⟨994191,912,5⟩,⟨674695,913,3⟩,⟨915979,913,3⟩,⟨155289,916,7⟩,⟨421731,915,5⟩,⟨572473,915,3⟩,
  ⟨777741,915,5⟩,⟨528419,916,3⟩,⟨717833,916,3⟩,⟨487723,917,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked61 : checks (Proth.num ⟨487723,917,3⟩) (Proth.num ⟨287343,895,11⟩) primes61=true := by decide +kernel

private theorem interval61 : Covers (Proth.num ⟨287343,895,11⟩) (Proth.num ⟨487723,917,3⟩) := certified _ _ _ (by decide +kernel) checked61

private def primes62 : List Proth := [
  ⟨82863,920,5⟩,⟨900925,917,3⟩,⟨305617,919,3⟩,⟨207783,920,5⟩,⟨564921,919,5⟩,⟨768487,919,3⟩,
  ⟨1045393,919,3⟩,⟨710951,920,3⟩,⟨483735,921,11⟩,⟨329081,922,3⟩,⟨223855,923,3⟩,⟨609111,922,11⟩,
  ⟨829251,922,7⟩,⟨282233,924,3⟩,⟨768733,923,3⟩,⟨1046871,923,5⟩,⟨712821,924,5⟩,⟨485503,925,3⟩,
  ⟨330321,926,7⟩,⟨112515,928,7⟩,⟨153329,928,3⟩,⟨417591,927,5⟩,⟨284153,928,3⟩,⟨386969,928,3⟩,
  ⟨263803,929,3⟩,⟨359727,929,7⟩,⟨245271,930,17⟩,⟨334241,930,3⟩,⟨455469,930,5⟩,⟨155295,932,11⟩,
  ⟨847107,930,5⟩,⟨577767,931,5⟩,⟨788623,931,3⟩,⟨268437,933,7⟩,⟨366343,933,3⟩,⟨1000071,932,5⟩,
  ⟨341195,934,3⟩,⟨932007,933,7⟩,⟨318223,935,3⟩,⟨13581,940,5⟩,⟨296715,936,7⟩,⟨810813,935,11⟩,
  ⟨553769,936,3⟩,⟨756963,936,5⟩,⟨1034529,936,7⟩,⟨88343,940,3⟩,⟨965593,937,3⟩,⟨660077,938,3⟩,
  ⟨112795,941,3⟩,⟨77001,942,7⟩,⟨105221,942,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked62 : checks (Proth.num ⟨105221,942,3⟩) (Proth.num ⟨487723,917,3⟩) primes62=true := by decide +kernel

private theorem interval62 : Covers (Proth.num ⟨487723,917,3⟩) (Proth.num ⟨105221,942,3⟩) := certified _ _ _ (by decide +kernel) checked62

private def primes63 : List Proth := [
  ⟨287887,941,3⟩,⟨393879,941,5⟩,⟨538833,941,5⟩,⟨368715,942,19⟩,⟨1009149,941,5⟩,⟨345331,943,3⟩,
  ⟨472797,943,5⟩,⟨646911,943,5⟩,⟨885907,943,3⟩,⟨606459,944,13⟩,⟨25935,949,17⟩,⟨284235,946,11⟩,
  ⟨777667,945,3⟩,⟨266275,947,3⟩,⟨364963,947,3⟩,⟨1000551,946,17⟩,⟨685525,947,3⟩,⟨469811,948,3⟩,
  ⟨321763,949,3⟩,⟨220637,950,3⟩,⟨604365,949,13⟩,⟨829105,949,3⟩,⟨142073,952,3⟩,⟨389863,951,3⟩,
  ⟨267471,952,5⟩,⟨183523,953,3⟩,⟨125937,954,5⟩,⟨345735,953,7⟩,⟨474673,953,3⟩,⟨325217,954,3⟩,
  ⟨446649,954,5⟩,⟨613415,954,3⟩,⟨210599,956,3⟩,⟨289233,956,5⟩,⟨794335,955,3⟩,⟨68211,959,5⟩,
  ⟨750135,956,11⟩,⟨257795,958,3⟩,⟨707793,957,5⟩,⟨486425,958,3⟩,⟨668661,958,19⟩,⟨459687,959,5⟩,
  ⟨316133,960,3⟩,⟨434793,960,5⟩,⟨597311,960,3⟩,⟨821955,960,7⟩,⟨70689,964,7⟩,⟨778437,961,13⟩,
  ⟨267691,963,3⟩,⟨736541,962,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked63 : checks (Proth.num ⟨736541,962,3⟩) (Proth.num ⟨105221,942,3⟩) primes63=true := by decide +kernel

private theorem interval63 : Covers (Proth.num ⟨105221,942,3⟩) (Proth.num ⟨736541,962,3⟩) := certified _ _ _ (by decide +kernel) checked63

private def primes64 : List Proth := [
  ⟨1014029,962,3⟩,⟨348953,964,3⟩,⟨240193,965,3⟩,⟨661635,964,17⟩,⟨455203,965,3⟩,⟨626895,965,11⟩,
  ⟨431835,966,11⟩,⟨148703,968,3⟩,⟨819935,966,3⟩,⟨564997,967,3⟩,⟨194529,969,5⟩,⟨535365,968,7⟩,
  ⟨369069,969,5⟩,⟨1018089,968,7⟩,⟨350975,970,3⟩,⟨967569,969,5⟩,⟨667415,970,3⟩,⟨230105,972,3⟩,
  ⟨634743,971,7⟩,⟨875857,971,3⟩,⟨604373,972,3⟩,⟨417145,973,3⟩,⟨287885,974,3⟩,⟨99381,976,5⟩,
  ⟨274323,975,11⟩,⟨757551,974,7⟩,⟨130789,977,3⟩,⟨722733,975,13⟩,⟨998397,975,5⟩,⟨689721,976,5⟩,
  ⟨476445,977,7⟩,⟨658413,977,5⟩,⟨909843,977,5⟩,⟨157181,980,3⟩,⟨868545,978,7⟩,⟨600447,979,5⟩,
  ⟨25953,984,5⟩,⟨573909,980,11⟩,⟨794031,980,5⟩,⟨17145,986,7⟩,⟨758317,981,3⟩,⟨523551,982,13⟩,
  ⟨181059,984,11⟩,⟨1002387,982,5⟩,⟨693213,983,11⟩,⟨960067,983,3⟩,⟨332097,985,7⟩,⟨460009,985,3⟩,
  ⟨636747,985,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked64 : checks (Proth.num ⟨636747,985,11⟩) (Proth.num ⟨736541,962,3⟩) primes64=true := by decide +kernel

private theorem interval64 : Covers (Proth.num ⟨736541,962,3⟩) (Proth.num ⟨636747,985,11⟩) := certified _ _ _ (by decide +kernel) checked64

private def primes65 : List Proth := [
  ⟨882169,985,3⟩,⟨611037,986,5⟩,⟨846311,986,3⟩,⟨586347,987,5⟩,⟨203187,989,7⟩,⟨562859,988,3⟩,
  ⟨389919,989,5⟩,⟨270395,990,3⟩,⟨93765,992,13⟩,⟨1040457,989,7⟩,⟨721707,990,5⟩,⟨250121,992,3⟩,
  ⟨347055,992,7⟩,⟨963403,991,3⟩,⟨83545,995,3⟩,⟨115953,995,7⟩,⟨642717,993,11⟩,⟨223063,995,3⟩,
  ⟨619101,994,11⟩,⟨429511,995,3⟩,⟨37287,999,5⟩,⟨103617,998,5⟩,⟨287809,997,3⟩,⟨799973,996,3⟩,
  ⟨555807,997,13⟩,⟨386387,998,3⟩,⟨268281,999,5⟩,⟨186503,1000,3⟩,⟨1037025,998,17⟩,⟨360509,1000,3⟩,
  ⟨1002673,999,3⟩,⟨697035,1000,7⟩,⟨969021,1000,5⟩,⟨673953,1001,5⟩,⟨937195,1001,3⟩,⟨652005,1002,11⟩,
  ⟨907395,1002,7⟩,⟨631045,1003,3⟩,⟨878205,1003,11⟩,⟨611285,1004,3⟩,⟨851415,1004,7⟩,⟨37023,1009,5⟩,
  ⟨825253,1005,3⟩,⟨574337,1006,3⟩,⟨100047,1009,7⟩,⟨557613,1007,13⟩,⟨777325,1007,3⟩,⟨541631,1008,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked65 : checks (Proth.num ⟨541631,1008,3⟩) (Proth.num ⟨636747,985,11⟩) primes65=true := by decide +kernel

private theorem interval65 : Covers (Proth.num ⟨636747,985,11⟩) (Proth.num ⟨541631,1008,3⟩) := certified _ _ _ (by decide +kernel) checked65

private def primes66 : List Proth := [
  ⟨377643,1009,5⟩,⟨263331,1010,7⟩,⟨183573,1011,11⟩,⟨1024047,1009,7⟩,⟨356745,1011,11⟩,⟨124429,1013,3⟩,
  ⟨173469,1013,5⟩,⟨483651,1012,5⟩,⟨674103,1012,5⟩,⟨941039,1012,3⟩,⟨163963,1015,3⟩,⟨915913,1013,3⟩,
  ⟨639275,1014,3⟩,⟨446091,1015,5⟩,⟨622885,1015,3⟩,⟨435179,1016,3⟩,⟨151857,1018,5⟩,⟨106011,1019,5⟩,
  ⟨592683,1017,5⟩,⟨207121,1019,3⟩,⟨578991,1018,13⟩,⟨809141,1018,3⟩,⟨565605,1019,7⟩,⟨197653,1021,3⟩,
  ⟨552693,1020,5⟩,⟨773039,1020,3⟩,⟨540609,1021,5⟩,⟨756219,1021,5⟩,⟨528957,1022,5⟩,⟨370221,1023,5⟩,
  ⟨259151,1024,3⟩,⟨724983,1023,13⟩,⟨1015197,1023,5⟩,⟨88845,1027,7⟩,⟨124393,1027,3⟩,⟨696967,1025,3⟩,
  ⟨975847,1025,3⟩,⟨683585,1026,3⟩,⟨478953,1027,11⟩,⟨670945,1027,3⟩,⟨940405,1027,3⟩,⟨164751,1030,13⟩,
  ⟨115425,1031,7⟩,⟨647439,1029,5⟩,⟨907699,1029,3⟩,⟨318153,1031,13⟩,⟨446233,1031,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked66 : checks (Proth.num ⟨446233,1031,3⟩) (Proth.num ⟨541631,1008,3⟩) primes66=true := by decide +kernel

private theorem interval66 : Covers (Proth.num ⟨541631,1008,3⟩) (Proth.num ⟨446233,1031,3⟩) := certified _ _ _ (by decide +kernel) checked66

private def primes67 : List Proth := [
  ⟨625917,1031,5⟩,⟨878421,1031,5⟩,⟨308143,1033,3⟩,⟨864981,1032,5⟩,⟨606963,1033,5⟩,⟨213067,1035,3⟩,
  ⟨598305,1034,11⟩,⟨104973,1037,5⟩,⟨589525,1035,3⟩,⟨827863,1035,3⟩,⟨36311,1040,3⟩,⟨816201,1036,5⟩,
  ⟨71669,1040,3⟩,⟨805957,1037,3⟩,⟨283011,1039,5⟩,⟨397897,1039,3⟩,⟨279665,1040,3⟩,⟨393113,1040,3⟩,
  ⟨552251,1040,3⟩,⟨48551,1044,3⟩,⟨546135,1041,7⟩,⟨384041,1042,3⟩,⟨539897,1042,3⟩,⟨379617,1043,5⟩,
  ⟨133587,1045,11⟩,⟨376193,1044,3⟩,⟨132417,1046,5⟩,⟨186495,1046,11⟩,⟨525225,1045,7⟩,⟨738945,1045,7⟩,
  ⟨260257,1047,3⟩,⟨733301,1046,3⟩,⟨1032725,1046,3⟩,⟨727563,1047,19⟩,⟨1025533,1047,3⟩,⟨45165,1052,19⟩,
  ⟨254657,1050,3⟩,⟨359039,1050,3⟩,⟨506277,1050,5⟩,⟨178421,1052,3⟩,⟨1006599,1050,5⟩,⟨354995,1052,3⟩,
  ⟨1001643,1051,11⟩,⟨176361,1054,7⟩,⟨497853,1053,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked67 : checks (Proth.num ⟨497853,1053,5⟩) (Proth.num ⟨446233,1031,3⟩) primes67=true := by decide +kernel

private theorem interval67 : Covers (Proth.num ⟨446233,1031,3⟩) (Proth.num ⟨497853,1053,5⟩) := certified _ _ _ (by decide +kernel) checked67

private def primes68 : List Proth := [
  ⟨702673,1053,3⟩,⟨247837,1055,3⟩,⟨349675,1055,3⟩,⟨987599,1054,3⟩,⟨696985,1055,3⟩,⟨246087,1057,11⟩,
  ⟨43443,1060,5⟩,⟨981953,1056,3⟩,⟨86613,1060,5⟩,⟨978067,1057,3⟩,⟨691211,1058,3⟩,⟨977169,1058,5⟩,
  ⟨690345,1059,11⟩,⟨975997,1059,3⟩,⟨172481,1062,3⟩,⟨975699,1060,7⟩,⟨689865,1061,13⟩,⟨488055,1062,7⟩,
  ⟨690501,1062,11⟩,⟨976787,1062,3⟩,⟨690727,1063,3⟩,⟨488901,1064,5⟩,⟨691539,1064,7⟩,⟨244505,1066,3⟩,
  ⟨346137,1066,5⟩,⟨980473,1065,3⟩,⟨694217,1066,3⟩,⟨491655,1067,17⟩,⟨86879,1070,3⟩,⟨61563,1071,11⟩,
  ⟨697925,1068,3⟩,⟨989121,1068,5⟩,⟨350495,1070,3⟩,⟨993483,1069,5⟩,⟨352087,1071,3⟩,⟨998487,1070,5⟩,
  ⟨22125,1076,7⟩,⟨1004455,1071,3⟩,⟨712109,1072,3⟩,⟨1009085,1072,3⟩,⟨357837,1074,5⟩,⟨507851,1074,3⟩,
  ⟨720741,1074,11⟩,⟨1023117,1074,5⟩,⟨726301,1075,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked68 : checks (Proth.num ⟨726301,1075,3⟩) (Proth.num ⟨497853,1053,5⟩) primes68=true := by decide +kernel

private theorem interval68 : Covers (Proth.num ⟨497853,1053,5⟩) (Proth.num ⟨726301,1075,3⟩) := certified _ _ _ (by decide +kernel) checked68

private def primes69 : List Proth := [
  ⟨515495,1076,3⟩,⟨732033,1076,5⟩,⟨8121,1083,5⟩,⟨92265,1080,11⟩,⟨523727,1078,3⟩,⟨744009,1078,5⟩,
  ⟨528727,1079,3⟩,⟨93951,1082,7⟩,⟨267009,1081,5⟩,⟨759113,1080,3⟩,⟨539715,1081,7⟩,⟨767607,1081,7⟩,
  ⟨68103,1085,5⟩,⟨774887,1082,3⟩,⟨550501,1083,3⟩,⟨783447,1083,5⟩,⟨557423,1084,3⟩,⟨792939,1084,11⟩,
  ⟨70499,1088,3⟩,⟨401571,1086,7⟩,⟨571905,1086,11⟩,⟨814479,1086,5⟩,⟨144723,1089,5⟩,⟨824797,1087,3⟩,
  ⟨586979,1088,3⟩,⟨209139,1090,5⟩,⟨148831,1091,3⟩,⟨848073,1089,5⟩,⟨75529,1093,3⟩,⟨861611,1090,3⟩,
  ⟨614251,1091,3⟩,⟨875935,1091,3⟩,⟨624323,1092,3⟩,⟨890825,1092,3⟩,⟨635509,1093,3⟩,⟨906399,1093,5⟩,
  ⟨646301,1094,3⟩,⟨461305,1095,3⟩,⟨658335,1095,7⟩,⟨940087,1095,3⟩,⟨670949,1096,3⟩,⟨958355,1096,3⟩,
  ⟨342189,1098,5⟩,⟨122195,1100,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked69 : checks (Proth.num ⟨122195,1100,3⟩) (Proth.num ⟨726301,1075,3⟩) primes69=true := by decide +kernel

private theorem interval69 : Covers (Proth.num ⟨726301,1075,3⟩) (Proth.num ⟨122195,1100,3⟩) := certified _ _ _ (by decide +kernel) checked69

private def primes70 : List Proth := [
  ⟨349111,1099,3⟩,⟨997829,1098,3⟩,⟨89109,1102,5⟩,⟨1018861,1099,3⟩,⟨728219,1100,3⟩,⟨520437,1101,7⟩,
  ⟨743913,1101,5⟩,⟨66403,1105,3⟩,⟨379893,1103,11⟩,⟨542691,1103,5⟩,⟨97035,1106,11⟩,⟨17349,1109,5⟩,
  ⟨793931,1104,3⟩,⟨284009,1106,3⟩,⟨50829,1109,5⟩,⟨290845,1107,3⟩,⟨832709,1106,3⟩,⟨37251,1111,5⟩,
  ⟨53361,1111,5⟩,⟨611439,1108,7⟩,⟨437697,1109,11⟩,⟨627169,1109,3⟩,⟨449435,1110,3⟩,⟨322041,1111,5⟩,
  ⟨923435,1110,3⟩,⟨330201,1112,5⟩,⟨946897,1111,3⟩,⟨42405,1116,7⟩,⟨972143,1112,3⟩,⟨348291,1114,13⟩,
  ⟨999369,1113,5⟩,⟨89595,1117,19⟩,⟨128505,1117,11⟩,⟨737361,1115,5⟩,⟨264609,1117,5⟩,⟨47495,1120,3⟩,
  ⟨272625,1118,11⟩,⟨782953,1117,3⟩,⟨562191,1118,11⟩,⟨201893,1120,3⟩,⟨290039,1120,3⟩,⟨833427,1119,5⟩,
  ⟨149597,1122,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked70 : checks (Proth.num ⟨149597,1122,3⟩) (Proth.num ⟨122195,1100,3⟩) primes70=true := by decide +kernel

private theorem interval70 : Covers (Proth.num ⟨122195,1100,3⟩) (Proth.num ⟨149597,1122,3⟩) := certified _ _ _ (by decide +kernel) checked70

private def primes71 : List Proth := [
  ⟨859859,1120,3⟩,⟨308417,1122,3⟩,⟨443415,1122,11⟩,⟨39831,1126,7⟩,⟨916671,1122,11⟩,⟨658951,1123,3⟩,
  ⟨947731,1123,3⟩,⟨85177,1127,3⟩,⟨980661,1124,5⟩,⟨705625,1125,3⟩,⟨253891,1127,3⟩,⟨11421,1132,5⟩,
  ⟨263109,1128,13⟩,⟨189457,1129,3⟩,⟨545699,1128,3⟩,⟨785573,1128,3⟩,⟨565869,1129,5⟩,⟨407627,1130,3⟩,
  ⟨293623,1131,3⟩,⟨423127,1131,3⟩,⟨609813,1131,7⟩,⟨219733,1133,3⟩,⟨39599,1136,3⟩,⟨228425,1134,3⟩,
  ⟨164607,1135,5⟩,⟨474885,1134,11⟩,⟨684867,1134,5⟩,⟨494085,1135,7⟩,⟨712777,1135,3⟩,⟨514391,1136,3⟩,
  ⟨742259,1136,3⟩,⟨16731,1142,17⟩,⟨193281,1139,5⟩,⟨557939,1138,3⟩,⟨201443,1140,3⟩,⟨145383,1141,5⟩,
  ⟨838651,1139,3⟩,⟨302733,1141,5⟩,⟨874473,1140,5⟩,⟨631843,1141,3⟩,⟨913255,1141,3⟩,⟨659507,1142,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked71 : checks (Proth.num ⟨659507,1142,3⟩) (Proth.num ⟨149597,1122,3⟩) primes71=true := by decide +kernel

private theorem interval71 : Covers (Proth.num ⟨149597,1122,3⟩) (Proth.num ⟨659507,1142,3⟩) := certified _ _ _ (by decide +kernel) checked71

private def primes72 : List Proth := [
  ⟨476763,1143,11⟩,⟨689205,1143,7⟩,⟨498131,1144,3⟩,⟨720503,1144,3⟩,⟨65145,1148,11⟩,⟨94221,1148,5⟩,
  ⟨544277,1146,3⟩,⟨787569,1146,5⟩,⟨284693,1148,3⟩,⟨412151,1148,3⟩,⟨298267,1149,3⟩,⟨863835,1148,17⟩,
  ⟨312525,1150,7⟩,⟨905493,1149,5⟩,⟨327285,1151,13⟩,⟨118503,1153,5⟩,⟨686695,1151,3⟩,⟨995355,1151,7⟩,
  ⟨360447,1153,7⟩,⟨1044623,1152,3⟩,⟨378479,1154,3⟩,⟨137213,1156,3⟩,⟨198923,1156,3⟩,⟨576963,1155,7⟩,
  ⟨26129,1160,3⟩,⟨606165,1156,13⟩,⟨439873,1157,3⟩,⟨319061,1158,3⟩,⟨28947,1162,5⟩,⟨672261,1158,7⟩,
  ⟨975297,1158,5⟩,⟨354071,1160,3⟩,⟨128531,1162,3⟩,⟨373309,1161,3⟩,⟨135513,1163,11⟩,⟨787605,1161,11⟩,
  ⟨572327,1162,3⟩,⟨415597,1163,3⟩,⟨75509,1166,3⟩,⟨27449,1168,3⟩,⟨319263,1165,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked72 : checks (Proth.num ⟨319263,1165,5⟩) (Proth.num ⟨659507,1142,3⟩) primes72=true := by decide +kernel

private theorem interval72 : Covers (Proth.num ⟨659507,1142,3⟩) (Proth.num ⟨319263,1165,5⟩) := certified _ _ _ (by decide +kernel) checked72

private def primes73 : List Proth := [
  ⟨927819,1164,11⟩,⟨674485,1165,3⟩,⟨245193,1167,11⟩,⟨89167,1169,3⟩,⟨1038041,1166,3⟩,⟨754531,1167,3⟩,
  ⟨549095,1168,3⟩,⟨799319,1168,3⟩,⟨290411,1170,3⟩,⟨845845,1169,3⟩,⟨307807,1171,3⟩,⟨896585,1170,3⟩,
  ⟨652327,1171,3⟩,⟨237543,1173,5⟩,⟨172955,1174,3⟩,⟨504135,1173,7⟩,⟨367377,1174,5⟩,⟨33435,1178,13⟩,
  ⟨97483,1177,3⟩,⟨568425,1175,7⟩,⟨51771,1179,5⟩,⟨301815,1177,7⟩,⟨440383,1177,3⟩,⟨321219,1178,5⟩,
  ⟨937269,1177,5⟩,⟨341563,1179,3⟩,⟨996635,1178,3⟩,⟨727245,1179,7⟩,⟨529803,1180,5⟩,⟨193359,1182,5⟩,
  ⟨281999,1182,3⟩,⟨12873,1187,11⟩,⟨150383,1184,3⟩,⟨878997,1182,5⟩,⟨160315,1185,3⟩,⟨234337,1185,3⟩,
  ⟨342463,1185,3⟩,⟨1000973,1184,3⟩,⟨731679,1185,5⟩,⟨267517,1187,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked73 : checks (Proth.num ⟨267517,1187,3⟩) (Proth.num ⟨319263,1165,5⟩) primes73=true := by decide +kernel

private theorem interval73 : Covers (Proth.num ⟨319263,1165,5⟩) (Proth.num ⟨267517,1187,3⟩) := certified _ _ _ (by decide +kernel) checked73

private def primes74 : List Proth := [
  ⟨782487,1186,5⟩,⟨143083,1189,3⟩,⟨836361,1187,5⟩,⟨152657,1190,3⟩,⟨446749,1189,3⟩,⟨81719,1192,3⟩,
  ⟨239077,1191,3⟩,⟨699465,1190,7⟩,⟨512131,1191,3⟩,⟨23423,1196,3⟩,⟨548891,1192,3⟩,⟨803999,1192,3⟩,
  ⟨294501,1194,19⟩,⟨431517,1194,5⟩,⟨39497,1198,3⟩,⟨462403,1195,3⟩,⟨677565,1195,13⟩,⟨496791,1196,5⟩,
  ⟨727913,1196,3⟩,⟨66641,1200,3⟩,⟨195421,1199,3⟩,⟨573107,1198,3⟩,⟨837929,1198,3⟩,⟨614733,1199,11⟩,
  ⟨901723,1199,3⟩,⟨330883,1201,3⟩,⟨970965,1200,7⟩,⟨89069,1204,3⟩,⟨523229,1202,3⟩,⟨96049,1205,3⟩,
  ⟨564421,1203,3⟩,⟨414375,1204,7⟩,⟨152061,1206,11⟩,⟨893981,1204,3⟩,⟨328299,1206,5⟩,⟨482451,1206,13⟩,
  ⟨354607,1207,3⟩,⟨520893,1207,17⟩,⟨765813,1207,11⟩,⟨281455,1209,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked74 : checks (Proth.num ⟨281455,1209,3⟩) (Proth.num ⟨267517,1187,3⟩) primes74=true := by decide +kernel

private theorem interval74 : Covers (Proth.num ⟨267517,1187,3⟩) (Proth.num ⟨281455,1209,3⟩) := certified _ _ _ (by decide +kernel) checked74

private def primes75 : List Proth := [
  ⟨25843,1213,3⟩,⟨75879,1212,7⟩,⟨223237,1211,3⟩,⟨328465,1211,3⟩,⟨483553,1211,3⟩,⟨711837,1211,5⟩,
  ⟨1047793,1211,3⟩,⟨771083,1212,3⟩,⟨283767,1214,5⟩,⟨208821,1215,5⟩,⟨615309,1214,5⟩,⟨906701,1214,3⟩,
  ⟨666885,1215,7⟩,⟨491499,1216,7⟩,⟨723893,1216,3⟩,⟨532899,1217,5⟩,⟨785755,1217,3⟩,⟨289045,1219,3⟩,
  ⟨852749,1218,3⟩,⟨628581,1219,5⟩,⟨927481,1219,3⟩,⟨683795,1220,3⟩,⟨252309,1222,5⟩,⟨372359,1222,3⟩,
  ⟨549389,1222,3⟩,⟨810971,1222,3⟩,⟨598095,1223,13⟩,⟨883051,1223,3⟩,⟨652085,1224,3⟩,⟨962679,1224,13⟩,
  ⟨177517,1227,3⟩,⟨524315,1226,3⟩,⟨774039,1226,5⟩,⟨571807,1227,3⟩,⟨845451,1227,5⟩,⟨312373,1229,3⟩,
  ⟨230999,1230,3⟩,⟨682377,1229,13⟩,⟨504351,1230,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked75 : checks (Proth.num ⟨504351,1230,7⟩) (Proth.num ⟨281455,1209,3⟩) primes75=true := by decide +kernel

private theorem interval75 : Covers (Proth.num ⟨281455,1209,3⟩) (Proth.num ⟨504351,1230,7⟩) := certified _ _ _ (by decide +kernel) checked75

private def primes76 : List Proth := [
  ⟨372753,1231,7⟩,⟨550201,1231,3⟩,⟨813385,1231,3⟩,⟨601739,1232,3⟩,⟨445453,1233,3⟩,⟨164701,1235,3⟩,
  ⟨975507,1233,7⟩,⟨721391,1234,3⟩,⟨266333,1236,3⟩,⟨789121,1235,3⟩,⟨584229,1236,7⟩,⟨432925,1237,3⟩,
  ⟨640905,1237,13⟩,⟨950019,1237,5⟩,⟨88023,1241,5⟩,⟨1043987,1238,3⟩,⟨773877,1239,5⟩,⟨573903,1240,5⟩,
  ⟨850871,1240,3⟩,⟨631153,1241,3⟩,⟨468129,1242,5⟩,⟨346653,1243,11⟩,⟨1029039,1242,5⟩,⟨763543,1243,3⟩,
  ⟨70791,1247,5⟩,⟨839991,1244,5⟩,⟨623685,1245,7⟩,⟨926433,1245,5⟩,⟨687905,1246,3⟩,⟨510541,1247,3⟩,
  ⟨758275,1247,3⟩,⟨561525,1248,7⟩,⟨417399,1249,5⟩,⟨620395,1249,3⟩,⟨461237,1250,3⟩,⟨685881,1250,11⟩,
  ⟨1020191,1250,3⟩,⟨758301,1251,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked76 : checks (Proth.num ⟨758301,1251,5⟩) (Proth.num ⟨504351,1230,7⟩) primes76=true := by decide +kernel

private theorem interval76 : Covers (Proth.num ⟨504351,1230,7⟩) (Proth.num ⟨758301,1251,5⟩) := certified _ _ _ (by decide +kernel) checked76

private def primes77 : List Proth := [
  ⟨563615,1252,3⟩,⟨838649,1252,3⟩,⟨311919,1254,5⟩,⟨232123,1255,3⟩,⟨345111,1255,5⟩,⟨1027689,1254,5⟩,
  ⟨382505,1256,3⟩,⟨569633,1256,3⟩,⟨848523,1256,5⟩,⟨631743,1257,5⟩,⟨29405,1262,3⟩,⟨701007,1258,5⟩,
  ⟨1044761,1258,3⟩,⟨389193,1260,5⟩,⟨580239,1260,7⟩,⟨865233,1260,5⟩,⟨645157,1261,3⟩,⟨962073,1261,5⟩,
  ⟨358741,1263,3⟩,⟨534585,1263,7⟩,⟨3115,1271,3⟩,⟨297507,1265,11⟩,⟨443893,1265,3⟩,⟨331251,1266,11⟩,
  ⟨493989,1266,5⟩,⟨368725,1267,3⟩,⟨275313,1268,5⟩,⟨822133,1267,3⟩,⟨614129,1268,3⟩,⟨458859,1269,5⟩,
  ⟨685567,1269,3⟩,⟨1024393,1269,3⟩,⟨765291,1270,11⟩,⟨572125,1271,3⟩,⟨106671,1274,7⟩,⟨9959,1278,3⟩,
  ⟨952475,1272,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked77 : checks (Proth.num ⟨952475,1272,3⟩) (Proth.num ⟨758301,1251,5⟩) primes77=true := by decide +kernel

private theorem interval77 : Covers (Proth.num ⟨758301,1251,5⟩) (Proth.num ⟨952475,1272,3⟩) := certified _ _ _ (by decide +kernel) checked77

private def primes78 : List Proth := [
  ⟨89019,1276,11⟩,⟨133163,1276,3⟩,⟨797205,1274,11⟩,⟨596143,1275,3⟩,⟨27885,1280,7⟩,⟨166985,1278,3⟩,
  ⟨499713,1277,5⟩,⟨186973,1279,3⟩,⟨279931,1279,3⟩,⟨104697,1281,11⟩,⟨313653,1280,5⟩,⟨459,1290,5⟩,
  ⟨352017,1281,7⟩,⟨263739,1282,5⟩,⟨790683,1281,5⟩,⟨592305,1282,13⟩,⟨55449,1286,5⟩,⟨332241,1284,5⟩,
  ⟨996727,1283,3⟩,⟨747399,1284,7⟩,⟨140025,1287,11⟩,⟨419799,1286,5⟩,⟨314767,1287,3⟩,⟨236013,1288,5⟩,
  ⟨708085,1287,3⟩,⟨531579,1288,19⟩,⟨99777,1291,5⟩,⟨74855,1292,3⟩,⟨899749,1289,3⟩,⟨675899,1290,3⟩,
  ⟨1015757,1290,3⟩,⟨762937,1291,3⟩,⟨143339,1294,3⟩,⟨430467,1293,7⟩,⟨161521,1295,3⟩,⟨971565,1293,11⟩,
  ⟨365277,1295,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked78 : checks (Proth.num ⟨365277,1295,5⟩) (Proth.num ⟨952475,1272,3⟩) primes78=true := by decide +kernel

private theorem interval78 : Covers (Proth.num ⟨952475,1272,3⟩) (Proth.num ⟨365277,1295,5⟩) := certified _ _ _ (by decide +kernel) checked78

private def primes79 : List Proth := [
  ⟨549265,1295,3⟩,⟨826341,1295,5⟩,⟨310083,1297,5⟩,⟨933071,1296,3⟩,⟨175467,1299,5⟩,⟨132045,1300,7⟩,
  ⟨795267,1298,5⟩,⟨598393,1299,3⟩,⟨900571,1299,3⟩,⟨678185,1300,3⟩,⟨510687,1301,7⟩,⟨769353,1301,5⟩,
  ⟨72435,1305,7⟩,⟨3411,1310,7⟩,⟨328863,1304,5⟩,⟨495785,1304,3⟩,⟨746981,1304,3⟩,⟨281001,1306,11⟩,
  ⟨847299,1305,5⟩,⟨638915,1306,3⟩,⟨481761,1307,5⟩,⟨726181,1307,3⟩,⟨547961,1308,3⟩,⟨1615,1317,3⟩,
  ⟨311925,1310,7⟩,⟨941889,1309,5⟩,⟨355521,1311,5⟩,⟨536905,1311,3⟩,⟨811131,1311,5⟩,⟨153041,1314,3⟩,
  ⟨925169,1312,3⟩,⟨349221,1314,11⟩,⟨263703,1315,37⟩,⟨199325,1316,3⟩,⟨600847,1315,3⟩,⟨908445,1315,13⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked79 : checks (Proth.num ⟨908445,1315,13⟩) (Proth.num ⟨365277,1295,5⟩) primes79=true := by decide +kernel

private theorem interval79 : Covers (Proth.num ⟨365277,1295,5⟩) (Proth.num ⟨908445,1315,13⟩) := certified _ _ _ (by decide +kernel) checked79

private def primes80 : List Proth := [
  ⟨343467,1317,11⟩,⟨1038999,1316,23⟩,⟨785577,1317,7⟩,⟨594177,1318,5⟩,⟨224501,1320,3⟩,⟨679231,1319,3⟩,
  ⟨514133,1320,3⟩,⟨777935,1320,3⟩,⟨294429,1322,5⟩,⟨445775,1322,3⟩,⟨337377,1323,5⟩,⟨510591,1323,5⟩,
  ⟨772461,1323,5⟩,⟨292545,1325,13⟩,⟨443115,1325,11⟩,⟨1311,1334,7⟩,⟨31745,1330,3⟩,⟨769517,1326,3⟩,
  ⟨583023,1327,13⟩,⟨884281,1327,3⟩,⟨670671,1328,5⟩,⟨508737,1329,11⟩,⟨771987,1329,7⟩,⟨292701,1331,5⟩,
  ⟨888597,1330,5⟩,⟨337215,1332,17⟩,⟨1023205,1331,3⟩,⟨193965,1334,7⟩,⟨147223,1335,3⟩,⟨894615,1333,7⟩,
  ⟨169871,1336,3⟩,⟨1032347,1334,3⟩,⟨784401,1335,5⟩,⟨9305,1342,3⟩,⟨905379,1336,37⟩,⟨688005,1337,13⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked80 : checks (Proth.num ⟨688005,1337,13⟩) (Proth.num ⟨908445,1315,13⟩) primes80=true := by decide +kernel

private theorem interval80 : Covers (Proth.num ⟨908445,1315,13⟩) (Proth.num ⟨688005,1337,13⟩) := certified _ _ _ (by decide +kernel) checked80

private def primes81 : List Proth := [
  ⟨522387,1338,5⟩,⟨397051,1339,3⟩,⟨150967,1341,3⟩,⟨459335,1340,3⟩,⟨698093,1340,3⟩,⟨531145,1341,3⟩,
  ⟨808537,1341,3⟩,⟨153833,1344,3⟩,⟨936485,1342,3⟩,⟨356433,1344,5⟩,⟨542709,1344,7⟩,⟨826811,1344,3⟩,
  ⟨157255,1347,3⟩,⟨478935,1346,7⟩,⟨364905,1347,7⟩,⟨556191,1347,5⟩,⟨105951,1350,7⟩,⟨80731,1351,3⟩,
  ⟨492495,1349,13⟩,⟨750823,1349,3⟩,⟨285847,1351,3⟩,⟨54501,1354,17⟩,⟨332553,1352,5⟩,⟨126819,1354,5⟩,
  ⟨193505,1354,3⟩,⟨590655,1353,7⟩,⟨56367,1357,7⟩,⟨688547,1354,3⟩,⟨525261,1355,5⟩,⟨200439,1357,5⟩,
  ⟨306063,1357,5⟩,⟨466773,1357,5⟩,⟨178305,1359,7⟩,⟨544961,1358,3⟩,⟨416385,1359,17⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked81 : checks (Proth.num ⟨416385,1359,17⟩) (Proth.num ⟨688005,1337,13⟩) primes81=true := by decide +kernel

private theorem interval81 : Covers (Proth.num ⟨688005,1337,13⟩) (Proth.num ⟨416385,1359,17⟩) := certified _ _ _ (by decide +kernel) checked81

private def primes82 : List Proth := [
  ⟨318039,1360,7⟩,⟨972187,1359,3⟩,⟨742781,1360,3⟩,⟨567709,1361,3⟩,⟨868509,1361,5⟩,⟨663585,1362,7⟩,
  ⟨507765,1363,43⟩,⟨388515,1364,11⟩,⟨593579,1364,3⟩,⟨454269,1365,5⟩,⟨347411,1366,3⟩,⟨66475,1369,3⟩,
  ⟨814559,1366,3⟩,⟨623653,1367,3⟩,⟨954735,1367,7⟩,⟨731255,1368,3⟩,⟨560259,1369,5⟩,⟨858565,1369,3⟩,
  ⟨657329,1370,3⟩,⟨62969,1374,3⟩,⟨386231,1372,3⟩,⟨74041,1375,3⟩,⟨907595,1372,3⟩,⟨696145,1373,3⟩,
  ⟨16693,1379,3⟩,⟨819821,1374,3⟩,⟨629043,1375,11⟩,⟨964291,1375,3⟩,⟨184961,1378,3⟩,⟨567895,1377,3⟩,
  ⟨872403,1377,5⟩,⟨669761,1378,3⟩,⟨128605,1381,3⟩,⟨395211,1380,5⟩,⟨607439,1380,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked82 : checks (Proth.num ⟨607439,1380,3⟩) (Proth.num ⟨416385,1359,17⟩) primes82=true := by decide +kernel

private theorem interval82 : Covers (Proth.num ⟨416385,1359,17⟩) (Proth.num ⟨607439,1380,3⟩) := certified _ _ _ (by decide +kernel) checked82

private def primes83 : List Proth := [
  ⟨233279,1382,3⟩,⟨717229,1381,3⟩,⟨275023,1383,3⟩,⟨105697,1385,3⟩,⟨649023,1383,11⟩,⟨998107,1383,3⟩,
  ⟨191951,1386,3⟩,⟨589753,1385,3⟩,⟨907575,1385,7⟩,⟨349231,1387,3⟩,⟨134409,1389,5⟩,⟨826281,1387,5⟩,
  ⟨635645,1388,3⟩,⟨122391,1391,5⟩,⟨753753,1389,5⟩,⟨289401,1391,5⟩,⟨445953,1391,7⟩,⟨687097,1391,3⟩,
  ⟨529491,1392,5⟩,⟨408075,1393,7⟩,⟨78593,1396,3⟩,⟨484871,1394,3⟩,⟨373795,1395,3⟩,⟨576381,1395,5⟩,
  ⟨222139,1397,3⟩,⟨171285,1398,7⟩,⟨528727,1397,3⟩,⟨407997,1398,5⟩,⟨78729,1401,5⟩,⟨972257,1398,3⟩,
  ⟨750735,1399,11⟩,⟨289903,1401,3⟩,⟨895071,1400,5⟩,⟨86415,1404,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked83 : checks (Proth.num ⟨86415,1404,11⟩) (Proth.num ⟨607439,1380,3⟩) primes83=true := by decide +kernel

private theorem interval83 : Covers (Proth.num ⟨607439,1380,3⟩) (Proth.num ⟨86415,1404,11⟩) := certified _ _ _ (by decide +kernel) checked83

private def primes84 : List Proth := [
  ⟨533849,1402,3⟩,⟨824841,1402,7⟩,⟨637281,1403,5⟩,⟨984355,1403,3⟩,⟨760971,1404,5⟩,⟨293727,1406,5⟩,
  ⟨113555,1408,3⟩,⟨350043,1407,7⟩,⟨541651,1407,3⟩,⟨837661,1407,3⟩,⟨323937,1409,7⟩,⟨62679,1412,13⟩,
  ⟨194023,1411,3⟩,⟨150021,1412,5⟩,⟨929201,1410,3⟩,⟨359499,1412,11⟩,⟨556673,1412,3⟩,⟨862073,1412,3⟩,
  ⟨333519,1414,5⟩,⟨1033893,1413,5⟩,⟨400635,1415,7⟩,⟨619983,1415,11⟩,⟨480509,1416,3⟩,⟨745113,1416,5⟩,
  ⟨1127,1426,3⟩,⟨223813,1419,3⟩,⟨346995,1419,13⟩,⟨269039,1420,3⟩,⟨835225,1419,3⟩,⟨161981,1422,3⟩,
  ⟨1003781,1420,3⟩,⟨779263,1421,3⟩,⟨605109,1422,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked84 : checks (Proth.num ⟨605109,1422,5⟩) (Proth.num ⟨86415,1404,11⟩) primes84=true := by decide +kernel

private theorem interval84 : Covers (Proth.num ⟨86415,1404,11⟩) (Proth.num ⟨605109,1422,5⟩) := certified _ _ _ (by decide +kernel) checked84

private def primes85 : List Proth := [
  ⟨939321,1422,11⟩,⟨182245,1425,3⟩,⟨565875,1424,7⟩,⟨878951,1424,3⟩,⟨170503,1427,3⟩,⟨265081,1427,3⟩,
  ⟨205689,1428,7⟩,⟨639513,1427,11⟩,⟨497261,1428,3⟩,⟨773049,1428,11⟩,⟨300389,1430,3⟩,⟨934737,1429,11⟩,
  ⟨363363,1431,17⟩,⟨141267,1433,13⟩,⟨879633,1431,7⟩,⟨684305,1432,3⟩,⟨531325,1433,3⟩,⟨103401,1436,5⟩,
  ⟨321757,1435,3⟩,⟨250643,1436,3⟩,⟨97605,1438,7⟩,⟨75975,1439,7⟩,⟨473223,1437,5⟩,⟨92169,1440,29⟩,
  ⟨574395,1438,7⟩,⟨894851,1438,3⟩,⟨697725,1439,11⟩,⟨544233,1440,5⟩,⟨211955,1442,3⟩,⟨660993,1441,5⟩,
  ⟨64417,1445,3⟩,⟨804317,1442,3⟩,⟨313793,1444,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked85 : checks (Proth.num ⟨313793,1444,3⟩) (Proth.num ⟨605109,1422,5⟩) primes85=true := by decide +kernel

private theorem interval85 : Covers (Proth.num ⟨605109,1422,5⟩) (Proth.num ⟨313793,1444,3⟩) := certified _ _ _ (by decide +kernel) checked85

private def primes86 : List Proth := [
  ⟨244849,1445,3⟩,⟨764331,1444,5⟩,⟨596557,1445,3⟩,⟨931395,1445,11⟩,⟨363583,1447,3⟩,⟨567945,1447,11⟩,
  ⟨443025,1448,7⟩,⟨691383,1448,5⟩,⟨270159,1450,5⟩,⟨211207,1451,3⟩,⟨660471,1450,11⟩,⟨1033061,1450,3⟩,
  ⟨806835,1451,11⟩,⟨315015,1453,7⟩,⟨985863,1452,5⟩,⟨770533,1453,3⟩,⟨18841,1459,3⟩,⟨471981,1455,5⟩,
  ⟨184699,1457,3⟩,⟨144477,1458,5⟩,⟨905079,1456,13⟩,⟨708577,1457,3⟩,⟨277245,1459,7⟩,⟨434361,1459,5⟩,
  ⟨84839,1462,3⟩,⟨531843,1460,5⟩,⟨833901,1460,5⟩,⟨653739,1461,5⟩,⟨1025227,1461,3⟩,⟨803861,1462,3⟩,
  ⟨315011,1464,3⟩,⟨985533,1463,11⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked86 : checks (Proth.num ⟨985533,1463,11⟩) (Proth.num ⟨313793,1444,3⟩) primes86=true := by decide +kernel

private theorem interval86 : Covers (Proth.num ⟨313793,1444,3⟩) (Proth.num ⟨985533,1463,11⟩) := certified _ _ _ (by decide +kernel) checked86

private def primes87 : List Proth := [
  ⟨386637,1465,23⟩,⟨151695,1467,13⟩,⟨952387,1465,3⟩,⟨186725,1468,3⟩,⟨18305,1472,3⟩,⟨920023,1467,3⟩,
  ⟨721451,1468,3⟩,⟨566553,1469,5⟩,⟨889939,1469,3⟩,⟨698489,1470,3⟩,⟨274299,1472,7⟩,⟨215467,1473,3⟩,
  ⟨169365,1474,13⟩,⟨266129,1474,3⟩,⟨418527,1474,5⟩,⟨41099,1478,3⟩,⟨1034679,1474,5⟩,⟨50871,1479,5⟩,
  ⟨319999,1477,3⟩,⟨251849,1478,3⟩,⟨792885,1477,23⟩,⟨311941,1479,3⟩,⟨245603,1480,3⟩,⟨773175,1479,11⟩,
  ⟨304047,1481,7⟩,⟨958209,1480,11⟩,⟨377405,1482,3⟩,⟨148359,1484,11⟩,⟨935505,1482,17⟩,⟨736401,1483,5⟩,
  ⟨145149,1486,5⟩,⟨457875,1485,13⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked87 : checks (Proth.num ⟨457875,1485,13⟩) (Proth.num ⟨985533,1463,11⟩) primes87=true := by decide +kernel

private theorem interval87 : Covers (Proth.num ⟨985533,1463,11⟩) (Proth.num ⟨457875,1485,13⟩) := certified _ _ _ (by decide +kernel) checked87

private def primes88 : List Proth := [
  ⟨721879,1485,3⟩,⟨284391,1487,5⟩,⟨224279,1488,3⟩,⟨353903,1488,3⟩,⟨278635,1489,3⟩,⟨27487,1493,3⟩,
  ⟨693847,1489,3⟩,⟨273775,1491,3⟩,⟨216195,1492,13⟩,⟨682801,1491,3⟩,⟨134579,1494,3⟩,⟨849845,1492,3⟩,
  ⟨83913,1496,5⟩,⟨8289,1500,7⟩,⟨104797,1497,3⟩,⟨661791,1495,5⟩,⟨522821,1496,3⟩,⟨413239,1497,3⟩,
  ⟨653619,1497,5⟩,⟨1033605,1497,7⟩,⟨204279,1500,11⟩,⟨323073,1500,5⟩,⟨1022325,1499,11⟩,⟨807279,1500,13⟩,
  ⟨639099,1501,5⟩,⟨1011109,1501,3⟩,⟨800051,1502,3⟩,⟨316791,1504,5⟩,⟨62743,1507,3⟩,⟨397089,1505,5⟩,
  ⟨314561,1506,3⟩,⟨996973,1505,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked88 : checks (Proth.num ⟨996973,1505,3⟩) (Proth.num ⟨457875,1485,13⟩) primes88=true := by decide +kernel

private theorem interval88 : Covers (Proth.num ⟨457875,1485,13⟩) (Proth.num ⟨996973,1505,3⟩) := certified _ _ _ (by decide +kernel) checked88

private def primes89 : List Proth := [
  ⟨789525,1506,7⟩,⟨625537,1507,3⟩,⟨7751,1514,3⟩,⟨392665,1509,3⟩,⟨622243,1509,3⟩,⟨987259,1509,3⟩,
  ⟨783047,1510,3⟩,⟨9697,1517,3⟩,⟨985005,1511,11⟩,⟨781919,1512,3⟩,⟨155127,1515,5⟩,⟨30795,1518,7⟩,
  ⟨782349,1514,5⟩,⟨620745,1515,7⟩,⟨986361,1515,5⟩,⟨783735,1516,7⟩,⟨622273,1517,3⟩,⟨989373,1517,5⟩,
  ⟨196529,1520,3⟩,⟨624457,1519,3⟩,⟨993091,1519,3⟩,⟨394879,1521,3⟩,⟨628249,1521,3⟩,⟨999693,1521,5⟩,
  ⟨794469,1522,5⟩,⟨632251,1523,3⟩,⟨1006663,1523,3⟩,⟨798585,1524,19⟩,⟨635929,1525,3⟩,⟨1011063,1525,5⟩,
  ⟨402595,1527,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked89 : checks (Proth.num ⟨402595,1527,3⟩) (Proth.num ⟨996973,1505,3⟩) primes89=true := by decide +kernel

private theorem interval89 : Covers (Proth.num ⟨996973,1505,3⟩) (Proth.num ⟨402595,1527,3⟩) := certified _ _ _ (by decide +kernel) checked89

private def primes90 : List Proth := [
  ⟨641407,1527,3⟩,⟨1021983,1527,11⟩,⟨813759,1528,11⟩,⟨81029,1532,3⟩,⟨1033425,1529,13⟩,⟨823937,1530,3⟩,
  ⟨655167,1531,5⟩,⟨130545,1534,13⟩,⟨207995,1534,3⟩,⟨331725,1534,17⟩,⟨529151,1534,3⟩,⟨422371,1535,3⟩,
  ⟨336935,1536,3⟩,⟨537555,1536,11⟩,⟨857975,1536,3⟩,⟨685089,1537,5⟩,⟨547275,1538,11⟩,⟨218639,1540,3⟩,
  ⟨174609,1541,5⟩,⟨278653,1541,3⟩,⟨890805,1540,11⟩,⟨711795,1541,11⟩,⟨142233,1544,5⟩,⟨909425,1542,3⟩,
  ⟨363435,1544,7⟩,⟨581243,1544,3⟩,⟨464935,1545,3⟩,⟨743383,1545,3⟩,⟨594819,1546,5⟩,⟨952217,1546,3⟩,
  ⟨762297,1547,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked90 : checks (Proth.num ⟨762297,1547,5⟩) (Proth.num ⟨402595,1527,3⟩) primes90=true := by decide +kernel

private theorem interval90 : Covers (Proth.num ⟨402595,1527,3⟩) (Proth.num ⟨762297,1547,5⟩) := certified _ _ _ (by decide +kernel) checked90

private def primes91 : List Proth := [
  ⟨304923,1549,5⟩,⟨975801,1548,5⟩,⟨781477,1549,3⟩,⟨625305,1550,7⟩,⟨1002095,1550,3⟩,⟨802407,1551,5⟩,
  ⟨640835,1552,3⟩,⟨513723,1553,5⟩,⟨822859,1553,3⟩,⟨659477,1554,3⟩,⟨527631,1555,5⟩,⟨846163,1555,3⟩,
  ⟨42393,1560,5⟩,⟨271371,1558,11⟩,⟨870793,1557,3⟩,⟨349437,1559,5⟩,⟨558883,1559,3⟩,⟨897177,1559,5⟩,
  ⟨720293,1560,3⟩,⟨144561,1563,5⟩,⟨928773,1561,5⟩,⟨11639,1568,3⟩,⟨37405,1567,3⟩,⟨960537,1563,5⟩,
  ⟨772043,1564,3⟩,⟨620203,1565,3⟩,⟨996567,1565,7⟩,⟨400453,1567,3⟩,⟨321849,1568,13⟩,⟨64717,1571,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked91 : checks (Proth.num ⟨64717,1571,3⟩) (Proth.num ⟨762297,1547,5⟩) primes91=true := by decide +kernel

private theorem interval91 : Covers (Proth.num ⟨762297,1547,5⟩) (Proth.num ⟨64717,1571,3⟩) := certified _ _ _ (by decide +kernel) checked91

private def primes92 : List Proth := [
  ⟨208259,1570,3⟩,⟨670069,1569,3⟩,⟨538769,1570,3⟩,⟨867591,1570,7⟩,⟨43635,1575,17⟩,⟨562053,1572,5⟩,
  ⟨905505,1572,7⟩,⟨364259,1574,3⟩,⟨586941,1574,7⟩,⟨945509,1574,3⟩,⟨761455,1575,3⟩,⟨613445,1576,3⟩,
  ⟨989271,1576,5⟩,⟨398655,1578,13⟩,⟨20095,1583,3⟩,⟨1036655,1578,3⟩,⟨209067,1581,13⟩,⟨674769,1580,7⟩,
  ⟨544597,1581,3⟩,⟨439571,1582,3⟩,⟨11073,1588,5⟩,⟨286059,1584,11⟩,⟨923851,1583,3⟩,⟨372997,1585,3⟩,
  ⟨601423,1585,3⟩,⟨121395,1588,7⟩,⟨391927,1587,3⟩,⟨79077,1590,5⟩,⟨1022065,1587,3⟩,⟨825885,1588,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked92 : checks (Proth.num ⟨825885,1588,7⟩) (Proth.num ⟨64717,1571,3⟩) primes92=true := by decide +kernel

private theorem interval92 : Covers (Proth.num ⟨64717,1571,3⟩) (Proth.num ⟨825885,1588,7⟩) := certified _ _ _ (by decide +kernel) checked92

private def primes93 : List Proth := [
  ⟨166861,1591,3⟩,⟨538577,1590,3⟩,⟨217763,1592,3⟩,⟨703023,1591,17⟩,⟨283917,1593,23⟩,⟨919149,1592,19⟩,
  ⟨371235,1594,7⟩,⟨600981,1594,7⟩,⟨972491,1594,3⟩,⟨786321,1595,5⟩,⟨636371,1596,3⟩,⟨1031045,1596,3⟩,
  ⟨26091,1602,7⟩,⟨676569,1598,5⟩,⟨274145,1600,3⟩,⟨888841,1599,3⟩,⟨180147,1602,5⟩,⟨583873,1601,3⟩,
  ⟨29591,1606,3⟩,⟨767669,1602,3⟩,⟨622285,1603,3⟩,⟨1009381,1603,3⟩,⟨819045,1604,13⟩,⟨166071,1607,5⟩,
  ⟨539009,1606,3⟩,⟨875259,1606,5⟩,⟨177619,1609,3⟩,⟨287959,1609,3⟩,⟨467313,1609,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked93 : checks (Proth.num ⟨467313,1609,5⟩) (Proth.num ⟨825885,1588,7⟩) primes93=true := by decide +kernel

private theorem interval93 : Covers (Proth.num ⟨825885,1588,7⟩) (Proth.num ⟨467313,1609,5⟩) := certified _ _ _ (by decide +kernel) checked93

private def primes94 : List Proth := [
  ⟨758965,1609,3⟩,⟨616571,1610,3⟩,⟨1002309,1610,5⟩,⟨814717,1611,3⟩,⟨331195,1613,3⟩,⟨268911,1614,7⟩,
  ⟨874363,1613,3⟩,⟨710507,1614,3⟩,⟨288989,1616,3⟩,⟨470321,1616,3⟩,⟨764969,1616,3⟩,⟨311297,1618,3⟩,
  ⟨1013563,1617,3⟩,⟨824721,1618,11⟩,⟨335613,1620,5⟩,⟨273235,1621,3⟩,⟨444867,1621,7⟩,⟨724489,1621,3⟩,
  ⟨294375,1623,11⟩,⟨239619,1624,11⟩,⟨12205,1629,3⟩,⟨636533,1624,3⟩,⟨1037703,1624,5⟩,⟨423035,1626,3⟩,
  ⟨344647,1627,3⟩,⟨281055,1628,7⟩,⟨457419,1628,7⟩,⟨746573,1628,3⟩,⟨304475,1630,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked94 : checks (Proth.num ⟨304475,1630,3⟩) (Proth.num ⟨467313,1609,5⟩) primes94=true := by decide +kernel

private theorem interval94 : Covers (Proth.num ⟨467313,1609,5⟩) (Proth.num ⟨304475,1630,3⟩) := certified _ _ _ (by decide +kernel) checked94

private def primes95 : List Proth := [
  ⟨993715,1629,3⟩,⟨810429,1630,5⟩,⟨661473,1631,11⟩,⟨539709,1632,7⟩,⟨881259,1632,7⟩,⟨44989,1637,3⟩,
  ⟨73455,1637,7⟩,⟨960467,1634,3⟩,⟨98109,1638,5⟩,⟨80173,1639,3⟩,⟨131113,1639,3⟩,⟨857815,1637,3⟩,
  ⟨701087,1638,3⟩,⟨35841,1643,5⟩,⟨938631,1639,5⟩,⟨768191,1640,3⟩,⟨628795,1641,3⟩,⟨1028617,1641,3⟩,
  ⟨841919,1642,3⟩,⟨21531,1648,5⟩,⟨281779,1645,3⟩,⟨923315,1644,3⟩,⟨756427,1645,3⟩,⟨617195,1646,3⟩,
  ⟨1011137,1646,3⟩,⟨413361,1648,5⟩,⟨677589,1648,7⟩,⟨555655,1649,3⟩,⟨911577,1649,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked95 : checks (Proth.num ⟨911577,1649,7⟩) (Proth.num ⟨304475,1630,3⟩) primes95=true := by decide +kernel

private theorem interval95 : Covers (Proth.num ⟨304475,1630,3⟩) (Proth.num ⟨911577,1649,7⟩) := certified _ _ _ (by decide +kernel) checked95

private def primes96 : List Proth := [
  ⟨747605,1650,3⟩,⟨613011,1651,5⟩,⟨1006147,1651,3⟩,⟨206417,1654,3⟩,⟨677469,1653,5⟩,⟨556277,1654,3⟩,
  ⟨913607,1654,3⟩,⟨750225,1655,11⟩,⟨38511,1660,5⟩,⟨253107,1658,5⟩,⟨831883,1657,3⟩,⟨683217,1658,5⟩,
  ⟨70205,1662,3⟩,⟨230779,1661,3⟩,⟨379377,1661,7⟩,⟨623017,1661,3⟩,⟨512367,1662,5⟩,⟨421273,1663,3⟩,
  ⟨346575,1664,7⟩,⟨569915,1664,3⟩,⟨938333,1664,3⟩,⟨385469,1666,3⟩,⟨634685,1666,3⟩,⟨261321,1668,5⟩,
  ⟨860583,1667,11⟩,⟨707289,1668,7⟩,⟨582115,1669,3⟩,⟨959379,1669,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked96 : checks (Proth.num ⟨959379,1669,5⟩) (Proth.num ⟨911577,1649,7⟩) primes96=true := by decide +kernel

private theorem interval96 : Covers (Proth.num ⟨911577,1649,7⟩) (Proth.num ⟨959379,1669,5⟩) := certified _ _ _ (by decide +kernel) checked96

private def primes97 : List Proth := [
  ⟨98763,1673,5⟩,⟨650161,1671,3⟩,⟨534251,1672,3⟩,⟨880793,1672,3⟩,⟨726373,1673,3⟩,⟨74803,1677,3⟩,
  ⟨987369,1674,5⟩,⟨814653,1675,13⟩,⟨335659,1677,3⟩,⟨276719,1678,3⟩,⟨912867,1677,13⟩,⟨753705,1678,7⟩,
  ⟨622105,1679,3⟩,⟨256665,1681,7⟩,⟨105867,1683,5⟩,⟨699565,1681,3⟩,⟨576419,1682,3⟩,⟨952799,1682,3⟩,
  ⟨787555,1683,3⟩,⟨651203,1684,3⟩,⟨269187,1686,5⟩,⟨890589,1685,5⟩,⟨184181,1688,3⟩,⟨152385,1689,7⟩,
  ⟨1008805,1687,3⟩,⟨417373,1689,3⟩,⟨345027,1690,5⟩,⟨285673,1691,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked97 : checks (Proth.num ⟨285673,1691,3⟩) (Proth.num ⟨959379,1669,5⟩) primes97=true := by decide +kernel

private theorem interval97 : Covers (Proth.num ⟨959379,1669,5⟩) (Proth.num ⟨285673,1691,3⟩) := certified _ _ _ (by decide +kernel) checked97

private def primes98 : List Proth := [
  ⟨472173,1691,7⟩,⟨781363,1691,3⟩,⟨161807,1694,3⟩,⟨535417,1693,3⟩,⟨443747,1694,3⟩,⟨735525,1694,11⟩,
  ⟨609357,1695,5⟩,⟨1010461,1695,3⟩,⟨52361,1700,3⟩,⟨694615,1697,3⟩,⟨576147,1698,5⟩,⟨477381,1699,5⟩,
  ⟨49483,1703,3⟩,⟨328269,1701,5⟩,⟨272159,1702,3⟩,⟨903589,1701,3⟩,⟨749975,1702,3⟩,⟨622765,1703,3⟩,
  ⟨16153,1709,3⟩,⟨857259,1704,19⟩,⟨712095,1705,17⟩,⟨295105,1707,3⟩,⟨490615,1707,3⟩,⟨815397,1707,5⟩,
  ⟨677951,1708,3⟩,⟨563817,1709,7⟩,⟨937893,1709,5⟩,⟨390093,1711,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked98 : checks (Proth.num ⟨390093,1711,7⟩) (Proth.num ⟨285673,1691,3⟩) primes98=true := by decide +kernel

private theorem interval98 : Covers (Proth.num ⟨285673,1691,3⟩) (Proth.num ⟨390093,1711,7⟩) := certified _ _ _ (by decide +kernel) checked98

private def primes99 : List Proth := [
  ⟨324003,1712,5⟩,⟨67327,1715,3⟩,⟨896151,1712,5⟩,⟨93231,1716,5⟩,⟨620799,1714,5⟩,⟨129243,1717,5⟩,
  ⟨860793,1715,17⟩,⟨44799,1720,13⟩,⟨595983,1717,5⟩,⟨993007,1717,3⟩,⟨827411,1718,3⟩,⟨688083,1719,13⟩,
  ⟨286609,1721,3⟩,⟨953945,1720,3⟩,⟨24849,1726,5⟩,⟨661127,1722,3⟩,⟨274335,1724,7⟩,⟨457635,1724,11⟩,
  ⟨761703,1724,5⟩,⟨79233,1728,5⟩,⟨131699,1728,3⟩,⟨439861,1727,3⟩,⟨734413,1727,3⟩,⟨613241,1728,3⟩,
  ⟨1022681,1728,3⟩,⟨853875,1729,7⟩,⟨711281,1730,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked99 : checks (Proth.num ⟨711281,1730,3⟩) (Proth.num ⟨390093,1711,7⟩) primes99=true := by decide +kernel

private theorem interval99 : Covers (Proth.num ⟨390093,1711,7⟩) (Proth.num ⟨711281,1730,3⟩) := certified _ _ _ (by decide +kernel) checked99

private def primes100 : List Proth := [
  ⟨297275,1732,3⟩,⟨993897,1731,5⟩,⟨830895,1732,17⟩,⟨347375,1734,3⟩,⟨579881,1734,3⟩,⟨485047,1735,3⟩,
  ⟨809035,1735,3⟩,⟨676821,1736,5⟩,⟨282615,1738,7⟩,⟨473169,1738,5⟩,⟨395881,1739,3⟩,⟨165669,1741,5⟩,
  ⟨554675,1740,3⟩,⟨929165,1740,3⟩,⟨777843,1741,5⟩,⟨650991,1742,7⟩,⟨545167,1743,3⟩,⟨227887,1745,3⟩,
  ⟨381489,1745,5⟩,⟨319577,1746,3⟩,⟨267847,1747,3⟩,⟨14043,1752,5⟩,⟨753621,1747,5⟩,⟨316089,1749,5⟩,
  ⟨530523,1749,5⟩,⟨222583,1751,3⟩,⟨373441,1751,3⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked100 : checks (Proth.num ⟨373441,1751,3⟩) (Proth.num ⟨711281,1730,3⟩) primes100=true := by decide +kernel

private theorem interval100 : Covers (Proth.num ⟨711281,1730,3⟩) (Proth.num ⟨373441,1751,3⟩) := certified _ _ _ (by decide +kernel) checked100

private def primes101 : List Proth := [
  ⟨626407,1751,3⟩,⟨525935,1752,3⟩,⟨883245,1752,7⟩,⟨741873,1753,5⟩,⟨623399,1754,3⟩,⟨1047749,1754,3⟩,
  ⟨880417,1755,3⟩,⟨739421,1756,3⟩,⟨621183,1757,5⟩,⟨130613,1760,3⟩,⟨439323,1759,7⟩,⟨738793,1759,3⟩,
  ⟨77683,1763,3⟩,⟨1045091,1760,3⟩,⟨439379,1762,3⟩,⟨739491,1762,7⟩,⟨77667,1766,5⟩,⟨1046115,1763,11⟩,
  ⟨440335,1765,3⟩,⟨741493,1765,3⟩,⟨624771,1766,11⟩,⟨131607,1769,13⟩,⟨443709,1768,11⟩,⟨747915,1768,11⟩,
  ⟨628765,1769,3⟩,⟨530231,1770,3⟩,⟨894021,1770,7⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked101 : checks (Proth.num ⟨894021,1770,7⟩) (Proth.num ⟨373441,1751,3⟩) primes101=true := by decide +kernel

private theorem interval101 : Covers (Proth.num ⟨373441,1751,3⟩) (Proth.num ⟨894021,1770,7⟩) := certified _ _ _ (by decide +kernel) checked101

private def primes102 : List Proth := [
  ⟨376973,1772,3⟩,⟨635789,1772,3⟩,⟨268257,1774,5⟩,⟨56583,1777,5⟩,⟨764201,1774,3⟩,⟨644085,1775,11⟩,
  ⟨542913,1776,5⟩,⟨114631,1779,3⟩,⟨774453,1777,5⟩,⟨654099,1778,5⟩,⟨276221,1780,3⟩,⟨466571,1780,3⟩,
  ⟨197097,1782,5⟩,⟨665173,1781,3⟩,⟨562515,1782,7⟩,⟨118893,1785,5⟩,⟨402053,1784,3⟩,⟨85017,1787,5⟩,
  ⟨574929,1785,5⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked102 : checks (2^1805) (Proth.num ⟨894021,1770,7⟩) primes102=true := by decide +kernel

private theorem interval102 : Covers (Proth.num ⟨894021,1770,7⟩) (2^1805) := certified _ _ _ (by decide +kernel) checked102

private theorem grid_cover : Covers 100000000 (2^1805) :=
  (covers_append (covers_append (covers_append (covers_append (covers_append (covers_append interval0 (covers_append interval1 interval2)) (covers_append interval3 (covers_append interval4 interval5))) (covers_append (covers_append interval6 (covers_append interval7 interval8)) (covers_append interval9 (covers_append interval10 interval11)))) (covers_append (covers_append (covers_append interval12 (covers_append interval13 interval14)) (covers_append interval15 (covers_append interval16 interval17))) (covers_append (covers_append interval18 (covers_append interval19 interval20)) (covers_append (covers_append interval21 interval22) (covers_append interval23 interval24))))) (covers_append (covers_append (covers_append (covers_append interval25 (covers_append interval26 interval27)) (covers_append interval28 (covers_append interval29 interval30))) (covers_append (covers_append interval31 (covers_append interval32 interval33)) (covers_append (covers_append interval34 interval35) (covers_append interval36 interval37)))) (covers_append (covers_append (covers_append interval38 (covers_append interval39 interval40)) (covers_append interval41 (covers_append interval42 interval43))) (covers_append (covers_append interval44 (covers_append interval45 interval46)) (covers_append (covers_append interval47 interval48) (covers_append interval49 interval50)))))) (covers_append (covers_append (covers_append (covers_append (covers_append interval51 (covers_append interval52 interval53)) (covers_append interval54 (covers_append interval55 interval56))) (covers_append (covers_append interval57 (covers_append interval58 interval59)) (covers_append (covers_append interval60 interval61) (covers_append interval62 interval63)))) (covers_append (covers_append (covers_append interval64 (covers_append interval65 interval66)) (covers_append interval67 (covers_append interval68 interval69))) (covers_append (covers_append interval70 (covers_append interval71 interval72)) (covers_append (covers_append interval73 interval74) (covers_append interval75 interval76))))) (covers_append (covers_append (covers_append (covers_append interval77 (covers_append interval78 interval79)) (covers_append interval80 (covers_append interval81 interval82))) (covers_append (covers_append interval83 (covers_append interval84 interval85)) (covers_append (covers_append interval86 interval87) (covers_append interval88 interval89)))) (covers_append (covers_append (covers_append interval90 (covers_append interval91 interval92)) (covers_append interval93 (covers_append interval94 interval95))) (covers_append (covers_append interval96 (covers_append interval97 interval98)) (covers_append (covers_append interval99 interval100) (covers_append interval101 interval102)))))))

end Erdos458ShortGaps
namespace Erdos458ShortGaps
open Finset Erdos458Weight
/-- Above one hundred million, every prime-free interval satisfies
b^1805 < a^1806. Bertrand's postulate handles the infinite tail. -/
theorem gap_power {a b:ℕ} (large:100000000≤a) (gap:∀ n∈Ioc a b,¬n.Prime) :
    b^1805<a^1806 := by
  by_cases small : a<2^1805
  · exact grid_cover a b large small gap
  obtain ⟨q,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have short : b<2*a := lt_of_not_ge (fun h=>gap q (mem_Ioc.mpr ⟨lo,hi.trans h⟩) pr)
  calc
    b^1805 < (2*a)^1805 := Nat.pow_lt_pow_left short (by decide)
    _ ≤ a*a^1805 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (le_of_not_gt small)
    _ = a^1806 := (pow_succ' a 1805).symm

/-- A weight of at most 1805/1806 suffices at every multiplicity once
the starting point exceeds one hundred million. -/
theorem sufficient {a b:ℕ} (large:100000000≤a) (ab:a≤b) (gap:∀ n∈Ioc a b,¬n.Prime)
    (boundQ:weight ((Ioc a b).filter IsPrimePow)≤1805/1806) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a := by
  let S := (Ioc a b).filter IsPrimePow
  have wQ : weight S≤1805/1806 := boundQ
  have wR : (∑ n∈S,(1:ℝ)/degree n)≤1805/1806 := by
    unfold weight at wQ
    have h := (Rat.cast_le (K:=ℝ)).mpr wQ
    push_cast at h
    exact h
  have aa : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have bb : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have lb : 0≤Real.log b := Real.log_nonneg (by exact_mod_cast (show 1≤b by omega))
  have bound := Real.log_lt_log (pow_pos bb 1805) (show (b:ℝ)^1805<(a:ℝ)^1806 by exact_mod_cast gap_power large gap)
  rw [Real.log_pow,Real.log_pow] at bound
  have lim : (1805/1806:ℝ)*Real.log b<Real.log a := by norm_num at bound ⊢;linarith
  have pp : (0:ℝ)<((∏ n∈S,n.minFac:ℕ):ℝ) := by exact_mod_cast prod_pos (fun n _=>Nat.minFac_pos n)
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (Real.log_lt_log_iff pp aa).mp
  rw [log_sum (by omega : 1≤a) gap]
  apply lt_of_le_of_lt _ lim
  refine le_trans ?_ (mul_le_mul_of_nonneg_right wR lb)
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast hi)) (by positivity)

/-- For four prime powers in any gap starting above one hundred
million, the reciprocal-exponent test is both necessary and sufficient. -/
theorem four_iff {a b:ℕ} (large:100000000≤a) (ab:a≤b) (gap:∀ n∈Ioc a b,¬n.Prime)
    (four:((Ioc a b).filter IsPrimePow).card=4) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a ↔ weight ((Ioc a b).filter IsPrimePow)<1 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun bad=>(obstruction (by omega) gap bad).not_ge h.le)
  intro sub
  let S := (Ioc a b).filter IsPrimePow
  have margin := Erdos458Egyptian.weight_margin (by omega : 2≤a) gap sub
  have wQ : weight S≤1805/1806 := by
    dsimp only at margin
    rw [show Erdos458Egyptian.threshold ((Ioc a b).filter IsPrimePow).card=1806 by simp [Erdos458Egyptian.threshold,four]] at margin
    change weight S+1/(1806:ℚ)≤1 at margin
    linarith
  exact sufficient large ab gap wQ
end Erdos458ShortGaps

namespace Erdos458Range
open Finset Erdos458Weight

private theorem take_mem {x : ℕ×ℕ} {z : ℕ} {L : List (ℕ×ℕ)}
    (sorted : L.Pairwise (fun i j=>i.1≤j.1)) (mem : x∈L) (h : x.1<z) :
    x∈L.takeWhile (fun y=>decide (y.1<z)) := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    obtain ⟨mono,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp mem with rfl|mem
    · simp [List.takeWhile,h]
    · have first := (mono _ mem).trans_lt h
      simp [List.takeWhile,first,ih tail mem]

private theorem drop_mem {x : ℕ×ℕ} {z : ℕ} {L : List (ℕ×ℕ)} (mem : x∈L) (h : z≤x.1) :
    x∈L.dropWhile (fun y=>decide (y.1<z)) := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    by_cases cut : a.1<z
    · have neq : x≠a := by rintro rfl;omega
      simpa [List.dropWhile,cut] using ih ((List.mem_cons.mp mem).resolve_left neq)
    · simpa [List.dropWhile,cut] using mem

/-- Each prime barrier separates the candidate list. The product of all
bases in its block must be smaller than the preceding barrier. -/
private def verify (B : ℕ) : ℕ→List ℕ→List (ℕ×ℕ)→Bool
  | lo,[],_ => decide (B≤lo)
  | lo,p::ps,L =>
    let block := (L.takeWhile (fun y=>decide (y.1<p))).toFinset
    decide (lo<p ∧ block.prod (fun v=>max 1 v.2) < lo) &&
      verify B p ps (L.dropWhile (fun y=>decide (y.1<p)))

private theorem sound {a b B : ℕ} (limit : a<B) (gap : ∀ z∈Ioc a b,¬z.Prime)
    (lo : ℕ) (ps : List ℕ) (L : List (ℕ×ℕ)) (primes : ∀ p∈ps,p.Prime) (low : lo≤a) (sorted : L.Pairwise (fun i j=>i.1≤j.1))
    (all : ∀ x∈(Ioc a b).filter IsPrimePow,(x,x.minFac)∈L) (v : verify B lo ps L=true) :
    (∏ x∈(Ioc a b).filter IsPrimePow,x.minFac)<a := by
  induction ps generalizing lo L with
  | nil => have h : B≤lo := of_decide_eq_true v
           omega
  | cons p ps ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases le : p≤a
    · refine ih _ _ (fun q hq=>primes q (List.mem_cons_of_mem _ hq)) le (sorted.sublist (List.dropWhile_sublist _)) ?_ v.2
      intro x hx
      exact drop_mem (all x hx) (le.trans (mem_Ioc.mp (mem_filter.mp hx).1).1.le)
    · have endLt : b<p := lt_of_not_ge (fun h=>gap p (mem_Ioc.mpr ⟨lt_of_not_ge le,h⟩) (primes _ List.mem_cons_self))
      let g := fun n : ℕ=>(n,n.minFac)
      let S := (Ioc a b).filter IsPrimePow
      have sub : S.image g ⊆ (L.takeWhile (fun y=>decide (y.1<p))).toFinset := by
        intro t ht
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
        exact List.mem_toFinset.mpr (take_mem sorted (all x hx) ((mem_Ioc.mp (mem_filter.mp hx).1).2.trans_lt endLt))
      have bound := prod_le_prod_of_subset_of_one_le' (f:=fun t:ℕ×ℕ=>max 1 t.2) sub (fun t _ _=>le_max_left _ _)
      rw [prod_image (fun x _ y _ eq=>congrArg Prod.fst eq)] at bound
      have evalBase (x : ℕ) : max 1 (g x).2=x.minFac := max_eq_right (show 1≤x.minFac from Nat.minFac_pos x)
      simp only [evalBase] at bound
      exact (bound.trans_lt v.1.2).trans_le low

/-- Every prime passes this short trial-division filter. -/
private def sieve (p : ℕ) := ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] : List ℕ).all
  (fun d=>decide (d=1 ∨ d=p ∨ ¬d∣p))

private theorem sieve_prime {p : ℕ} (hp : p.Prime) : sieve p=true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases h : d∣p
  · exact ((Nat.dvd_prime hp).mp h).elim Or.inl (fun eq=>Or.inr (Or.inl eq))
  · exact Or.inr (Or.inr h)

/-- A row supplies an interval of possible prime bases for one exponent. -/
private def possible : ℕ→List (ℕ×ℕ)→List (ℕ×ℕ)
  | _,[] => []
  | e,(l,h)::t =>
    (((List.range' (l+1) (h-l)).filter sieve).map (fun p=>(p^e,p))) ++ possible (e+1) t

private def endpoints (A B : ℕ) : ℕ→List (ℕ×ℕ)→Bool
  | e,[] => decide (B<2^e)
  | e,(l,h)::t => decide (l^e≤A ∧ B<(h+1)^e) && endpoints A B (e+1) t

private theorem possible_mem {A B p u : ℕ} (hp : p.Prime) (low : A<p^u) (high : p^u≤B)
    (e : ℕ) (rows : List (ℕ×ℕ)) (le : e≤u) (ok : endpoints A B e rows=true) :
    (p^u,p)∈possible e rows := by
  induction rows generalizing e with
  | nil =>
    have fin : B<2^e := of_decide_eq_true ok
    have dv : 2^e≤p^u := (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_le_pow_right hp.pos le)
    omega
  | cons hd tail ih =>
    obtain ⟨l,h⟩ := hd
    simp only [endpoints,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [possible,List.mem_append]
    by_cases eq : e=u
    · subst u
      have ll : l<p := by by_contra! he;exact (not_lt_of_ge (Nat.pow_le_pow_left he e)) (ok.1.1.trans_lt low)
      have hh : p≤h := by by_contra! he;exact (not_lt_of_ge (Nat.pow_le_pow_left he e)) (high.trans_lt ok.1.2)
      apply Or.inl
      apply List.mem_map.mpr
      exact ⟨p,List.mem_filter.mpr ⟨by rw [List.mem_range'_1];omega,sieve_prime hp⟩,rfl⟩
    · exact Or.inr (ih _ (by omega) ok.2)

private def span (A B : ℕ) := ∀ a b : ℕ,A≤a → a<B → (∀ z∈Ioc a b,¬z.Prime) →
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a

private theorem combine {A B C : ℕ} (left : span A B) (right : span B C) : span A C := by
  intro a b ha hc gap
  by_cases h : a<B
  · exact left a b ha h gap
  · exact right a b (le_of_not_gt h) hc gap

private def windowCheck (A B : ℕ) (C : List PrimeCert) (rows : List (ℕ×ℕ)) :=
  decide (B∈C.map PrimeCert.p) && endpoints A B 2 rows &&
    verify B A (C.map PrimeCert.p) ((possible 2 rows).insertionSort (fun i j=>i.1≤j.1))

private theorem window (A B : ℕ) (C : List PrimeCert) (rows : List (ℕ×ℕ)) (valid : C.all PrimeCert.valid=true)
    (ok : windowCheck A B C rows=true) : span A B := by
  intro a b ha ab gap
  simp only [windowCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have primes (p : ℕ) (hp : p∈C.map PrimeCert.p) : p.Prime := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    exact w.sound (List.all_eq_true.mp valid w hw)
  have bel : b<B := lt_of_not_ge (fun h=>gap B (mem_Ioc.mpr ⟨ab,h⟩) (primes B ok.1.1))
  let r := fun i j : ℕ×ℕ=>i.1≤j.1
  letI : IsTrans _ r := ⟨fun _ _ _=>le_trans⟩
  letI : Std.Total r := ⟨fun a b=>le_total a.1 b.1⟩
  apply sound ab gap A (C.map PrimeCert.p) _ primes ha (List.pairwise_insertionSort r _) _ ok.2
  intro n hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  obtain ⟨p,u,pr,hu,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  have two : 2≤u := by
    by_contra! h
    have eq : u=1 := by omega
    rw [eq,pow_one] at hi;exact gap _ hi pr
  rw [pr.pow_minFac hu.ne']
  exact (List.mem_insertionSort _).mpr
    (possible_mem pr (ha.trans_lt (mem_Ioc.mp hi).1) ((mem_Ioc.mp hi).2.trans bel.le) 2 rows two ok.1.2)

private def C0 : List PrimeCert := [
  ⟨79,3,[2,3,13]⟩,
  ⟨113,3,[2,2,2,2,7]⟩,
  ⟨167,5,[2,83]⟩,
  ⟨283,3,[2,3,47]⟩,
  ⟨359,7,[2,179]⟩,
  ⟨523,2,[2,3,3,29]⟩,
  ⟨829,2,[2,2,3,3,23]⟩,
  ⟨953,3,[2,2,2,7,17]⟩,
  ⟨1361,3,[2,2,2,2,5,17]⟩,
  ⟨1669,2,[2,2,3,139]⟩,
  ⟨1847,5,[2,13,71]⟩,
  ⟨2179,7,[2,3,3,11,11]⟩,
  ⟨2399,11,[2,11,109]⟩,
  ⟨3469,2,[2,2,3,17,17]⟩,
  ⟨3719,7,[2,11,13,13]⟩,
  ⟨4483,2,[2,3,3,3,83]⟩,
  ⟨5023,3,[2,3,3,3,3,31]⟩,
  ⟨5281,7,[2,2,2,2,2,3,5,11]⟩,
  ⟨6229,2,[2,2,3,3,173]⟩,
  ⟨6883,2,[2,3,31,37]⟩,
  ⟨7919,7,[2,37,107]⟩,
  ⟨9397,2,[2,2,3,3,3,3,29]⟩,
  ⟨10193,3,[2,2,2,2,7,7,13]⟩,
  ⟨10601,3,[2,2,2,5,5,53]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C0_ok : C0.all PrimeCert.valid=true := by decide +kernel

private def rows0 : List (ℕ×ℕ) := [(5,102),(3,21),(2,10),(2,6),(1,4),(1,3),(1,3),(1,2),(1,2),(1,2),(1,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W0 : span 32 10601 := window 32 10601 C0 rows0 C0_ok (by decide +kernel)

private def C1 : List PrimeCert := [
  ⟨11447,5,[2,59,97]⟩,
  ⟨11833,5,[2,2,2,3,17,29]⟩,
  ⟨12739,2,[2,3,11,193]⟩,
  ⟨16111,7,[2,3,3,5,179]⟩,
  ⟨17137,5,[2,2,2,2,3,3,7,17]⟩,
  ⟨18749,2,[2,2,43,109]⟩,
  ⟨19301,2,[2,2,5,5,193]⟩,
  ⟨22193,3,[2,2,2,2,19,73]⟩,
  ⟨22777,7,[2,2,2,3,13,73]⟩,
  ⟨24611,13,[2,5,23,107]⟩,
  ⟨26561,3,[2,2,2,2,2,2,5,83]⟩,
  ⟨27847,6,[2,3,3,7,13,17]⟩,
  ⟨29761,17,[2,2,2,2,2,2,3,5,31]⟩,
  ⟨32029,2,[2,2,3,17,157]⟩,
  ⟨32719,3,[2,3,7,19,41]⟩,
  ⟨36479,7,[2,13,23,61]⟩,
  ⟨37201,7,[2,2,2,2,3,5,5,31]⟩,
  ⟨38767,5,[2,3,7,13,71]⟩,
  ⟨39563,2,[2,131,151]⟩,
  ⟨44507,2,[2,7,11,17,17]⟩,
  ⟨49727,5,[2,23,23,47]⟩,
  ⟨51521,3,[2,2,2,2,2,2,5,7,23]⟩,
  ⟨52433,3,[2,2,2,2,29,113]⟩,
  ⟨54251,2,[2,5,5,5,7,31]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C1_ok : C1.all PrimeCert.valid=true := by decide +kernel

private def rows1 : List (ℕ×ℕ) := [(102,232),(21,37),(10,15),(6,8),(4,6),(3,4),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(1,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W1 : span 10601 54251 := window 10601 54251 C1 rows1 C1_ok (by decide +kernel)

private def C2 : List PrimeCert := [
  ⟨57097,7,[2,2,2,3,3,13,61]⟩,
  ⟨58073,5,[2,2,2,7,17,61]⟩,
  ⟨62989,2,[2,2,3,29,181]⟩,
  ⟨66041,3,[2,2,2,5,13,127]⟩,
  ⟨69143,5,[2,181,191]⟩,
  ⟨72353,3,[2,2,2,2,2,7,17,19]⟩,
  ⟨73433,3,[2,2,2,67,137]⟩,
  ⟨76651,3,[2,3,5,5,7,73]⟩,
  ⟨78893,2,[2,2,11,11,163]⟩,
  ⟨80071,3,[2,3,5,17,157]⟩,
  ⟨85751,14,[2,5,5,5,7,7,7]⟩,
  ⟨94201,11,[2,2,2,3,5,5,157]⟩,
  ⟨96697,7,[2,2,2,3,3,17,79]⟩,
  ⟨97967,5,[2,11,61,73]⟩,
  ⟨100393,5,[2,2,2,3,47,89]⟩,
  ⟨109537,5,[2,2,2,2,2,3,7,163]⟩,
  ⟨113539,2,[2,3,127,149]⟩,
  ⟨120401,3,[2,2,2,2,5,5,7,43]⟩,
  ⟨121789,6,[2,2,3,3,17,199]⟩,
  ⟨124601,3,[2,2,2,5,5,7,89]⟩,
  ⟨128873,3,[2,2,2,89,181]⟩,
  ⟨134681,3,[2,2,2,5,7,13,37]⟩,
  ⟨139123,2,[2,3,3,59,131]⟩,
  ⟨143617,5,[2,2,2,2,2,2,2,2,3,11,17]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C2_ok : C2.all PrimeCert.valid=true := by decide +kernel

private def rows2 : List (ℕ×ℕ) := [(232,378),(37,52),(15,19),(8,10),(6,7),(4,5),(3,4),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W2 : span 54251 143617 := window 54251 143617 C2 rows2 C2_ok (by decide +kernel)

private def C3 : List PrimeCert := [
  ⟨146681,3,[2,2,2,5,19,193]⟩,
  ⟨151303,3,[2,3,151,167]⟩,
  ⟨157561,11,[2,2,2,3,5,13,101]⟩,
  ⟨160753,5,[2,2,2,2,3,17,197]⟩,
  ⟨167119,3,[2,3,7,23,173]⟩,
  ⟨175523,2,[2,19,31,149]⟩,
  ⟨177217,5,[2,2,2,2,2,2,3,13,71]⟩,
  ⟨185753,3,[2,2,2,7,31,107]⟩,
  ⟨187441,13,[2,2,2,2,3,5,11,71]⟩,
  ⟨192697,5,[2,2,2,3,7,31,37]⟩,
  ⟨196201,7,[2,2,2,3,3,5,5,109]⟩,
  ⟨201589,2,[2,2,3,107,157]⟩,
  ⟨208657,5,[2,2,2,2,3,3,3,3,7,23]⟩,
  ⟨212501,2,[2,2,5,5,5,5,5,17]⟩,
  ⟨214177,5,[2,2,2,2,2,3,23,97]⟩,
  ⟨218081,6,[2,2,2,2,2,5,29,47]⟩,
  ⟨229409,3,[2,2,2,2,2,67,107]⟩,
  ⟨237163,2,[2,3,29,29,47]⟩,
  ⟨241027,2,[2,3,17,17,139]⟩,
  ⟨248971,7,[2,3,5,43,193]⟩,
  ⟨252949,2,[2,2,3,107,197]⟩,
  ⟨259009,17,[2,2,2,2,2,2,3,19,71]⟩,
  ⟨271363,2,[2,3,7,7,13,71]⟩,
  ⟨273313,7,[2,2,2,2,2,3,3,13,73]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C3_ok : C3.all PrimeCert.valid=true := by decide +kernel

private def rows3 : List (ℕ×ℕ) := [(378,522),(52,64),(19,22),(10,12),(7,8),(5,5),(4,4),(3,4),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W3 : span 143617 273313 := window 143617 273313 C3 rows3 C3_ok (by decide +kernel)

private def C4 : List PrimeCert := [
  ⟨292601,3,[2,2,2,5,5,7,11,19]⟩,
  ⟨299137,5,[2,2,2,2,2,2,2,3,19,41]⟩,
  ⟨310129,11,[2,2,2,2,3,7,13,71]⟩,
  ⟨316801,31,[2,2,2,2,2,2,2,3,3,5,5,11]⟩,
  ⟨323647,3,[2,3,17,19,167]⟩,
  ⟨325993,10,[2,2,2,3,17,17,47]⟩,
  ⟨332921,6,[2,2,2,5,7,29,41]⟩,
  ⟨344269,2,[2,2,3,3,73,131]⟩,
  ⟨351551,7,[2,5,5,79,89]⟩,
  ⟨358793,3,[2,2,2,7,43,149]⟩,
  ⟨361001,3,[2,2,2,5,5,5,19,19]⟩,
  ⟨368369,3,[2,2,2,2,7,11,13,23]⟩,
  ⟨375761,12,[2,2,2,2,5,7,11,61]⟩,
  ⟨380641,17,[2,2,2,2,2,3,5,13,61]⟩,
  ⟨383147,2,[2,17,59,191]⟩,
  ⟨398143,3,[2,3,3,3,73,101]⟩,
  ⟨410857,5,[2,2,2,3,17,19,53]⟩,
  ⟨413293,2,[2,2,3,11,31,101]⟩,
  ⟨418601,3,[2,2,2,5,5,7,13,23]⟩,
  ⟨426401,3,[2,2,2,2,2,5,5,13,41]⟩,
  ⟨434249,3,[2,2,2,17,31,103]⟩,
  ⟨436913,3,[2,2,2,2,7,47,83]⟩,
  ⟨452923,2,[2,3,19,29,137]⟩,
  ⟨458239,3,[2,3,11,53,131]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C4_ok : C4.all PrimeCert.valid=true := by decide +kernel

private def rows4 : List (ℕ×ℕ) := [(522,676),(64,77),(22,26),(12,13),(8,8),(5,6),(4,5),(4,4),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W4 : span 273313 458239 := window 273313 458239 C4 rows4 C4_ok (by decide +kernel)

private def C5 : List PrimeCert := [
  ⟨466441,7,[2,2,2,3,5,13,13,23]⟩,
  ⟨477361,14,[2,2,2,2,3,3,3,5,13,17]⟩,
  ⟨491261,2,[2,2,5,7,11,11,29]⟩,
  ⟨502633,7,[2,2,2,3,3,3,13,179]⟩,
  ⟨516907,14,[2,3,3,13,47,47]⟩,
  ⟨528433,5,[2,2,2,2,3,101,109]⟩,
  ⟨537281,6,[2,2,2,2,2,2,5,23,73]⟩,
  ⟨546101,2,[2,2,5,5,43,127]⟩,
  ⟨552001,11,[2,2,2,2,2,2,3,5,5,5,23]⟩,
  ⟨563881,14,[2,2,2,3,5,37,127]⟩,
  ⟨572909,2,[2,2,7,7,37,79]⟩,
  ⟨578957,2,[2,2,7,23,29,31]⟩,
  ⟨591319,3,[2,3,3,7,13,19,19]⟩,
  ⟨597521,12,[2,2,2,2,5,7,11,97]⟩,
  ⟨619273,5,[2,2,2,3,3,3,47,61]⟩,
  ⟨634943,7,[2,7,7,11,19,31]⟩,
  ⟨654413,2,[2,2,11,107,139]⟩,
  ⟨657661,2,[2,2,3,5,97,113]⟩,
  ⟨674017,5,[2,2,2,2,2,3,7,17,59]⟩,
  ⟨677323,2,[2,3,3,3,3,37,113]⟩,
  ⟨683911,7,[2,3,3,3,5,17,149]⟩,
  ⟨687233,5,[2,2,2,2,2,2,2,7,13,59]⟩,
  ⟨703903,5,[2,3,17,67,103]⟩,
  ⟨707131,15,[2,3,3,3,3,3,3,5,97]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C5_ok : C5.all PrimeCert.valid=true := by decide +kernel

private def rows5 : List (ℕ×ℕ) := [(676,840),(77,89),(26,28),(13,14),(8,9),(6,6),(5,5),(4,4),(3,3),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W5 : span 458239 707131 := window 458239 707131 C5 rows5 C5_ok (by decide +kernel)

private def C6 : List PrimeCert := [
  ⟨734401,7,[2,2,2,2,2,2,3,3,3,5,5,17]⟩,
  ⟨737857,11,[2,2,2,2,2,2,3,3,3,7,61]⟩,
  ⟨744721,33,[2,2,2,2,3,5,29,107]⟩,
  ⟨769081,19,[2,2,2,3,5,13,17,29]⟩,
  ⟨775861,6,[2,2,3,5,67,193]⟩,
  ⟨779663,5,[2,13,157,191]⟩,
  ⟨786707,2,[2,59,59,113]⟩,
  ⟨822361,19,[2,2,2,3,5,7,11,89]⟩,
  ⟨829841,6,[2,2,2,2,5,11,23,41]⟩,
  ⟨844469,2,[2,2,23,67,137]⟩,
  ⟨862921,7,[2,2,2,3,3,3,5,17,47]⟩,
  ⟨877567,5,[2,3,37,59,67]⟩,
  ⟨885473,3,[2,2,2,2,2,7,59,67]⟩,
  ⟨896587,5,[2,3,23,73,89]⟩,
  ⟨908129,3,[2,2,2,2,2,13,37,59]⟩,
  ⟨923441,6,[2,2,2,2,5,7,17,97]⟩,
  ⟨942787,2,[2,3,3,3,13,17,79]⟩,
  ⟨954451,2,[2,3,3,3,5,5,7,101]⟩,
  ⟨966241,23,[2,2,2,2,2,3,3,5,11,61]⟩,
  ⟨982057,5,[2,2,2,3,17,29,83]⟩,
  ⟨993851,2,[2,5,5,11,13,139]⟩,
  ⟨1018021,10,[2,2,3,5,19,19,47]⟩,
  ⟨1025917,6,[2,2,3,17,47,107]⟩,
  ⟨1038337,5,[2,2,2,2,2,2,2,2,2,2,2,3,13,13]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C6_ok : C6.all PrimeCert.valid=true := by decide +kernel

private def rows6 : List (ℕ×ℕ) := [(840,1018),(89,101),(28,31),(14,15),(9,10),(6,7),(5,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W6 : span 707131 1038337 := window 707131 1038337 C6 rows6 C6_ok (by decide +kernel)

private def C7 : List PrimeCert := [
  ⟨1042369,7,[2,2,2,2,2,2,3,61,89]⟩,
  ⟨1062913,5,[2,2,2,2,2,2,2,2,2,2,2,3,173]⟩,
  ⟨1066721,7,[2,2,2,2,2,5,59,113]⟩,
  ⟨1079417,3,[2,2,2,13,97,107]⟩,
  ⟨1100377,7,[2,2,2,3,3,17,29,31]⟩,
  ⟨1104599,11,[2,11,23,37,59]⟩,
  ⟨1125713,3,[2,2,2,2,7,19,23,23]⟩,
  ⟨1129957,5,[2,2,3,17,29,191]⟩,
  ⟨1142737,10,[2,2,2,2,3,7,19,179]⟩,
  ⟨1181501,2,[2,2,5,5,5,17,139]⟩,
  ⟨1190149,2,[2,2,3,41,41,59]⟩,
  ⟨1194601,13,[2,2,2,3,5,5,11,181]⟩,
  ⟨1203361,7,[2,2,2,2,2,3,5,23,109]⟩,
  ⟨1216601,6,[2,2,2,5,5,7,11,79]⟩,
  ⟨1229873,3,[2,2,2,2,7,79,139]⟩,
  ⟨1247621,2,[2,2,5,11,53,107]⟩,
  ⟨1261081,14,[2,2,2,3,3,5,31,113]⟩,
  ⟨1274401,13,[2,2,2,2,2,3,3,3,5,5,59]⟩,
  ⟨1324753,5,[2,2,2,2,3,11,13,193]⟩,
  ⟨1329241,17,[2,2,2,3,5,11,19,53]⟩,
  ⟨1352521,29,[2,2,2,3,3,5,13,17,17]⟩,
  ⟨1371217,5,[2,2,2,2,3,7,7,11,53]⟩,
  ⟨1394753,3,[2,2,2,2,2,2,19,31,37]⟩,
  ⟨1408961,3,[2,2,2,2,2,2,5,7,17,37]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C7_ok : C7.all PrimeCert.valid=true := by decide +kernel

private def rows7 : List (ℕ×ℕ) := [(1018,1186),(101,112),(31,34),(15,16),(10,10),(7,7),(5,5),(4,4),(3,4),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W7 : span 1038337 1408961 := window 1038337 1408961 C7 rows7 C7_ok (by decide +kernel)

private def C8 : List PrimeCert := [
  ⟨1423129,13,[2,2,2,3,7,43,197]⟩,
  ⟨1442377,5,[2,2,2,3,3,13,23,67]⟩,
  ⟨1471361,3,[2,2,2,2,2,2,2,5,11,11,19]⟩,
  ⟨1481047,3,[2,3,7,179,197]⟩,
  ⟨1495561,38,[2,2,2,3,5,11,11,103]⟩,
  ⟨1510393,5,[2,2,2,3,13,47,103]⟩,
  ⟨1515281,3,[2,2,2,2,5,13,31,47]⟩,
  ⟨1529933,2,[2,2,17,149,151]⟩,
  ⟨1559969,3,[2,2,2,2,2,29,41,41]⟩,
  ⟨1585013,2,[2,2,11,13,17,163]⟩,
  ⟨1630721,3,[2,2,2,2,2,2,2,2,2,5,7,7,13]⟩,
  ⟨1635817,15,[2,2,2,3,7,7,13,107]⟩,
  ⟨1645901,7,[2,2,5,5,109,151]⟩,
  ⟨1661479,3,[2,3,7,13,17,179]⟩,
  ⟨1666393,5,[2,2,2,3,7,7,13,109]⟩,
  ⟨1682101,22,[2,2,3,3,3,5,5,7,89]⟩,
  ⟨1692499,3,[2,3,29,71,137]⟩,
  ⟨1697753,3,[2,2,2,7,7,61,71]⟩,
  ⟨1708169,6,[2,2,2,7,11,47,59]⟩,
  ⟨1739641,11,[2,2,2,3,5,7,19,109]⟩,
  ⟨1744993,5,[2,2,2,2,2,3,3,73,83]⟩,
  ⟨1760881,7,[2,2,2,2,3,5,11,23,29]⟩,
  ⟨1852241,3,[2,2,2,2,5,13,13,137]⟩,
  ⟨1868627,2,[2,47,103,193]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C8_ok : C8.all PrimeCert.valid=true := by decide +kernel

private def rows8 : List (ℕ×ℕ) := [(1186,1366),(112,123),(34,36),(16,17),(10,11),(7,7),(5,6),(4,4),(4,4),(3,3),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W8 : span 1408961 1868627 := window 1408961 1868627 C8 rows8 C8_ok (by decide +kernel)

private def C9 : List PrimeCert := [
  ⟨1884901,11,[2,2,3,5,5,61,103]⟩,
  ⟨1907153,3,[2,2,2,2,13,53,173]⟩,
  ⟨1957187,2,[2,7,11,71,179]⟩,
  ⟨1985257,20,[2,2,2,3,3,3,7,13,101]⟩,
  ⟨2024881,7,[2,2,2,2,3,5,11,13,59]⟩,
  ⟨2036323,2,[2,3,3,29,47,83]⟩,
  ⟨2041957,2,[2,2,3,3,3,7,37,73]⟩,
  ⟨2053211,6,[2,5,23,79,113]⟩,
  ⟨2070641,3,[2,2,2,2,5,11,13,181]⟩,
  ⟨2093801,3,[2,2,2,5,5,19,19,29]⟩,
  ⟨2105203,2,[2,3,11,167,191]⟩,
  ⟨2111129,3,[2,2,2,17,19,19,43]⟩,
  ⟨2128561,11,[2,2,2,2,3,5,7,7,181]⟩,
  ⟨2163761,6,[2,2,2,2,5,17,37,43]⟩,
  ⟨2193313,5,[2,2,2,2,2,3,11,31,67]⟩,
  ⟨2199151,3,[2,3,3,3,3,3,5,5,181]⟩,
  ⟨2211161,3,[2,2,2,5,7,53,149]⟩,
  ⟨2217073,5,[2,2,2,2,3,11,13,17,19]⟩,
  ⟨2229041,3,[2,2,2,2,5,11,17,149]⟩,
  ⟨2246977,10,[2,2,2,2,2,2,3,3,47,83]⟩,
  ⟨2282897,3,[2,2,2,2,7,11,17,109]⟩,
  ⟨2319521,3,[2,2,2,2,2,5,7,19,109]⟩,
  ⟨2343793,5,[2,2,2,2,3,11,23,193]⟩,
  ⟨2380801,7,[2,2,2,2,2,2,2,2,2,2,3,5,5,31]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C9_ok : C9.all PrimeCert.valid=true := by decide +kernel

private def rows9 : List (ℕ×ℕ) := [(1366,1542),(123,133),(36,39),(17,18),(11,11),(7,8),(6,6),(4,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W9 : span 1868627 2380801 := window 1868627 2380801 C9 rows9 C9_ok (by decide +kernel)

private def C10 : List PrimeCert := [
  ⟨2399041,11,[2,2,2,2,2,2,3,3,5,7,7,17]⟩,
  ⟨2411729,6,[2,2,2,2,11,71,193]⟩,
  ⟨2430457,5,[2,2,2,3,7,17,23,37]⟩,
  ⟨2455447,6,[2,3,7,17,19,181]⟩,
  ⟨2467961,3,[2,2,2,5,11,71,79]⟩,
  ⟨2493233,3,[2,2,2,2,7,113,197]⟩,
  ⟨2505631,7,[2,3,5,17,17,17,17]⟩,
  ⟨2550367,3,[2,3,3,3,3,7,13,173]⟩,
  ⟨2563079,7,[2,7,29,59,107]⟩,
  ⟨2582369,3,[2,2,2,2,2,17,47,101]⟩,
  ⟨2588501,3,[2,2,5,5,5,31,167]⟩,
  ⟨2601761,6,[2,2,2,2,2,5,7,23,101]⟩,
  ⟨2620951,3,[2,3,5,5,101,173]⟩,
  ⟨2627561,6,[2,2,2,5,13,31,163]⟩,
  ⟨2647081,7,[2,2,2,3,3,3,3,5,19,43]⟩,
  ⟨2679731,6,[2,5,23,61,191]⟩,
  ⟨2745569,3,[2,2,2,2,2,7,7,17,103]⟩,
  ⟨2765551,12,[2,3,5,5,103,179]⟩,
  ⟨2778673,5,[2,2,2,2,3,13,61,73]⟩,
  ⟨2785451,2,[2,5,5,17,29,113]⟩,
  ⟨2866147,2,[2,3,41,61,191]⟩,
  ⟨2879801,3,[2,2,2,5,5,7,11,11,17]⟩,
  ⟨2886593,3,[2,2,2,2,2,2,23,37,53]⟩,
  ⟨2920633,5,[2,2,2,3,11,13,23,37]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C10_ok : C10.all PrimeCert.valid=true := by decide +kernel

private def rows10 : List (ℕ×ℕ) := [(1542,1708),(133,142),(39,41),(18,19),(11,11),(8,8),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W10 : span 2380801 2920633 := window 2380801 2920633 C10 rows10 C10_ok (by decide +kernel)

private def C11 : List PrimeCert := [
  ⟨2961377,3,[2,2,2,2,2,11,47,179]⟩,
  ⟨2968681,37,[2,2,2,3,5,11,13,173]⟩,
  ⟨3003281,3,[2,2,2,2,5,7,31,173]⟩,
  ⟨3031043,2,[2,7,7,157,197]⟩,
  ⟨3051953,3,[2,2,2,2,53,59,61]⟩,
  ⟨3072481,7,[2,2,2,2,2,3,5,37,173]⟩,
  ⟨3093823,3,[2,3,3,3,23,47,53]⟩,
  ⟨3157577,3,[2,2,2,43,67,137]⟩,
  ⟨3178891,2,[2,3,3,5,11,13,13,19]⟩,
  ⟨3193249,7,[2,2,2,2,2,3,29,31,37]⟩,
  ⟨3200401,19,[2,2,2,2,3,3,5,5,7,127]⟩,
  ⟨3243521,12,[2,2,2,2,2,2,2,2,2,5,7,181]⟩,
  ⟨3279673,5,[2,2,2,3,3,11,41,101]⟩,
  ⟨3323213,2,[2,2,43,139,139]⟩,
  ⟨3352537,7,[2,2,2,3,3,3,11,17,83]⟩,
  ⟨3411361,11,[2,2,2,2,2,3,3,5,23,103]⟩,
  ⟨3442841,3,[2,2,2,5,17,61,83]⟩,
  ⟨3485593,5,[2,2,2,3,3,3,3,3,11,163]⟩,
  ⟨3500443,3,[2,3,3,3,11,71,83]⟩,
  ⟨3508111,15,[2,3,3,3,3,5,61,71]⟩,
  ⟨3523081,37,[2,2,2,3,5,11,17,157]⟩,
  ⟨3530467,3,[2,3,3,3,3,19,31,37]⟩,
  ⟨3568241,3,[2,2,2,2,5,13,47,73]⟩,
  ⟨3613787,2,[2,11,11,109,137]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C11_ok : C11.all PrimeCert.valid=true := by decide +kernel

private def rows11 : List (ℕ×ℕ) := [(1708,1900),(142,153),(41,43),(19,20),(11,12),(8,8),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W11 : span 2920633 3613787 := window 2920633 3613787 C11 rows11 C11_ok (by decide +kernel)

private def C12 : List PrimeCert := [
  ⟨3636361,23,[2,2,2,3,3,3,5,7,13,37]⟩,
  ⟨3659401,71,[2,2,2,3,3,5,5,19,107]⟩,
  ⟨3728713,5,[2,2,2,3,13,17,19,37]⟩,
  ⟨3736351,3,[2,3,3,5,5,19,19,23]⟩,
  ⟨3798593,3,[2,2,2,2,2,2,7,61,139]⟩,
  ⟨3806347,3,[2,3,19,173,193]⟩,
  ⟨3892051,3,[2,3,3,3,3,5,5,31,31]⟩,
  ⟨3916321,7,[2,2,2,2,2,3,5,41,199]⟩,
  ⟨3947971,3,[2,3,5,13,53,191]⟩,
  ⟨3971917,2,[2,2,3,3,3,3,13,23,41]⟩,
  ⟨3987677,2,[2,2,7,11,11,11,107]⟩,
  ⟨3995989,2,[2,2,3,53,61,103]⟩,
  ⟨4011827,2,[2,7,7,13,47,67]⟩,
  ⟨4044041,3,[2,2,2,5,7,11,13,101]⟩,
  ⟨4068241,34,[2,2,2,2,3,5,11,23,67]⟩,
  ⟨4108681,13,[2,2,2,3,3,5,101,113]⟩,
  ⟨4116817,14,[2,2,2,2,3,3,11,23,113]⟩,
  ⟨4157473,14,[2,2,2,2,2,3,11,31,127]⟩,
  ⟨4214761,13,[2,2,2,3,5,11,31,103]⟩,
  ⟨4255577,3,[2,2,2,13,17,29,83]⟩,
  ⟨4280417,3,[2,2,2,2,2,7,97,197]⟩,
  ⟨4330481,6,[2,2,2,2,5,7,11,19,37]⟩,
  ⟨4338811,15,[2,3,3,5,7,71,97]⟩,
  ⟨4355401,11,[2,2,2,3,5,5,7,17,61]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C12_ok : C12.all PrimeCert.valid=true := by decide +kernel

private def rows12 : List (ℕ×ℕ) := [(1900,2086),(153,163),(43,45),(20,21),(12,12),(8,8),(6,6),(5,5),(4,4),(3,4),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W12 : span 3613787 4355401 := window 3613787 4355401 C12 rows12 C12_ok (by decide +kernel)

private def C13 : List PrimeCert := [
  ⟨4363837,5,[2,2,3,23,97,163]⟩,
  ⟨4405697,3,[2,2,2,2,2,2,23,41,73]⟩,
  ⟨4456297,5,[2,2,2,3,3,3,3,13,23,23]⟩,
  ⟨4464721,22,[2,2,2,2,3,3,3,3,5,13,53]⟩,
  ⟨4532581,10,[2,2,3,3,5,13,13,149]⟩,
  ⟨4541153,3,[2,2,2,2,2,7,11,19,97]⟩,
  ⟨4566721,14,[2,2,2,2,2,2,3,5,67,71]⟩,
  ⟨4583857,7,[2,2,2,2,3,29,37,89]⟩,
  ⟨4592321,3,[2,2,2,2,2,2,5,113,127]⟩,
  ⟨4635391,3,[2,3,5,17,61,149]⟩,
  ⟨4669831,3,[2,3,3,5,11,53,89]⟩,
  ⟨4747997,2,[2,2,11,29,61,61]⟩,
  ⟨4853171,2,[2,5,7,19,41,89]⟩,
  ⟨4870081,7,[2,2,2,2,2,2,3,3,5,19,89]⟩,
  ⟨4897153,11,[2,2,2,2,2,2,2,3,3,3,13,109]⟩,
  ⟨4932313,5,[2,2,2,3,7,11,17,157]⟩,
  ⟨5004019,3,[2,3,3,3,3,17,23,79]⟩,
  ⟨5012767,5,[2,3,3,3,3,11,29,97]⟩,
  ⟨5030761,11,[2,2,2,3,5,7,53,113]⟩,
  ⟨5066921,3,[2,2,2,5,19,59,113]⟩,
  ⟨5139109,2,[2,2,3,3,13,79,139]⟩,
  ⟨5148301,2,[2,2,3,5,5,131,131]⟩,
  ⟨5166481,7,[2,2,2,2,3,5,11,19,103]⟩,
  ⟨5202793,13,[2,2,2,3,3,3,3,7,31,37]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C13_ok : C13.all PrimeCert.valid=true := by decide +kernel

private def rows13 : List (ℕ×ℕ) := [(2086,2280),(163,173),(45,47),(21,22),(12,13),(8,9),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W13 : span 4355401 5202793 := window 4355401 5202793 C13 rows13 C13_ok (by decide +kernel)

private def C14 : List PrimeCert := [
  ⟨5230321,13,[2,2,2,2,3,5,19,31,37]⟩,
  ⟨5257591,11,[2,3,5,13,13,17,61]⟩,
  ⟨5276017,5,[2,2,2,2,3,3,3,3,3,23,59]⟩,
  ⟨5331439,3,[2,3,3,7,17,19,131]⟩,
  ⟨5340661,2,[2,2,3,5,13,41,167]⟩,
  ⟨5442751,3,[2,3,3,5,5,5,41,59]⟩,
  ⟨5470909,2,[2,2,3,29,79,199]⟩,
  ⟨5480201,3,[2,2,2,5,5,11,47,53]⟩,
  ⟨5508179,2,[2,13,23,61,151]⟩,
  ⟨5526977,3,[2,2,2,2,2,2,7,13,13,73]⟩,
  ⟨5555401,7,[2,2,2,3,5,5,47,197]⟩,
  ⟨5621617,15,[2,2,2,2,3,3,3,7,11,13,13]⟩,
  ⟨5650081,13,[2,2,2,2,2,3,5,79,149]⟩,
  ⟨5668609,13,[2,2,2,2,2,2,2,2,3,11,11,61]⟩,
  ⟨5678581,2,[2,2,3,5,31,43,71]⟩,
  ⟨5707027,3,[2,3,3,13,29,29,29]⟩,
  ⟨5726293,5,[2,2,3,11,13,47,71]⟩,
  ⟨5755151,29,[2,5,5,31,47,79]⟩,
  ⟨5812823,5,[2,19,19,83,97]⟩,
  ⟨5841587,2,[2,23,29,29,151]⟩,
  ⟨5870881,19,[2,2,2,2,2,3,3,3,3,3,5,151]⟩,
  ⟨5938843,3,[2,3,7,13,73,149]⟩,
  ⟨5958473,3,[2,2,2,13,23,47,53]⟩,
  ⟨5987411,6,[2,5,11,13,53,79]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C14_ok : C14.all PrimeCert.valid=true := by decide +kernel

private def rows14 : List (ℕ×ℕ) := [(2280,2446),(173,181),(47,49),(22,22),(13,13),(9,9),(6,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W14 : span 5202793 5987411 := window 5202793 5987411 C14 rows14 C14_ok (by decide +kernel)

private def C15 : List PrimeCert := [
  ⟨6046613,7,[2,2,11,11,13,31,31]⟩,
  ⟨6085561,7,[2,2,2,3,5,13,47,83]⟩,
  ⟨6115561,29,[2,2,2,3,5,11,41,113]⟩,
  ⟨6135299,2,[2,13,29,79,103]⟩,
  ⟨6265001,3,[2,2,2,5,5,5,5,7,179]⟩,
  ⟨6355247,5,[2,17,41,47,97]⟩,
  ⟨6405901,2,[2,2,3,5,5,131,163]⟩,
  ⟨6446017,5,[2,2,2,2,2,2,3,3,19,19,31]⟩,
  ⟨6466531,3,[2,3,5,7,7,53,83]⟩,
  ⟨6497317,2,[2,2,3,3,7,19,23,59]⟩,
  ⟨6507521,3,[2,2,2,2,2,2,2,2,2,2,5,31,41]⟩,
  ⟨6538211,2,[2,5,7,23,31,131]⟩,
  ⟨6651217,5,[2,2,2,2,3,3,11,13,17,19]⟩,
  ⟨6713051,6,[2,5,5,31,61,71]⟩,
  ⟨6723641,3,[2,2,2,5,7,11,37,59]⟩,
  ⟨6806831,11,[2,5,59,83,139]⟩,
  ⟨6848609,3,[2,2,2,2,2,13,101,163]⟩,
  ⟨6869633,5,[2,2,2,2,2,2,2,7,11,17,41]⟩,
  ⟨6932531,2,[2,5,11,19,31,107]⟩,
  ⟨7006393,5,[2,2,2,3,3,3,163,199]⟩,
  ⟨7059529,17,[2,2,2,3,3,3,7,7,23,29]⟩,
  ⟨7069921,7,[2,2,2,2,2,3,5,11,13,103]⟩,
  ⟨7091449,11,[2,2,2,3,7,13,17,191]⟩,
  ⟨7134233,3,[2,2,2,7,23,29,191]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C15_ok : C15.all PrimeCert.valid=true := by decide +kernel

private def rows15 : List (ℕ×ℕ) := [(2446,2670),(181,192),(49,51),(22,23),(13,13),(9,9),(7,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W15 : span 5987411 7134233 := window 5987411 7134233 C15 rows15 C15_ok (by decide +kernel)

private def C16 : List PrimeCert := [
  ⟨7166321,3,[2,2,2,2,5,7,67,191]⟩,
  ⟨7198481,3,[2,2,2,2,5,17,67,79]⟩,
  ⟨7219801,11,[2,2,2,3,3,3,5,5,7,191]⟩,
  ⟨7230709,10,[2,2,3,3,3,3,3,43,173]⟩,
  ⟨7252169,3,[2,2,2,7,11,61,193]⟩,
  ⟨7284377,3,[2,2,2,11,23,59,61]⟩,
  ⟨7327769,3,[2,2,2,7,19,71,97]⟩,
  ⟨7349497,5,[2,2,2,3,7,11,41,97]⟩,
  ⟨7360123,2,[2,3,7,11,89,179]⟩,
  ⟨7392701,10,[2,2,5,5,7,59,179]⟩,
  ⟨7447361,3,[2,2,2,2,2,2,5,17,37,37]⟩,
  ⟨7458229,2,[2,2,3,3,31,41,163]⟩,
  ⟨7513073,3,[2,2,2,2,7,7,7,37,37]⟩,
  ⟨7556977,5,[2,2,2,2,3,3,3,3,7,7,7,17]⟩,
  ⟨7579001,3,[2,2,2,5,5,5,11,13,53]⟩,
  ⟨7655761,19,[2,2,2,2,3,3,5,7,7,7,31]⟩,
  ⟨7711573,2,[2,2,3,11,11,47,113]⟩,
  ⟨7778431,6,[2,3,3,3,3,3,3,5,11,97]⟩,
  ⟨7789393,5,[2,2,2,2,3,3,3,13,19,73]⟩,
  ⟨7823201,3,[2,2,2,2,2,5,5,7,11,127]⟩,
  ⟨7845329,6,[2,2,2,2,19,131,197]⟩,
  ⟨7856801,3,[2,2,2,2,2,5,5,7,23,61]⟩,
  ⟨7890373,6,[2,2,3,3,3,3,7,7,7,71]⟩,
  ⟨8025713,3,[2,2,2,2,23,113,193]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C16_ok : C16.all PrimeCert.valid=true := by decide +kernel

private def rows16 : List (ℕ×ℕ) := [(2670,2832),(192,200),(51,53),(23,24),(13,14),(9,9),(7,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W16 : span 7134233 8025713 := window 7134233 8025713 C16 rows16 C16_ok (by decide +kernel)

private def C17 : List PrimeCert := [
  ⟨8048101,2,[2,2,3,5,5,139,193]⟩,
  ⟨8082257,3,[2,2,2,2,7,7,13,13,61]⟩,
  ⟨8127937,5,[2,2,2,2,2,2,3,3,103,137]⟩,
  ⟨8161831,6,[2,3,3,3,5,19,37,43]⟩,
  ⟨8184793,5,[2,2,2,3,7,11,43,103]⟩,
  ⟨8288353,5,[2,2,2,2,2,3,3,3,53,181]⟩,
  ⟨8334481,51,[2,2,2,2,3,5,7,11,11,41]⟩,
  ⟨8392561,31,[2,2,2,2,3,5,11,11,17,17]⟩,
  ⟨8426969,6,[2,2,2,11,17,43,131]⟩,
  ⟨8462161,17,[2,2,2,2,3,3,5,7,23,73]⟩,
  ⟨8508881,3,[2,2,2,2,5,31,47,73]⟩,
  ⟨8567281,13,[2,2,2,2,3,3,5,73,163]⟩,
  ⟨8637697,7,[2,2,2,2,2,2,2,2,3,3,23,163]⟩,
  ⟨8718733,2,[2,2,3,3,3,11,41,179]⟩,
  ⟨8743681,13,[2,2,2,2,2,2,2,2,3,3,3,5,11,23]⟩,
  ⟨8779213,5,[2,2,3,3,3,13,13,13,37]⟩,
  ⟨8814851,2,[2,5,5,11,11,31,47]⟩,
  ⟨8826721,11,[2,2,2,2,2,3,5,7,37,71]⟩,
  ⟨8993921,3,[2,2,2,2,2,2,2,5,13,23,47]⟩,
  ⟨9005977,5,[2,2,2,3,3,7,107,167]⟩,
  ⟨9066041,6,[2,2,2,5,19,79,151]⟩,
  ⟨9114337,5,[2,2,2,2,2,3,3,3,7,11,137]⟩,
  ⟨9138433,13,[2,2,2,2,2,2,2,2,3,73,163]⟩,
  ⟨9223187,2,[2,7,47,107,131]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C17_ok : C17.all PrimeCert.valid=true := by decide +kernel

private def rows17 : List (ℕ×ℕ) := [(2832,3036),(200,209),(53,55),(24,24),(14,14),(9,9),(7,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W17 : span 8025713 9223187 := window 8025713 9223187 C17 rows17 C17_ok (by decide +kernel)

private def C18 : List PrimeCert := [
  ⟨9247543,3,[2,3,59,151,173]⟩,
  ⟨9296321,3,[2,2,2,2,2,2,5,11,19,139]⟩,
  ⟨9369649,29,[2,2,2,2,3,3,3,23,23,41]⟩,
  ⟨9406081,7,[2,2,2,2,2,2,2,3,3,5,23,71]⟩,
  ⟨9480043,2,[2,3,3,11,13,29,127]⟩,
  ⟨9504601,11,[2,2,2,3,5,5,7,31,73]⟩,
  ⟨9541801,14,[2,2,2,3,3,3,3,5,5,19,31]⟩,
  ⟨9665833,5,[2,2,2,3,11,19,41,47]⟩,
  ⟨9727303,3,[2,3,13,13,53,181]⟩,
  ⟨9740501,3,[2,2,5,5,5,7,11,11,23]⟩,
  ⟨9840643,3,[2,3,7,23,61,167]⟩,
  ⟨10004387,2,[2,7,53,97,139]⟩,
  ⟨10029421,2,[2,2,3,3,3,3,5,41,151]⟩,
  ⟨10042411,7,[2,3,5,7,17,29,97]⟩,
  ⟨10118681,3,[2,2,2,5,11,13,29,61]⟩,
  ⟨10156819,2,[2,3,7,7,179,193]⟩,
  ⟨10181909,2,[2,2,11,11,109,193]⟩,
  ⟨10258921,29,[2,2,2,3,3,3,5,7,23,59]⟩,
  ⟨10297649,6,[2,2,2,2,17,17,17,131]⟩,
  ⟨10349041,7,[2,2,2,2,3,5,13,31,107]⟩,
  ⟨10374761,3,[2,2,2,5,11,17,19,73]⟩,
  ⟨10426417,10,[2,2,2,2,3,7,7,11,13,31]⟩,
  ⟨10568941,2,[2,2,3,5,19,73,127]⟩,
  ⟨10581793,5,[2,2,2,2,2,3,13,61,139]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C18_ok : C18.all PrimeCert.valid=true := by decide +kernel

private def rows18 : List (ℕ×ℕ) := [(3036,3252),(209,219),(55,57),(24,25),(14,14),(9,10),(7,7),(5,6),(4,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W18 : span 9223187 10581793 := window 9223187 10581793 C18 rows18 C18_ok (by decide +kernel)

private def C19 : List PrimeCert := [
  ⟨10608001,11,[2,2,2,2,2,2,2,3,5,5,5,13,17]⟩,
  ⟨10621063,3,[2,3,3,59,73,137]⟩,
  ⟨10699291,3,[2,3,3,3,3,3,5,7,17,37]⟩,
  ⟨10883357,2,[2,2,11,31,79,101]⟩,
  ⟨10896577,5,[2,2,2,2,2,2,3,19,29,103]⟩,
  ⟨10936243,2,[2,3,3,3,31,47,139]⟩,
  ⟨10975681,7,[2,2,2,2,2,2,3,3,5,37,103]⟩,
  ⟨11015651,2,[2,5,5,29,71,107]⟩,
  ⟨11042201,12,[2,2,2,5,5,13,31,137]⟩,
  ⟨11082193,5,[2,2,2,2,3,11,139,151]⟩,
  ⟨11095459,2,[2,3,11,11,17,29,31]⟩,
  ⟨11175529,19,[2,2,2,3,7,7,13,17,43]⟩,
  ⟨11202179,2,[2,13,29,83,179]⟩,
  ⟨11282753,3,[2,2,2,2,2,2,13,71,191]⟩,
  ⟨11295901,2,[2,2,3,3,5,5,7,11,163]⟩,
  ⟨11363353,10,[2,2,2,3,7,11,11,13,43]⟩,
  ⟨11376769,7,[2,2,2,2,2,2,2,3,13,43,53]⟩,
  ⟨11484929,3,[2,2,2,2,2,2,2,2,7,13,17,29]⟩,
  ⟨11497819,2,[2,3,79,127,191]⟩,
  ⟨11607319,3,[2,3,3,23,23,23,53]⟩,
  ⟨11648561,6,[2,2,2,2,5,7,11,31,61]⟩,
  ⟨11785201,31,[2,2,2,2,3,5,5,7,23,61]⟩,
  ⟨11894977,7,[2,2,2,2,2,2,3,3,107,193]⟩,
  ⟨11950489,7,[2,2,2,3,3,11,79,191]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C19_ok : C19.all PrimeCert.valid=true := by decide +kernel

private def rows19 : List (ℕ×ℕ) := [(3252,3456),(219,228),(57,58),(25,26),(14,15),(10,10),(7,7),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W19 : span 10581793 11950489 := window 10581793 11950489 C19 rows19 C19_ok (by decide +kernel)

private def C20 : List PrimeCert := [
  ⟨11978401,17,[2,2,2,2,2,3,5,5,7,23,31]⟩,
  ⟨11991937,5,[2,2,2,2,2,2,2,3,11,17,167]⟩,
  ⟨12019807,3,[2,3,3,3,41,61,89]⟩,
  ⟨12033881,3,[2,2,2,5,37,47,173]⟩,
  ⟨12187057,5,[2,2,2,2,3,7,19,23,83]⟩,
  ⟨12242561,3,[2,2,2,2,2,2,2,5,11,37,47]⟩,
  ⟨12327041,3,[2,2,2,2,2,2,2,5,11,17,103]⟩,
  ⟨12368071,11,[2,3,3,5,11,13,31,31]⟩,
  ⟨12439237,6,[2,2,3,41,131,193]⟩,
  ⟨12453827,2,[2,7,11,17,67,71]⟩,
  ⟨12481951,3,[2,3,5,5,13,37,173]⟩,
  ⟨12523547,5,[2,7,19,23,23,89]⟩,
  ⟨12538649,3,[2,2,2,67,149,157]⟩,
  ⟨12580993,5,[2,2,2,2,2,2,2,3,3,67,163]⟩,
  ⟨12652109,2,[2,2,7,41,103,107]⟩,
  ⟨12666133,5,[2,2,3,3,3,3,3,83,157]⟩,
  ⟨12751789,2,[2,2,3,7,31,59,83]⟩,
  ⟨12823453,2,[2,2,3,3,29,71,173]⟩,
  ⟨12837101,2,[2,2,5,5,31,41,101]⟩,
  ⟨12909551,13,[2,5,5,19,107,127]⟩,
  ⟨13009921,26,[2,2,2,2,2,2,2,2,2,2,3,5,7,11,11]⟩,
  ⟨13053191,13,[2,5,19,23,29,103]⟩,
  ⟨13082521,29,[2,2,2,3,5,11,11,17,53]⟩,
  ⟨13126121,3,[2,2,2,5,7,7,37,181]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C20_ok : C20.all PrimeCert.valid=true := by decide +kernel

private def rows20 : List (ℕ×ℕ) := [(3456,3622),(228,235),(58,60),(26,26),(15,15),(10,10),(7,7),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W20 : span 11950489 13126121 := window 11950489 13126121 C20 rows20 C20_ok (by decide +kernel)

private def C21 : List PrimeCert := [
  ⟨13184029,18,[2,2,3,3,11,13,13,197]⟩,
  ⟨13227601,11,[2,2,2,2,3,5,5,73,151]⟩,
  ⟨13271311,6,[2,3,3,3,5,13,19,199]⟩,
  ⟨13388201,3,[2,2,2,5,5,7,73,131]⟩,
  ⟨13476233,3,[2,2,2,7,11,131,167]⟩,
  ⟨13489849,11,[2,2,2,3,3,3,19,19,173]⟩,
  ⟨13520249,3,[2,2,2,7,19,97,131]⟩,
  ⟨13623391,3,[2,3,3,3,3,5,11,11,139]⟩,
  ⟨13667777,3,[2,2,2,2,2,2,31,83,83]⟩,
  ⟨13697377,13,[2,2,2,2,2,3,7,11,17,109]⟩,
  ⟨13756403,2,[2,11,41,101,151]⟩,
  ⟨13830623,5,[2,13,13,17,29,83]⟩,
  ⟨13890157,5,[2,2,3,7,17,71,137]⟩,
  ⟨13935197,2,[2,2,11,29,67,163]⟩,
  ⟨13979857,7,[2,2,2,2,3,11,11,29,83]⟩,
  ⟨14144593,10,[2,2,2,2,3,7,11,43,89]⟩,
  ⟨14189569,19,[2,2,2,2,2,2,2,2,2,2,3,31,149]⟩,
  ⟨14205313,5,[2,2,2,2,2,2,2,3,3,11,19,59]⟩,
  ⟨14280757,5,[2,2,3,7,7,149,163]⟩,
  ⟨14386793,3,[2,2,2,7,7,7,7,7,107]⟩,
  ⟨14417111,7,[2,5,89,97,167]⟩,
  ⟨14462761,17,[2,2,2,3,5,13,73,127]⟩,
  ⟨14599873,10,[2,2,2,2,2,2,3,3,3,7,17,71]⟩,
  ⟨14615131,3,[2,3,5,29,107,157]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C21_ok : C21.all PrimeCert.valid=true := by decide +kernel

private def rows21 : List (ℕ×ℕ) := [(3622,3822),(235,244),(60,61),(26,27),(15,15),(10,10),(7,7),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W21 : span 13126121 14615131 := window 13126121 14615131 C21 rows21 C21_ok (by decide +kernel)

private def C22 : List PrimeCert := [
  ⟨14691517,5,[2,2,3,7,29,37,163]⟩,
  ⟨14799397,5,[2,2,3,23,29,43,43]⟩,
  ⟨14830033,5,[2,2,2,2,3,7,19,23,101]⟩,
  ⟨14845489,19,[2,2,2,2,3,7,17,23,113]⟩,
  ⟨14922751,7,[2,3,5,5,5,101,197]⟩,
  ⟨15030823,3,[2,3,17,23,43,149]⟩,
  ⟨15061117,6,[2,2,3,7,17,53,199]⟩,
  ⟨15124097,3,[2,2,2,2,2,2,2,13,61,149]⟩,
  ⟨15264131,2,[2,5,7,17,101,127]⟩,
  ⟨15295681,29,[2,2,2,2,2,2,3,3,5,47,113]⟩,
  ⟨15342841,11,[2,2,2,3,3,5,17,23,109]⟩,
  ⟨15358537,14,[2,2,2,3,3,19,103,109]⟩,
  ⟨15389861,3,[2,2,5,73,83,127]⟩,
  ⟨15436513,5,[2,2,2,2,2,3,3,7,13,19,31]⟩,
  ⟨15452401,14,[2,2,2,2,3,5,5,79,163]⟩,
  ⟨15546961,14,[2,2,2,2,3,3,5,11,13,151]⟩,
  ⟨15578671,19,[2,3,5,19,151,181]⟩,
  ⟨15736867,2,[2,3,17,41,53,71]⟩,
  ⟨15912079,7,[2,3,7,13,151,193]⟩,
  ⟨16007909,2,[2,2,7,7,23,53,67]⟩,
  ⟨16023853,2,[2,2,3,3,3,13,101,113]⟩,
  ⟨16055929,11,[2,2,2,3,3,3,7,7,37,41]⟩,
  ⟨16103881,7,[2,2,2,3,3,3,5,13,31,37]⟩,
  ⟨16152247,3,[2,3,3,11,29,29,97]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C22_ok : C22.all PrimeCert.valid=true := by decide +kernel

private def rows22 : List (ℕ×ℕ) := [(3822,4018),(244,252),(61,63),(27,27),(15,15),(10,10),(7,7),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W22 : span 14615131 16152247 := window 14615131 16152247 C22 rows22 C22_ok (by decide +kernel)

private def C23 : List PrimeCert := [
  ⟨16167299,2,[2,7,23,23,37,59]⟩,
  ⟨16216631,7,[2,5,113,113,127]⟩,
  ⟨16394353,5,[2,2,2,2,3,13,13,43,47]⟩,
  ⟨16410577,5,[2,2,2,2,3,7,13,13,17,17]⟩,
  ⟨16459169,6,[2,2,2,2,2,11,19,23,107]⟩,
  ⟨16589317,2,[2,2,3,61,131,173]⟩,
  ⟨16638001,11,[2,2,2,2,3,5,5,5,47,59]⟩,
  ⟨16736273,3,[2,2,2,2,7,23,73,89]⟩,
  ⟨16752529,29,[2,2,2,2,3,3,3,13,19,157]⟩,
  ⟨16801537,5,[2,2,2,2,2,2,2,2,3,131,167]⟩,
  ⟨16900033,7,[2,2,2,2,2,2,3,23,43,89]⟩,
  ⟨17032049,3,[2,2,2,2,11,29,47,71]⟩,
  ⟨17048281,11,[2,2,2,3,5,17,61,137]⟩,
  ⟨17080897,10,[2,2,2,2,2,2,3,7,71,179]⟩,
  ⟨17131241,3,[2,2,2,5,7,17,59,61]⟩,
  ⟨17247331,14,[2,3,3,3,3,5,107,199]⟩,
  ⟨17280407,5,[2,11,13,23,37,71]⟩,
  ⟨17296753,5,[2,2,2,2,3,11,17,41,47]⟩,
  ⟨17447201,3,[2,2,2,2,2,5,5,113,193]⟩,
  ⟨17648177,3,[2,2,2,2,7,13,17,23,31]⟩,
  ⟨17731741,35,[2,2,3,5,13,127,179]⟩,
  ⟨17782801,47,[2,2,2,2,3,5,5,7,29,73]⟩,
  ⟨17799839,7,[2,7,7,23,53,149]⟩,
  ⟨17884417,5,[2,2,2,2,2,2,2,2,3,11,29,73]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C23_ok : C23.all PrimeCert.valid=true := by decide +kernel

private def rows23 : List (ℕ×ℕ) := [(4018,4228),(252,261),(63,65),(27,28),(15,16),(10,10),(7,8),(6,6),(5,5),(4,4),(3,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W23 : span 16152247 17884417 := window 16152247 17884417 C23 rows23 C23_ok (by decide +kernel)

private def C24 : List PrimeCert := [
  ⟨17901269,2,[2,2,7,7,11,19,19,23]⟩,
  ⟨17985679,21,[2,3,23,47,47,59]⟩,
  ⟨18002447,5,[2,7,11,29,29,139]⟩,
  ⟨18087841,13,[2,2,2,2,2,3,3,3,5,53,79]⟩,
  ⟨18138797,2,[2,2,13,17,17,17,71]⟩,
  ⟨18155413,5,[2,2,3,3,11,19,19,127]⟩,
  ⟨18241103,5,[2,11,17,17,19,151]⟩,
  ⟨18258283,2,[2,3,3,7,7,127,163]⟩,
  ⟨18343931,6,[2,5,11,19,67,131]⟩,
  ⟨18395467,3,[2,3,79,197,197]⟩,
  ⟨18463589,2,[2,2,11,13,13,13,191]⟩,
  ⟨18722311,11,[2,3,5,73,83,103]⟩,
  ⟨18809473,5,[2,2,2,2,2,2,2,3,11,61,73]⟩,
  ⟨18826651,10,[2,3,3,5,5,17,23,107]⟩,
  ⟨18912841,7,[2,2,2,3,5,17,73,127]⟩,
  ⟨18983161,11,[2,2,2,3,3,3,3,3,3,3,5,7,31]⟩,
  ⟨19035481,7,[2,2,2,3,5,41,53,73]⟩,
  ⟨19123081,7,[2,2,2,3,5,37,59,73]⟩,
  ⟨19280761,13,[2,2,2,3,5,31,71,73]⟩,
  ⟨19333441,11,[2,2,2,2,2,2,3,3,5,7,7,137]⟩,
  ⟨19439129,3,[2,2,2,19,19,53,127]⟩,
  ⟨19545049,7,[2,2,2,3,3,43,59,107]⟩,
  ⟨19562401,7,[2,2,2,2,2,3,3,5,5,11,13,19]⟩,
  ⟨19721963,2,[2,13,13,19,37,83]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C24_ok : C24.all PrimeCert.valid=true := by decide +kernel

private def rows24 : List (ℕ×ℕ) := [(4228,4440),(261,270),(65,66),(28,28),(16,16),(10,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W24 : span 17884417 19721963 := window 17884417 19721963 C24 rows24 C24_ok (by decide +kernel)

private def C25 : List PrimeCert := [
  ⟨19775801,3,[2,2,2,5,5,11,89,101]⟩,
  ⟨19810837,2,[2,2,3,3,37,107,139]⟩,
  ⟨19864181,2,[2,2,5,7,23,31,199]⟩,
  ⟨19918081,11,[2,2,2,2,2,2,2,2,3,3,5,7,13,19]⟩,
  ⟨20079109,2,[2,2,3,3,7,17,43,109]⟩,
  ⟨20097169,17,[2,2,2,2,3,7,13,43,107]⟩,
  ⟨20186011,2,[2,3,3,3,3,3,3,3,5,13,71]⟩,
  ⟨20313001,23,[2,2,2,3,3,5,5,5,37,61]⟩,
  ⟨20367001,19,[2,2,2,3,3,5,5,5,31,73]⟩,
  ⟨20403241,14,[2,2,2,3,5,11,13,29,41]⟩,
  ⟨20421337,5,[2,2,2,3,13,29,37,61]⟩,
  ⟨20456983,10,[2,3,3,3,7,13,23,181]⟩,
  ⟨20675201,6,[2,2,2,2,2,2,2,5,5,7,13,71]⟩,
  ⟨20692817,3,[2,2,2,2,67,97,199]⟩,
  ⟨20801971,15,[2,3,3,5,7,7,53,89]⟩,
  ⟨20856961,7,[2,2,2,2,2,2,2,3,3,3,5,17,71]⟩,
  ⟨21002977,5,[2,2,2,2,2,3,3,3,3,3,37,73]⟩,
  ⟨21077201,3,[2,2,2,2,5,5,23,29,79]⟩,
  ⟨21131573,2,[2,2,7,11,19,23,157]⟩,
  ⟨21186523,3,[2,3,3,3,3,7,7,17,157]⟩,
  ⟨21353417,3,[2,2,2,7,7,19,47,61]⟩,
  ⟨21501253,5,[2,2,3,3,53,59,191]⟩,
  ⟨21519721,21,[2,2,2,3,3,5,23,23,113]⟩,
  ⟨21557401,7,[2,2,2,3,5,5,19,31,61]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C25_ok : C25.all PrimeCert.valid=true := by decide +kernel

private def rows25 : List (ℕ×ℕ) := [(4440,4642),(270,278),(66,68),(28,29),(16,16),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W25 : span 19721963 21557401 := window 19721963 21557401 C25 rows25 C25_ok (by decide +kernel)

private def C26 : List PrimeCert := [
  ⟨21613177,5,[2,2,2,3,3,3,13,43,179]⟩,
  ⟨21631777,7,[2,2,2,2,2,3,23,97,101]⟩,
  ⟨21687361,7,[2,2,2,2,2,2,3,5,19,29,41]⟩,
  ⟨21742381,2,[2,2,3,3,5,11,79,139]⟩,
  ⟨21836569,11,[2,2,2,3,13,17,23,179]⟩,
  ⟨21892901,2,[2,2,5,5,37,61,97]⟩,
  ⟨22005127,11,[2,3,3,11,13,83,103]⟩,
  ⟨22117943,5,[2,7,11,31,41,113]⟩,
  ⟨22287761,6,[2,2,2,2,5,11,19,31,43]⟩,
  ⟨22306561,11,[2,2,2,2,2,2,2,2,3,5,37,157]⟩,
  ⟨22363433,3,[2,2,2,7,13,13,17,139]⟩,
  ⟨22401037,5,[2,2,3,3,3,3,7,7,17,83]⟩,
  ⟨22571977,5,[2,2,2,3,7,29,41,113]⟩,
  ⟨22648001,3,[2,2,2,2,2,2,5,5,5,19,149]⟩,
  ⟨22876501,2,[2,2,3,5,5,5,101,151]⟩,
  ⟨22914641,3,[2,2,2,2,5,7,17,29,83]⟩,
  ⟨22934497,7,[2,2,2,2,2,3,13,17,23,47]⟩,
  ⟨22972171,2,[2,3,5,13,13,23,197]⟩,
  ⟨23030281,11,[2,2,2,3,3,5,7,13,19,37]⟩,
  ⟨23048873,3,[2,2,2,7,11,17,31,71]⟩,
  ⟨23164681,19,[2,2,2,3,5,7,11,23,109]⟩,
  ⟨23203337,3,[2,2,2,13,47,47,101]⟩,
  ⟨23337917,2,[2,2,7,7,23,31,167]⟩,
  ⟨23629189,2,[2,2,3,11,23,43,181]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C26_ok : C26.all PrimeCert.valid=true := by decide +kernel

private def rows26 : List (ℕ×ℕ) := [(4642,4860),(278,286),(68,69),(29,29),(16,16),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W26 : span 21557401 23629189 := window 21557401 23629189 C26 rows26 C26_ok (by decide +kernel)

private def C27 : List PrimeCert := [
  ⟨23726561,3,[2,2,2,2,2,5,11,13,17,61]⟩,
  ⟨23785007,7,[2,7,17,37,37,73]⟩,
  ⟨23902009,7,[2,2,2,3,13,13,71,83]⟩,
  ⟨24039317,2,[2,2,7,53,97,167]⟩,
  ⟨24097921,41,[2,2,2,2,2,2,2,3,5,7,11,163]⟩,
  ⟨24195601,14,[2,2,2,2,3,3,5,5,11,13,47]⟩,
  ⟨24314149,2,[2,2,3,3,3,17,17,19,41]⟩,
  ⟨24334213,2,[2,2,3,7,19,79,193]⟩,
  ⟨24373927,3,[2,3,3,3,41,101,109]⟩,
  ⟨24432769,17,[2,2,2,2,2,2,2,3,3,127,167]⟩,
  ⟨24512251,7,[2,3,5,5,5,7,7,23,29]⟩,
  ⟨24571331,10,[2,5,7,37,53,179]⟩,
  ⟨24671081,3,[2,2,2,5,7,17,71,73]⟩,
  ⟨24690881,3,[2,2,2,2,2,2,5,19,31,131]⟩,
  ⟨24729851,2,[2,5,5,59,83,101]⟩,
  ⟨24869701,2,[2,2,3,3,3,5,5,61,151]⟩,
  ⟨24929929,7,[2,2,2,3,3,47,53,139]⟩,
  ⟨24989777,3,[2,2,2,2,7,23,89,109]⟩,
  ⟨25029577,5,[2,2,2,3,3,11,11,13,13,17]⟩,
  ⟨25090001,6,[2,2,2,2,5,5,5,5,13,193]⟩,
  ⟨25109677,2,[2,2,3,3,3,3,3,3,79,109]⟩,
  ⟨25210433,3,[2,2,2,2,2,2,13,157,193]⟩,
  ⟨25230449,3,[2,2,2,2,17,23,37,109]⟩,
  ⟨25391473,10,[2,2,2,2,3,17,29,29,37]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C27_ok : C27.all PrimeCert.valid=true := by decide +kernel

private def rows27 : List (ℕ×ℕ) := [(4860,5038),(286,293),(69,70),(29,30),(16,17),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W27 : span 23629189 25391473 := window 23629189 25391473 C27 rows27 C27_ok (by decide +kernel)

private def C28 : List PrimeCert := [
  ⟨25512251,2,[2,5,5,5,19,41,131]⟩,
  ⟨25593401,3,[2,2,2,5,5,7,101,181]⟩,
  ⟨25775231,11,[2,5,13,17,107,109]⟩,
  ⟨25816471,3,[2,3,5,41,139,151]⟩,
  ⟨25877479,6,[2,3,11,41,73,131]⟩,
  ⟨25999751,7,[2,5,5,5,7,83,179]⟩,
  ⟨26019841,23,[2,2,2,2,2,2,2,2,2,2,2,3,5,7,11,11]⟩,
  ⟨26081249,3,[2,2,2,2,2,41,103,193]⟩,
  ⟨26142631,3,[2,3,5,29,151,199]⟩,
  ⟨26203937,3,[2,2,2,2,2,11,17,29,151]⟩,
  ⟨26491441,26,[2,2,2,2,3,5,17,43,151]⟩,
  ⟨26553097,5,[2,2,2,3,3,3,3,3,3,29,157]⟩,
  ⟨26697841,19,[2,2,2,2,3,5,13,43,199]⟩,
  ⟨26738791,3,[2,3,5,13,17,37,109]⟩,
  ⟨26822017,5,[2,2,2,2,2,2,2,3,3,3,3,13,199]⟩,
  ⟨26925361,13,[2,2,2,2,3,5,7,11,31,47]⟩,
  ⟨27008521,19,[2,2,2,3,5,7,11,37,79]⟩,
  ⟨27132673,10,[2,2,2,2,2,2,2,2,3,7,7,7,103]⟩,
  ⟨27321361,13,[2,2,2,2,3,5,11,79,131]⟩,
  ⟨27363337,5,[2,2,2,3,7,11,13,17,67]⟩,
  ⟨27383789,2,[2,2,19,31,59,197]⟩,
  ⟨27426073,5,[2,2,2,3,31,191,193]⟩,
  ⟨27677833,10,[2,2,2,3,7,13,19,23,29]⟩,
  ⟨27804169,17,[2,2,2,3,3,3,7,7,37,71]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C28_ok : C28.all PrimeCert.valid=true := by decide +kernel

private def rows28 : List (ℕ×ℕ) := [(5038,5272),(293,302),(70,72),(30,30),(17,17),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W28 : span 25391473 27804169 := window 25391473 27804169 C28 rows28 C28_ok (by decide +kernel)

private def C29 : List PrimeCert := [
  ⟨27867353,3,[2,2,2,17,23,59,151]⟩,
  ⟨27888481,14,[2,2,2,2,2,3,3,5,107,181]⟩,
  ⟨28057639,3,[2,3,7,71,97,97]⟩,
  ⟨28121473,5,[2,2,2,2,2,2,2,3,3,3,79,103]⟩,
  ⟨28185121,11,[2,2,2,2,2,3,3,5,23,23,37]⟩,
  ⟨28334209,11,[2,2,2,2,2,2,2,3,7,83,127]⟩,
  ⟨28440791,11,[2,5,7,37,79,139]⟩,
  ⟨28590101,2,[2,2,5,5,7,11,47,79]⟩,
  ⟨28632841,14,[2,2,2,3,5,31,43,179]⟩,
  ⟨28955081,3,[2,2,2,5,7,7,11,17,79]⟩,
  ⟨29019547,2,[2,3,3,3,3,3,29,29,71]⟩,
  ⟨29084387,2,[2,31,53,53,167]⟩,
  ⟨29149193,5,[2,2,2,19,37,71,73]⟩,
  ⟨29235589,2,[2,2,3,83,149,197]⟩,
  ⟨29300441,3,[2,2,2,5,13,29,29,67]⟩,
  ⟨29343133,11,[2,2,3,3,7,13,13,13,53]⟩,
  ⟨29365249,19,[2,2,2,2,2,2,2,2,2,2,3,11,11,79]⟩,
  ⟨29495341,11,[2,2,3,3,3,3,3,3,5,7,17,17]⟩,
  ⟨29560801,19,[2,2,2,2,2,3,5,5,109,113]⟩,
  ⟨29602343,5,[2,7,11,19,67,151]⟩,
  ⟨29626169,3,[2,2,2,11,13,19,29,47]⟩,
  ⟨29690497,5,[2,2,2,2,2,2,2,3,3,3,11,11,71]⟩,
  ⟨29931613,2,[2,2,3,19,43,43,71]⟩,
  ⟨29997521,13,[2,2,2,2,5,7,17,23,137]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C29_ok : C29.all PrimeCert.valid=true := by decide +kernel

private def rows29 : List (ℕ×ℕ) := [(5272,5476),(302,310),(72,74),(30,31),(17,17),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W29 : span 27804169 29997521 := window 27804169 29997521 C29 rows29 C29_ok (by decide +kernel)

private def C30 : List PrimeCert := [
  ⟨30019211,2,[2,5,13,37,79,79]⟩,
  ⟨30062677,6,[2,2,3,7,7,29,41,43]⟩,
  ⟨30260953,5,[2,2,2,3,3,3,3,17,41,67]⟩,
  ⟨30282841,11,[2,2,2,3,3,5,7,61,197]⟩,
  ⟨30326867,2,[2,29,31,101,167]⟩,
  ⟨30459241,11,[2,2,2,3,3,3,3,5,7,17,79]⟩,
  ⟨30481361,3,[2,2,2,2,5,7,13,53,79]⟩,
  ⟨30547609,31,[2,2,2,3,7,13,71,197]⟩,
  ⟨30591749,2,[2,2,11,19,23,37,43]⟩,
  ⟨30880169,3,[2,2,2,11,11,19,23,73]⟩,
  ⟨30946961,3,[2,2,2,2,5,11,11,23,139]⟩,
  ⟨31013401,41,[2,2,2,3,5,5,11,37,127]⟩,
  ⟨31058161,17,[2,2,2,2,3,5,7,7,19,139]⟩,
  ⟨31147201,11,[2,2,2,2,2,2,3,3,3,5,5,7,103]⟩,
  ⟨31258319,7,[2,7,13,41,59,71]⟩,
  ⟨31617251,6,[2,5,5,5,7,7,29,89]⟩,
  ⟨31798201,11,[2,2,2,3,5,5,7,67,113]⟩,
  ⟨31820251,7,[2,3,5,5,5,7,11,19,29]⟩,
  ⟨31888601,7,[2,2,2,5,5,17,83,113]⟩,
  ⟨31932713,5,[2,2,2,7,7,29,53,53]⟩,
  ⟨31956101,12,[2,2,5,5,11,11,19,139]⟩,
  ⟨32001481,13,[2,2,2,3,3,3,3,5,7,17,83]⟩,
  ⟨32023513,10,[2,2,2,3,3,3,3,3,3,17,17,19]⟩,
  ⟨32137081,13,[2,2,2,3,5,31,53,163]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C30_ok : C30.all PrimeCert.valid=true := by decide +kernel

private def rows30 : List (ℕ×ℕ) := [(5476,5668),(310,317),(74,75),(31,31),(17,17),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W30 : span 29997521 32137081 := window 29997521 32137081 C30 rows30 C30_ok (by decide +kernel)

private def C31 : List PrimeCert := [
  ⟨32296321,13,[2,2,2,2,2,2,2,3,3,3,3,5,7,89]⟩,
  ⟨32364499,2,[2,3,17,41,71,109]⟩,
  ⟨32410223,5,[2,13,71,97,181]⟩,
  ⟨32501251,3,[2,3,3,3,3,3,5,5,5,5,107]⟩,
  ⟨32615101,2,[2,2,3,3,5,5,7,31,167]⟩,
  ⟨32683921,11,[2,2,2,2,3,5,23,31,191]⟩,
  ⟨32911657,10,[2,2,2,3,47,163,179]⟩,
  ⟨32958641,3,[2,2,2,2,5,11,13,43,67]⟩,
  ⟨32981759,13,[2,19,29,173,173]⟩,
  ⟨33050863,6,[2,3,3,3,13,23,23,89]⟩,
  ⟨33396833,3,[2,2,2,2,2,7,7,19,19,59]⟩,
  ⟨33443051,2,[2,5,5,67,67,149]⟩,
  ⟨33535013,3,[2,2,7,7,23,43,173]⟩,
  ⟨33650651,2,[2,5,5,11,17,59,61]⟩,
  ⟨33720787,2,[2,3,3,3,3,11,127,149]⟩,
  ⟨33790387,2,[2,3,7,73,103,107]⟩,
  ⟨33883937,3,[2,2,2,2,2,59,131,137]⟩,
  ⟨33953921,3,[2,2,2,2,2,2,2,5,7,11,13,53]⟩,
  ⟨34093841,3,[2,2,2,2,5,11,17,43,53]⟩,
  ⟨34140493,2,[2,2,3,3,19,19,37,71]⟩,
  ⟨34210753,5,[2,2,2,2,2,2,3,23,61,127]⟩,
  ⟨34234177,5,[2,2,2,2,2,2,3,37,61,79]⟩,
  ⟨34304089,11,[2,2,2,3,7,13,113,139]⟩,
  ⟨34350913,10,[2,2,2,2,2,2,3,3,3,103,193]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C31_ok : C31.all PrimeCert.valid=true := by decide +kernel

private def rows31 : List (ℕ×ℕ) := [(5668,5860),(317,325),(75,76),(31,32),(17,18),(11,11),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W31 : span 32137081 34350913 := window 32137081 34350913 C31 rows31 C31_ok (by decide +kernel)

private def C32 : List PrimeCert := [
  ⟨34421609,3,[2,2,2,13,29,101,113]⟩,
  ⟨34444801,14,[2,2,2,2,2,2,2,2,2,3,3,5,5,13,23]⟩,
  ⟨34562089,37,[2,2,2,3,3,11,17,17,151]⟩,
  ⟨34586113,10,[2,2,2,2,2,2,2,2,2,3,11,23,89]⟩,
  ⟨34772519,11,[2,11,83,137,139]⟩,
  ⟨34845361,13,[2,2,2,2,3,5,11,67,197]⟩,
  ⟨35081611,10,[2,3,5,73,83,193]⟩,
  ⟨35128963,3,[2,3,3,11,11,127,127]⟩,
  ⟨35271601,29,[2,2,2,2,3,5,5,7,13,17,19]⟩,
  ⟨35437921,11,[2,2,2,2,2,3,5,7,53,199]⟩,
  ⟨35772241,11,[2,2,2,2,3,5,7,107,199]⟩,
  ⟨35844121,7,[2,2,2,3,3,3,3,5,13,23,37]⟩,
  ⟨36083881,19,[2,2,2,3,3,3,3,5,7,37,43]⟩,
  ⟨36132097,5,[2,2,2,2,2,2,2,2,3,7,11,13,47]⟩,
  ⟨36348551,7,[2,5,5,7,17,41,149]⟩,
  ⟨36445001,11,[2,2,2,5,5,5,5,37,197]⟩,
  ⟨36517837,2,[2,2,3,17,23,43,181]⟩,
  ⟨36565769,3,[2,2,2,23,37,41,131]⟩,
  ⟨36638081,3,[2,2,2,2,2,2,2,5,19,23,131]⟩,
  ⟨36807481,22,[2,2,2,3,3,3,5,173,197]⟩,
  ⟨36880243,2,[2,3,7,7,17,47,157]⟩,
  ⟨36954193,5,[2,2,2,2,3,11,17,23,179]⟩,
  ⟨37075679,11,[2,23,61,73,181]⟩,
  ⟨37100257,14,[2,2,2,2,2,3,17,127,179]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C32_ok : C32.all PrimeCert.valid=true := by decide +kernel

private def rows32 : List (ℕ×ℕ) := [(5860,6090),(325,333),(76,78),(32,32),(18,18),(11,12),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W32 : span 34350913 37100257 := window 34350913 37100257 C32 rows32 C32_ok (by decide +kernel)

private def C33 : List PrimeCert := [
  ⟨37222079,11,[2,17,61,131,137]⟩,
  ⟨37368241,19,[2,2,2,2,3,5,7,13,29,59]⟩,
  ⟨37466551,3,[2,3,3,3,3,5,5,11,29,29]⟩,
  ⟨37588699,2,[2,3,3,3,3,3,3,7,29,127]⟩,
  ⟨37613351,23,[2,5,5,17,17,19,137]⟩,
  ⟨37736329,13,[2,2,2,3,7,17,73,181]⟩,
  ⟨37834721,3,[2,2,2,2,2,5,7,11,37,83]⟩,
  ⟨37982401,13,[2,2,2,2,2,2,3,5,5,41,193]⟩,
  ⟨38104529,3,[2,2,2,2,7,11,157,197]⟩,
  ⟨38402729,3,[2,2,2,7,13,17,29,107]⟩,
  ⟨38427007,3,[2,3,19,19,113,157]⟩,
  ⟨38476481,17,[2,2,2,2,2,2,5,7,89,193]⟩,
  ⟨38576401,7,[2,2,2,2,3,5,5,17,31,61]⟩,
  ⟨38650751,17,[2,5,5,5,19,79,103]⟩,
  ⟨38699657,3,[2,2,2,19,31,43,191]⟩,
  ⟨38799217,5,[2,2,2,2,3,3,3,19,29,163]⟩,
  ⟨39024847,3,[2,3,3,7,31,97,103]⟩,
  ⟨39149653,2,[2,2,3,19,29,31,191]⟩,
  ⟨39224291,10,[2,5,7,41,79,173]⟩,
  ⟨39300241,11,[2,2,2,2,3,5,7,149,157]⟩,
  ⟨39325001,3,[2,2,2,5,5,5,5,5,11,11,13]⟩,
  ⟨39400561,11,[2,2,2,2,3,3,3,5,17,29,37]⟩,
  ⟨39525949,2,[2,2,3,3,3,7,7,7,11,97]⟩,
  ⟨39677321,6,[2,2,2,5,17,19,37,83]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C33_ok : C33.all PrimeCert.valid=true := by decide +kernel

private def rows33 : List (ℕ×ℕ) := [(6090,6298),(333,341),(78,79),(32,33),(18,18),(12,12),(8,8),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W33 : span 37100257 39677321 := window 37100257 39677321 C33 rows33 C33_ok (by decide +kernel)

private def C34 : List PrimeCert := [
  ⟨39702407,5,[2,37,53,53,191]⟩,
  ⟨39828713,5,[2,2,2,7,11,19,41,83]⟩,
  ⟨39903761,3,[2,2,2,2,5,13,17,37,61]⟩,
  ⟨39980081,3,[2,2,2,2,5,7,7,7,31,47]⟩,
  ⟨40055809,14,[2,2,2,2,2,2,2,2,2,2,3,13,17,59]⟩,
  ⟨40157461,2,[2,2,3,3,5,7,7,29,157]⟩,
  ⟨40233553,7,[2,2,2,2,3,43,101,193]⟩,
  ⟨40360577,3,[2,2,2,2,2,2,2,29,83,131]⟩,
  ⟨40435513,7,[2,2,2,3,13,29,41,109]⟩,
  ⟨40462109,2,[2,2,17,53,103,109]⟩,
  ⟨40538681,3,[2,2,2,5,7,7,13,37,43]⟩,
  ⟨40615021,7,[2,2,3,3,3,3,3,5,61,137]⟩,
  ⟨40691593,7,[2,2,2,3,3,3,31,59,103]⟩,
  ⟨40818961,29,[2,2,2,2,3,3,5,7,7,13,89]⟩,
  ⟨40921303,3,[2,3,31,31,47,151]⟩,
  ⟨41229047,5,[2,17,61,103,193]⟩,
  ⟨41305951,3,[2,3,3,3,3,5,5,7,31,47]⟩,
  ⟨41589481,7,[2,2,2,3,5,17,19,29,37]⟩,
  ⟨41614673,3,[2,2,2,2,11,41,73,79]⟩,
  ⟨41847881,3,[2,2,2,5,17,19,41,79]⟩,
  ⟨41899201,19,[2,2,2,2,2,2,3,5,5,7,29,43]⟩,
  ⟨42003329,3,[2,2,2,2,2,2,2,17,97,199]⟩,
  ⟨42133057,5,[2,2,2,2,2,2,3,7,23,29,47]⟩,
  ⟨42523223,5,[2,7,17,29,61,101]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C34_ok : C34.all PrimeCert.valid=true := by decide +kernel

private def rows34 : List (ℕ×ℕ) := [(6298,6520),(341,349),(79,80),(33,33),(18,18),(12,12),(8,8),(6,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W34 : span 39677321 42523223 := window 39677321 42523223 C34 rows34 C34_ok (by decide +kernel)

private def C35 : List PrimeCert := [
  ⟨42626417,3,[2,2,2,2,7,43,53,167]⟩,
  ⟨42862861,2,[2,2,3,3,5,19,83,151]⟩,
  ⟨42915409,17,[2,2,2,2,3,31,151,191]⟩,
  ⟨42941683,2,[2,3,3,7,37,61,151]⟩,
  ⟨43072961,6,[2,2,2,2,2,2,5,7,7,41,67]⟩,
  ⟨43151401,7,[2,2,2,3,3,3,5,5,61,131]⟩,
  ⟨43177429,2,[2,2,3,3,3,7,7,41,199]⟩,
  ⟨43256281,7,[2,2,2,3,5,43,83,101]⟩,
  ⟨43308449,6,[2,2,2,2,2,19,19,23,163]⟩,
  ⟨43546249,11,[2,2,2,3,3,3,3,17,59,67]⟩,
  ⟨43652363,2,[2,13,13,17,71,107]⟩,
  ⟨43811041,31,[2,2,2,2,2,3,5,7,13,17,59]⟩,
  ⟨44049661,13,[2,2,3,5,73,89,113]⟩,
  ⟨44262289,13,[2,2,2,2,3,3,3,3,7,7,17,41]⟩,
  ⟨44342057,6,[2,2,2,11,47,71,151]⟩,
  ⟨44366521,21,[2,2,2,3,5,11,19,29,61]⟩,
  ⟨44528051,6,[2,5,5,7,29,41,107]⟩,
  ⟨44608537,5,[2,2,2,3,3,3,7,163,181]⟩,
  ⟨44741201,3,[2,2,2,2,5,5,7,19,29,29]⟩,
  ⟨44769409,7,[2,2,2,2,2,2,2,3,23,37,137]⟩,
  ⟨44902999,3,[2,3,3,3,3,3,7,67,197]⟩,
  ⟨44930161,7,[2,2,2,2,3,3,3,5,11,31,61]⟩,
  ⟨45010219,2,[2,3,11,23,149,199]⟩,
  ⟨45144881,3,[2,2,2,2,5,11,29,29,61]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C35_ok : C35.all PrimeCert.valid=true := by decide +kernel

private def rows35 : List (ℕ×ℕ) := [(6520,6718),(349,356),(80,81),(33,33),(18,18),(12,12),(8,9),(7,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W35 : span 42523223 45144881 := window 42523223 45144881 C35 rows35 C35_ok (by decide +kernel)

private def C36 : List PrimeCert := [
  ⟨45332899,2,[2,3,13,13,13,19,181]⟩,
  ⟨45386729,3,[2,2,2,23,31,73,109]⟩,
  ⟨45710911,3,[2,3,3,5,7,37,37,53]⟩,
  ⟨45737551,17,[2,3,3,5,5,37,41,67]⟩,
  ⟨45954277,2,[2,2,3,23,31,41,131]⟩,
  ⟨45981937,19,[2,2,2,2,3,3,7,11,11,13,29]⟩,
  ⟨46116611,2,[2,5,19,23,61,173]⟩,
  ⟨46144183,5,[2,3,7,7,31,61,83]⟩,
  ⟨46280461,7,[2,2,3,5,17,17,17,157]⟩,
  ⟨46553263,6,[2,3,7,43,149,173]⟩,
  ⟨46607569,13,[2,2,2,2,3,7,23,37,163]⟩,
  ⟨46634801,3,[2,2,2,2,5,5,23,37,137]⟩,
  ⟨46688401,13,[2,2,2,2,3,3,3,3,5,5,11,131]⟩,
  ⟨46798337,3,[2,2,2,2,2,2,2,2,2,13,79,89]⟩,
  ⟨47018329,22,[2,2,2,3,7,17,101,163]⟩,
  ⟨47100271,7,[2,3,5,7,7,179,179]⟩,
  ⟨47183113,5,[2,2,2,3,3,47,73,191]⟩,
  ⟨47210077,2,[2,2,3,3,23,23,37,67]⟩,
  ⟨47375329,31,[2,2,2,2,2,3,7,11,13,17,29]⟩,
  ⟨47595601,19,[2,2,2,2,3,3,3,3,5,5,13,113]⟩,
  ⟨47706341,2,[2,2,5,11,19,101,113]⟩,
  ⟨47761711,3,[2,3,5,73,113,193]⟩,
  ⟨47844553,31,[2,2,2,3,7,37,43,179]⟩,
  ⟨48260801,6,[2,2,2,2,2,2,5,5,7,31,139]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C36_ok : C36.all PrimeCert.valid=true := by decide +kernel

private def rows36 : List (ℕ×ℕ) := [(6718,6946),(356,364),(81,83),(33,34),(18,19),(12,12),(9,9),(7,7),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W36 : span 45144881 48260801 := window 45144881 48260801 C36 rows36 C36_ok (by decide +kernel)

private def C37 : List PrimeCert := [
  ⟨48288571,2,[2,3,5,11,41,43,83]⟩,
  ⟨48427391,11,[2,5,11,17,19,29,47]⟩,
  ⟨48455497,5,[2,2,2,3,3,3,3,37,43,47]⟩,
  ⟨48537637,5,[2,2,3,7,7,23,37,97]⟩,
  ⟨48594673,5,[2,2,2,2,3,3,7,7,71,97]⟩,
  ⟨48678367,3,[2,3,11,61,107,113]⟩,
  ⟨48761857,5,[2,2,2,2,2,2,2,2,2,2,3,3,11,13,37]⟩,
  ⟨48873857,3,[2,2,2,2,2,2,2,31,109,113]⟩,
  ⟨48957833,3,[2,2,2,7,11,19,47,89]⟩,
  ⟨49013581,6,[2,2,3,5,7,11,103,103]⟩,
  ⟨49181683,2,[2,3,11,23,179,181]⟩,
  ⟨49266257,3,[2,2,2,2,13,41,53,109]⟩,
  ⟨49378363,2,[2,3,11,43,127,137]⟩,
  ⟨49546561,17,[2,2,2,2,2,2,3,5,7,73,101]⟩,
  ⟨49603681,11,[2,2,2,2,2,3,3,5,7,7,19,37]⟩,
  ⟨49800073,10,[2,2,2,3,7,7,17,47,53]⟩,
  ⟨49970119,6,[2,3,11,47,89,181]⟩,
  ⟨50110943,5,[2,7,19,31,59,103]⟩,
  ⟨50452601,14,[2,2,2,5,5,11,17,19,71]⟩,
  ⟨50537761,19,[2,2,2,2,2,3,5,7,13,13,89]⟩,
  ⟨50708561,6,[2,2,2,2,5,7,23,31,127]⟩,
  ⟨50793751,3,[2,3,3,3,5,5,5,5,5,7,43]⟩,
  ⟨50821807,3,[2,3,7,17,17,53,79]⟩,
  ⟨51136633,10,[2,2,2,3,3,43,83,199]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C37_ok : C37.all PrimeCert.valid=true := by decide +kernel

private def rows37 : List (ℕ×ℕ) := [(6946,7150),(364,371),(83,84),(34,34),(19,19),(12,12),(9,9),(7,7),(5,5),(4,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W37 : span 48260801 51136633 := window 48260801 51136633 C37 rows37 C37_ok (by decide +kernel)

private def C38 : List PrimeCert := [
  ⟨51250411,3,[2,3,3,5,17,19,41,43]⟩,
  ⟨51508241,6,[2,2,2,2,5,7,19,47,103]⟩,
  ⟨51652957,2,[2,2,3,139,173,179]⟩,
  ⟨51738961,11,[2,2,2,2,3,5,7,13,23,103]⟩,
  ⟨51939001,17,[2,2,2,3,3,5,5,5,29,199]⟩,
  ⟨51998251,3,[2,3,5,5,5,19,41,89]⟩,
  ⟨52025653,2,[2,2,3,3,3,3,7,7,29,113]⟩,
  ⟨52113953,3,[2,2,2,2,2,11,23,41,157]⟩,
  ⟨52258207,3,[2,3,7,7,11,11,13,113]⟩,
  ⟨52373729,3,[2,2,2,2,2,11,19,41,191]⟩,
  ⟨52460899,2,[2,3,7,79,97,163]⟩,
  ⟨52518649,11,[2,2,2,3,7,13,139,173]⟩,
  ⟨52605953,3,[2,2,2,2,2,2,2,2,2,2,7,41,179]⟩,
  ⟨53041871,14,[2,5,7,17,29,29,53]⟩,
  ⟨53245193,3,[2,2,2,7,11,13,61,109]⟩,
  ⟨53392201,13,[2,2,2,3,5,5,23,53,73]⟩,
  ⟨53420959,3,[2,3,3,3,3,29,83,137]⟩,
  ⟨53596919,19,[2,61,67,79,83]⟩,
  ⟨53742883,2,[2,3,17,41,71,181]⟩,
  ⟨53772727,6,[2,3,7,67,97,197]⟩,
  ⟨54007571,2,[2,5,29,43,61,71]⟩,
  ⟨54036977,5,[2,2,2,2,7,29,127,131]⟩,
  ⟨54301921,13,[2,2,2,2,2,3,5,29,47,83]⟩,
  ⟨54656281,29,[2,2,2,3,3,5,7,23,23,41]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C38_ok : C38.all PrimeCert.valid=true := by decide +kernel

private def rows38 : List (ℕ×ℕ) := [(7150,7392),(371,379),(84,85),(34,35),(19,19),(12,12),(9,9),(7,7),(5,5),(5,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W38 : span 51136633 54656281 := window 51136633 54656281 C38 rows38 C38_ok (by decide +kernel)

private def C39 : List PrimeCert := [
  ⟨54921931,11,[2,3,5,7,23,83,137]⟩,
  ⟨55011841,14,[2,2,2,2,2,2,2,2,2,3,5,13,19,29]⟩,
  ⟨55249067,2,[2,37,43,97,179]⟩,
  ⟨55516777,5,[2,2,2,3,7,47,79,89]⟩,
  ⟨55606657,11,[2,2,2,2,2,2,2,3,7,137,151]⟩,
  ⟨55636411,2,[2,3,5,17,43,43,59]⟩,
  ⟨55905373,2,[2,2,3,3,19,37,47,47]⟩,
  ⟨55965001,46,[2,2,2,3,5,5,5,5,7,13,41]⟩,
  ⟨56055007,6,[2,3,3,7,31,113,127]⟩,
  ⟨56084471,7,[2,5,13,43,79,127]⟩,
  ⟨56233621,2,[2,2,3,3,5,17,17,23,47]⟩,
  ⟨56354689,7,[2,2,2,2,2,2,2,3,3,13,53,71]⟩,
  ⟨56505217,5,[2,2,2,2,2,2,2,3,37,41,97]⟩,
  ⟨56594017,15,[2,2,2,2,2,3,3,37,47,113]⟩,
  ⟨56685703,5,[2,3,19,37,89,151]⟩,
  ⟨56806201,46,[2,2,2,3,3,5,5,11,19,151]⟩,
  ⟨56866507,3,[2,3,19,29,103,167]⟩,
  ⟨56956201,29,[2,2,2,3,5,5,7,71,191]⟩,
  ⟨56987299,2,[2,3,3,17,43,61,71]⟩,
  ⟨57137651,2,[2,5,5,31,191,193]⟩,
  ⟨57168451,3,[2,3,3,3,5,5,17,47,53]⟩,
  ⟨57349811,2,[2,5,7,23,179,199]⟩,
  ⟨57410497,38,[2,2,2,2,2,2,3,3,11,13,17,41]⟩,
  ⟨57501601,7,[2,2,2,2,2,3,5,5,13,19,97]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C39_ok : C39.all PrimeCert.valid=true := by decide +kernel

private def rows39 : List (ℕ×ℕ) := [(7392,7582),(379,385),(85,87),(35,35),(19,19),(12,12),(9,9),(7,7),(5,5),(5,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W39 : span 54656281 57501601 := window 54656281 57501601 C39 rows39 C39_ok (by decide +kernel)

private def C40 : List PrimeCert := [
  ⟨57592739,2,[2,7,7,43,79,173]⟩,
  ⟨57623233,5,[2,2,2,2,2,2,3,29,79,131]⟩,
  ⟨57805487,5,[2,19,19,23,59,59]⟩,
  ⟨57866401,23,[2,2,2,2,2,3,3,3,3,5,5,19,47]⟩,
  ⟨58079113,5,[2,2,2,3,7,7,13,29,131]⟩,
  ⟨58354033,5,[2,2,2,2,3,11,29,37,103]⟩,
  ⟨58414861,10,[2,2,3,3,5,7,7,37,179]⟩,
  ⟨58506317,3,[2,2,11,17,17,43,107]⟩,
  ⟨58812829,6,[2,2,3,19,31,53,157]⟩,
  ⟨58873501,34,[2,2,3,3,3,5,5,5,7,7,89]⟩,
  ⟨58997167,3,[2,3,19,37,71,197]⟩,
  ⟨59088853,5,[2,2,3,3,3,3,3,31,37,53]⟩,
  ⟨59151401,3,[2,2,2,5,5,7,11,23,167]⟩,
  ⟨59274377,5,[2,2,2,7,17,19,29,113]⟩,
  ⟨59335921,17,[2,2,2,2,3,3,5,7,61,193]⟩,
  ⟨59550613,5,[2,2,3,11,37,89,137]⟩,
  ⟨59644301,2,[2,2,5,5,29,131,157]⟩,
  ⟨59706109,2,[2,2,3,3,7,7,11,17,181]⟩,
  ⟨59921501,2,[2,2,5,5,5,37,41,79]⟩,
  ⟨60108707,2,[2,7,23,29,41,157]⟩,
  ⟨60170881,68,[2,2,2,2,2,2,2,3,5,7,11,11,37]⟩,
  ⟨60201857,3,[2,2,2,2,2,2,2,11,11,13,13,23]⟩,
  ⟨60668353,5,[2,2,2,2,2,2,3,3,3,3,3,47,83]⟩,
  ⟨60729829,2,[2,2,3,29,47,47,79]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C40_ok : C40.all PrimeCert.valid=true := by decide +kernel

private def rows40 : List (ℕ×ℕ) := [(7582,7792),(385,393),(87,88),(35,36),(19,19),(12,12),(9,9),(7,7),(5,6),(5,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W40 : span 57501601 60729829 := window 57501601 60729829 C40 rows40 C40_ok (by decide +kernel)

private def C41 : List PrimeCert := [
  ⟨61105171,7,[2,3,5,7,41,47,151]⟩,
  ⟨61198931,2,[2,5,13,59,79,101]⟩,
  ⟨61292801,3,[2,2,2,2,2,2,2,2,5,5,61,157]⟩,
  ⟨61480961,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,5,19,79]⟩,
  ⟨61669441,37,[2,2,2,2,2,2,3,3,5,7,7,19,23]⟩,
  ⟨61887751,3,[2,3,5,5,5,19,43,101]⟩,
  ⟨61983437,2,[2,2,23,37,131,139]⟩,
  ⟨62047121,3,[2,2,2,2,5,31,127,197]⟩,
  ⟨62077573,2,[2,2,3,3,71,149,163]⟩,
  ⟨62141311,6,[2,3,3,3,5,7,7,7,11,61]⟩,
  ⟨62425169,3,[2,2,2,2,13,29,79,131]⟩,
  ⟨62519419,3,[2,3,3,3,13,29,37,83]⟩,
  ⟨62709697,5,[2,2,2,2,2,2,3,3,7,103,151]⟩,
  ⟨62836801,7,[2,2,2,2,2,2,3,5,5,13,19,53]⟩,
  ⟨62932321,19,[2,2,2,2,2,3,3,5,11,29,137]⟩,
  ⟨62995831,3,[2,3,5,19,29,37,103]⟩,
  ⟨63186553,7,[2,2,2,3,3,11,13,17,19,19]⟩,
  ⟨63218321,3,[2,2,2,2,5,11,19,19,199]⟩,
  ⟨63408641,6,[2,2,2,2,2,2,2,2,2,5,17,31,47]⟩,
  ⟨63887653,2,[2,2,3,3,19,23,31,131]⟩,
  ⟨64143889,7,[2,2,2,2,3,101,101,131]⟩,
  ⟨64176001,11,[2,2,2,2,2,2,2,3,5,5,5,7,191]⟩,
  ⟨64271719,3,[2,3,3,3,3,7,19,19,157]⟩,
  ⟨64624993,5,[2,2,2,2,2,3,29,139,167]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C41_ok : C41.all PrimeCert.valid=true := by decide +kernel

private def rows41 : List (ℕ×ℕ) := [(7792,8038),(393,401),(88,89),(36,36),(19,20),(12,13),(9,9),(7,7),(6,6),(5,5),(4,4),(3,3),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W41 : span 60729829 64624993 := window 60729829 64624993 C41 rows41 C41_ok (by decide +kernel)

private def C42 : List PrimeCert := [
  ⟨64849357,5,[2,2,3,3,3,11,13,13,17,19]⟩,
  ⟨64947473,3,[2,2,2,2,19,29,53,139]⟩,
  ⟨65108107,2,[2,3,3,7,43,61,197]⟩,
  ⟨65302249,14,[2,2,2,3,11,11,113,199]⟩,
  ⟨65399351,17,[2,5,5,23,29,37,53]⟩,
  ⟨65431897,7,[2,2,2,3,19,43,47,71]⟩,
  ⟨65496071,11,[2,5,17,17,131,173]⟩,
  ⟨65625421,2,[2,2,3,5,7,37,41,103]⟩,
  ⟨65787749,3,[2,2,13,71,103,173]⟩,
  ⟨65885569,11,[2,2,2,2,2,2,2,3,7,127,193]⟩,
  ⟨65983009,19,[2,2,2,2,2,3,7,7,13,13,83]⟩,
  ⟨66372701,2,[2,2,5,5,19,181,193]⟩,
  ⟨66601351,6,[2,3,3,5,5,47,47,67]⟩,
  ⟨66699229,6,[2,2,3,17,31,53,199]⟩,
  ⟨66764161,23,[2,2,2,2,2,2,2,3,3,5,67,173]⟩,
  ⟨66895841,3,[2,2,2,2,2,5,11,191,199]⟩,
  ⟨67092323,2,[2,11,11,37,59,127]⟩,
  ⟨67387057,10,[2,2,2,2,3,11,23,31,179]⟩,
  ⟨67551301,6,[2,2,3,3,3,5,5,127,197]⟩,
  ⟨67584793,28,[2,2,2,3,11,11,17,37,37]⟩,
  ⟨67749221,2,[2,2,5,7,11,29,37,41]⟩,
  ⟨67781377,5,[2,2,2,2,2,2,2,2,3,3,13,31,73]⟩,
  ⟨67848089,3,[2,2,2,7,11,11,17,19,31]⟩,
  ⟨67946981,2,[2,2,5,149,151,151]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C42_ok : C42.all PrimeCert.valid=true := by decide +kernel

private def rows42 : List (ℕ×ℕ) := [(8038,8242),(401,408),(89,90),(36,36),(20,20),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(3,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(1,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W42 : span 64624993 67946981 := window 64624993 67946981 C42 rows42 C42_ok (by decide +kernel)

private def C43 : List PrimeCert := [
  ⟨68277137,3,[2,2,2,2,29,37,41,97]⟩,
  ⟨68374903,5,[2,3,31,43,83,103]⟩,
  ⟨68442067,3,[2,3,3,7,11,19,23,113]⟩,
  ⟨68674313,3,[2,2,2,7,73,107,157]⟩,
  ⟨68740601,3,[2,2,2,5,5,41,83,101]⟩,
  ⟨68773729,7,[2,2,2,2,2,3,41,101,173]⟩,
  ⟨68840201,3,[2,2,2,5,5,11,13,29,83]⟩,
  ⟨69072589,2,[2,2,3,3,3,3,13,23,23,31]⟩,
  ⟨69172403,2,[2,13,89,167,179]⟩,
  ⟨69371801,3,[2,2,2,5,5,31,67,167]⟩,
  ⟨69772489,7,[2,2,2,3,17,41,43,97]⟩,
  ⟨69939761,3,[2,2,2,2,5,11,19,47,89]⟩,
  ⟨70040081,3,[2,2,2,2,5,11,19,59,71]⟩,
  ⟨70174063,10,[2,3,3,7,17,181,181]⟩,
  ⟨70341241,14,[2,2,2,3,5,17,29,29,41]⟩,
  ⟨70374511,11,[2,3,3,5,47,127,131]⟩,
  ⟨70878727,3,[2,3,3,3,3,3,29,47,107]⟩,
  ⟨70946611,3,[2,3,5,7,7,17,17,167]⟩,
  ⟨71046541,2,[2,2,3,3,5,23,131,131]⟩,
  ⟨71081693,2,[2,2,11,11,17,53,163]⟩,
  ⟨71283389,2,[2,2,11,83,131,149]⟩,
  ⟨71351191,3,[2,3,3,5,43,103,179]⟩,
  ⟨71588161,23,[2,2,2,2,2,2,3,3,5,7,53,67]⟩,
  ⟨71689801,11,[2,2,2,3,5,5,7,13,13,101]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C43_ok : C43.all PrimeCert.valid=true := by decide +kernel

private def rows43 : List (ℕ×ℕ) := [(8242,8466),(408,415),(90,92),(36,37),(20,20),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W43 : span 67946981 71689801 := window 67946981 71689801 C43 rows43 C43_ok (by decide +kernel)

private def C44 : List PrimeCert := [
  ⟨72266783,5,[2,7,23,29,71,109]⟩,
  ⟨72471001,13,[2,2,2,3,5,5,5,7,7,17,29]⟩,
  ⟨72607393,15,[2,2,2,2,2,3,3,11,13,41,43]⟩,
  ⟨72709261,6,[2,2,3,5,13,31,31,97]⟩,
  ⟨72879841,13,[2,2,2,2,2,3,3,5,11,43,107]⟩,
  ⟨72911471,38,[2,5,17,61,79,89]⟩,
  ⟨72982801,21,[2,2,2,2,3,3,5,5,11,19,97]⟩,
  ⟨73324549,2,[2,2,3,3,3,11,11,31,181]⟩,
  ⟨73495973,3,[2,2,11,61,139,197]⟩,
  ⟨73632569,3,[2,2,2,23,23,127,137]⟩,
  ⟨73907969,3,[2,2,2,2,2,2,2,2,31,67,139]⟩,
  ⟨73942681,11,[2,2,2,3,5,7,19,41,113]⟩,
  ⟨74114353,10,[2,2,2,2,3,3,3,3,13,53,83]⟩,
  ⟨74356049,3,[2,2,2,2,13,59,73,83]⟩,
  ⟨74424673,26,[2,2,2,2,2,3,3,7,19,29,67]⟩,
  ⟨74459521,13,[2,2,2,2,2,2,2,3,3,3,5,31,139]⟩,
  ⟨74666593,5,[2,2,2,2,2,3,3,7,7,11,13,37]⟩,
  ⟨74770489,7,[2,2,2,3,3,13,17,37,127]⟩,
  ⟨75047281,43,[2,2,2,2,3,5,7,11,31,131]⟩,
  ⟨75151273,5,[2,2,2,3,7,43,101,103]⟩,
  ⟨75290249,3,[2,2,2,11,43,101,197]⟩,
  ⟨75359701,10,[2,2,3,3,3,5,5,13,19,113]⟩,
  ⟨75498697,5,[2,2,2,3,3,3,7,13,23,167]⟩,
  ⟨75567409,13,[2,2,2,2,3,7,7,19,19,89]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C44_ok : C44.all PrimeCert.valid=true := by decide +kernel

private def rows44 : List (ℕ×ℕ) := [(8466,8692),(415,422),(92,93),(37,37),(20,20),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W44 : span 71689801 75567409 := window 71689801 75567409 C44 rows44 C44_ok (by decide +kernel)

private def C45 : List PrimeCert := [
  ⟨75672577,11,[2,2,2,2,2,2,2,2,2,2,3,3,3,7,17,23]⟩,
  ⟨75811627,2,[2,3,3,3,3,3,3,11,29,163]⟩,
  ⟨75915529,11,[2,2,2,3,13,31,47,167]⟩,
  ⟨76020127,3,[2,3,7,13,37,53,71]⟩,
  ⟨76230281,6,[2,2,2,5,7,7,19,23,89]⟩,
  ⟨76334857,15,[2,2,2,3,13,19,79,163]⟩,
  ⟨76404901,18,[2,2,3,5,5,11,13,13,137]⟩,
  ⟨76509889,17,[2,2,2,2,2,2,3,7,13,29,151]⟩,
  ⟨76614049,13,[2,2,2,2,2,3,3,7,7,61,89]⟩,
  ⟨76754707,3,[2,3,7,29,29,41,53]⟩,
  ⟨77070817,5,[2,2,2,2,2,3,3,41,61,107]⟩,
  ⟨77140897,15,[2,2,2,2,2,3,7,7,23,23,31]⟩,
  ⟨77492521,17,[2,2,2,3,3,5,7,7,23,191]⟩,
  ⟨77562817,5,[2,2,2,2,2,2,3,41,59,167]⟩,
  ⟨77774321,15,[2,2,2,2,5,13,17,53,83]⟩,
  ⟨77809817,3,[2,2,2,7,17,37,47,47]⟩,
  ⟨77986273,11,[2,2,2,2,2,3,7,13,79,113]⟩,
  ⟨78092323,11,[2,3,7,11,17,61,163]⟩,
  ⟨78126907,2,[2,3,11,13,23,37,107]⟩,
  ⟨78304327,3,[2,3,31,73,73,79]⟩,
  ⟨78516901,14,[2,2,3,3,5,5,7,11,11,103]⟩,
  ⟨78552629,2,[2,2,7,11,37,61,113]⟩,
  ⟨78619969,19,[2,2,2,2,2,2,3,3,7,17,31,37]⟩,
  ⟨78978187,2,[2,3,3,3,7,43,43,113]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C45_ok : C45.all PrimeCert.valid=true := by decide +kernel

private def rows45 : List (ℕ×ℕ) := [(8692,8886),(422,429),(93,94),(37,37),(20,20),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W45 : span 75567409 78978187 := window 75567409 78978187 C45 rows45 C45_ok (by decide +kernel)

private def C46 : List PrimeCert := [
  ⟨79084171,2,[2,3,3,5,11,17,37,127]⟩,
  ⟨79619401,17,[2,2,2,3,3,5,5,7,71,89]⟩,
  ⟨79725871,3,[2,3,3,3,3,3,5,7,43,109]⟩,
  ⟨79797901,14,[2,2,3,5,5,7,13,37,79]⟩,
  ⟨79941473,3,[2,2,2,2,2,13,41,43,109]⟩,
  ⟨80119673,3,[2,2,2,23,67,67,97]⟩,
  ⟨80333837,2,[2,2,11,11,11,79,191]⟩,
  ⟨80442881,6,[2,2,2,2,2,2,2,2,2,5,7,67,67]⟩,
  ⟨80478793,5,[2,2,2,3,3,3,67,67,83]⟩,
  ⟨80981573,2,[2,2,7,19,29,29,181]⟩,
  ⟨81017473,5,[2,2,2,2,2,2,2,3,47,67,67]⟩,
  ⟨81125929,7,[2,2,2,3,3,3,13,167,173]⟩,
  ⟨81197807,5,[2,59,59,107,109]⟩,
  ⟨81233881,31,[2,2,2,3,5,7,13,43,173]⟩,
  ⟨81522313,5,[2,2,2,3,19,31,73,79]⟩,
  ⟨81739241,3,[2,2,2,5,11,23,41,197]⟩,
  ⟨81774353,3,[2,2,2,2,11,17,151,181]⟩,
  ⟨81883561,23,[2,2,2,3,5,11,17,41,89]⟩,
  ⟨82065299,2,[2,7,7,89,97,97]⟩,
  ⟨82210241,3,[2,2,2,2,2,2,5,7,7,7,7,107]⟩,
  ⟨82644997,2,[2,2,3,7,61,127,127]⟩,
  ⟨82863973,2,[2,2,3,3,3,3,3,3,157,181]⟩,
  ⟨82973801,3,[2,2,2,5,5,7,13,47,97]⟩,
  ⟨83301457,5,[2,2,2,2,3,7,29,83,103]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C46_ok : C46.all PrimeCert.valid=true := by decide +kernel

private def rows46 : List (ℕ×ℕ) := [(8886,9126),(429,436),(94,95),(37,38),(20,20),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W46 : span 78978187 83301457 := window 78978187 83301457 C46 rows46 C46_ok (by decide +kernel)

private def C47 : List PrimeCert := [
  ⟨83411659,3,[2,3,3,11,43,97,101]⟩,
  ⟨83484389,2,[2,2,13,23,29,29,83]⟩,
  ⟨83740471,3,[2,3,5,11,11,17,23,59]⟩,
  ⟨83850461,2,[2,2,5,17,17,89,163]⟩,
  ⟨83923183,3,[2,3,3,3,7,7,7,23,197]⟩,
  ⟨84143401,17,[2,2,2,3,5,5,11,11,19,61]⟩,
  ⟨84289897,5,[2,2,2,3,3,3,3,3,3,97,149]⟩,
  ⟨84398777,3,[2,2,2,7,7,11,23,23,37]⟩,
  ⟨84621023,5,[2,19,89,131,191]⟩,
  ⟨84694933,5,[2,2,3,3,7,7,7,19,19,19]⟩,
  ⟨84803923,2,[2,3,3,3,3,7,17,53,83]⟩,
  ⟨85026761,3,[2,2,2,5,7,7,13,47,71]⟩,
  ⟨85135681,26,[2,2,2,2,2,2,3,3,5,7,41,103]⟩,
  ⟨85359041,3,[2,2,2,2,2,2,5,13,17,17,71]⟩,
  ⟨85395241,29,[2,2,2,3,3,5,7,7,47,103]⟩,
  ⟨85690991,7,[2,5,7,11,11,67,151]⟩,
  ⟨86061851,2,[2,5,5,7,29,61,139]⟩,
  ⟨86136901,6,[2,2,3,5,5,41,47,149]⟩,
  ⟨86173201,17,[2,2,2,2,3,3,3,5,5,79,101]⟩,
  ⟨86359681,39,[2,2,2,2,2,2,2,3,3,5,11,29,47]⟩,
  ⟨86692609,7,[2,2,2,2,2,2,2,2,3,3,191,197]⟩,
  ⟨86843017,11,[2,2,2,3,3,3,3,13,13,13,61]⟩,
  ⟨86917249,7,[2,2,2,2,2,2,2,3,3,11,19,19,19]⟩,
  ⟨87179401,23,[2,2,2,3,3,5,5,7,11,17,37]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C47_ok : C47.all PrimeCert.valid=true := by decide +kernel

private def rows47 : List (ℕ×ℕ) := [(9126,9336),(436,443),(95,96),(38,38),(20,21),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W47 : span 83301457 87179401 := window 83301457 87179401 C47 rows47 C47_ok (by decide +kernel)

private def C48 : List PrimeCert := [
  ⟨87252859,2,[2,3,3,7,11,11,59,97]⟩,
  ⟨87290383,3,[2,3,23,59,71,151]⟩,
  ⟨87403177,5,[2,2,2,3,3,7,37,43,109]⟩,
  ⟨87814721,3,[2,2,2,2,2,2,5,7,197,199]⟩,
  ⟨87927943,3,[2,3,23,29,127,173]⟩,
  ⟨88190857,11,[2,2,2,3,3,3,3,13,19,19,29]⟩,
  ⟨88303489,33,[2,2,2,2,2,2,2,3,7,7,13,19,19]⟩,
  ⟨88416121,7,[2,2,2,3,5,13,19,19,157]⟩,
  ⟨88604419,2,[2,3,7,23,37,37,67]⟩,
  ⟨88717201,7,[2,2,2,2,3,5,5,11,11,13,47]⟩,
  ⟨88754689,29,[2,2,2,2,2,2,2,2,2,3,3,11,17,103]⟩,
  ⟨88943531,2,[2,5,13,23,151,197]⟩,
  ⟨88981201,34,[2,2,2,2,3,3,3,5,5,7,11,107]⟩,
  ⟨89056189,2,[2,2,3,3,13,37,37,139]⟩,
  ⟨89094497,3,[2,2,2,2,2,19,29,31,163]⟩,
  ⟨89509837,5,[2,2,3,13,13,19,23,101]⟩,
  ⟨89548289,3,[2,2,2,2,2,2,2,2,2,29,37,163]⟩,
  ⟨89623951,3,[2,3,5,5,13,19,41,59]⟩,
  ⟨89736443,2,[2,43,47,149,149]⟩,
  ⟨89850881,11,[2,2,2,2,2,2,2,2,2,2,5,7,23,109]⟩,
  ⟨90079051,2,[2,3,5,5,41,97,151]⟩,
  ⟨90193001,3,[2,2,2,5,5,5,19,47,101]⟩,
  ⟨90459097,5,[2,2,2,3,7,7,13,61,97]⟩,
  ⟨90648559,6,[2,3,3,3,3,7,11,13,13,43]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C48_ok : C48.all PrimeCert.valid=true := by decide +kernel

private def rows48 : List (ℕ×ℕ) := [(9336,9520),(443,449),(96,97),(38,39),(21,21),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W48 : span 87179401 90648559 := window 87179401 90648559 C48 rows48 C48_ok (by decide +kernel)

private def C49 : List PrimeCert := [
  ⟨90877697,3,[2,2,2,2,2,2,2,2,7,13,47,83]⟩,
  ⟨90990901,10,[2,2,3,3,5,5,7,11,13,101]⟩,
  ⟨91142393,3,[2,2,2,11,19,19,19,151]⟩,
  ⟨91221589,6,[2,2,3,3,23,29,29,131]⟩,
  ⟨91910057,3,[2,2,2,7,53,173,179]⟩,
  ⟨92178553,5,[2,2,2,3,149,149,173]⟩,
  ⟨92408941,10,[2,2,3,3,5,13,17,23,101]⟩,
  ⟨92524681,11,[2,2,2,3,3,3,3,3,3,5,19,167]⟩,
  ⟨92601961,17,[2,2,2,3,5,11,31,31,73]⟩,
  ⟨92717461,2,[2,2,3,3,3,3,5,11,11,11,43]⟩,
  ⟨92755801,21,[2,2,2,3,3,3,5,5,89,193]⟩,
  ⟨92987023,5,[2,3,23,67,89,113]⟩,
  ⟨93100591,11,[2,3,3,3,3,3,3,3,3,3,5,11,43]⟩,
  ⟨93333761,7,[2,2,2,2,2,2,2,2,5,13,71,79]⟩,
  ⟨93643819,2,[2,3,19,37,149,149]⟩,
  ⟨93682751,7,[2,5,5,5,7,17,47,67]⟩,
  ⟨93876553,5,[2,2,2,3,3,7,7,11,41,59]⟩,
  ⟨94031801,3,[2,2,2,5,5,37,97,131]⟩,
  ⟨94457551,3,[2,3,5,5,11,19,23,131]⟩,
  ⟨94496371,2,[2,3,5,17,31,43,139]⟩,
  ⟨94731113,3,[2,2,2,7,7,7,19,23,79]⟩,
  ⟨94846753,5,[2,2,2,2,2,3,3,7,7,11,13,47]⟩,
  ⟨94925969,6,[2,2,2,2,23,31,53,157]⟩,
  ⟨95042839,3,[2,3,11,11,31,41,103]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C49_ok : C49.all PrimeCert.valid=true := by decide +kernel

private def rows49 : List (ℕ×ℕ) := [(9520,9748),(449,456),(97,98),(39,39),(21,21),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W49 : span 90648559 95042839 := window 90648559 95042839 C49 rows49 C49_ok (by decide +kernel)

private def C50 : List PrimeCert := [
  ⟨95393741,2,[2,2,5,13,13,13,13,167]⟩,
  ⟨95431939,29,[2,3,7,61,193,193]⟩,
  ⟨95666401,7,[2,2,2,2,2,3,3,3,5,5,43,103]⟩,
  ⟨95783551,3,[2,3,5,5,59,79,137]⟩,
  ⟨95862257,3,[2,2,2,2,7,59,89,163]⟩,
  ⟨96098281,14,[2,2,2,3,5,17,17,17,163]⟩,
  ⟨96255277,5,[2,2,3,13,23,139,193]⟩,
  ⟨96373033,10,[2,2,2,3,7,29,131,151]⟩,
  ⟨96607781,3,[2,2,5,19,31,59,139]⟩,
  ⟨96686929,7,[2,2,2,2,3,3,13,13,29,137]⟩,
  ⟨96805897,5,[2,2,2,3,11,23,107,149]⟩,
  ⟨97042051,2,[2,3,3,3,3,3,5,5,7,7,163]⟩,
  ⟨97160051,2,[2,5,5,13,23,67,97]⟩,
  ⟨97199519,7,[2,13,23,23,37,191]⟩,
  ⟨97435913,6,[2,2,2,7,7,23,101,107]⟩,
  ⟨97673077,2,[2,2,3,3,131,139,149]⟩,
  ⟨97751809,34,[2,2,2,2,2,2,2,2,3,3,7,11,19,29]⟩,
  ⟨98029681,44,[2,2,2,2,3,5,7,23,43,59]⟩,
  ⟨98148569,6,[2,2,2,7,7,37,67,101]⟩,
  ⟨98464841,6,[2,2,2,5,19,23,43,131]⟩,
  ⟨98584579,2,[2,3,3,19,23,83,151]⟩,
  ⟨98624137,7,[2,2,2,3,13,19,127,131]⟩,
  ⟨98823401,3,[2,2,2,5,5,13,191,199]⟩,
  ⟨98982451,7,[2,3,3,5,5,7,7,67,67]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C50_ok : C50.all PrimeCert.valid=true := by decide +kernel

private def rows50 : List (ℕ×ℕ) := [(9748,9948),(456,462),(98,99),(39,39),(21,21),(13,13),(9,9),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W50 : span 95042839 98982451 := window 95042839 98982451 C50 rows50 C50_ok (by decide +kernel)

private def C51 : List PrimeCert := [
  ⟨99340561,7,[2,2,2,2,3,3,3,5,11,37,113]⟩,
  ⟨99460549,2,[2,2,3,3,3,3,11,11,43,59]⟩,
  ⟨100000801,11,[2,2,2,2,2,3,3,5,5,17,19,43]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem C51_ok : C51.all PrimeCert.valid=true := by decide +kernel

private def rows51 : List (ℕ×ℕ) := [(9948,10000),(462,464),(99,100),(39,39),(21,21),(13,13),(9,10),(7,7),(6,6),(5,5),(4,4),(4,4),(3,3),(3,3),(3,3),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem W51 : span 98982451 100000801 := window 98982451 100000801 C51 rows51 C51_ok (by decide +kernel)

private theorem joined : span 32 100000801 := (combine (combine (combine (combine (combine W0 (combine W1 W2)) (combine W3 (combine W4 W5))) (combine (combine W6 (combine W7 W8)) (combine (combine W9 W10) (combine W11 W12)))) (combine (combine (combine W13 (combine W14 W15)) (combine W16 (combine W17 W18))) (combine (combine W19 (combine W20 W21)) (combine (combine W22 W23) (combine W24 W25))))) (combine (combine (combine (combine W26 (combine W27 W28)) (combine W29 (combine W30 W31))) (combine (combine W32 (combine W33 W34)) (combine (combine W35 W36) (combine W37 W38)))) (combine (combine (combine W39 (combine W40 W41)) (combine W42 (combine W43 W44))) (combine (combine W45 (combine W46 W47)) (combine (combine W48 W49) (combine W50 W51))))))

/-- The full prime-gap product inequality up to one hundred million. -/
theorem certified {a b : ℕ} (start : 32≤a) (finish : a≤100000000) (gap : ∀ z∈Ioc a b,¬z.Prime) :
    (∏ x∈(Ioc a b).filter IsPrimePow,x.minFac)<a := joined a b start (by omega) gap

end Erdos458Range

namespace Erdos458Profiles
/-- When the first three reciprocals sum to less than one, these are
exactly the sorted triples admitting an obstructing fourth exponent;
the value is the largest such exponent. -/
private def lastExponent : ℕ → ℕ → ℕ → ℕ
  | 2,3,7 => 42 | 2,3,8 => 24 | 2,3,9 => 18 | 2,3,10 => 15
  | 2,3,11 => 13 | 2,3,12 => 12 | 2,4,5 => 20 | 2,4,6 => 12
  | 2,4,7 => 9 | 2,4,8 => 8 | 2,5,5 => 10 | 2,5,6 => 7
  | 2,6,6 => 6 | 3,3,4 => 12 | 3,3,5 => 7 | 3,3,6 => 6
  | 3,4,4 => 6 | 4,4,4 => 4 | _,_,_ => 0

private theorem nonzero_bound {u v w:ℕ} (h:lastExponent u v w≠0) : u≤4 ∧ v≤6 ∧ w≤12 := by
  unfold lastExponent at h
  split at h <;> omega

private theorem endpoint_table : ∀ (u:Fin 5) (v:Fin 7) (w:Fin 13),
    2≤u.val → u.val≤v.val → v.val≤w.val →
    let S := (1:ℚ)/u.val+1/v.val+1/w.val
    let e := lastExponent u.val v.val w.val
    S<1 → if e=0 then S+1/w.val<1 else 1≤S+1/e ∧ S+1/(e+1)<1 := by decide +kernel

private theorem reciprocal_mono {u v:ℕ} (hu:0<u) (le:u≤v) : (1:ℚ)/v≤1/u :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)

/-- Classify the four-term Egyptian-fraction obstructions without a
bound on any of the four exponents. -/
theorem reciprocal_profiles {u v w z:ℕ} (hu:2≤u) (uv:u≤v) (vw:v≤w) (wz:w≤z) :
    1≤(1:ℚ)/u+1/v+1/w+1/z ↔ 1≤(1:ℚ)/u+1/v+1/w ∨ z≤lastExponent u v w := by
  let S := (1:ℚ)/u+1/v+1/w
  change 1≤S+1/z ↔ 1≤S ∨ _
  by_cases high : 1≤S
  · have h : 0≤(1:ℚ)/z := by positivity
    exact iff_of_true (by linarith) (Or.inl high)
  have sub := lt_of_not_ge high
  rw [or_iff_right high]
  have uz := (uv.trans vw).trans wz
  have small (big:1≤S+1/z) : u≤4 ∧ v≤6 ∧ w≤12 := by
    dsimp only [S] at big sub
    have up := reciprocal_mono (by decide : 0<2) hu
    constructor
    · by_contra! bad
      have h := reciprocal_mono (by decide : 0<5) bad
      linarith only [big,h,reciprocal_mono (by omega : 0<u) uv,
        reciprocal_mono (by omega : 0<u) (uv.trans vw),reciprocal_mono (by omega : 0<u) uz]
    constructor
    · by_contra! bad
      have h := reciprocal_mono (by decide : 0<7) bad
      linarith only [big,up,h,reciprocal_mono (by omega : 0<v) vw,reciprocal_mono (by omega : 0<v) (vw.trans wz)]
    · by_contra! bad
      have v3 : 3≤v := by
        by_contra! lo
        have vu : v=2 := by omega
        have uu : u=2 := by omega
        rw [vu,uu] at sub
        norm_num at sub
        linarith [show 0≤(1:ℚ)/w by positivity]
      linarith only [big,up,reciprocal_mono (by decide : 0<3) v3,
        reciprocal_mono (by decide : 0<13) bad,reciprocal_mono (by omega : 0<w) wz]
  by_cases box : u≤4 ∧ v≤6 ∧ w≤12
  · have check := endpoint_table (⟨u,by omega⟩:Fin 5) (⟨v,by omega⟩:Fin 7) (⟨w,by omega⟩:Fin 13) hu uv vw sub
    change (if lastExponent u v w=0 then S+1/w<1 else
      1≤S+1/(lastExponent u v w) ∧ S+1/(lastExponent u v w+1)<1) at check
    split_ifs at check with empty
    · rw [empty]
      exact iff_of_false (by intro h;linarith only [h,check,reciprocal_mono (by omega : 0<w) wz]) (by omega)
    · constructor
      · intro h
        by_contra! bad
        have lower := reciprocal_mono (Nat.succ_pos (lastExponent u v w)) bad
        push_cast at lower
        linarith only [h,lower,check.2]
      · intro h
        have upper := reciprocal_mono (by omega : 0<z) h
        linarith only [upper,check.1]
  · have empty : lastExponent u v w=0 := by by_contra h;exact box (nonzero_bound h)
    rw [empty]
    exact iff_of_false (fun h=>box (small h)) (by omega)

end Erdos458Profiles


namespace OMA.R_Erdos458_erdos_458_R1_H2_R1

open Finset ArithmeticFunction

/-- The weak prime-between-prime-squares assertion. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 100000000 < p^2 →
  ∃ z : ℕ, z.Prime ∧ p^2 < z ∧ z < q^2

/-- At three prime powers the only question is whether the weight is below one.
At larger multiplicities only weights between 41/42 and one need a separate product bound. -/
def H2 : Prop := ∀ a b : ℕ, a.Prime → (b+1).Prime → 100000000 < a → a ≤ b →
  (∀ n ∈ Ioc a b, ¬ n.Prime) →
  (∀ p q : ℕ, p.Prime → q.Prime → p^2 ∈ Ioc a b → q^2 ∈ Ioc a b → p = q) →
  let S := (Ioc a b).filter IsPrimePow
  let W : ℚ := ∑ n ∈ S, (1:ℚ)/(n.factorization n.minFac)
  3 ≤ S.card → 1805/1806 < W →
    W < 1 ∧ (5 ≤ S.card → a < 2^(if S.card=5 then 3263442 else (2*(S.card+1))^(2^S.card)) →
      (1-(W:ℝ))*Real.log a < Real.log 2 → (∏ n ∈ S, n.minFac) < a)

theorem log_base_product (a b : ℕ) :
    (∑ n ∈ Ioc a b, vonMangoldt n) =
      Real.log ((∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac : ℕ) : ℝ) := by
  push_cast
  rw [Real.log_prod (fun n _ => by exact_mod_cast (Nat.minFac_pos n).ne')]
  simp only [sum_filter, vonMangoldt_apply]

theorem square_obstruction {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpIn : p^2 ∈ Ioc a b) (hqIn : q^2 ∈ Ioc a b) :
    a < ∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac := by
  have hd : p^2 ≠ q^2 := by nlinarith
  have hs : ({p^2,q^2} : Finset ℕ) ⊆ (Ioc a b).filter IsPrimePow := by
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl
    · exact mem_filter.mpr ⟨hpIn, (isPrimePow_nat_iff _).mpr ⟨p,2,hp,by decide,rfl⟩⟩
    · exact mem_filter.mpr ⟨hqIn, (isPrimePow_nat_iff _).mpr ⟨q,2,hq,by decide,rfl⟩⟩
  have hprod := Finset.prod_le_prod_of_subset_of_one_le' (f := Nat.minFac) hs (fun n _ _ => Nat.minFac_pos n)
  rw [Finset.prod_pair hd] at hprod
  simp only [Nat.pow_minFac (by decide : 2 ≠ 0),hp.minFac_eq,hq.minFac_eq] at hprod
  have h := (mem_Ioc.mp hpIn).1
  nlinarith [Nat.mul_le_mul_left p hpq.le]

/-- The prime-square hypothesis is necessary: all prime-gap product bounds together imply it. -/
private theorem between_of_local {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
    (budget : ∀ k : ℕ, let a := Nat.nth Nat.Prime k
      let b := Nat.nth Nat.Prime (k+1)-1
      a<p^2 → (∏ n ∈ (Ioc a b).filter IsPrimePow,n.minFac)<a) :
    ∃ z : ℕ,z.Prime ∧ p^2<z ∧ z<q^2 := by
  let m := Nat.count Nat.Prime (p^2)
  let k := m-1
  let z := Nat.nth Nat.Prime m
  have hi := Nat.infinite_setOfPred_prime
  have h₂ : 2 < p^2 := by nlinarith [hp.two_le]
  have hm : 0 < m := (Nat.lt_nth_iff_count_lt hi).2 (by simpa using h₂)
  have hk : k+1 = m := by dsimp [k]; omega
  have hlow : Nat.nth Nat.Prime k < p^2 :=
    (Nat.lt_nth_iff_count_lt hi).1 (show k < m by dsimp [k]; omega)
  have hz : z.Prime := Nat.nth_mem_of_infinite hi _
  have leZ : p^2 ≤ z := Nat.le_nth_count hi _
  have hlt : p^2 < z := lt_of_le_of_ne leZ (fun e =>
    Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2) (e ▸ hz))
  refine ⟨z,hz,hlt,?_⟩
  by_contra! h
  have qlt : q^2 < z := lt_of_le_of_ne h (fun e =>
    Nat.Prime.not_prime_pow (x := q) (by decide : 2 ≤ 2) (e ▸ hz))
  have hqlo : Nat.nth Nat.Prime k < q^2 := hlow.trans (by nlinarith)
  have obs := square_obstruction hp hq hpq
    (mem_Ioc.mpr ⟨hlow,Nat.le_sub_one_of_lt hlt⟩)
    (mem_Ioc.mpr ⟨hqlo,Nat.le_sub_one_of_lt qlt⟩)
  have B := budget k hlow
  rw [hk] at B
  exact (not_lt_of_ge obs.le) B

theorem prime_between_squares_of_gap_budgets
    (budget : ∀ k : ℕ, let a := Nat.nth Nat.Prime k
      let b := Nat.nth Nat.Prime (k+1) - 1
      (∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac) < a) : ∀ p q : ℕ,p.Prime → q.Prime → p<q →
      ∃ z : ℕ,z.Prime ∧ p^2<z ∧ z<q^2 := by
  intro p q hp hq hpq
  exact between_of_local hp hq hpq (fun k _=>budget k)

private theorem square_unique (h : H1) {a b : ℕ} (beyond : 100000000<a) (hn : ∀ n ∈ Ioc a b, ¬ n.Prime)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h₁ : p^2 ∈ Ioc a b) (h₂ : q^2 ∈ Ioc a b) :
    p = q := by
  have step {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (hij : i < j)
      (hlo : i^2 ∈ Ioc a b) (hhi : j^2 ∈ Ioc a b) : False := by
    obtain ⟨z,hz,l,r⟩ := h i j hi hj hij (beyond.trans (mem_Ioc.mp hlo).1)
    exact hn z (mem_Ioc.mpr ⟨(mem_Ioc.mp hlo).1.trans l, r.le.trans (mem_Ioc.mp hhi).2⟩) hz
  rcases lt_trichotomy p q with l|e|r
  · exact False.elim (step hp hq l h₁ h₂)
  · exact e
  · exact False.elim (step hq hp r h₂ h₁)

private theorem small_gaps (a b : ℕ) (ha : a.Prime) (ha32 : a < 32) (hb : b < 2*a)
    (hn : ∀ n ∈ Ioc a b, ¬ n.Prime) :
    (∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac) < a := by
  have cert : ∀ a : Fin 32, ∀ b : Fin 64, a.val.Prime → b.val < 2*a.val →
      ((Ioc a.val b.val).filter Nat.Prime).card = 0 →
      (∏ n ∈ (Ioc a.val b.val).filter IsPrimePow, n.minFac) < a.val := by
    decide +kernel
  apply cert ⟨a,ha32⟩ ⟨b,by omega⟩ ha hb
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact hn

/-- The full product inequality, including every small gap. -/
theorem budget_through {a b : ℕ} (ha : a.Prime) (within : a≤100000000) (gap : ∀ n∈Ioc a b,¬n.Prime) :
    (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a := by
  by_cases lower : 32≤a
  · exact Erdos458Range.certified lower within gap
  obtain ⟨z,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul a ha.ne_zero
  exact small_gaps a b ha (lt_of_not_ge lower) (lt_of_not_ge (fun h=>gap z (mem_Ioc.mpr ⟨lo,hi.trans h⟩) pr)) gap

/-- The quotient of the two least common multiples is the product of the
prime bases counted once per prime power in the interval. -/
theorem lcm_product {a b : ℕ} (ab : a≤b) :
    Erdos458.lcm_upto b = (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)*Erdos458.lcm_upto a := by
  let P := ∏ n∈(Ioc a b).filter IsPrimePow,n.minFac
  have pp : 0<P := prod_pos (fun n _=>Nat.minFac_pos n)
  have eq (n : ℕ) : Real.log (Erdos458.lcm_upto n:ℝ)=Chebyshev.psi n := (Chebyshev.psi_eq_log_lcmUpto n).symm
  have h : Real.log (Erdos458.lcm_upto b:ℝ) - Real.log (Erdos458.lcm_upto a:ℝ)=Real.log (P:ℝ) := by
    rw [eq,eq,Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast,
      ←sum_Ioc_consecutive _ (Nat.zero_le a) ab,add_sub_cancel_left]
    exact log_base_product a b
  have la : 0<(Erdos458.lcm_upto a:ℝ) := by exact_mod_cast Nat.lcmUpto_pos a
  have lb : 0<(Erdos458.lcm_upto b:ℝ) := by exact_mod_cast Nat.lcmUpto_pos b
  have pos : 0<(P:ℝ) := by exact_mod_cast pp
  have same : (Erdos458.lcm_upto b:ℝ)=(P:ℝ)*Erdos458.lcm_upto a := by
    apply Real.log_injOn_pos lb (mul_pos pos la)
    rw [Real.log_mul pos.ne' la.ne'];linarith
  exact_mod_cast same

/-- Erdős's original least-common-multiple inequality for every prime
starting point at most one hundred million and every prime-free interval. -/
theorem lcm_through {a b : ℕ} (ha : a.Prime) (within : a≤100000000) (ab : a≤b)
    (gap : ∀ z∈Ioc a b,¬z.Prime) :
    Erdos458.lcm_upto b < a*Erdos458.lcm_upto a := by
  rw [lcm_product ab]
  exact Nat.mul_lt_mul_of_pos_right (budget_through ha within gap) (Nat.lcmUpto_pos a)

/-- A prime separates any two prime squares when the smaller base is at most 10,000. -/
theorem between_squares_through {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (inc : p<q) (within : p≤10000) :
    ∃ z : ℕ,z.Prime ∧ p^2<z ∧ z<q^2 := by
  apply between_of_local hp hq inc
  intro k
  let a := Nat.nth Nat.Prime k
  let b := Nat.nth Nat.Prime (k+1)-1
  change a<p^2 → (∏ n∈(Ioc a b).filter IsPrimePow,n.minFac)<a
  intro small
  have hi := Nat.infinite_setOfPred_prime
  have mono := Nat.nth_strictMono hi
  apply budget_through (Nat.nth_mem_of_infinite hi _) (small.le.trans (Nat.pow_le_pow_left within 2))
  intro n hn pn
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p:=Nat.Prime) pn
  have lo : Nat.nth Nat.Prime k<Nat.nth Nat.Prime j := hj.symm ▸ (mem_Ioc.mp hn).1
  have nz := (Nat.nth_mem_of_infinite hi (k+1)).pos
  have up : Nat.nth Nat.Prime j<Nat.nth Nat.Prime (k+1) := by
    rw [hj];have he := (mem_Ioc.mp hn).2;dsimp [b] at he;omega
  have := mono.lt_iff_lt.mp lo
  have := mono.lt_iff_lt.mp up
  omega

private theorem sparse_cover {a b : ℕ} (ha : 32 ≤ a) (hb : b < 2*a)
    (hn : ∀ n ∈ Ioc a b, ¬ n.Prime)
    (hsq : ∀ p q : ℕ, p.Prime → q.Prime → p^2 ∈ Ioc a b → q^2 ∈ Ioc a b → p = q)
    (hc : ((Ioc a b).filter IsPrimePow).card ≤ 2) :
    ∃ r s u v : ℕ, r.Prime ∧ s.Prime ∧ 2 ≤ u ∧ 3 ≤ v ∧
      r^u < 2*a ∧ s^v < 2*a ∧
      ∀ n ∈ Ioc a b, IsPrimePow n → n = r^u ∨ n = s^v := by
  let S := (Ioc a b).filter IsPrimePow
  have rep (n : ℕ) (h : n ∈ S) : ∃ r u : ℕ, r.Prime ∧ 2 ≤ u ∧ n = r^u := by
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨r,u,hr,hu,rfl⟩ := (isPrimePow_nat_iff n).mp hp
    refine ⟨r,u,hr,?_,rfl⟩
    by_contra! h
    have eu : u = 1 := by omega
    subst u
    exact hn _ hi (by simpa)
  have top {n : ℕ} (h : n ∈ S) : n < 2*a := (mem_Ioc.mp (mem_filter.mp h).1).2.trans_lt hb
  have cover {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hS : S = {x,y}) :
      ∃ r s u v : ℕ, r.Prime ∧ s.Prime ∧ 2 ≤ u ∧ 3 ≤ v ∧
        r^u < 2*a ∧ s^v < 2*a ∧ ∀ n ∈ Ioc a b, IsPrimePow n → n = r^u ∨ n = s^v := by
    obtain ⟨r,u,hr,hu,rfl⟩ := rep _ hx
    obtain ⟨s,v,hs,hv,rfl⟩ := rep _ hy
    have hcases (n : ℕ) (hn : n ∈ Ioc a b) (hp : IsPrimePow n) : n = r^u ∨ n = s^v := by
      have hm : n ∈ S := mem_filter.mpr ⟨hn,hp⟩
      simpa only [hS,mem_insert,mem_singleton] using hm
    by_cases h3 : 3 ≤ v
    · exact ⟨r,s,u,v,hr,hs,hu,h3,top hx,top hy,hcases⟩
    have hu3 : 3 ≤ u := by
      by_contra! he
      have eu : u = 2 := by omega
      have ev : v = 2 := by omega
      subst u; subst v
      exact hxy (congrArg (fun t : ℕ => t^2) (hsq r s hr hs (mem_filter.mp hx).1 (mem_filter.mp hy).1))
    exact ⟨s,r,v,u,hs,hr,hv,hu3,top hy,top hx,fun n hi hp => (hcases n hi hp).symm⟩
  by_cases htwo : S.card = 2
  · obtain ⟨x,y,hxy,hS⟩ := card_eq_two.mp htwo
    exact cover (by simp [hS]) (by simp [hS]) hxy hS
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨r,u,hr,hu,he⟩ := rep x hx
    have hc' : S.card ≤ 1 := by change S.card ≤ 2 at hc; omega
    refine ⟨r,2,u,3,hr,Nat.prime_two,hu,le_rfl,he ▸ top hx,by omega,?_⟩
    intro n hi hp
    exact Or.inl ((Finset.card_le_one.mp hc' _ (mem_filter.mpr ⟨hi,hp⟩) _ hx).trans he)
  · exact ⟨2,2,2,3,Nat.prime_two,Nat.prime_two,le_rfl,le_rfl,by omega,by omega,
      fun n hi hp => False.elim (hne ⟨n,mem_filter.mpr ⟨hi,hp⟩⟩)⟩

/-- For every prime starting point, if its prime-free interval has at
most four prime powers, the original LCM inequality is equivalent to
the sum of their reciprocal exponents being strictly less than one. -/
theorem lcm_four_iff {a b:ℕ} (ha:a.Prime) (ab:a≤b) (gap:∀ n∈Ioc a b,¬n.Prime)
    (few:((Ioc a b).filter IsPrimePow).card≤4) :
    Erdos458.lcm_upto b<a*Erdos458.lcm_upto a ↔ Erdos458Weight.weight ((Ioc a b).filter IsPrimePow)<1 := by
  have positive : 0<Erdos458.lcm_upto a := Nat.lcmUpto_pos a
  rw [lcm_product ab,Nat.mul_lt_mul_right positive]
  constructor
  · intro h
    exact lt_of_not_ge (fun bad=>(Erdos458Weight.obstruction ha.two_le gap bad).not_ge h.le)
  intro sub
  by_cases small : a≤100000000
  · exact budget_through ha small gap
  by_cases four : ((Ioc a b).filter IsPrimePow).card=4
  · exact (Erdos458ShortGaps.four_iff (by omega) ab gap four).mpr sub
  let S := (Ioc a b).filter IsPrimePow
  have cnt : S.card≤3 := by dsimp [S];omega
  have ok : Erdos458Egyptian.passes (41/42) S.card 2 0=true := by
    have facts : ∀ r:Fin 4,Erdos458Egyptian.passes (41/42) r.val 2 0=true := by decide +kernel
    exact facts ⟨S.card,by omega⟩
  have h := Erdos458Egyptian.passes_sound (41/42) S.card 2 0 S Erdos458Weight.degree rfl (by decide)
    (fun i hi=>Erdos458Weight.full_degree (by omega : 1≤a) gap hi) ok
  simp only [zero_add] at h
  exact Erdos458Weight.sufficient (by omega) ab gap (h.resolve_right (show Erdos458Weight.weight S<1 from sub).not_ge)

/-- For four prime powers ordered by increasing exponent, the LCM
inequality fails strictly exactly on the obstructing triple profiles
or on one of the eighteen additional fourth-exponent ranges. -/
theorem four_obstructions {a b:ℕ} (ha:a.Prime) (ab:a≤b) (gap:∀ n∈Ioc a b,¬n.Prime)
    (e:Fin 4 ≃ ((Ioc a b).filter IsPrimePow:Finset ℕ)) :
    let d (i:Fin 4) := Erdos458Weight.degree (e i).val
    d 0≤d 1 → d 1≤d 2 → d 2≤d 3 →
    (a*Erdos458.lcm_upto a<Erdos458.lcm_upto b ↔
      (d 0=2 ∧ (d 1=2 ∨ (d 1=3 ∧ d 2≤6) ∨ (d 1=4 ∧ d 2=4))) ∨
      (d 0=3 ∧ d 1=3 ∧ d 2=3) ∨ d 3≤Erdos458Profiles.lastExponent (d 0) (d 1) (d 2)) := by
  intro d uv vw wz
  let S := (Ioc a b).filter IsPrimePow
  have cnt : S.card=4 := by simpa using (Fintype.card_congr e).symm
  have low : 2≤d 0 := Erdos458Weight.full_degree (by have := ha.two_le;omega : 1≤a) gap (e 0).2
  have full : Erdos458Weight.weight S=(1:ℚ)/(d 0)+1/(d 1)+1/(d 2)+1/(d 3) := by
    let f (n:ℕ) := (1:ℚ)/Erdos458Weight.degree n
    have hs : (∑ n∈S,f n)=∑ i:Fin 4,f (e i).val := by
      rw [←Finset.sum_attach S f]
      exact (Equiv.sum_comp e (fun n:S=>f n.val)).symm
    rw [Fin.sum_univ_four] at hs
    simpa only [Erdos458Weight.weight,f,d,add_assoc] using hs
  have profiles := Erdos458Profiles.reciprocal_profiles low uv vw wz
  rw [Erdos458Weight.triple_profiles low uv vw,or_assoc,←full] at profiles
  rw [←profiles]
  constructor
  · intro big
    exact le_of_not_gt (fun small=>lt_asymm big ((lcm_four_iff ha ab gap cnt.le).mpr small))
  · intro high
    have strong := Erdos458Weight.obstruction ha.two_le gap high
    rw [lcm_product ab]
    exact Nat.mul_lt_mul_of_pos_right strong (Nat.lcmUpto_pos a)

theorem main : H1 → H2 → OMA.R_Erdos458_erdos_458_R1.H2 := by
  intro squares crowded k
  let A := Nat.nth (_root_.Prime : ℕ → Prop)
  let a := A k
  let b := A (k+1) - 1
  have hset : Set.ofPred (_root_.Prime : ℕ → Prop) = Set.ofPred Nat.Prime := by
    ext n; exact Nat.prime_iff.symm
  have hi : (Set.ofPred (_root_.Prime : ℕ → Prop)).Infinite := hset ▸ Nat.infinite_setOfPred_prime
  have mono : StrictMono A := Nat.nth_strictMono hi
  have prime (j : ℕ) : (A j).Prime := Nat.prime_iff.mpr (Nat.nth_mem_of_infinite hi j)
  have hab' : A k < A (k+1) := mono (Nat.lt_succ_self _)
  have hab : a ≤ b := Nat.le_sub_one_of_lt hab'
  have hnext : b+1 = A (k+1) := by dsimp [b]; omega
  have gap : ∀ n ∈ Ioc a b, ¬ n.Prime := by
    intro n hn hp
    obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := (_root_.Prime : ℕ → Prop)) (Nat.prime_iff.mp hp)
    change A j = n at hj
    have hl : A k < A j := hj.symm ▸ (mem_Ioc.mp hn).1
    have hu : A j < A (k+1) := by rw [hj, ← hnext]; exact Nat.lt_succ_of_le (mem_Ioc.mp hn).2
    have := mono.lt_iff_lt.mp hl
    have := mono.lt_iff_lt.mp hu
    omega
  obtain ⟨z,hz,haz,hza⟩ := Nat.exists_prime_lt_and_le_two_mul a (prime k).ne_zero
  have hb : b < 2*a := by
    by_contra! H
    exact gap z (mem_Ioc.mpr ⟨haz,hza.trans H⟩) hz
  dsimp only
  intro hard
  change (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ)
  rw [log_base_product]
  apply Real.log_lt_log (by exact_mod_cast Finset.prod_pos (fun n _ => Nat.minFac_pos n))
  apply Nat.cast_lt.mpr
  by_cases large : 32 ≤ a
  · by_cases within : a≤100000000
    · exact budget_through (prime k) within gap
    have beyond := lt_of_not_ge within
    have uniq := square_unique squares beyond gap
    let S := (Ioc a b).filter IsPrimePow
    have many : 3≤S.card := by
      by_contra! hs
      exact hard ⟨large,sparse_cover large hb gap uniq (by change S.card≤2;omega)⟩
    have start : 53≤a := by omega
    by_cases low : Erdos458Weight.weight S≤1805/1806
    · exact Erdos458ShortGaps.sufficient beyond.le hab gap low
    obtain ⟨under,budget⟩ := crowded a b (prime k) (hnext ▸ prime (k+1)) beyond hab gap uniq many (lt_of_not_ge low)
    by_cases four : 4≤S.card
    · by_cases exactFour : S.card=4
      · exact (Erdos458ShortGaps.four_iff beyond.le hab gap exactFour).mpr under
      have five : 5≤S.card := by omega
      by_cases big : 2^(if S.card=5 then 3263442 else (2*(S.card+1))^(2^S.card))≤a
      · exact (Erdos458Egyptian.threshold_iff (by omega : 2≤a) hab gap (by change 2^(Erdos458Egyptian.threshold S.card)≤a;simpa only [Erdos458Egyptian.threshold,if_neg exactFour] using big)).mpr under
      by_cases enough : Real.log 2≤(1-(Erdos458Weight.weight S:ℝ))*Real.log a
      · exact Erdos458Egyptian.of_margin (by omega) hab gap under enough
      exact budget five (lt_of_not_ge big) (lt_of_not_ge enough)
    · exact (Erdos458Weight.triple_iff start hab gap (by change S.card=3;omega)).mpr under
  · exact small_gaps a b (prime k) (by omega) hb gap

end OMA.R_Erdos458_erdos_458_R1_H2_R1
