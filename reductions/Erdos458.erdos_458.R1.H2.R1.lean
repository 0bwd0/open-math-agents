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
  3 ≤ S.card → 41/42 < W →
    W < 1 ∧ (4 ≤ S.card → a < 2^(if S.card=4 then 1806 else if S.card=5 then 3263442 else (2*(S.card+1))^(2^S.card)) →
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
    by_cases low : Erdos458Weight.weight S≤41/42
    · exact Erdos458Weight.sufficient start hab gap low
    obtain ⟨under,budget⟩ := crowded a b (prime k) (hnext ▸ prime (k+1)) beyond hab gap uniq many (lt_of_not_ge low)
    by_cases four : 4≤S.card
    · by_cases big : 2^(if S.card=4 then 1806 else if S.card=5 then 3263442 else (2*(S.card+1))^(2^S.card))≤a
      · exact (Erdos458Egyptian.threshold_iff (by omega : 2≤a) hab gap big).mpr under
      by_cases enough : Real.log 2≤(1-(Erdos458Weight.weight S:ℝ))*Real.log a
      · exact Erdos458Egyptian.of_margin (by omega) hab gap under enough
      exact budget four (lt_of_not_ge big) (lt_of_not_ge enough)
    · exact (Erdos458Weight.triple_iff start hab gap (by change S.card=3;omega)).mpr under
  · exact small_gaps a b (prime k) (by omega) hb gap

end OMA.R_Erdos458_erdos_458_R1_H2_R1
