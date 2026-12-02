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

end Erdos458Weight

namespace OMA.R_Erdos458_erdos_458_R1_H2_R1

open Finset ArithmeticFunction

/-- The weak prime-between-prime-squares assertion. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q →
  ∃ z : ℕ, z.Prime ∧ p^2 < z ∧ z < q^2

/-- At three prime powers the only question is whether the weight is below one.
At larger multiplicities only weights between 41/42 and one need a separate product bound. -/
def H2 : Prop := ∀ a b : ℕ, a.Prime → (b+1).Prime → 53 ≤ a → a ≤ b →
  (∀ n ∈ Ioc a b, ¬ n.Prime) →
  (∀ p q : ℕ, p.Prime → q.Prime → p^2 ∈ Ioc a b → q^2 ∈ Ioc a b → p = q) →
  let S := (Ioc a b).filter IsPrimePow
  let W : ℚ := ∑ n ∈ S, (1:ℚ)/(n.factorization n.minFac)
  3 ≤ S.card → 41/42 < W →
    W < 1 ∧ (4 ≤ S.card → (∏ n ∈ S, n.minFac) < a)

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
theorem prime_between_squares_of_gap_budgets
    (budget : ∀ k : ℕ, let a := Nat.nth Nat.Prime k
      let b := Nat.nth Nat.Prime (k+1) - 1
      (∏ n ∈ (Ioc a b).filter IsPrimePow, n.minFac) < a) : H1 := by
  intro p q hp hq hpq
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
  have B := budget k
  dsimp only at B
  rw [hk] at B
  exact (not_lt_of_ge obs.le) B

private theorem square_unique (h : H1) {a b : ℕ} (hn : ∀ n ∈ Ioc a b, ¬ n.Prime)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h₁ : p^2 ∈ Ioc a b) (h₂ : q^2 ∈ Ioc a b) :
    p = q := by
  have step {i j : ℕ} (hi : i.Prime) (hj : j.Prime) (hij : i < j)
      (hlo : i^2 ∈ Ioc a b) (hhi : j^2 ∈ Ioc a b) : False := by
    obtain ⟨z,hz,l,r⟩ := h i j hi hj hij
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
  · have uniq := square_unique squares gap
    let S := (Ioc a b).filter IsPrimePow
    have many : 3≤S.card := by
      by_contra! hs
      exact hard ⟨large,sparse_cover large hb gap uniq (by change S.card≤2;omega)⟩
    have start : 53≤a := by
      by_contra! small
      have cert : ∀ (l : Fin 53) (r : Fin 106), 32≤l.val → l.val.Prime → r.val<2*l.val →
          ((Ioc l.val r.val).filter Nat.Prime).card=0 →
          ((Ioc l.val r.val).filter IsPrimePow).card<3 := by decide +kernel
      have empty : ((Ioc a b).filter Nat.Prime).card=0 := by
        rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff];exact gap
      exact (not_lt_of_ge many) (cert ⟨a,small⟩ ⟨b,by omega⟩ large (prime k) hb empty)
    by_cases low : Erdos458Weight.weight S≤41/42
    · exact Erdos458Weight.sufficient start hab gap low
    obtain ⟨under,budget⟩ := crowded a b (prime k) (hnext ▸ prime (k+1)) start hab gap uniq many (lt_of_not_ge low)
    by_cases four : 4≤S.card
    · exact budget four
    · exact (Erdos458Weight.triple_iff start hab gap (by change S.card=3;omega)).mpr under
  · exact small_gaps a b (prime k) (by omega) hb gap

end OMA.R_Erdos458_erdos_458_R1_H2_R1
