import OMAStatements.S_oeis_a099118

/-!
# Quantitative sparsity for Tutescu’s conjecture

Tutescu asks whether the least factorial indices of neighboring positive integers always differ.
Using the critical prime powers described by T. D. Noe (2004), we prove that a coincidence
on two coprime inputs u,v forces the common value below the product of their binary logarithms.
A finite Euler product then bounds the number of neighbor coincidences below X by
O(X^(1/2+epsilon)) for every epsilon>0. The residual hypotheses isolate distinct-prime
semiprime values from those with an extra cofactor. If n < 2^k and k ≥ 256, a common factorial index m satisfies
m · floor(log₂(k)/2)² ≤ k². For any fixed C, collisions controlled by a prime
p ≤ C on either side have count O(X^b) for every b > 0. The full conjecture remains open.

Source: https://oeis.org/A099118 ; T. D. Noe’s arithmetic description, September 2004,
https://www.primepuzzles.net/conjectures/conj_037.htm . Catalogue statement by @bear20252026.
-/

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

theorem least_fact {n : ℕ} (hn : 0 < n) :
    n ∣ (kempner n).factorial ∧ ∀ t, n ∣ t.factorial → kempner n ≤ t := by
  classical
  unfold kempner
  rw [dif_neg hn.ne']
  change dividesFactorial n (Nat.find _) ∧ _
  exact ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem factorial_pow (p e : ℕ) (hp : 0 < p) : p^e ∣ (p*e).factorial := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem value_criterion {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    kempner n=m ↔ n ∣ m.factorial ∧ ¬ n ∣ (m-1).factorial := by
  have F:=least_fact hn
  constructor
  · rintro rfl
    exact ⟨F.1,fun h => (show ¬kempner n ≤ kempner n-1 by omega) (F.2 _ h)⟩
  · rintro ⟨a,b⟩
    have low:=F.2 m a
    by_contra! h
    exact b (F.1.trans (Nat.factorial_dvd_factorial (by omega)))

theorem critical_prime {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hit : kempner n=m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ n ∧
      ∃ e : ℕ, e = (m-1).factorial.factorization p + 1 ∧
        p^e ∣ n ∧ m ≤ p*e := by
  obtain ⟨yes,no⟩ := (value_criterion hn hm).mp hit
  rw [← Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _), Finsupp.le_def] at no
  push Not at no
  obtain ⟨p,above⟩ := no
  have prime : p.Prime := by
    by_contra bad
    have Z := Nat.factorization_eq_zero_of_not_prime n bad
    omega
  have upper := (Nat.factorization_le_iff_dvd hn.ne' (Nat.factorial_ne_zero _)).mpr yes p
  have step : m.factorial = m*(m-1).factorial := by
    nth_rw 1 [show m=(m-1)+1 by omega];rw [Nat.factorial_succ, Nat.sub_add_cancel hm]
  rw [step,Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero _),Finsupp.add_apply] at upper
  have pm : p ∣ m := prime.dvd_iff_one_le_factorization hm.ne' |>.mpr (by omega)
  let e := (m-1).factorial.factorization p + 1
  have pe : p^e ∣ n := (prime.pow_dvd_iff_le_factorization hn.ne').mpr (by dsimp [e];omega)
  have pn : p ∣ n := prime.dvd_iff_one_le_factorization hn.ne' |>.mpr (by omega)
  refine ⟨p,prime,pm,pn,e,rfl,pe,?_⟩
  by_contra! small
  have pow_before := (factorial_pow p e prime.pos).trans (Nat.factorial_dvd_factorial (by omega : p*e ≤ m-1))
  have le := (prime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp pow_before
  dsimp [e] at le;omega

/-- Two coprime inputs with a nonzero common Kempner value force two
distinct prime divisors of that value. Each critical exponent is at least the
other prime, and their product bounds the common value. -/
theorem coprime_collision {n v m : ℕ} (hn : 0 < n) (hv : 0 < v) (hm : 0 < m)
    (cop : n.Coprime v) (hit : kempner n=m) (next : kempner v=m) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p*q ∣ m ∧
      e=(m-1).factorial.factorization p+1 ∧ f=(m-1).factorial.factorization q+1 ∧
      p^e ∣ n ∧ q^f ∣ v ∧ q ≤ e ∧ p ≤ f ∧ m ≤ e*f := by
  obtain ⟨p,P,pm,pn,e,E,pe,M⟩ := critical_prime hn hm hit
  obtain ⟨q,Q,qm,qv,f,F,qf,N⟩ := critical_prime hv hm next
  have diff : p≠q := by
    rintro rfl
    have both := Nat.dvd_gcd pn qv
    rw [cop.gcd_eq_one] at both
    exact P.not_dvd_one both
  have pq := (P.coprime_iff_not_dvd.mpr (fun d => diff ((Nat.prime_dvd_prime_iff_eq P Q).mp d))).mul_dvd_of_dvd_of_dvd pm qm
  have small := Nat.le_of_dvd hm pq
  have a : q≤e := Nat.le_of_mul_le_mul_left (small.trans M) P.pos
  have b : p≤f := Nat.le_of_mul_le_mul_left ((Nat.mul_comm p q ▸ small).trans N) Q.pos
  exact ⟨p,q,e,f,P,Q,diff,pq,E,F,pe,qf,a,b,M.trans (by nlinarith)⟩

theorem common_value_bound {n v m : ℕ} (hn : 0 < n) (hv : 0 < v)
    (cop : n.Coprime v) (hit : kempner n=m) (next : kempner v=m) :
    m ≤ Nat.log 2 n * Nat.log 2 v := by
  by_cases zero : m=0
  · omega
  obtain ⟨p,q,e,f,P,Q,_,_,_,_,pe,qf,_,_,B⟩ := coprime_collision hn hv (by omega) cop hit next
  have E := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left P.two_le e).trans (Nat.le_of_dvd hn pe))
  have F := Nat.le_log_of_pow_le (by decide : 1 < 2) ((Nat.pow_le_pow_left Q.two_le f).trans (Nat.le_of_dvd hv qf))
  exact B.trans (Nat.mul_le_mul E F)

theorem neighbor_value_bound {n m : ℕ} (hn : 0 < n) (hit : kempner n=m)
    (next : kempner (n+1)=m) : m ≤ (Nat.log 2 (n+1))^2 := by
  have B:=common_value_bound hn (Nat.succ_pos n) (by simp [Nat.coprime_self_add_right]) hit next
  have L:=Nat.log_mono_right (b:=2) (Nat.le_succ n)
  rw [pow_two];exact B.trans (Nat.mul_le_mul_right _ L)

theorem critical_smooth {n v m p : ℕ} (hn : 0 < n) (hv : 0 < v) (cop : n.Coprime v)
    (hit : kempner n=m) (next : kempner v=m) (hp : p.Prime) (d : p∣n*v) :
    p ≤ Nat.log 2 n * Nat.log 2 v := by
  apply le_trans _ (common_value_bound hn hv cop hit next)
  apply hp.dvd_factorial.mp
  rcases hp.dvd_mul.mp d with pn|pv
  · exact pn.trans (hit ▸ (least_fact hn).1)
  · exact pv.trans (next ▸ (least_fact hv).1)

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private theorem divisor_product (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 < s) :
    (∑ d ∈ m.divisors, (d:ℝ)^(-s)) =
       ∏ p ∈ m.primeFactors, ∑ j ∈ Finset.range (m.factorization p+1), ((p:ℝ)^(-s))^j := by
  let weight : ArithmeticFunction ℝ :=
    ⟨fun n => (n:ℝ)^(-s), by simp [Real.zero_rpow (neg_ne_zero.mpr hs.ne')]⟩
  have wmul : weight.IsMultiplicative := by
    constructor
    · change ((↑(1:ℕ):ℝ)^(-s))=1; simp
    · intro m n _
      change ((↑(m*n):ℝ)^(-s))=_
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)];rfl
  let g : ArithmeticFunction ℝ := weight * ζ
  have G : g.IsMultiplicative := wmul.mul isMultiplicative_zeta.natCast
  have eval (n : ℕ) : g n = ∑ d ∈ n.divisors, (d:ℝ)^(-s) := coe_mul_zeta_apply
  rw [←eval]
  calc
    g m = g (∏ p ∈ m.primeFactors, p^m.factorization p) := congrArg g (Nat.prod_primeFactors_pow_factorization hm.ne')
    _ = ∏ p ∈ m.primeFactors, g (p^m.factorization p) :=
      G.map_prod _ _ (fun p P q Q diff => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors P)
        (Nat.prime_of_mem_primeFactors Q)).mpr diff).pow _ _)
    _ = _ := by
      apply Finset.prod_congr rfl; intro p P
      rw [eval,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors P)]
      apply Finset.sum_congr rfl; intro j _
      rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),mul_comm]
      
private theorem geom_exp (p : ℕ) (P : p.Prime) (e : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ j ∈ Finset.range e, ((p:ℝ)^(-s))^j) ≤ Real.exp ((p:ℝ)^(-s)/(1-(2:ℝ)^(-s))) := by
  let x : ℝ := (p:ℝ)^(-s)
  let b : ℝ := (2:ℝ)^(-s)
  have X : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have B : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have xb : x ≤ b := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast P.two_le) (by linarith)
  have A := hasSum_geometric_of_lt_one X (xb.trans_lt B)
  calc
    _ ≤ (1-x)⁻¹ := A.tsum_eq ▸ A.summable.sum_le_tsum _ (fun i _ => pow_nonneg X i)
    _ ≤ x/(1-b)+1 := by
      have D : 0 < 1-x := by linarith
      have E : 0 < 1-b := by linarith
      field_simp [D.ne',E.ne']
      nlinarith [mul_nonneg X (sub_nonneg.mpr xb)]
    _ ≤ _ := Real.add_one_le_exp _

/-- A finite Euler-product bound for the reciprocal-power weight of all divisors. -/
theorem ranked_factorial_divisors (m : ℕ) (s : ℝ) (hs : 0 < s) :
    (∑ d ∈ m.factorial.divisors, (d:ℝ)^(-s)) ≤
      Real.exp ((∑ i ∈ Finset.range m, ((i+1:ℕ):ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
  rw [divisor_product m.factorial (Nat.factorial_pos _) s hs]
  calc
    _ ≤ ∏ p ∈ m.factorial.primeFactors, Real.exp ((p:ℝ)^(-s)/(1-(2:ℝ)^(-s))) :=
      Finset.prod_le_prod (fun i hi => Finset.sum_nonneg (fun j _ => by positivity))
        (fun p P => geom_exp p (Nat.prime_of_mem_primeFactors P) _ s hs)
    _ = Real.exp ((∑ p ∈ m.factorial.primeFactors, (p:ℝ)^(-s))/(1-(2:ℝ)^(-s))) := by
      rw [←Real.exp_sum,Finset.sum_div]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (by linarith : -s < 0);linarith)
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => (i:ℝ)^(-s)) 0 m 1]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by positivity)
      intro p P
      have prime := Nat.prime_of_mem_primeFactors P
      have bound := prime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors P)
      exact Finset.mem_Ico.mpr ⟨prime.pos,by omega⟩

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118
open Filter


private theorem harmonic_bound (m : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (∑ i ∈ Finset.range m, ((i+1:ℕ):ℝ)^(-s)) ≤ 1+(m:ℝ)^(1-s)/(1-s) := by
  cases m with
  | zero => simp [Real.zero_rpow (by linarith : 1-s≠0)]
  | succ m =>
    have A : AntitoneOn (fun x : ℝ => x^(-s)) (Set.Icc 1 (1+(m:ℝ))) := by
      intro x hx y _ xy; exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) xy (by linarith)
    have bound:= A.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith : -1 < -s))] at bound
    rw [Finset.sum_range_succ']
    have B : (∑ i ∈ Finset.range m, (((i+1+1:ℕ):ℝ))^(-s)) ≤
      ((↑m+1:ℝ)^(1-s)-1)/(1-s) := by
      convert bound using 1 <;> first | (apply Finset.sum_congr rfl;intro i _;push_cast;ring_nf) |
        (simp only [Real.one_rpow];ring_nf)
    push_cast at B ⊢
    simp only [Real.one_rpow]
    have hpos : 0 < 1-s := by linarith
    linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hpos.le,sub_div ((↑m+1:ℝ)^(1-s)) 1 (1-s)]

private theorem dyadic_member {k n : ℕ} (h : n ∈ ((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))) : n ∣ (k^2).factorial := by
  obtain ⟨bd,eq⟩ := Finset.mem_filter.mp h
  obtain ⟨hn,hN⟩ := Finset.mem_Ico.mp bd
  have B := neighbor_value_bound (n:=n) (m:=kempner n) (by omega) rfl eq.symm
  have L : Nat.log 2 (n+1) ≤ k := by
    simpa using Nat.log_mono_right (b:=2) (show n+1≤2^k by omega)
  exact (least_fact (by omega : 0 < n)).1.trans (Nat.factorial_dvd_factorial (B.trans (Nat.pow_le_pow_left L _)))

private theorem divisor_subset_count (k M : ℕ) (U : Finset ℕ)
    (bounds : ∀ n ∈ U, 0 < n ∧ n ≤ 2^k) (D : U ⊆ M.factorial.divisors)
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (U.card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      Real.exp ((1+((M:ℝ))^(1-s)/(1-s))/(1-(2:ℝ)^(-s))) := by
  let N : ℝ := (2:ℝ)^((k:ℝ)*s)
  have bound (n : ℕ) (h : n ∈ U) : 1 ≤ N*(n:ℝ)^(-s) := by
    obtain ⟨lo,hi⟩ := bounds n h
    have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have nle : (n:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hi
    rw [Real.rpow_neg npos.le]
    rw [←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos npos _),one_mul]
    dsimp [N]
    rw [Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow npos.le nle hs.le
  have den : 0 ≤ 1-(2:ℝ)^(-s) := by have B := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (by linarith : -s<0);linarith
  calc
    _ = ∑ _n ∈ U, (1:ℝ) := by simp
    _ ≤ ∑ n ∈ U, N*(n:ℝ)^(-s) := Finset.sum_le_sum bound
    _ = N*∑ n ∈ U, (n:ℝ)^(-s) := (Finset.mul_sum ..).symm
    _ ≤ N*∑ n ∈ M.factorial.divisors, (n:ℝ)^(-s) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg D (fun _ _ _=>by positivity)) (by dsimp [N];positivity)
    _ ≤ N * Real.exp ((∑ i ∈ Finset.range M, ((i+1:ℕ):ℝ)^(-s))/(1-(2:ℝ)^(-s))) :=
      mul_le_mul_of_nonneg_left (ranked_factorial_divisors M s hs) (by dsimp [N];positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [N];positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ den
      exact harmonic_bound M hs hs1

/-- Rankin's method, here applied to neighbor coincidences below a dyadic
endpoint. Every such input divides (k²)! when the endpoint is 2^k. -/
theorem dyadic_count (k : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ((((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))).card : ℝ) ≤ (2:ℝ)^((k:ℝ)*s) *
      Real.exp ((1+((↑(k^2:ℕ):ℝ))^(1-s)/(1-s))/(1-(2:ℝ)^(-s))) := by
  apply divisor_subset_count k (k^2) _ _ _ hs hs1
  · intro n h
    obtain ⟨left,right⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
    omega
  · intro n h
    exact Nat.mem_divisors.mpr ⟨dyadic_member h,Nat.factorial_ne_zero _⟩

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118 Filter
open scoped Topology

private theorem scaled_cost {s : ℝ} (hlo : 1/2 < s) (_hhi : s < 1) :
    Tendsto (fun k : ℕ => ((1+((k:ℝ)^2)^(1-s)/(1-s))/(1-(2:ℝ)^(-s)))/(k:ℝ)) atTop (𝓝 0) := by
  let t : ℝ := 2*(1-s)
  have hsmall : t<1 := by dsimp [t];linarith
  have R := (tendsto_rpow_neg_atTop (by linarith : 0 < 1-t)).comp tendsto_natCast_atTop_atTop
  have castlim : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have U := (castlim.add (R.div_const (1-s))).div_const (1-(2:ℝ)^(-s))
  simp only [zero_div,zero_add] at U
  apply U.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  change ((↑k)⁻¹+(↑k:ℝ)^(-(1-t))/(1-s))/(1-(2:ℝ)^(-s)) = _
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have rp : ((k:ℝ)^2)^(1-s)=(k:ℝ)^t := by
    dsimp [t];rw [← Real.rpow_natCast_mul K.le 2];norm_num
  rw [rp,show -(1-t)=t-1 by ring,Real.rpow_sub_one K.ne']
  ring

/-- Along dyadic endpoints the counting exponent is at most one half,
with an arbitrarily small positive slack. -/
theorem dyadic_sparsity {b : ℝ} (hb : 1/2 < b) :
    ∀ᶠ k : ℕ in atTop, ((((Finset.Ico 1 (2^k)).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) ≤ (2:ℝ)^((k:ℝ)*b) := by
  let s := (1/2 + min b 1)/2
  have bound_m : (1/2:ℝ) < min b 1 := lt_min hb (by norm_num)
  have sml : 1/2<s := by dsimp [s];linarith
  have sb : s<b := by dsimp [s];linarith [min_le_left b (1:ℝ)]
  have su : s<1 := by dsimp [s];linarith [min_le_right b (1:ℝ)]
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L := (tendsto_order.mp (scaled_cost sml su)).2 ((b-s)*Real.log 2) (by positivity)
  filter_upwards [L,eventually_ge_atTop 1] with k hk hk0
  apply (dyadic_count k (s:=s) (by linarith) su).trans
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have small := (div_lt_iff₀ K).mp hk
  push_cast
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*b),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [small,show (b-s)*Real.log 2*(k:ℝ)=Real.log 2*((k:ℝ)*b)-Real.log 2*((k:ℝ)*s) by ring]

/-- Below every sufficiently large cutoff N the count is at most
(2N)^b for every real power b>1/2. -/
theorem sparse_neighbors {b : ℝ} (hb : 1/2 < b) :
    ∀ᶠ N : ℕ in atTop, ((((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) ≤ (2*(N:ℝ))^b := by
  obtain ⟨K,HK⟩ := eventually_atTop.mp (dyadic_sparsity hb)
  filter_upwards [eventually_ge_atTop (2^K), eventually_ge_atTop 2] with N H HN
  let j := Nat.log 2 N
  have lg : K ≤ j := Nat.le_log_of_pow_le (by decide) H
  have B := HK (j+1) (by omega)
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sub : ((Finset.Ico 1 N).filter (fun n => kempner n = kempner (n+1))) ⊆ ((Finset.Ico 1 (2^(j+1))).filter (fun n => kempner n = kempner (n+1))) := by
    intro x h
    obtain ⟨bd,eq⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp bd).1,
      ((Finset.mem_Ico.mp bd).2.trans hi)⟩,eq⟩
  calc
    _ ≤ ((((Finset.Ico 1 (2^(j+1))).filter (fun n => kempner n = kempner (n+1)))).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
    _ ≤ _ := B
    _ ≤ _ := by
      rw [Real.rpow_natCast_mul (by norm_num)]
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [pow_succ]
      have C : (2:ℝ)^j ≤ N := by exact_mod_cast lo
      linarith

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118

theorem two_distinct_primes {u v m : ℕ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (cop : u.Coprime v) (a : kempner u=m) (b : kempner v=m) :
    ∃ p q h : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < h ∧ m=p*q*h ∧
      p^((m-1).factorial.factorization p+1) ∣ u ∧
      q^((m-1).factorial.factorization q+1) ∣ v ∧
      h*m ≤ Nat.log 2 u * Nat.log 2 v := by
  obtain ⟨p,q,e,f,P,Q,diff,pq,E,F,pu,qv,_,_,_⟩ := coprime_collision hu hv hm cop a b
  obtain ⟨h,M⟩ := pq
  have tight (p e : ℕ) (hp : p.Prime) (coef : e=(m-1).factorial.factorization p+1) : m≤p*e := by
    by_contra! small
    have D := (factorial_pow p e hp.pos).trans
      (Nat.factorial_dvd_factorial (by omega : p*e ≤ m-1))
    have bad := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp D
    omega
  have A := tight p e P E
  have B := tight q f Q F
  have H : 0 < h := by
    by_contra! bad
    have Z : h=0 := by omega
    rw [Z,mul_zero] at M;omega
  have L : q*h ≤ e := Nat.le_of_mul_le_mul_left (by simpa [M,mul_assoc] using A) P.pos
  have R : p*h ≤ f := Nat.le_of_mul_le_mul_left (by simpa [M,mul_left_comm,mul_comm,mul_assoc] using B) Q.pos
  have s := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left P.two_le e).trans (Nat.le_of_dvd hu pu))
  have t := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left Q.two_le f).trans (Nat.le_of_dvd hv qv))
  refine ⟨p,q,h,P,Q,diff,H,M,E ▸ pu,F ▸ qv,?_⟩
  calc
    h*m = (q*h)*(p*h) := by rw [M];ring
    _ ≤ _ := Nat.mul_le_mul (L.trans s) (R.trans t)

/-- If both inputs have all prime exponents at most two, they cannot share
a positive Kempner value. -/
theorem cubefree_exclusion {u v m : ℕ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m)
    (cop : u.Coprime v) (U : ∀ p : ℕ, p.Prime → ¬p^3∣u) (V : ∀ p : ℕ, p.Prime → ¬p^3∣v)
    (A : kempner u=m) (B : kempner v=m) : False := by
  obtain ⟨p,q,e,f,P,Q,diff,_,_,_,pu,qv,L,R,_⟩ := coprime_collision hu hv hm cop A B
  have E : e≤2 := by by_contra! bad;exact U p P ((pow_dvd_pow p (by omega : 3≤e)).trans pu)
  have F : f≤2 := by by_contra! bad;exact V q Q ((pow_dvd_pow q (by omega : 3≤f)).trans qv)
  have pp:=P.two_le
  have qq:=Q.two_le
  omega

private theorem implication {n m p q : ℕ} (N : 0 < n) (M : 0 < m)
    (P : p.Prime) (Q : q.Prime) (dv : n*(n+1)∣m.factorial)
    (U : p^((m-1).factorial.factorization p+1) ∣ n)
    (V : q^((m-1).factorial.factorization q+1) ∣ n+1) : kempner n=kempner (n+1) := by
  have force (v r : ℕ) (Vpos : 0 < v) (R : r.Prime) (D : v ∣ m.factorial)
      (E : r^((m-1).factorial.factorization r+1) ∣ v) : kempner v=m := by
    apply (value_criterion Vpos M).mpr
    refine ⟨D,?_⟩;intro bad
    have impossible := (R.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp (E.trans bad)
    omega
  exact (force _ _ N P ((dvd_mul_right _ _).trans dv) U).trans
    (force _ _ (by omega) Q ((dvd_mul_left _ _).trans dv) V).symm

end OMA.KempnerNeighbors

namespace OMA.KempnerNeighbors
open OMA.S_oeis_a099118 Filter
open scoped Topology Classical

/-- The exponential correction for a factorial of index Ck is sublinear
in k for every positive reciprocal-power weight s < 1. -/
private theorem linear_cost (C : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k : ℕ => ((1+((C*k:ℕ):ℝ)^(1-s)/(1-s))/(1-(2:ℝ)^(-s)))/(k:ℝ))
      atTop (𝓝 0) := by
  have rev : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have pw := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have T := (rev.add ((pw.const_mul ((C:ℝ)^(1-s))).div_const (1-s))).div_const (1-(2:ℝ)^(-s))
  simp only [mul_zero,zero_div,zero_add] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  change ((k:ℝ)⁻¹ + (C:ℝ)^(1-s)*(k:ℝ)^(-s)/(1-s))/(1-(2:ℝ)^(-s)) = _
  push_cast
  have pwDiv : (k:ℝ)^(1-s)/(k:ℝ) = (k:ℝ)^(-s) := by
    rw [← Real.rpow_sub_one K.ne',show (1-s)-1= -s by ring]
  rw [← pwDiv,Real.mul_rpow (by positivity : (0:ℝ) ≤ C) K.le]
  ring

/-- Below 2^k the set of positive integers with factorial index at most Ck
has cardinality at most 2^(bk), eventually for every b>0 and fixed C. -/
theorem small_index_dyadic (C : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop,
      (((Finset.Ico 1 (2^k)).filter (fun n => kempner n ≤ C*k)).card : ℝ) ≤
        (2:ℝ)^((k:ℝ)*b) := by
  let s := min b 1 / 2
  have pos : 0 < min b 1 := lt_min hb (by norm_num)
  have hs : 0 < s := by dsimp [s];linarith
  have bs : s < b := by dsimp [s];linarith [min_le_left b (1:ℝ)]
  have su : s < 1 := by dsimp [s];linarith [min_le_right b (1:ℝ)]
  have L := (tendsto_order.mp (linear_cost C hs)).2
    ((b-s)*Real.log 2) (mul_pos (sub_pos.mpr bs) (Real.log_pos (by norm_num)))
  filter_upwards [L,eventually_ge_atTop 1] with k hk hk0
  let U := (Finset.Ico 1 (2^k)).filter (fun n => kempner n ≤ C*k)
  have bounds (n : ℕ) (h : n ∈ U) : 0 < n ∧ n ≤ 2^k := by
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp h).1
    omega
  have divides : U ⊆ (C*k).factorial.divisors := by
    intro n h
    exact Nat.mem_divisors.mpr ⟨(least_fact (bounds n h).1).1.trans
      (Nat.factorial_dvd_factorial (Finset.mem_filter.mp h).2),Nat.factorial_ne_zero _⟩
  apply (divisor_subset_count k (C*k) U bounds divides hs su).trans
  have K : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have small := (div_lt_iff₀ K).mp hk
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*s),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) ((k:ℝ)*b),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [small,show (b-s)*Real.log 2*(k:ℝ)=Real.log 2*((k:ℝ)*b)-Real.log 2*((k:ℝ)*s) by ring]

/-- A prime power dividing either neighbor controls a collision if its own
least factorial index already equals the common value. -/
private theorem controlled_index {n k C m p e : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (P : p.Prime) (small : p ≤ C) (eq : kempner (p^e) = m)
    (dv : p^e ∣ n ∨ p^e ∣ n+1) : m ≤ C*k := by
  have lower : 2^e ≤ 2^k := by
    apply (Nat.pow_le_pow_left P.two_le e).trans
    rcases dv with l | r
    · exact (Nat.le_of_dvd hn l).trans bound.le
    · exact (Nat.le_of_dvd (Nat.succ_pos _) r).trans bound
  have exp : e ≤ k := by simpa using (Nat.le_log_of_pow_le (by decide : 1<2) lower)
  rw [← eq]
  exact ((least_fact (pow_pos P.pos _)).2 _ (factorial_pow p e P.pos)).trans (Nat.mul_le_mul small exp)

/-- For a fixed bound on the controlling prime, the count of neighbor
collisions below N is eventually smaller than (2N)^b for *every* b>0. -/
theorem bounded_prime_collisions (C : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, (((Finset.Ico 1 N).filter (fun n =>
      kempner n = kempner (n+1) ∧ ∃ p e : ℕ, p.Prime ∧ p ≤ C ∧
        kempner (p^e) = kempner n ∧ (p^e ∣ n ∨ p^e ∣ n+1))).card : ℝ) ≤ (2*(N:ℝ))^b := by
  classical
  obtain ⟨K, all⟩ := eventually_atTop.mp (small_index_dyadic C hb)
  filter_upwards [eventually_ge_atTop (2^K),eventually_ge_atTop 2] with N large pos
  let j := Nat.log 2 N
  have lo : 2^j ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have kbound : K ≤ j := Nat.le_log_of_pow_le (by decide) large
  apply le_trans _ ((all (j+1) (by omega)).trans ?_)
  · exact_mod_cast Finset.card_le_card (by
      intro n h
      obtain ⟨bd,_,p,e,P,small,eq,dv⟩ := Finset.mem_filter.mp h
      obtain ⟨left,right⟩ := Finset.mem_Ico.mp bd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨left,right.trans hi⟩,
        controlled_index (by omega) (right.trans hi) P small eq dv⟩)
  · rw [Real.rpow_natCast_mul (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ hb.le
    rw [pow_succ]
    have L : (2:ℝ)^j ≤ N := by exact_mod_cast lo
    linarith

/-- A tunable bound for every possible collision. Small critical primes
force m ≤ 2^t k. With two large critical primes, both exponents are ≤ k/t. -/
theorem collision_scale {n k m t : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (room : 2^t*t^2 ≤ k) (one : kempner n=m) (two : kempner (n+1)=m) :
    t^2*m ≤ k^2 := by
  by_cases zero : m=0
  · simp [zero]
  have forPrime {r a : ℕ} (R : r.Prime) (dv : r^a ≤ 2^k)
      (definition : a=(m-1).factorial.factorization r+1) :
      t*a ≤ k ∨ t^2*m ≤ k^2 := by
    by_cases large : 2^t ≤ r
    · left
      have E : 2^(t*a) ≤ 2^k := by
        rw [pow_mul];exact (Nat.pow_le_pow_left large a).trans dv
      simpa using (Nat.le_log_of_pow_le (by decide : 1<2) E)
    · right
      have exp : a ≤ k := by
        have E := (Nat.pow_le_pow_left R.two_le a).trans dv
        simpa using (Nat.le_log_of_pow_le (by decide : 1<2) E)
      have need : m ≤ r*a := by
        by_contra! h
        have dx := (factorial_pow r a R.pos).trans (Nat.factorial_dvd_factorial (by omega : r*a ≤ m-1))
        have impossible := (R.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp dx
        omega
      calc
        t^2*m ≤ t^2*(r*a) := Nat.mul_le_mul_left _ need
        _ = (r*t^2)*a := by ring
        _ ≤ k*k := Nat.mul_le_mul ((Nat.mul_le_mul_right _ (by omega : r≤2^t)).trans room) exp
        _ = _ := by ring
  obtain ⟨p',q',e',f',P',Q',_,_,de,df,powerP,powerQ,_,_,prod⟩ :=
    coprime_collision hn (Nat.succ_pos n) (by omega) (by simp [Nat.coprime_self_add_right]) one two
  rcases forPrime P' ((Nat.le_of_dvd hn powerP).trans bound.le) de with low | result
  · rcases forPrime Q' ((Nat.le_of_dvd (Nat.succ_pos n) powerQ).trans bound) df with small | result
    · calc
        t^2*m ≤ t^2*(e'*f') := Nat.mul_le_mul_left _ prod
        _ = (t*e')*(t*f') := by ring
        _ ≤ k*k := Nat.mul_le_mul low small
        _ = _ := by ring
    · exact result
  · exact result

/-- For n < 2^k, k ≥ 256, the common factorial index is at most
k² / floor(log₂(k)/2)². This improves the earlier k² bound by
an unbounded factor throughout the possible collision set. -/
theorem double_log_bound {n k m : ℕ} (hn : 0 < n) (bound : n < 2^k)
    (large : 256 ≤ k) (one : kempner n=m) (two : kempner (n+1)=m) :
    (Nat.log 2 k / 2)^2*m ≤ k^2 := by
  let t := Nat.log 2 k / 2
  have four : 4 ≤ t := by
    have lg := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^8 ≤ k from large)
    dsimp [t];omega
  have sq (j : ℕ) (hj : 4 ≤ j) : j^2 ≤ 2^j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 4+(i+1)=(4+i)+1 by omega,pow_succ 2 (4+i)]
      calc
        (4+i+1)^2 ≤ (4+i)^2*2 := by
          have identity : (4+i+1)^2 + (i^2+6*i+7) = (4+i)^2*2 := by ring
          exact Nat.le.intro identity
        _ ≤ _ := Nat.mul_le_mul_right 2 (ih (by omega))
  have enough : 2^t*t^2 ≤ k := calc
    2^t*t^2 ≤ 2^t*2^t := Nat.mul_le_mul_left _ (sq t four)
    _ = 2^(t+t) := (pow_add 2 t t).symm
    _ ≤ 2^Nat.log 2 k := Nat.pow_le_pow_right (by decide) (by dsimp [t];omega)
    _ ≤ k := Nat.pow_log_le_self _ (by omega)
  exact collision_scale hn bound enough one two

end OMA.KempnerNeighbors


namespace OMA.R_oeis_a099118_R2
open OMA.KempnerNeighbors OMA.S_oeis_a099118

/-- Distinct-prime semiprimes as candidate common values. -/
def H1 : Prop := ∀ n m p q : ℕ, 0 < n → p.Prime → q.Prime → p≠q → m=p*q →
  m ≤ Nat.log 2 n * Nat.log 2 (n+1) → n*(n+1)∣m.factorial →
  p^((m-1).factorial.factorization p+1)∣n →
  ¬q^((m-1).factorial.factorization q+1)∣n+1

/-- The extra cofactor h sharpens the logarithmic bound for all other
possible common values. -/
def H2 : Prop := ∀ n m p q h : ℕ, 0 < n → p.Prime → q.Prime → p≠q →
  2 ≤ h → m=p*q*h → h*m ≤ Nat.log 2 n * Nat.log 2 (n+1) → n*(n+1)∣m.factorial →
  p^((m-1).factorial.factorization p+1)∣n →
  ¬q^((m-1).factorial.factorization q+1)∣n+1

theorem necessary (claim : type_of% @OMA.S_oeis_a099118.main) : H1 ∧ H2 := by
  constructor
  · intro n m p q N P Q _ E _ D U V
    exact claim n N (implication N (E ▸ Nat.mul_pos P.pos Q.pos) P Q D U V)
  · intro n m p q h N P Q _ H E _ D U V
    exact claim n N (implication N (E ▸ Nat.mul_pos (Nat.mul_pos P.pos Q.pos) (by omega)) P Q D U V)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099118.main := by
  intro A B n hn hit
  let m := kempner n
  have next : kempner (n+1)=m := hit.symm
  have pos : 0 < m := by
    by_contra! h
    have E : kempner (n+1)=0 := by omega
    have D := (least_fact (Nat.succ_pos n)).1
    rw [E] at D
    change n+1∣1 at D
    have := Nat.le_of_dvd (by decide : 0 < 1) D;omega
  have cop : n.Coprime (n+1) := by simp [Nat.coprime_self_add_right]
  obtain ⟨p,q,h,P,Q,diff,H,E,U,V,small⟩ := two_distinct_primes hn (Nat.succ_pos n) pos cop rfl next
  have sec : n+1 ∣ m.factorial := by rw [←next];exact (least_fact (Nat.succ_pos n)).1
  have D := cop.mul_dvd_of_dvd_of_dvd (least_fact hn).1 sec
  by_cases h1 : h=1
  · subst h; simp only [mul_one,one_mul] at E small; exact A n m p q hn P Q diff E small D U V
  · exact B n m p q h hn P Q diff (by omega) E small D U V

end OMA.R_oeis_a099118_R2
