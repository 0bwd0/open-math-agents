import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2

/-!
# Complementary odd divisors in the Gaussian factors of a fixed-core balance

For a binary exponent a = 2m with m odd, all fixed forced ordinary primes
can be removed at once, independently of a. The remaining numerator is a
power of two and the remaining odd charge d divides the original core c.
Every sufficiently large balance allocates a proper divisor e of d to the
first Gaussian factor and d/e to the other. In particular the admissible
exponents are bounded for every core whose resulting charge is one or prime.

Counting the separated Gaussian layer divisors also gives Ω(m) ≤ Ω(c)+1
for every original balance, counting prime factors with multiplicity.
The analogous inequality is imposed on the normalized charge.

The second hypothesis asks only about the two explicit Gaussian component
equations with their exact binary-index relation and divisor inequality.
For reduced charge at most 301 a binary exponent is at most 198. For
larger charges the first component avoids 77 explicit divisors; any
remaining prime square with prime at least 100000 requires ordinary 3,
which forces 5 to divide the core and 3 to divide neither the core nor U.
The two prime-square forests are separated by the complete list of their
42 ordinary prefixes up to 655. Other composite charges remain open.

The Gaussian factorization, dyadic weight, component and Mersenne-leaf proofs
reuse work of dogaozden, TexanJimBo (PR 59230), futurum-dev (PR 65946),
VestigeClub (PR 46557), adammcarter, and the earlier fixed-core reductions.
The odd-core factorization follows Denyven (PR 45259).
-/


namespace Erdos1052.AurifeuilleTower




lemma cast_F (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n - 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

lemma cast_G (n : ℕ) : ((((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℤ) = ((⟨1,1⟩ : GaussianInt) ^ n + 1).norm :=
  Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

/-- Norms preserve divisibility in the Gaussian integers. -/
lemma norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

theorem factor_dvd {n m : ℕ} (h : n ∣ m) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) :=
  norm_dvd (dvd_pow_sub_one_of_dvd h)

theorem other_factor_dvd (n k : ℕ) (hk : Odd k) : (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) ∣ (((⟨1,1⟩ : GaussianInt)^(n * k)+1).norm.natAbs) := by
  apply norm_dvd
  simpa [pow_mul] using hk.add_dvd_pow_add_pow ((⟨1,1⟩ : GaussianInt) ^ n) (1 : GaussianInt)

theorem factor_pair {n : ℕ} (hn : Odd n) : (((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) = 4 ^ n + 1 := by
  obtain ⟨k, hk⟩ := hn
  have hshape : n = 2 * k + 1 := by omega
  have h4 : (⟨1,1⟩ : GaussianInt) ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
  have h2 : (⟨1,1⟩ : GaussianInt) ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
  have hprod : ((⟨1,1⟩ : GaussianInt) ^ n - 1) * ((⟨1,1⟩ : GaussianInt) ^ n + 1) = (⟨1,1⟩ : GaussianInt) ^ (4 * k) * (⟨1,1⟩ : GaussianInt) ^ 2 - 1 := by
    rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
    ring
  apply Int.ofNat_injective
  change (((((⟨1,1⟩ : GaussianInt)^n-1).norm.natAbs) * (((⟨1,1⟩ : GaussianInt)^n+1).norm.natAbs) : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
  rw [hshape, pow_add, pow_mul]
  simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
  ring_nf
  rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
  have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
    change (((-4 : ℤ) : GaussianInt)^k).re = _
    rw [← Int.cast_pow, Zsqrtd.re_intCast]
  have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
    change (((-4 : ℤ) : GaussianInt)^k).im = _
    rw [← Int.cast_pow, Zsqrtd.im_intCast]
  rw [hreal, himag]
  ring

private lemma coordinates_of_odd_power (j : ℕ) :
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
    ((((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = (2 : ℤ)^j) ∨ ((⟨1,1⟩ : GaussianInt) ^ (2*j+1)).im = -(2 : ℤ)^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
      show (⟨1,1⟩ : GaussianInt)^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
    simp only [mul_zero, neg_one_mul, zero_add, add_zero]
    rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp

/-- The two coherent Gaussian factors have the two opposite deviations from 2^m+1. -/
theorem opposite_deviations {m j : ℕ} (e : m=2*j+1) :
    ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) = 2^m+1+2^(j+1)) ∨
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) + 2^(j+1) = 2^m+1 ∧ (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) = 2^m+1+2^(j+1)) := by
  let x := (⟨1,1⟩ : GaussianInt)^m
  have hn : x.norm = (2:ℤ)^m := by
    change (Zsqrtd.normMonoidHom ((⟨1,1⟩ : GaussianInt)^m)) = _
    rw [map_pow, show Zsqrtd.normMonoidHom (⟨1,1⟩ : GaussianInt) = 2 by decide]
  have hf : ((((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) : ℤ) = x.norm + 1 - 2*x.re := by
    rw [cast_F]; change (x-1).norm = _
    simp [Zsqrtd.norm]
    ring
  have hg : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) : ℤ) = x.norm + 1 + 2*x.re := by
    rw [cast_G]; change (x+1).norm = _
    simp [Zsqrtd.norm]
    ring
  have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
    dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
  rw [hn] at hf hg
  push_cast at hf hg
  rcases signs with h | h
  · left; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith
  · right; rw [h] at hf hg
    constructor <;> zify <;> rw [pow_succ] <;> linarith

end Erdos1052.AurifeuilleTower

namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

theorem weight_balance (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {c a V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hp : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*V*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*(∏ p ∈ S,p)) :
    w (2^a+1) + w V + (∑ p ∈ S, w (1+p)) = a+1+w c+(∑ p ∈ S, Nat.clog 2 p) := by
  have h := congrArg w bal
  have hP : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have hQ : (∏ p ∈ S, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [weight_mul shape (x := (2^a+1)*V) (mul_ne_zero (by positivity) hV) hQ,
      weight_mul shape (x := 2^a+1) (by positivity) hV, weight_mul shape (x := 2^(a+1)*c) (mul_ne_zero (by positivity) hc) hP,
      weight_mul shape (x := 2^(a+1)) (by positivity) hc, weight_two_pow shape,
      weight_prod shape S (fun p => 1+p) (fun _ _ => by omega),
      weight_prod shape S (fun p => p) (fun p h => (hp p h).ne_zero)] at h
  have primes : (∑ p ∈ S, w p) = ∑ p ∈ S, Nat.clog 2 p :=
    sum_congr rfl (fun p hs => weight_prime shape (hp p hs))
  omega

end
end OMA.GaussianWeight

namespace OMA.GaussianWeight
open Finset
open Erdos1052.AurifeuilleTower


private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A dyadic majorant of a lower Aurifeuillean conjugate is sharp only
at a prime. The deficit `delta` satisfies `delta² = 2*D−1`. Every prime
divisor of `D` is 1 modulo 4 and therefore misses its next dyadic power
by at least three. -/
theorem prime_of_square_deficit {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (sq : delta^2+1=2*D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t ∣ D := Nat.minFac_dvd _
  have t2 : t≠2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr (h ▸ div))
  have ot := Nat.odd_iff.mp (pt.odd_of_ne_two t2)
  have hdiv : t∣delta^2+1 := sq ▸ div.mul_left 2
  let : Fact t.Prime := ⟨pt⟩
  have modr : t%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=t) (y:=(delta:ZMod t)) (by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h
    linear_combination h)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have etwo : 2≤e := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
    norm_num at small
    have lower := pt.two_le
    omega
  have fits : t+3 ≤ 2^e := by
    have binary : 4∣2^e := by
      change (2:ℕ)^2 ∣ 2^e
      exact pow_dvd_pow 2 etwo
    omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum = e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have gap := Nat.mul_le_mul fits (major k kpos.ne')
  have small : 3*k ≤ delta := by nlinarith only [gap,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  have mulhi := Nat.mul_le_mul_right k tk
  have squares := Nat.mul_le_mul small small
  nlinarith only [sq,hk,squares,mulhi,kpos]

theorem lower_conjugate_prime {j m D : ℕ} (hj : 0<j) (idx : m=2*j+1)
    (low : D+2^(j+1)=2^m+1) (wd : (D.primeFactorsList.map (Nat.clog 2)).sum ≤ m) : D.Prime := by
  let x : ℕ := 2^j
  have big : 2≤x := Nat.le_self_pow hj.ne' 2
  have power : 2^m=2*x^2 := by
    rw [idx,pow_succ,Nat.mul_comm 2 j,pow_mul]; ring
  have shape : D+2*x=2*x^2+1 := by simpa [power,pow_succ,x,Nat.mul_comm] using low
  let delta := 2*x-1
  have dl : delta+1=2*x := by dsimp [delta]; omega
  have nontriv : 1<D := by nlinarith only [shape,big,Nat.mul_le_mul_left x big]
  have parity : Odd D := Nat.odd_iff.mpr (by omega)
  apply prime_of_square_deficit nontriv parity (M:=m) (delta:=delta) (by omega) _ wd
  have h := congrArg (fun z : ℕ => z^2) dl
  nlinarith only [h,shape,dl]

/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight

namespace Erdos1052.GaussianChainObstruction

/-- The Φ₆ factor in Φ₆(y⁵) is proper when y is a nontrivial power of two.
We use the polynomial expressions after translating y by one so that all
coefficients are natural numbers. -/
theorem multiple_of_five {l : ℕ} (hl : 5≤l) (hd : 5∣l) :
    ¬(2^l*(2^l-1)+1).Prime := by
  obtain ⟨k,hk⟩ := hd
  have kpos : 1≤k := by omega
  let t := 2^k-1
  have tk : 2^k=t+1 := by dsimp [t]; have := Nat.two_pow_pos k; omega
  have tpos : 1≤t := by have := Nat.pow_le_pow_right (by decide : 0<2) kpos; omega
  have powl : 2^l=(t+1)^5 := by rw [hk,Nat.mul_comm 5 k,pow_mul,tk]
  have subl : 2^l-1=t^5+5*t^4+10*t^3+10*t^2+5*t := by
    have h : 2^l=(t^5+5*t^4+10*t^3+10*t^2+5*t)+1 := by rw [powl]; ring
    omega
  let f := t^2+t+1
  let g := t^8+9*t^7+35*t^6+76*t^5+99*t^4+76*t^3+30*t^2+4*t+1
  have fac : 2^l*(2^l-1)+1=f*g := by rw [subl,powl]; dsimp [f,g]; ring
  have hf : 2≤f := by dsimp [f]; omega
  have hg : 1<g := by dsimp [g]; omega
  apply Nat.not_prime_of_dvd_of_lt (m:=f)
  · exact ⟨g,fac⟩
  · exact hf
  · rw [fac]; simpa using Nat.mul_lt_mul_of_pos_left hg (by omega : 0<f)

/-- The ten possible powers of 2 modulo 11 reach every nonzero residue.
Outside exponent 0 modulo 10 this supplies a composite term by u=10. -/
theorem eleven_witness {l : ℕ} (hl : 10≤l) (hn : ¬10∣l) :
    ∃ u : ℕ, 1≤u ∧ u≤10 ∧ 11∣2^u*(2^l-1)+1 ∧ 11<2^u*(2^l-1)+1 := by
  have table : ∀ r : Fin 10, r.val≠0 → ∃ u : Fin 11, 1≤u.val ∧
      (2:ZMod 11)^u.val*((2:ZMod 11)^r.val-1)+1=0 := by decide
  have eqmod : (2:ZMod 11)^l=(2:ZMod 11)^(l%10) := by
    calc
      _ = (2:ZMod 11)^(l%10+10*(l/10)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,mul_one]
  obtain ⟨u,up,uz⟩ := table ⟨l%10,Nat.mod_lt _ (by decide)⟩
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have divisor : 11∣2^u.val*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ 11).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,eqmod]
    exact uz
  have sl : 2^10 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have growth := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos u.val)
  exact ⟨u.val,up,by have := u.isLt; omega,divisor,by norm_num at sl; omega⟩

theorem chain_obstruction {l : ℕ} (hl : 10≤l) :
    ∃ u : ℕ, 1≤u ∧ u≤l+1 ∧ ¬(2^u*(2^l-1)+1).Prime := by
  by_cases h : 10∣l
  · exact ⟨l,by omega,by omega,multiple_of_five (by omega) ((by decide : 5∣10).trans h)⟩
  obtain ⟨u,up,ub,div,big⟩ := eleven_witness hl h
  exact ⟨u,up,by omega,Nat.not_prime_of_dvd_of_lt div (by decide) big⟩

set_option maxRecDepth 8192 in
/-- The full chain consists of primes exactly when l=1, when it is 3,5. -/
theorem all_prime_iff {l : ℕ} :
    (∀ u : ℕ, 1≤u → u≤l+1 → (2^u*(2^l-1)+1).Prime) ↔ l=1 := by
  constructor
  · intro all
    by_contra ne
    by_cases hl : 10≤l
    · obtain ⟨u,lo,hi,comp⟩ := chain_obstruction hl
      exact comp (all u lo hi)
    let pick (j : Fin 10) : ℕ := if j.val=2 ∨ j.val=4 then 3 else if j.val=6 then 2 else 1
    have table : ∀ j : Fin 10, j.val≠1 → 1≤pick j ∧ pick j≤j.val+1 ∧
        ¬(2^(pick j)*(2^j.val-1)+1).Prime := by decide
    obtain ⟨lo,hi,comp⟩ := table ⟨l,by omega⟩ ne
    exact comp (all _ lo hi)
  · rintro rfl u lo hi
    interval_cases u <;> decide

end Erdos1052.GaussianChainObstruction

namespace Erdos1052.GaussianChainObstruction

set_option maxRecDepth 8192 in
/-- Among the final six terms of the lower-conjugate chain, one is composite.
For odd l its penultimate term already has divisor 3. -/
theorem composite_near_top {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : ℕ, 1 ≤ v ∧ v ≤ l+1 ∧ l ≤ v+4 ∧ (Odd l → l ≤ v) ∧
      ¬(2^v*(2^l-1)+1).Prime := by
  by_cases small : l < 6
  · have tab : ∀ i : Fin 6, 2 ≤ i.val → ∃ v : Fin 7, 1 ≤ v.val ∧ v.val ≤ i.val+1 ∧
        i.val ≤ v.val+4 ∧ (Odd i.val → i.val ≤ v.val) ∧
        ¬(2^v.val*(2^i.val-1)+1).Prime := by decide
    obtain ⟨v,h⟩ := tab ⟨l,small⟩ hl
    exact ⟨v.val,h⟩
  by_cases twenty : 20 ∣ l
  · exact ⟨l,by omega,by omega,by omega,fun _ => le_rfl,
      multiple_of_five (by omega) ((by decide : 5∣20).trans twenty)⟩
  let k (r : ℕ) := if r%2=1 then 1 else if r=4 then 2 else if r=8 ∨ r=16 then 5 else 0
  let q (r : ℕ) := if r%2=1 then 3 else if r%4=2 then 5 else if r=12 then 41 else 11
  have tab : ∀ r : Fin 20, r.val≠0 → k r.val ≤ 5 ∧ 2 ≤ q r.val ∧ q r.val ≤ 41 ∧
      (r.val%2=1 → k r.val=1) ∧ (2 : ZMod (q r.val))^20=1 ∧
      (2 : ZMod (q r.val))^((r.val+21-k r.val)%20)*((2 : ZMod (q r.val))^r.val-1)+1=0 := by
    decide
  let r := l%20
  obtain ⟨kl,ql,qh,ko,period,zero⟩ := tab ⟨r,Nat.mod_lt _ (by decide)⟩
    (fun h => twenty (Nat.dvd_of_mod_eq_zero h))
  change k r ≤ 5 at kl
  change 2 ≤ q r at ql
  change q r ≤ 41 at qh
  change r%2=1 → k r=1 at ko
  let v := l+1-k r
  have vm : v%20=(r+21-k r)%20 := by dsimp [v,r] at *; omega
  have reduce (i : ℕ) : (2:ZMod (q r))^i=(2:ZMod (q r))^(i%20) := by
    calc
      _ = (2:ZMod (q r))^(i%20+20*(i/20)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have dv : q r ∣ 2^v*(2^l-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<2)),
      Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,reduce v,reduce l,vm]
    exact zero
  have pos : 2^6 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have lo := Nat.le_mul_of_pos_left (2^l-1) (Nat.two_pow_pos v)
  refine ⟨v,by simp only [v]; omega,by simp only [v]; omega,by simp only [v]; omega,?_,
    Nat.not_prime_of_dvd_of_lt dv ql (by norm_num at pos; omega)⟩
  intro odd
  have parity := Nat.odd_iff.mp odd
  have kr := ko (by dsimp [r]; omega)
  simp only [v]; omega

end Erdos1052.GaussianChainObstruction

namespace OMA.LocalChainDescent
open Finset
open OMA.GaussianWeight (prime_near_dyadic lower_conjugate_prime weight_mul weight_prime)

/-- A prime in the core occurs strictly above each known composite, provided the
lower conjugate and the shifted simple primes in this descending chain are tight. -/
theorem above_composite {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1))
    {v : ℕ} (vpos : 1≤v) (vle : v≤l+1) (comp : ¬(2^v*(2^l-1)+1).Prime) :
    ∃ p∈c.primeFactors, ∃ u, v<u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  classical
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  change ((R (l+1)).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1 at cap
  have xl : 4 ≤ (2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) hl
  have start (u : ℕ) : 1 < R u := by
    dsimp [R]; nlinarith only [xl,Nat.one_le_pow u 2 (by decide),Nat.sub_add_cancel (by omega : 1≤2^l)]
  have delta (u : ℕ) : R u + (2^u-1) = 2^(l+u) := by
    have xu := Nat.sub_add_cancel (by omega : 1≤2^l)
    have yu := Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))
    have h := congrArg (fun z : ℕ => 2^u*z) xu
    dsimp [R]
    rw [pow_add,Nat.mul_comm (2^l)]
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have root_pr : (R (l+1)).Prime := by
    apply lower_conjugate_prime (j:=l) (m:=2*l+1) (by omega) rfl _ cap
    have d := delta (l+1)
    rw [show l+(l+1)=2*l+1 by omega] at d
    have := Nat.one_le_pow (l+1) 2 (by decide)
    omega
  have odd (u : ℕ) (hu : 1≤u) : Odd (R u) := by
    apply Nat.odd_iff.mpr
    have h : 2∣2^u*(2^l-1) := (dvd_pow_self 2 (by omega : u≠0)).mul_right _
    dsimp [R]; omega
  have next (u : ℕ) : 1+R (u+1)=2*R u := by dsimp [R]; rw [pow_succ]; ring
  have vlt : v<l+1 := lt_of_le_of_ne vle (fun eq => comp (eq ▸ root_pr))
  by_contra missing
  have off (u : ℕ) (hu : v<u) (hv : u≤l+1) (pr : (R u).Prime) : ¬R u∣c := by
    intro hd
    exact missing ⟨R u,Nat.mem_primeFactors.mpr ⟨pr,hd,hc.ne'⟩,u,hu,hv,rfl⟩
  have rootS : R (l+1)∈S := by
    apply (entry root_pr (odd _ (by omega)) _).resolve_left (off _ (by omega) (by omega) root_pr)
    exact dvd_mul_right ..
  have chain (u : ℕ) (hu : v≤u) (hv : u≤l+1) :
      (R u).Prime ∧ (v<u → R u∈S) := by
    revert hu
    induction hv using Nat.decreasingInduction with
    | of_succ u h ih =>
      intro hu
      have prior := ih (by omega)
      have prS := prior.2 (by omega)
      have wshift := shift (u+1) (by omega) (by omega) prS
      rw [next,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by decide) (by have := start u; omega),
          weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) Nat.prime_two] at wshift
      have up : R (u+1) ≤ 2^(l+(u+1)) := by have := delta (u+1); omega
      have cp := Nat.clog_le_of_le_pow up
      have wc : ((R u).primeFactorsList.map (Nat.clog 2)).sum ≤ l+u := by
        change 1+((R u).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (R (u+1)) at wshift
        omega
      have lo := Nat.pow_le_pow_right (by decide : 0<2) (show u≤l by omega)
      have pos := Nat.one_le_pow u 2 (by decide)
      have gap : (2^u-1)^2<R u := by
        unfold R
        have hmul := Nat.mul_le_mul_left (2^u) (Nat.sub_le_sub_right lo 1)
        have hpred := Nat.sub_add_cancel pos
        nlinarith only [hmul,hpred]
      have pcur := prime_near_dyadic (start u) (odd _ (by omega)) (delta u).symm gap wc
      refine ⟨pcur,fun two => (entry pcur (odd _ (by omega)) ?_).resolve_left (off _ two (by omega) pcur)⟩
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) prS)
      rw [next]; exact dvd_mul_left ..
    | self => exact fun _ => ⟨root_pr,fun _ => rootS⟩
  exact comp (chain v le_rfl vle).1

/-- The near-top obstruction in its local form. -/
theorem local_witness {l c : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c)
    (entry : ∀ {z : ℕ}, z.Prime → Odd z → z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p)) → z∣c ∨ z∈S)
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1)
    (shift : ∀u, 2≤u → u≤l+1 → 2^u*(2^l-1)+1∈S →
      ((1+(2^u*(2^l-1)+1)).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 (2^u*(2^l-1)+1)) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ l≤u+3 ∧ (Odd l → u=l+1) ∧ p=2^u*(2^l-1)+1 := by
  obtain ⟨v,lo,hi,gap,odd,comp⟩ := Erdos1052.GaussianChainObstruction.composite_near_top hl
  obtain ⟨p,hp,u,uv,ul,repr⟩ := above_composite hl hc entry cap shift lo hi comp
  exact ⟨p,hp,u,by omega,ul,by omega,fun o => by have := odd o; omega,repr⟩

theorem entry_of_product {k c z : ℕ} {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (pz : z.Prime) (oz : Odd z) (src : z∣2^k*c*(∏p∈S,p)) : z∣c ∨ z∈S := by
  rcases pz.dvd_mul.mp src with hd | hd
  · rcases pz.dvd_mul.mp hd with ht | ht
    · have hz := pz.dvd_of_dvd_pow ht
      have := (Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp hz
      exact False.elim ((Nat.not_even_iff_odd.mpr oz) (by rw [this]; decide))
    · exact Or.inl ht
  · obtain ⟨s,hs,dv⟩ := (pz.prime.dvd_finsetProd_iff _).mp hd
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq pz (prime s hs)).mp dv).symm ▸ hs)

/-- Local descent inside a full flat balance. -/
theorem flat_witness {l c U : ℕ} (hl : 2≤l) {S : Finset ℕ} (hc : 0<c) (prime : ∀p∈S,p.Prime)
    (flat : (2^(4*l+2)+1)*U*(∏p∈S,(1+p))=2^(4*l+2+1)*c*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) :
    ∃ p∈c.primeFactors, ∃ u, 2≤u ∧ u≤l+1 ∧ p=2^u*(2^l-1)+1 := by
  let R := fun u : ℕ => 2^u*(2^l-1)+1
  have pair : R (l+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
    have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
    have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
    dsimp [R]
    rw [A,B,pow_succ 2 l]
    obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by have := Nat.two_pow_pos l; omega⟩
    rw [hy]
    simp only [Nat.add_sub_cancel]
    ring
  have inc : R (l+1)∣(2^(4*l+2)+1)*U := dvd_mul_of_dvd_left (Dvd.intro _ pair) _
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z) (dv : z∣R (l+1)*(∏p∈S,(1+p))) : z∣c ∨ z∈S := by
    apply entry_of_product prime pz oz
    rw [←flat]; exact dv.trans (Nat.mul_dvd_mul inc (dvd_refl _))
  obtain ⟨p,hp,u,lo,hi,_,_,repr⟩ := local_witness hl hc entry cap (fun _ _ _ h => shift _ h)
  exact ⟨p,hp,u,lo,hi,repr⟩

/-- A closed simple-prime component with a single tight lower root cannot
balance a power of two after l=1. -/
theorem pure_impossible {l : ℕ} (hl : 2≤l) {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (flat : (2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))=2^(2*l+1)*(∏p∈S,p))
    (cap : ((2^(l+1)*(2^l-1)+1).primeFactorsList.map (Nat.clog 2)).sum ≤ 2*l+1) (shift : ∀p∈S,((1+p).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 p) : False := by
  have entry {z : ℕ} (pz : z.Prime) (oz : Odd z)
      (dv : z∣(2^(l+1)*(2^l-1)+1)*(∏p∈S,(1+p))) : z∣1 ∨ z∈S := by
    apply entry_of_product prime pz oz
    rwa [mul_one,←flat]
  obtain ⟨p,hp,_⟩ := local_witness hl (by decide : 0<1) entry cap (fun _ _ _ h => shift _ h)
  simp at hp

end OMA.LocalChainDescent

namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩


end OMA.LayerBudget

namespace OMA.ElevenComponent
open Finset OMA.LayerBudget

/-- A component rooted at one factor of the left-hand seed. Its odd exception
is charged with at most the multiplicity of the global prime-power core. -/
theorem component_divisor {C D k p s : ℕ} {P : Finset ℕ}
    (pp : p.Prime) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ q≠p)
    (balance : C*D*(∏q∈P,(q+1))=2^k*p^s*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t v : ℕ, v ≤ s ∧
      C*(∏q∈T,(q+1))=2^t*p^v*(∏q∈T,q) ∧
      C≤2^t*p^v ∧ 2^t*p^v*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣p^s) : q∈({p}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr pp).mp (pr.dvd_of_dvd_pow dvd))
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉({p}:Finset ℕ) := by simpa using (ordinary q h).2.2
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*p^s*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*p^s*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*p^s*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,w,du,dw,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  obtain ⟨v,vs,rv⟩ := (Nat.dvd_prime_pow pp).mp dw
  rw [rt,rv] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*p^v*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,v,vs,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*p^v*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower

theorem gaussian_margins {m l : ℕ} (idx : m=2*l+1) (large : 6≤l) :
    31*2^m ≤ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 32*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ≤ 33*2^m := by
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hp : 64≤(2:ℕ)^l := Nat.pow_le_pow_right (by decide : 0<2) large
  have mul := Nat.mul_le_mul_left (2^(l+1)) hp
  rw [←split] at mul
  have pos : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
  rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega

end OMA.ElevenComponent

namespace OMA.ElevenComponent
open Finset Erdos1052.AurifeuilleTower OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent

namespace OMA.GeneralComponent
open Finset OMA.LayerBudget OMA.GaussianWeight Erdos1052.AurifeuilleTower
theorem component_divisor {C D k c : ℕ} {P : Finset ℕ}
    (hc : 0<c) (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (balance : C*D*(∏q∈P,(q+1))=2^k*c*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ t d : ℕ, d ∣ c ∧
      C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) ∧
      C≤2^t*d ∧ 2^t*d*(∏q∈P,q)≤C*(∏q∈P,(q+1)) := by
  classical
  have pair q (h : q∈P) := And.intro (ordinary q h).1 (ordinary q h).2.1
  have kernel (q : ℕ) (pr : q.Prime) (dvd : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pr,dvd,hc.ne'⟩
  obtain ⟨_,_,uni,sep,_,_,_,_⟩ := Generic.facts pair kernel balance
  have off (q : ℕ) (h : q∈P) : q∉c.primeFactors := fun pm => (ordinary q h).2.2 (Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨T,sub,roots,edge,_,inc⟩ := component_set (P:=P) (C:=C) (S:=C) (D:=1) dvd_rfl
    (fun q h => uni q (pair q h).1 (pair q h).2 (off q h))
    (fun q h => sep q (pair q h).1 (pair q h).2 (off q h))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
    (fun q h d => False.elim ((pair q h).1.not_dvd_one d))
  let X := C*(∏q∈T,(q+1))
  have occurs (q : ℕ) (hq : q∈P) : q∣X ↔ q∈T := by
    constructor
    · intro hd
      rcases (pair q hq).1.dvd_mul.mp hd with root|above
      · exact (roots q hq root).mpr root
      · obtain ⟨r,hr,d⟩ := ((pair q hq).1.prime.dvd_finsetProd_iff _).mp above
        exact (edge q hq r (sub hr) d).mpr hr
    · intro hq
      rcases inc q hq with root|⟨r,hr,d⟩
      · exact root.mul_right _
      · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
  obtain ⟨H,output⟩ := Finset.prod_primes_dvd X (fun q h => (pair q (sub h)).1.prime)
    (fun q h => (occurs q (sub h)).mpr h)
  have posT : 0<∏q∈T,q := Finset.prod_pos (fun q h => (pair q (sub h)).1.pos)
  have right : (∏q∈T,q)*(H*(D*(∏q∈P\T,(q+1)))) =
      (∏q∈T,q)*(2^k*c*(∏q∈P\T,q)) := by
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)] at balance
    change C*D*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))=
      2^k*c*((∏q∈P\T,q)*(∏q∈T,q)) at balance
    change C*(∏q∈T,(q+1))=(∏q∈T,q)*H at output
    calc _ = (C*(∏q∈T,(q+1)))*(D*(∏q∈P\T,(q+1))) := by rw [output]; ring
         _ = _ := by linear_combination balance
  have hdiv : H∣2^k*c*(∏q∈P\T,q) := ⟨_,(Nat.eq_of_mul_eq_mul_left posT right).symm⟩
  have cop : H.Coprime (∏q∈P\T,q) := Nat.Coprime.prod_right (fun q h => by
    obtain ⟨hp,nt⟩ := Finset.mem_sdiff.mp h
    exact ((pair q hp).1.coprime_iff_not_dvd.mpr fun d =>
      nt ((occurs q hp).mp (output ▸ d.mul_left _))).symm)
  obtain ⟨u,d,du,dd,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (cop.dvd_of_dvd_mul_right hdiv)
  obtain ⟨t,_,rt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  rw [rt] at eq
  subst H
  have lower (A : Finset ℕ) : (∏q∈A,q) ≤ ∏q∈A,(q+1) :=
    Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
  have coeq : C*(∏q∈T,(q+1))=2^t*d*(∏q∈T,q) := by simpa only [Nat.mul_comm (∏q∈T,q)] using output
  refine ⟨T,sub,t,d,dd,coeq,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C (lower T)).trans coeq.le) posT
  · rw [←Finset.prod_sdiff sub (f:=fun q : ℕ => q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ => q)]
    change 2^t*d*((∏q∈P\T,q)*(∏q∈T,q))≤C*((∏q∈P\T,(q+1))*(∏q∈T,(q+1)))
    calc _ = (∏q∈P\T,q)*(C*(∏q∈T,(q+1))) := by rw [coeq]; ring
         _ ≤ (∏q∈P\T,(q+1))*(C*(∏q∈T,(q+1))) := Nat.mul_le_mul_right _ (lower _)
         _ = _ := by ring

theorem no_lower {m l H t N d : ℕ} (idx : m=2*l+1) (dl : d≤l)
    (gap : 2^m+1≤H+2^(l+1)) (lo : H≤2^t*N) (small : N<2^d) : m<t+d := by
  by_contra! h
  let A := 2^(m-d)
  have prod : A*2^d=2^m := by dsimp [A]; rw [←pow_add]; congr 1; omega
  have shift : 2^(l+1)≤A := Nat.pow_le_pow_right (by decide) (by omega)
  have raised := Nat.mul_le_mul_left A (show N+1≤2^d by omega)
  rw [Nat.mul_add,Nat.mul_one,prod] at raised
  have lower := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide : 0<2) (by omega : t ≤ m-d))
  change 2^t*N ≤ A*N at lower
  omega

theorem F_pure_impossible {m l : ℕ} (idx : m=2*l+1) (lg : 6≤l) {T : Finset ℕ}
    (tp : ∀q∈T,q.Prime) (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) : False := by
  have lower := (OMA.ElevenComponent.gaussian_margins idx lg).1
  have pos_l := Nat.two_pow_pos l
  have zpos : 0<(2:ℕ)^m := by positivity
  obtain ⟨w,shift,_⟩ := OMA.ElevenComponent.tight_pure_component tp (by omega : 2^m<2*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) eq
  have major := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) (by omega : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≠0)
  rw [w] at major
  have sel : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)+2^(l+1)=2^m+1 := by rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> omega
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have hmul := congrArg (fun x : ℕ => 2^(l+1)*x) (Nat.sub_add_cancel (Nat.one_le_pow l 2 (by decide)))
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  have shape : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)=2^(l+1)*(2^l-1)+1 := by omega
  rw [shape,idx] at eq w
  exact OMA.LocalChainDescent.pure_impossible (by omega) tp (by simpa only [Nat.add_comm 1] using eq) w.le shift
end OMA.GeneralComponent

namespace OMA.GeneralDirectCap
open Finset
theorem unitary_ge {c : ℕ} (hc : 0<c) : c≤∏p∈c.primeFactors,(1+p^c.factorization p) := by
  calc c = ∏p∈c.primeFactors,p^c.factorization p := (Nat.prod_factorization_pow_eq_self hc.ne').symm
       _ ≤ _ := Finset.prod_le_prod' fun p _ => by omega


end OMA.GeneralDirectCap

/- Strip a fixed, checkable set of ordinary primes before estimating the
remaining core. The same certificate applies to every admissible exponent. -/
namespace OMA.ResidualClosure
open Finset

/-- Trace a missing prime upwards inside the finite certificate. Its largest
missing member is forced either by the fixed source or by a larger member. -/
theorem support {V U c k : ℕ} (hc : 0<c) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (cert : ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧
      (q∣V*U ∨ ∃r∈T,q<r ∧ q∣r+1)) : T⊆S := by
  classical
  have eq : (V*U)*1*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) := by simpa using flat
  obtain ⟨step,seed,_⟩ := OMA.LayerBudget.Generic.facts (N:=c.primeFactors) ord
    (fun p pp d=>Nat.mem_primeFactors.mpr ⟨pp,d,hc.ne'⟩) eq
  by_contra ns
  obtain ⟨r,rt,rs⟩ := Finset.not_subset.mp ns
  let B := T\S
  have bn : B.Nonempty := ⟨r,Finset.mem_sdiff.mpr ⟨rt,rs⟩⟩
  let q := B.max' bn
  have qm : q∈B := B.max'_mem bn
  obtain ⟨qt,qs⟩ := Finset.mem_sdiff.mp qm
  obtain ⟨qp,q2,off,source⟩ := cert q qt
  have qc : q∉c.primeFactors := fun h=>off (Nat.dvd_of_mem_primeFactors h)
  apply qs
  rcases source with d | ⟨y,yt,lt,d⟩
  · exact seed q qp q2 qc d
  · apply step q qp q2 qc y _ d
    by_contra ys
    exact lt.not_ge (B.le_max' y (Finset.mem_sdiff.mpr ⟨yt,ys⟩))

/-- Reduce the exact balance by the common divisor of the two fixed products.
The remaining ordinary primes avoid every prime of the reduced core. -/
theorem normalize {V k U c : ℕ} (hc : 0<c) (cu : c≤U) {S T : Finset ℕ}
    (ord : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (sub : T⊆S) :
    let N := U*(∏q∈T,(q+1))
    let D := c*(∏q∈T,q)
    let g := N.gcd D
    let X := N/g
    let h := D/g
    0<h ∧ h≤X ∧ (∀q∈S\T,q.Prime ∧ q≠2 ∧ ¬q∣h) ∧
      V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) := by
  classical
  intro N D g X h
  have dp : 0<D := Nat.mul_pos hc (Finset.prod_pos (fun q t=>(ord q (sub t)).1.pos))
  have nd : D≤N := Nat.mul_le_mul cu (Finset.prod_le_prod' (fun q _=>Nat.le_succ q))
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ dp
  have gd : g∣D := Nat.gcd_dvd_right ..
  have gn : g∣N := Nat.gcd_dvd_left ..
  have dh : h*g=D := Nat.div_mul_cancel gd
  have nx : X*g=N := Nat.div_mul_cancel gn
  refine ⟨Nat.div_pos (Nat.le_of_dvd dp gd) gp,Nat.div_le_div_right nd,?_,?_⟩
  · intro q mem
    obtain ⟨qs,qt⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨pp,q2,qc⟩ := ord q qs
    refine ⟨pp,q2,fun div=>?_⟩
    have dd : q∣D := div.trans (dh ▸ dvd_mul_right h g)
    rcases pp.dvd_mul.mp dd with bad | d
    · exact qc bad
    · obtain ⟨r,rt,qr⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq pp (ord r (sub rt)).1).mp qr
      exact qt (eq ▸ rt)
  · apply Nat.eq_of_mul_eq_mul_right gp
    rw [←Finset.prod_sdiff sub (f:=fun q : ℕ=>q+1),←Finset.prod_sdiff sub (f:=fun q : ℕ=>q)] at flat
    calc _ = V*(X*g)*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(h*g)*(∏q∈S\T,q) := by rw [nx,dh]; dsimp [N,D]; linear_combination flat
         _ = _ := by ring


end OMA.ResidualClosure

/- Remove a known prefix and cancel its spent core and ordinary factors. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem peel {d C t : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (sub : P⊆Q) :
    let W := ∏q∈P,(q+1)
    let A := P.filter (fun r=>∀q∈P,¬r∣q+1)
    let X := Q\P
    ∃C', C'*(∏q∈X,(q+1))=2^t*((d/d.gcd W)*(∏r∈A,r))*(∏q∈X,q) := by
  classical
  intro W A X
  let G := d.gcd W
  let Y := P\A
  let B := ∏r∈Y,r
  have ap : A⊆P := filter_subset ..
  have wp : W≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _=>by omega)
  have gp : 0<G := Nat.gcd_pos_of_pos_left W dp
  have bp : 0<B := prod_pos (fun r h=>(ord r (sub (mem_sdiff.mp h).1)).1.pos)
  have ys : Y⊆W.primeFactors := by
    intro r hr
    obtain ⟨rp,no⟩ := mem_sdiff.mp hr
    by_contra out
    apply no
    refine mem_filter.mpr ⟨rp,?_⟩
    intro q hq dv
    exact out (Nat.mem_primeFactors.mpr ⟨(ord r (sub rp)).1,dv.trans (dvd_prod_of_mem (fun n:ℕ=>n+1) hq),wp⟩)
  have bw : B∣W := (prod_dvd_prod_of_subset Y W.primeFactors id ys).trans W.prod_primeFactors_dvd
  have cop : Nat.Coprime G B := Nat.Coprime.prod_right (fun r h=>
    ((ord r (sub (mem_sdiff.mp h).1)).1.coprime_iff_not_dvd.mpr (fun dv=>(ord r (sub (mem_sdiff.mp h).1)).2.2
      (dv.trans (Nat.gcd_dvd_left d W)))).symm)
  obtain ⟨V,hV⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right d W) bw
  refine ⟨C*V,?_⟩
  have splitw : (∏q∈X,(q+1))*W=(∏q∈Q,(q+1)) := prod_sdiff sub
  have splito : (∏q∈X,q)*(∏q∈P,q)=(∏q∈Q,q) := prod_sdiff sub
  have prodp : B*(∏r∈A,r)=(∏r∈P,r) := prod_sdiff ap
  have fd : d/G*G=d := Nat.div_mul_cancel (Nat.gcd_dvd_left d W)
  apply Nat.eq_of_mul_eq_mul_left (mul_pos gp bp)
  rw [←splitw,←splito,←prodp,hV] at flat
  calc
    _ = C*((∏q∈X,(q+1))*(G*B*V)) := by ring
    _ = _ := flat
    _ = _ := by nth_rw 1 [←fd]; ring
end OMA.MultiPrimePrefix


/- Enumerate the first remaining prime after a prefix. -/
namespace OMA.MultiPrimePrefix
open Finset
theorem next_form {d C t b q : ℕ} {Q P : Finset ℕ} (dp : 0<d)
    (ord : ∀r∈Q,r.Prime ∧ r≠2 ∧ ¬r∣d)
    (flat : C*(∏r∈Q,(r+1))=2^t*d*(∏r∈Q,r)) (pref : Q.filter (fun r=>r≤b)=P)
    (qm : q∈Q) (qb : b<q) (first : ∀y∈Q,b<y → q≤y) :
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    ∃I∈A.powerset,∃δ,δ∣d/d.gcd W ∧ ∃j≤Nat.log 2 (q+1), q+1=2^j*δ*(∏r∈I,r) := by
  classical
  intro W A
  let X := Q\P
  let n := q+1
  let z := ordCompl[2] n
  let j := n.factorization 2
  let k := (d/d.gcd W)*(∏r∈A,r)
  have psub : P⊆Q := pref ▸ filter_subset ..
  have ap : A⊆P := filter_subset ..
  have xp : ∀r∈X,b<r := by
    intro r h; by_contra! le
    exact (mem_sdiff.mp h).2 (pref ▸ mem_filter.mpr ⟨(mem_sdiff.mp h).1,le⟩)
  have qx : q∈X := mem_sdiff.mpr ⟨qm,fun h=>by have := (mem_filter.mp (pref.symm ▸ h : q∈Q.filter (fun r=>r≤b))).2; omega⟩
  obtain ⟨V,bal⟩ := peel dp ord flat psub
  change V*(∏r∈X,(r+1))=2^t*k*(∏r∈X,r) at bal
  have np : n≠0 := by dsimp [n]; omega
  have zp : 0<z := Nat.ordCompl_pos 2 np
  have eq : 2^j*z=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have oo := Nat.odd_iff.mp ((ord q qm).1.odd_of_ne_two (ord q qm).2.1)
  have two : 2∣n := by dsimp [n]; omega
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd np two
  have top : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) jp
  have zz : z<q := by
    have := (Nat.mul_le_mul_right z top).trans_eq eq
    have := (ord q qm).1.one_lt; dsimp [n] at *; omega
  have cop : Nat.Coprime z ((2^t)*(∏r∈X,r)) :=
    ((Nat.coprime_ordCompl Nat.prime_two np).symm.pow_right t).mul_right (Nat.Coprime.prod_right (fun r h=>
      ((ord r (mem_sdiff.mp h).1).1.coprime_iff_not_dvd.mpr (fun dv=>by
        have := Nat.le_of_dvd zp dv; have := first r (mem_sdiff.mp h).1 (xp r h); omega)).symm))
  have divides := ((Nat.ordCompl_dvd n 2).trans (dvd_prod_of_mem (fun r:ℕ=>r+1) qx)).mul_left V
  rw [bal] at divides
  change z∣2^t*k*(∏r∈X,r) at divides
  have zk : z∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using divides)
  obtain ⟨δ,v,hd,hv,split⟩ := exists_dvd_and_dvd_of_dvd_mul zk
  have pr (r : ℕ) (h : r∈A) : r.Prime := (ord r (psub (ap h))).1
  have square : Squarefree (∏r∈A,r) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun r hr s hs ne=>?_) (fun r h=>(pr r h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr r hr) (pr s hs)).mpr ne)
  have vin : v.primeFactors⊆A := by
    rw [←Nat.primeFactors_prod pr]
    exact Nat.primeFactors_mono hv (prod_ne_zero_iff.mpr (fun r h=>(pr r h).ne_zero))
  refine ⟨v.primeFactors,mem_powerset.mpr vin,δ,hd,j,Nat.le_log_of_pow_le (by decide)
    (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)),?_⟩
  rw [Nat.prod_primeFactors_of_squarefree (square.squarefree_of_dvd hv),mul_assoc,←split]
  exact eq.symm
end OMA.MultiPrimePrefix


/- Bound all large paths in a charged forest by the total remaining multiplicity. -/
namespace OMA.MultiPrimePrefix
open Finset OMA.LayerBudget

private theorem length_mul {a b : ℕ} (a0 : a≠0) (b0 : b≠0) :
    (a*b).primeFactorsList.length=a.primeFactorsList.length+b.primeFactorsList.length :=
  ArithmeticFunction.cardFactors_mul a0 b0

private theorem prime_product_length {α : Type*} {N : Finset α} {g : α→ℕ} (pr : ∀q∈N,(g q).Prime) :
    (∏q∈N,g q).primeFactorsList.length=N.card := by
  classical
  induction N using Finset.induction_on with
  | empty => simp
  | @insert x N h ih =>
    rw [prod_insert h,card_insert_of_notMem h]
    have xp := pr x (mem_insert_self ..)
    have np (q : α) (h : q∈N) := pr q (mem_insert_of_mem h)
    rw [length_mul xp.ne_zero (Finset.prod_ne_zero_iff.mpr (fun q h=>(np q h).ne_zero))]
    rw [Nat.primeFactorsList_prime xp,ih np]; simp [add_comm]

theorem large_tail {C t k B b : ℕ} {X : Finset ℕ} (kp : 0<k) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B)
    (pr : ∀q∈X,q.Prime ∧ q≠2) (above : ∀q∈X,B<q)
    (unique : ∀r∈X,∀q∈X,∀s∈X,r∣q+1 → r∣s+1 → q=s)
    (flat : C*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q)) :
    (∏q∈X,(1+1/(q:ℚ)))≤(((B:ℚ)+1)/((B:ℚ)-1))^k.primeFactorsList.length*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := X.filter (fun q=>g q∉X)
  let N := L.filter (fun q=>g q≠1)
  have lx : L⊆X := filter_subset ..
  have nl : N⊆L := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := path_bound g (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) _ X rfl
    (fun p hp=>(pr p hp).1.pos)
    (fun p hp hc=>by
      have le := two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (pr _ hc).1.two_le; omega)
    (fun p hp q hq hc he=>unique _ hc p hp q hq (hg p).1 (he ▸ (hg q).1))
    (fun p hp=>one_add_le_B (pr p hp).1.two_le)
    (fun p hp hc=>B_step (pr _ hc).1.two_le
      (two_mul_le (pr _ hc).1 (pr _ hc).2 (pr p hp).1 (pr p hp).2 (hg p).1))
  have leaf := leaf_bound odd b3 (L\N) (by
    intro q hq
    obtain ⟨ql,nq⟩ := mem_sdiff.mp hq
    have one : g q=1 := by by_contra ne; exact nq (mem_filter.mpr ⟨ql,ne⟩)
    exact ⟨(pr q (lx ql)).1,size.trans_lt (above q (lx ql)),
      two_pow_of_no_odd_prime (fun r rp n2 dv=>Finset.notMem_empty r ((hg q).2.1 one r rp n2 dv))⟩)
  have gp (q : ℕ) (hq : q∈N) : (g q).Prime ∧ g q≠2 ∧ g q∉X := by
    obtain ⟨ql,one⟩ := mem_filter.mp hq
    exact ⟨((hg q).2.2.1 one).1,((hg q).2.2.1 one).2.1,(mem_filter.mp ql).2⟩
  let V := ∏q∈N,g q
  have cop : Nat.Coprime V ((2^t)*(∏q∈X,q)) := Nat.Coprime.prod_left (fun q h=>
    (((Nat.coprime_primes (gp q h).1 Nat.prime_two).mpr (gp q h).2.1).pow_right t).mul_right
    (Nat.Coprime.prod_right (fun r hr=>(Nat.coprime_primes (gp q h).1 (pr r hr).1).mpr (fun e=>(gp q h).2.2 (e ▸ hr)))))
  have vcost : V∣∏q∈X,(q+1) := (Finset.prod_dvd_prod_of_dvd (s:=N) g (fun q:ℕ=>q+1) (fun q _=>(hg q).1)).trans
    (prod_dvd_prod_of_subset N X (fun q:ℕ=>q+1) (nl.trans lx))
  have rhs := vcost.mul_left C
  rw [flat] at rhs
  have vk : V∣k := cop.dvd_of_dvd_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using rhs)
  have vlen : V.primeFactorsList.length=N.card := prime_product_length (fun q h=>(gp q h).1)
  have count : N.card≤k.primeFactorsList.length := by
    obtain ⟨w,hw⟩ := vk
    have wp : w≠0 := by intro e; rw [hw,e,mul_zero] at kp; omega
    rw [hw,length_mul (prod_ne_zero_iff.mpr (fun q h=>(gp q h).1.ne_zero)) wp,
      vlen]
    omega
  have b2 : 2≤B := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b)).trans size
  have base : 1≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := by
    have k : (2:ℚ)≤B := by exact_mod_cast b2
    apply (le_div_iff₀ (by linarith : (0:ℚ)<B-1)).mpr; linarith
  have pos (q : ℕ) (hq : q∈X) : 0≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q := by
    have k : (1:ℚ)<q := by exact_mod_cast (pr q hq).1.one_lt
    exact div_nonneg (by positivity) (by linarith)
  have top : (∏q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) q)≤(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^(k.primeFactorsList.length) := calc
    _ ≤ ∏_q∈N,(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B := prod_le_prod (fun q h=>pos q (lx (nl h)))
      (fun q h=>B_anti b2 (above q (lx (nl h))).le)
    _ = (fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1)) B^N.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ base count
  have all : (∏q∈X,(1+1/(q:ℚ)))≤(fun k : ℕ=>(((B:ℚ)+1)/((B:ℚ)-1))^k*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) (k.primeFactorsList.length) := by
    apply path.trans
    rw [←prod_sdiff nl (f:=(fun x : ℕ=>((x:ℚ)+1)/((x:ℚ)-1))),mul_comm (∏_∈L\N,_)]
    exact mul_le_mul top leaf (prod_nonneg (fun q h=>pos q (lx (mem_sdiff.mp h).1)))
      (pow_nonneg (zero_le_one.trans base) _)
  exact all

/-- Finite-prefix tail with one slot for every unused ordinary child and
one slot for every residual prime factor counted with multiplicity. -/
theorem tail {d C t b B : ℕ} {Q : Finset ℕ} (dp : 0<d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (odd : Odd b) (b3 : 3≤b) (size : 2^b≤B) :
    let P := Q.filter (fun r=>r≤B)
    let W := ∏r∈P,(r+1)
    let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
    (∏q∈Q,(1+1/(q:ℚ)))≤(∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^((d/d.gcd W).primeFactorsList.length+A.card)*(4*(2:ℚ)^b/(4*(2:ℚ)^b-3))) := by
  classical
  intro P W A
  let X := Q\P
  let v := d/d.gcd W
  let a := ∏r∈A,r
  let k := v*a
  have ps : P⊆Q := filter_subset ..
  have xs : X⊆Q := sdiff_subset
  have asub : A⊆P := filter_subset ..
  have gd : d.gcd W∣d := Nat.gcd_dvd_left ..
  have vp : v≠0 := by apply Nat.ne_of_gt; exact Nat.div_pos (Nat.le_of_dvd dp gd) (Nat.gcd_pos_of_pos_left W dp)
  have ap : a≠0 := prod_ne_zero_iff.mpr (fun r h=>(ord r (ps (asub h))).1.ne_zero)
  have kp : 0<k := Nat.pos_of_ne_zero (mul_ne_zero vp ap)
  have kl : k.primeFactorsList.length=v.primeFactorsList.length+A.card := by
    rw [length_mul vp ap,prime_product_length (fun r h=>(ord r (ps (asub h))).1)]
  have above (q : ℕ) (h : q∈X) : B<q := by
    obtain ⟨qs,no⟩ := mem_sdiff.mp h
    by_contra! le; exact no (mem_filter.mpr ⟨qs,le⟩)
  obtain ⟨V,bal⟩ := peel dp ord flat ps
  change V*(∏q∈X,(q+1))=2^t*k*(∏q∈X,q) at bal
  have pr q (h : q∈Q) := And.intro (ord q h).1 (ord q h).2.1
  have ker (r : ℕ) (rp : r.Prime) (rd : r∣d) : r∈d.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,dp.ne'⟩
  obtain ⟨_,_,uni,_,_,_,_,_⟩ := Generic.facts (V:=C) (K':=1) pr ker (by simpa using flat)
  have unique (r : ℕ) (hr : r∈X) := uni r (ord r (xs hr)).1 (ord r (xs hr)).2.1 (fun h=>(ord r (xs hr)).2.2 (Nat.dvd_of_mem_primeFactors h))
  have result := large_tail kp odd b3 size (fun q h=>pr q (xs h)) above (fun r hr q hq s hs=>unique r hr q (xs hq) s (xs hs)) bal
  rw [kl] at result
  rw [←prod_sdiff ps (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm]
  exact mul_le_mul_of_nonneg_left result (prod_nonneg fun _ _=>by positivity)

end OMA.MultiPrimePrefix


/- Finite candidate checks for arbitrary charged forest components. -/
namespace OMA.MultiPrimePrefix
open Finset

/-- A computed bound forces a next prime. Enumerate divisors of the
remaining core and subsets of the ordinary roots still available. -/
theorem branch {d C t b B n J : ℕ} {Q P A F R : Finset ℕ} {rem : ℕ} {lo : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (pref : Q.filter (fun r=>r≤b)=P)
    (aEq : P.filter (fun r=>∀s∈P,¬r∣s+1)=A)
    (left : d/d.gcd (∏r∈P,(r+1))=rem) (rise : b≤B) (on : Odd n) (nmin : 3≤n) (cut : 2^n≤B)
    (jcap : Nat.log 2 (B+1)≤J)
    (small : (∏q∈P,(1+1/(q:ℚ)))*
      ((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo)
    (checked : ∀I∈A.powerset,∀δ∈rem.divisors,∀j∈range (J+1), let q := 2^j*δ*(∏r∈I,r)-1
      b<q → q≤B → q∉F → q∉R → ¬q.Prime) :
    ∃q∈R,Q.filter (fun r=>r≤q)=insert q P := by
  classical
  have non : (Q.filter (fun q=>b<q ∧ q≤B)).Nonempty := by
    by_contra! none
    have same : Q.filter (fun r=>r≤B)=P := by
      rw [←pref]; ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h; refine ⟨h.1,?_⟩; by_contra! bq
        have hh : q∈Q.filter (fun q=>b<q ∧ q≤B) := mem_filter.mpr ⟨h.1,bq,h.2⟩
        rw [none] at hh; simp at hh
      · exact fun h=>⟨h.1,h.2.trans rise⟩
    have ub := tail dp ord flat on nmin cut
    dsimp only at ub
    rw [same,aEq,left] at ub
    exact (not_lt_of_ge (lower.trans ub)) small
  let q := (Q.filter (fun q=>b<q ∧ q≤B)).min' non
  obtain ⟨inQ,bq,qB⟩ := mem_filter.mp (Finset.min'_mem _ non)
  change q∈Q at inQ; change b<q at bq; change q≤B at qB
  have first (y : ℕ) (hy : y∈Q) (byy : b<y) : q≤y := by
    by_cases yB : y≤B
    · exact Finset.min'_le _ _ (mem_filter.mpr ⟨hy,byy,yB⟩)
    · omega
  obtain ⟨I,im,δ,dl,j,jl,shape⟩ := next_form dp ord flat pref inQ bq first
  have remp : 0<rem := left ▸ Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left _ dp)
  have mem : q∈R := by
    by_contra nmem
    rw [aEq] at im
    rw [left] at dl
    have jj := jl.trans ((Nat.log_mono_right (b:=2) (Nat.succ_le_succ qB)).trans jcap)
    have s : 2^j*δ*(∏r∈I,r)-1=q := by omega
    have ck := checked I im δ (Nat.mem_divisors.mpr ⟨dl,remp.ne'⟩) j (mem_range.mpr (by omega))
    dsimp only at ck; rw [s] at ck
    exact ck bq qB (off q inQ) nmem (ord q inQ).1
  refine ⟨q,mem,?_⟩
  rw [←pref]; ext y
  simp only [mem_filter,mem_insert]
  constructor
  · intro h
    by_cases yl : y≤b
    · exact Or.inr ⟨h.1,yl⟩
    · exact Or.inl (le_antisymm h.2 (first _ h.1 (by omega)))
  · rintro (rfl|h)
    · exact ⟨inQ,le_rfl⟩
    · exact ⟨h.1,by omega⟩
end OMA.MultiPrimePrefix


/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem table {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (rows : List (ℕ×List ℕ)) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<v ∧ v<q ∧ q%v=0)
        decide (b<q → q≤B → q∉F → ¬q∣d → ab P*(1+1/(q:ℚ))≤hi → q∉row.2 →
          reject=true ∨ ¬q.Prime)
      let exps (I : Finset ℕ) (δ : ℕ) : Bool := (List.range (Nat.log 2 (B+1)+1)).all (test I δ)
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈rem.divisors,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    rows.foldlM step [(start,P₀)]=some [] → False := by
  intro ab check step
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have go (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some []) : False := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some [] at cert
      have eq := Option.some.inj cert
      simp [eq] at todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                rcases ck I hiI δ hδ j (mem_range.mp hj) bq qB outside (fun h=>rest (Or.inl h))
                  (le_of_not_gt (fun h=>rest (Or.inr h))) (fun h=>nmem (List.mem_toFinset.mpr h)) with fact|np
                · obtain ⟨v,_,v1,vq,vd⟩:=fact
                  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) v1 vq
                · exact np)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  exact fun proof=>go _ ⟨_,List.mem_singleton_self _,initial⟩ proof
end OMA.MultiPrimePrefix


/- Uniform isolation of 5/4 for a forest with no remaining odd exceptional factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem pure_quarter {C t : ℕ} {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    ¬ |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := by
  intro close
  obtain ⟨lower,upper⟩:=abs_le.mp close
  have init : Q.filter (fun q=>q≤2)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q mem
    obtain ⟨h,le⟩:=mem_filter.mp mem
    have low:=(ord q h).1.two_le
    have neq:=(ord q h).2
    omega
  apply OMA.MultiPrimePrefix.table (d:=1) (Wits:=({3,5,7,11,13,17,19,23,29,31}:Finset ℕ)) (F:=∅)
    (lo:=(12499/10000:ℚ)) (hi:=(12501/10000:ℚ)) (by decide)
    (fun q h=>⟨(ord q h).1,(ord q h).2,(ord q h).1.not_dvd_one⟩)
    (by simpa using flat) (by simp) (by linarith) (by linarith) init
    [(8,[7]),(32,[13,31]),(210,[103,127]),(512,[]),(655,[]),(118,[61]),(128,[127]),(216,[])] (by decide +kernel)
end OMA.ResidualGaussian


/- The forced closure and its reduced dyadic numerator depend only on the fixed odd core. -/
namespace OMA.ResidualClosure
open Finset

/-- Saturate the finite set of ordinary primes forced by a positive fixed source.
Every forcing chain starts at a divisor of the source and decreases strictly. -/
theorem saturate {M c : ℕ} (mp : 0<M) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
      (∀q, q.Prime → q≠2 → ¬q∣c → (q∣M ∨ ∃r∈T,q∣r+1) → q∈T) ∧
      (∀q∈T,q≤M) := by
  classical
  let cert (T : Finset ℕ) := ∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣M ∨ ∃r∈T,q<r ∧ q∣r+1)
  let fam:=((range (M+1)).powerset).filter cert
  let T:=fam.biUnion id
  have small {P : Finset ℕ} (h : cert P) : P⊆range (M+1) := by
    intro q hq
    have ne : P.Nonempty:=⟨q,hq⟩
    let t:=P.max' ne
    have tm : t∈P:=P.max'_mem ne
    have le : q≤t:=P.le_max' _ hq
    rcases (h t tm).2.2.2 with div|⟨r,hr,lt,_⟩
    · exact mem_range.mpr (by have:=Nat.le_of_dvd mp div; omega)
    · exact (lt.not_ge (P.le_max' r hr)).elim
  have all {P : Finset ℕ} (h : cert P) : P⊆T :=
    subset_biUnion_of_mem id (mem_filter.mpr ⟨mem_powerset.mpr (small h),h⟩)
  have ct : cert T := by
    intro q hq
    obtain ⟨P,mem,h⟩:=mem_biUnion.mp hq
    have hp:= (mem_filter.mp mem).2
    obtain ⟨rp,p2,off,source⟩:=hp q h
    exact ⟨rp,p2,off,source.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,all hp hr,lt,d⟩)⟩
  refine ⟨T,ct,?_,fun q h=>by have:=mem_range.mp (small ct h); omega⟩
  intro q qp q2 off src
  apply all (P:=insert q T) _ (mem_insert_self ..)
  intro y mem
  rcases mem_insert.mp mem with eq|hy
  · subst y
    refine ⟨qp,q2,off,?_⟩
    rcases src with dvd|⟨r,hr,dv⟩
    · exact Or.inl dvd
    · obtain ⟨rr,r2,_,_⟩:=ct r hr
      have qle:=Nat.le_of_dvd (Nat.succ_pos r) dv
      have oq:=Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have orr:=Nat.odd_iff.mp (rr.odd_of_ne_two r2)
      exact Or.inr ⟨r,mem_insert_of_mem hr,by
        by_contra! le
        have : q=r ∨ q=r+1 := by omega
        rcases this with rfl|h
        · have d1 : q∣1 := by simpa using (Nat.dvd_add_iff_right (dvd_refl q)).mpr dv
          exact qp.not_dvd_one d1
        · omega,dv⟩
  · obtain ⟨pr,n2,oc,dd⟩:=ct y hy
    exact ⟨pr,n2,oc,dd.imp id (fun ⟨r,hr,lt,d⟩=>⟨r,mem_insert_of_mem hr,lt,d⟩)⟩

end OMA.ResidualClosure


/- For all balanced supports at one fixed core, the same forced set leaves a dyadic numerator and an odd divisor of five times the core. -/
namespace OMA.ResidualClosure
open Finset

theorem canonical {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (∀q∈T,q≤5*U) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q)
     let X:=N/N.gcd D; let h:=D/N.gcd D
     h∣5*c ∧ Odd h ∧ h≤X ∧ ∀ V k (S : Finset ℕ), 5∣V →
       (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
       X=2^(X.factorization 2) ∧ 5∣h ∧ h/5∣c ∧
       (∀q∈S\T,q≠5 ∧ ¬q∣(h/5)) ∧
       (V/5)*X*(∏q∈S\T,(q+1))=2^k*(h/5)*(∏q∈S\T,q)) := by
  classical
  have hc:=oc.pos
  obtain ⟨T,ct,closed,small⟩:=saturate (c:=c) (Nat.mul_pos (by decide : 0<5) (hc.trans_le cu))
  refine ⟨T,ct,small,?_⟩
  intro N D X h
  let g:=N.gcd D
  have dp : 0<D := Nat.mul_pos hc (prod_pos (fun q m=>(ct q m).1.pos))
  have gp : 0<g := Nat.gcd_pos_of_pos_right N dp
  have H : h*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have Z : X*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have co : h.Coprime X := (Nat.coprime_div_gcd_div_gcd gp).symm
  have divs : (∏q∈T,q)∣5*N := by
    apply Finset.prod_primes_dvd _ (fun q h=>(ct q h).1.prime)
    intro q h
    rcases (ct q h).2.2.2 with dv|⟨r,rt,_,dv⟩
    · exact dv.trans (show 5*U∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_right ..)
    · exact (dv.trans (dvd_prod_of_mem (fun r : ℕ=>r+1) rt)).trans
        (show (∏r∈T,(r+1))∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_left ..)
  have d5c : h∣5*c := by
    apply co.dvd_of_dvd_mul_left
    have dvd : h*g∣(X*(5*c))*g := by
      rw [H,show X*(5*c)*g=c*(5*(X*g)) by ring,Z]
      exact Nat.mul_dvd_mul_left c divs
    exact Nat.dvd_of_mul_dvd_mul_right gp dvd
  have oh : Odd h := (oc.mul (prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
      (fun q m=>(ct q m).1.odd_of_ne_two (ct q m).2.1))).of_dvd_nat (show h∣D from H ▸ dvd_mul_right ..)
  have dn : D≤N := Nat.mul_le_mul cu (prod_le_prod' (fun q _=>Nat.le_succ q))
  refine ⟨d5c,oh,Nat.div_le_div_right dn,?_⟩
  intro V k S seed ord flat
  have sub:=support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,src⟩:=ct q qt
    exact ⟨p,n2,off,src.imp (fun d=>d.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨hp,hx,ord',eq⟩:=normalize hc cu ord flat sub
  change 0<h at hp
  change h≤X at hx
  change V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) at eq
  have ex (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) : r∉S\T := by
    intro rm
    obtain ⟨rs,rt⟩:=mem_sdiff.mp rm
    apply rt (closed r pr r2 (ord r rs).2.2 ?_)
    change r∣5*(U*(∏q∈T,(q+1))) at dn
    rw [←mul_assoc] at dn
    rcases pr.dvd_mul.mp dn with du|ds
    · exact Or.inl du
    · exact Or.inr ((pr.prime.dvd_finsetProd_iff _).mp ds)
  have no (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) :
      ¬r∣2^k*(∏q∈S\T,q) := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with dv|ds
    · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    · obtain ⟨q,qm,dv⟩:=(pr.prime.dvd_finsetProd_iff _).mp ds
      exact ex r pr r2 dn ((Nat.prime_dvd_prime_iff_eq pr (ord' q qm).1).mp dv ▸ qm)
  have pow : X=2^(X.factorization 2) := by
    apply Nat.eq_of_factorization_eq (hp.trans_le hx).ne' (by positivity)
    intro r
    by_cases r2 : r=2
    · subst r; rw [Nat.factorization_pow_self Nat.prime_two]
    by_cases pr : r.Prime
    · have nd : ¬r∣X := by
        intro dx
        have dn : r∣5*N := dx.trans ((show X∣N from Z ▸ dvd_mul_right ..).trans (dvd_mul_left ..))
        have dv : r∣h*(2^k*(∏q∈S\T,q)) := by
          rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx V) _
        exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt ((pr.dvd_mul.mp dv).resolve_right (no r pr r2 dn)) dx) co
      rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.factorization_eq_zero_of_not_dvd (fun d=>r2
        ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  have five : 5∣h := by
    have d : 5∣h*(2^k*(∏q∈S\T,q)) := by
      rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
    exact (Nat.prime_five.dvd_mul.mp d).resolve_right (no _ Nat.prime_five (by decide) (dvd_mul_right ..))
  have hz:=Nat.mul_div_cancel' five
  have vz:=Nat.mul_div_cancel' seed
  refine ⟨pow,five,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (hz.symm ▸ d5c),?_,?_⟩
  · intro q qm
    exact ⟨fun e=>ex 5 Nat.prime_five (by decide) (dvd_mul_right ..) (e ▸ qm),
      fun d=>(ord' q qm).2.2 (d.trans (show h/5∣h from ⟨5,(Nat.div_mul_cancel five).symm⟩))⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*(V/5))*X*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(5*(h/5))*(∏q∈S\T,q) := by rw [hz,vz,eq]
         _ = _ := by ring

end OMA.ResidualClosure


/- Track both odd and binary allocations between the two coprime Gaussian seed factors. -/
namespace OMA.ResidualGaussian
open Finset

theorem split {F G k d : ℕ} (od : Odd d) {P : Finset ℕ}
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : F*G*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    ∃ T⊆P, ∃ i≤k, ∃ e, e∣d ∧ F*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      G*(∏q∈P\T,(q+1))=2^(k-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  obtain ⟨T,sub,i,e,ed,eq,_,_⟩:=OMA.GeneralComponent.component_divisor od.pos ord bal
  let R:=P\T
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(ord q (sub h)).1.pos)
  have rem : 2^i*e*(G*(∏q∈R,(q+1)))=2^k*d*(∏q∈R,q) := by
    apply Nat.eq_of_mul_eq_mul_right tp
    rw [←prod_sdiff sub (f:=fun q : ℕ=>q+1),←prod_sdiff sub (f:=fun q : ℕ=>q)] at bal
    calc _ = (2^i*e*(∏q∈T,q))*(G*(∏q∈R,(q+1))) := by ring
         _ = _ := by rw [←eq]; dsimp [R]; linear_combination bal
  have oddR : Odd (∏q∈R,q) := prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
    (fun q h=>(ord q (sdiff_subset h)).1.odd_of_ne_two (ord q (sdiff_subset h)).2.1)
  have oddTotal := od.mul oddR
  have dvd : 2^i∣2^k*(d*(∏q∈R,q)) := by
    rw [←mul_assoc,←rem,mul_assoc]
    exact dvd_mul_right ..
  have cp : (2^i).Coprime (d*(∏q∈R,q)) := (Nat.coprime_two_left.mpr oddTotal).pow_left i
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cp.dvd_of_dvd_mul_right dvd)
  refine ⟨T,sub,i,le,e,ed,eq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*e from Nat.mul_pos (by positivity) ep)
  calc _ = 2^k*d*(∏q∈R,q) := rem
       _ = (2^i*2^(k-i))*(e*(d/e))*(∏q∈R,q) := by
         rw [←pow_add,show i+(k-i)=k by omega,Nat.mul_div_cancel' ed]
       _ = _ := by dsimp only [R]; ring

end OMA.ResidualGaussian


/- Count prime factors of an odd binary index by allocating Gaussian layers. -/
/- The split is due to futurum-dev and the Gaussian quotient estimate is from the bounded-index reduction. -/
namespace OMA.ResidualGaussian
open Finset
open scoped Classical

theorem abundance_of_eq {F k d : ℕ} {P : Finset ℕ} (pr : ∀q∈P,q.Prime)
    (eq : F*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (F:ℚ)*(∏q∈P,(1+1/(q:ℚ)))=2^k*d := by
  rw [OMA.LayerBudget.abundance pr, ←mul_div_assoc]
  apply (div_eq_iff (by exact_mod_cast (Finset.prod_pos (fun q h=>(pr q h).pos)).ne' : ((∏q∈P,q : ℕ):ℚ)≠0)).mpr
  exact_mod_cast eq

/-- The statement keeps the whole abundance penalty, so it also applies
after arbitrary earlier component extractions. -/
theorem component_list_cost (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q)) :
    (3/2:ℚ)^(L.length-d.primeFactorsList.length) ≤ ∏q∈P,(1+1/(q:ℚ)) := by
  induction L generalizing d k P with
  | nil =>
    simp only [List.length_nil,Nat.zero_sub,pow_zero]
    exact one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
  | cons C L ih =>
    obtain ⟨t,lo,hi⟩ := gap C List.mem_cons_self
    have eq : C*(L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q) := by simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨T,sub,i,_,e,ed,first,rest⟩ := split od pr eq
    let R:=P\T
    let d':=d/e
    have dd : d'∣d := Nat.div_dvd_of_dvd ed
    have ro := od.of_dvd_nat dd
    have rp (q : ℕ) (h : q∈R) : q.Prime ∧ q≠2 ∧ ¬q∣d' :=
      ⟨(pr q (sdiff_subset h)).1,(pr q (sdiff_subset h)).2.1,fun hq=>(pr q (sdiff_subset h)).2.2 (hq.trans dd)⟩
    have lower := ih ro rp (fun v h=>gap v (List.mem_cons_of_mem _ h)) rest
    let A:=fun Q : Finset ℕ=>∏q∈Q,(1+1/(q:ℚ))
    change (3/2:ℚ)^(L.length-d'.primeFactorsList.length) ≤ A R at lower
    have fix : A R * A T=A P := Finset.prod_sdiff sub
    have one : 1 ≤ A T := one_le_prod (fun q h=>le_add_of_nonneg_right (by positivity))
    change (3/2:ℚ)^((C::L).length-d.primeFactorsList.length) ≤ A P
    rw [←fix,List.length_cons]
    by_cases pure : e=1
    · have de : d'=d := by simp [d',pure]
      rw [de] at lower
      rw [pure,mul_one] at first
      have acc := abundance_of_eq (d:=1) (fun q h=>(pr q (sub h)).1) (by simpa using first)
      change (C:ℚ)*A T=2^i*1 at acc
      rw [mul_one] at acc
      have ci : C ≤ 2^i := by
        exact_mod_cast (show (C:ℚ) ≤ 2^i from by rw [←acc]; exact le_mul_of_one_le_right (by positivity) one)
      have it : t < i := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0 < 2) no
        omega
      have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ i by omega)
      rw [pow_succ] at lim
      have pureCost : (3/2:ℚ) ≤ A T := by
        have prev : 3*(C:ℚ) < 4*(2:ℚ)^t := by exact_mod_cast hi
        have gr : (2:ℚ)^t*2 ≤ 2^i := by exact_mod_cast lim
        have cp : (0:ℚ) < C := by exact_mod_cast (show 0 < C by omega)
        apply le_of_not_gt
        intro small
        nlinarith only [mul_lt_mul_of_pos_left small cp,acc,prev,gr]
      have er : L.length+1-d.primeFactorsList.length ≤ (L.length-d.primeFactorsList.length)+1 := by omega
      exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) er).trans (by
        rw [pow_succ]; exact mul_le_mul lower pureCost (by norm_num) (by exact le_trans (by positivity) lower))
    · have ep := Nat.pos_of_dvd_of_pos ed od.pos
      have em : 1 ≤ e.primeFactorsList.length := by
        obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd pure
        exact List.length_pos_of_mem ((Nat.mem_primeFactorsList ep.ne').mpr ⟨pp,pd⟩)
      have prod : e*d'=d := Nat.mul_div_cancel' ed
      have size := (Nat.perm_primeFactorsList_mul ep.ne' ro.pos.ne').length_eq
      rw [prod,List.length_append] at size
      have diff : L.length+1-d.primeFactorsList.length ≤ L.length-d'.primeFactorsList.length := by omega
      exact ((pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) diff).trans lower).trans
        (le_mul_of_one_le_right (le_trans (by positivity) lower) one)

theorem component_list_count (L : List ℕ) {d k X : ℕ} {P : Finset ℕ}
    (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (gap : ∀C∈L,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t)
    (bal : (L.prod*X)*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    L.length ≤ d.primeFactorsList.length+1 := by
  have lim := (component_list_cost L od pr gap bal).trans ab
  by_contra! no
  have exp : 2 ≤ L.length-d.primeFactorsList.length := by omega
  have gr := pow_le_pow_right₀ (by norm_num : 1 ≤ (3/2:ℚ)) exp
  norm_num at gr
  linarith

end OMA.ResidualGaussian

namespace Erdos1052.AurifeuilleTower

/-- The smaller of the two Aurifeuillean denominators gives a quotient
strictly inside a dyadic interval. Its product with the old seed divides
the new seed. -/
theorem factor_step (m k : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ C t : ℕ, 2^t < C ∧ 3*C < 4*2^t ∧ (4^m+1)*C ∣ 4^(m*k)+1 := by
  let z : GaussianInt := ⟨1, 1⟩

  let F (n : ℕ) : ℕ := (z ^ n - 1).norm.natAbs

  let G (n : ℕ) : ℕ := (z ^ n + 1).norm.natAbs

  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

  have factor_dvd {n m : ℕ} (h : n ∣ m) : F n ∣ F m :=
    norm_dvd (dvd_pow_sub_one_of_dvd h)

  have other_factor_dvd (n k : ℕ) (hk : Odd k) : G n ∣ G (n * k) := by
    apply norm_dvd
    simpa [pow_mul] using hk.add_dvd_pow_add_pow (z ^ n) (1 : GaussianInt)

  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith

  have interval_by_deviation {A T u d y : ℕ}
      (hT : 2 ≤ T) (hu : 2 ≤ u) (hA : 8*T ≤ A)
      (hd : d+T = A+1) (hlo : A*u^2+1 ≤ y+T*u)
      (hhi : y ≤ A*u^2+1+T*u) : d*u^2 < y ∧ 3*y < 4*d*u^2 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hT
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hA
    have hs := congrArg (fun a : ℕ => a*u^2) hd
    have low : u^2+T*u < T*u^2+1 := by rw [hv, ht]; ring_nf; omega
    have high : 3*(A*u^2+1+T*u)+4*T*u^2 < 4*((A+1)*u^2) := by
      rw [hb, hv, ht]; ring_nf; omega
    constructor <;> nlinarith only [hs, hlo, hhi, low, high]


  have layer_gap {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm7 : 7 ≤ m) (hk3 : 3 ≤ k) :
      ∃ D : ℕ, (D = F (m*k) / F m ∨ D = G (m*k) / G m) ∧
        D ∣ (4^(m*k)+1)/(4^m+1) ∧ 2^(m*k-m) < D ∧ 3*D < 4*2^(m*k-m) := by
    obtain ⟨j, hj⟩ := hm
    have hmj : m = 2*j+1 := by omega
    have hmOdd : Odd m := ⟨j, hj⟩
    obtain ⟨b, hb⟩ := hk
    have hkb : k = 2*b+1 := by omega
    have hkOdd : Odd k := ⟨b, hb⟩
    let l := m*b
    let u := 2^l
    have hidx : m*k = m+l*2 := by rw [hkb]; dsimp [l]; ring
    have hl : 1 ≤ l := Nat.mul_pos (by omega) (by omega)
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have hbase : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j+1)
    have h8 : 8*2^(j+1) ≤ 2^m := by
      rw [show 8*2^(j+1) = 2^(3+(j+1)) by rw [pow_add 2 3 (j+1)]; norm_num]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hscale : 2^(m*k-m) = u^2 := by
      rw [show m*k-m=l*2 by omega, pow_mul]
    have hcenter : 2^(m*k) = 2^m*u^2 := by rw [hidx, pow_add, pow_mul]
    have hdelta : 2^(j+l+1) = 2^(j+1)*u := by rw [show j+l+1=j+1+l by omega, pow_add]
    have hn := opposite_deviations (m:=m*k) (j:=j+l) (by omega)
    rw [hcenter, hdelta] at hn
    have hF : 2^m*u^2+1 ≤ F (m*k)+2^(j+1)*u ∧ F (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    have hG : 2^m*u^2+1 ≤ G (m*k)+2^(j+1)*u ∧ G (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    obtain ⟨f, hf⟩ := factor_dvd (dvd_mul_right m k)
    obtain ⟨g, hg⟩ := other_factor_dvd m k hkOdd
    have hprod : 4^(m*k)+1 = (4^m+1)*(f*g) := by
      rw [← factor_pair (hmOdd.mul hkOdd), ← factor_pair hmOdd, hf, hg]; ring
    have hquot : (4^(m*k)+1)/(4^m+1) = f*g := by
      rw [hprod, Nat.mul_div_cancel_left _ (by positivity)]
    have fpos : 0 < F m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h; exact Nat.noConfusion h
    have gpos : 0 < G m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; exact Nat.noConfusion h
    have finish (d y x : ℕ) (he : y = d*x) (hd : d+2^(j+1)=2^m+1)
        (hy : 2^m*u^2+1 ≤ y+2^(j+1)*u ∧ y ≤ 2^m*u^2+1+2^(j+1)*u) :
        2^(m*k-m) < x ∧ 3*x < 4*2^(m*k-m) := by
      obtain ⟨low, high⟩ := interval_by_deviation hbase hu h8 hd hy.1 hy.2
      rw [he] at low high
      rw [hscale]
      exact ⟨Nat.lt_of_mul_lt_mul_left low, Nat.lt_of_mul_lt_mul_left
        (show d*(3*x) < d*(4*u^2) by simpa only [mul_assoc, mul_left_comm, mul_comm] using high)⟩
    rw [hquot]
    rcases opposite_deviations hmj with ⟨hsmall,_⟩ | ⟨hsmall,_⟩
    · exact ⟨f, Or.inl (by rw [hf, Nat.mul_div_cancel_left _ fpos]), dvd_mul_right f g,
        finish _ _ _ hf hsmall hF⟩
    · exact ⟨g, Or.inr (by rw [hg, Nat.mul_div_cancel_left _ gpos]), dvd_mul_left g f,
        finish _ _ _ hg hsmall hG⟩
  obtain ⟨D, _, hd, hlo, hhi⟩ := layer_gap hm hk hm7 hk3
  have hmdiv : 4^m+1 ∣ 4^(m*k)+1 := by
    simpa only [pow_mul, one_pow] using hk.nat_add_dvd_pow_add_pow (4^m) 1
  refine ⟨D,m*k-m,hlo,hhi,?_⟩
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_⟩
  calc 4^(m*k)+1 = (4^m+1)*((4^(m*k)+1)/(4^m+1)) := (Nat.mul_div_cancel' hmdiv).symm
       _ = _ := by rw [hy, Nat.mul_assoc]

end Erdos1052.AurifeuilleTower

namespace OMA.ResidualGaussian
open Finset

private theorem initial_gap {p : ℕ} (p0 : 0 < p) :
    ∃t : ℕ,2^t < 4^p+1 ∧ 3*(4^p+1) < 4*2^t := by
  refine ⟨2*p,?_⟩
  rw [pow_mul,show (2:ℕ)^2=4 by decide]
  have : 4 ≤ 4^p := by simpa using Nat.pow_le_pow_right (by decide : 0 < 4) p0
  omega

private theorem two_initial_gaps {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (po : Odd p) (qo : Odd q) :
    ∃A B : ℕ, A*B∣4^(p*q)+1 ∧ (∃t : ℕ,2^t < A ∧ 3*A < 4*2^t) ∧ (∃t : ℕ,2^t < B ∧ 3*B < 4*2^t) := by
  have p3 : 3 ≤ p := by have := pp.two_le;have := Nat.odd_iff.mp po;omega
  have q3 : 3 ≤ q := by have := qp.two_le;have := Nat.odd_iff.mp qo;omega
  by_cases p7 : 7 ≤ p
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step p q po p7 qo q3
    exact ⟨4^p+1,D,dv,initial_gap pp.pos,t,lo,hi⟩
  by_cases q7 : 7 ≤ q
  · obtain ⟨D,t,lo,hi,dv⟩ := Erdos1052.AurifeuilleTower.factor_step q p qo q7 po p3
    exact ⟨4^q+1,D,by simpa [Nat.mul_comm p q] using dv,initial_gap qp.pos,t,lo,hi⟩
  have small (r : ℕ) (r3 : 3 ≤ r) (r7 : ¬7 ≤ r) (odd : Odd r) : r=3 ∨ r=5 := by
    have := Nat.odd_iff.mp odd
    omega
  rcases small p p3 p7 po with rfl|rfl <;> rcases small q q3 q7 qo with rfl|rfl
  · exact ⟨65,37,by decide,⟨6,by decide,by decide⟩,5,by decide,by decide⟩
  · exact ⟨65,5,by decide,⟨6,by decide,by decide⟩,2,by decide,by decide⟩
  · exact ⟨1025,1321,by decide,⟨10,by decide,by decide⟩,10,by decide,by decide⟩
  · exact ⟨1025,5,by decide,⟨10,by decide,by decide⟩,2,by decide,by decide⟩

private theorem extend (m : ℕ) (mo : Odd m) (m7 : 7 ≤ m) (L : List ℕ)
    (good : ∀p∈L,Odd p ∧ 3 ≤ p) :
    Odd L.prod ∧ ∃F : List ℕ,F.length=L.length ∧ (4^m+1)*F.prod∣4^(m*L.prod)+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  induction L with
  | nil => exact ⟨odd_one,[],by simp,by simp,by simp⟩
  | cons p L ih =>
    obtain ⟨po,p3⟩ := good p List.mem_cons_self
    obtain ⟨lo,F,len,dv,all⟩ := ih (fun q h=>good q (List.mem_cons_of_mem _ h))
    have v7 := m7.trans (Nat.le_mul_of_pos_right m lo.pos)
    obtain ⟨D,t,low,hi,part⟩ := Erdos1052.AurifeuilleTower.factor_step (m*L.prod) p (mo.mul lo) v7 po p3
    refine ⟨by simpa using po.mul lo,D::F,by simpa using len,?_,?_⟩
    · simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm p L.prod,Nat.mul_comm F.prod D] using
        (Nat.mul_dvd_mul_right dv D).trans part
    · intro C h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨t,low,hi⟩
      · exact all C h

theorem all_index_layers {m : ℕ} (mo : Odd m) :
    ∃F : List ℕ,F.length=m.primeFactorsList.length ∧ F.prod∣4^m+1 ∧
      ∀C∈F,∃t : ℕ,2^t < C ∧ 3*C < 4*2^t := by
  have prod := Nat.prod_primeFactorsList mo.pos.ne'
  have pair (p : ℕ) (h : p∈m.primeFactorsList) : p.Prime ∧ Odd p := ⟨Nat.prime_of_mem_primeFactorsList h,mo.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)⟩
  cases eq : m.primeFactorsList with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons p L =>
    rw [eq] at pair prod
    obtain ⟨pp,po⟩ := pair p List.mem_cons_self
    cases L with
    | nil =>
      simp only [List.prod_cons,List.prod_nil,mul_one] at prod
      subst m
      exact ⟨[4^p+1],by simp,by simp,by simpa using initial_gap pp.pos⟩
    | cons q L =>
      obtain ⟨qp,qo⟩ := pair q (by simp)
      obtain ⟨A,B,part,first,second⟩ := two_initial_gaps pp qp po qo
      have start : 7 ≤ p*q := by
        have oddP := Nat.odd_iff.mp po;have oddQ := Nat.odd_iff.mp qo
        have p3 : 3 ≤ p := by have := pp.two_le;omega
        have q3 : 3 ≤ q := by have := qp.two_le;omega
        exact (by decide : 7 ≤ 3*3).trans (Nat.mul_le_mul p3 q3)
      obtain ⟨_,K,lk,dk,gaps⟩ := extend (p*q) (po.mul qo) start L (by
        intro u h
        obtain ⟨up,uo⟩ := pair u (by simp [h])
        exact ⟨uo,by have := up.two_le;have := Nat.odd_iff.mp uo;omega⟩)
      have idx : p*q*L.prod=m := by simpa [List.prod_cons,Nat.mul_assoc] using prod
      refine ⟨A::B::K,by simp [lk],?_,?_⟩
      · simpa [idx,List.prod_cons,Nat.mul_assoc] using (Nat.mul_dvd_mul_right part K.prod).trans dk
      · intro C h
        rcases List.mem_cons.mp h with rfl|h
        · exact first
        · rcases List.mem_cons.mp h with rfl|h
          · exact second
          · exact gaps C h

end OMA.ResidualGaussian

namespace OMA.ResidualGaussian
open Finset
theorem index_component_bound {m d k X : ℕ} {P : Finset ℕ}
    (mo : Odd m) (od : Odd d) (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (bal : (4^m+1)*X*(∏q∈P,(q+1))=2^k*d*(∏q∈P,q))
    (ab : (∏q∈P,(1+1/(q:ℚ))) ≤ 2) :
    m.primeFactorsList.length ≤ d.primeFactorsList.length+1 := by
  obtain ⟨L,len,dv,gap⟩ := all_index_layers mo
  obtain ⟨b,hb⟩ := dv
  rw [hb] at bal
  rw [←len]
  exact component_list_count L od pr gap (X:=b*X) (by simpa [mul_assoc] using bal) ab

/-- This uniform bound takes the original, unnormalized balance. -/
theorem fixed_odd_index_bound {m c U : ℕ} {S : Finset ℕ} (mo : Odd m) (hc : Odd c) (cu : c ≤ U)
    (pr : ∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (bal : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q)) :
    m.primeFactorsList.length ≤ c.primeFactorsList.length+1 := by
  apply index_component_bound mo hc pr bal
  have bound := abundance_of_eq (F:=(4^m+1)*U) (fun q h=>(pr q h).1) bal
  push_cast at bound
  rw [pow_succ,pow_mul,show (2:ℚ)^2=4 by norm_num] at bound
  have cpos : (0:ℚ) < c := by exact_mod_cast hc.pos
  have cu' : (c:ℚ) ≤ U := by exact_mod_cast cu
  have up : (0:ℚ) < U := cpos.trans_le cu'
  have scale : (0:ℚ) < (4^m+1)*U := by positivity
  apply le_of_not_gt
  intro large
  have grow := mul_lt_mul_of_pos_left large scale
  have pay := mul_le_mul_of_nonneg_left cu' (by positivity : (0:ℚ) ≤ 4^m*2)
  nlinarith only [bound,grow,pay,up]

end OMA.ResidualGaussian


/- Pure Gaussian components cannot occur in a sufficiently large normalized balance. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins {m l : ℕ} (idx : m=2*l+1) (big : 30≤l) :
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000001*2^m) ∧
    (9999999*2^m≤10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999*X≤10000000*C) (upper : 10000000*C≤10000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999*(X:ℚ)≤10000000*C := by exact_mod_cast lower
  have u : 10000000*(C:ℚ)≤10000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


/-- The exact output of a pure component lies between its initial seed and
that seed multiplied by the abundance bound of the full ordinary support. -/
theorem output_bounds {C Y M N : ℕ} (_np : 0<N) {P T : Finset ℕ} (sub : T⊆P)
    (pr : ∀q∈P,q.Prime) (bound : (∏q∈P,(1+1/(q:ℚ)))*N≤M)
    (eq : C*(∏q∈T,(q+1))=Y*(∏q∈T,q)) : C≤Y ∧ N*Y≤M*C := by
  have tp : 0<∏q∈T,q := prod_pos (fun q h=>(pr q (sub h)).pos)
  have tpr (q : ℕ) (h : q∈T) := pr q (sub h)
  have lo : ∏q∈T,q≤∏q∈T,(q+1) := prod_le_prod' (fun _ _=>by omega)
  refine ⟨Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left C lo).trans_eq eq) tp,?_⟩
  have mono : (∏q∈T,(1+1/(q:ℚ)))≤∏q∈P,(1+1/(q:ℚ))  := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper := (mul_le_mul_of_nonneg_right mono (Nat.cast_nonneg N)).trans bound
  rw [OMA.LayerBudget.abundance tpr,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast tp)] at upper
  have ni : (∏q∈T,(q+1))*N≤M*(∏q∈T,q) := by exact_mod_cast upper
  apply Nat.le_of_mul_le_mul_right _ tp
  calc N*Y*(∏q∈T,q) = C*((∏q∈T,(q+1))*N) := by linear_combination N*eq.symm
       _ ≤ _ := by simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul_left C ni

theorem left_impossible {m l X d t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    (span : 20*d≤2^l) (gap : 5*d<X) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤2^t)
    (hi : X*2^t≤10*d*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)) : False := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  change F≤2^t at lo
  change X*2^t≤10*d*F at hi
  have close := (margins idx large).1.1
  change 9999999*2^m≤10000000*F at close
  have top : F≤2^m+2^(l+1)+1 := by
    rcases opposite_deviations idx with ⟨h,_⟩|⟨_,h⟩ <;> dsimp only [F] <;> omega
  have et : t=m := by
    apply le_antisymm
    · by_contra! gt
      have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤t by omega)
      rw [pow_succ] at pow
      have low:=Nat.mul_le_mul_left X pow
      have up:=Nat.mul_le_mul_left (10*d) top
      have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
      have diff:=Nat.mul_le_mul_right (2^(l+1)) span
      rw [show 2^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
      have one:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
      have mp:=Nat.two_pow_pos m
      nlinarith only [up,hi,low,delta,diff,one,mp]
    · by_contra! lt
      have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤ m by omega)
      rw [pow_succ] at h
      have z:=Nat.two_pow_pos t
      omega
  subst t
  exact OMA.GeneralComponent.F_pure_impossible idx (by omega) pr eq

theorem right_impossible {m l t : ℕ} (idx : m=2*l+1) (large : 30≤l)
    {Q : Finset ℕ} (ord : ∀q∈Q,q.Prime ∧ q≠2)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q))
    (lo : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)≤2^t)
    (hi : 2^t≤2*((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)) : False := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have five:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at five
  rw [one_mul] at five
  have gw : 5*(G/5)=G := Nat.mul_div_cancel' five
  change G/5≤2^t at lo
  change 2^t≤2*(G/5) at hi
  obtain ⟨low,up⟩:=(margins idx large).2
  change 9999999*2^m≤10000000*G at low
  change 10000000*G≤10000001*2^m at up
  have mtpos:=Nat.two_pow_pos m
  have ttpos:=Nat.two_pow_pos t
  have pm : m=t+2 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show m≤t+1 by omega)
      rw [pow_succ] at h
      omega
    · have h:=Nat.pow_le_pow_right (by decide : 0<2) (show t+3≤ m by omega)
      rw [pow_add] at h
      omega
  have gs : 0<G := by have := Nat.two_pow_pos m; omega
  have step : (2:ℕ)^m=4*2^t := by rw [pm,pow_add]; ring
  have norm : 4*G*(∏q∈Q,(q+1))=5*2^m*(∏q∈Q,q) := by
    change (G/5)*(∏q∈Q,(q+1))=_ at eq
    rw [←gw,step]; linear_combination 20*eq
  have gap:=window (k:=4) (b:=5) (fun q h=>(ord q h).1) gs (by decide) (by decide) low up norm
  have small : |(∏q∈Q,(1+1/(q:ℚ)))-5/4|≤1/10000 := gap.trans (by norm_num)
  exact pure_quarter ord eq small

end OMA.ResidualGaussian


/- Quantize the Gaussian component's binary output using its fixed odd divisor. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem allocation_index {m l H i e d X : ℕ} (idx : m=2*l+1) (_big : 30≤l)
    (dp : 0<d) (ed : e∣d) (span : 32*d^2≤2^l) (gap : 5*d<X)
    (low : 2^m+1≤H+2^(l+1)) (high : H≤2^m+2^(l+1)+1)
    (lo : H≤2^i*e) (hi : X*(2^i*e)≤10*d*H) :
    m=i+Nat.log 2 e ∧ X*e≤10*d*2^(Nat.log 2 e) := by
  have ep:=Nat.pos_of_dvd_of_pos ed dp
  have ec:=Nat.le_of_dvd dp ed
  let k:=Nat.log 2 e
  have ph : 2^k≤e := Nat.pow_log_le_self _ ep.ne'
  have up : e<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have size : 2^(k+1)≤2^l := by
    rw [pow_succ]; nlinarith only [span,ph,ec,dp,Nat.le_mul_self d]
  have kl : k+1≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have lower := OMA.GeneralComponent.no_lower idx kl low lo up
  have eq : m=i+k := by
    apply le_antisymm (by omega)
    by_contra! gt
    have rise:=Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤ i+k by omega)
    rw [pow_succ,pow_add] at rise
    have shifted:=Nat.mul_le_mul_left (2^i) ph
    have bot:=Nat.mul_le_mul_left X (rise.trans shifted)
    have top:=Nat.mul_le_mul_left (10*d) high
    have delta:=Nat.mul_le_mul_right (2^m) (show 10*d+2≤2*X by omega)
    have coarse : 20*d≤2^l := by nlinarith only [span,Nat.le_mul_self d]
    have diff:=Nat.mul_le_mul_right (2^(l+1)) coarse
    rw [show (2:ℕ)^l*2^(l+1)=2^m by rw [←pow_add]; congr 1; omega] at diff
    have unit:=Nat.mul_le_mul_left (10*d) (Nat.one_le_pow (l+1) 2 (by decide))
    have mp:=Nat.two_pow_pos m
    nlinarith only [top,hi,bot,delta,diff,unit,mp]
  refine ⟨eq,?_⟩
  have split : (2:ℕ)^l*2^(l+1)=2^m := by rw [←pow_add]; congr 1; omega
  have pows : (2:ℕ)^i*2^k=2^m := by rw [←pow_add,←eq]
  have width : 10*d*(2^(l+1)+1)<2^i := by
    by_contra! neg
    have scale := Nat.mul_le_mul_right (2^k) neg
    have expc := Nat.mul_le_mul_left (10*d*(2^(l+1)+1)) (ph.trans ec)
    have strong := Nat.mul_le_mul_right (2^(l+1)) span
    rw [split] at strong
    have ge:=Nat.mul_le_mul_left (d^2) (Nat.one_le_pow (l+1) 2 (by decide))
    have pos := Nat.mul_pos (Nat.pow_pos dp (n:=2)) (Nat.two_pow_pos (l+1))
    nlinarith only [scale,expc,strong,pows,ge,pos]
  change X*e≤10*d*2^k
  by_contra! small
  have discr:=Nat.mul_le_mul_left (2^i) (show 10*d*2^k+1≤X*e by omega)
  have top:=Nat.mul_le_mul_left (10*d) high
  rw [←pows] at top
  nlinarith only [discr,hi,top,width]

end OMA.ResidualGaussian


/- Unless the binary exponent is already bounded, the normalized fixed charge splits into two proper factors. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem abundance_bound {b X d : ℕ} (dp : 0<d) {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (flat : (b+1)*X*(∏q∈Q,(q+1))=b*(10*d)*(∏q∈Q,q)) :
    (∏q∈Q,(1+1/(q:ℚ)))*X<10*d ∧ X<10*d := by
  have pz : (0:ℚ)<(∏q∈Q,q : ℕ) := by exact_mod_cast prod_pos (fun q h=>(pr q h).pos)
  have h : ((b:ℚ)+1)*X*(∏q∈Q,(q+1):ℕ)=b*(10*d)*(∏q∈Q,q:ℕ) := by exact_mod_cast flat
  have lower : 1≤(∏q∈Q,(1+1/(q:ℚ))) := one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))
  have a : (∏q∈Q,(1+1/(q:ℚ)))*X<10*d := by
    rw [OMA.LayerBudget.abundance pr,div_mul_eq_mul_div,div_lt_iff₀ pz]
    have dp' : (0:ℚ)<d := by exact_mod_cast dp
    by_contra! neg
    have mul:=mul_le_mul_of_nonneg_left neg (show (0:ℚ)≤b+1 by positivity)
    nlinarith only [h,mul,mul_pos dp' pz]
  refine ⟨a,?_⟩
  have := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg X)).trans_lt a
  exact_mod_cast (show (X:ℚ)<10*d by simpa using this)

theorem proper {m l s d : ℕ} (idx : m=2*l+1) (lg : 30≤l) (od : Odd d) (span : 32*d^2≤2^l)
    (sk : s≤2*m+1) (gap : 5*d<2^s) {P : Finset ℕ} (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*d*(∏q∈P,q)) :
    ∃ T ⊆ P, ∃ e i : ℕ, e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
      (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*e*(∏q∈T,q) ∧
      ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈P\T,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈P\T,q) := by
  classical
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  have fact : F*(G/5)=(4^m+1)/5 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    rw [show 5*(F*(G/5))=F*(5*(G/5)) by ring,Nat.mul_div_cancel' gs,Nat.mul_div_cancel' five]
    exact factor_pair om
  have pm : (2:ℕ)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; ring
  have bal : F*(G/5)*(∏q∈P,(q+1))=2^(2*m+1-s)*d*(∏q∈P,q) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^s by positivity)
    calc _ = ((4^m+1)/5)*2^s*(∏q∈P,(q+1)) := by rw [fact]; ring
         _ = 2^(2*m+1)*d*(∏q∈P,q) := flat
         _ = (2^s*2^(2*m+1-s))*d*(∏q∈P,q) := by rw [←pow_add,show s+(2*m+1-s)=2*m+1 by omega]
         _ = _ := by ring
  have num : (4^m+1)*2^s*(∏q∈P,(q+1))=4^m*(10*d)*(∏q∈P,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈P,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [flat,pm]; ring
  have pr q (h : q∈P) := (ord q h).1
  obtain ⟨cap,_⟩:=abundance_bound od.pos pr num
  obtain ⟨T,sub,i,_,e,ed,eq,comp⟩:=split od ord bal
  have heft := output_bounds (N:=2^s) (M:=10*d) (by positivity) sub pr (by exact_mod_cast cap.le) eq
  have low : 2^m+1≤F+2^(l+1) := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  have high : F≤2^m+2^(l+1)+1 := by rcases opposite_deviations idx with ⟨f,_⟩|⟨_,f⟩ <;> dsimp only [F] <;> omega
  obtain ⟨index,disc⟩:=allocation_index idx lg od.pos ed span gap low high heft.1 heft.2
  have ep:=Nat.pos_of_dvd_of_pos ed od.pos
  have et : e≠1 := by
    rintro rfl
    rw [show Nat.log 2 1=0 by decide,Nat.add_zero] at index
    rw [←index,mul_one] at eq
    exact OMA.GeneralComponent.F_pure_impossible idx (by omega) (fun q h=>pr q (sub h)) eq
  have lt : e<d := by
    apply lt_of_le_of_ne (Nat.le_of_dvd od.pos ed)
    intro same
    subst e
    rw [Nat.div_self ep,mul_one] at comp
    have ub : (∏q∈P,(1+1/(q:ℚ)))*1≤(2:ℕ) := by
      have g : (10*d:ℕ)<2*2^s := by omega
      have gg : (10:ℚ)*d<2*((2^s:ℕ):ℚ) := by exact_mod_cast g
      have z : (0:ℚ)<((2^s:ℕ):ℚ) := by positivity
      rw [mul_one]
      exact (lt_of_mul_lt_mul_right (cap.trans gg) z.le).le
    obtain ⟨lo,hi⟩:=output_bounds (M:=2) (N:=1) (by decide) (T:=P\T) sdiff_subset pr (by simpa using ub) comp
    exact right_impossible idx lg (fun q h=>⟨pr q (sdiff_subset h),(ord q (sdiff_subset h)).2.1⟩) comp lo (by simpa using hi)
  exact ⟨T,sub,e,i,ed,by omega,lt,index,disc,eq,comp⟩

end OMA.ResidualGaussian


/- Pick the normalized charge and the binary cutoff before any support or index. -/
namespace OMA.ResidualGaussian
open Finset

theorem fixed_model {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5
     ∀ m l (P : Finset ℕ), m=2*l+1 → 30+s+32*d^2≤l →
       (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       Odd d ∧ d∣c ∧ 5*d<2^s ∧ 2^s<10*d ∧ m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 ∧
       ∃ L R : Finset ℕ, ∃ e i : ℕ, Disjoint L R ∧ (∀q∈L∪R,q∈P\T ∧ q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) ∧
         e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
         (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
         ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) := by
  classical
  obtain ⟨T,cert,_,data⟩:=OMA.ResidualClosure.canonical oc cu
  refine ⟨T,cert,?_⟩
  intro N D s d m l P idx lg ord flat
  let X:=N/N.gcd D
  let h:=D/N.gcd D
  obtain ⟨_,oh,le,all⟩:=data
  change h≤X at le
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨dy,hd,dc,avoid,eq⟩:=all (4^m+1) (2*m+1) P five ord flat
  change X=2^s at dy
  change 5∣h at hd
  change d∣c at dc
  have dz : 5*d=h := Nat.mul_div_cancel' hd
  have od : Odd d := oh.of_dvd_nat (show d∣h from ⟨5,(Nat.div_mul_cancel hd).symm⟩)
  have gx : 5*d<2^s := by
    have not5 : ¬5∣(2:ℕ)^s := fun dv=>(by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow dv)
    apply lt_of_le_of_ne (dz ▸ dy ▸ le)
    intro same
    exact not5 (same ▸ dvd_mul_right ..)
  let Q:=P\T
  have qs (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 ∧ ¬q∣d :=
    ⟨(ord q (sdiff_subset hq)).1,(ord q (sdiff_subset hq)).2.1,(avoid q hq).2⟩
  change ((4^m+1)/5)*X*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) at eq
  rw [dy] at eq
  obtain ⟨L,sub,iE,i,ed,one,proper,ix,lt,left,right⟩:=OMA.ResidualGaussian.proper idx (by omega) od
    ((show 32*d^2≤l by omega).trans (Nat.lt_two_pow_self (n:=l)).le) (by omega : s≤2*m+1) gx qs eq
  have ux : 2^s<10*d := by
    have b : (4^m+1)*2^s*(∏q∈Q,(q+1))=4^m*(10*d)*(∏q∈Q,q) := by
      calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
                conv_lhs => rw [←Nat.mul_div_cancel' five]
                ring
           _ = _ := by rw [eq,pow_succ,pow_mul]; ring
    exact (abundance_bound od.pos (fun q h=>(qs q h).1) b).2
  have raw : (4^m+1)*2^s*(∏q∈Q,(q+1))=2^(2*m+1)*(5*d)*(∏q∈Q,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [eq]; ring
  have charge:=fixed_odd_index_bound om ((by decide : Odd 5).mul od) gx.le
    (fun q (hq : q∈Q)=>⟨(qs q hq).1,(qs q hq).2.1,fun dv=>((qs q hq).1.dvd_mul.mp dv).elim
      (fun h=>(avoid q hq).1 ((Nat.prime_dvd_prime_iff_eq (qs q hq).1 Nat.prime_five).mp h)) (qs q hq).2.2⟩) raw
  refine ⟨od,dc,gx,ux,charge,L,Q\L,iE,i,(Finset.disjoint_left.mpr (fun q hl hr=>(mem_sdiff.mp hr).2 hl)),?_,ed,one,proper,ix,lt,left,right⟩
  intro q mem
  have mq : q∈Q := (mem_union.mp mem).elim (fun h=>sub h) (fun hh=>sdiff_subset hh)
  exact ⟨mq,(qs q mq).1,(qs q mq).2.1,(avoid q mq).1,(qs q mq).2.2⟩

end OMA.ResidualGaussian




/- Stream checked prefix rows in preorder. Each row contains its cutoff
and its surviving children; the pending stack reconstructs the prefix. -/
namespace OMA.MultiPrimePrefix
open Finset

private theorem gcd_grow {P Q : Finset ℕ} (sub : P⊆Q) :
    (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ))) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem gcd_factor_divisors {ds : List ℕ} (pr : ∀p∈ds,p.Prime) {v : ℕ} (dv : v∣ds.prod) :
    v∈ds.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1} := by
  induction ds generalizing v with
  | nil => simpa using Nat.eq_one_of_dvd_one dv
  | cons p ps ih =>
    obtain ⟨a,b,ap,bp,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show v∣p*ps.prod from dv)
    have bm := ih (fun r h=>pr r (List.mem_cons_of_mem _ h)) bp
    rcases (pr p (List.mem_cons_self ..)).eq_one_or_self_of_dvd a ap with rfl|rfl
    · simpa only [one_mul,List.foldr_cons] using mem_union_left _ bm
    · exact mem_union_right _ (mem_image.mpr ⟨_,bm,rfl⟩)

/-- A valid stream consumes every possible prefix. Finite composite
witnesses provide small kernel computations for large rejected candidates. -/
theorem gcd_blocks {d C t start : ℕ} {Q P₀ F Wits : Finset ℕ} {lo hi : ℚ}
    (dp : 0<d) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*d*(∏q∈Q,q)) (off : ∀q∈Q,q∉F)
    (lower : lo≤∏q∈Q,(1+1/(q:ℚ))) (upper : (∏q∈Q,(1+1/(q:ℚ)))≤hi)
    (initial : Q.filter (fun r=>r ≤ start)=P₀) (chunks : List (List (ℕ×List ℕ))) :
    let ab (P : Finset ℕ) : ℚ := ∏r∈P,(1+1/(r:ℚ))
    let check (b : ℕ) (P : Finset ℕ) (row : ℕ×List ℕ) : Bool :=
      let B := row.1
      let n := 2*((Nat.log 2 B-1)/2)+1
      let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
      let rem := d/d.gcd (∏r∈P,(r+1))
      let test (I : Finset ℕ) (δ j : ℕ) : Bool :=
        let q := 2^j*δ*(∏r∈I,r)-1
        let reject := decide (∃v∈Wits,1<q.gcd v ∧ q.gcd v<q)
        decide (b<q → q≤B → q∉F → ¬q∣d → q∉row.2 → reject=false →
          hi<ab P*(1+1/(q:ℚ)))
      let exps (I : Finset ℕ) (δ : ℕ) : Bool :=
        let base := δ*(∏r∈I,r)
        let lo := Nat.log 2 ((b+1)/base)
        let high := Nat.log 2 ((B+1)/base)
        if B+1<base then true else (List.range (high+1-lo)).all (fun k=>test I δ (lo+k))
      let ds := rem.primeFactorsList.foldr (fun p (S : Finset ℕ)=>S∪S.image (p*·)) {1}
      let factors (I : Finset ℕ) : Bool := decide (∀δ∈ds,exps I δ=true)
      decide (b≤B ∧ 3≤n ∧ 2^n≤B ∧
        ab P*((((B:ℚ)+1)/((B:ℚ)-1))^(rem.primeFactorsList.length+A.card)*(4*(2:ℚ)^n/(4*(2:ℚ)^n-3)))<lo) &&
        decide (∀I∈A.powerset,factors I=true)
    let step (stack : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) : Option (List (ℕ×Finset ℕ)) :=
      match stack with
      | [] => none
      | (b,P)::rest =>
        if hi<ab P then some rest else
        if check b P row then some (row.2.map (fun q=>(q,insert q P)) ++ rest) else none
    let raw (s : List (ℕ×Finset ℕ)) (row : ℕ×List ℕ) :=
      match s with
      | []=>[]
      | (_,P)::rest=>row.2.map (fun q=>(q,insert q P)) ++ rest
    let jump (s : List (ℕ×Finset ℕ)) (chunk : List (ℕ×List ℕ)) := chunk.foldl raw s
    let init := [(start,P₀)]
    chunks.foldl jump init=[] →
    (∀i : ℕ, i<chunks.length →
      (chunks[i]!).foldlM step ((chunks.take i).foldl jump init)=some ((chunks.take (i+1)).foldl jump init)) →
    False := by
  intro ab check step raw jump init ending tests
  let possible (z : ℕ×Finset ℕ) := Q.filter (fun r=>r≤z.1)=z.2
  have reach (rows : List (ℕ×List ℕ)) (finish : List (ℕ×Finset ℕ)) (todo : List (ℕ×Finset ℕ)) (todoProof : ∃z∈todo,possible z)
      (cert : rows.foldlM step todo=some finish) : ∃z∈finish,possible z := by
    induction rows generalizing todo with
    | nil =>
      change some todo=some finish at cert
      have eq := Option.some.inj cert
      exact eq ▸ todoProof
    | cons row rows ih =>
      cases todo with
      | nil => simp at todoProof
      | cons hd rest =>
        obtain ⟨b,P⟩ := hd
        by_cases high : hi<ab P
        · simp only [List.foldlM_cons,step,if_pos high] at cert
          apply ih rest ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            have sub : P⊆Q := hp ▸ filter_subset ..
            exact (not_lt_of_ge ((gcd_grow sub).trans upper) high).elim
          · exact ⟨z,hr,hp⟩
        by_cases good : check b P row=true
        · simp only [List.foldlM_cons,step,if_neg high,if_pos good] at cert
          apply ih (row.2.map (fun q=>(q,insert q P)) ++ rest) ?_ cert
          obtain ⟨z,hz,hp⟩:=todoProof
          rcases List.mem_cons.mp hz with eq|hr
          · subst z
            change Q.filter (fun r=>r≤b)=P at hp
            let B := row.1
            let n := 2*((Nat.log 2 B-1)/2)+1
            let A := P.filter (fun r=>∀s∈P,¬r∣s+1)
            let rem := d/d.gcd (∏r∈P,(r+1))
            simp only [check,Bool.and_eq_true,decide_eq_true_eq] at good
            obtain ⟨⟨rise,n3,cut,small⟩,ck⟩ := good
            let F' := F∪(Icc (b+1) B).filter (fun q=>q∣d ∨ hi<ab P*(1+1/(q:ℚ)))
            have ps : P⊆Q := hp ▸ filter_subset ..
            have off' (q : ℕ) (hq : q∈Q) : q∉F' := by
              intro hz
              rcases mem_union.mp hz with hf|hs
              · exact off _ hq hf
              obtain ⟨interval,hd|gt⟩:=mem_filter.mp hs
              · exact (ord q hq).2.2 hd
              · have fresh : q∉P := by
                  intro hm
                  have a := (mem_Icc.mp interval).1
                  have k := (mem_filter.mp (hp.symm ▸ hm : q∈Q.filter (fun r=>r≤b))).2
                  omega
                have u := (gcd_grow (insert_subset hq ps)).trans upper
                rw [prod_insert fresh,mul_comm] at u
                exact (not_lt_of_ge u) gt
            obtain ⟨q,mem,pref⟩ := branch (A:=A) (F:=F') (R:=row.2.toFinset) (n:=n) (rem:=rem)
              dp ord flat off' lower hp rfl rfl rise ⟨_,rfl⟩ n3 cut le_rfl small (by
                intro I hiI δ hδ j hj q bq qB no nmem
                have outside : q∉F := fun h=>no (mem_union_left _ h)
                have rest : ¬(q∣d ∨ hi<ab P*(1+1/(q:ℚ))) := fun h=>
                  no (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,qB⟩,h⟩))
                have dvd := Nat.mem_divisors.mp hδ
                have dd := gcd_factor_divisors (ds:=rem.primeFactorsList) (fun p hm=>Nat.prime_of_mem_primeFactorsList hm)
                  (v:=δ) (by rw [Nat.prod_primeFactorsList dvd.2]; exact dvd.1)
                have basele : δ*(∏r∈I,r)≤B+1 := by
                  have m := Nat.mul_le_mul_right (δ*(∏r∈I,r)) (Nat.one_le_two_pow (n:=j))
                  dsimp only [q] at qB
                  rw [mul_assoc] at qB
                  omega
                let base := δ*(∏r∈I,r)
                have pos : 0<base := by
                  by_contra! nz
                  have z : base=0 := by omega
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc,show δ*(∏r∈I,r)=0 from z,mul_zero] at bq
                  omega
                have top : 2^j*base≤row.1+1 := by
                  change 2^j*δ*(∏r∈I,r)-1≤row.1 at qB
                  rw [mul_assoc] at qB
                  change 2^j*(δ*(∏r∈I,r))≤row.1+1; omega
                have bot : b+1≤2^j*base := by
                  change b<2^j*δ*(∏r∈I,r)-1 at bq
                  rw [mul_assoc] at bq
                  change b+1≤2^j*(δ*(∏r∈I,r)); omega
                have st : Nat.log 2 ((b+1)/base)≤j := by
                  rw [←Nat.log_pow (b:=2) (by decide) j]
                  apply Nat.log_mono_right
                  exact (Nat.div_le_iff_le_mul pos).mpr (by omega)
                have en : j≤Nat.log 2 ((row.1+1)/base) := Nat.le_log_of_pow_le (by decide)
                  ((Nat.le_div_iff_mul_le pos).mpr top)
                have tested := ck I hiI δ dd
                change δ*(∏r∈I,r)≤row.1+1 at basele
                rw [if_neg (not_lt_of_ge basele)] at tested
                simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,decide_eq_false_iff_not] at tested
                by_cases witness : ∃v∈Wits,1<q.gcd v ∧ q.gcd v<q
                · obtain ⟨v,_,v1,vq⟩:=witness
                  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left q v) v1 vq
                · let lo := Nat.log 2 ((b+1)/base)
                  have add : Nat.log 2 ((b+1)/(δ*(∏r∈I,r)))+(j-lo)=j := by change lo+(j-lo)=j; omega
                  have ran : j-lo<Nat.log 2 ((row.1+1)/(δ*(∏r∈I,r)))+1-Nat.log 2 ((b+1)/(δ*(∏r∈I,r))) := by
                    change j-lo<Nat.log 2 ((row.1+1)/base)+1-lo; dsimp only [lo]; omega
                  have t := tested (j-lo) ran
                  rw [add] at t
                  exact (rest (Or.inr (t bq qB outside (fun h=>rest (Or.inl h)) (fun h=>nmem (List.mem_toFinset.mpr h)) witness))).elim)
            exact ⟨(q,insert q P),List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_toFinset.mp mem,rfl⟩),pref⟩
          · exact ⟨z,List.mem_append_right _ hr,hp⟩
        · simp [List.foldlM_cons,step,high,good] at cert
  have finish (bs : List (List (ℕ×List ℕ))) (st : List (ℕ×Finset ℕ)) (has : ∃z∈st,possible z)
      (last : bs.foldl jump st=[]) (ok : ∀i : ℕ, i<bs.length →
        (bs[i]!).foldlM step ((bs.take i).foldl jump st)=some ((bs.take (i+1)).foldl jump st)) : False := by
    induction bs generalizing st with
    | nil => change st=[] at last; subst st; simp at has
    | cons chunk bs ih =>
      have first := ok 0 (by simp)
      change chunk.foldlM step st=some (jump st chunk) at first
      apply ih (jump st chunk) (reach chunk _ st has first) last
      intro i hi
      have next := ok (i+1) (by simp [hi])
      simpa only [List.getElem!_cons_succ,List.take_succ_cons,List.foldl_cons] using next
  exact finish chunks init ⟨_,List.mem_singleton_self _,initial⟩ ending tests
end OMA.MultiPrimePrefix

/- Remove the ancestors of all odd core primes. The unaffected forest is
pure and the cost of removing the ancestors is bounded separately at each
core prime, with its exact multiplicity in the flat equation. The path
potential is from futurum-dev's forest bound (PR 65946). -/
namespace OMA.CoreTailSplit
open Finset OMA.LayerBudget

private theorem used_bound {C c t r : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ ¬q∣c) (rp : r.Prime) (r2 : r≠2) (rc : r∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    (∑q∈P,(q+1).factorization r)≤c.factorization r := by
  have qp : (∏q∈P,q)≠0 := prod_ne_zero_iff.mpr (fun q h=>(pr q h).1.ne_zero)
  have qsp : (∏q∈P,(q+1))≠0 := prod_ne_zero_iff.mpr (fun q _=>by omega)
  have cp : C≠0 := by
    intro he; rw [he,zero_mul] at flat
    exact (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hc.ne') qp) flat.symm
  have right : ¬r∣(∏q∈P,q) := by
    intro d
    obtain ⟨q,qs,dv⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
    exact (pr q qs).2 (((Nat.prime_dvd_prime_iff_eq rp (pr q qs).1).mp dv) ▸ rc)
  have n2 : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have v := congrArg (fun n : ℕ=>n.factorization r) flat
  simp only [Nat.factorization_mul cp qsp,Nat.factorization_mul (by positivity : 2^t*c≠0) qp,
    Nat.factorization_mul (by positivity : 2^t≠0) hc.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd right,Nat.factorization_eq_zero_of_not_dvd n2,zero_add,add_zero,
    Nat.factorization_prod (fun q (_ : q∈P)=>show q+1≠0 by omega),Finsupp.finsetSum_apply] at v
  omega

private theorem terminal_bound {c : ℕ} {P L : Finset ℕ} {g : ℕ→ℕ}
    (sub : L⊆P) (pr : ∀q∈P,q.Prime ∧ q≠2)
    (endpt : ∀q∈L,g q∈c.primeFactors ∧ g q≠2 ∧ g q∣q+1)
    (budget : ∀r∈c.primeFactors,r≠2 → (∑q∈P,(q+1).factorization r)≤c.factorization r) :
    (∏q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  let R (r : ℕ) : ℚ := (r:ℚ)/(r-1:ℚ)
  have r1 (r : ℕ) (hr : r∈c.primeFactors) : 1≤R r := by
    have gt : (1:ℚ)<r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt
    exact (le_div_iff₀ (by linarith : (0:ℚ)<r-1)).mpr (by linarith)
  have each (q : ℕ) (hq : q∈L) : ((q:ℚ)+1)/(q-1:ℚ)≤R (g q) := by
    obtain ⟨core,n2,dv⟩ := endpt q hq
    have prime := Nat.prime_of_mem_primeFactors core
    have ge : (2:ℚ)*(g q)≤q+1 := by exact_mod_cast two_mul_le prime n2 (pr q (sub hq)).1 (pr q (sub hq)).2 dv
    have p1 : (1:ℚ)<g q := by exact_mod_cast prime.one_lt
    have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub hq)).1.one_lt
    dsimp [R]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have count (r : ℕ) (hr : r∈c.primeFactors) : (L.filter (g · = r)).card≤c.factorization r := by
    let D := L.filter (g · = r)
    by_cases n2 : r=2
    · have empty : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro q h; obtain ⟨hL,eq⟩ := mem_filter.mp h; exact (endpt q hL).2.1 (eq.trans n2))
      change D.card≤_; simp [empty]
    calc
      D.card = ∑_q∈D,1 := by simp
      _ ≤ ∑q∈D,(q+1).factorization r := sum_le_sum (fun q h=>by
        obtain ⟨ql,eq⟩ := mem_filter.mp h
        exact (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd (by omega) (eq ▸ (endpt q ql).2.2))
      _ ≤ ∑q∈P,(q+1).factorization r := sum_le_sum_of_subset_of_nonneg
        (show D⊆P from (filter_subset ..).trans sub) (by intros; omega)
      _ ≤ _ := budget r hr n2
  calc
    _ ≤ ∏q∈L,R (g q) := prod_le_prod (fun q h=>by
      have q1 : (1:ℚ)<q := by exact_mod_cast (pr q (sub h)).1.one_lt
      exact div_nonneg (by positivity) (by linarith)) each
    _ = ∏r∈c.primeFactors,∏_q∈L.filter (g · = r),R r :=
      (prod_fiberwise_of_maps_to' (fun q h=>(endpt q h).1) R).symm
    _ ≤ _ := prod_le_prod (fun r hr=>prod_nonneg (by intros; exact zero_le_one.trans (r1 r hr)))
      (fun r hr=>by rw [prod_const]; exact pow_le_pow_right₀ (r1 r hr) (count r hr))

/-- Deleting exactly the ordinary primes reached above a core prime leaves
a closed forest with simple, uniquely supplied odd children. -/
theorem split {C c t : ℕ} {P : Finset ℕ} (hc : 0<c)
    (pr : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (flat : C*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q)) :
    ∃Q⊆P, (∀p∈Q,∀r,r.Prime → r≠2 → r∣p+1 → r∈Q) ∧
      (∀r∈Q,∀p∈Q,∀s∈Q,r∣p+1 → r∣s+1 → p=s) ∧
      (∀p∈Q,∀r,r.Prime → r≠2 → ¬r*r∣p+1) ∧
      (∏q∈P,(1+1/(q:ℚ))) ≤ (∏q∈Q,(1+1/(q:ℚ)))*
        ∏r∈c.primeFactors,((r:ℚ)/(r-1:ℚ))^(c.factorization r) := by
  classical
  have pair q (h : q∈P) := And.intro (pr q h).1 (pr q h).2.1
  have eq : C*1*(∏q∈P,(q+1))=2^t*c*(∏q∈P,q) := by simpa using flat
  have ker (r : ℕ) (rr : r.Prime) (dv : r∣c) : r∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rr,dv,hc.ne'⟩
  obtain ⟨cl,_,un,_,_,sq,_,_⟩ := Generic.facts pair ker eq
  let E (r p : ℕ) := r.Prime ∧ r≠2 ∧ r∣p+1 ∧ p∈P
  let Bad (p : ℕ) := ∃r∈c.primeFactors,r≠2 ∧ Relation.ReflTransGen E r p
  let Q := P.filter (fun q=>¬Bad q)
  let X := P\Q
  have sub : Q⊆P := filter_subset ..
  have xs : X⊆P := sdiff_subset
  have off (p : ℕ) (h : p∈P) : p∉c.primeFactors := fun hm=>(pr p h).2.2 (Nat.dvd_of_mem_primeFactors hm)
  have closed (p : ℕ) (hp : p∈Q) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈Q := by
    have edge : E r p := ⟨rp,r2,d,sub hp⟩
    have good : ¬Bad r := fun ⟨u,um,u2,pat⟩=>(mem_filter.mp hp).2 ⟨u,um,u2,pat.tail edge⟩
    have outside : r∉c.primeFactors := fun rm=>good ⟨r,rm,r2,Relation.ReflTransGen.refl⟩
    exact mem_filter.mpr ⟨cl r rp r2 outside p (sub hp) d,good⟩
  refine ⟨Q,sub,closed,(fun r hr p hp s hs=>un r (pr r (sub hr)).1 (pr r (sub hr)).2.1
    (off r (sub hr)) p (sub hp) s (sub hs)),?_,?_⟩
  · intro p hp r rp r2 dv
    have rm := closed p hp r rp r2 ((dvd_mul_right r r).trans dv)
    exact sq r rp r2 (off r (sub rm)) p (sub hp) dv
  have child (q : ℕ) (hq : q∈X) : ∃u,u.Prime ∧ u≠2 ∧ u∣q+1 ∧ (u∈c.primeFactors ∨ u∈X) := by
    have bad : Bad q := by by_contra no; exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨xs hq,no⟩)
    obtain ⟨r,rc,n2,path⟩ := bad
    rcases path.cases_tail with eq|⟨u,ru,edge⟩
    · exact (off q (xs hq) (eq.symm ▸ rc)).elim
    refine ⟨u,edge.1,edge.2.1,edge.2.2.1,?_⟩
    by_cases uc : u∈c.primeFactors
    · exact Or.inl uc
    refine Or.inr (mem_sdiff.mpr ⟨cl u edge.1 edge.2.1 uc q (xs hq) edge.2.2.1,?_⟩)
    exact fun h=>(mem_filter.mp h).2 ⟨r,rc,n2,ru⟩
  let g (q : ℕ) := if h : q∈X then (child q h).choose else 1
  have dg (q : ℕ) (h : q∈X) : (g q).Prime ∧ g q≠2 ∧ g q∣q+1 ∧ (g q∈c.primeFactors ∨ g q∈X) := by
    simpa only [g,dif_pos h] using (child q h).choose_spec
  let L := X.filter (fun q=>g q∉X)
  let β (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
  have lx : L⊆X := filter_subset ..
  have path : (∏q∈X,(1+1/(q:ℚ)))≤∏q∈L,β q := path_bound g β X.card X rfl
    (fun q h=>(pr q (xs h)).1.pos)
    (fun q h hch=>by
      have two := two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1
      have := (dg q h).1.two_le; omega)
    (fun q h s hs hch eq=>un _ (dg q h).1 (dg q h).2.1 (off _ (xs hch))
      q (xs h) s (xs hs) (dg q h).2.2.1 (eq ▸ (dg s hs).2.2.1))
    (fun q h=>one_add_le_B (pr q (xs h)).1.two_le)
    (fun q h _=>B_step (dg q h).1.two_le
      (two_mul_le (dg q h).1 (dg q h).2.1 (pr q (xs h)).1 (pr q (xs h)).2.1 (dg q h).2.2.1))
  have bound := terminal_bound (g:=g) (c:=c) (lx.trans xs) pair (fun q h=>by
    have spec := dg q (lx h)
    exact ⟨spec.2.2.2.resolve_right (mem_filter.mp h).2,spec.2.1,spec.2.2.1⟩)
    (fun r h n2=>used_bound hc (fun q h=>⟨(pr q h).1,(pr q h).2.2⟩)
      (Nat.prime_of_mem_primeFactors h) n2 (Nat.dvd_of_mem_primeFactors h) flat)
  rw [←prod_sdiff sub (f:=fun q : ℕ=>1+1/(q:ℚ)),mul_comm (∏_∈P\Q,_)]
  exact mul_le_mul_of_nonneg_left (path.trans bound) (prod_nonneg (fun _ _=>by positivity))

end OMA.CoreTailSplit

/- Removing all paths to a single exceptional prime leaves an exact pure balance. -/
namespace OMA.ResidualGaussian
open Finset

theorem closed_pure {p C t : ℕ} {P Q : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p) (sub : Q⊆P)
    (closed : ∀q∈Q,∀r,r.Prime → r≠2 → r∣q+1 → r∈Q)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃K, K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q) := by
  let W:=∏q∈Q,(q+1)
  have avoid {r : ℕ} (rp : r.Prime) (r2 : r≠2) (outside : r∉Q) : ¬r∣W := by
    intro dvd
    obtain ⟨q,m,h⟩:=(rp.prime.dvd_finsetProd_iff _).mp dvd
    exact outside (closed q m r rp r2 h)
  have np : p∉Q := fun h=>(ordinary p (sub h)).2.2 dvd_rfl
  have cop : W.Coprime (p*(∏q∈P\Q,q)) := by
    apply Nat.Coprime.mul_right ((pp.coprime_iff_not_dvd.mpr (avoid pp p2 np)).symm)
    refine Nat.Coprime.prod_right (fun r h=>?_)
    obtain ⟨mem,no⟩:=mem_sdiff.mp h
    obtain ⟨rp,r2,_⟩:=ordinary r mem
    exact (rp.coprime_iff_not_dvd.mpr (avoid rp r2 no)).symm
  have dvd : W∣(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q)) := by
    have eq:(2^t*(∏q∈Q,q))*(p*(∏q∈P\Q,q))=2^t*p*(∏q∈P,q) := by
      rw [←prod_sdiff sub (f:=fun q : ℕ=>q)]
      ring
    rw [eq,←flat]
    exact dvd_mul_of_dvd_right (prod_dvd_prod_of_subset Q P (fun q:ℕ=>q+1) sub) _
  obtain ⟨K,hK⟩:=cop.dvd_of_dvd_mul_right dvd
  exact ⟨K,by simpa only [W,mul_comm] using hK.symm⟩

theorem prime_tail {p C t : ℕ} {P : Finset ℕ} (pp : p.Prime) (p2 : p≠2)
    (ordinary : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p)
    (flat : C*(∏q∈P,(q+1))=2^t*p*(∏q∈P,q)) :
    ∃Q⊆P, (∃K,K*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) ∧
      (∏q∈P,(1+1/(q:ℚ)))≤(∏q∈Q,(1+1/(q:ℚ)))*((p:ℚ)/(p-1:ℚ)) := by
  obtain ⟨Q,sub,cl,_,_,lim⟩:=OMA.CoreTailSplit.split pp.pos ordinary flat
  refine ⟨Q,sub,closed_pure pp p2 ordinary sub cl flat,?_⟩
  simpa [pp.primeFactors,pp.factorization_self] using lim

end OMA.ResidualGaussian

/- Two explicit windows for the abundances of complementary Gaussian subforests. -/
namespace OMA.ResidualGaussian
open Finset Erdos1052.AurifeuilleTower

theorem margins12 {m l : ℕ} (idx : m=2*l+1) (big : 50≤l) :
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)≤10000000000001*2^m) ∧
    (9999999999999*2^m≤10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs) ∧ 10000000000000*(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)≤10000000000001*2^m) := by
  have size := Nat.pow_le_pow_right (by decide : 0<2) big
  have split : (2:ℕ)^m=2^(l+1)*2^l := by rw [←pow_add]; congr 1; omega
  have grow := Nat.mul_le_mul_left (2^(l+1)) size
  rw [←split] at grow
  norm_num at grow
  have pos := Nat.one_le_pow (l+1) 2 (by decide)
  rcases opposite_deviations idx with ⟨f,g⟩|⟨g,f⟩ <;> omega

theorem window12 {C X k b : ℕ} {S : Finset ℕ} (pr : ∀p∈S,p.Prime)
    (hc : 0<C) (hk : 0<k) (small : b≤2*k)
    (lower : 9999999999999*X≤10000000000000*C) (upper : 10000000000000*C≤10000000000001*X)
    (eq : k*C*(∏q∈S,(q+1))=b*X*(∏q∈S,q)) :
    |(∏q∈S,(1+1/(q:ℚ)))-(b:ℚ)/k|≤1/1000000000000 := by
  have c : (0:ℚ)<C := by exact_mod_cast hc
  have k0 : (0:ℚ)<k := by exact_mod_cast hk
  have Z : (0:ℚ)<(∏q∈S,q : ℕ) := by exact_mod_cast Finset.prod_pos (fun q h=>(pr q h).pos)
  have l : 9999999999999*(X:ℚ)≤10000000000000*C := by exact_mod_cast lower
  have u : 10000000000000*(C:ℚ)≤10000000000001*X := by exact_mod_cast upper
  have s : (b:ℚ)≤2*k := by exact_mod_cast small
  have h : (k:ℚ)*C*(∏q∈S,(q+1) : ℕ)=b*X*((∏q∈S,q : ℕ):ℚ) := by exact_mod_cast eq
  rw [OMA.LayerBudget.abundance pr]
  have ratio : ((∏q∈S,(q+1) : ℕ):ℚ)/(∏q∈S,q : ℕ)=((b:ℚ)*X)/(k*C) := by
    rw [div_eq_div_iff Z.ne' (mul_pos k0 c).ne']; linear_combination h
  rw [ratio,abs_le]
  have ll := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr l)
  have uu := mul_nonneg (show 0≤(b:ℚ) by positivity) (sub_nonneg.mpr u)
  have ss := mul_nonneg (sub_nonneg.mpr s) c.le
  constructor <;> field_simp <;> nlinarith only [ll,uu,ss,c,k0,mul_pos k0 c]


theorem left_window {m l i e : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (_ep : 0<e) (ix : m=i+Nat.log 2 e) {L : Finset ℕ} (pr : ∀q∈L,q.Prime)
    (eq : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q)) :
    |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  obtain ⟨lo,hi⟩:=(margins12 idx large).1
  change 9999999999999*2^m≤10000000000000*F at lo
  have fp : 0<F := by have:=Nat.two_pow_pos m; omega
  have limit : e≤2*(2:ℕ)^(Nat.log 2 e) := by
    have z:=Nat.lt_pow_succ_log_self (by decide : 1<2) e
    rw [pow_succ] at z
    omega
  apply window12 (k:=2^Nat.log 2 e) (b:=e) pr fp (by positivity) limit lo hi
  change F*(∏q∈L,(q+1))=_ at eq
  rw [show (2:ℕ)^m=2^i*2^Nat.log 2 e by rw [←pow_add,←ix]]
  linear_combination (2^Nat.log 2 e)*eq

theorem right_window {m l i d e s : ℕ} (idx : m=2*l+1) (large : 50≤l)
    (ix : m=i+Nat.log 2 e) (sk : s+i≤2*m+1)
    (limit : 5*2^(Nat.log 2 e+1)*(d/e)≤2*2^s)
    {R : Finset ℕ} (pr : ∀q∈R,q.Prime)
    (eq : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 := by
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have om : Odd m:=⟨l,idx⟩
  have gs:=other_factor_dvd (n:=1) (k:=m) om
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  have g : G=5*(G/5) := (Nat.mul_div_cancel' gs).symm
  obtain ⟨lo,hi⟩:=(margins12 idx large).2
  change 9999999999999*2^m≤10000000000000*G at lo
  have gp : 0<G := by have:=Nat.two_pow_pos m; omega
  apply window12 (k:=2^s) (b:=5*2^(Nat.log 2 e+1)*(d/e)) pr gp (by positivity) limit lo hi
  change (G/5)*(∏q∈R,(q+1))=_ at eq
  have shift : (2:ℕ)^s*2^(2*m+1-s-i)=2^m*2^(Nat.log 2 e+1) := by
    rw [←pow_add,←pow_add]; congr 1; omega
  calc _ = 5*2^s*((G/5)*(∏q∈R,(q+1))) := by
              conv_lhs => rw [g]
              ring
       _ = (2^s*2^(2*m+1-s-i))*(5*(d/e)*(∏q∈R,q)) := by rw [eq]; ring
       _ = _ := by rw [shift]; ring

end OMA.ResidualGaussian

/- Every pure ordinary forest avoiding 3 and 5 has one of 42 possible prefixes at 655. -/
namespace OMA.GaussianPair
open Finset


private theorem pool_closed : ∀q∈Finset.range 656,q.Prime → q≠2 → q≠3 → q≠5 →
    (∀r∈(q+1).primeFactors,r≠2 → r∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) ∧ ¬r*r∣q+1) → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem all_prefixes : ∀P∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ).powerset,
    (∀q∈P,∀r∈(q+1).primeFactors,r≠2 → r∈P) →
    (∀r∈P,∀q∈P,∀s∈P,r∣q+1 → r∣s+1 → q=s) → P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by decide +kernel

theorem profile {Q : Finset ℕ} {C t : ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (flat : C*(∏q∈Q,(q+1))=2^t*(∏q∈Q,q)) :
    let P:=Q.filter (·≤655)
    P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ∧ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ≤ (fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P := by
  intro P
  have orig (q : ℕ) (h : q∈Q) := And.intro (pr q h).1 (pr q h).2.1
  have raw : C*1*(∏q∈Q,(q+1))=2^t*1*(∏q∈Q,q) := by simpa using flat
  obtain ⟨cl,_,un,_,_,sq,_,_⟩:=OMA.LayerBudget.Generic.facts (N:=∅) orig
    (fun r rr dvd=>(rr.not_dvd_one dvd).elim) raw
  have low (q : ℕ) (h : q∈Q) {r : ℕ} (rm : r∈(q+1).primeFactors) (n2 : r≠2) : r<q := by
    have hr:=Nat.prime_of_mem_primeFactors rm
    have two:=OMA.LayerBudget.two_mul_le hr n2 (pr q h).1 (pr q h).2.1 (Nat.dvd_of_mem_primeFactors rm)
    have:=hr.two_le
    omega
  have every (q : ℕ) : q∈P → q∈({7,13,31,61,103,127,181,223,433,487} : Finset ℕ) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro qm
      obtain ⟨hq,le⟩:=mem_filter.mp qm
      obtain ⟨qp,n2,n3,n5⟩:=pr q hq
      apply pool_closed q (mem_range.mpr (by omega)) qp n2 n3 n5
      intro r rm r2
      have rr:=Nat.prime_of_mem_primeFactors rm
      have lt:=low q hq rm r2
      have inQ:=cl r rr r2 (by simp) q hq (Nat.dvd_of_mem_primeFactors rm)
      exact ⟨ih r lt (mem_filter.mpr ⟨inQ,by omega⟩),sq r rr r2 (by simp) q hq⟩
  have pm : P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)) := by
    apply all_prefixes P (mem_powerset.mpr every)
    · intro q h r rm n2
      obtain ⟨qm,le⟩:=mem_filter.mp h
      have lt:=low q qm rm n2
      exact mem_filter.mpr ⟨cl r (Nat.prime_of_mem_primeFactors rm) n2 (by simp) q qm (Nat.dvd_of_mem_primeFactors rm),by omega⟩
    · intro r hr q hq s hs
      have rQ: r∈Q:=filter_subset _ _ hr
      exact un r (pr r rQ).1 (pr r rQ).2.1 (by simp) q (filter_subset _ _ hq) s (filter_subset _ _ hs)
  have mono : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q := by
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have top:=OMA.MultiPrimePrefix.tail (d:=1) (B:=655) (b:=9) (by decide)
    (fun q h=>⟨(pr q h).1,(pr q h).2.1,(pr q h).1.not_dvd_one⟩)
    (by simpa using flat) (by decide) (by decide) (by decide)
  refine ⟨pm,mono,?_⟩
  norm_num [P] at top ⊢
  exact top

end OMA.GaussianPair

/- Uniform separation of the abundance ratio of two disjoint pure forests. -/
namespace OMA.GaussianPair
open Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
private theorem separated : ∀P∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),∀Q∈([ ∅, {7}, {31}, {127}, {7,13}, {7,31}, {7,127}, {7,223}, {31,61}, {31,127}, {7,13,31}, {7,13,103}, {7,13,127}, {7,31,61}, {7,31,127}, {7,31,223}, {7,31,433}, {7,127,223}, {31,61,127}, {31,61,487}, {7,13,31,61}, {7,13,31,103}, {7,13,31,127}, {7,13,103,127}, {7,31,61,127}, {7,31,61,223}, {7,31,61,487}, {7,31,127,223}, {7,31,127,433}, {31,61,127,487}, {7,13,31,61,103}, {7,13,31,61,127}, {7,13,31,61,487}, {7,13,31,103,127}, {7,31,61,127,223}, {7,31,61,127,487}, {7,31,61,223,487}, {7,13,31,61,103,127}, {7,13,31,61,103,487}, {7,13,31,61,127,487}, {7,31,61,127,223,487}, {7,13,31,61,103,127,487}] : List (Finset ℕ)),Disjoint P Q →
    ∀t∈([(5/8:ℚ),5/4]:List ℚ),
    (t+1/10000)*(fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) P < (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) Q ∨ (fun (P : Finset ℕ) => (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P*((656/654:ℚ)^(P.filter (fun r=>∀q∈P,¬r∣q+1)).card*(2048/2045:ℚ))) Q < (t-1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by decide +kernel

theorem separated_pure {L R : Finset ℕ} {C D i j : ℕ} {t : ℚ}
    (dis : Disjoint L R)
    (lp : ∀q∈L,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (rp : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5)
    (leq : C*(∏q∈L,(q+1))=2^i*(∏q∈L,q))
    (req : D*(∏q∈R,(q+1))=2^j*(∏q∈R,q))
    (choice : t=5/8 ∨ t=5/4) :
    (t+1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L < (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R ∨ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) R < (t-1/10000)*(fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) L := by
  obtain ⟨a,al,au⟩:=profile lp leq
  obtain ⟨b,bl,bu⟩:=profile rp req
  have s:=separated _ a _ b (dis.mono (filter_subset ..) (filter_subset ..)) t
    (by rcases choice with rfl|rfl <;> simp)
  have tp : 0≤t-1/10000 := by rcases choice with rfl|rfl <;> norm_num
  rcases s with lo|hi
  · exact Or.inl ((mul_le_mul_of_nonneg_left au (by linarith)).trans_lt (lo.trans_le bl))
  · exact Or.inr (bu.trans_lt (hi.trans_le (mul_le_mul_of_nonneg_left al tp)))

end OMA.GaussianPair

/- There are only two possible abundance ratios if the two Gaussian charges are equal. -/
namespace OMA.ResidualGaussian

theorem square_scale {p s : ℕ} (pos : 0<p) (gap : 5*p^2 < 2^s)
    (disc : 2^s*p ≤ 10*p^2*2^(Nat.log 2 p)) :
    let k:=Nat.log 2 p
    let u:ℕ:=2^k
    (s=k+k+3 ∨ s=k+k+4) ∧
    ∃ t : ℚ, (t=5/4 ∨ t=5/8) ∧
      ((5*2^(k+1)*p:ℕ):ℚ)/((2^s:ℕ):ℚ)=t*((p:ℚ)/(u:ℚ)) := by
  intro k u
  have lo : u≤p := Nat.pow_log_le_self _ pos.ne'
  have hi : p<2*u := by
    have h:=Nat.lt_pow_succ_log_self (by decide : 1<2) p
    simpa only [k,u,pow_succ,mul_comm] using h
  have pow (n : ℕ) : (2:ℕ)^(k+k+n)=u*u*2^n := by simp only [u,pow_add]
  have ux : 2^s ≤ 10*p*u := by
    apply Nat.le_of_mul_le_mul_right _ pos
    change 2^s*p ≤ 10*p^2*u at disc
    nlinarith only [disc]
  have bottom : k+k+2<s := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    nlinarith only [h,gap,Nat.mul_self_le_mul_self lo]
  have top : s<k+k+5 := by
    by_contra! ne
    have h:=Nat.pow_le_pow_right (by decide : 0<2) ne
    rw [pow] at h
    have uz : 0<u := by dsimp [u]; positivity
    nlinarith only [h,ux,Nat.mul_lt_mul_of_pos_right hi uz,sq_nonneg (u:ℤ)]
  have cases : s=k+k+3 ∨ s=k+k+4 := by omega
  refine ⟨cases,?_⟩
  have z : (u:ℚ)≠0 := by dsimp [u]; positivity
  rcases cases with rfl|rfl
  · refine ⟨5/4,Or.inl rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^3:ℕ):ℚ)=_
    push_cast
    field_simp
    <;> ring
  · refine ⟨5/8,Or.inr rfl,?_⟩
    rw [pow,pow_succ]
    change ((5*(u*2)*p:ℕ):ℚ)/((u*u*2^4:ℕ):ℚ)=_
    push_cast
    field_simp
    <;> ring

end OMA.ResidualGaussian

/- For a large prime-square charge a high Gaussian balance must use the ordinary prime 3. -/
namespace OMA.ResidualGaussian
open Finset OMA.GaussianPair

private theorem mass_mono {S P : Finset ℕ} (sub : S⊆P) : (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) S ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  · intro q _ _; exact le_add_of_nonneg_right (by positivity)

private theorem mass_one (P : Finset ℕ) : 1 ≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) P :=
  Finset.one_le_prod (fun q _=>le_add_of_nonneg_right (by positivity))

private theorem transfer {x a b aa bb t : ℚ}
    (lt : |a-x|≤1/1000000000000) (rt : |b-t*x|≤1/1000000000000)
    (one : 1≤aa) (la : aa≤a) (lb : bb≤b)
    (lu : a≤aa*(50001/50000)) (ru : b≤bb*(50001/50000))
    (scale : t=5/4 ∨ t=5/8)
    (sep : (t+1/10000)*aa<bb ∨ bb<(t-1/10000)*aa) : False := by
  obtain ⟨l1,l2⟩:=abs_le.mp lt
  obtain ⟨r1,r2⟩:=abs_le.mp rt
  rcases scale with rfl|rfl <;> rcases sep with h|h <;> linarith

theorem prime_square_three {p m l s i e : ℕ} {L R : Finset ℕ}
    (pp : p.Prime) (largep : 100000≤p) (idx : m=2*l+1) (large : 50≤l) (sk : s+i≤2*m+1)
    (gap : 5*p^2 < 2^s) (ed : e∣p^2) (one : 1<e) (proper : e<p^2)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*p^2*2^(Nat.log 2 e))
    (dis : Disjoint L R) (ordinary : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣p^2)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(p^2/e)*(∏q∈R,q)) : 3∈L∪R := by
  classical
  by_contra no
  have ep : e=p := by
    obtain ⟨v,v2,hv⟩:=(Nat.dvd_prime_pow pp).mp ed
    interval_cases v <;> simp_all
  subst e
  have red : p^2/p=p := by rw [pow_two,Nat.mul_div_cancel _ pp.pos]
  rw [red] at right
  have qs (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ ¬q∣p := by
    obtain ⟨pr,n2,_,nd⟩:=ordinary q h
    exact ⟨pr,n2,fun dv=>nd (dv.trans (dvd_pow_self _ (by decide : 2≠0)))⟩
  have ls (q : ℕ) (h : q∈L) := qs q (mem_union_left R h)
  have rs (q : ℕ) (h : q∈R) := qs q (mem_union_right L h)
  obtain ⟨A,as,⟨K,ak⟩,au⟩:=prime_tail pp (by omega) ls left
  obtain ⟨B,bs,⟨J,bj⟩,bu⟩:=prime_tail pp (by omega) rs right
  have pref (q : ℕ) (h : q∈L∪R) : q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠5 := by
    obtain ⟨pr,n2,n5,_⟩:=ordinary q h
    exact ⟨pr,n2,fun eq=>no (eq ▸ h),n5⟩
  obtain ⟨_,t,sc,targ⟩:=square_scale pp.pos gap disc
  have lwin:=left_window idx (by omega) pp.pos ix (fun q h=>(ls q h).1) left
  have le : 5*2^(Nat.log 2 p+1)*p≤2*2^s := by
    have po:=Nat.pow_log_le_self 2 pp.ne_zero
    have less:=Nat.mul_le_mul_right p po
    rw [pow_succ]
    nlinarith only [less,gap]
  have rwin:=right_window (d:=p^2) (e:=p) (s:=s) idx (by omega) ix (by omega) (by rw [red]; exact le)
    (fun q h=>(rs q h).1) (by rw [red]; exact right)
  rw [red,targ] at rwin
  have sep := separated_pure (dis.mono as bs) (fun q h=>pref q (mem_union_left R (as h)))
    (fun q h=>pref q (mem_union_right L (bs h))) ak bj (Or.symm sc)
  have pq : (100000:ℚ)≤p := by exact_mod_cast largep
  have shrink : (p:ℚ)/(p-1)≤50001/50000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  apply transfer lwin rwin (mass_one A) (mass_mono as) (mass_mono bs) _ _ sc sep
  · exact au.trans (mul_le_mul_of_nonneg_left shrink ((by linarith [mass_one A] : (0:ℚ)≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) A)))
  · exact bu.trans (mul_le_mul_of_nonneg_left shrink ((by linarith [mass_one B] : (0:ℚ)≤ (fun (P : Finset ℕ) => ∏q∈P,(1+1/(q:ℚ))) B)))

end OMA.ResidualGaussian

/- For all balanced supports at one fixed core, the same forced set leaves a dyadic numerator and an odd divisor of five times the core. -/
namespace OMA.ResidualClosure
open Finset

theorem canonical_saturated {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃ T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (∀q, q.Prime → q≠2 → ¬q∣c → (q∣5*U ∨ ∃r∈T,q∣r+1) → q∈T) ∧
    (∀q∈T,q≤5*U) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q)
     let X:=N/N.gcd D; let h:=D/N.gcd D
     h∣5*c ∧ Odd h ∧ h≤X ∧ ∀ V k (S : Finset ℕ), 5∣V →
       (∀q∈S,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q) →
       X=2^(X.factorization 2) ∧ 5∣h ∧ h/5∣c ∧
       (∀q∈S\T,q≠5 ∧ ¬q∣(h/5)) ∧
       (V/5)*X*(∏q∈S\T,(q+1))=2^k*(h/5)*(∏q∈S\T,q)) := by
  classical
  have hc:=oc.pos
  obtain ⟨T,ct,closed,small⟩:=saturate (c:=c) (Nat.mul_pos (by decide : 0<5) (hc.trans_le cu))
  refine ⟨T,ct,closed,small,?_⟩
  intro N D X h
  let g:=N.gcd D
  have dp : 0<D := Nat.mul_pos hc (prod_pos (fun q m=>(ct q m).1.pos))
  have gp : 0<g := Nat.gcd_pos_of_pos_right N dp
  have H : h*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have Z : X*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have co : h.Coprime X := (Nat.coprime_div_gcd_div_gcd gp).symm
  have divs : (∏q∈T,q)∣5*N := by
    apply Finset.prod_primes_dvd _ (fun q h=>(ct q h).1.prime)
    intro q h
    rcases (ct q h).2.2.2 with dv|⟨r,rt,_,dv⟩
    · exact dv.trans (show 5*U∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_right ..)
    · exact (dv.trans (dvd_prod_of_mem (fun r : ℕ=>r+1) rt)).trans
        (show (∏r∈T,(r+1))∣5*N by dsimp [N]; rw [←mul_assoc]; exact dvd_mul_left ..)
  have d5c : h∣5*c := by
    apply co.dvd_of_dvd_mul_left
    have dvd : h*g∣(X*(5*c))*g := by
      rw [H,show X*(5*c)*g=c*(5*(X*g)) by ring,Z]
      exact Nat.mul_dvd_mul_left c divs
    exact Nat.dvd_of_mul_dvd_mul_right gp dvd
  have oh : Odd h := (oc.mul (prod_induction _ Odd (fun _ _=>Odd.mul) odd_one
      (fun q m=>(ct q m).1.odd_of_ne_two (ct q m).2.1))).of_dvd_nat (show h∣D from H ▸ dvd_mul_right ..)
  have dn : D≤N := Nat.mul_le_mul cu (prod_le_prod' (fun q _=>Nat.le_succ q))
  refine ⟨d5c,oh,Nat.div_le_div_right dn,?_⟩
  intro V k S seed ord flat
  have sub:=support hc (fun q h=>⟨(ord q h).1,(ord q h).2.1⟩) flat (T:=T) (by
    intro q qt
    obtain ⟨p,n2,off,src⟩:=ct q qt
    exact ⟨p,n2,off,src.imp (fun d=>d.trans (Nat.mul_dvd_mul_right seed U)) id⟩)
  obtain ⟨hp,hx,ord',eq⟩:=normalize hc cu ord flat sub
  change 0<h at hp
  change h≤X at hx
  change V*X*(∏q∈S\T,(q+1))=2^k*h*(∏q∈S\T,q) at eq
  have ex (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) : r∉S\T := by
    intro rm
    obtain ⟨rs,rt⟩:=mem_sdiff.mp rm
    apply rt (closed r pr r2 (ord r rs).2.2 ?_)
    change r∣5*(U*(∏q∈T,(q+1))) at dn
    rw [←mul_assoc] at dn
    rcases pr.dvd_mul.mp dn with du|ds
    · exact Or.inl du
    · exact Or.inr ((pr.prime.dvd_finsetProd_iff _).mp ds)
  have no (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dn : r∣5*N) :
      ¬r∣2^k*(∏q∈S\T,q) := by
    intro dvd
    rcases pr.dvd_mul.mp dvd with dv|ds
    · exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    · obtain ⟨q,qm,dv⟩:=(pr.prime.dvd_finsetProd_iff _).mp ds
      exact ex r pr r2 dn ((Nat.prime_dvd_prime_iff_eq pr (ord' q qm).1).mp dv ▸ qm)
  have pow : X=2^(X.factorization 2) := by
    apply Nat.eq_of_factorization_eq (hp.trans_le hx).ne' (by positivity)
    intro r
    by_cases r2 : r=2
    · subst r; rw [Nat.factorization_pow_self Nat.prime_two]
    by_cases pr : r.Prime
    · have nd : ¬r∣X := by
        intro dx
        have dn : r∣5*N := dx.trans ((show X∣N from Z ▸ dvd_mul_right ..).trans (dvd_mul_left ..))
        have dv : r∣h*(2^k*(∏q∈S\T,q)) := by
          rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dx V) _
        exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt ((pr.dvd_mul.mp dv).resolve_right (no r pr r2 dn)) dx) co
      rw [Nat.factorization_eq_zero_of_not_dvd nd,Nat.factorization_eq_zero_of_not_dvd (fun d=>r2
        ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d)))]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]
  have five : 5∣h := by
    have d : 5∣h*(2^k*(∏q∈S\T,q)) := by
      rw [show h*(2^k*(∏q∈S\T,q))=2^k*h*(∏q∈S\T,q) by ring,←eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _
    exact (Nat.prime_five.dvd_mul.mp d).resolve_right (no _ Nat.prime_five (by decide) (dvd_mul_right ..))
  have hz:=Nat.mul_div_cancel' five
  have vz:=Nat.mul_div_cancel' seed
  refine ⟨pow,five,Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) (hz.symm ▸ d5c),?_,?_⟩
  · intro q qm
    exact ⟨fun e=>ex 5 Nat.prime_five (by decide) (dvd_mul_right ..) (e ▸ qm),
      fun d=>(ord' q qm).2.2 (d.trans (show h/5∣h from ⟨5,(Nat.div_mul_cancel five).symm⟩))⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc _ = (5*(V/5))*X*(∏q∈S\T,(q+1)) := by ring
         _ = 2^k*(5*(h/5))*(∏q∈S\T,q) := by rw [hz,vz,eq]
         _ = _ := by ring

end OMA.ResidualClosure

/- Pick the normalized charge and the binary cutoff before any support or index. -/
namespace OMA.ResidualGaussian
open Finset

theorem fixed_model_three {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5
     ∀ m l (P : Finset ℕ), m=2*l+1 → (30≤l ∧ 32*d^2≤2^l) →
       (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       Odd d ∧ d∣c ∧ 5*d<2^s ∧ 2^s<10*d ∧ m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 ∧
       ∃ L R : Finset ℕ, ∃ e i : ℕ, Disjoint L R ∧ (∀q∈L∪R,(q=3 → 5∣c ∧ ¬3∣c ∧ ¬3∣U) ∧ q∈P\T ∧ q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) ∧
         e∣d ∧ 1<e ∧ e<d ∧ m=i+Nat.log 2 e ∧ 2^s*e≤10*d*2^(Nat.log 2 e) ∧
         (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) ∧
         ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) := by
  classical
  obtain ⟨T,cert,closed,_,data⟩:=OMA.ResidualClosure.canonical_saturated oc cu
  refine ⟨T,cert,?_⟩
  intro N D s d m l P idx lg ord flat
  let X:=N/N.gcd D
  let h:=D/N.gcd D
  obtain ⟨_,oh,le,all⟩:=data
  change h≤X at le
  have om : Odd m:=⟨l,idx⟩
  have five : 5∣4^m+1 := by simpa using om.nat_add_dvd_pow_add_pow 4 1
  obtain ⟨dy,hd,dc,avoid,eq⟩:=all (4^m+1) (2*m+1) P five ord flat
  change X=2^s at dy
  change 5∣h at hd
  change d∣c at dc
  have dz : 5*d=h := Nat.mul_div_cancel' hd
  have od : Odd d := oh.of_dvd_nat (show d∣h from ⟨5,(Nat.div_mul_cancel hd).symm⟩)
  have gx : 5*d<2^s := by
    have not5 : ¬5∣(2:ℕ)^s := fun dv=>(by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow dv)
    apply lt_of_le_of_ne (dz ▸ dy ▸ le)
    intro same
    exact not5 (same ▸ dvd_mul_right ..)
  let Q:=P\T
  have qs (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 ∧ ¬q∣d :=
    ⟨(ord q (sdiff_subset hq)).1,(ord q (sdiff_subset hq)).2.1,(avoid q hq).2⟩
  change ((4^m+1)/5)*X*(∏q∈Q,(q+1))=2^(2*m+1)*d*(∏q∈Q,q) at eq
  rw [dy] at eq
  have ux : 2^s<10*d := by
    have b : (4^m+1)*2^s*(∏q∈Q,(q+1))=4^m*(10*d)*(∏q∈Q,q) := by
      calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
                conv_lhs => rw [←Nat.mul_div_cancel' five]
                ring
           _ = _ := by rw [eq,pow_succ,pow_mul]; ring
    exact (abundance_bound od.pos (fun q h=>(qs q h).1) b).2
  have cap : 10*d ≤ 32*d^2 := by have := od.pos; nlinarith only [Nat.mul_self_le_mul_self (show 1≤d by omega),Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans lg.2))
  obtain ⟨L,sub,iE,i,ed,one,proper,ix,lt,left,right⟩:=OMA.ResidualGaussian.proper idx lg.1 od
    lg.2 (by omega : s≤2*m+1) gx qs eq
  have raw : (4^m+1)*2^s*(∏q∈Q,(q+1))=2^(2*m+1)*(5*d)*(∏q∈Q,q) := by
    calc _ = 5*(((4^m+1)/5)*2^s*(∏q∈Q,(q+1))) := by
              conv_lhs => rw [←Nat.mul_div_cancel' five]
              ring
         _ = _ := by rw [eq]; ring
  have charge:=fixed_odd_index_bound om ((by decide : Odd 5).mul od) gx.le
    (fun q (hq : q∈Q)=>⟨(qs q hq).1,(qs q hq).2.1,fun dv=>((qs q hq).1.dvd_mul.mp dv).elim
      (fun h=>(avoid q hq).1 ((Nat.prime_dvd_prime_iff_eq (qs q hq).1 Nat.prime_five).mp h)) (qs q hq).2.2⟩) raw
  refine ⟨od,dc,gx,ux,charge,L,Q\L,iE,i,(Finset.disjoint_left.mpr (fun q hl hr=>(mem_sdiff.mp hr).2 hl)),?_,ed,one,proper,ix,lt,left,right⟩
  intro q mem
  have mq : q∈Q := (mem_union.mp mem).elim (fun h=>sub h) (fun hh=>sdiff_subset hh)
  have th (ee : q=3) : 5∣c ∧ ¬3∣c ∧ ¬3∣U := by
    subst q
    have three : ¬3∣c := (ord 3 (sdiff_subset mq)).2.2
    have noT : 3∉T := (mem_sdiff.mp mq).2
    have avoid := fun (root : 3∣5*U ∨ ∃r∈T,3∣r+1) => noT (closed 3 Nat.prime_three (by decide) three root)
    refine ⟨?_,three,fun du=>avoid (Or.inl (dvd_mul_of_dvd_right du 5))⟩
    by_contra no5
    have present:=closed 5 Nat.prime_five (by decide) no5 (Or.inl (dvd_mul_right 5 U))
    exact avoid (Or.inr ⟨5,present,by decide⟩)
  exact ⟨th,mq,(qs q mq).1,(qs q mq).2.1,(avoid q mq).1,(qs q mq).2.2⟩

end OMA.ResidualGaussian

/- A finite interval for a charged ordinary forest can exclude a proposed Gaussian allocation. -/
namespace OMA.ResidualAtlas
open Finset


theorem init {Q : Finset ℕ} (pr : ∀q∈Q,q.Prime ∧ q≠2) : Q.filter (·≤2)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨mem,le⟩:=mem_filter.mp h
  have p:=(pr q mem).1.two_le
  have n2:=(pr q mem).2
  omega


theorem from_side {d ch : ℕ} {Q : Finset ℕ} {F : Finset ℕ} {C t : ℕ} {x : ℚ}
    (gap : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) ch x F) (cd : ch∣d) (set : ∀r∈F,r=5 ∨ r∣d)
    (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (flat : C*(∏q∈Q,(q+1))=2^t*ch*(∏q∈Q,q))
    (close : |(∏q∈Q,(1+1/(q:ℚ)))-x|≤1/1000000000000) : False := by
  apply gap (fun q h=>⟨(ord q h).1,(ord q h).2.1,fun dv=>(ord q h).2.2.2 (dv.trans cd)⟩) flat _ close
  intro q qm h
  exact (set q h).elim (ord q qm).2.2.1 (ord q qm).2.2.2

theorem windows {d s e m l i : ℕ} (idx : m=2*l+1) (big : 50 ≤ l) (sk : s+i ≤ 2*m+1)
    (ed : e∣d) (one : 0<e) (gap : 5*d < 2^s) (ix : m=i+Nat.log 2 e)
    {L R : Finset ℕ} (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) : ¬(fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) d s e := by
  intro block
  apply block ord left right (OMA.ResidualGaussian.left_window idx big one ix (fun q h=>(ord q (mem_union_left R h)).1) left)
  apply OMA.ResidualGaussian.right_window idx big ix sk _ (fun q h=>(ord q (mem_union_right L h)).1) right
  have lo:=Nat.mul_le_mul_right (d/e) (Nat.pow_log_le_self 2 one.ne')
  have cost : e*(d/e)=d := Nat.mul_div_cancel' ed
  rw [cost] at lo
  rw [pow_succ]
  nlinarith only [lo,gap]

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate0 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 3 (3/2:ℚ) ({3,5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[])],
    [(31,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1499999/1000000:ℚ)) (hi:=(1500001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate1 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 5 (5/4:ℚ) ({5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(17,[7]),(61,[13,19,31]),(416,[79,103,127]),(2048,[631,1663]),(4101,[1663]),(8192,[8191]),(11384,[]),(2048,[]),(915,[823]),(1266,[]),(969,[]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783])],
    [(16749,[3967,8191]),(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455509,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573]),(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[])],
    [(2097152,[]),(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071]),(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834158,[])],
    [(1797067,[524287,1769281]),(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831648,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111]),(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379362,[4194271,16248703,16777183])],
    [(134217728,[16248703,16777183,33554167,116916223]),(407220590,[33554167,116916223,233803903]),(2446887112,[233803903,1073733343,1108813087,2079833983,2147483647]),(11248135859,[1073733343,2079833983,2147483647,5091590143]),(252775498115,[]),(24496079106,[2147483647,5091590143]),(491363618461,[478830393343]),(537311579281,[]),(36060736897,[]),(28343672580,[5091590143]),(41031780006,[]),(14437641455,[]),(3020493783,[1108813087,2079833983,2147483647]),(3256273515,[2079833983,2147483647])],
    [(3860724382,[2147483647]),(5648318189,[]),(4605935697,[]),(3436374209,[2147483647]),(4625971287,[]),(3991789383,[]),(2498547702,[2079833983,2147483647]),(2839684944,[2147483647]),(3926886435,[]),(3393028255,[]),(2712855946,[2147483647]),(3537388972,[]),(3154198161,[]),(536870912,[])],
    [(396967651,[]),(382084448,[33554167,116916223,233803903,259979263]),(2070727814,[233803903,259979263,1073733343,1108813087]),(3897551695,[1073733343,2147483647]),(6118515725,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10081892600,[5091590143]),(12074251649,[]),(9722470441,[]),(7173706519,[5091590143]),(8350192182,[]),(6954194729,[]),(5714144342,[4159668223,5091590143]),(6452833505,[5091590143])],
    [(7214808235,[]),(6303680904,[]),(4004884390,[1073733343,1108813087,2147483647]),(5811106370,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12507567403,[]),(8589934592,[5091590143]),(8589934592,[]),(6421889402,[]),(4774464061,[2147483647]),(7367320854,[]),(5532110192,[5091590143]),(5997572891,[]),(2147483648,[1108813087,2147483647])],
    [(2147483648,[2147483647]),(2640876847,[]),(2570783503,[]),(2043652982,[]),(525082843,[259979263]),(536870912,[]),(368601343,[259979263]),(429495696,[]),(435410342,[]),(196050009,[116916223]),(227895384,[]),(145528109,[]),(47785029,[16777183]),(62656669,[])],
    [(47418968,[]),(8388608,[2096893,4194271]),(13845121,[4194271]),(20667319,[16248703]),(23679157,[]),(10408518,[]),(6074147,[]),(2219627,[524221,524287]),(3849602,[524287]),(12519017,[1048573,4194271,8662657]),(135311625,[16248703,67108351,116916223]),(442138691,[67108351,116916223]),(730349863,[116916223,536866807,554410111,636452863]),(1523355183,[536866807,636452863])],
    [(1995115515,[636452863]),(2185307140,[2079833983,2147477503,2147483647]),(2395012934,[2147477503,2147483647]),(2640409998,[2147483647]),(3432140198,[]),(3080477428,[]),(2387795337,[2147483647]),(3070246098,[]),(2785760488,[]),(1902907189,[]),(823733280,[554410111,636452863]),(783447120,[]),(923317413,[]),(683678281,[])],
    [(807576502,[]),(536870912,[]),(162639307,[116916223]),(183965086,[]),(149754695,[]),(16663860,[8662657,16248703]),(16537583,[16248703]),(18411463,[16777183,17325313]),(20681020,[17325313]),(23484314,[]),(20600679,[]),(18221079,[16777183]),(20034287,[]),(11860937,[])],
    [(4619096,[1048573,4194271]),(7298228,[4194271]),(8388608,[]),(5085843,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[]),(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287])],
    [(5307702,[1048573]),(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287]),(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573])],
    [(1219398,[]),(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344371,[4194271]),(15550308,[14154247]),(17469571,[]),(12573971,[4194271]),(16761367,[16248823]),(18337713,[])],
    [(9931512,[7077127]),(9372291,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[]),(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271])],
    [(5094889,[]),(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[]),(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[])],
    [(2097152,[2096893]),(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573]),(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[])],
    [(907873,[]),(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287]),(661185,[]),(587132,[]),(131072,[131071]),(183689,[])],
    [(160469,[]),(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381]),(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191])],
    [(10702,[]),(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[]),(2048,[]),(1465,[1063]),(1268,[]),(1063,[])],
    [(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[]),(128,[61,79,127]),(168,[79,127,139]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487])],
    [(1404,[487]),(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[])],
    [(512,[]),(441,[]),(322,[]),(287,[139,223]),(290,[277]),(351,[]),(342,[]),(141,[]),(153,[127]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[])],
    [(296,[]),(182,[139]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,71,89,4233723448168536515,310258318949799677149,982295677400247293330542,81982361475662457803123481}:Finset ℕ)) (lo:=(1249999999999/1000000000000:ℚ)) (hi:=(1250000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<25 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate2 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 7 (7/4:ℚ) ({5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[])],
    [(31,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1749999/1000000:ℚ)) (hi:=(1750001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate3 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 9 (9/8:ℚ) ({3,5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(43,[11,17,23,31]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[])],
    [(7391,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(55,[31]),(174,[61,67,127]),(512,[127,271,487]),(1815,[271,487,1087]),(8192,[1951,8191]),(12372,[8191]),(22044,[15607,16381]),(26770,[16381])],
    [(32768,[]),(26502,[]),(9140,[]),(2549,[1087]),(4181,[]),(2048,[1951]),(2048,[]),(536,[487]),(739,[541]),(1122,[]),(512,[]),(489,[127]),(1263,[991]),(1603,[])],
    [(396,[271]),(512,[]),(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[])],
    [(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381])],
    [(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[])],
    [(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[])],
    [(282,[127,137,191]),(512,[137,191,367,383,487]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487])],
    [(761,[733]),(874,[]),(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127])],
    [(149,[]),(97,[47,61,71]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[]),(128,[71,127]),(125,[]),(143,[]),(83,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,296335,863753,4652454,70492079}:Finset ℕ)) (lo:=(1124999999999/1000000000000:ℚ)) (hi:=(1125000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<10 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate4 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 11 (11/8:ℚ) ({5,11}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[3,7]),(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3979,[751,1033]),(13271,[6007,8191]),(21005,[8191]),(34446,[16381]),(46729,[]),(24240,[16381]),(29741,[])],
    [(7401,[]),(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[])],
    [(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,41,114,3565,4403,81631}:Finset ℕ)) (lo:=(1374999/1000000:ℚ)) (hi:=(1375001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate5 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 15 (15/8:ℚ) ({3,5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[11,13]),(20,[13,19]),(26,[19]),(32,[31]),(36,[]),(24,[]),(19,[19]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(1874999/1000000:ℚ)) (hi:=(1875001/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate6 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 17 (17/16:ℚ) ({5,17}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(55,[31]),(174,[61,67,127]),(512,[127,271,487]),(1816,[271,487,1087]),(8192,[1951,8191]),(12396,[8191]),(22101,[15607,16381]),(26855,[16381]),(32768,[]),(26584,[]),(9150,[]),(2550,[1087]),(4184,[]),(2048,[1951])],
    [(2048,[]),(536,[487]),(739,[541]),(1122,[]),(512,[]),(489,[127]),(1263,[991]),(1604,[]),(396,[271]),(512,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,37,1221,1810,4277,16031}:Finset ℕ)) (lo:=(1062499/1000000:ℚ)) (hi:=(1062501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate7 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 19 (19/16:ℚ) ({5,19}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(28,[7]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783]),(16749,[3967,8191]),(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455509,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573])],
    [(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[]),(2097152,[]),(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071])],
    [(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834158,[]),(1797067,[524287,1769281]),(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831649,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111])],
    [(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379367,[4194271,16248703,16777183]),(134217728,[16248703,16777183,33554167,116916223]),(407221172,[33554167,116916223,233803903]),(2446908120,[233803903,1073733343,1108813087,2079833983,2147483647]),(11248668602,[1073733343,2079833983,2147483647,5091590143]),(253044818241,[]),(24498605927,[2147483647,5091590143]),(492212233141,[478830393343]),(538326488248,[]),(36066212999,[]),(28346491680,[5091590143])],
    [(41037688250,[]),(14438519173,[]),(3020525795,[1108813087,2079833983,2147483647]),(3256318161,[2079833983,2147483647]),(3860787142,[2147483647]),(5648430133,[]),(4606010136,[]),(3436415644,[2147483647]),(4626035648,[]),(3991837306,[]),(2498573987,[2079833983,2147483647]),(2839718897,[2147483647]),(3926940543,[]),(3393068651,[])],
    [(2712881770,[2147483647]),(3537426606,[]),(3154228083,[]),(536870912,[]),(396968315,[]),(382084960,[33554167,116916223,233803903,259979263]),(2070742859,[233803903,259979263,1073733343,1108813087]),(3897615658,[1073733343,2147483647]),(6118673355,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10082249260,[5091590143]),(12074763206,[]),(9722802124,[]),(7173923208,[5091590143])],
    [(8350485774,[]),(6954398360,[]),(5714258911,[4159668223,5091590143]),(6452979610,[5091590143]),(7214990883,[]),(6303820333,[]),(4004940668,[1073733343,1108813087,2147483647]),(5811224860,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12508116336,[]),(8589934592,[5091590143]),(8589934592,[]),(6422034109,[]),(4774560044,[2147483647])],
    [(7367511306,[]),(5532202236,[5091590143]),(5997681076,[]),(2147483648,[1108813087,2147483647]),(2147483648,[2147483647]),(2640901318,[]),(2570803380,[]),(2043670568,[]),(525083810,[259979263]),(536870912,[]),(368601915,[259979263]),(429496473,[]),(435411007,[]),(196050144,[116916223])],
    [(227895567,[]),(145528184,[]),(47785037,[16777183]),(62656683,[]),(47418976,[]),(8388608,[2096893,4194271]),(13845122,[4194271]),(20667321,[16248703]),(23679160,[]),(10408518,[]),(6074147,[]),(2219627,[524221,524287]),(3849602,[524287]),(12519018,[1048573,4194271,8662657])],
    [(135311689,[16248703,67108351,116916223]),(442139377,[67108351,116916223]),(730351734,[116916223,536866807,554410111,636452863]),(1523363326,[536866807,636452863]),(1995129482,[636452863]),(2185323896,[2079833983,2147477503,2147483647]),(2395033061,[2147477503,2147483647]),(2640434461,[2147483647]),(3432175626,[]),(3080505968,[]),(2387815343,[2147483647]),(3070274449,[]),(2785783828,[]),(1902919894,[])],
    [(823735661,[554410111,636452863]),(783449705,[]),(923320405,[]),(683680249,[]),(807578790,[]),(536870912,[]),(162639400,[116916223]),(183965205,[]),(149754774,[]),(16663861,[8662657,16248703]),(16537585,[16248703]),(18411464,[16777183,17325313]),(20681022,[17325313]),(23484317,[])],
    [(20600681,[]),(18221080,[16777183]),(20034288,[]),(11860938,[]),(4619096,[1048573,4194271]),(7298229,[4194271]),(8388608,[]),(5085843,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[])],
    [(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287]),(5307702,[1048573]),(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287])],
    [(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573]),(1219398,[]),(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344371,[4194271]),(15550309,[14154247])],
    [(17469572,[]),(12573971,[4194271]),(16761368,[16248823]),(18337714,[]),(9931513,[7077127]),(9372292,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[])],
    [(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271]),(5094889,[]),(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[])],
    [(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[]),(2097152,[2096893]),(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573])],
    [(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[]),(907873,[]),(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287])],
    [(661185,[]),(587132,[]),(131072,[131071]),(183689,[]),(160469,[]),(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381])],
    [(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191]),(10702,[]),(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[])],
    [(2048,[]),(1465,[1063]),(1268,[]),(1063,[]),(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,37,71,89,5377973028754627465,1538089113091560101611,2211700601239162186449558,5782053740576992115033641}:Finset ℕ)) (lo:=(1187499999999/1000000000000:ℚ)) (hi:=(1187500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<21 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate8 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 21 (21/16:ℚ) ({3,5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(24,[11,13,23]),(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[]),(32,[23,31]),(32,[31]),(61,[61]),(72,[]),(43,[]),(31,[31])],
    [(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1312499/1000000:ℚ)) (hi:=(1312501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate9 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 23 (23/16:ℚ) ({5,23}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[])],
    [(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154645,[8806261]),(8806261,[]),(10661504,[8806261]),(9421998,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071])],
    [(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[])],
    [(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(282,[127,137,191])],
    [(512,[137,191,367,383,487]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487]),(761,[733])],
    [(874,[]),(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127]),(149,[])],
    [(31,[13,31]),(32,[31]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,74555,743699,1002174,1510698581}:Finset ℕ)) (lo:=(1437499999999/1000000000000:ℚ)) (hi:=(1437500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate10 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 27 (27/16:ℚ) ({3,5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(15,[7,11]),(28,[11,13,17,23]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103])],
    [(117,[]),(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[])],
    [(110,[103]),(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71])],
    [(71,[]),(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[])],
    [(41,[41]),(41,[]),(32,[17,23,31]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(33,[31]),(46,[]),(39,[]),(26,[23]),(32,[31]),(35,[]),(32,[31])],
    [(35,[]),(18,[17]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(1687499/1000000:ℚ)) (hi:=(1687501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate11 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 31 (31/16:ℚ) ({5,31}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(15,[7,11]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[])],
    [(128,[103,127]),(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[]),(22,[]),(10,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1937499/1000000:ℚ)) (hi:=(1937501/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate12 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 33 (33/32:ℚ) ({3,5,11}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(161,[43,47,127,131]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(512,[127]),(3980,[751,1033]),(13279,[6007,8191]),(21023,[8191]),(34482,[16381]),(46795,[]),(24258,[16381]),(29768,[]),(7405,[])],
    [(352,[131,191,263]),(424,[]),(508,[]),(302,[]),(131,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,41,1311,2387,3145,14842}:Finset ℕ)) (lo:=(1031249/1000000:ℚ)) (hi:=(1031251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate13 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 35 (35/32:ℚ) ({5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(61,[13,19,31]),(416,[79,103,127]),(2048,[631,1663]),(4101,[1663]),(8192,[8191]),(11384,[]),(2048,[]),(915,[823]),(1266,[]),(969,[]),(128,[31,37,127]),(1176,[223,433,607,991,1063]),(3469,[607,991,1783]),(16749,[3967,8191])],
    [(34314,[7933,8191,19423]),(122925,[19423,63463]),(413995,[63463,131071,155383]),(1981903,[524287]),(3648091,[1048573]),(6455510,[]),(717164,[155383,524287]),(1695142,[524287,1015423]),(2574067,[1015423,1048573]),(3448166,[1048573]),(5137648,[4194271]),(5854816,[]),(3411541,[]),(2097152,[])],
    [(1081349,[1015423,1048573]),(1210230,[1048573]),(1368135,[]),(1205687,[]),(524288,[524287]),(766178,[]),(131072,[131071]),(187836,[]),(131072,[16381,19423,126943,131071]),(606335,[126943,131071,524287]),(1504742,[524287]),(2231117,[1048573]),(2834159,[]),(1797067,[524287,1769281])],
    [(2536914,[1048573,1769281,2031103]),(3177561,[1769281,2031103]),(3114023,[]),(3653927,[]),(2400986,[]),(2831649,[]),(1769281,[]),(885999,[]),(433301,[126943,131071,155383,262111]),(537744,[131071,155383,262111,524287]),(1379778,[155383,262111,524287,1048447]),(5305766,[524287,1048447,4194271]),(38379376,[4194271,16248703,16777183]),(134217728,[16248703,16777183,33554167,116916223])],
    [(407222170,[33554167,116916223,233803903]),(2446944135,[233803903,1073733343,1108813087,2079833983,2147483647]),(11249581994,[1073733343,2079833983,2147483647,5091590143]),(253507847514,[]),(24502938831,[2147483647,5091590143]),(493673840983,[478830393343]),(540075281208,[]),(36075604473,[]),(28351325729,[5091590143]),(41047820627,[]),(14440024082,[]),(3020580675,[1108813087,2079833983,2147483647]),(3256394700,[2079833983,2147483647]),(3860894734,[2147483647])],
    [(5648622048,[]),(4606137750,[]),(3436486677,[2147483647]),(4626145984,[]),(3991919464,[]),(2498619050,[2079833983,2147483647]),(2839777105,[2147483647]),(3927033302,[]),(3393137903,[]),(2712926039,[2147483647]),(3537491123,[]),(3154279379,[]),(536870912,[]),(396969452,[])],
    [(382085838,[33554167,116916223,233803903,259979263]),(2070768652,[233803903,259979263,1073733343,1108813087]),(3897725314,[1073733343,2147483647]),(6118943598,[2147483647,4159668223,5091590143]),(8589934592,[4159668223,5091590143]),(10082860737,[5091590143]),(12075640262,[]),(9723370776,[]),(7174294705,[5091590143]),(8350989123,[]),(6954747468,[]),(5714455325,[4159668223,5091590143]),(6453230092,[5091590143]),(7215304016,[])],
    [(6304059368,[]),(4005037149,[1073733343,1108813087,2147483647]),(5811427997,[1108813087,2147483647,5091590143]),(8589934592,[2147483647]),(12509057478,[]),(8589934592,[5091590143]),(8589934592,[]),(6422282194,[]),(4774724595,[2147483647]),(7367837818,[]),(5532360033,[5091590143]),(5997866545,[]),(2147483648,[1108813087,2147483647]),(2147483648,[2147483647])],
    [(2640943270,[]),(2570837454,[]),(2043700715,[]),(525085468,[259979263]),(536870912,[]),(368602896,[259979263]),(429497804,[]),(435412147,[]),(196050375,[116916223]),(227895879,[]),(145528311,[]),(47785051,[16777183]),(62656706,[]),(47418990,[])],
    [(8388608,[2096893,4194271]),(13845123,[4194271]),(20667324,[16248703]),(23679164,[]),(10408519,[]),(6074147,[]),(2219627,[524221,524287]),(3849603,[524287]),(12519019,[1048573,4194271,8662657]),(135311799,[16248703,67108351,116916223]),(442140553,[67108351,116916223]),(730354943,[116916223,536866807,554410111,636452863]),(1523377285,[536866807,636452863]),(1995153425,[636452863])],
    [(2185352622,[2079833983,2147477503,2147483647]),(2395067565,[2147477503,2147483647]),(2640476398,[2147483647]),(3432236360,[]),(3080554894,[]),(2387849639,[2147483647]),(3070323051,[]),(2785823841,[]),(1902941675,[]),(823739743,[554410111,636452863]),(783454135,[]),(923325533,[]),(683683623,[]),(807582713,[])],
    [(536870912,[]),(162639559,[116916223]),(183965408,[]),(149754909,[]),(16663862,[8662657,16248703]),(16537587,[16248703]),(18411467,[16777183,17325313]),(20681025,[17325313]),(23484321,[]),(20600684,[]),(18221082,[16777183]),(20034291,[]),(11860939,[]),(4619096,[1048573,4194271])],
    [(7298229,[4194271]),(8388608,[]),(5085844,[]),(2097152,[1048447,1048573]),(2198088,[1048573,2096893]),(2663345,[2096893]),(2978616,[]),(2408481,[]),(2198042,[]),(1588877,[]),(947724,[262111,524287]),(1729315,[524221,524287]),(2110036,[524287]),(5307703,[1048573])],
    [(8388608,[]),(2637378,[1048573]),(3523648,[]),(1530473,[1048447,1048573]),(1792070,[1048573]),(2097152,[2096893]),(2097152,[]),(1792034,[]),(723210,[524221,524287]),(873915,[524287]),(1379909,[1048573]),(1589021,[]),(1092365,[1048573]),(1219398,[])],
    [(771033,[]),(661155,[155383,262111,524287]),(1150831,[262111,524287,1048447]),(2051616,[524221,524287,1769281,2031103]),(2475553,[524287,1769281,2031103]),(5628119,[1048573,1769281,2031103,4194271]),(8388608,[1769281,2031103,4194271,7077127]),(11344372,[4194271]),(15550311,[14154247]),(17469575,[]),(12573972,[4194271]),(16761370,[16248823]),(18337716,[]),(9931513,[7077127])],
    [(9372292,[]),(8388608,[]),(6381825,[4194271]),(7527119,[]),(7317930,[4194271]),(8388608,[]),(6336698,[]),(2302622,[]),(2819158,[]),(2970487,[1048573,1769281,2031103]),(3888447,[1769281,2031103]),(3966894,[]),(4626556,[4194271]),(5094889,[])],
    [(2878079,[]),(3382761,[]),(1856577,[]),(2097152,[]),(1769383,[1048447,1048573,1769281]),(2058942,[1048573,1769281,2031103]),(2097152,[1769281,2031103,2096893]),(2097152,[2096893]),(2097152,[]),(2199776,[2096893]),(2410508,[]),(2193565,[]),(1900045,[]),(2097152,[2096893])],
    [(2097152,[]),(2058902,[1769281,2031103]),(1900003,[]),(2097152,[]),(1769281,[]),(1292727,[]),(884182,[524221,524287]),(1063569,[524287]),(1601077,[1048573]),(1834504,[1769281]),(1769281,[]),(1276250,[1048573]),(1420309,[]),(907873,[])],
    [(524288,[262111,524287]),(639815,[524221,524287]),(754999,[524287]),(1150922,[1048573]),(1292823,[]),(943728,[]),(693893,[]),(524288,[524221,524287]),(524288,[524287]),(661185,[]),(587132,[]),(131072,[131071]),(183689,[]),(160469,[])],
    [(48633,[]),(32768,[16381,19423]),(32816,[19423]),(41602,[]),(32768,[]),(8192,[1783,7927,8191]),(13792,[7927,8191]),(19423,[8191]),(32768,[16381]),(41139,[]),(25561,[16381]),(31754,[]),(8192,[8191]),(10702,[])],
    [(9157,[]),(5133,[3967]),(6545,[]),(1430,[607]),(2048,[1213]),(2804,[]),(1736,[991,1213]),(2048,[1213]),(2202,[]),(2048,[]),(1465,[1063]),(1268,[]),(1063,[]),(512,[127,223])],
    [(2048,[1777]),(2048,[]),(701,[]),(244,[151,223]),(334,[223]),(444,[]),(299,[]),(128,[61,79,127]),(168,[79,127,139]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487]),(1404,[487])],
    [(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[]),(512,[])],
    [(441,[]),(322,[]),(287,[139,223]),(290,[277]),(351,[]),(342,[]),(141,[]),(153,[127]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[]),(296,[])],
    [(182,[139]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,31,71,89,4233723448168536515,310258318949799677149,982295677400247293330542,81982361475662457803123481}:Finset ℕ)) (lo:=(1093749999999/1000000000000:ℚ)) (hi:=(1093750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<25 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate14 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 37 (37/32:ℚ) ({5,37}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(512,[127,223]),(2048,[1777]),(2048,[]),(701,[]),(45,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,55,69}:Finset ℕ)) (lo:=(1156249/1000000:ℚ)) (hi:=(1156251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate15 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 43 (43/32:ℚ) ({5,43}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[3,7]),(634,[191,257,383]),(2048,[]),(823,[]),(1079,[]),(32,[13,31]),(63,[31]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127])],
    [(245,[]),(189,[]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,33,115}:Finset ℕ)) (lo:=(1343749/1000000:ℚ)) (hi:=(1343751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate16 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 47 (47/32:ℚ) ({5,47}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(55,[11,23,31]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[]),(7391,[]),(128,[31,127]),(363,[61,127]),(1278,[367,487,751])],
    [(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607])],
    [(131072,[15607,131071]),(2510994,[499423,524287]),(9154645,[8806261]),(8806261,[]),(10661504,[8806261]),(9421998,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[])],
    [(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471])],
    [(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(149,[]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[])],
    [(27,[13]),(32,[31]),(50,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,31,595255,1550818,5033067,18067511}:Finset ℕ)) (lo:=(1468749999999/1000000000000:ℚ)) (hi:=(1468750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate17 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 51 (51/32:ℚ) ({3,5,17}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[7,11]),(26,[11,13,23]),(32,[13,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(43,[43]),(48,[]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(32,[31]),(35,[]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1593749/1000000:ℚ)) (hi:=(1593751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate18 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 57 (57/32:ℚ) ({3,5,19}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[7]),(18,[11,13]),(24,[13]),(32,[31]),(36,[]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(1781249/1000000:ℚ)) (hi:=(1781251/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate19 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 59 (59/32:ℚ) ({5,59}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(18,[7,11]),(36,[11,13,23,31]),(76,[13,31,43]),(255,[43,103,127]),(1197,[1117]),(1117,[]),(431,[127]),(763,[]),(508,[]),(128,[43,61,127]),(187,[61,127]),(300,[127,223]),(512,[223,487])],
    [(533,[487]),(598,[]),(512,[]),(360,[]),(285,[223]),(327,[]),(161,[127]),(239,[223]),(268,[]),(173,[]),(106,[]),(65,[23,31,47]),(120,[31,103]),(221,[61,103,127])],
    [(400,[103,127,367]),(542,[127,367,487]),(1441,[367,487,823]),(2048,[487,733,823,1951]),(3061,[733,823]),(5254,[823]),(10373,[8191]),(14253,[]),(4872,[]),(2529,[823,1951]),(3649,[1951]),(4488,[]),(2905,[]),(2437,[1951])],
    [(2785,[]),(2081,[]),(2046,[823,1471]),(2095,[1471]),(2443,[]),(2048,[]),(1747,[1471]),(1982,[1951]),(2048,[]),(664,[487]),(800,[733]),(926,[823]),(1077,[]),(629,[])],
    [(603,[367,487]),(721,[487]),(846,[733]),(956,[]),(688,[]),(463,[]),(301,[127]),(512,[367]),(512,[]),(352,[]),(128,[127]),(159,[]),(128,[47,61,103,127]),(139,[61,103,127])],
    [(193,[103,127]),(251,[127]),(417,[]),(297,[]),(167,[127]),(249,[]),(201,[]),(128,[103,127]),(152,[127]),(222,[191]),(251,[]),(183,[]),(128,[127]),(164,[])],
    [(141,[]),(84,[]),(49,[31]),(87,[61]),(105,[]),(60,[41,47]),(55,[]),(71,[61]),(82,[]),(29,[]),(11,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,119,1222,1311,1595}:Finset ℕ)) (lo:=(1843749/1000000:ℚ)) (hi:=(1843751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate20 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 63 (63/32:ℚ) ({3,5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[11]),(13,[13]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1968749/1000000:ℚ)) (hi:=(1968751/1000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate21 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 65 (65/64:ℚ) ({5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(416,[79,103,127]),(2048,[631,1663]),(4105,[1663]),(8192,[8191]),(11405,[]),(2048,[]),(915,[823]),(1266,[]),(969,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,6,7,11,13,23,65,161}:Finset ℕ)) (lo:=(126953/125000:ℚ)) (hi:=(507813/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate22 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 67 (67/64:ℚ) ({5,67}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(91,[31]),(489,[127]),(1263,[991]),(1604,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,6,7,11,13,55}:Finset ℕ)) (lo:=(523437/500000:ℚ)) (hi:=(261719/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate23 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 69 (69/64:ℚ) ({3,5,23}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(78,[31,47]),(160,[47,61,127,137]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951]),(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071])],
    [(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071]),(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111])],
    [(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[]),(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471])],
    [(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951]),(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(282,[127,137,191]),(512,[137,191,367,383,487])],
    [(565,[487,547]),(700,[547]),(889,[]),(682,[]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[]),(527,[383,487]),(637,[487]),(761,[733]),(874,[])],
    [(610,[]),(523,[487]),(604,[]),(512,[]),(285,[]),(373,[367]),(448,[]),(269,[137,191]),(267,[]),(327,[]),(137,[]),(128,[127]),(149,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,74555,743699,11525001,131365094}:Finset ℕ)) (lo:=(1078124999999/1000000000000:ℚ)) (hi:=(1078125000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate24 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 71 (71/64:ℚ) ({5,71}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(83,[61]),(125,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(554687/500000:ℚ)) (hi:=(17334/15625:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate25 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 73 (73/64:ℚ) ({5,73}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(53,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(71289/62500:ℚ)) (hi:=(570313/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate26 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 77 (77/64:ℚ) ({5,7,11}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127])],
    [(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(47,[43]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(300781/250000:ℚ)) (hi:=(601563/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate27 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 79 (79/64:ℚ) ({5,79}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7]),(76,[13,31]),(2048,[631,1663]),(4104,[1663]),(8192,[8191]),(11401,[]),(2048,[]),(153,[61,127]),(260,[127,157,223]),(512,[157,223,487]),(599,[223,313,487]),(900,[313,487]),(1404,[487]),(2048,[1783])],
    [(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(525,[487]),(607,[]),(512,[]),(358,[223,313]),(487,[313,487]),(512,[487]),(523,[]),(512,[]),(441,[])],
    [(322,[]),(254,[157,223]),(318,[223,313]),(386,[313]),(456,[]),(364,[]),(296,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,23,33,65,161}:Finset ℕ)) (lo:=(617187/500000:ℚ)) (hi:=(154297/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate28 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 93 (93/64:ℚ) ({3,5,31}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(15,[7,11]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[]),(22,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(363281/250000:ℚ)) (hi:=(726563/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate29 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 97 (97/64:ℚ) ({5,97}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(39,[11,23,31]),(128,[31,43,127]),(758,[127,193]),(6805,[991,3967]),(18109,[7927,8191]),(25346,[8191]),(38135,[16381]),(49706,[49663]),(55235,[]),(31280,[16381]),(32768,[]),(8192,[7933,8191]),(8192,[8191])],
    [(10525,[]),(9292,[]),(2048,[991,1543]),(2111,[1543]),(2735,[]),(2048,[]),(327,[127,193]),(680,[193]),(1637,[1543]),(1988,[]),(512,[]),(219,[193]),(270,[]),(65,[31])],
    [(128,[61,127]),(190,[127]),(336,[193]),(429,[367]),(502,[487]),(512,[]),(200,[193]),(229,[]),(83,[47,61]),(117,[61]),(128,[127]),(177,[]),(107,[]),(22,[13])],
    [(32,[31]),(40,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,23,43,71,3182,30459,253897,446165}:Finset ℕ)) (lo:=(189453/125000:ℚ)) (hi:=(757813/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<4 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate30 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 99 (99/64:ℚ) ({3,5,11}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7,17]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71]),(71,[])],
    [(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[]),(41,[41])],
    [(41,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(773437/500000:ℚ)) (hi:=(386719/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate31 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 105 (105/64:ℚ) ({3,5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(16,[11,13]),(20,[13,19]),(26,[19]),(32,[31]),(36,[]),(24,[]),(19,[19]),(23,[23]),(27,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(102539/62500:ℚ)) (hi:=(820313/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate32 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 111 (111/64:ℚ) ({3,5,37}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[7]),(19,[11,13]),(26,[13]),(32,[31]),(40,[]),(25,[23]),(30,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(867187/500000:ℚ)) (hi:=(216797/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate33 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 117 (117/64:ℚ) ({3,5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(12,[7,11]),(22,[11,17]),(29,[23]),(32,[31]),(36,[]),(20,[]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(457031/250000:ℚ)) (hi:=(914063/500000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate34 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 119 (119/64:ℚ) ({5,7,17}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(26,[11,13,23]),(32,[13,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(43,[43]),(48,[]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(929687/500000:ℚ)) (hi:=(116211/62500:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate35 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 123 (123/64:ℚ) ({3,5,41}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(15,[11,13]),(18,[13]),(24,[]),(18,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(960937/500000:ℚ)) (hi:=(480469/250000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate36 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 127 (127/64:ℚ) ({5,127}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(14,[7,11]),(32,[11,13,23,31]),(40,[13,31]),(76,[31,43]),(128,[43,61,103]),(189,[61,103]),(307,[103]),(487,[487]),(512,[]),(245,[]),(163,[103]),(203,[]),(144,[])],
    [(107,[103]),(128,[]),(66,[43,61]),(82,[61]),(98,[]),(76,[]),(37,[23,31]),(49,[31]),(88,[61]),(106,[103]),(122,[]),(60,[47]),(71,[61]),(83,[])],
    [(32,[31]),(49,[]),(39,[]),(19,[]),(9,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(992187/500000:ℚ)) (hi:=(248047/125000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate37 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 129 (129/128:ℚ) ({3,5,43}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(634,[191,257,383]),(2048,[]),(823,[]),(1079,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,23,69}:Finset ℕ)) (lo:=(2015623/2000000:ℚ)) (hi:=(2015627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate38 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 131 (131/128:ℚ) ({5,131}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(128,[127]),(424,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(2046873/2000000:ℚ)) (hi:=(2046877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate39 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 137 (137/128:ℚ) ({5,137}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(46,[31]),(132,[61,127]),(285,[127]),(565,[487,547]),(700,[547]),(889,[]),(682,[]),(267,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,7,11,13,39}:Finset ℕ)) (lo:=(2140623/2000000:ℚ)) (hi:=(2140627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate40 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 139 (139/128:ℚ) ({5,139}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(35,[31]),(128,[61,127]),(141,[127]),(290,[277]),(351,[]),(163,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(2171873/2000000:ℚ)) (hi:=(2171877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate41 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 141 (141/128:ℚ) ({3,5,47}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(55,[11,23,31]),(512,[127]),(3977,[751,1033]),(13250,[6007,8191]),(20951,[8191]),(34339,[16381]),(46531,[]),(24187,[16381]),(29661,[]),(7391,[]),(128,[31,127]),(363,[61,127]),(1278,[367,487,751]),(2048,[487,733,751,1951])],
    [(5871,[733,751]),(309739,[131071,137803]),(524288,[137803,524287]),(683637,[524287]),(1164612,[1048573]),(1352365,[]),(707917,[]),(330184,[]),(131072,[131071]),(180196,[]),(3509,[751,1951]),(9173,[1951,6007,8191]),(32768,[6007,8191,15607]),(131072,[15607,131071])],
    [(2510994,[499423,524287]),(9154648,[8806261]),(8806261,[]),(10661507,[8806261]),(9422001,[]),(149624,[]),(90589,[15607,16381]),(193210,[131071]),(296065,[262111]),(333764,[]),(180046,[131071]),(271712,[249727]),(304884,[]),(41007,[])],
    [(12303,[8191]),(21882,[16381]),(26267,[]),(15036,[]),(5010,[]),(3443,[1951]),(4877,[]),(2343,[]),(2048,[751,1471]),(2487,[1471]),(3463,[]),(2048,[]),(1784,[1471]),(2048,[1951])],
    [(2048,[]),(611,[367]),(770,[733,751]),(887,[751]),(1040,[991]),(1197,[]),(883,[]),(149,[]),(128,[61,127]),(141,[127]),(229,[191]),(269,[]),(157,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,19,23,31,437658,595255,17834407,18067511}:Finset ℕ)) (lo:=(1101562499999/1000000000000:ℚ)) (hi:=(1101562500001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate42 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 143 (143/128:ℚ) ({5,11,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127]),(203,[])],
    [(163,[]),(128,[127]),(144,[]),(63,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(2234373/2000000:ℚ)) (hi:=(2234377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate43 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 149 (149/128:ℚ) ({5,149}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(320,[127,223]),(662,[223]),(1305,[]),(498,[]),(42,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(2328123/2000000:ℚ)) (hi:=(2328127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate44 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 151 (151/128:ℚ) ({5,151}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(30,[7]),(155,[127]),(334,[223]),(444,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,15}:Finset ℕ)) (lo:=(2359373/2000000:ℚ)) (hi:=(2359377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate45 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 157 (157/128:ℚ) ({5,157}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(19,[7]),(86,[31]),(182,[61,127]),(358,[127,223,313]),(599,[223,313,487]),(900,[313,487]),(1404,[487]),(2048,[1783]),(2048,[]),(1170,[]),(787,[487]),(985,[]),(708,[]),(487,[313,487])],
    [(512,[487]),(523,[]),(512,[]),(441,[]),(318,[223,313]),(386,[313]),(456,[]),(364,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,23,33,91,115}:Finset ℕ)) (lo:=(2453123/2000000:ℚ)) (hi:=(2453127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate46 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 161 (161/128:ℚ) ({5,7,23}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(31,[13,31]),(32,[31]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(2515623/2000000:ℚ)) (hi:=(2515627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate47 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 163 (163/128:ℚ) ({5,163}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(14,[7]),(48,[13,31]),(142,[31,103,127]),(3054,[991,1303,1663]),(6275,[1303,1663]),(12937,[7927,8191]),(17770,[8191]),(32768,[16381]),(35843,[]),(23412,[16381]),(28504,[]),(9527,[7927,8191]),(11913,[8191]),(20965,[16381])],
    [(24958,[]),(15757,[]),(5010,[1663,3967]),(8192,[3967,8191]),(9691,[7933,8191]),(12168,[8191]),(21561,[16381]),(25806,[]),(16094,[]),(10679,[]),(6346,[]),(4400,[3967]),(5398,[]),(216,[127])],
    [(512,[]),(295,[]),(114,[61]),(128,[127]),(173,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,53,79,83,2387,5035,5451,30046}:Finset ℕ)) (lo:=(2546873/2000000:ℚ)) (hi:=(2546877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate48 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 169 (169/128:ℚ) ({5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(23,[7]),(50,[31]),(91,[61]),(111,[103]),(128,[127]),(138,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,11}:Finset ℕ)) (lo:=(2640623/2000000:ℚ)) (hi:=(2640627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate49 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 177 (177/128:ℚ) ({3,5,59}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(18,[7,11]),(36,[11,13,23,31]),(76,[13,31,43]),(255,[43,103,127]),(1197,[1117]),(1117,[]),(431,[127]),(763,[]),(508,[]),(128,[43,61,127]),(187,[61,127]),(300,[127,223]),(512,[223,487]),(533,[487])],
    [(598,[]),(512,[]),(360,[]),(285,[223]),(327,[]),(161,[127]),(239,[223]),(268,[]),(173,[]),(106,[]),(65,[23,31,47]),(120,[31,103]),(221,[61,103,127]),(400,[103,127,367])],
    [(542,[127,367,487]),(1442,[367,487,823]),(2048,[487,733,823,1951]),(3062,[733,823]),(5254,[823]),(10375,[8191]),(14256,[]),(4873,[]),(2529,[823,1951]),(3650,[1951]),(4489,[]),(2906,[]),(2437,[1951]),(2785,[])],
    [(2081,[]),(2046,[823,1471]),(2095,[1471]),(2443,[]),(2048,[]),(1747,[1471]),(1982,[1951]),(2048,[]),(664,[487]),(800,[733]),(926,[823]),(1077,[]),(629,[]),(603,[367,487])],
    [(721,[487]),(846,[733]),(956,[]),(688,[]),(463,[]),(301,[127]),(512,[367]),(512,[]),(352,[]),(128,[127]),(159,[]),(128,[47,61,103,127]),(139,[61,103,127]),(193,[103,127])],
    [(251,[127]),(417,[]),(297,[]),(167,[127]),(249,[]),(201,[]),(128,[103,127]),(152,[127]),(222,[191]),(251,[]),(183,[]),(128,[127]),(164,[]),(141,[])],
    [(84,[]),(49,[31]),(87,[61]),(105,[]),(60,[41,47]),(55,[]),(71,[61]),(82,[]),(29,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,19,23,119,1222,1311,1595}:Finset ℕ)) (lo:=(2765623/2000000:ℚ)) (hi:=(2765627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<7 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate50 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 179 (179/128:ℚ) ({5,179}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(9,[3,7]),(128,[23,31,47,127]),(1097,[367]),(2048,[733]),(6039,[]),(512,[127,191,383]),(1210,[191,383,743,761,991]),(3210,[991]),(5391,[]),(1997,[991,1531]),(2048,[1531]),(2322,[]),(2048,[]),(1139,[])],
    [(1132,[991]),(1398,[]),(1427,[]),(650,[]),(512,[]),(193,[127]),(466,[]),(177,[]),(32,[13,31]),(39,[31]),(84,[61]),(108,[103]),(128,[127]),(143,[])],
    [(42,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,29,55,91,102,667}:Finset ℕ)) (lo:=(2796873/2000000:ℚ)) (hi:=(2796877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate51 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 189 (189/128:ℚ) ({3,5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(28,[11,13,17,23]),(32,[13,17,23,31]),(40,[17,23,31]),(41,[31]),(69,[43,61,67]),(87,[61,67]),(105,[67,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(120,[]),(103,[103]),(117,[])],
    [(81,[67]),(95,[]),(80,[]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(58,[43,47]),(67,[47,61]),(78,[61]),(89,[]),(75,[71]),(71,[])],
    [(66,[61]),(74,[]),(32,[31]),(43,[43]),(48,[]),(34,[31]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[]),(55,[]),(41,[41])],
    [(41,[]),(32,[17,23,31]),(32,[23,31]),(32,[31]),(50,[]),(40,[]),(33,[31]),(46,[]),(39,[]),(26,[23]),(32,[31]),(35,[]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(2953123/2000000:ℚ)) (hi:=(2953127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<5 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate52 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 191 (191/128:ℚ) ({5,191}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(46,[11,23,31]),(204,[43,127]),(2048,[]),(508,[]),(87,[31]),(186,[61,127]),(373,[127,367]),(631,[367,487]),(804,[487,733]),(1012,[733]),(1222,[]),(931,[]),(753,[])],
    [(448,[]),(327,[]),(106,[47,61]),(128,[61,127]),(160,[127]),(269,[]),(174,[]),(128,[127]),(158,[]),(24,[13]),(32,[31]),(44,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,15,23,143,161}:Finset ℕ)) (lo:=(2984373/2000000:ℚ)) (hi:=(2984377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate53 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 193 (193/128:ℚ) ({5,193}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(41,[11,23,31]),(133,[31,43,127]),(2048,[991,1543]),(2111,[1543]),(2735,[]),(2048,[]),(512,[127]),(1637,[1543]),(1988,[]),(270,[]),(71,[31]),(141,[61,127]),(227,[127])],
    [(429,[367]),(502,[487]),(512,[]),(229,[]),(89,[47,61]),(128,[61,127]),(128,[127]),(200,[]),(142,[]),(118,[]),(23,[13]),(32,[31]),(41,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,19,23,26,29,115,133,957}:Finset ℕ)) (lo:=(3015623/2000000:ℚ)) (hi:=(3015627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate54 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 201 (201/128:ℚ) ({3,5,67}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(12,[7,11]),(28,[11,13,23]),(32,[13,31]),(46,[31,43]),(80,[43,61]),(103,[61,103]),(128,[103,127]),(128,[127]),(161,[]),(140,[]),(117,[]),(95,[]),(55,[]),(46,[43])],
    [(53,[]),(32,[23,31]),(34,[31]),(55,[]),(43,[]),(32,[31]),(37,[]),(16,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(3140623/2000000:ℚ)) (hi:=(3140627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate55 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 207 (207/128:ℚ) ({3,5,23}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(16,[7,11]),(32,[11,13,17,31]),(34,[13,31]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[])],
    [(55,[]),(33,[17,31]),(32,[31]),(50,[]),(46,[]),(32,[31]),(35,[]),(35,[]),(21,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(3234373/2000000:ℚ)) (hi:=(3234377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate56 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 213 (213/128:ℚ) ({3,5,71}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[7]),(22,[11,13]),(32,[13,31]),(32,[31]),(51,[43]),(59,[]),(35,[]),(30,[23]),(32,[31]),(40,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3328123/2000000:ℚ)) (hi:=(3328127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate57 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 217 (217/128:ℚ) ({5,7,31}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[3]),(32,[11,13,23]),(47,[13,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(57,[]),(43,[23]),(61,[61]),(72,[]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(3390623/2000000:ℚ)) (hi:=(3390627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate58 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 219 (219/128:ℚ) ({3,5,73}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(10,[7]),(20,[11,13]),(28,[13]),(32,[31]),(43,[43]),(49,[]),(26,[23]),(32,[31]),(35,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3421873/2000000:ℚ)) (hi:=(3421877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate59 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 231 (231/128:ℚ) ({3,5,7,11}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(13,[13]),(15,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(3609373/2000000:ℚ)) (hi:=(3609377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate60 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 237 (237/128:ℚ) ({3,5,79}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[11,13]),(21,[13]),(27,[]),(20,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,5}:Finset ℕ)) (lo:=(3703123/2000000:ℚ)) (hi:=(3703127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate61 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 243 (243/128:ℚ) ({3,5}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(19,[7,11,17]),(30,[11,13,17,23]),(32,[13,17,23,31]),(38,[17,23,31]),(38,[23,31]),(45,[31,43]),(63,[43,47,61]),(72,[47,61,67]),(82,[61,67]),(92,[67]),(104,[103]),(113,[]),(91,[]),(79,[67])],
    [(88,[]),(79,[]),(71,[61,67]),(78,[67]),(87,[]),(78,[]),(69,[67]),(75,[]),(51,[47]),(56,[]),(52,[43,47]),(57,[47]),(64,[61]),(70,[67])],
    [(76,[]),(57,[]),(43,[31,43]),(57,[43,47,53]),(63,[47,53,61]),(69,[61]),(75,[71]),(71,[]),(53,[]),(67,[]),(62,[61]),(67,[]),(53,[]),(47,[47])],
    [(51,[]),(49,[43,47]),(53,[47,53]),(57,[53]),(53,[]),(53,[]),(52,[]),(32,[23,31]),(34,[31]),(46,[41,43]),(42,[]),(50,[47]),(55,[]),(39,[])],
    [(34,[31]),(44,[41,43]),(41,[]),(47,[47]),(51,[]),(39,[]),(32,[17,23,31]),(32,[23,31]),(33,[31]),(44,[]),(38,[]),(33,[31]),(42,[]),(38,[])],
    [(29,[23]),(32,[31]),(35,[]),(32,[31]),(35,[]),(22,[17]),(21,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7}:Finset ℕ)) (lo:=(3796873/2000000:ℚ)) (hi:=(3796877/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<6 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate62 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 249 (249/128:ℚ) ({3,5,83}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(14,[11,13]),(18,[13]),(23,[]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3}:Finset ℕ)) (lo:=(3890623/2000000:ℚ)) (hi:=(3890627/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate63 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 253 (253/128:ℚ) ({5,11,23}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3,7]),(21,[7]),(34,[13,31]),(50,[31,43,47]),(77,[43,47,61]),(93,[47,61]),(116,[61,103]),(128,[103,127]),(128,[127]),(170,[]),(150,[]),(128,[127]),(139,[]),(110,[103])],
    [(123,[]),(92,[61]),(108,[103]),(120,[]),(88,[]),(58,[47]),(68,[]),(57,[]),(49,[41,43,47]),(45,[43]),(51,[]),(56,[47]),(63,[61]),(70,[])],
    [(55,[]),(14,[13]),(17,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,33}:Finset ℕ)) (lo:=(3953123/2000000:ℚ)) (hi:=(3953127/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate64 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 255 (255/128:ℚ) ({3,5,17}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(11,[7,11]),(18,[11,13]),(22,[13,19]),(28,[19]),(32,[31]),(35,[]),(26,[]),(21,[19]),(25,[23]),(28,[]),(12,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,5}:Finset ℕ)) (lo:=(3984373/2000000:ℚ)) (hi:=(3984377/2000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate65 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 257 (257/256:ℚ) ({5,257}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(823,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,7}:Finset ℕ)) (lo:=(4015621/4000000:ℚ)) (hi:=(4015629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate66 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 259 (259/256:ℚ) ({5,7,37}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(512,[127,223]),(2048,[1777]),(2048,[]),(701,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,23,55,69}:Finset ℕ)) (lo:=(4046871/4000000:ℚ)) (hi:=(4046879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate67 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 263 (263/256:ℚ) ({5,263}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(128,[127]),(302,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(4109371/4000000:ℚ)) (hi:=(4109379/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate68 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 269 (269/256:ℚ) ({5,269}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(78,[31]),(336,[61,127]),(3456,[1951]),(6201,[]),(708,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,14,15,23,47,253,611}:Finset ℕ)) (lo:=(4203121/4000000:ℚ)) (hi:=(4203129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate69 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 271 (271/256:ℚ) ({5,271}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(61,[31]),(208,[61,127]),(536,[127,487]),(8192,[1951,8191]),(12396,[8191]),(22102,[15607,16381]),(26855,[16381]),(32768,[]),(26585,[]),(9150,[]),(739,[541]),(1122,[]),(512,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,13,17,23,37,221,222,7567,9955}:Finset ℕ)) (lo:=(4234371/4000000:ℚ)) (hi:=(4234379/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate70 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 277 (277/256:ℚ) ({5,277}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(37,[31]),(128,[61,127]),(161,[127]),(351,[]),(180,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3,11}:Finset ℕ)) (lo:=(4328121/4000000:ℚ)) (hi:=(4328129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate71 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 281 (281/256:ℚ) ({5,281}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(107,[61]),(128,[127]),(191,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,11}:Finset ℕ)) (lo:=(4390621/4000000:ℚ)) (hi:=(4390629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate72 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 283 (283/256:ℚ) ({5,283}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[31]),(90,[61]),(128,[127]),(156,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,3,11}:Finset ℕ)) (lo:=(4421871/4000000:ℚ)) (hi:=(4421879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate73 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 289 (289/256:ℚ) ({5,17}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(42,[31]),(92,[61,67]),(122,[67]),(128,[127]),(179,[]),(118,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,7,11}:Finset ℕ)) (lo:=(4515621/4000000:ℚ)) (hi:=(4515629/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate74 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 291 (291/256:ℚ) ({3,5,97}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(39,[11,23,31]),(128,[31,43,127]),(758,[127,193]),(6807,[991,3967]),(18118,[7927,8191]),(25364,[8191]),(38167,[16381]),(49761,[49663]),(55302,[]),(31301,[16381]),(32768,[]),(8192,[7933,8191]),(8192,[8191]),(10527,[])],
    [(9294,[]),(2048,[991,1543]),(2112,[1543]),(2735,[]),(2048,[]),(327,[127,193]),(680,[193]),(1637,[1543]),(1988,[]),(512,[]),(219,[193]),(270,[]),(65,[31]),(128,[61,127])],
    [(190,[127]),(336,[193]),(429,[367]),(502,[487]),(512,[]),(200,[193]),(229,[]),(83,[47,61]),(117,[61]),(128,[127]),(177,[]),(107,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,17,23,43,71,3182,30459,253897,446165}:Finset ℕ)) (lo:=(4546871/4000000:ℚ)) (hi:=(4546879/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<3 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate75 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 293 (293/256:ℚ) ({5,293}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[7,31]),(3645,[1171,3583]),(8192,[2341,3583,8191]),(32768,[8191]),(131072,[131071]),(167858,[]),(16698,[8191]),(32768,[16381,28663]),(47963,[28663]),(66512,[]),(39669,[]),(15132,[]),(4888,[]),(51,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,13,17,23,26,61,181,1309,12489,13115}:Finset ℕ)) (lo:=(1144531249999/1000000000000:ℚ)) (hi:=(1144531250001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate76 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 301 (301/256:ℚ) ({5,7,43}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(63,[31]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(57,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(4703121/4000000:ℚ)) (hi:=(4703129/4000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate77 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 13 (13/8:ℚ) ({5,7,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(32,[11,23,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127])],
    [(128,[127]),(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(32,[31]),(61,[61]),(72,[]),(43,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1624999999999/1000000000000:ℚ)) (hi:=(1625000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate78 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 13 (65/64:ℚ) ({5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(208,[103,127]),(512,[]),(646,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({3,5,7,11}:Finset ℕ)) (lo:=(1015624999999/1000000000000:ℚ)) (hi:=(1015625000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate79 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 7 (35/32:ℚ) ({5,7}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[13,31]),(208,[103,127]),(512,[]),(646,[]),(118,[61]),(128,[127]),(216,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({3,5,7,11}:Finset ℕ)) (lo:=(1093749999999/1000000000000:ℚ)) (hi:=(1093750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate80 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 13 (13/8:ℚ) ({3,5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(16,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1624999999999/1000000000000:ℚ)) (hi:=(1625000000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate81 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 5 (25/16:ℚ) ({3,5,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[7]),(19,[19]),(25,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1562499999999/1000000000000:ℚ)) (hi:=(1562500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate82 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 29 (29/16:ℚ) ({5,7,29}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(8,[3]),(20,[11]),(32,[31]),(37,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1,2,3}:Finset ℕ)) (lo:=(1812499999999/1000000000000:ℚ)) (hi:=(1812500000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate83 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 39 (39/32:ℚ) ({3,5,7,13}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(32,[11,23,31]),(46,[31,43]),(109,[43,61,103]),(128,[61,103,127]),(177,[103,127]),(248,[127]),(487,[487]),(512,[]),(307,[]),(149,[127]),(245,[]),(189,[]),(128,[103,127]),(128,[127])],
    [(203,[]),(163,[]),(128,[127]),(144,[]),(63,[]),(32,[31]),(61,[61]),(72,[]),(43,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({2,3,5,7,11,21}:Finset ℕ)) (lo:=(1218749999999/1000000000000:ℚ)) (hi:=(1218750000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<2 at lim
    interval_cases i <;> decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem isolate84 : (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) 41 (41/32:ℚ) ({5,7,41}:Finset ℕ) := by
  intro Q C j pr flat off near
  obtain ⟨lower,upper⟩:=abs_le.mp near
  let rows : List (List (ℕ×List ℕ)) := [[(14,[])]]
  apply OMA.MultiPrimePrefix.gcd_blocks (Wits:=({1}:Finset ℕ)) (lo:=(1281249999999/1000000000000:ℚ)) (hi:=(1281250000001/1000000000000:ℚ))
    (by decide) pr flat off (by linarith) (by linarith) (init (fun q h=>⟨(pr q h).1,(pr q h).2.1⟩)) rows
  · decide +kernel
  · intro i lim
    change i<1 at lim
    interval_cases i
    decide +kernel

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule21x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 21 7 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=21) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule25x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 25 7 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=25) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule35x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 35 8 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=35) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule39x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 39 8 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=39) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule45x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 45 8 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=45) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule45x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 45 8 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=45) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule45x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 45 8 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=45) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule49x7 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 49 8 7 := by
  intro L R C D i j ord left right wl wr
  rw [show ((7:ℕ):ℚ)/((2^Nat.log 2 7:ℕ):ℚ)=(7/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=49) isolate2 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule51x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 51 8 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=51) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule51x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 51 8 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=51) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule63x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 63 9 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=63) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule65x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 65 9 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=65) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule75x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 75 9 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=75) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule77x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 77 9 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=77) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule81x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 81 9 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=81) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule81x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 81 9 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=81) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule85x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 85 9 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=85) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule85x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 85 9 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=85) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule87x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 87 9 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=87) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule91x7 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 91 9 7 := by
  intro L R C D i j ord left right wl wr
  rw [show ((7:ℕ):ℚ)/((2^Nat.log 2 7:ℕ):ℚ)=(7/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=91) isolate2 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule91x13 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 91 9 13 := by
  intro L R C D i j ord left right wl wr
  rw [show ((13:ℕ):ℚ)/((2^Nat.log 2 13:ℕ):ℚ)=(13/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=91) isolate77 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule93x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 93 9 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=93) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule95x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 95 9 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=95) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule95x19 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 95 9 19 := by
  intro L R C D i j ord left right wl wr
  rw [show ((19:ℕ):ℚ)/((2^Nat.log 2 19:ℕ):ℚ)=(19/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=95) isolate7 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule99x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 99 9 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=99) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule99x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 99 9 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=99) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule99x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 99 9 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=99) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule99x33 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 99 9 33 := by
  intro L R C D i j ord left right wl wr
  rw [show ((33:ℕ):ℚ)/((2^Nat.log 2 33:ℕ):ℚ)=(33/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=99) isolate12 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule117x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 117 10 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=117) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule119x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 119 10 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=119) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule133x19 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 133 10 19 := by
  intro L R C D i j ord left right wl wr
  rw [show ((19:ℕ):ℚ)/((2^Nat.log 2 19:ℕ):ℚ)=(19/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=133) isolate7 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule135x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 135 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=135) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule135x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 135 10 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=135) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule143x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 143 10 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=143) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule145x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 145 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=145) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule147x21 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 147 10 21 := by
  intro L R C D i j ord left right wl wr
  rw [show ((21:ℕ):ℚ)/((2^Nat.log 2 21:ℕ):ℚ)=(21/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=147) isolate8 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule153x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 153 10 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=153) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule153x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 153 10 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=153) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule155x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 155 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=155) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule159x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 159 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=159) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule161x23 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 161 10 23 := by
  intro L R C D i j ord left right wl wr
  rw [show ((23:ℕ):ℚ)/((2^Nat.log 2 23:ℕ):ℚ)=(23/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=161) isolate9 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule165x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 165 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=165) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule165x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 165 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=165) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule165x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 165 10 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=165) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule165x33 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 165 10 33 := by
  intro L R C D i j ord left right wl wr
  rw [show ((33:ℕ):ℚ)/((2^Nat.log 2 33:ℕ):ℚ)=(33/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=165) isolate12 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule169x13 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 169 10 13 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 13+1)*(169/13):ℕ):ℚ)/((2^10:ℕ):ℚ)=(65/64:ℚ) by decide +kernel] at wr
  exact from_side (d:=169) isolate78 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule171x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 171 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=171) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule171x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 171 10 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=171) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule171x19 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 171 10 19 := by
  intro L R C D i j ord left right wl wr
  rw [show ((19:ℕ):ℚ)/((2^Nat.log 2 19:ℕ):ℚ)=(19/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=171) isolate7 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule175x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 175 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=175) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule175x25 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 175 10 25 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 25+1)*(175/25):ℕ):ℚ)/((2^10:ℕ):ℚ)=(35/32:ℚ) by decide +kernel] at wr
  exact from_side (d:=175) isolate79 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule175x35 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 175 10 35 := by
  intro L R C D i j ord left right wl wr
  rw [show ((35:ℕ):ℚ)/((2^Nat.log 2 35:ℕ):ℚ)=(35/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=175) isolate13 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule177x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 177 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=177) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule183x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 183 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=183) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule185x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 185 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=185) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule185x37 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 185 10 37 := by
  intro L R C D i j ord left right wl wr
  rw [show ((37:ℕ):ℚ)/((2^Nat.log 2 37:ℕ):ℚ)=(37/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=185) isolate14 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule187x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 187 10 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=187) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule187x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 187 10 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=187) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule189x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 189 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=189) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule189x7 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 189 10 7 := by
  intro L R C D i j ord left right wl wr
  rw [show ((7:ℕ):ℚ)/((2^Nat.log 2 7:ℕ):ℚ)=(7/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=189) isolate2 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule189x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 189 10 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=189) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule189x21 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 189 10 21 := by
  intro L R C D i j ord left right wl wr
  rw [show ((21:ℕ):ℚ)/((2^Nat.log 2 21:ℕ):ℚ)=(21/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=189) isolate8 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule189x27 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 189 10 27 := by
  intro L R C D i j ord left right wl wr
  rw [show ((27:ℕ):ℚ)/((2^Nat.log 2 27:ℕ):ℚ)=(27/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=189) isolate10 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x13 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 13 := by
  intro L R C D i j ord left right wl wr
  rw [show ((13:ℕ):ℚ)/((2^Nat.log 2 13:ℕ):ℚ)=(13/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) isolate80 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x15 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 15 := by
  intro L R C D i j ord left right wl wr
  rw [show ((15:ℕ):ℚ)/((2^Nat.log 2 15:ℕ):ℚ)=(15/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) isolate5 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule195x39 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 39 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5*2^(Nat.log 2 39+1)*(195/39):ℕ):ℚ)/((2^10:ℕ):ℚ)=(25/16:ℚ) by decide +kernel] at wr
  exact from_side (d:=195) isolate81 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_right L h)) right wr

theorem rule195x65 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 195 10 65 := by
  intro L R C D i j ord left right wl wr
  rw [show ((65:ℕ):ℚ)/((2^Nat.log 2 65:ℕ):ℚ)=(65/64:ℚ) by decide +kernel] at wl
  exact from_side (d:=195) isolate21 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule201x3 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 201 10 3 := by
  intro L R C D i j ord left right wl wr
  rw [show ((3:ℕ):ℚ)/((2^Nat.log 2 3:ℕ):ℚ)=(3/2:ℚ) by decide +kernel] at wl
  exact from_side (d:=201) isolate0 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule201x67 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 201 10 67 := by
  intro L R C D i j ord left right wl wr
  rw [show ((67:ℕ):ℚ)/((2^Nat.log 2 67:ℕ):ℚ)=(67/64:ℚ) by decide +kernel] at wl
  exact from_side (d:=201) isolate22 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule203x7 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 203 10 7 := by
  intro L R C D i j ord left right wl wr
  rw [show ((7:ℕ):ℚ)/((2^Nat.log 2 7:ℕ):ℚ)=(7/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=203) isolate2 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule203x29 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 203 10 29 := by
  intro L R C D i j ord left right wl wr
  rw [show ((29:ℕ):ℚ)/((2^Nat.log 2 29:ℕ):ℚ)=(29/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=203) isolate82 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule221x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 221 11 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=221) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule231x33 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 231 11 33 := by
  intro L R C D i j ord left right wl wr
  rw [show ((33:ℕ):ℚ)/((2^Nat.log 2 33:ℕ):ℚ)=(33/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=231) isolate12 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule243x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 243 11 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=243) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule245x35 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 245 11 35 := by
  intro L R C D i j ord left right wl wr
  rw [show ((35:ℕ):ℚ)/((2^Nat.log 2 35:ℕ):ℚ)=(35/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=245) isolate13 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule247x19 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 247 11 19 := by
  intro L R C D i j ord left right wl wr
  rw [show ((19:ℕ):ℚ)/((2^Nat.log 2 19:ℕ):ℚ)=(19/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=247) isolate7 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule255x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 255 11 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=255) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule259x37 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 259 11 37 := by
  intro L R C D i j ord left right wl wr
  rw [show ((37:ℕ):ℚ)/((2^Nat.log 2 37:ℕ):ℚ)=(37/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=259) isolate14 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule261x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 261 11 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=261) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule265x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 265 11 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=265) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule273x21 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 273 11 21 := by
  intro L R C D i j ord left right wl wr
  rw [show ((21:ℕ):ℚ)/((2^Nat.log 2 21:ℕ):ℚ)=(21/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=273) isolate8 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule273x39 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 273 11 39 := by
  intro L R C D i j ord left right wl wr
  rw [show ((39:ℕ):ℚ)/((2^Nat.log 2 39:ℕ):ℚ)=(39/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=273) isolate83 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule275x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 275 11 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=275) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule279x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 279 11 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=279) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule285x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 285 11 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=285) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule285x19 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 285 11 19 := by
  intro L R C D i j ord left right wl wr
  rw [show ((19:ℕ):ℚ)/((2^Nat.log 2 19:ℕ):ℚ)=(19/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=285) isolate7 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule287x41 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 287 11 41 := by
  intro L R C D i j ord left right wl wr
  rw [show ((41:ℕ):ℚ)/((2^Nat.log 2 41:ℕ):ℚ)=(41/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=287) isolate84 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule289x17 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 289 11 17 := by
  intro L R C D i j ord left right wl wr
  rw [show ((17:ℕ):ℚ)/((2^Nat.log 2 17:ℕ):ℚ)=(17/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=289) isolate6 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset
theorem rule295x5 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 295 11 5 := by
  intro L R C D i j ord left right wl wr
  rw [show ((5:ℕ):ℚ)/((2^Nat.log 2 5:ℕ):ℚ)=(5/4:ℚ) by decide +kernel] at wl
  exact from_side (d:=295) isolate1 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule297x9 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 297 11 9 := by
  intro L R C D i j ord left right wl wr
  rw [show ((9:ℕ):ℚ)/((2^Nat.log 2 9:ℕ):ℚ)=(9/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=297) isolate3 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule297x11 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 297 11 11 := by
  intro L R C D i j ord left right wl wr
  rw [show ((11:ℕ):ℚ)/((2^Nat.log 2 11:ℕ):ℚ)=(11/8:ℚ) by decide +kernel] at wl
  exact from_side (d:=297) isolate4 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule297x33 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 297 11 33 := by
  intro L R C D i j ord left right wl wr
  rw [show ((33:ℕ):ℚ)/((2^Nat.log 2 33:ℕ):ℚ)=(33/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=297) isolate12 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule299x23 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 299 11 23 := by
  intro L R C D i j ord left right wl wr
  rw [show ((23:ℕ):ℚ)/((2^Nat.log 2 23:ℕ):ℚ)=(23/16:ℚ) by decide +kernel] at wl
  exact from_side (d:=299) isolate9 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

theorem rule301x43 : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) 301 11 43 := by
  intro L R C D i j ord left right wl wr
  rw [show ((43:ℕ):ℚ)/((2^Nat.log 2 43:ℕ):ℚ)=(43/32:ℚ) by decide +kernel] at wl
  exact from_side (d:=301) isolate15 (by decide) (by decide +kernel) (fun q h=>ord q (mem_union_left R h)) left wl

end OMA.ResidualAtlas
namespace OMA.ResidualAtlas
open Finset


theorem first_charge {e m l i : ℕ} {Q : Finset ℕ} (idx : m=2*l+1) (big : 50≤l)
    (one : 0<e) (ix : m=i+Nat.log 2 e) (ord : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣e)
    (flat : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈Q,(q+1))=2^i*e*(∏q∈Q,q)) :
    e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ) := by
  intro mem
  have close:=OMA.ResidualGaussian.left_window idx big one ix (fun q h=>(ord q h).1) flat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply from_side (d:=3) isolate0 dvd_rfl (by decide +kernel) ord flat
    have ee : ((3:ℕ):ℚ)/((2^(Nat.log 2 3):ℕ):ℚ)=(3/2:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=5) isolate1 dvd_rfl (by decide +kernel) ord flat
    have ee : ((5:ℕ):ℚ)/((2^(Nat.log 2 5):ℕ):ℚ)=(5/4:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=7) isolate2 dvd_rfl (by decide +kernel) ord flat
    have ee : ((7:ℕ):ℚ)/((2^(Nat.log 2 7):ℕ):ℚ)=(7/4:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=9) isolate3 dvd_rfl (by decide +kernel) ord flat
    have ee : ((9:ℕ):ℚ)/((2^(Nat.log 2 9):ℕ):ℚ)=(9/8:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=11) isolate4 dvd_rfl (by decide +kernel) ord flat
    have ee : ((11:ℕ):ℚ)/((2^(Nat.log 2 11):ℕ):ℚ)=(11/8:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=15) isolate5 dvd_rfl (by decide +kernel) ord flat
    have ee : ((15:ℕ):ℚ)/((2^(Nat.log 2 15):ℕ):ℚ)=(15/8:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=17) isolate6 dvd_rfl (by decide +kernel) ord flat
    have ee : ((17:ℕ):ℚ)/((2^(Nat.log 2 17):ℕ):ℚ)=(17/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=19) isolate7 dvd_rfl (by decide +kernel) ord flat
    have ee : ((19:ℕ):ℚ)/((2^(Nat.log 2 19):ℕ):ℚ)=(19/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=21) isolate8 dvd_rfl (by decide +kernel) ord flat
    have ee : ((21:ℕ):ℚ)/((2^(Nat.log 2 21):ℕ):ℚ)=(21/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=23) isolate9 dvd_rfl (by decide +kernel) ord flat
    have ee : ((23:ℕ):ℚ)/((2^(Nat.log 2 23):ℕ):ℚ)=(23/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=27) isolate10 dvd_rfl (by decide +kernel) ord flat
    have ee : ((27:ℕ):ℚ)/((2^(Nat.log 2 27):ℕ):ℚ)=(27/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=31) isolate11 dvd_rfl (by decide +kernel) ord flat
    have ee : ((31:ℕ):ℚ)/((2^(Nat.log 2 31):ℕ):ℚ)=(31/16:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=33) isolate12 dvd_rfl (by decide +kernel) ord flat
    have ee : ((33:ℕ):ℚ)/((2^(Nat.log 2 33):ℕ):ℚ)=(33/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=35) isolate13 dvd_rfl (by decide +kernel) ord flat
    have ee : ((35:ℕ):ℚ)/((2^(Nat.log 2 35):ℕ):ℚ)=(35/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=37) isolate14 dvd_rfl (by decide +kernel) ord flat
    have ee : ((37:ℕ):ℚ)/((2^(Nat.log 2 37):ℕ):ℚ)=(37/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=43) isolate15 dvd_rfl (by decide +kernel) ord flat
    have ee : ((43:ℕ):ℚ)/((2^(Nat.log 2 43):ℕ):ℚ)=(43/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=47) isolate16 dvd_rfl (by decide +kernel) ord flat
    have ee : ((47:ℕ):ℚ)/((2^(Nat.log 2 47):ℕ):ℚ)=(47/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=51) isolate17 dvd_rfl (by decide +kernel) ord flat
    have ee : ((51:ℕ):ℚ)/((2^(Nat.log 2 51):ℕ):ℚ)=(51/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=57) isolate18 dvd_rfl (by decide +kernel) ord flat
    have ee : ((57:ℕ):ℚ)/((2^(Nat.log 2 57):ℕ):ℚ)=(57/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=59) isolate19 dvd_rfl (by decide +kernel) ord flat
    have ee : ((59:ℕ):ℚ)/((2^(Nat.log 2 59):ℕ):ℚ)=(59/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=63) isolate20 dvd_rfl (by decide +kernel) ord flat
    have ee : ((63:ℕ):ℚ)/((2^(Nat.log 2 63):ℕ):ℚ)=(63/32:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=65) isolate21 dvd_rfl (by decide +kernel) ord flat
    have ee : ((65:ℕ):ℚ)/((2^(Nat.log 2 65):ℕ):ℚ)=(65/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=67) isolate22 dvd_rfl (by decide +kernel) ord flat
    have ee : ((67:ℕ):ℚ)/((2^(Nat.log 2 67):ℕ):ℚ)=(67/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=69) isolate23 dvd_rfl (by decide +kernel) ord flat
    have ee : ((69:ℕ):ℚ)/((2^(Nat.log 2 69):ℕ):ℚ)=(69/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=71) isolate24 dvd_rfl (by decide +kernel) ord flat
    have ee : ((71:ℕ):ℚ)/((2^(Nat.log 2 71):ℕ):ℚ)=(71/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=73) isolate25 dvd_rfl (by decide +kernel) ord flat
    have ee : ((73:ℕ):ℚ)/((2^(Nat.log 2 73):ℕ):ℚ)=(73/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=77) isolate26 dvd_rfl (by decide +kernel) ord flat
    have ee : ((77:ℕ):ℚ)/((2^(Nat.log 2 77):ℕ):ℚ)=(77/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=79) isolate27 dvd_rfl (by decide +kernel) ord flat
    have ee : ((79:ℕ):ℚ)/((2^(Nat.log 2 79):ℕ):ℚ)=(79/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=93) isolate28 dvd_rfl (by decide +kernel) ord flat
    have ee : ((93:ℕ):ℚ)/((2^(Nat.log 2 93):ℕ):ℚ)=(93/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=97) isolate29 dvd_rfl (by decide +kernel) ord flat
    have ee : ((97:ℕ):ℚ)/((2^(Nat.log 2 97):ℕ):ℚ)=(97/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=99) isolate30 dvd_rfl (by decide +kernel) ord flat
    have ee : ((99:ℕ):ℚ)/((2^(Nat.log 2 99):ℕ):ℚ)=(99/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=105) isolate31 dvd_rfl (by decide +kernel) ord flat
    have ee : ((105:ℕ):ℚ)/((2^(Nat.log 2 105):ℕ):ℚ)=(105/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=111) isolate32 dvd_rfl (by decide +kernel) ord flat
    have ee : ((111:ℕ):ℚ)/((2^(Nat.log 2 111):ℕ):ℚ)=(111/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=117) isolate33 dvd_rfl (by decide +kernel) ord flat
    have ee : ((117:ℕ):ℚ)/((2^(Nat.log 2 117):ℕ):ℚ)=(117/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=119) isolate34 dvd_rfl (by decide +kernel) ord flat
    have ee : ((119:ℕ):ℚ)/((2^(Nat.log 2 119):ℕ):ℚ)=(119/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=123) isolate35 dvd_rfl (by decide +kernel) ord flat
    have ee : ((123:ℕ):ℚ)/((2^(Nat.log 2 123):ℕ):ℚ)=(123/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=127) isolate36 dvd_rfl (by decide +kernel) ord flat
    have ee : ((127:ℕ):ℚ)/((2^(Nat.log 2 127):ℕ):ℚ)=(127/64:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=129) isolate37 dvd_rfl (by decide +kernel) ord flat
    have ee : ((129:ℕ):ℚ)/((2^(Nat.log 2 129):ℕ):ℚ)=(129/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=131) isolate38 dvd_rfl (by decide +kernel) ord flat
    have ee : ((131:ℕ):ℚ)/((2^(Nat.log 2 131):ℕ):ℚ)=(131/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=137) isolate39 dvd_rfl (by decide +kernel) ord flat
    have ee : ((137:ℕ):ℚ)/((2^(Nat.log 2 137):ℕ):ℚ)=(137/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=139) isolate40 dvd_rfl (by decide +kernel) ord flat
    have ee : ((139:ℕ):ℚ)/((2^(Nat.log 2 139):ℕ):ℚ)=(139/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=141) isolate41 dvd_rfl (by decide +kernel) ord flat
    have ee : ((141:ℕ):ℚ)/((2^(Nat.log 2 141):ℕ):ℚ)=(141/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=143) isolate42 dvd_rfl (by decide +kernel) ord flat
    have ee : ((143:ℕ):ℚ)/((2^(Nat.log 2 143):ℕ):ℚ)=(143/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=149) isolate43 dvd_rfl (by decide +kernel) ord flat
    have ee : ((149:ℕ):ℚ)/((2^(Nat.log 2 149):ℕ):ℚ)=(149/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=151) isolate44 dvd_rfl (by decide +kernel) ord flat
    have ee : ((151:ℕ):ℚ)/((2^(Nat.log 2 151):ℕ):ℚ)=(151/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=157) isolate45 dvd_rfl (by decide +kernel) ord flat
    have ee : ((157:ℕ):ℚ)/((2^(Nat.log 2 157):ℕ):ℚ)=(157/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=161) isolate46 dvd_rfl (by decide +kernel) ord flat
    have ee : ((161:ℕ):ℚ)/((2^(Nat.log 2 161):ℕ):ℚ)=(161/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=163) isolate47 dvd_rfl (by decide +kernel) ord flat
    have ee : ((163:ℕ):ℚ)/((2^(Nat.log 2 163):ℕ):ℚ)=(163/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=169) isolate48 dvd_rfl (by decide +kernel) ord flat
    have ee : ((169:ℕ):ℚ)/((2^(Nat.log 2 169):ℕ):ℚ)=(169/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=177) isolate49 dvd_rfl (by decide +kernel) ord flat
    have ee : ((177:ℕ):ℚ)/((2^(Nat.log 2 177):ℕ):ℚ)=(177/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=179) isolate50 dvd_rfl (by decide +kernel) ord flat
    have ee : ((179:ℕ):ℚ)/((2^(Nat.log 2 179):ℕ):ℚ)=(179/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=189) isolate51 dvd_rfl (by decide +kernel) ord flat
    have ee : ((189:ℕ):ℚ)/((2^(Nat.log 2 189):ℕ):ℚ)=(189/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=191) isolate52 dvd_rfl (by decide +kernel) ord flat
    have ee : ((191:ℕ):ℚ)/((2^(Nat.log 2 191):ℕ):ℚ)=(191/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=193) isolate53 dvd_rfl (by decide +kernel) ord flat
    have ee : ((193:ℕ):ℚ)/((2^(Nat.log 2 193):ℕ):ℚ)=(193/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=201) isolate54 dvd_rfl (by decide +kernel) ord flat
    have ee : ((201:ℕ):ℚ)/((2^(Nat.log 2 201):ℕ):ℚ)=(201/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=207) isolate55 dvd_rfl (by decide +kernel) ord flat
    have ee : ((207:ℕ):ℚ)/((2^(Nat.log 2 207):ℕ):ℚ)=(207/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=213) isolate56 dvd_rfl (by decide +kernel) ord flat
    have ee : ((213:ℕ):ℚ)/((2^(Nat.log 2 213):ℕ):ℚ)=(213/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=217) isolate57 dvd_rfl (by decide +kernel) ord flat
    have ee : ((217:ℕ):ℚ)/((2^(Nat.log 2 217):ℕ):ℚ)=(217/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=219) isolate58 dvd_rfl (by decide +kernel) ord flat
    have ee : ((219:ℕ):ℚ)/((2^(Nat.log 2 219):ℕ):ℚ)=(219/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=231) isolate59 dvd_rfl (by decide +kernel) ord flat
    have ee : ((231:ℕ):ℚ)/((2^(Nat.log 2 231):ℕ):ℚ)=(231/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=237) isolate60 dvd_rfl (by decide +kernel) ord flat
    have ee : ((237:ℕ):ℚ)/((2^(Nat.log 2 237):ℕ):ℚ)=(237/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=243) isolate61 dvd_rfl (by decide +kernel) ord flat
    have ee : ((243:ℕ):ℚ)/((2^(Nat.log 2 243):ℕ):ℚ)=(243/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=249) isolate62 dvd_rfl (by decide +kernel) ord flat
    have ee : ((249:ℕ):ℚ)/((2^(Nat.log 2 249):ℕ):ℚ)=(249/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=253) isolate63 dvd_rfl (by decide +kernel) ord flat
    have ee : ((253:ℕ):ℚ)/((2^(Nat.log 2 253):ℕ):ℚ)=(253/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=255) isolate64 dvd_rfl (by decide +kernel) ord flat
    have ee : ((255:ℕ):ℚ)/((2^(Nat.log 2 255):ℕ):ℚ)=(255/128:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=257) isolate65 dvd_rfl (by decide +kernel) ord flat
    have ee : ((257:ℕ):ℚ)/((2^(Nat.log 2 257):ℕ):ℚ)=(257/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=259) isolate66 dvd_rfl (by decide +kernel) ord flat
    have ee : ((259:ℕ):ℚ)/((2^(Nat.log 2 259):ℕ):ℚ)=(259/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=263) isolate67 dvd_rfl (by decide +kernel) ord flat
    have ee : ((263:ℕ):ℚ)/((2^(Nat.log 2 263):ℕ):ℚ)=(263/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=269) isolate68 dvd_rfl (by decide +kernel) ord flat
    have ee : ((269:ℕ):ℚ)/((2^(Nat.log 2 269):ℕ):ℚ)=(269/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=271) isolate69 dvd_rfl (by decide +kernel) ord flat
    have ee : ((271:ℕ):ℚ)/((2^(Nat.log 2 271):ℕ):ℚ)=(271/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=277) isolate70 dvd_rfl (by decide +kernel) ord flat
    have ee : ((277:ℕ):ℚ)/((2^(Nat.log 2 277):ℕ):ℚ)=(277/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=281) isolate71 dvd_rfl (by decide +kernel) ord flat
    have ee : ((281:ℕ):ℚ)/((2^(Nat.log 2 281):ℕ):ℚ)=(281/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=283) isolate72 dvd_rfl (by decide +kernel) ord flat
    have ee : ((283:ℕ):ℚ)/((2^(Nat.log 2 283):ℕ):ℚ)=(283/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=289) isolate73 dvd_rfl (by decide +kernel) ord flat
    have ee : ((289:ℕ):ℚ)/((2^(Nat.log 2 289):ℕ):ℚ)=(289/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=291) isolate74 dvd_rfl (by decide +kernel) ord flat
    have ee : ((291:ℕ):ℚ)/((2^(Nat.log 2 291):ℕ):ℚ)=(291/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=293) isolate75 dvd_rfl (by decide +kernel) ord flat
    have ee : ((293:ℕ):ℚ)/((2^(Nat.log 2 293):ℕ):ℚ)=(293/256:ℚ) := by decide +kernel
    rwa [ee] at close
  · apply from_side (d:=301) isolate76 dvd_rfl (by decide +kernel) ord flat
    have ee : ((301:ℕ):ℚ)/((2^(Nat.log 2 301):ℕ):ℚ)=(301/256:ℚ) := by decide +kernel
    rwa [ee] at close


set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem covers : ∀d∈Finset.Icc 1 301,Odd d → ∀e∈d.divisors,1<e → e<d →
    ∀s∈Finset.range 12,5*d<2^s → 2^s<10*d → 2^s*e≤10*d*2^Nat.log 2 e → (d,s,e)∈([(21,7,3),(25,7,5),(35,8,5),(39,8,3),(45,8,3),(45,8,5),(45,8,9),(49,8,7),(51,8,3),(51,8,17),(63,9,9),(65,9,5),(75,9,5),(77,9,11),(81,9,3),(81,9,9),(85,9,5),(85,9,17),(87,9,3),(91,9,7),(91,9,13),(93,9,3),(95,9,5),(95,9,19),(99,9,3),(99,9,9),(99,9,11),(99,9,33),(117,10,9),(119,10,17),(133,10,19),(135,10,5),(135,10,9),(143,10,11),(145,10,5),(147,10,21),(153,10,9),(153,10,17),(155,10,5),(159,10,3),(161,10,23),(165,10,3),(165,10,5),(165,10,11),(165,10,33),(169,10,13),(171,10,3),(171,10,9),(171,10,19),(175,10,5),(175,10,25),(175,10,35),(177,10,3),(183,10,3),(185,10,5),(185,10,37),(187,10,11),(187,10,17),(189,10,3),(189,10,7),(189,10,9),(189,10,21),(189,10,27),(195,10,3),(195,10,5),(195,10,13),(195,10,15),(195,10,39),(195,10,65),(201,10,3),(201,10,67),(203,10,7),(203,10,29),(221,11,17),(231,11,33),(243,11,9),(245,11,35),(247,11,19),(255,11,17),(259,11,37),(261,11,9),(265,11,5),(273,11,21),(273,11,39),(275,11,5),(279,11,9),(285,11,5),(285,11,19),(287,11,41),(289,11,17),(295,11,5),(297,11,9),(297,11,11),(297,11,33),(299,11,23),(301,11,43)] : List (ℕ×ℕ×ℕ)) := by
  decide +kernel

theorem small_forbidden {d s e : ℕ} (small : d≤301) (odd : Odd d)
    (lower : 5*d<2^s) (upper : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (disc : 2^s*e≤10*d*2^Nat.log 2 e) : (fun (d s e : ℕ) => ∀ {L R : Finset ℕ} {C D i j : ℕ}, (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) → C*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) → D*(∏q∈R,(q+1))=2^j*(d/e)*(∏q∈R,q) → |(∏q∈L,(1+1/(q:ℚ)))-(e:ℚ)/(2^(Nat.log 2 e):ℕ)|≤1/1000000000000 → |(∏q∈R,(1+1/(q:ℚ)))-((5*2^(Nat.log 2 e+1)*(d/e):ℕ):ℚ)/(2^s:ℕ)|≤1/1000000000000 → False) d s e := by
  have sl : s<12 := by
    by_contra! h
    have z:=Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have h:=covers d (mem_Icc.mpr ⟨odd.pos,small⟩) odd e (Nat.mem_divisors.mpr ⟨ed,odd.pos.ne'⟩)
    one lt s (mem_range.mpr sl) lower upper disc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact @rule21x3
  · exact @rule25x5
  · exact @rule35x5
  · exact @rule39x3
  · exact @rule45x3
  · exact @rule45x5
  · exact @rule45x9
  · exact @rule49x7
  · exact @rule51x3
  · exact @rule51x17
  · exact @rule63x9
  · exact @rule65x5
  · exact @rule75x5
  · exact @rule77x11
  · exact @rule81x3
  · exact @rule81x9
  · exact @rule85x5
  · exact @rule85x17
  · exact @rule87x3
  · exact @rule91x7
  · exact @rule91x13
  · exact @rule93x3
  · exact @rule95x5
  · exact @rule95x19
  · exact @rule99x3
  · exact @rule99x9
  · exact @rule99x11
  · exact @rule99x33
  · exact @rule117x9
  · exact @rule119x17
  · exact @rule133x19
  · exact @rule135x5
  · exact @rule135x9
  · exact @rule143x11
  · exact @rule145x5
  · exact @rule147x21
  · exact @rule153x9
  · exact @rule153x17
  · exact @rule155x5
  · exact @rule159x3
  · exact @rule161x23
  · exact @rule165x3
  · exact @rule165x5
  · exact @rule165x11
  · exact @rule165x33
  · exact @rule169x13
  · exact @rule171x3
  · exact @rule171x9
  · exact @rule171x19
  · exact @rule175x5
  · exact @rule175x25
  · exact @rule175x35
  · exact @rule177x3
  · exact @rule183x3
  · exact @rule185x5
  · exact @rule185x37
  · exact @rule187x11
  · exact @rule187x17
  · exact @rule189x3
  · exact @rule189x7
  · exact @rule189x9
  · exact @rule189x21
  · exact @rule189x27
  · exact @rule195x3
  · exact @rule195x5
  · exact @rule195x13
  · exact @rule195x15
  · exact @rule195x39
  · exact @rule195x65
  · exact @rule201x3
  · exact @rule201x67
  · exact @rule203x7
  · exact @rule203x29
  · exact @rule221x17
  · exact @rule231x33
  · exact @rule243x9
  · exact @rule245x35
  · exact @rule247x19
  · exact @rule255x17
  · exact @rule259x37
  · exact @rule261x9
  · exact @rule265x5
  · exact @rule273x21
  · exact @rule273x39
  · exact @rule275x5
  · exact @rule279x9
  · exact @rule285x5
  · exact @rule285x19
  · exact @rule287x41
  · exact @rule289x17
  · exact @rule295x5
  · exact @rule297x9
  · exact @rule297x11
  · exact @rule297x33
  · exact @rule299x23
  · exact @rule301x43

end OMA.ResidualAtlas

/- An odd, nontrivial mod-three source cancels a prime charge on a three-free
shifted-prime component. The prime-divisor-in-a-residue-class lemma used below
is due to @vidinsky in the public Erdős 1052 project. -/
namespace OMA.PairedModThree
open Finset

private theorem exists_prime_mod_three_two : ∀ N : ℕ, N % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN1
    have hqd : q ∣ N := Nat.minFac_dvd N
    by_cases hq3 : q % 3 = 2
    · exact ⟨q, hq, hqd, hq3⟩
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h3N : 3 ∣ N := h3q.trans hqd
        omega
      have hq1 : q % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hqd
      have hMlt : M < N := by
        have hq2 := hq.two_le
        have hNpos : 0 < N := by omega
        nlinarith
      have hM3 : M % 3 = 2 := by
        have hmul : (q * M) % 3 = ((q % 3) * (M % 3)) % 3 := Nat.mul_mod q M 3
        rw [← hM, hN, hq1, one_mul] at hmul
        omega
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hrM.trans ⟨q, by rw [hM, mul_comm]⟩, hr3⟩


private theorem supply {C t p q : ℕ} {T : Finset ℕ} (pp : p.Prime)
    (pr : ∀r∈T,r.Prime) (eqn : C*(∏r∈T,(r+1))=2^t*p*(∏r∈T,r))
    (qp : q.Prime) (q2 : q≠2) (dvd : q∣C*(∏r∈T,(r+1))) : q=p ∨ q∈T := by
  rw [eqn] at dvd
  rcases qp.dvd_mul.mp dvd with dp|dt
  · rcases qp.dvd_mul.mp dp with d2|dp
    · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow d2))).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp pp).mp dp)
  · obtain ⟨r,mem,qr⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp dt
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp (pr r mem)).mp qr ▸ mem)

/-- A three-free component with an odd source equal to two modulo three must
absorb its prime charge in the source itself. The remaining balance is pure. -/
theorem cancel_charge {C t p : ℕ} {T : Finset ℕ} (pp : p.Prime) (p3 : p≠3)
    (pr : ∀r∈T,r.Prime) (eqn : C*(∏r∈T,(r+1))=2^t*p*(∏r∈T,r))
    (oc : Odd C) (res : C%3=2) (no : 3∉T) :
    p%3=2 ∧ ∃D,C=p*D ∧ D*(∏r∈T,(r+1))=2^t*(∏r∈T,r) := by
  obtain ⟨q,qp,qc,qm⟩ := exists_prime_mod_three_two C res
  have q2 : q≠2 := by
    intro h
    subst q
    obtain ⟨u,hu⟩ := oc
    omega
  have qp' : q=p := by
    rcases supply pp pr eqn qp q2 (qc.mul_right _) with same|member
    · exact same
    · have three : 3∣q+1 := by omega
      have d := (three.trans (Finset.dvd_prod_of_mem (fun r=>r+1) member)).mul_left C
      exact (no ((supply pp pr eqn (by decide) (by decide) d).resolve_left p3.symm)).elim
  subst q
  obtain ⟨D,hd⟩ := qc
  refine ⟨qm,D,hd,Nat.eq_of_mul_eq_mul_left pp.pos ?_⟩
  calc
    p*(D*∏r∈T,(r+1))=C*(∏r∈T,(r+1)) := by rw [hd]; ac_rfl
    _=2^t*p*(∏r∈T,r) := eqn
    _=p*(2^t*(∏r∈T,r)) := by ac_rfl

/-- Disjoint sources both equal to two modulo three force the common prime
charge into one of them, with the same residue. -/
theorem disjoint_sources {C D i j p : ℕ} {T S : Finset ℕ} (pp : p.Prime) (p3 : p≠3)
    (prT : ∀r∈T,r.Prime) (prS : ∀r∈S,r.Prime) (dis : Disjoint T S)
    (left : C*(∏r∈T,(r+1))=2^i*p*(∏r∈T,r))
    (right : D*(∏r∈S,(r+1))=2^j*p*(∏r∈S,r))
    (oc : Odd C) (od : Odd D) (cm : C%3=2) (dm : D%3=2) :
    p%3=2 ∧ (p∣C ∨ p∣D) := by
  by_cases ht : 3∈T
  · obtain ⟨h,d,e,_⟩ := cancel_charge pp p3 prS right od dm (Finset.disjoint_left.mp dis ht)
    exact ⟨h,Or.inr ⟨d,e⟩⟩
  · obtain ⟨h,d,e,_⟩ := cancel_charge pp p3 prT left oc cm ht
    exact ⟨h,Or.inl ⟨d,e⟩⟩

end OMA.PairedModThree

/- Congruence restrictions on a squared-prime allocation between the two
twisted Gaussian factors, when the odd index is five or seven modulo eight. -/
namespace OMA.GaussianModThree
open Finset Erdos1052.AurifeuilleTower

private theorem pow15 {n r : ℕ} (hr : n%4=r) : (2:ℕ)^n%15=2^r%15 := by
  have a : n=4*(n/4)+r := by omega
  calc
    (2:ℕ)^n%15=2^(4*(n/4)+r)%15 := by rw [←a]
    _=2^r%15 := by
      rw [pow_add,pow_mul]
      have h := ((show (2:ℕ)^4 ≡ 1 [MOD 15] by decide).pow (n/4)).mul_right (2^r)
      simpa [Nat.ModEq] using h

/-- The factor divisible by five is ten modulo fifteen. The other conjugate
is two modulo three. These signs are fixed by the index modulo eight. -/
theorem residues {m l : ℕ} (idx : m=2*l+1) (res : m%8=5 ∨ m%8=7) :
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)%3=2 ∧
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)%3=2 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  change F%3=2 ∧ (G/5)%3=2
  have gs:=other_factor_dvd (n:=1) (k:=m) (show Odd m from ⟨l,idx⟩)
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at gs
  rw [one_mul] at gs
  change 5∣G at gs
  have dev : (F+2^(l+1)=2^m+1 ∧ G=2^m+1+2^(l+1)) ∨
      (G+2^(l+1)=2^m+1 ∧ F=2^m+1+2^(l+1)) := opposite_deviations idx
  rcases res with hm|hm
  · have x:=pow15 (n:=m) (r:=1) (by omega)
    have y:=pow15 (n:=l+1) (r:=3) (by omega)
    norm_num at x y
    rcases dev with ⟨h,k⟩|⟨h,k⟩ <;> omega
  · have x:=pow15 (n:=m) (r:=3) (by omega)
    have y:=pow15 (n:=l+1) (r:=0) (by omega)
    norm_num at x y
    rcases dev with ⟨h,k⟩|⟨h,k⟩ <;> omega

/-- When both Gaussian components have prime charge p other than three,
a five- or seven-mod-eight odd index forces p to divide the binary source
and forces p to be five modulo twelve. -/
theorem square_charge {m l i j p : ℕ} {T S : Finset ℕ} (idx : m=2*l+1) (res : m%8=5 ∨ m%8=7)
    (pp : p.Prime) (p3 : p≠3) (prT : ∀q∈T,q.Prime) (prS : ∀q∈S,q.Prime) (dis : Disjoint T S)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈T,(q+1))=2^i*p*(∏q∈T,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈S,(q+1))=2^j*p*(∏q∈S,q)) :
    p%12=5 ∧ p∣4^m+1 := by
  let F:=(((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)
  let G:=(((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)
  have oddm : Odd m:=⟨l,idx⟩
  have g5:=other_factor_dvd (n:=1) (k:=m) oddm
  change 5∣(((⟨1,1⟩ : GaussianInt)^(1*m)+1).norm.natAbs) at g5
  rw [one_mul] at g5
  change 5∣G at g5
  have product : F*G=4^m+1 := factor_pair oddm
  have fd : F∣4^m+1 := product ▸ dvd_mul_right F G
  have gd : G/5∣4^m+1 := by
    rw [←product]
    exact (Nat.div_dvd_of_dvd g5).trans (dvd_mul_left ..)
  have ev : 2∣(4:ℕ)^m := (by decide : 2∣4).trans (dvd_pow_self _ (by omega))
  have ob : Odd (4^m+1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨fm,gm⟩:=residues idx res
  obtain ⟨res3,hit⟩:=OMA.PairedModThree.disjoint_sources pp p3 prT prS dis left right (ob.of_dvd_nat fd) (ob.of_dvd_nat gd) fm gm
  have dv : p∣4^m+1 := hit.elim (fun h=>h.trans fd) (fun h=>h.trans gd)
  have p2 : p≠2 := by rintro rfl; omega
  have po:=Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have hdiv : p∣(2^m)^2+1 := by
    rwa [←pow_mul,mul_comm m 2,pow_mul]
  let : Fact p.Prime := ⟨pp⟩
  have modr : p%4≠3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=p) (y:=((2^m:ℕ):ZMod p)) (by
    have h:=(ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h ⊢
    linear_combination h)
  exact ⟨by omega,dv⟩

/-- In a large normalized Gaussian balance of odd prime-square charge, the
residue restriction on the index forces one explicit congruence and binary
divisibility. The exceptional prime three is (fun (charge : ℕ) (target : ℚ) (F : Finset ℕ) => ∀ {Q : Finset ℕ} {C j : ℕ}, (∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣charge) → C*(∏q∈Q,(q+1))=2^j*charge*(∏q∈Q,q) → (∀q∈Q,q∉F) → ¬|(∏q∈Q,(1+1/(q:ℚ)))-target|≤1/1000000000000) by dyadic spacing. -/
theorem canonical_square {m l s p : ℕ} {P : Finset ℕ} (idx : m=2*l+1) (lg : 30≤l)
    (pp : p.Prime) (p2 : p≠2) (span : 32*(p^2)^2≤2^l) (sk : s≤2*m+1) (gx : 5*p^2<2^s)
    (ord : ∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣p^2)
    (flat : ((4^m+1)/5)*2^s*(∏q∈P,(q+1))=2^(2*m+1)*p^2*(∏q∈P,q))
    (res : m%8=5 ∨ m%8=7) : p%12=5 ∧ p∣4^m+1 := by
  obtain ⟨T,sub,e,i,ed,one,lt,ix,disc,left,right⟩:=OMA.ResidualGaussian.proper idx lg
    ((pp.odd_of_ne_two p2).pow : Odd (p^2)) span sk gx ord flat
  have ep : e=p := by
    obtain ⟨z,le,ez⟩:=(Nat.dvd_prime_pow pp).mp ed
    interval_cases z
    · simp [ez] at one
    · simpa using ez
    · omega
  subst e
  have div : p^2/p=p := by simp [pow_two,pp.ne_zero]
  rw [div] at right
  have p3 : p≠3 := by
    rintro rfl
    have ds : 2^s*3≤180 := disc.trans (by decide +kernel)
    by_cases h : s≤5
    · have small:=Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    · have large:=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ s by omega)
      omega
  exact square_charge idx res pp p3 (fun q m=>(ord q (sub m)).1)
    (fun q m=>(ord q (sdiff_subset m)).1) (Finset.disjoint_left.mpr (fun _ h k=>(mem_sdiff.mp k).2 h)) left right

end OMA.GaussianModThree

/- Consequences of a fixed charge, before the original binary exponent is chosen. -/
namespace OMA.ResidualGaussian
open Finset

theorem restrictions {m l s d e i : ℕ} {L R : Finset ℕ}
    (idx : m=2*l+1) (big : 50≤l) (span : 32*d^2≤2^l) (od : Odd d)
    (gx : 5*d<2^s) (ux : 2^s<10*d) (ed : e∣d) (one : 1<e) (lt : e<d)
    (ix : m=i+Nat.log 2 e) (disc : 2^s*e≤10*d*2^Nat.log 2 e) (dis : Disjoint L R)
    (ord : ∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d)
    (left : (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q))
    (right : ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q)) :
    301<d ∧ e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ) ∧
      (∀p,p.Prime → 100000≤p → d=p^2 → 3∈L∪R) ∧
      (∀p,p.Prime → d=p^2 → (m%8=5 ∨ m%8=7) → p%12=5 ∧ p∣4^m+1) := by
  have cap : 10*d≤32*d^2 := by nlinarith only [Nat.le_mul_self d]
  have sl : s≤l := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (ux.le.trans (cap.trans span))
  have sk : s+i≤2*m+1 := by omega
  have aboveCut : 301<d := by
    by_contra! sm
    exact OMA.ResidualAtlas.windows idx big sk ed (by omega) gx ix ord left right
      (OMA.ResidualAtlas.small_forbidden sm od gx ux ed one lt disc)
  refine ⟨aboveCut,?_,?_,?_⟩
  · apply OMA.ResidualAtlas.first_charge idx big (by omega) ix _ left
    intro q h
    obtain ⟨qp,n2,n5,nd⟩:=ord q (mem_union_left R h)
    exact ⟨qp,n2,n5,fun dv=>nd (dv.trans ed)⟩
  · intro p pp sz dp
    subst d
    exact prime_square_three pp sz idx big sk gx ed one lt ix disc dis ord left right
  · intro p pp dp res
    subst d
    have p3 : p≠3 := by rintro rfl; omega
    have ep : e=p := by
      obtain ⟨v,v2,ev⟩:=(Nat.dvd_prime_pow pp).mp ed
      interval_cases v <;> simp_all
    subst e
    rw [show p^2/p=p by rw [pow_two,Nat.mul_div_cancel _ pp.pos]] at right
    exact OMA.GaussianModThree.square_charge idx res pp p3 (fun q h=>(ord q (mem_union_left R h)).1)
      (fun q h=>(ord q (mem_union_right L h)).1) dis left right

theorem fixed_cutoffs {c U : ℕ} (oc : Odd c) (cu : c≤U) :
    ∃T : Finset ℕ, (∀q∈T,q.Prime ∧ q≠2 ∧ ¬q∣c ∧ (q∣5*U ∨ ∃r∈T,q<r ∧ q∣r+1)) ∧
    (let N:=U*(∏q∈T,(q+1)); let D:=c*(∏q∈T,q); let s:=(N/N.gcd D).factorization 2
     let d:=(D/N.gcd D)/5; let cut:=max 50 (Nat.clog 2 (32*d^2))
     ∀m l (P : Finset ℕ), m=2*l+1 → (∀q∈P,q.Prime ∧ q≠2 ∧ ¬q∣c) →
       (4^m+1)*U*(∏q∈P,(q+1))=2^(2*m+1)*c*(∏q∈P,q) →
       (d≤301 → 2*m≤198) ∧
       ((∀e,e∣d → 1<e → e<d → 2^s*e≤10*d*2^Nat.log 2 e → e∈([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ)) →
          2*m≤4*cut-2) ∧
       (∀p,p.Prime → 100000≤p → d=p^2 → (3∣c ∨ ¬5∣c ∨ 3∣U) → 2*m≤4*cut-2)) := by
  obtain ⟨T,ct,model⟩:=fixed_model_three oc cu
  refine ⟨T,ct,?_⟩
  intro N D s d cut m l P idx pr flat
  have test (big : 50≤l) (span : 32*d^2≤2^l) :
      301<d ∧ (∃e,e∣d ∧ 1<e ∧ e<d ∧ 2^s*e≤10*d*2^Nat.log 2 e ∧ e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301] : List ℕ)) ∧
      (∀p,p.Prime → 100000≤p → d=p^2 → 5∣c ∧ ¬3∣c ∧ ¬3∣U) := by
    obtain ⟨od,_,gx,ux,_,L,R,e,i,dis,ord,ed,one,lt,ix,disc,left,right⟩:=
      model m l P idx ⟨by omega,span⟩ pr flat
    obtain ⟨aboveCut,nmem,three,_⟩:=restrictions idx big span od gx ux ed one lt ix disc dis
      (fun q h=>(ord q h).2.2) left right
    exact ⟨aboveCut,⟨e,ed,one,lt,disc,nmem⟩,fun p pp sz eq=>(ord 3 (three p pp sz eq)).1 rfl⟩
  have late (h : 4*cut-2<2*m) : 50≤l ∧ 32*d^2≤2^l := by
    have lim : cut≤l := by omega
    refine ⟨(le_max_left ..).trans lim,(Nat.le_pow_clog (by decide : 1<2) _).trans ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    exact (le_max_right ..).trans lim
  refine ⟨?_,?_,?_⟩
  · intro sm
    by_contra! high
    have big : 50≤l := by omega
    have span : 32*d^2≤2^l := calc
      32*d^2 ≤ 32*301^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm 2)
      _ ≤ 2^50 := by decide
      _ ≤ 2^l := Nat.pow_le_pow_right (by decide) big
    exact (not_lt_of_ge sm) (test big span).1
  · intro empty
    by_contra! high
    obtain ⟨big,span⟩:=late high
    obtain ⟨e,ed,one,lt,ineq,no⟩:=(test big span).2.1
    exact no (empty e ed one lt ineq)
  · intro p pp sz eq special
    by_contra! high
    obtain ⟨big,span⟩:=late high
    obtain ⟨five,n3,nU⟩:=(test big span).2.2 p pp sz eq
    exact special.elim n3 (fun h=>h.elim (fun n=>n five) nU)

end OMA.ResidualGaussian

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R2
open Finset
-- The odd core factorization below is from Denyven’s reduction in PR 45259.
/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      a % 4 ≠ 2 → 5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

def H2 : Prop :=
  ∀ d s : ℕ, ∃ A : ℕ, ∀ m i e : ℕ, ∀ L R : Finset ℕ,
    Odd d → Odd m → 5*d<2^s → 2^s<10*d → m.primeFactorsList.length≤(5*d).primeFactorsList.length+1 →
    301<d → e∉([3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 27, 31, 33, 35, 37, 43, 47, 51, 57, 59, 63, 65, 67, 69, 71, 73, 77, 79, 93, 97, 99, 105, 111, 117, 119, 123, 127, 129, 131, 137, 139, 141, 143, 149, 151, 157, 161, 163, 169, 177, 179, 189, 191, 193, 201, 207, 213, 217, 219, 231, 237, 243, 249, 253, 255, 257, 259, 263, 269, 271, 277, 281, 283, 289, 291, 293, 301]:List ℕ) → (∀p:ℕ, p.Prime → 100000≤p → d=p^2 → 3∈L∪R) →
    (∀p:ℕ,p.Prime → d=p^2 → (m%8=5 ∨ m%8=7) → p%12=5 ∧ p∣4^m+1) →
    e∣d → 1<e → e<d → m=i+Nat.log 2 e → 2^s*e≤10*d*2^(Nat.log 2 e) →
    Disjoint L R → (∀q∈L∪R,q.Prime ∧ q≠2 ∧ q≠5 ∧ ¬q∣d) →
    (((⟨1,1⟩ : GaussianInt)^m-1).norm.natAbs)*(∏q∈L,(q+1))=2^i*e*(∏q∈L,q) →
    ((((⟨1,1⟩ : GaussianInt)^m+1).norm.natAbs)/5)*(∏q∈R,(q+1))=
      2^(2*m+1-s-i)*(d/e)*(∏q∈R,q) → 2*m≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2.H2 := by
  intro other gaussian c oc sf
  obtain ⟨A,non⟩:=other c oc sf
  let U:=∏p∈c.primeFactors,(1+p^c.factorization p)
  have cu : c≤U := OMA.GeneralDirectCap.unitary_ge oc.pos
  obtain ⟨T,_,applyModel⟩:=OMA.ResidualGaussian.fixed_model_three oc cu
  let N:=U*(∏q∈T,(q+1))
  let D:=c*(∏q∈T,q)
  let s:=(N/N.gcd D).factorization 2
  let d:=(D/N.gcd D)/5
  obtain ⟨J,bound⟩:=gaussian d s
  refine ⟨A+J+4*(max 50 (Nat.clog 2 (32*d^2)))+2,?_⟩
  intro a S b u ha hsz hsub hp hbal
  by_cases ar : a%4=2
  swap
  · have lim:=non a S ar ha hsz hsub hp hbal
    omega
  let l:=a/4
  let m:=2*l+1
  have idx : m=2*l+1 := rfl
  have ax : a=2*m := by dsimp [m,l]; omega
  let cut:=max 50 (Nat.clog 2 (32*d^2))
  have big : cut≤l ∨ a≤4*cut+2 := by omega
  rcases big with large|short
  swap
  · omega
  have pp (q : ℕ) (h : q∈S) : q.Prime ∧ q≠2 ∧ ¬q∣c :=
    ⟨(hp q h).1,by have:= (mem_Icc.mp (hsub h)).1; omega,fun div=>(hp q h).2 (dvd_mul_of_dvd_right div _)⟩
  have flat : (4^m+1)*U*(∏q∈S,(q+1))=2^(2*m+1)*c*(∏q∈S,q) := by
    have pow : (2:ℕ)^a=4^m := by rw [ax,pow_mul]; rfl
    change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
      2*(2^a*c)*(∏q∈S,q) at hbal
    rw [split_core (a:=a) (by omega) oc] at hbal
    rw [←pow,←ax,pow_succ]
    simpa only [U,Nat.add_comm 1,mul_assoc,mul_comm,mul_left_comm] using hbal
  have lg : 50≤l := (le_max_left ..).trans large
  have span : 32*d^2≤2^l := (Nat.le_pow_clog (by decide : 1<2) _).trans
    (Nat.pow_le_pow_right (by decide) ((le_max_right ..).trans large))
  obtain ⟨od,_,gx,ux,charge,L,R,e,i,dis,ord,ed,one,lt,ti,disc,left,right⟩:=applyModel m l S idx ⟨by omega,span⟩ pp flat
  obtain ⟨aboveCut,ex,three,modular⟩:=OMA.ResidualGaussian.restrictions idx lg span od gx ux ed one lt ti disc dis
    (fun q h=>(ord q h).2.2) left right
  have lim:=bound m i e L R od ⟨l,idx⟩ gx ux charge aboveCut ex three modular ed one lt ti disc dis (fun q h=>(ord q h).2.2) left right
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R2_H2_R2_H2_R2
