import OMAReductions.R_oeis_a132794_R1_H1_R2
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Every odd solution in OEIS A132794 has at least five distinct prime factors

Write `m = φ(n)` and `R = m/n`. A divisor `d ∣ m` bounds the abundancy of `m` from
below. For the lists of primes covered here, choose `c = 1` when every exponent in
`n` is at least two. Otherwise a factor with exponent one makes the residual
`σ(n)−n−1` even, and one may use `c = 2`. The arithmetic part rules out a solution
as soon as `c(σ(d)/d−1)R² + R > 1`.

The search fixes an initial list of distinct primes in increasing order. If
`k` primes remain and they are all at least `lo`, each contributes a factor
of 2 to the known divisor of `m` and at least `(lo−1)/lo` to `R`. A branch
closes when these lower bounds suffice. Otherwise it splits on whether the
next prime is `lo`. The soundness proof covers unbounded prime values and
all positive exponents. The finite check uses Lean's kernel.

Credit: @ssseeesss83
Uses: #665840 and PR #149223 for the divisor test and the earlier bound of four
prime factors. The sharpened bound and the four-prime exclusion are proved below.
-/
namespace ChowlaFour
open OMA.S_oeis_a132794

/-- Evaluate a divisor sum from the prime factorization. -/
def sigmaFast (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => ∑ i ∈ Finset.range (e+1), p^i

def piece (c p : ℕ) : ℕ := if c = 1 then p*(p-1) else p-1
def full (c : ℕ) (ps : List ℕ) := (ps.map (piece c)).prod
def weight (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ)/p
def ratio (ps : List ℕ) : ℚ := (ps.map weight).prod

def gap (c d : ℕ) (r : ℚ) : Prop := 1 < ((c*(sigmaFast d-d) : ℕ) : ℚ)/d * r^2 + r
instance (c d : ℕ) (r : ℚ) : Decidable (gap c d r) := by unfold gap; infer_instance

def leaf (c : ℕ) (ps : List ℕ) (k lo : ℕ) : Prop :=
  gap c (full c ps * 2^k) (ratio ps * weight lo^k)
instance (c : ℕ) (ps : List ℕ) (k lo : ℕ) : Decidable (leaf c ps k lo) := by unfold leaf; infer_instance

/-- Try the common lower bound, then include or skip the next possible prime. -/
def cover (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, ps,k,lo =>
    if leaf c ps k lo then true else
    match k with
    | 0 => false
    | j+1 =>
      (if lo.Prime then cover c f (ps++[lo]) j (lo+1) else true) &&
        cover c f ps (j+1) (lo+1)

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity
private lemma weight_mono {l p : ℕ} (hl : 2 ≤ l) (h : l ≤ p) : weight l ≤ weight p := by
  have h₁ : 1 ≤ l := by omega
  have h₂ : 1 ≤ p := by omega
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast [h₁,h₂]
  have : (l : ℚ) ≤ p := by exact_mod_cast h
  linarith

private lemma ratio_nonneg (ps : List ℕ) : 0 ≤ ratio ps := by
  induction ps with
  | nil => simp [ratio]
  | cons p ps ih => exact mul_nonneg (weight_nonneg p) ih

private lemma ratio_ge {l : ℕ} (hl : 2 ≤ l) (ps : List ℕ) (h : ∀ p ∈ ps, l ≤ p) :
    weight l^ps.length ≤ ratio ps := by
  induction ps with
  | nil => simp [ratio]
  | cons p ps ih =>
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (weight_mono hl (h p (by simp))) (ih (fun x hx => h x (by simp [hx])))
      (pow_nonneg (weight_nonneg l) _) (weight_nonneg _)

private lemma tail_dvd (c : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p) :
    2^ps.length ∣ full c ps := by
  induction ps with
  | nil => simp [full]
  | cons p ps ih =>
    obtain ⟨hp,h₃⟩ := h p (by simp)
    have ho := hp.odd_of_ne_two (by omega)
    have h₂ : 2 ∣ p-1 := by obtain ⟨j,hj⟩ := ho; omega
    have hp' : 2 ∣ piece c p := by
      by_cases hc : c = 1
      · simpa [piece,hc] using dvd_mul_of_dvd_right h₂ p
      · simpa [piece,hc] using h₂
    rw [List.length_cons,pow_succ']
    exact mul_dvd_mul hp' (ih fun x hx => h x (by simp [hx]))

private lemma leaf_sound {c k l : ℕ} {pre t : List ℕ} (hl : 3 ≤ l) (ht : t.length = k)
    (h : ∀ p ∈ t, p.Prime ∧ l ≤ p) (hleaf : leaf c pre k l) :
    ∃ d, d ∣ full c (pre++t) ∧ gap c d (ratio (pre++t)) := by
  subst k
  let d := full c pre * 2^t.length
  refine ⟨d, ?_, ?_⟩
  · simp only [full,List.map_append,List.prod_append]
    exact Nat.mul_dvd_mul_left _ (tail_dvd c t (fun p hp => ⟨(h p hp).1, hl.trans (h p hp).2⟩))
  · let a := ratio pre * weight l ^ t.length
    let b := ratio (pre++t)
    have hab : a ≤ b := by
      dsimp only [a,b]
      rw [show ratio (pre++t) = ratio pre * ratio t by simp [ratio]]
      exact mul_le_mul_of_nonneg_left (ratio_ge (by omega : 2 ≤ l) t (fun p hp => (h p hp).2)) (ratio_nonneg pre)
    have ha : 0 ≤ a := mul_nonneg (ratio_nonneg pre) (pow_nonneg (weight_nonneg l) _)
    have hk : (0:ℚ) ≤ ((c*(sigmaFast d - d) : ℕ) : ℚ)/d := by positivity
    apply lt_of_lt_of_le hleaf
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hk) hab

theorem cover_sound (f c k lo : ℕ) (pre t : List ℕ)
    (ok : cover c f pre k lo = true) (hl : 3 ≤ lo) (ht : t.length=k)
    (hp : ∀ p ∈ t, p.Prime ∧ lo ≤ p) (hs : t.Pairwise (· < ·)) :
    ∃ d, d ∣ full c (pre++t) ∧ gap c d (ratio (pre++t)) := by
  induction f generalizing k lo pre t with
  | zero => simp [cover] at ok
  | succ f ih =>
    by_cases hg : leaf c pre k lo
    · exact leaf_sound hl ht hp hg
    cases k with
    | zero => simp [cover,hg] at ok
    | succ k =>
      have hok : (if lo.Prime then cover c f (pre++[lo]) k (lo+1) else true) = true ∧
          cover c f pre (k+1) (lo+1) = true := by simpa only [cover,if_neg hg,Bool.and_eq_true] using ok
      cases t with
      | nil => simp at ht
      | cons p t =>
        obtain ⟨hprime,hp₀⟩ := hp p (by simp)
        obtain ⟨hlt,hs'⟩ := List.pairwise_cons.mp hs
        by_cases he : p=lo
        · subst p
          have hi := ih k (lo+1) (pre++[lo]) t (by simpa [hprime] using hok.1) (by omega)
            (by simpa using ht) (fun x hx => ⟨(hp x (by simp [hx])).1,hlt x hx⟩) hs'
          simpa using hi
        · refine ih (k+1) (lo+1) pre (p::t) hok.2 (by omega) ht ?_ hs
          intro x hx
          refine ⟨(hp x hx).1, ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hlt x hx; omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem certificate : cover 1 410 [] 4 3 = true ∧ cover 2 410 [] 4 3 = true := by
  decide +kernel

theorem four_prime_gap {c : ℕ} (hc : c = 1 ∨ c = 2) (ps : List ℕ) (hsize : ps.length = 4)
    (hp : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p) (hs : ps.Pairwise (· < ·)) :
    ∃ d, d ∣ full c ps ∧ gap c d (ratio ps) := by
  have hok : cover c 410 [] 4 3 = true := by
    rcases hc with rfl | rfl
    · exact certificate.1
    · exact certificate.2
  simpa using cover_sound 410 c 4 3 [] ps hok le_rfl hsize hp hs

end ChowlaFour

/-! Connect the certificate to the OEIS divisor-sum equation. -/
namespace ChowlaFour
open OMA.S_oeis_a132794

private lemma sig_eq (n : ℕ) : sig n = ArithmeticFunction.sigma 1 n := by
  simp [sig, ArithmeticFunction.sigma_apply]

private lemma sig_mul {a b : ℕ} (hc : a.Coprime b) : sig (a*b) = sig a * sig b := by
  simp only [sig_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]

private lemma sig_fast_eq {d : ℕ} (hd : d ≠ 0) : sigmaFast d = sig d := by
  rw [sig_eq, ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hd]
  unfold sigmaFast
  apply Finsupp.prod_congr
  intro p hp
  exact (ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

private lemma strict_abundancy {n : ℕ} (h : 1 < n) : sig n*n.totient < n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hgeo := geom_sum_mul_add (p-1) (k+2)
    rw [Nat.sub_add_cancel hp.one_lt.le] at hgeo
    rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
    calc
      _ = ((∑ i ∈ Finset.range (k+2), p^i)*(p-1))*p^k := by ring
      _ < p^(k+2)*p^k := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
      _ = _ := by change p^(k+2)*p^k = (p^(k+1))^2; ring
  | coprime a b ha hb hc hA hB =>
    rw [sig_mul hc, Nat.totient_mul hc, mul_pow]
    calc
      _ = (sig a*a.totient)*(sig b*b.totient) := by ring
      _ ≤ (sig a*a.totient)*b^2 := Nat.mul_le_mul_left _ (hB hb).le
      _ < a^2*b^2 := Nat.mul_lt_mul_of_pos_right (hA ha) (by positivity)

/-- Two nontrivial coprime factors provide one full extra unit in the numerator. -/
theorem sharp_abundancy (n : ℕ) (hcard : 2 ≤ n.primeFactors.card) :
    (sig n+1)*n.totient ≤ n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hcard
  | one => simp at hcard
  | prime_pow p k hp hk => simp [Nat.primeFactors_prime_pow hk.ne' hp] at hcard
  | coprime a b ha hb hc _ _ =>
    have sa := strict_abundancy ha
    have sb := strict_abundancy hb
    have ga := Nat.succ_le_of_lt (pow_pos (by omega : 0 < a) 2)
    have gb := Nat.succ_le_of_lt (pow_pos (by omega : 0 < b) 2)
    have dab : 1 ≤ (a:ℤ)*b := by exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0<a) (by omega : 0<b)))
    calc
      _ = (sig a*a.totient)*(sig b*b.totient)+(a*b).totient := by rw [sig_mul hc,Nat.totient_mul hc]; ring
      _ ≤ (a^2-1)*(b^2-1)+a*b :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (a*b).totient_le
      _ ≤ _ := by
        zify [ga,gb]
        nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma sig_divisor {d m : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    sig d*m ≤ d*sig m := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have h := Nat.abundancyIndex_le_of_dvd hm.ne' hd
  change (sig d : ℚ)/d ≤ (sig m : ℚ)/m at h
  have h' := (div_le_div_iff₀ (by exact_mod_cast hd0) (by exact_mod_cast hm)).mp h
  exact_mod_cast (show (sig d : ℚ)*m ≤ d*sig m by linarith)

private lemma phi_half {s : ℕ} (he : 2 ∣ s) : 2*s.totient ≤ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases he with ⟨k,rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · rcases Nat.even_or_odd k with h | h
      · rw [Nat.totient_two_mul_of_even h]
        have := ih k (by omega) h.two_dvd
        omega
      · rw [Nat.totient_two_mul_of_odd h]
        have := k.totient_le
        omega

private lemma necessary {n : ℕ} (h : T n) :
    sig n.totient ≤ n.totient + (sig n-n) ∧
    (2 ∣ sig n-n-1 → 2*sig n.totient ≤ 2*n.totient + (sig n-n) + 1) := by
  obtain ⟨hs,he⟩ := h
  have hphi := (sig n-n-1).totient_le
  constructor
  · omega
  · intro hev
    have := phi_half hev
    omega

theorem divisor_test {n c : ℕ} (hn : 0 < n) (h : T n)
    (hc : c = 1 ∨ (c = 2 ∧ 2 ∣ sig n - n - 1)) (d : ℕ) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient + d*n ≤ d*(sig n+(c-1)) := by
  let m := n.totient
  have hm : 0 < m := Nat.totient_pos.mpr hn
  have hl := sig_divisor hm hd
  have h₁ := Nat.mul_le_mul_left c hl
  have h₂ : c*sig m+n ≤ c*m+sig n+(c-1) := by
    have hs := h.1
    have hnec := necessary h
    dsimp [m]
    rcases hc with rfl | ⟨rfl,hh⟩
    · omega
    · have := hnec.2 hh
      omega
  have h₃ := Nat.mul_le_mul_left d h₂
  have ht : sig d - d + d = sig d := by
    apply Nat.sub_add_cancel
    unfold sig
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have h₅ := congrArg (fun v : ℕ => c*m*v) ht
  change c*(sig d-d)*m + d*n ≤ d*(sig n+(c-1))
  nlinarith only [h₁,h₃,h₅]

private lemma div_bound {n c d : ℕ} (hn : 0 < n) (h : T n) (hk : c=1 ∨ 2 ≤ n.primeFactors.card)
    (hc : c = 1 ∨ (c=2 ∧ 2 ∣ sig n-n-1)) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient^2 + d*n*n.totient ≤ d*n^2 := by
  have h₁ := Nat.mul_le_mul_right n.totient (divisor_test hn h hc d hd)
  have hs : sig n + (c-1) ≤ sig n+1 := by rcases hc with rfl | ⟨rfl,_⟩ <;> omega
  have hs' : (sig n+(c-1))*n.totient ≤ n^2 := by
    rcases hk with rfl | hk
    · have H : 1 < n := by
        by_contra! hsmall
        have heq : n=1 := by omega
        subst n
        have hh := h.1
        norm_num [sig] at hh
      simpa using (strict_abundancy H).le
    · exact (Nat.mul_le_mul_right _ hs).trans (sharp_abundancy n hk)
  have h₂ := Nat.mul_le_mul_left d hs'
  nlinarith only [h₁,h₂]

private lemma prod_on_sort {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    (s.sort.map f).prod = ∏ p ∈ s, f p := by
  rw [Finset.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]

private lemma ratio_support {n : ℕ} (hn : 0 < n) :
    ratio n.primeFactors.sort = (n.totient : ℚ)/n := by
  let A := n.primeFactors.prod (fun p => p-1)
  let B := n.primeFactors.prod id
  have hB : 0 < B := Finset.prod_pos (fun i hi => Nat.pos_of_mem_primeFactors hi)
  have hratio : ratio n.primeFactors.sort = (A:ℚ)/(B:ℚ) := by
    rw [ratio,prod_on_sort]
    simp [A,B,weight,Finset.prod_div_distrib]
  rw [hratio]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr hn.ne')).2
  have H : A*n = n.totient*B := by
    exact (mul_comm A n).trans (Nat.totient_mul_prod_primeFactors n).symm
  exact_mod_cast H

private lemma usable_divisors {n : ℕ} (hn : 0<n) (hodd : Odd n) (h : T n) :
    ∃ c, (c=1 ∨ (c=2 ∧ 2 ∣ sig n-n-1)) ∧ (c=1 ∨ 2 ≤ n.primeFactors.card) ∧
      full c n.primeFactors.sort ∣ n.totient := by
  have divisors (c : ℕ) (hbig : c=1 → ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
      full c n.primeFactors.sort ∣ n.totient := by
    rw [full,prod_on_sort,Nat.totient_eq_prod_factorization hn.ne',Finsupp.prod,
      Nat.support_factorization]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    by_cases hc : c=1
    · simp only [piece, if_pos hc]
      exact Nat.mul_dvd_mul (dvd_pow_self p (by have := hbig hc p hp; omega)) (dvd_refl _)
    · simp [piece,hc]
  by_cases hb : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p
  · exact ⟨1,Or.inl rfl,Or.inl rfl,divisors 1 (fun _ => hb)⟩
  push Not at hb
  obtain ⟨p,hp,he⟩ := hb
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have h1 : n.factorization p=1 := by omega
  have hd : sig p ∣ sig n := by
    have hf : (ArithmeticFunction.sigma 1 n : ℕ) = n.factorization.prod
        (fun q e => ArithmeticFunction.sigma 1 (q^e)) :=
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1)
        ArithmeticFunction.isMultiplicative_sigma hn.ne'
    rw [sig_eq,sig_eq,hf,Finsupp.prod]
    have H := Finset.dvd_prod_of_mem (fun i => (ArithmeticFunction.sigma 1 (i^n.factorization i):ℕ))
        (show p ∈ n.factorization.support from hp)
    simpa [h1] using H
  have hp₂ : p≠2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpo := hprime.odd_of_ne_two hp₂
  have hsp : sig p = p+1 := by
    simpa [sig_eq, Finset.sum_range_succ, add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hprime
  have hsig : 2 ∣ sig n := dvd_trans (by rw [hsp]; obtain ⟨j,hj⟩ := hpo; omega) hd
  have hnodd := Nat.odd_iff.mp hodd
  have hlt := h.1
  have hcard : 2 ≤ n.primeFactors.card := by
    by_contra! hltcard
    have hposcard := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨p,hp⟩)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show n.primeFactors.card=1 by omega)
    have hpq : p=q := by simpa [hq] using hp
    subst q
    have heqp : n=p := by
      calc
        n = n.factorization.prod (fun r e => r^e) := (Nat.prod_factorization_pow_eq_self hn.ne').symm
        _ = p := by rw [Finsupp.prod,Nat.support_factorization,hq,Finset.prod_singleton,h1,pow_one]
    rw [heqp,hsp] at hlt
    omega
  exact ⟨2,Or.inr ⟨rfl,by omega⟩,Or.inr hcard,divisors 2 (by norm_num)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem smaller_cert : ∀ k : Fin 4, 0 < k.val →
    cover 1 34 [] k.val 3 = true ∧ cover 2 34 [] k.val 3 = true := by decide +kernel

private lemma small_gap {c : ℕ} (hc : c=1 ∨ c=2) (ps : List ℕ) (hpos : 0 < ps.length)
    (hmax : ps.length ≤ 4) (hp : ∀ p ∈ ps, p.Prime ∧ 3≤p) (hs : ps.Pairwise (· < ·)) :
    ∃ d, d ∣ full c ps ∧ gap c d (ratio ps) := by
  by_cases h4 : ps.length=4
  · exact four_prime_gap hc ps h4 hp hs
  have hcert := smaller_cert ⟨ps.length,by omega⟩ hpos
  have hok : cover c 34 [] ps.length 3 = true := hc.elim (fun h => h ▸ hcert.1) (fun h => h ▸ hcert.2)
  simpa using cover_sound 34 c ps.length 3 [] ps hok le_rfl rfl hp hs

theorem at_least_five {n : ℕ} (ho : Odd n) (h : T n) : 5 ≤ n.primeFactors.card := by
  by_contra! hlt
  have hn : 0<n := by have := Nat.odd_iff.mp ho; omega
  have hnot : n ≠ 1 := by
    rintro rfl
    have hh := h.1
    norm_num [sig] at hh
  have hx := Nat.minFac_prime hnot
  have hm : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hx,n.minFac_dvd,hn.ne'⟩
  have hcard := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨_,hm⟩)
  obtain ⟨c,hc,hk,hfull⟩ := usable_divisors hn ho h
  have hp : ∀ p ∈ n.primeFactors.sort, p.Prime ∧ 3 ≤ p := by
    intro p hmem
    have hm : p ∈ n.primeFactors := by simpa using hmem
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hp₂ : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
    exact ⟨hp',by have := hp'.two_le; omega⟩
  have hcg : c=1 ∨ c=2 := hc.imp_right And.left
  obtain ⟨d,hd,hgap⟩ := small_gap hcg n.primeFactors.sort (by simpa using hcard)
    (by simpa using (show n.primeFactors.card ≤ 4 by omega)) hp
    n.primeFactors.sortedLT_sort.pairwise
  have hd' := hd.trans hfull
  have hdpos := Nat.pos_of_dvd_of_pos hd' (Nat.totient_pos.mpr hn)
  have hbound := div_bound hn h hk hc hd'
  rw [gap,ratio_support hn,sig_fast_eq hdpos.ne'] at hgap
  let A := c*(sig d-d)
  change 1 < (A:ℚ)/d * ((n.totient:ℚ)/n)^2 + (n.totient:ℚ)/n at hgap
  have hQ : (A:ℚ)*(n.totient:ℚ)^2 + (d:ℚ)*n*n.totient ≤ (d:ℚ)*n^2 := by exact_mod_cast hbound
  have hdq : (0:ℚ) < d := by exact_mod_cast hdpos
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  field_simp [hdq.ne',hnq.ne'] at hgap
  nlinarith only [hgap,hQ]

end ChowlaFour

theorem OMA.solution : OMA.R_oeis_a132794_R1_H1_R2.H1 := by
  intro n ho hcard h
  have := ChowlaFour.at_least_five ho h
  omega
