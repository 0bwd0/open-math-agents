import OMAStatements.S_oeis_a302174

/-!
# Prime exponents in the generalized Fermat equation for A302174

Source: https://oeis.org/A302174. The two explicit upper bounds were given by
M. F. Hasler in 2018. The lower-bound restrictions below follow by normalizing
the equation to a coprime additive triple A+B=C.

For any prime p dividing C there are integers t ≥ 0 and j ≥ 1 such that
v_p(x)=(n+1)t and 2t+v_p(C)=(n+2)j. For primes occurring just once in B one
always has p^(n+2) dividing x. These bounds rule out large classes of primitive
triples in each parity before leaving the two lower bounds H1 and H2.
-/

namespace OMA.R_oeis_a302174_R1

open OMA.S_oeis_a302174

/-- For odd exponents the two summands are equal; their sum is another power of two. -/
theorem odd_witness (k : ℕ) :
    (2^(2*(k+1)^2))^(2*k+1) + (2^((2*k+1)*(k+1)))^(2*k+2) =
    (2^(2*k^2+2*k+1))^(2*k+3) := by
  rw [← pow_mul,← pow_mul,← pow_mul]
  have he : (2*k+1)*(k+1)*(2*k+2) = 2*(k+1)^2*(2*k+1) := by ring
  have hf : (2*k^2+2*k+1)*(2*k+3) = 2*(k+1)^2*(2*k+1)+1 := by ring
  rw [he,hf,pow_succ]
  omega

/-- For positive even exponents the two summands have ratio one to three. -/
theorem even_witness (k : ℕ) :
    (2^((k+1)*(2*k+3))*3^(2*k+4))^(2*k+2) +
    (2^(2*(k+1)^2)*3^(2*k+3))^(2*k+3) =
    (2^(2*k^2+3*k+2)*3^(2*k+2))^(2*k+4) := by
  simp only [mul_pow,← pow_mul]
  have h₂ : 2*(k+1)^2*(2*k+3) = (k+1)*(2*k+3)*(2*k+2) := by ring
  have h₃ : (2*k+3)*(2*k+3) = (2*k+4)*(2*k+2)+1 := by ring
  have hz₂ : (2*k^2+3*k+2)*(2*k+4) = (k+1)*(2*k+3)*(2*k+2)+2 := by ring
  have hz₃ : (2*k+2)*(2*k+4) = (2*k+4)*(2*k+2) := by ring
  rw [h₂,h₃,hz₂,hz₃,pow_add,pow_succ]
  ring

theorem candidate_mem (n : ℕ) (hn : 0 < n) :
    (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) ∈
    {x : ℕ | 0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ x^n+y^(n+1)=z^(n+2)} := by
  by_cases ho : n%2=1
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k+1 := ⟨n/2,by omega⟩
    rw [if_pos ho,hk]
    have hh : ((2*k+1+1)^2)/2=2*(k+1)^2 := by
      rw [show (2*k+1+1)^2=(2*(k+1)^2)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hh]
    exact ⟨by positivity,2^((2*k+1)*(k+1)),2^(2*k^2+2*k+1),by positivity,by positivity,odd_witness k⟩
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k+2 := ⟨n/2-1,by omega⟩
    rw [if_neg ho,hk]
    have hh : (2*k+2)*(2*k+2+1)/2=(k+1)*(2*k+3) := by
      rw [show (2*k+2)*(2*k+2+1)=((k+1)*(2*k+3))*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [hh]
    exact ⟨by positivity,2^(2*(k+1)^2)*3^(2*k+3),2^(2*k^2+3*k+2)*3^(2*k+2),by positivity,by positivity,even_witness k⟩

theorem candidate_upper (n : ℕ) (hn : 0 < n) :
    a n ≤ (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) :=
  Nat.sInf_le (candidate_mem n hn)

theorem eq_of_lower (n : ℕ) (hn : 0 < n)
    (lower : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x^n+y^(n+1)=z^(n+2) →
      (if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2)) ≤ x) :
    a n = if n%2=1 then 2^((n+1)^2/2) else 2^(n*(n+1)/2)*3^(n+2) := by
  apply le_antisymm (candidate_upper n hn)
  have hm := Nat.sInf_mem (Set.nonempty_of_mem (candidate_mem n hn))
  obtain ⟨hx,y,z,hy,hz,he⟩ := hm
  exact lower (a n) y z hx hy hz he

/-- Remove the common scale from the two summands. -/
theorem primitive_triple {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x ^ n + y ^ (n+1) = z ^ (n+2)) :
    ∃ g A B : ℕ, 0 < g ∧ 0 < A ∧ 0 < B ∧ A.Coprime B ∧
      x ^ n = A*g ∧ y ^ (n+1) = B*g ∧ z ^ (n+2) = (A+B)*g := by
  have hx' : 0 < x ^ n := pow_pos hx _
  have hy' : 0 < y ^ (n+1) := pow_pos hy _
  obtain ⟨g,A,B,hg,hAB,hA,hB⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (y ^ (n+1)) hx')
  refine ⟨g,A,B,hg,?_,?_,hAB,hA,hB,?_⟩
  · by_contra! h0
    rw [show A = 0 by omega, zero_mul] at hA
    omega
  · by_contra! h0
    rw [show B = 0 by omega, zero_mul] at hB
    omega
  · rw [← h, hA, hB, add_mul]

/-- A prime of the normalized right hand side controls a whole power dividing x. -/
theorem denominator_valuation {n x y z g A B p : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x ^ n = A*g) (h2 : y ^ (n+1) = B*g) (h3 : z ^ (n+2) = (A+B)*g)
    (hp : p.Prime) (hpC : p ∣ A+B) :
    ∃ t j : ℕ, 0 < j ∧ 2*t + (A+B).factorization p = (n+2)*j ∧
      p ^ ((n+1)*t) ∣ x := by
  have hAC : A.Coprime (A+B) := Nat.coprime_self_add_right.mpr hab
  have hBC : B.Coprime (A+B) := Nat.coprime_add_self_right.mpr hab.symm
  have hpa : ¬p ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpC hAC
  have hpb : ¬p ∣ B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpC hBC
  have hC : 0 < A+B := by omega
  have fx := congrArg (fun m : ℕ => m.factorization p) h1
  have fy := congrArg (fun m : ℕ => m.factorization p) h2
  have fz := congrArg (fun m : ℕ => m.factorization p) h3
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hC.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_eq_zero_of_not_dvd hpb,
    zero_add] at fx fy fz
  have hdiv : n+1 ∣ x.factorization p := by
    apply (show (n+1).Coprime n by simp).dvd_of_dvd_mul_left
    exact ⟨y.factorization p,fx.trans fy.symm⟩
  obtain ⟨t,ht⟩ := hdiv
  have eqn : (n+2) * z.factorization p =
      (n+2)*((n-1)*t) + (2*t + (A+B).factorization p) := by
    rw [fz, ← fx, ht]
    have hsub : n-1+1 = n := by omega
    conv_lhs => rw [← hsub]
    conv_rhs => pattern n+2; rw [← hsub]
    ring
  have hd : n+2 ∣ 2*t + (A+B).factorization p := by
    have u : n+2 ∣ (n+2)*((n-1)*t) + (2*t + (A+B).factorization p) := ⟨_,eqn.symm⟩
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr u
  obtain ⟨j,hj⟩ := hd
  have hcpos : 0 < (A+B).factorization p := (Nat.Prime.factorization_pos_of_dvd hp hC.ne' hpC)
  refine ⟨t,j,?_,hj,?_⟩
  · by_contra! hz
    rw [show j=0 by omega, mul_zero] at hj
    omega
  · rw [← ht]
    exact hp.pow_dvd_iff_le_factorization hx.ne' |>.mpr le_rfl

/-- For an odd index, an exponent one or a small positive even exponent is impossible below
the predicted minimum. An odd prime also excludes a third of the exponent range. -/
theorem odd_local_bound {n p t j c x : ℕ} (ho : n % 2 = 1)
    (hp : 2 ≤ p) (hj : 0 < j) (hc : 2*t+c = (n+2)*j) (hd : p^((n+1)*t) ≤ x)
    (hcase : c = 1 ∨ (c % 2 = 0 ∧ c ≤ n+1) ∨ (3 ≤ p ∧ 3*c ≤ n+4)) :
    2^((n+1)^2/2) ≤ x := by
  let K := (n+1)^2/2
  have hK : 2*K ≤ (n+1)^2 := by dsimp [K]; omega
  have hnJ : n+2 ≤ (n+2)*j := by simpa using Nat.mul_le_mul_left (n+2) hj
  have large (ht : n+1 ≤ 2*t) : 2^K ≤ x := by
    have e := Nat.mul_le_mul_left (n+1) ht
    have hle : K ≤ (n+1)*t := by nlinarith [e,hK]
    exact ((Nat.pow_le_pow_right (by decide : 0 < 2) hle).trans
      (Nat.pow_le_pow_left hp _)).trans hd
  rcases hcase with h|⟨he,hle⟩|⟨hp3,hle⟩
  · exact large (by omega)
  · have hj2 : j % 2 = 0 := by
      have hmod := congrArg (· % 2) hc
      simpa [Nat.add_mod, Nat.mul_mod, ho, he] using hmod.symm
    have htw : 2 ≤ j := by omega
    have h2 := Nat.mul_le_mul_left (n+2) htw
    apply large
    omega
  · have ht : n+1 ≤ 3*t := by omega
    have ht' := Nat.mul_le_mul_left (n+1) ht
    have he : 2*K ≤ 3*((n+1)*t) := by nlinarith [ht',hK]
    have hb : (2^K)^3 ≤ (3^((n+1)*t))^3 := calc
      (2^K)^3 = (2^3)^K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (3^2)^K := Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) _
      _ = 3^(2*K) := (pow_mul _ _ _).symm
      _ ≤ 3^(3*((n+1)*t)) := Nat.pow_le_pow_right (by decide) he
      _ = (3^((n+1)*t))^3 := by rw [← pow_mul, Nat.mul_comm]
    exact (((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hb).trans
      (Nat.pow_le_pow_left hp3 _)).trans hd

private theorem absorb_three {r m k p : ℕ} (hbase : 2 ≤ p) (hpow : 2^r*3 ≤ p^r)
    (hk : r*m ≤ k) : 2^k*3^m ≤ p^k := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hk
  calc
    2^k*3^m = (2^r*3)^m*2^s := by rw [hs,pow_add,pow_mul,mul_pow]; ring
    _ ≤ (p^r)^m*p^s := Nat.mul_le_mul (Nat.pow_le_pow_left hpow m) (Nat.pow_le_pow_left hbase s)
    _ = p^k := by rw [hs,pow_add,pow_mul]

theorem even_local_bound {n p t j x : ℕ} (hn : 6 ≤ n) (he : n % 2 = 0) (hp : 3 ≤ p)
    (hcase : 8 ≤ n ∨ 5 ≤ p) (hc : 2*t+2=(n+2)*j) (hd : p^((n+1)*t) ≤ x) :
    2^(n*(n+1)/2)*3^(n+2) ≤ x := by
  have nde : 2 * (n/2) = n := by omega
  have hj : 0 < j := by
    by_contra h
    have eq : j=0 := by omega
    simp [eq] at hc
  have hnt : n+2 ≤ 2*t+2 := hc ▸ Nat.le_mul_of_pos_right _ hj
  have kform : n*(n+1)/2=(n/2)*(n+1) := by
    have hh : n*(n+1)=2*((n/2)*(n+1)) := by rw [← Nat.mul_assoc,nde]
    rw [hh]
    omega
  rw [kform]
  apply le_trans _ hd
  apply le_trans _ (Nat.pow_le_pow_of_le (by omega : 1 < p) (Nat.mul_le_mul_left (n+1) (by omega : n/2 ≤ t)))
  rw [Nat.mul_comm (n+1) (n/2)]
  rcases hcase with hn8|hp5
  · apply absorb_three (r:=3) (by omega)
    · exact (by decide : 2^3*3 ≤ 3^3).trans (Nat.pow_le_pow_left hp 3)
    · exact (show 3*(n+2) ≤ 4*(n+1) by omega).trans (Nat.mul_le_mul_right (n+1) (by omega : 4 ≤ n/2))
  · apply absorb_three (r:=2) (by omega)
    · exact (by decide : 2^2*3 ≤ 5^2).trans (Nat.pow_le_pow_left hp5 2)
    · exact (show 2*(n+2) ≤ 3*(n+1) by omega).trans (Nat.mul_le_mul_right (n+1) (by omega : 3 ≤ n/2))

theorem even_two_primes_bound {q k m x : ℕ} (hpos : 0 < x) (hq : q.Prime) (hne : 2 ≠ q)
    (h2 : 2^k ∣ x) (hodd : q^m ∣ x) : 2^k*3^m ≤ x := by
  have cop := (Nat.coprime_primes Nat.prime_two hq).mpr hne
  have both := (Nat.Coprime.pow k m cop).mul_dvd_of_dvd_of_dvd h2 hodd
  have threshold : 3 ≤ q := by have h := hq.two_le; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left threshold m)).trans (Nat.le_of_dvd hpos both)

/-- A prime appearing exactly once in the normalized second summand forces a full power in x. -/
theorem summand_prime_power {n x y z g A B q : ℕ} (hn : 1 ≤ n) (hx : 0 < x)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hab : A.Coprime B)
    (h1 : x^n=A*g) (h2 : y^(n+1)=B*g) (h3 : z^(n+2)=(A+B)*g)
    (hq : q.Prime) (hval : B.factorization q=1) : q^(n+2) ∣ x := by
  have hqb : q ∣ B := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hqa : ¬q ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hq.one_lt h hqb hab
  have hqsum : ¬q ∣ A+B := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqb h (Nat.coprime_add_self_right.mpr hab.symm)
  have hsum : 0 < A+B := by omega
  have fx := congrArg (fun v : ℕ => v.factorization q) h1
  have fy := congrArg (fun v : ℕ => v.factorization q) h2
  have fz := congrArg (fun v : ℕ => v.factorization q) h3
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hsum.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hqa,
    Nat.factorization_eq_zero_of_not_dvd hqsum, hval, zero_add] at fx fy fz
  rw [← fx] at fy fz
  let u := x.factorization q
  change (n+1)*(y.factorization q) = 1+n*u at fy
  change (n+2)*(z.factorization q) = n*u at fz
  have nz : u ≠ 0 := by
    intro h
    have hd : n+1 ∣ 1 := ⟨_, by simpa [h] using fy.symm⟩
    have := Nat.dvd_one.mp hd
    omega
  have one : u ≠ 1 := by
    intro h
    have hd : n+2 ∣ n := ⟨_, by simpa [h] using fz.symm⟩
    have := Nat.le_of_dvd hn hd
    omega
  have eq : u-1+1=u := by omega
  have hmul : n+1 ∣ (n+1)+n*(u-1) := by
    refine ⟨y.factorization q,?_⟩
    rw [fy,← eq]
    rw [Nat.add_sub_cancel]
    ring
  have hdiv : n+1 ∣ u-1 := (show (n+1).Coprime n by simp).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_right (dvd_refl (n+1))).mpr hmul)
  apply (hq.pow_dvd_iff_le_factorization hx.ne').mpr
  change n+2 ≤ u
  have := Nat.le_of_dvd (by omega : 0 < u-1) hdiv
  omega

private theorem no_seventh_plus_one {b d : ℕ} (he : b^7+1=9*d^8) : False := by
  have hpos : 0 < d := by
    by_contra h
    simp [show d=0 by omega] at he
  by_cases hd : d%2=1
  · have table : ∀ i j : Fin 16, (j.val%2=1) →
        ((i.val^7)%16+1)%16 ≠ (9*((j.val^8)%16))%16 := by decide +kernel
    have hm := congrArg (·%16) he
    change (b^7+1)%16=(9*d^8)%16 at hm
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod b,Nat.pow_mod d] at hm
    exact table ⟨b%16,by omega⟩ ⟨d%16,by omega⟩ (by change d%16%2=1; omega) (by simpa using hm)
  let t := 3*d^4
  have ht : 3 ≤ t := by
    have hp := Nat.pow_pos hpos (n:=4)
    dsimp [t]; omega
  have te : t%2=0 := by
    dsimp [t]
    rw [Nat.mul_mod,Nat.pow_mod d]
    simp [show d%2=0 by omega]
  let a := t-1
  have at1 : a+1=t := by dsimp [a]; omega
  have oa : Odd a := ⟨a/2, by omega⟩
  have hc : a.Coprime (t+1) := by
    rw [show t+1=a+2 by omega]
    exact Nat.coprime_self_add_right.mpr oa.coprime_two_right
  have sq : t^2=9*d^8 := by dsimp [t]; ring
  have pr : a*(t+1)=b^7 := by
    have key : a*(t+1)+1=t^2 := by rw [←at1]; ring
    omega
  have unit1 : IsUnit (gcd a (t+1)) := by rw [gcd_eq_nat_gcd,hc.gcd_eq_one]; exact isUnit_one
  have unit2 : IsUnit (gcd (t+1) a) := by rw [gcd_comm]; exact unit1
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow unit1 pr
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow unit2 ((Nat.mul_comm (t+1) a).trans pr)
  have hwpos : 1 ≤ w := by
    by_contra h
    simp [show w=0 by omega] at hw
    omega
  have hvw : w+1 ≤ v := by
    by_contra h
    have := Nat.pow_le_pow_left (by omega : v ≤ w) 7
    omega
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hwpos
  have gap : w^7+3 ≤ (w+1)^7 := by rw [hl]; ring_nf; omega
  have := Nat.pow_le_pow_left hvw 7
  omega

/-- At index six, a normalized sum with 3-adic valuation two still gives the conjectured bound. -/
theorem even_six_three {x y z g A B : ℕ} (hx : 0 < x) (hg : 0 < g) (hA : 0 < A) (hB : 0 < B)
    (hab : A.Coprime B) (h1 : x^6=A*g) (h2 : y^7=B*g) (h3 : z^8=(A+B)*g)
    (hval : (A+B).factorization 3=2) : 2^21*3^8 ≤ x := by
  have hp : Nat.Prime 3 := by decide
  have hpc : 3 ∣ A+B := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  obtain ⟨t,j,hj,ht,hdiv⟩ := denominator_valuation (n:=6) (by decide) hx hg hA hB hab h1 h2 h3 hp hpc
  rw [hval] at ht
  have ht3 : 3 ≤ t := by omega
  have dvs : 3^21 ∣ x := dvd_trans (pow_dvd_pow (3:ℕ) (show 21 ≤ (6+1)*t by omega)) hdiv
  obtain ⟨u,hu⟩ := dvs
  by_cases hu2 : 2 ≤ u
  · have hh := Nat.mul_le_mul_left (3^21) hu2
    rw [hu]
    exact (by decide : 2^21*3^8 ≤ 3^21*2).trans hh
  have x3 : x = 3^21 := by
    have : u=1 := by
      by_contra hz
      have h0 : u=0 := by omega
      simp [h0] at hu
      omega
    simpa [this] using hu
  have hqa : ¬3 ∣ A := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpc (Nat.coprime_self_add_right.mpr hab)
  have hqb : ¬3 ∣ B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpc (Nat.coprime_add_self_right.mpr hab.symm)
  have hC : 0 < A+B := by omega
  have fx := congrArg (fun m : ℕ => m.factorization 3) h1
  have fy := congrArg (fun m : ℕ => m.factorization 3) h2
  have fz := congrArg (fun m : ℕ => m.factorization 3) h3
  simp only [x3,Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hB.ne' hg.ne', Nat.factorization_mul hC.ne' hg.ne',
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hqa,Nat.factorization_eq_zero_of_not_dvd hqb,hval,zero_add] at fx fy fz
  have hypos : 0 < y := by by_contra h; simp [show y=0 by omega] at h2; omega
  have hzpos : 0 < z := by by_contra h; simp [show z=0 by omega] at h3; omega
  obtain ⟨b,hby⟩ := (hp.pow_dvd_iff_le_factorization hypos.ne').mpr (show 18 ≤ y.factorization 3 by omega)
  obtain ⟨d,hdz⟩ := (hp.pow_dvd_iff_le_factorization hzpos.ne').mpr (show 16 ≤ z.factorization 3 by omega)
  have total : x^6+y^7=z^8 := by rw [h1,h2,←Nat.add_mul,←h3]
  rw [x3,hby,hdz,mul_pow,mul_pow] at total
  norm_num at total
  exfalso
  exact no_seventh_plus_one (b:=b) (d:=d) (by omega)

/-- For even n the normalized numerator A has even valuation at each prime. -/
theorem numerator_even {n x z g A B p : ℕ} (he : n % 2 = 0)
    (hg : 0 < g) (hA : 0 < A) (hab : A.Coprime B)
    (h1 : x ^ n = A*g) (h3 : z ^ (n+2) = (A+B)*g)
    (hp : p.Prime) (hpA : p ∣ A) : A.factorization p % 2 = 0 := by
  have hAC := Nat.coprime_self_add_right.mpr hab
  have hpc : ¬p ∣ A+B := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpA h hAC
  have fx := congrArg (fun m : ℕ => m.factorization p) h1
  have fz := congrArg (fun m : ℕ => m.factorization p) h3
  have hC : A+B ≠ 0 := by omega
  simp only [Nat.factorization_pow, Nat.factorization_mul hA.ne' hg.ne',
    Nat.factorization_mul hC hg.ne', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hpc, zero_add] at fx fz
  have hg2 := congrArg (· % 2) fz.symm
  have ha2 := congrArg (· % 2) fx.symm
  simp [Nat.mul_mod, he] at hg2
  simpa [Nat.mul_mod, Nat.add_mod, he, hg2] using ha2

/-- Odd indices. It suffices to consider normalized sums for which every prime occurs
at least three times. Even exponents through n+1 and small exponents at odd primes
are excluded as well. -/
def H1 : Prop := ∀ n x y z g A B : ℕ, 4 < n → n % 2 = 1 →
    0 < x → 0 < y → 0 < z → 0 < g → 0 < A → 0 < B → A.Coprime B →
    x ^ n = A*g → y ^ (n+1) = B*g → z ^ (n+2) = (A+B)*g →
    (∀ p : ℕ, p.Prime → p ∣ A+B →
      3 ≤ (A+B).factorization p ∧
      ((A+B).factorization p % 2 = 0 → n+1 < (A+B).factorization p) ∧
      (3 ≤ p → n+4 < 3*((A+B).factorization p))) →
    2^((n+1)^2/2) ≤ x

/-- Even indices. Both normalized outer terms have even prime exponents.
All odd primes of exponent two in the normalized sum, and a simultaneous
exponent two at 2 and exponent one at an odd prime of B, are excluded. -/
def H2 : Prop := ∀ n x y z g A B : ℕ, 4 < n → n % 2 = 0 →
    0 < x → 0 < y → 0 < z → 0 < g → 0 < A → 0 < B → A.Coprime B →
    x ^ n = A*g → y ^ (n+1) = B*g → z ^ (n+2) = (A+B)*g →
    (∀ p : ℕ, p.Prime → p ∣ A → A.factorization p % 2 = 0) →
    (∀ p : ℕ, p.Prime → p ∣ A+B →
      (A+B).factorization p % 2 = 0 ∧
      (3 ≤ p → (A+B).factorization p ≠ 2)) →
    ((A+B).factorization 2 = 2 → ∀ q : ℕ, q.Prime → 2 ≠ q → B.factorization q ≠ 1) →
    2^(n*(n+1)/2)*3^(n+2) ≤ x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302174.main := by
  intro hodd heven n hn
  apply eq_of_lower n (by omega)
  intro x y z hx hy hz heq
  obtain ⟨g,A,B,hg,hA,hB,hab,h1,h2,h3⟩ := primitive_triple hx hy heq
  by_cases ho : n % 2 = 1
  · rw [if_pos ho]
    by_contra! hbad
    apply (Nat.not_le_of_gt hbad)
    apply hodd n x y z g A B hn ho hx hy hz hg hA hB hab h1 h2 h3
    intro p hp hpc
    let c := (A+B).factorization p
    have hcpos : 0 < c := hp.factorization_pos_of_dvd (by omega) hpc
    obtain ⟨t,j,hj,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab h1 h2 h3 hp hpc
    have exclude (hh : c=1 ∨ (c%2=0 ∧ c ≤ n+1) ∨ (3 ≤ p ∧ 3*c ≤ n+4)) : False :=
      (Nat.not_le_of_gt hbad) (odd_local_bound ho hp.two_le hj hv
        (Nat.le_of_dvd hx hd) hh)
    change 3 ≤ c ∧ (c%2 = 0 → n+1 < c) ∧ (3 ≤ p → n+4 < 3*c)
    refine ⟨?_,?_,?_⟩
    · by_contra! hs
      rcases (show c=1 ∨ c=2 by omega) with hc|hc
      · exact exclude (Or.inl hc)
      · exact exclude (Or.inr (Or.inl (by omega)))
    · intro hpar
      by_contra! hs
      exact exclude (Or.inr (Or.inl ⟨hpar,hs⟩))
    · intro hp3
      by_contra! hs
      exact exclude (Or.inr (Or.inr ⟨hp3,hs⟩))
  · rw [if_neg ho]
    have he : n%2=0 := by omega
    by_contra! hbad
    apply (Nat.not_le_of_gt hbad)
    apply heven n x y z g A B hn he hx hy hz hg hA hB hab h1 h2 h3
    · intro p hp hpA
      exact numerator_even he hg hA hab h1 h3 hp hpA
    · intro p hp hpC
      obtain ⟨t,j,_,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab h1 h2 h3 hp hpC
      constructor
      · have hm := congrArg (· % 2) hv
        simpa [Nat.add_mod, Nat.mul_mod, he] using hm
      · intro hp3 htwo
        rw [htwo] at hv
        by_cases hs : 8 ≤ n ∨ 5 ≤ p
        · exact (Nat.not_le_of_gt hbad) (even_local_bound
            (by omega) he hp3 hs hv (Nat.le_of_dvd hx hd))
        · have hn6 : n = 6 := by omega
          have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
          have hp' : p = 3 := by omega
          subst n
          subst p
          exact (Nat.not_le_of_gt hbad) (even_six_three hx hg hA hB hab h1 h2 h3 htwo)
    · intro htwo q hq hne hone
      have hd2 : 2 ∣ A+B := by
        by_contra h
        rw [Nat.factorization_eq_zero_of_not_dvd h] at htwo
        omega
      obtain ⟨t,j,hj,hv,hd⟩ := denominator_valuation (by omega) hx hg hA hB hab
        h1 h2 h3 Nat.prime_two hd2
      rw [htwo] at hv
      have ht := Nat.le_mul_of_pos_right (n+2) hj
      have ht' : n ≤ 2*t := by omega
      have hmul := Nat.mul_le_mul_right (n+1) ht'
      have hK : n*(n+1)/2 ≤ (n+1)*t := by
        have hh : n*(n+1) ≤ 2*((n+1)*t) := by nlinarith [hmul]
        omega
      have hd' := dvd_trans (Nat.pow_dvd_pow 2 hK) hd
      have hqpow := summand_prime_power (by omega) hx hg hA hB hab
        h1 h2 h3 hq hone
      exact (Nat.not_le_of_gt hbad) (even_two_primes_bound hx hq hne hd' hqpow)

end OMA.R_oeis_a302174_R1
