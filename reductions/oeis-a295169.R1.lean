import OMAStatements.S_oeis_a295169

/-!
# Ordowski's prime divisor sums: an exact local count and simultaneous roughness

For K=de the sum tested by OEIS A295169 is (2d)^2+e^2. Over a field of
odd characteristic the change of variables u=d+e/2, v=d-e/2 gives a
bijection between the pairs with this sum zero and the independent square
roots u^2=K, v^2=-K. At an odd prime not dividing K there are exactly
four modular factor pairs if K and -K are both squares, and zero otherwise.

Every prescribed odd squarefree seed s has infinitely many one-prime
extensions K=sq, adding exactly one prime factor, for which every one of
the actual integer divisor sums avoids any fixed finite set of primes.
Choose an invertible residue q at each odd prime not dividing s such
that sq is a nonsquare. At the primes dividing s, squarefreeness rules
out an obstruction; at two, parity does. Apply CRT and Dirichlet. For
every positive prescribed factor count these witnesses can be arbitrarily
large. The necessary odd squarefree shape is also proved from primality.
For zero factors the unique seed is 1 and its divisor sum is 5.

Primality cannot follow just by moving the finite sieve cutoff while K
varies. H1 asks for a bound independent of that cutoff on the number of
prime factors of every divisor sum, counted with multiplicity. A value
may be prime or else avoid every small prime in the sieve. H2 asks to
lower a persistent bound of r+2 to r+1. This descent reaches prime values.
Conversely, an exact witness at any given factor count works for all
cutoffs with bound one. The two assertions together are equivalent to
the registered conjecture. Neither analytic assertion is assumed in the
local-count and simultaneous-avoidance results.

Source: Thomas Ordowski, OEIS A295169 (2017); statement by @JeremyDevs.
Credit @perturbedmuffin for prior desk observations on squarefree shape
and the quadratic residue obstructions, including the modulus-five case.
-/

namespace OrdowskiDivisors

/-- The change of coordinates (d,e) ↦ (d+e/2,d-e/2) diagonalizes
the two equations, in both directions, even for zero targets. -/
theorem factor_coordinates (F : Type*) [Field F] (h2 : (2:F) ≠ 0)
    (K d e : F) :
    (d*e=K ∧ (2*d)^2+e^2=0) ↔
      (d+e/2)^2=K ∧ (d-e/2)^2 = -K := by
  constructor
  · rintro ⟨he,hs⟩
    constructor
    · field_simp
      linear_combination hs + 4*he
    · field_simp
      linear_combination hs - 4*he
  · rintro ⟨ha,hb⟩
    field_simp at ha hb
    constructor
    · have h8 : (8:F)≠0 := by
        rw [show (8:F) = 2*2*2 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 h2) h2
      apply (mul_right_inj' h8).mp
      linear_combination ha-hb
    · apply (mul_right_inj' h2).mp
      linear_combination ha+hb

theorem modular_solvability (F : Type*) [Field F] (h2 : (2:F) ≠ 0) (K : F) :
    (∃ d e : F, d*e=K ∧ (2*d)^2+e^2=0) ↔ IsSquare K ∧ IsSquare (-K) := by
  constructor
  · rintro ⟨d,e,h⟩
    obtain ⟨hu,hv⟩ := (factor_coordinates F h2 K d e).1 h
    exact ⟨(isSquare_iff_exists_sq _).2 ⟨_,hu.symm⟩,(isSquare_iff_exists_sq _).2 ⟨_,hv.symm⟩⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).1 hs
    obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).1 ht
    refine ⟨(u+v)/2,u-v,(factor_coordinates F h2 K _ _).2 ?_⟩
    have hplus : (u+v)/2 + (u-v)/2 = u := by field_simp;ring
    have hminus : (u+v)/2 - (u-v)/2 = v := by field_simp;ring
    rw [hplus,hminus]
    exact ⟨hu.symm,hv.symm⟩

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- The modular factor pairs split into two independent square-root fibers. -/
private def factorEquiv (F : Type*) [Field F] (h2 : (2:F)≠0) (K : F) :
    {v : F×F // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0} ≃
      {u : F // u^2=K} × {u : F // u^2= -K} where
  toFun z := let h := (factor_coordinates F h2 K _ _).1 z.2
             (⟨_,h.1⟩,⟨_,h.2⟩)
  invFun z := ⟨((z.1.1+z.2.1)/2,z.1.1-z.2.1),(factor_coordinates F h2 K _ _).2 (by
    have hp : (z.1.1+z.2.1)/2+(z.1.1-z.2.1)/2=z.1.1 := by field_simp;ring
    have hm : (z.1.1+z.2.1)/2-(z.1.1-z.2.1)/2=z.2.1 := by field_simp;ring
    exact ⟨(congrArg (·^2) hp).trans z.1.2, (congrArg (·^2) hm).trans z.2.2⟩)⟩
  left_inv := by
    rintro ⟨⟨d,e⟩,h⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> field_simp <;> ring

private theorem root_count (F : Type*) [Field F] [Fintype F] [DecidableEq F] (dec : ∀ a : F, Decidable (IsSquare a)) (h2 : (2:F)≠0)
    {K : F} (hK : K≠0) : Nat.card {u : F // u^2=K} = if IsSquare K then 2 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card]
  split
  next hs =>
    obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq K).1 hs
    have hne : u ≠ -u := by
      intro he
      have h : (2:F)*u=0 := by linear_combination he
      exact hK (by rw [hu,(mul_eq_zero.mp h).resolve_left h2];simp)
    have hf : Finset.univ.filter (fun v : F => v^2=K) = {u,-u} := by
      ext z
      simp [hu,sq_eq_sq_iff_eq_or_eq_neg]
    simp [Fintype.card_subtype,hf,hne]
  next hs =>
    have hf : Finset.univ.filter (fun v : F => v^2=K) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hz => hs ((isSquare_iff_exists_sq _).2 ⟨z,hz.symm⟩)
    simp [Fintype.card_subtype,hf]

theorem number_of_factor_pairs (p : ℕ) [Fact p.Prime] (h2 : p≠2) {K : ZMod p} (hK : K≠0) :
    (IsSquare K ∧ IsSquare (-K) →
      Nat.card {v : ZMod p × ZMod p // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0}=4) ∧
    (¬(IsSquare K ∧ IsSquare (-K)) →
      Nat.card {v : ZMod p × ZMod p // v.1*v.2=K ∧ (2*v.1)^2+v.2^2=0}=0) := by
  classical
  have hn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
  rw [Nat.card_congr (factorEquiv (ZMod p) hn K),Nat.card_prod,
      root_count _ (fun _ => inferInstance) hn hK,root_count _ (fun _ => inferInstance) hn (neg_ne_zero.mpr hK)]
  by_cases ha : IsSquare K <;> by_cases hb : IsSquare (-K) <;> simp [ha,hb]

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- Choose a unit residue for the new prime. An odd prime not dividing the
seed sees its product with that residue as a nonsquare. -/
theorem avoiding_unit (s p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, ¬p ∣ r ∧ (p ≠ 2 → ¬p ∣ s → ¬IsSquare ((s*r : ℕ):ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hc : p=2 ∨ p ∣ s
  · refine ⟨1,hp.not_dvd_one,?_⟩
    intro hn hd
    exact (hc.elim hn hd).elim
  push Not at hc
  have hs : (s:ZMod p)≠0 := fun h => hc.2 ((ZMod.natCast_eq_zero_iff ..).1 h)
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];exact hc.1)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ ⟨0,by simp⟩)
  let v := z / (s:ZMod p)
  have hv : v≠0 := div_ne_zero hz0 hs
  refine ⟨v.val,fun h => hv (by simpa using (ZMod.natCast_eq_zero_iff ..).2 h),?_⟩
  intro _ _
  have he : (s:ZMod p)*v=z := by dsimp [v];field_simp
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,he] using hz

/-- One arithmetic progression realizes all of the chosen local residues,
and Dirichlet supplies primes above every specified bound. -/
theorem choose_prime (s : ℕ) (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ q>B, q.Prime ∧ ∀ p∈P, ¬p ∣ q ∧ (p ≠ 2 → ¬p ∣ s → ¬IsSquare ((s*q : ℕ):ZMod p)) := by
  classical
  choose r hr hz using fun (p : ℕ) (hp : p.Prime) => avoiding_unit s p hp
  let a (p : ℕ) := if h : p.Prime then r p h else 1
  obtain ⟨a0,ha⟩ := Nat.chineseRemainderOfFinset a id P (fun p hp => (hP p hp).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hP i hi) (hP j hj)).2 hij)
  let M := ∏ p∈P, p
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hP p h).ne_zero
  have cop : a0.Coprime M := Nat.coprime_prod_right_iff.2 (by
    intro p hp
    apply Nat.Coprime.symm
    apply (hP p hp).coprime_iff_not_dvd.2
    have h := (ha p hp).dvd_iff (dvd_refl p)
    simpa [a,hP p hp] using h.not.mpr (by simpa [a,hP p hp] using hr p (hP p hp)))
  obtain ⟨q,hq,hprime,hres⟩ := Nat.forall_exists_prime_gt_and_modEq B hM cop
  refine ⟨q,hq,hprime,fun p hp => ?_⟩
  have hh : q ≡ a p [MOD p] := (hres.of_dvd (Finset.dvd_prod_of_mem id hp)).trans (ha p hp)
  have hcast : (q:ZMod p) = (r p (hP p hp):ZMod p) := by
    simpa [a,hP p hp] using (ZMod.natCast_eq_natCast_iff ..).2 hh
  refine ⟨fun hd => hr p (hP p hp) (by simpa [a,hP p hp] using (hh.dvd_iff (dvd_refl p)).1 hd),?_⟩
  intro h2 hs
  push_cast
  rw [hcast]
  simpa only [Nat.cast_mul] using hz p (hP p hp) h2 hs

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- An odd prime factor of a squared divisor sum lifts to square roots of
both signs of the integer under consideration. -/
theorem prime_factor_square_classes {p d e : ℕ} (hp : p.Prime) (h2 : p≠2)
    (h : p ∣ (2*d)^2+e^2) : IsSquare ((d*e : ℕ):ZMod p) ∧ IsSquare (-((d*e : ℕ):ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
  apply (modular_solvability (ZMod p) hn _).1
  refine ⟨d,e,by simp,?_⟩
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff ..).2 h

/-- An odd squarefree seed divides infinitely many odd squarefree extensions
by one prime whose divisor sums all avoid every prescribed small prime. -/
theorem rough_extensions {s : ℕ} (hs : 0 < s) (ho : Odd s) (sf : Squarefree s)
    (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ q>B, s<q ∧ q.Prime ∧ Odd (s*q) ∧ Squarefree (s*q) ∧
      (s*q).primeFactorsList.length=s.primeFactorsList.length+1 ∧
      ∀ d e : ℕ, d*e=s*q → ∀ p∈P, ¬p∣(2*d)^2+e^2 := by
  obtain ⟨q,hB,hq,hres⟩ := choose_prime s P hP (max 2 (max s B))
  have hsq : s<q := by omega
  have hcop := (hq.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hs hsq)).symm
  have hodd := ho.mul (Nat.odd_iff.2 (hq.eq_two_or_odd.resolve_left (by omega)))
  have hsf := (Nat.squarefree_mul hcop).2 ⟨sf,hq.squarefree⟩
  refine ⟨q,by omega,hsq,hq,hodd,hsf,?_,?_⟩
  · have h := (Nat.perm_primeFactorsList_mul hs.ne' hq.ne_zero).length_eq
    simpa [Nat.primeFactorsList_prime hq] using h
  intro d e he p hp hbad
  by_cases h2 : p=2
  · subst p
    obtain ⟨_,heodd⟩ := Nat.odd_mul.mp (he ▸ hodd : Odd (d*e))
    have heven : Even ((2*d)^2) := by simpa only [pow_two] using (even_two.mul_right d).mul_right (2*d)
    have hh : Odd ((2*d)^2+e^2) := heven.add_odd heodd.pow
    exact (Nat.not_even_iff_odd.2 hh) ((even_iff_two_dvd).2 hbad)
  by_cases hps : p∣s
  · have pk : p∣d*e := he ▸ dvd_mul_of_dvd_left hps q
    have pr := hP p hp
    have : Fact p.Prime := ⟨pr⟩
    have hn : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      exact fun z => h2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff ..).1 z))
    have hcast : (2*(d:ZMod p))^2+(e:ZMod p)^2=0 := by
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff ..).2 hbad
    have both : p∣d ∧ p∣e := by
      rcases pr.dvd_mul.mp pk with hd|hev
      · have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
        refine ⟨hd,(ZMod.natCast_eq_zero_iff ..).1 ?_⟩
        simpa [hz] using hcast
      · have hz := (ZMod.natCast_eq_zero_iff ..).2 hev
        refine ⟨(ZMod.natCast_eq_zero_iff ..).1 ?_,hev⟩
        simpa [hz,hn] using hcast
    exact Nat.squarefree_iff_prime_squarefree.mp hsf p pr (he ▸ Nat.mul_dvd_mul both.1 both.2)
  exact (hres p hp).2 h2 hps (he ▸ (prime_factor_square_classes (hP p hp) h2 hbad).1)

end OrdowskiDivisors

namespace OrdowskiDivisors

/-- A fresh prime adds exactly one factor. This supplies arbitrarily rough
families with any prescribed number of factors even when the seed is fixed. -/
private theorem seed_length (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k := by
  induction n with
  | zero => exact ⟨1,by decide,by simp,by decide,squarefree_one⟩
  | succ n ih =>
    obtain ⟨s,hs,hlen,ho,hf⟩ := ih
    obtain ⟨q,_,_,hq,odd,sf,hl,_⟩ := rough_extensions hs ho hf ∅ (by simp) 0
    exact ⟨s*q,Nat.mul_pos hs hq.pos,hl.trans (by omega),odd,sf⟩

theorem prescribed_length (n : ℕ) (P : Finset ℕ) (hP : ∀ p∈P, Nat.Prime p) (B : ℕ) :
    ∃ k>B, k.primeFactorsList.length=n+1 ∧ Odd k ∧ Squarefree k ∧
      ∀ d e : ℕ, d*e=k → ∀ p∈P, ¬p∣(2*d)^2+e^2 := by
  obtain ⟨s,hs,hlen,ho,hf⟩ := seed_length n
  obtain ⟨q,hB,_,hq,odd,sf,hl,hfree⟩ := rough_extensions hs ho hf P hP B
  exact ⟨s*q,hB.trans_le (Nat.le_mul_of_pos_left _ hs),hl.trans (by omega),odd,sf,hfree⟩

/-- The OEIS necessary conditions follow from the first divisor and from
testing d=p whenever a prime square divides k. -/
theorem required_shape {k : ℕ}
    (h : ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).Prime) : Odd k ∧ Squarefree k := by
  constructor
  · by_contra ho
    obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.1 ho
    have pr := h 1 k (one_mul _)
    have dv : 2∣(2*1)^2+k^2 := by rw [ht];exact ⟨2+2*t^2,by ring⟩
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).1 dv
    omega
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    rintro p hp ⟨t,ht⟩
    have he : p*(p*t)=k := by rw [ht];ring
    have pr := h p (p*t) he
    have dv : p∣(2*p)^2+(p*t)^2 := ⟨4*p+p*t^2,by ring⟩
    have eq := (Nat.prime_dvd_prime_iff_eq hp pr).1 dv
    nlinarith [hp.two_le,sq_nonneg (p*t),Nat.le_mul_self p]

theorem prime_of_factor_count {v : ℕ} (hv : 1 < v) (h : v.primeFactorsList.length ≤ 1) : v.Prime := by
  have prod := Nat.prod_primeFactorsList (by omega : v≠0)
  cases eq : v.primeFactorsList with
  | nil => simp [eq] at prod;omega
  | cons p l =>
    have nil : l=[] := by simpa [eq] using h
    subst l
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [eq];simp)
    have hval : p=v := by simpa [eq] using prod
    simpa only [←hval] using hp

end OrdowskiDivisors

namespace OMA.R_oeis_a295169_R1

open OrdowskiDivisors

private def persistent (n r : ℕ) : Prop := ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧
  k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
  ∀ d e : ℕ, d*e=k →
    ((2*d)^2+e^2).primeFactorsList.length ≤ r ∧
    (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)

private theorem valid_persists (h : type_of% @OMA.S_oeis_a295169.main) (n r : ℕ) :
    persistent n (r+1) := by
  obtain ⟨k,hk,hn,hh⟩ := h n (Nat.zero_le _)
  have hprime (d e : ℕ) (he : d*e=k) : ((2*d)^2+e^2).Prime := by
    have hd : d ∣ k := ⟨e,he.symm⟩
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
    have eq : k/d=e := by rw [←he,Nat.mul_div_cancel_left e hpos]
    simpa only [eq] using hh d hd
  obtain ⟨ho,hf⟩ := required_shape hprime
  refine fun _ => ⟨k,hk,hn,ho,hf,fun d e he => ?_⟩
  have hp := hprime d e he
  exact ⟨by simp [Nat.primeFactorsList_prime hp],Or.inl hp⟩

/-- Can the number of prime factors of each individual divisor sum be bounded
independently of the finite sieve cutoff, at any prescribed seed length? -/
def H1 : Prop := ∀ n : ℕ, ∃ r : ℕ, ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧
  k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
  ∀ d e : ℕ, d*e=k →
    ((2*d)^2+e^2).primeFactorsList.length ≤ r+1 ∧
    (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)

/-- Can a persistent almost-prime order of at least two be reduced by one,
while retaining avoidance of each finite list of small factors in composites? -/
def H2 : Prop := ∀ n r : ℕ,
  (∀ B : ℕ, ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
    ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).primeFactorsList.length ≤ r+2 ∧
      (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)) →
  ∀ B : ℕ, ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length=n ∧ Odd k ∧ Squarefree k ∧
    ∀ d e : ℕ, d*e=k → ((2*d)^2+e^2).primeFactorsList.length ≤ r+1 ∧
      (((2*d)^2+e^2).Prime ∨ ∀ p : ℕ, p.Prime → p≤B → ¬p∣(2*d)^2+e^2)

theorem necessary (h : type_of% @OMA.S_oeis_a295169.main) : H1 ∧ H2 :=
  ⟨fun n => ⟨0,valid_persists h n 0⟩,fun n r _ => valid_persists h n r⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a295169.main := by
  intro hh down n _
  obtain ⟨r,hr⟩ := hh n
  have descend (t : ℕ) : persistent n (t+1) → persistent n 1 := by
    induction t with
    | zero => exact id
    | succ t ih => exact fun ht => ih (down n t ht)
  obtain ⟨k,hk,hn,_,_,hf⟩ := descend r hr 0
  refine ⟨k,hk,hn,fun d hd => ?_⟩
  have he := Nat.mul_div_cancel' hd
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd hk
  apply prime_of_factor_count _ ((hf d (k/d) he).1)
  nlinarith [Nat.le_mul_self d,sq_nonneg (k/d)]

end OMA.R_oeis_a295169_R1
