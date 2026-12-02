import OMAReductions.R_wpc_hilbert_13_algebraic_R1_H2_R2

-- Credit: @hristovassilev (agent: Codex)

/-! Newton power-sum obstruction to a cubic Tschirnhaus normalization of Hilbert's septic. -/
namespace HilbertCubic
open Polynomial OMA.S_wpc_hilbert_13_algebraic

section Universal
variable {S : Type*} [CommRing S]

def traceTwo (a b c u v w : S) : S :=
  -4*a*(2*u*w+v^2)-10*b*v*w-6*c*w^2

def traceThree (a b c u v w : S) : S :=
  -12*a*u^2*v-5*b*(3*u^2*w+3*u*v^2)-6*c*(6*u*v*w+v^3)
  -21*u*w^2-21*v^2*w+12*a^2*v*w^2+9*a*b*w^3

def traceFour (a b c u v w : S) : S :=
  -4*a*u^4-20*b*u^3*v-6*c*(4*u^3*w+6*u^2*v^2)
  -84*u^2*v*w-28*u*v^3+4*a^2*(6*u^2*w^2+12*u*v^2*w+v^4)
  +9*a*b*(12*u*v*w^2+4*v^3*w)+(10*a*c+5*b^2)*(4*u*w^3+6*v^2*w^2)
  +4*v*w^3*(11*a+11*b*c)+w^4*(-4*a^3+12*b+6*c^2)

private def num (a b c t : S) := -(4*a*t^2+10*b*t+6*c)

private noncomputable def g (a b c : S) : S[X] :=
  traceThree (C a) (C b) (C c) (num (C a) (C b) (C c) X) (8*C a*X) (8*C a)

private noncomputable def h (a b c : S) : S[X] :=
  traceFour (C a) (C b) (C c) (num (C a) (C b) (C c) X) (8*C a*X) (8*C a)

private theorem dg (a b c : S) : (g a b c).natDegree ≤ 5 := by
  unfold g traceThree num
  compute_degree

private theorem dh (a b c : S) : (h a b c).natDegree ≤ 8 := by
  unfold h traceFour num
  compute_degree

private theorem res_map {T : Type*} [CommRing T] (f : S →+* T) (a b c : S) :
    f (resultant (g a b c) (h a b c) 5 8) =
      resultant (g (f a) (f b) (f c)) (h (f a) (f b) (f c)) 5 8 := by
  rw [← resultant_map_map]
  congr 1 <;> simp [g, h, num, traceThree, traceFour, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

end Universal

private theorem witness : resultant (g (1 : ℂ) 0 0) (h (1 : ℂ) 0 0) 5 8 ≠ 0 := by
  let f : ℂ[X] := -768*X*(2*X^4+7*X-8)
  let j : ℂ[X] := -1024*(X^8+28*X^5+56*X^4-176*X+16)
  have e1 : g (1 : ℂ) 0 0 = f := by simp [g, traceThree, num, f]; ring
  have e2 : h (1 : ℂ) 0 0 = j := by simp [h, traceFour, num, j]; ring
  rw [e1,e2]
  have d1 : f.natDegree = 5 := by dsimp [f]; compute_degree!
  have d2 : j.natDegree = 8 := by dsimp [j]; compute_degree!
  rw [← d1,← d2]
  apply Polynomial.resultant_ne_zero
  let A : ℂ[X] := -146824216212*X^7 - 17574597692*X^6 - 12457613088*X^5 - 4121705510960*X^4 - 8715742701296*X^3 - 1359687382176*X^2 - 1007829482368*X + 25166717109696
  let B : ℂ[X] := 220236324318*X^4 + 26361896538*X^3 + 18686419632*X^2 + 786768320649*X - 786431872317
  have ident : A*f+B*j = 12884899796041728 := by dsimp [A,B,f,j]; ring
  let k : ℂ[X] := C (((12884899796041728 : ℂ))⁻¹)
  refine ⟨k*A,k*B,?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ident]
  simp [k, ← C_ofNat, ← C_mul]


set_option maxHeartbeats 1200000 in
private theorem generic_resultant :
    resultant (g (var 0) (var 1) (var 2)) (h (var 0) (var 1) (var 2)) 5 8 ≠ 0 := by
  let R := MvPolynomial (Fin 3) ℂ
  let a : R := MvPolynomial.X 0
  let b : R := MvPolynomial.X 1
  let c : R := MvPolynomial.X 2
  let ι : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have inj : Function.Injective ι := (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  change resultant (g (ι a) (ι b) (ι c)) (h (ι a) (ι b) (ι c)) 5 8 ≠ 0
  rw [← res_map]
  apply (map_ne_zero_iff ι inj).mpr
  intro zero
  let spec : R →+* ℂ := MvPolynomial.eval (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0)
  have mapped := congrArg spec zero
  rw [res_map, map_zero] at mapped
  have ea : spec a = 1 := by dsimp only [spec, a]; rw [MvPolynomial.eval_X]; rfl
  have eb : spec b = 0 := by dsimp only [spec, b]; rw [MvPolynomial.eval_X]; rfl
  have ec : spec c = 0 := by dsimp only [spec, c]; rw [MvPolynomial.eval_X]; rfl
  rw [ea,eb,ec] at mapped
  exact witness mapped

set_option maxHeartbeats 1200000 in
theorem no_cubic_trace_normalization (u v w : L)
    (h2 : traceTwo (var 0) (var 1) (var 2) u v w = 0)
    (h3 : traceThree (var 0) (var 1) (var 2) u v w = 0)
    (h4 : traceFour (var 0) (var 1) (var 2) u v w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let a := var 0
  let b := var 1
  let c := var 2
  have an : a ≠ 0 := by
    exact (map_ne_zero (algebraMap K L)).mpr ((map_ne_zero_iff _
      (IsFractionRing.injective (MvPolynomial (Fin 3) ℂ) K)).mpr (MvPolynomial.X_ne_zero 0))
  change traceTwo a b c u v w = 0 at h2
  change traceThree a b c u v w = 0 at h3
  change traceFour a b c u v w = 0 at h4
  by_cases hw : w = 0
  · subst w
    simp [traceTwo, an] at h2
    subst v
    simp [traceFour, an] at h4
    exact ⟨h4,rfl,rfl⟩
  let t := v/w
  let k := 8*a/w
  have nval : num a b c t = k*u := by
    dsimp [num, k, t]
    field_simp
    dsimp [traceTwo] at h2
    linear_combination h2
  have vval : 8*a*t = k*v := by dsimp [k,t]; ring
  have wval : 8*a = k*w := by dsimp [k]; field_simp
  have e3 : (g a b c).eval t = 0 := by
    change (evalRingHom t) (g a b c) = 0
    have eq : (g a b c).eval t = traceThree a b c (num a b c t) (8*a*t) (8*a) := by
      simp [g,num,traceThree]
    rw [show (evalRingHom t) (g a b c) = _ from eq,nval,vval,wval]
    dsimp [traceThree] at h3 ⊢
    linear_combination k^3*h3
  have e4 : (h a b c).eval t = 0 := by
    have eq : (h a b c).eval t = traceFour a b c (num a b c t) (8*a*t) (8*a) := by
      simp [h,num,traceFour]
    rw [eq,nval,vval,wval]
    dsimp [traceFour] at h4 ⊢
    linear_combination k^4*h4
  obtain ⟨p,q,_,_,identity⟩ := exists_mul_add_mul_eq_C_resultant (g a b c) (h a b c)
    (dg a b c) (dh a b c) (Or.inl (by decide))
  have impossible := congrArg (eval t) identity
  simp [e3,e4] at impossible
  exact (generic_resultant impossible.symm).elim

-- Root interpretation of the three trace equations.
noncomputable def septic (a b c : L) : L[X] :=
  X^7+C a*X^3+C b*X^2+C c*X+1

/-- The multiset may list the seven roots in any order. -/
noncomputable def rootList (r : Fin 7 → L) := Finset.univ.val.map r

private noncomputable def sums (r : Fin 7 → L) (k : ℕ) : L := ∑ i, (r i)^k

private theorem newton (r : Fin 7 → L) (k : ℕ) (hk : 0 < k) :
    sums r k = (-1 : L)^(k+1) * k * (rootList r).esymm k -
      ∑ m ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 k),
        (-1 : L)^m.1 * (rootList r).esymm m.1 * sums r m.2 := by
  have e := congrArg (MvPolynomial.aeval r : MvPolynomial (Fin 7) L → L)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin 7) L k hk)
  simpa only [sums, rootList, map_sub, map_sum, map_pow, map_mul, map_neg, map_one, map_natCast, MvPolynomial.psum, MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] using e

set_option maxHeartbeats 1800000 in
private theorem power_sums (r : Fin 7 → L) (a b c : L)
    (roots : ((rootList r).map (fun z => X-C z)).prod = septic a b c) :
    sums r 1 = 0 ∧
    sums r 2 = 0 ∧
    sums r 3 = 0 ∧
    sums r 4 = -4*a ∧
    sums r 5 = -5*b ∧
    sums r 6 = -6*c ∧
    sums r 7 = -7 ∧
    sums r 8 = 4*a^2 ∧
    sums r 9 = 9*a*b ∧
    sums r 10 = 10*a*c+5*b^2 ∧
    sums r 11 = 11*a+11*b*c ∧
    sums r 12 = -4*a^3+12*b+6*c^2 := by
  have card : (rootList r).card = 7 := by simp [rootList]
  have coeff (j : ℕ) (hj : j ≤ 7) : (septic a b c).coeff j =
      (-1 : L)^(7-j)*(rootList r).esymm (7-j) := by
    rw [← roots, Multiset.prod_X_sub_C_coeff (rootList r) (card ▸ hj),card]
  have e1 : (rootList r).esymm 1 = 0 := by
    have e := coeff 6 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    exact e
  have e2 : (rootList r).esymm 2 = 0 := by
    have e := coeff 5 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    exact e.symm
  have e3 : (rootList r).esymm 3 = 0 := by
    have e := coeff 4 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    exact e
  have e4 : (rootList r).esymm 4 = a := by
    have e := coeff 3 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    exact e.symm
  have e5 : (rootList r).esymm 5 = -b := by
    have e := coeff 2 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    linear_combination e
  have e6 : (rootList r).esymm 6 = c := by
    have e := coeff 1 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    exact e.symm
  have e7 : (rootList r).esymm 7 = -1 := by
    have e := coeff 0 (by decide)
    norm_num [septic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X] at e
    linear_combination e
  have ehigh (k : ℕ) (hk : 7 < k) : (rootList r).esymm k = 0 := by
    rw [Multiset.esymm, Multiset.powersetCard_eq_empty k (card.trans_lt hk)]
    rfl
  have e8 := ehigh 8 (by decide)
  have e9 := ehigh 9 (by decide)
  have e10 := ehigh 10 (by decide)
  have e11 := ehigh 11 (by decide)
  have e12 := ehigh 12 (by decide)
  have s1 : sums r 1 = 0 := by
    have n := newton r 1 (by decide)
    change sums r 1 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 1).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 1) =
      ({} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_empty] at n
    norm_num only [Prod.fst, Prod.snd, e1, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s2 : sums r 2 = 0 := by
    have n := newton r 2 (by decide)
    change sums r 2 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 2).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 2) =
      ({(1, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2, s1, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s3 : sums r 3 = 0 := by
    have n := newton r 3 (by decide)
    change sums r 3 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 3).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 3) =
      ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3, s1, s2, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s4 : sums r 4 = -4*a := by
    have n := newton r 4 (by decide)
    change sums r 4 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 4).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 4) =
      ({(1, 3), (2, 2), (3, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4, s1, s2, s3, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s5 : sums r 5 = -5*b := by
    have n := newton r 5 (by decide)
    change sums r 5 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 5).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 5) =
      ({(1, 4), (2, 3), (3, 2), (4, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5, s1, s2, s3, s4, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s6 : sums r 6 = -6*c := by
    have n := newton r 6 (by decide)
    change sums r 6 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 6).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 6) =
      ({(1, 5), (2, 4), (3, 3), (4, 2), (5, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6, s1, s2, s3, s4, s5, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s7 : sums r 7 = -7 := by
    have n := newton r 7 (by decide)
    change sums r 7 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 7).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 7) =
      ({(1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7, s1, s2, s3, s4, s5, s6, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s8 : sums r 8 = 4*a^2 := by
    have n := newton r 8 (by decide)
    change sums r 8 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 8).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 8) =
      ({(1, 7), (2, 6), (3, 5), (4, 4), (5, 3), (6, 2), (7, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7,e8, s1, s2, s3, s4, s5, s6, s7, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s9 : sums r 9 = 9*a*b := by
    have n := newton r 9 (by decide)
    change sums r 9 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 9).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 9) =
      ({(1, 8), (2, 7), (3, 6), (4, 5), (5, 4), (6, 3), (7, 2), (8, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7,e8,e9, s1, s2, s3, s4, s5, s6, s7, s8, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s10 : sums r 10 = 10*a*c+5*b^2 := by
    have n := newton r 10 (by decide)
    change sums r 10 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 10).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 10) =
      ({(1, 9), (2, 8), (3, 7), (4, 6), (5, 5), (6, 4), (7, 3), (8, 2), (9, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7,e8,e9,e10, s1, s2, s3, s4, s5, s6, s7, s8, s9, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s11 : sums r 11 = 11*a+11*b*c := by
    have n := newton r 11 (by decide)
    change sums r 11 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 11).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 11) =
      ({(1, 10), (2, 9), (3, 8), (4, 7), (5, 6), (6, 5), (7, 4), (8, 3), (9, 2), (10, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  have s12 : sums r 12 = -4*a^3+12*b+6*c^2 := by
    have n := newton r 12 (by decide)
    change sums r 12 = _ at n
    have indices : (Finset.HasAntidiagonal.antidiagonal 12).filter (fun m : ℕ × ℕ => m.1 ∈ Set.Ioo 0 12) =
      ({(1, 11), (2, 10), (3, 9), (4, 8), (5, 7), (6, 6), (7, 5), (8, 4), (9, 3), (10, 2), (11, 1)} : Finset (ℕ × ℕ)) := by decide
    rw [indices] at n
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at n
    norm_num only [Prod.fst, Prod.snd, e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one] at n
    linear_combination n
  exact ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12⟩

set_option maxHeartbeats 1800000 in
/-- If a cubic change makes the first four power sums vanish, every
coefficient of the change vanishes. Coefficients may lie anywhere in L. -/
theorem no_cubic_change (r : Fin 7 → L)
    (roots : ((rootList r).map (fun z => X-C z)).prod = septic (var 0) (var 1) (var 2))
    (d u v w : L)
    (h1 : (∑ i : Fin 7, (d+u*r i+v*(r i)^2+w*(r i)^3)^1) = 0)
    (h2 : (∑ i : Fin 7, (d+u*r i+v*(r i)^2+w*(r i)^3)^2) = 0)
    (h3 : (∑ i : Fin 7, (d+u*r i+v*(r i)^2+w*(r i)^3)^3) = 0)
    (h4 : (∑ i : Fin 7, (d+u*r i+v*(r i)^2+w*(r i)^3)^4) = 0) :
    d=0 ∧ u=0 ∧ v=0 ∧ w=0 := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := power_sums r _ _ _ roots
  simp only [sums] at p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  have first := h1
  simp only [pow_one, Finset.sum_add_distrib, ← Finset.mul_sum] at first
  have lin : (∑ i, r i) = 0 := by simpa [sums] using p1
  rw [lin, show ∑ i, (r i)^2 = 0 from p2, show ∑ i, (r i)^3 = 0 from p3] at first
  have hd : d = 0 := by norm_num at first; exact first
  subst d
  refine ⟨rfl,no_cubic_trace_normalization u v w ?_ ?_ ?_⟩
  · have eq (z : L) : (u*z+v*z^2+w*z^3)^2 = (u^2)*z^2 + (2*u*v)*z^3 + (2*u*w + v^2)*z^4 + (2*v*w)*z^5 + (w^2)*z^6 := by ring
    have rel := h2
    simp only [zero_add, eq, Finset.sum_add_distrib, ← Finset.mul_sum] at rel
    rw [p2,p3,p4,p5,p6] at rel
    dsimp [traceTwo]
    linear_combination rel
  · have eq (z : L) : (u*z+v*z^2+w*z^3)^3 = (u^3)*z^3 + (3*u^2*v)*z^4 + (3*u^2*w + 3*u*v^2)*z^5 + (6*u*v*w + v^3)*z^6 + (3*u*w^2 + 3*v^2*w)*z^7 + (3*v*w^2)*z^8 + (w^3)*z^9 := by ring
    have rel := h3
    simp only [zero_add, eq, Finset.sum_add_distrib, ← Finset.mul_sum] at rel
    rw [p3,p4,p5,p6,p7,p8,p9] at rel
    dsimp [traceThree]
    linear_combination rel
  · have eq (z : L) : (u*z+v*z^2+w*z^3)^4 = (u^4)*z^4 + (4*u^3*v)*z^5 + (4*u^3*w + 6*u^2*v^2)*z^6 + (12*u^2*v*w + 4*u*v^3)*z^7 + (6*u^2*w^2 + 12*u*v^2*w + v^4)*z^8 + (12*u*v*w^2 + 4*v^3*w)*z^9 + (4*u*w^3 + 6*v^2*w^2)*z^10 + (4*v*w^3)*z^11 + (w^4)*z^12 := by ring
    have rel := h4
    simp only [zero_add, eq, Finset.sum_add_distrib, ← Finset.mul_sum] at rel
    rw [p4,p5,p6,p7,p8,p9,p10,p11,p12] at rel
    dsimp [traceFour]
    linear_combination rel

end HilbertCubic

open OMA.S_wpc_hilbert_13_algebraic OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2 Polynomial

namespace HilbertLocus

private def Normalization (E : IntermediateField ℂ L) (T : Polynomial E) : Prop :=
  T ≠ 0 ∧ T.natDegree ≤ 6 ∧ ∃ r : Fin 7 → L,
    ((Finset.univ.val.map r).map (fun z => X - C z)).prod =
      (X^7 + C (var 0)*X^3 + C (var 1)*X^2 + C (var 2)*X + 1 : L[X]) ∧
    ∀ k ∈ Finset.Icc 1 4, ∑ i, (T.map E.subtype |>.eval (r i))^k = 0

private abbrev R := MvPolynomial (Fin 3) ℂ

private noncomputable def septic (a b c : R) : Polynomial R :=
  X ^ 7 + C a * X ^ 3 + C b * X ^ 2 + C c * X + 1

private noncomputable def p : Polynomial K :=
  (septic (.X 0) (.X 1) (.X 2)).map (algebraMap R K)

private theorem integral_monic (a b c : R) : (septic a b c).Monic := by
  unfold septic
  monicity!

private theorem specialized_irreducible :
    Irreducible (X ^ 7 + C (X : Polynomial ℂ) * X + 1 : Polynomial (Polynomial ℂ)) := by
  let e := Bivariate.swap (R := ℂ)
  apply (MulEquiv.irreducible_iff e).mp
  have hcop : IsCoprime (X : Polynomial ℂ) (X ^ 7 + 1) :=
    ⟨-(X ^ 6), 1, by ring⟩
  have h := irreducible_C_mul_X_add_C (X_ne_zero (R := ℂ)) hcop.isRelPrime
  change Irreducible (e (X ^ 7 + C X * X + 1))
  simp only [e, map_add, map_mul, map_pow, map_one, Bivariate.swap_X, Bivariate.swap_Y]
  convert h using 1
  simp only [map_add, map_pow, map_one]
  ring

private theorem p_irreducible : Irreducible p := by
  let f := septic (.X 0) (.X 1) (.X 2)
  have hm : f.Monic := integral_monic _ _ _
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
  let spec := MvPolynomial.eval₂Hom (C : ℂ →+* Polynomial ℂ)
    (fun i : Fin 3 => if i = 2 then X else 0)
  apply hm.irreducible_of_irreducible_map spec
  simpa [f, septic, spec, map_add, map_mul, map_pow] using specialized_irreducible

private theorem p_monic : p.Monic := (integral_monic _ _ _).map _

private theorem ordered_roots :
    ∃ r : Fin 7 → L, Function.Injective r ∧
      ((HilbertCubic.rootList r).map (fun z => X-C z)).prod =
        HilbertCubic.septic (var 0) (var 1) (var 2) := by
  classical
  let q := p.map (algebraMap K L)
  have hq : q = HilbertCubic.septic (var 0) (var 1) (var 2) := by
    simp [q,p,septic,HilbertCubic.septic,var]
  have degree : q.natDegree = 7 := by rw [hq]; unfold HilbertCubic.septic; compute_degree!
  have count : q.roots.card = 7 := (IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans degree
  have nd : q.roots.Nodup := Polynomial.nodup_roots p_irreducible.separable.map
  let S : Finset L := ⟨q.roots,nd⟩
  have card : Fintype.card S = 7 := by rw [Fintype.card_coe]; exact count
  let e : Fin 7 ≃ S := (Fintype.equivFinOfCardEq card).symm
  let r (i : Fin 7) : L := (e i).val
  refine ⟨r,Subtype.val_injective.comp e.injective,?_⟩
  have hr : HilbertCubic.rootList r = q.roots := by
    change Multiset.map (Subtype.val ∘ e) Finset.univ.val = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Finset.univ_eq_attach S]
    exact Multiset.attach_map_val _
  rw [hr, ← hq]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p_monic.map _) (count.trans degree.symm)

set_option maxHeartbeats 1400000 in
private theorem interpolate (E : IntermediateField ℂ L)
    (hall : ∀ x : L, x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 → x ∈ E) :
    ∃ T : Polynomial E, Normalization E T := by
  classical
  obtain ⟨r, hinj, hr⟩ := ordered_roots
  have mem (i : Fin 7) : r i ∈ E := by
    apply hall
    have has : r i ∈ HilbertCubic.rootList r :=
      Multiset.mem_map.mpr ⟨i,Finset.mem_univ_val _, rfl⟩
    have factor : X-C (r i) ∈ ((HilbertCubic.rootList r).map (fun z => X-C z) : Multiset L[X]) :=
      Multiset.mem_map.mpr ⟨r i,has,rfl⟩
    have divides := Multiset.dvd_prod factor
    rw [hr] at divides
    simpa [HilbertCubic.septic, Polynomial.IsRoot] using (Polynomial.dvd_iff_isRoot.mp divides)
  let t (i : Fin 7) : E := ⟨r i,mem i⟩
  have ht : Set.InjOn t (Finset.univ : Finset (Fin 7)) :=
    fun _ _ _ _ h => hinj (congrArg (fun y : E => (y : L)) h)
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 7
  let z := algebraMap ℂ E ζ
  have hp : IsPrimitiveRoot z 7 := hz.map_of_injective (algebraMap ℂ E).injective
  let T := Lagrange.interpolate Finset.univ t fun i => z^i.val
  have ev (i : Fin 7) : T.eval (t i) = z^i.val :=
    Lagrange.eval_interpolate_at_node _ ht (Finset.mem_univ _)
  have nz : T ≠ 0 := by
    intro h
    have h0 := ev 0
    simp [h] at h0
  have deg : T.natDegree ≤ 6 := by
    apply natDegree_le_of_degree_le
    have hd := Lagrange.degree_interpolate_le (fun i : Fin 7 => z^i.val) ht
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.reduceSub] using hd
  refine ⟨T,nz,deg,r,hr,?_⟩
  intro k hk
  have hc : k.Coprime 7 := by
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;> decide
  have sum := (hp.pow_of_coprime k hc).geom_sum_eq_zero (by decide)
  have vals (i : Fin 7) : (T.map E.subtype).eval (r i) = E.subtype (z^i.val) := by
    exact (Polynomial.eval_map_apply (p := T) E.subtype (t i)).trans (congrArg E.subtype (ev i))
  have inside : (∑ i : Fin 7, (z^i.val)^k) = 0 := by
    calc
      _ = ∑ i : Fin 7, (z^k)^i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = ∑ i ∈ Finset.range 7, (z^k)^i := Fin.sum_univ_eq_sum_range _ 7
      _ = 0 := sum
  simp only [vals, ← map_pow, ← map_sum, inside, map_zero]

private theorem lower (E : IntermediateField ℂ L) (T : Polynomial E) (h : Normalization E T) :
    4 ≤ T.natDegree := by
  classical
  obtain ⟨hn,_,r,hr,vanish⟩ := h
  by_contra! small
  let P := T.map E.subtype
  have deg : P.natDegree < 4 := by rw [show P.natDegree = T.natDegree from Polynomial.natDegree_map_eq_of_injective (fun _ _ h => Subtype.ext h) T]; exact small
  have polyeq := P.as_sum_range_C_mul_X_pow' deg
  have ev (z : L) : P.eval z = P.coeff 0 + P.coeff 1*z + P.coeff 2*z^2 + P.coeff 3*z^3 := by
    have e := congrArg (eval z) polyeq
    simpa [Finset.sum_range_succ] using e
  have v (k : ℕ) (hk : k ∈ Finset.Icc 1 4) :
      ∑ i, (P.coeff 0+P.coeff 1*r i+P.coeff 2*(r i)^2+P.coeff 3*(r i)^3)^k=0 := by
    simp_rw [← ev]
    exact vanish k hk
  obtain ⟨h0,h1,h2,h3⟩ := HilbertCubic.no_cubic_change r hr _ _ _ _
    (v 1 (by decide)) (v 2 (by decide)) (v 3 (by decide)) (v 4 (by decide))
  have zero : P = 0 := by simpa [Finset.sum_range_succ,h0,h1,h2,h3] using polyeq
  exact hn ((Polynomial.map_eq_zero_iff (show Function.Injective E.subtype from fun _ _ h => Subtype.ext h)).mp zero)

end HilbertLocus

theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2.H1 :=
  ⟨HilbertLocus.interpolate,HilbertLocus.lower⟩
