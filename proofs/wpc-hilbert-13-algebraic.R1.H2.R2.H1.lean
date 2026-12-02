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

/-! Two-input construction for the normalized sparse septic. -/

open OMA.S_wpc_hilbert_13_algebraic Polynomial

namespace HilbertSparseSolve

private noncomputable def extendBy (E : IntermediateField ℂ L) (x : L) :=
  E ⊔ IntermediateField.adjoin ℂ ({x} : Set L)

private theorem generator_mem (E : IntermediateField ℂ L) (x : L) :
    x ∈ extendBy E x :=
  (show IntermediateField.adjoin ℂ ({x} : Set L) ≤ extendBy E x from le_sup_right)
    (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton x))

private noncomputable abbrev pair (u v : L) := IntermediateField.adjoin ℂ ({u,v} : Set L)

private theorem left_mem (u v : L) : u ∈ pair u v :=
  IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)

private theorem right_mem (u v : L) : v ∈ pair u v :=
  IntermediateField.subset_adjoin ℂ _ (by simp)

private theorem polynomial_call (E : IntermediateField ℂ L) (u v a b c y : L)
    (hu : u ∈ E) (hv : v ∈ E) (ha : a ∈ pair u v) (hb : b ∈ pair u v) (hc : c ∈ pair u v)
    (eqn : y^7+a*y^2+b*y+c=0) : TwoVariableStep E (extendBy E y) := by
  let A : pair u v := ⟨a,ha⟩
  let B : pair u v := ⟨b,hb⟩
  let D : pair u v := ⟨c,hc⟩
  refine ⟨u,hu,v,hv,y,IsIntegral.isAlgebraic ?_,rfl⟩
  refine ⟨X^7 + C A*X^2 + C B*X + C D, by monicity!, ?_⟩
  simpa [IntermediateField.algebraMap_apply,A,B,D] using eqn

/-- One two-input call and rational field operations suffice for every root
of a sparse septic. If a and b are nonzero, the rational scale b/a makes the
coefficients of Z² and Z equal in the transformed equation. -/
theorem root_in_one_step (E : IntermediateField ℂ L) (a b c y : L)
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (eqn : y^7+a*y^2+b*y+c=0) :
    ∃ G : IntermediateField ℂ L, TwoVariableStep E G ∧ y ∈ G := by
  by_cases a0 : a = 0
  · subst a
    exact ⟨extendBy E y, polynomial_call E b c 0 b c y hb hc (pair b c).zero_mem
      (left_mem _ _) (right_mem _ _) eqn, generator_mem E y⟩
  by_cases b0 : b = 0
  · subst b
    exact ⟨extendBy E y, polynomial_call E a c a 0 c y ha hc (left_mem _ _)
      (pair a c).zero_mem (right_mem _ _) eqn, generator_mem E y⟩
  let s := b/a
  have sn : s ≠ 0 := div_ne_zero b0 a0
  have hs : s ∈ E := E.div_mem hb ha
  let u := a/s^5
  let v := c/s^7
  let z := y/s
  have hu : u ∈ E := E.div_mem ha (pow_mem hs (5 : ℕ))
  have hv : v ∈ E := E.div_mem hc (pow_mem hs (7 : ℕ))
  have hz : z^7+u*z^2+u*z+v=0 := by
    have middle : a/s^5 = b/s^6 := by
      dsimp [s]
      field_simp
    calc
      _ = (y^7+a*y^2+b*y+c)/s^7 := by
        change (y/s)^7+(a/s^5)*(y/s)^2+(a/s^5)*(y/s)+c/s^7 = _
        nth_rw 2 [middle]
        field_simp
      _ = 0 := by rw [eqn,zero_div]
  have step := polynomial_call E u v u u v z hu hv (left_mem _ _)
    (left_mem _ _) (right_mem _ _) hz
  refine ⟨extendBy E z, step, ?_⟩
  have lifts : E ≤ extendBy E z := le_sup_left
  simpa [z,sn] using (extendBy E z).mul_mem (generator_mem E z) (lifts hs)

/-- Convert a reachability certificate to the indexed tower used by the
original problem. -/
theorem composition_of_reach {E : IntermediateField ℂ L} {x : L}
    (reach : Relation.ReflTransGen TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) E)
    (hx : x ∈ E) : IsTwoVariableComposition x := by
  let base := IntermediateField.adjoin ℂ (Set.range var)
  have encode {D : IntermediateField ℂ L} (path : Relation.ReflTransGen TwoVariableStep base D) :
      ∃ (n : ℕ) (F : Fin (n+1) → IntermediateField ℂ L), F 0 = base ∧ F (Fin.last n) = D ∧
      ∀ i : Fin n, TwoVariableStep (F i.castSucc) (F i.succ) := by
    induction path with
    | refl => exact ⟨0,fun _ => base,rfl,rfl,fun i => i.elim0⟩
    | @tail D G _ edge ih =>
      obtain ⟨n,F,first,last,steps⟩ := ih
      refine ⟨n+1, Fin.snoc F G, ?_,?_,?_⟩
      · simpa only [Fin.snoc_apply_zero] using first
      · exact Fin.snoc_last _ _
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, last] using edge
        · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using steps j
  obtain ⟨n,F,hF0,hFl,hF⟩ := encode reach
  exact ⟨n,F,hF0,hF,hFl.symm ▸ hx⟩

end HilbertSparseSolve


open Finset Polynomial
namespace HilbertSimpleImages

/-- Positive multiplicities cannot annihilate the first m power sums on at
most m distinct nonzero values in characteristic zero. -/
theorem many_values {F ι : Type*} [Field F] [CharZero F] [Fintype ι] [DecidableEq F]
    (v : ι → F) (m : ℕ) (some_nonzero : ∃ i, v i ≠ 0)
    (moments : ∀ k ∈ Icc 1 m, ∑ i, (v i)^k = 0) :
    m < ((univ.image v).erase 0).card := by
  classical
  let D := univ.filter (fun i => v i ≠ 0)
  let S := (univ.image v).erase 0
  have mS {i} (hi : i ∈ D) : v i ∈ S :=
    mem_erase.mpr ⟨(mem_filter.mp hi).2,mem_image_of_mem v (mem_univ i)⟩
  by_contra! small
  let q : F[X] := ∏ s ∈ S, (X - C s)
  have degree : q.natDegree = S.card := by simp [q]
  have q0 : q.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [q,eval_prod,eval_sub,eval_X,eval_C,zero_sub,ne_eq,prod_eq_zero_iff,neg_eq_zero]
    exact fun ⟨s,hs,hz⟩ => (ne_of_mem_erase hs) hz
  have nonempty : D.Nonempty := by
    obtain ⟨i,hi⟩ := some_nonzero
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  have sumD (k : ℕ) (hk : k ∈ Icc 1 m) : ∑ i ∈ D, (v i)^k = 0 := by
    rw [← moments k hk]
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hzero : v i = 0 := by simpa [D] using hi
    rw [hzero, zero_pow (by have := (mem_Icc.mp hk).1; omega)]
  have atnode (i : ι) (hi : i ∈ D) : q.eval (v i) = 0 := by
    simp only [q,eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff]
    exact ⟨v i,mS hi,sub_self _⟩
  have weighted (k : ℕ) (hk : k ∈ range (m+1)) (hp : k ≠ 0) :
      (∑ i ∈ D, q.coeff k*(v i)^k) = 0 := by
    rw [← mul_sum, sumD k (mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩), mul_zero]
  have expand : (∑ i ∈ D, q.eval (v i)) =
      ∑ k ∈ range (m+1), ∑ i ∈ D, q.coeff k*(v i)^k := by
    simp_rw [eval_eq_sum_range' (show q.natDegree < m+1 by rw [degree]; exact Nat.lt_succ_of_le small)]
    exact sum_comm
  rw [sum_eq_zero atnode, sum_eq_single 0 weighted (by simp)] at expand
  simp only [pow_zero,mul_one,sum_const,nsmul_eq_mul] at expand
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero.mpr nonempty)) q0) expand.symm

/-- Among seven values with four zero moments, at least one nonzero value
has a unique preimage, as long as the seven values are not all zero. -/
theorem simple_nonzero {F : Type*} [Field F] [CharZero F]
    (v : Fin 7 → F) (some_nonzero : ∃ i, v i ≠ 0)
    (moments : ∀ k ∈ Icc 1 4, ∑ i, (v i)^k = 0) :
    ∃ i, v i ≠ 0 ∧ ∀ j, v j = v i → j = i := by
  classical
  let S := (univ.image v).erase 0
  have many : 4 < S.card := many_values v 4 some_nonzero moments
  obtain ⟨y, hy, hcount⟩ := exists_card_fiber_lt_of_card_lt_mul (f := v)
    (s := univ) (t := S) (n := 2) (by simp only [card_univ,Fintype.card_fin]; omega)
  obtain ⟨hy0, hmem⟩ := mem_erase.mp hy
  obtain ⟨i, _, hi⟩ := mem_image.mp hmem
  refine ⟨i,hi ▸ hy0,?_⟩
  intro j hj
  by_contra hji
  have hp : 1 < (univ.filter (fun z => v z = y)).card :=
    one_lt_card.mpr ⟨j, by simp [hj,hi], i, by simp [hi],hji⟩
  omega

/-- In a Galois overfield, a simple image under a polynomial recovers its
unique preimage by field operations once the image lies in the base. -/
theorem recover_preimage {k L : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
    (f g : k[X]) (x : L) (hx : aeval x f = 0)
    (hy : aeval x g ∈ Set.range (algebraMap k L))
    (unique : ∀ x' : L, aeval x' f = 0 → aeval x' g = aeval x g → x' = x) :
    x ∈ Set.range (algebraMap k L) := by
  obtain ⟨y,hy⟩ := hy
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro σ
  apply unique
  · rw [aeval_algHom_apply, hx, map_zero]
  · rw [aeval_algHom_apply, ← hy, σ.commutes]

private noncomputable def rootsPolynomial {F : Type*} [Field F] (s : Multiset F) : F[X] :=
  (s.map (fun z => X - C z)).prod

private theorem map_rootsPolynomial {F : Type*} [Field F] (s : Multiset F) (σ : F →+* F) :
    (rootsPolynomial s).map σ = rootsPolynomial (s.map σ) := by
  simp only [rootsPolynomial, Polynomial.map_multiset_prod, Multiset.map_map,
    Function.comp_def, Polynomial.map_sub, map_X, map_C]

/-- Applying a base-field polynomial to all roots, with their multiplicities,
produces a polynomial whose coefficients descend to the base field. -/
theorem coefficients_descend {k F : Type*} [Field k] [Field F] [Algebra k F] [IsGalois k F]
    (f T : k[X]) (s : Multiset F) (hr : rootsPolynomial s = f.map (algebraMap k F)) (n : ℕ) :
    (rootsPolynomial (s.map (fun x => aeval x T))).coeff n ∈ Set.range (algebraMap k F) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let h : F →+* F := σ.toRingEquiv.toRingHom
  have fixed : (rootsPolynomial s).map h = rootsPolynomial s := by
    rw [hr, Polynomial.map_map]
    congr 1
    ext z
    exact σ.commutes z
  have inv : s.map h = s := by
    rw [map_rootsPolynomial] at fixed
    have e := congrArg roots fixed
    simpa only [rootsPolynomial,roots_multiset_prod_X_sub_C] using e
  let t := s.map (fun x => aeval x T)
  have invT : t.map h = t := by
    change (s.map (fun x => aeval x T)).map h = _
    calc
      _ = (s.map h).map (fun x => aeval x T) := by
        simp only [Multiset.map_map]
        congr 1
        funext x
        exact (aeval_algHom_apply σ x T).symm
      _ = _ := congrArg (Multiset.map (fun x => aeval x T)) inv
  change h ((rootsPolynomial t).coeff n) = _
  rw [← coeff_map,map_rootsPolynomial,invT]

private theorem elementary_zero {F : Type*} [Field F] [CharZero F] {ι : Type*} [Fintype ι]
    (v : ι → F) (m : ℕ) (mom : ∀ j ∈ Icc 1 m, ∑ i, (v i)^j = 0)
    {k : ℕ} (hk : k ∈ Icc 1 m) : (univ.val.map v).esymm k = 0 := by
  classical
  have h := congrArg (MvPolynomial.aeval v : MvPolynomial ι F → F)
    (MvPolynomial.mul_esymm_eq_sum ι F k)
  simp only [map_mul,map_neg,map_one,map_pow,map_natCast,map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at h
  have sumzero : (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
      (fun p : ℕ × ℕ => p.1 < k),
      (-1 : F)^a.1 * (univ.val.map v).esymm a.1 * ∑ i, v i^a.2) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    obtain ⟨hdiag,hlt⟩ := mem_filter.mp hab
    have hs : a+b=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hdiag
    have hkm := (mem_Icc.mp hk).2
    rw [mom b (mem_Icc.mpr ⟨by omega,by omega⟩),mul_zero]
  rw [sumzero,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hk).1; omega))

/-- The polynomial of the seven images has only four potentially nonzero terms. -/
theorem sparse_polynomial {F : Type*} [Field F] [CharZero F] (v : Fin 7 → F)
    (mom : ∀ j ∈ Icc 1 4, ∑ i, (v i)^j = 0) :
    let q := rootsPolynomial (univ.val.map v)
    q = X^7+C (q.coeff 2)*X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  dsimp only
  let s := univ.val.map v
  let q := rootsPolynomial s
  change q = _
  have card : s.card = 7 := by simp [s]
  have coeff (j : ℕ) (hj : j ≤ 7) :
      q.coeff j = (-1 : F)^(7-j)*s.esymm (7-j) := by
    change (s.map (fun z => X-C z)).prod.coeff j = _
    rw [Multiset.prod_X_sub_C_coeff s (card ▸ hj),card]
  have zeros (k : ℕ) (hk : k ∈ Icc 1 4) : s.esymm k = 0 := elementary_zero v 4 mom hk
  have c3 : q.coeff 3 = 0 := by rw [coeff 3 (by decide)]; norm_num [zeros 4 (by decide)]
  have c4 : q.coeff 4 = 0 := by rw [coeff 4 (by decide)]; norm_num [zeros 3 (by decide)]
  have c5 : q.coeff 5 = 0 := by rw [coeff 5 (by decide)]; norm_num [zeros 2 (by decide)]
  have c6 : q.coeff 6 = 0 := by rw [coeff 6 (by decide)]; norm_num [zeros 1 (by decide)]
  have c7 : q.coeff 7 = 1 := by rw [coeff 7 (by decide)]; simp [Multiset.esymm]
  have hn : q.natDegree = 7 := by simp [q,rootsPolynomial,Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,card]
  have exp := q.as_sum_range_C_mul_X_pow' (show q.natDegree < 8 by omega)
  change q = X^7+C (q.coeff 2)*X^2+C (q.coeff 1)*X+C (q.coeff 0)
  refine exp.trans ?_
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one,
    c3,c4,c5,c6,c7,map_zero,map_one,zero_mul,add_zero,one_mul]
  ring

open OMA.S_wpc_hilbert_13_algebraic

private noncomputable def original : L[X] :=
  X^7+C (var 0)*X^3+C (var 1)*X^2+C (var 2)*X+1

private theorem ambient_galois (E : IntermediateField ℂ L) (vars : ∀ i, var i ∈ E) :
    IsGalois E L := by
  let R := MvPolynomial (Fin 3) ℂ
  let i : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hp (p : R) : i p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C a => exact E.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | mul_X p n hp => rw [map_mul]; exact E.mul_mem hp (vars n)
  have hK (x : K) : algebraMap K L x ∈ E := by
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective R x
    rw [map_div₀]
    exact E.div_mem (hp p) (hp q)
  let torsion : Module.IsTorsionFree E L := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E L).injective
  let inc : K →+* E := (algebraMap K L).codRestrict E hK
  let : Algebra K E := inc.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => rfl
  let alg : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.tower_top (K := K) E
  let : @IsAlgClosure E L _ _ _ torsion := ⟨inferInstance,alg⟩
  infer_instance

private noncomputable def definedOver (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E) : E[X] :=
  X^7+C ⟨var 0,hv 0⟩*X^3+C ⟨var 1,hv 1⟩*X^2+C ⟨var 2,hv 2⟩*X+1

private theorem definedOver_map (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E) :
    (definedOver E hv).map E.subtype = original := by
  simp [definedOver,original]
  rfl

private theorem root_iff {E : IntermediateField ℂ L} (hv : ∀ i, var i ∈ E)
    (r : Fin 7 → L) (hr : rootsPolynomial (univ.val.map r) = original) (x : L) :
    aeval x (definedOver E hv) = 0 ↔ ∃ i, r i = x := by
  classical
  change (definedOver E hv).eval₂ E.subtype x = 0 ↔ _
  rw [eval₂_eq_eval_map,definedOver_map,← hr]
  simp only [rootsPolynomial, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub,
    eval_X, eval_C, Multiset.prod_eq_zero_iff, Multiset.mem_map, Finset.mem_univ_val, true_and,
    sub_eq_zero]
  exact exists_congr fun i => eq_comm

private theorem recover_in_one_step (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (T : E[X]) (hn : T ≠ 0) (hd : T.natDegree ≤ 6) (r : Fin 7 → L)
    (hr : rootsPolynomial (univ.val.map r) = original) (ri : Function.Injective r)
    (mom : ∀ k ∈ Icc 1 4, ∑ i, (aeval (r i) T)^k = 0)
    (solveSparse : ∀ a b c y : L, a ∈ E → b ∈ E → c ∈ E →
      y^7+a*y^2+b*y+c=0 → ∃ G : IntermediateField ℂ L, TwoVariableStep E G ∧ y ∈ G) :
    ∃ (G : IntermediateField ℂ L) (i : Fin 7), TwoVariableStep E G ∧ r i ∈ G := by
  classical
  let : IsGalois E L := ambient_galois E hv
  let v (i : Fin 7) := aeval (r i) T
  have nz : ∃ i, v i ≠ 0 := by
    by_contra! none
    let P := T.map E.subtype
    have deg : P.natDegree < Fintype.card (Fin 7) := by
      rw [show P.natDegree = T.natDegree from
        natDegree_map_eq_of_injective (show Function.Injective E.subtype from fun _ _ h => Subtype.ext h) T,
        Fintype.card_fin]
      omega
    have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P ri (fun i =>
      (eval_map ..).trans (none i)) deg
    exact hn ((Polynomial.map_eq_zero_iff (show Function.Injective E.subtype from fun _ _ h => Subtype.ext h)).mp hz)
  obtain ⟨i,_,uni⟩ := simple_nonzero v nz mom
  let s := univ.val.map r
  let q := rootsPolynomial (univ.val.map v)
  have desc (n : ℕ) : q.coeff n ∈ E := by
    have d := coefficients_descend (definedOver E hv) T s (hr.trans (definedOver_map E hv).symm) n
    obtain ⟨c,hc⟩ := d
    have eq : q = rootsPolynomial (s.map (fun x => aeval x T)) := by
      simp only [q,s,v,Multiset.map_map,Function.comp_def]
    rw [eq,← hc]
    exact c.property
  have eqn : (v i)^7 + q.coeff 2*(v i)^2 + q.coeff 1*(v i) + q.coeff 0 = 0 := by
    have node : q.eval (v i) = 0 := by
      simp only [q,rootsPolynomial,eval_multiset_prod,Multiset.map_map,Function.comp_def,
        eval_sub,eval_X,eval_C,Multiset.prod_eq_zero_iff,Multiset.mem_map]
      exact ⟨i,Finset.mem_univ_val _,sub_self _⟩
    have e := congrArg (eval (v i)) (sparse_polynomial v mom)
    change q.eval (v i) = _ at e
    rw [node] at e
    simpa only [eval_add,eval_pow,eval_X,eval_mul,eval_C] using e.symm
  obtain ⟨G,hG,hy⟩ := solveSparse _ _ _ _ (desc 2) (desc 1) (desc 0) eqn
  have le : E ≤ G := by obtain ⟨_,_,_,_,_,_,rfl⟩ := hG; exact le_sup_left
  have vg (j : Fin 3) := le (hv j)
  let : IsGalois G L := ambient_galois G vg
  let U := T.map (IntermediateField.inclusion le).toRingHom
  have coherence (x : L) : aeval x U = aeval x T := by
    change (T.map (IntermediateField.inclusion le).toRingHom).eval₂ G.subtype x =
      T.eval₂ E.subtype x
    rw [eval₂_map]
    rfl
  have unique (x : L) (hx : aeval x (definedOver G vg) = 0)
      (he : aeval x U = aeval (r i) U) : x = r i := by
    obtain ⟨j,rfl⟩ := (root_iff vg r hr x).mp hx
    rw [coherence,coherence] at he
    exact congrArg r (uni j he)
  have elem := recover_preimage (definedOver G vg) U (r i)
    ((root_iff vg r hr _).mpr ⟨i,rfl⟩)
    (show aeval (r i) U ∈ Set.range (algebraMap G L) by
      rw [coherence]; exact ⟨⟨v i,hy⟩,rfl⟩) unique
  obtain ⟨g,hg⟩ := elem
  exact ⟨G,i,hG,hg ▸ g.property⟩

/-- The index set in every enumeration of the particular septic is free from
repetition, by separability in characteristic zero. -/
private theorem ordered_injective (r : Fin 7 → L)
    (hr : rootsPolynomial (univ.val.map r) = original) : Function.Injective r := by
  have mapped : HilbertLocus.p.map (algebraMap K L) = original := by
    simp [HilbertLocus.p,HilbertLocus.septic,original,var]
  have sep : original.Separable := mapped ▸ HilbertLocus.p_irreducible.separable.map
  rw [← hr] at sep
  have nd := Polynomial.nodup_roots sep
  rw [rootsPolynomial,roots_multiset_prod_X_sub_C] at nd
  exact fun _ _ he => Multiset.inj_on_of_nodup_map nd _ (mem_univ_val _) _ (mem_univ_val _) he

/-- Once a tower contains the coefficients of a nonzero normalizing polynomial
of degree ≤ 6, one further two-input call suffices to contain an original root. -/
theorem normalization_one_more_call (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (T : E[X]) (hn : T ≠ 0) (hd : T.natDegree ≤ 6) (r : Fin 7 → L)
    (hr : ((univ.val.map r).map (fun z => X - C z)).prod =
      (X^7 + C (var 0)*X^3+C (var 1)*X^2+C (var 2)*X+1 : L[X]))
    (mom : ∀ k ∈ Icc 1 4, ∑ i, ((T.map E.subtype).eval (r i))^k = 0) :
    ∃ (G : IntermediateField ℂ L) (x : L), TwoVariableStep E G ∧ x ∈ G ∧
      x^7+var 0*x^3+var 1*x^2+var 2*x+1=0 := by
  have moment (k : ℕ) (hk : k ∈ Icc 1 4) : ∑ i, (aeval (r i) T)^k=0 := by
    have H := mom k hk
    simp only [eval_map] at H
    exact H
  obtain ⟨G,i,edge,mem⟩ := recover_in_one_step E hv T hn hd r hr
    (ordered_injective r hr) moment (HilbertSparseSolve.root_in_one_step E)
  refine ⟨G,r i,edge,mem,?_⟩
  have he := (root_iff hv r hr _).mpr ⟨i,rfl⟩
  simpa [definedOver,IntermediateField.algebraMap_apply] using he

/-- The remaining degree-four through degree-six locus formulation follows
back from the original conjecture, so excluding it loses no information. -/
theorem no_locus_of_hilbert (hilbert : type_of% @OMA.S_wpc_hilbert_13_algebraic.main) :
    OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2.H2 := by
  intro E path T _ h
  obtain ⟨hn,hd,r,hr,mom⟩ := h
  have lePath {J : IntermediateField ℂ L} (walk : Relation.ReflTransGen TwoVariableStep
      (IntermediateField.adjoin ℂ (Set.range var)) J) : IntermediateField.adjoin ℂ (Set.range var) ≤ J := by
    induction walk with
    | refl => exact le_rfl
    | tail _ edge ih =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := edge
      exact ih.trans le_sup_left
  have contain := lePath path
  have hv (i : Fin 3) := contain (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i))
  obtain ⟨G,x,hG,mx,hx⟩ := normalization_one_more_call E hv T hn hd r hr mom
  exact hilbert x hx (HilbertSparseSolve.composition_of_reach (path.tail hG) mx)

end HilbertSimpleImages


/-! A two-root resolvent for the reduced septic. -/

open Polynomial OMA.S_wpc_hilbert_13_algebraic

namespace HilbertPairResolvent

noncomputable def septic (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E) : E[X] :=
  X^7+C ⟨var 0,hv 0⟩*X^3+C ⟨var 1,hv 1⟩*X^2+C ⟨var 2,hv 2⟩*X+1

private theorem cubic_step (E : IntermediateField ℂ L) (a b c d : E) (x : L)
    (ha : a ≠ 0) (hx : (a:L)*x^3+(b:L)*x^2+(c:L)*x+(d:L)=0) :
    ∃ G : IntermediateField ℂ L, TwoVariableStep E G ∧ x ∈ G := by
  let u : E := 3*(3*a*c-b^2)
  let v : E := 27*a^2*d-9*a*b*c+2*b^3
  let z := 3*(a:L)*x+(b:L)
  let D := IntermediateField.adjoin ℂ ({(u:L),(v:L)} : Set L)
  have hu : (u:L) ∈ D := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
  have hv : (v:L) ∈ D := IntermediateField.subset_adjoin ℂ _ (by simp)
  have eqn : z^3+(u:L)*z+(v:L)=0 := by
    dsimp [z,u,v]
    simp only [show ((2:E):L) = 2 by rfl, show ((3:E):L) = 3 by rfl, show ((9:E):L) = 9 by rfl, show ((27:E):L) = 27 by rfl]
    linear_combination 27*(a:L)^2*hx
  have alg : IsAlgebraic D z := by
    apply IsIntegral.isAlgebraic
    refine ⟨X^3+C (⟨(u:L),hu⟩ : D)*X+C (⟨(v:L),hv⟩ : D), by monicity!, ?_⟩
    simpa [IntermediateField.algebraMap_apply] using eqn
  let G := E ⊔ IntermediateField.adjoin ℂ ({z} : Set L)
  have le : E ≤ G := le_sup_left
  have hg : z ∈ G := (show IntermediateField.adjoin ℂ ({z} : Set L) ≤ G from le_sup_right)
    (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton z))
  refine ⟨G, ⟨u,u.property,v,v.property,z,alg,rfl⟩,?_⟩
  have an : (a:L) ≠ 0 := by exact_mod_cast ha
  have eq : (z-(b:L))/(3*(a:L))=x := by dsimp [z]; field_simp; ring
  rw [← eq]
  exact G.div_mem (G.sub_mem hg (le b.property)) (G.mul_mem (by norm_num) (le a.property))

theorem small_factor (E : IntermediateField ℂ L) (P : E[X]) (hn : P ≠ 0)
    (low : P.natDegree ≤ 3) (x : L) (hx : aeval x P = 0) :
    ∃ G : IntermediateField ℂ L, TwoVariableStep E G ∧ x ∈ G := by
  let Q := P*X^(3-P.natDegree)
  have deg : Q.natDegree=3 := by
    dsimp [Q]
    rw [natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    omega
  have lc : Q.coeff 3 ≠ 0 := by
    have hh := leadingCoeff_ne_zero.mpr (show Q ≠ 0 by intro e; simp [e] at deg)
    simpa only [← coeff_natDegree,deg] using hh
  have qroot : aeval x Q=0 := by simp [Q,hx]
  have rep := Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 4 by omega)
  have eq := congrArg (aeval x) rep
  rw [qroot] at eq
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_mul,map_pow,
    aeval_X,aeval_C,pow_one,pow_zero,mul_one] at eq
  apply cubic_step E (Q.coeff 3) (Q.coeff 2) (Q.coeff 1) (Q.coeff 0) x lc
  simp only [IntermediateField.algebraMap_apply] at eq
  linear_combination -eq

private theorem divisor_root (E : IntermediateField ℂ L) (P Q : E[X]) (hPQ : P ∣ Q)
    (hp : ¬IsUnit P) (hn : P ≠ 0) (hd : P.natDegree ≤ 3) :
    ∃ (G : IntermediateField ℂ L) (x : L), TwoVariableStep E G ∧ x ∈ G ∧ aeval x Q = 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero L P (fun e => hp (isUnit_iff_degree_eq_zero.mpr e))
  obtain ⟨G,step,mem⟩ := small_factor E P hn hd x hx
  obtain ⟨R,rfl⟩ := hPQ
  exact ⟨G,x,step,mem,by simp [hx]⟩

theorem reducible_septic_one_step (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (hr : ¬ Irreducible (septic E hv)) :
    ∃ (G : IntermediateField ℂ L) (x : L), TwoVariableStep E G ∧ x ∈ G ∧
      x^7+var 0*x^3+var 1*x^2+var 2*x+1=0 := by
  let P := septic E hv
  have deg : P.natDegree = 7 := by dsimp [P,septic]; compute_degree!
  have pn : P ≠ 0 := by rintro e; simp [e] at deg
  have unit : ¬IsUnit P := not_isUnit_of_natDegree_pos P (by omega)
  obtain ⟨A,B,fact,nA,nB⟩ : ∃ A B, P=A*B ∧ ¬IsUnit A ∧ ¬IsUnit B := by
    by_contra! none
    apply hr
    exact irreducible_iff.mpr ⟨unit,fun {a b} e => or_iff_not_imp_left.mpr (none a b e)⟩
  have aN : A ≠ 0 := fun h => pn (by simp [fact,h])
  have bN : B ≠ 0 := fun h => pn (by simp [fact,h])
  have sum : A.natDegree+B.natDegree=7 := by rwa [fact,natDegree_mul aN bN] at deg
  have result : ∃ (G : IntermediateField ℂ L) (x : L), TwoVariableStep E G ∧ x ∈ G ∧ aeval x P=0 := by
    by_cases h : A.natDegree ≤ 3
    · exact divisor_root E A P ⟨B,fact⟩ nA aN h
    · exact divisor_root E B P ⟨A,by rwa [mul_comm]⟩ nB bN (by omega)
  simpa [P,septic,IntermediateField.algebraMap_apply] using result

/-- A known sum of any two roots forces a factorization of the exact septic
over the field containing that sum. Distinctness of the roots is unnecessary. -/
theorem reducible_of_pair_sum (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (x y : L) (hx : x^7+var 0*x^3+var 1*x^2+var 2*x+1=0)
    (hy : y^7+var 0*y^3+var 1*y^2+var 2*y+1=0) (hs : x+y ∈ E) :
    ¬ Irreducible (septic E hv) := by
  let s : E := ⟨x+y,hs⟩
  let a : E := ⟨var 0,hv 0⟩
  let b : E := ⟨var 1,hv 1⟩
  let c : E := ⟨var 2,hv 2⟩
  let Q : E[X] := C (7*s)*X^6-C (21*s^2)*X^5+C (35*s^3)*X^4-C (35*s^4)*X^3
    +C (21*s^5+3*a*s+2*b)*X^2+C (-7*s^6-3*a*s^2-2*b*s)*X
    +C (s^7+a*s^3+b*s^2+c*s+2)
  have q6 : Q.coeff 6=7*s := by
    simp only [Q,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]; norm_num
  have q0 : Q.coeff 0=s^7+a*s^3+b*s^2+c*s+2 := by
    simp only [Q,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]; norm_num
  have qn : Q ≠ 0 := by
    intro eq
    rw [eq,coeff_zero] at q6 q0
    have sz : s=0 := (mul_eq_zero.mp q6.symm).resolve_left (by norm_num)
    norm_num [sz] at q0
  have dr : Q.natDegree ≤ 6 := by dsimp [Q]; compute_degree!
  have evalQ : aeval x Q=0 := by
    simp [Q,IntermediateField.algebraMap_apply,s,a,b,c]
    simp only [show ((2:E):L) = 2 by rfl, show ((3:E):L) = 3 by rfl, show ((7:E):L) = 7 by rfl, show ((21:E):L) = 21 by rfl, show ((35:E):L) = 35 by rfl]
    linear_combination hx+hy
  intro irr
  have atx : aeval x (septic E hv)=0 := by simpa [septic,IntermediateField.algebraMap_apply] using hx
  have minimal := minpoly.eq_of_irreducible_of_monic irr atx (by dsimp [septic]; monicity!)
  have divides : septic E hv ∣ Q := minimal ▸ minpoly.dvd E x evalQ
  have ge := natDegree_le_of_dvd divides qn
  have d7 : (septic E hv).natDegree=7 := by dsimp [septic]; compute_degree!
  omega

/-- Reaching the scalar sum of a pair suffices for an original root in a
single further two-variable call, even without their product or any labeling. -/
theorem pair_sum_one_step (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (x y : L) (hx : x^7+var 0*x^3+var 1*x^2+var 2*x+1=0)
    (hy : y^7+var 0*y^3+var 1*y^2+var 2*y+1=0) (hs : x+y ∈ E) :
    ∃ (G : IntermediateField ℂ L) (z : L), TwoVariableStep E G ∧ z ∈ G ∧
      z^7+var 0*z^3+var 1*z^2+var 2*z+1=0 :=
  reducible_septic_one_step E hv (reducible_of_pair_sum E hv x y hx hy hs)

end HilbertPairResolvent


/-! Every nonconstant element of a separable extension of prime degree is
primitive. The evaluations of a polynomial of smaller positive degree at
different conjugate roots must consequently be distinct. -/

open Polynomial IntermediateField

namespace HilbertIndexForm

theorem separates {F L : Type*} [Field F] [Field L] [Algebra F L] {p T : F[X]}
    (irr : Irreducible p) (mon : p.Monic) (prime : p.natDegree.Prime)
    (pos : 0 < T.natDegree) (lt : T.natDegree < p.natDegree)
    {x y : L} (hx : aeval x p = 0) (hy : aeval y p = 0)
    (collision : aeval x T = aeval y T) : x = y := by
  classical
  have mp := minpoly.eq_of_irreducible_of_monic irr hx mon
  have ix : IsIntegral F x := ⟨p,mon,hx⟩
  let D := adjoin F ({x} : Set L)
  let : FiniteDimensional F D := adjoin.finiteDimensional ix
  have deg : (Module.finrank F D).Prime := by
    change (Module.finrank F (adjoin F {x})).Prime
    rwa [adjoin.finrank ix,← mp]
  let g : D := AdjoinSimple.gen F x
  let inc : D →ₐ[F] L := D.val
  have ig : inc g=x := rfl
  let root : {z // z ∈ (minpoly F x).aroots L} :=
    ⟨y,mem_aroots.mpr ⟨minpoly.ne_zero ix,mp ▸ hy⟩⟩
  let h : D →ₐ[F] L := (algHomAdjoinIntegralEquiv F ix).symm root
  have hg : h g=y := algHomAdjoinIntegralEquiv_symm_apply_gen F ix root
  let B := AlgHom.equalizer inc h
  have mem : aeval g T ∈ B := by
    change inc (aeval g T) = h (aeval g T)
    rwa [← aeval_algHom_apply,← aeval_algHom_apply,ig,hg]
  rcases (Subalgebra.isSimpleOrder_of_finrank_prime F D deg).eq_bot_or_eq_top B with bot|top
  · rw [bot,Algebra.mem_bot] at mem
    obtain ⟨c,hc⟩ := mem
    have spec : aeval x T=algebraMap F L c := by
      rw [← ig,aeval_algHom_apply,← hc,AlgHom.commutes]
    have root2 : aeval x (T-C c)=0 := by simp [spec]
    have nz : T-C c ≠ 0 := by
      intro eq
      rw [sub_eq_zero.mp eq,natDegree_C] at pos
      omega
    have lower := natDegree_le_of_dvd (minpoly.dvd F x root2) nz
    rw [← mp,natDegree_sub_C] at lower
    omega
  · have eq : inc=h := AlgHom.equalizer_eq_top.mp top
    exact ig.symm.trans ((congrArg (fun f : D →ₐ[F] L => f g) eq).trans hg)

/-- A separable monic polynomial of prime degree at least three becomes
reducible precisely when some positive-degree transform of smaller degree
takes the same value on two different roots. -/
theorem reducible_iff_collision {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsAlgClosed L] {p : F[X]} (mon : p.Monic) (sep : p.Separable)
    (prime : p.natDegree.Prime) (large : 3 ≤ p.natDegree) :
    ¬ Irreducible p ↔ ∃ T : F[X], 0 < T.natDegree ∧ T.natDegree < p.natDegree ∧
      ∃ x y : L, x ≠ y ∧ aeval x p=0 ∧ aeval y p=0 ∧ aeval x T=aeval y T := by
  classical
  constructor
  · intro hr
    have nu : ¬IsUnit p := not_isUnit_of_natDegree_pos p (by omega)
    obtain ⟨A,B,fact,nA,nB⟩ : ∃ A B, p = A*B ∧ ¬IsUnit A ∧ ¬IsUnit B := by
      by_contra! none
      exact hr (irreducible_iff.mpr ⟨nu,fun {a b} eq => or_iff_not_imp_left.mpr (none a b eq)⟩)
    have aN : A ≠ 0 := fun h => mon.ne_zero (by simp [fact,h])
    have bN : B ≠ 0 := fun h => mon.ne_zero (by simp [fact,h])
    have da : A∣p := ⟨B,fact⟩
    have db : B∣p := ⟨A,by rwa [mul_comm]⟩
    have pa := natDegree_pos_of_not_isUnit_of_dvd_monic mon nA da
    have pb := natDegree_pos_of_not_isUnit_of_dvd_monic mon nB db
    have sum : A.natDegree+B.natDegree=p.natDegree := by rw [fact,natDegree_mul aN bN]
    obtain ⟨T,dvd,long,short⟩ : ∃ T : F[X], T∣p ∧ 2 ≤ T.natDegree ∧ T.natDegree < p.natDegree := by
      by_cases h : 2 ≤ A.natDegree
      · exact ⟨A,da,h,by omega⟩
      · exact ⟨B,db,by omega,by omega⟩
    have size : Fintype.card (T.rootSet L)=T.natDegree :=
      card_rootSet_eq_natDegree (sep.of_dvd dvd) (IsAlgClosed.splits _)
    have : Nontrivial (T.rootSet L) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,y,ne⟩ := this.exists_pair_ne
    have hx := aeval_eq_zero_of_mem_rootSet x.property
    have hy := aeval_eq_zero_of_mem_rootSet y.property
    obtain ⟨q,eq⟩ := dvd
    exact ⟨T,by omega,short,x,y,fun h => ne (Subtype.ext h),
      by simp [eq,hx],by simp [eq,hy],hx.trans hy.symm⟩
  · rintro ⟨T,pos,lt,x,y,ne,hx,hy,same⟩ irr
    exact ne (separates irr mon prime pos lt hx hy same)

end HilbertIndexForm


namespace HilbertPairResolvent

theorem collision_iff_factor (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E) :
    ¬ Irreducible (septic E hv) ↔ ∃ T : E[X], 0 < T.natDegree ∧ T.natDegree ≤ 6 ∧
      ∃ x y : L, x ≠ y ∧ aeval x (septic E hv)=0 ∧ aeval y (septic E hv)=0 ∧
        aeval x T=aeval y T := by
  have eq : (septic E hv).map E.subtype = HilbertLocus.p.map (algebraMap K L) := by
    simp [septic,HilbertLocus.p,HilbertLocus.septic,var] <;> rfl
  have sep : (septic E hv).Separable := by
    rw [← separable_map E.subtype,eq]
    exact HilbertLocus.p_irreducible.separable.map
  have size : (septic E hv).natDegree=7 := by dsimp [septic]; compute_degree!
  have h := HilbertIndexForm.reducible_iff_collision (L:=L) (p:=septic E hv)
    (by dsimp [septic]; monicity!) sep (by rw [size]; decide) (by omega)
  simpa only [size,Nat.lt_succ_iff] using h

/-- Any collision of two distinct roots under a degree-one through degree-six
transform over the reached field suffices to recover one original root. -/
theorem collision_one_step (E : IntermediateField ℂ L) (hv : ∀ i, var i ∈ E)
    (T : E[X]) (pos : 0<T.natDegree) (low : T.natDegree ≤ 6)
    (x y : L) (ne : x≠y) (hx : aeval x (septic E hv)=0) (hy : aeval y (septic E hv)=0)
    (coll : aeval x T=aeval y T) :
    ∃ (G : IntermediateField ℂ L) (z : L), TwoVariableStep E G ∧ z ∈ G ∧
      z^7+var 0*z^3+var 1*z^2+var 2*z+1=0 :=
  reducible_septic_one_step E hv ((collision_iff_factor E hv).mpr ⟨T,pos,low,x,y,ne,hx,hy,coll⟩)

end HilbertPairResolvent


theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1_H2_R2.H1 := by
  refine ⟨HilbertLocus.interpolate, HilbertLocus.lower, ?_, HilbertPairResolvent.reducible_septic_one_step,
    HilbertPairResolvent.pair_sum_one_step,HilbertPairResolvent.collision_iff_factor⟩
  rintro E T hv ⟨hn,hd,r,hr,mom⟩
  exact HilbertSimpleImages.normalization_one_more_call E hv T hn hd r hr mom
