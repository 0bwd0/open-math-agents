import OMAReductions.R_mo_232574_R1

/-! The quadratic case follows by completing the square and counting representations by two squares.
The divisor estimate uses the elementary prime-power bound in the parent reduction.
-/

-- Credit: @n1stal
namespace OMA.R_mo_232574_R1_H2_R1

private lemma affine_divisor_bound
    (h : ∀ n b : ℕ, n ≠ 0 → 0 < b → n.divisors.card ^ b ≤ (b^b)^(2^b) * n)
    (A B : ℤ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      A*(n:ℤ)+B ≠ 0 ∧ (((A*(n:ℤ)+B).natAbs.divisors.card : ℕ) : ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1/ε)
  have bpos : 0 < b := by
    have hb' : (0:ℝ) < b := lt_trans (by positivity) hb
    exact_mod_cast hb'
  have eb : 1 ≤ ε*(b:ℝ) := by have := (div_lt_iff₀ hε).mp hb; linarith
  let D := (b^b)^(2^b) * (A.natAbs + B.natAbs + 1)
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, by exact_mod_cast Dpos, B.natAbs+1, by omega, ?_⟩
  intro n hn
  have nn : 1 ≤ n := by omega
  have lower : (n:ℤ) ≤ A*(n:ℤ) := by simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) (show (0:ℤ) ≤ n by positivity)
  have absB : -B ≤ (B.natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
  have nz : A*(n:ℤ)+B ≠ 0 := by omega
  refine ⟨nz, ?_⟩
  let M := (A*(n:ℤ)+B).natAbs
  have bound : M ≤ (A.natAbs+B.natAbs+1)*n := by
    have add := Int.natAbs_add_le (A*(n:ℤ)) B
    rw [Int.natAbs_mul] at add
    simp only [Int.natAbs_natCast] at add
    dsimp [M]
    nlinarith [Nat.mul_le_mul_left B.natAbs nn]
  have hb' := (h M b (by simpa [M] using nz) bpos).trans (Nat.mul_le_mul_left _ bound)
  have hb'' : M.divisors.card ^ b ≤ D*n := by simpa only [D, Nat.mul_assoc] using hb'
  have nreal : (1:ℝ) ≤ n := by exact_mod_cast nn
  have dreal : (1:ℝ) ≤ D := by exact_mod_cast Dpos
  have power : (n:ℝ) ≤ (n:ℝ)^(ε*(b:ℝ)) := by simpa using Real.rpow_le_rpow_of_exponent_le nreal eb
  apply le_of_pow_le_pow_left₀ bpos.ne' (by positivity)
  calc (M.divisors.card:ℝ)^b ≤ (D:ℝ)*n := by exact_mod_cast hb''
    _ ≤ (D:ℝ)^b * (n:ℝ)^(ε*(b:ℝ)) := mul_le_mul (le_self_pow₀ dreal bpos.ne') power (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, Real.rpow_mul_natCast (by positivity)]

open Finset

private lemma divisor_card_pow (n b : ℕ) (hn : n ≠ 0) (hb : 0 < b) :
    n.divisors.card ^ b ≤ (b^b)^(2^b) * n := by
  let S := n.primeFactors
  have each (p : ℕ) (hp : p ∈ S) : (n.factorization p + 1)^b ≤
      (if p < 2^b then b^b else 1) * p ^ n.factorization p := by
    let e := n.factorization p
    have prime := Nat.prime_of_mem_primeFactors hp
    change (e+1)^b ≤ _ * p^e
    by_cases small : p < 2^b
    · rw [if_pos small]
      have part : e+1 ≤ b*(e/b+1) := by
        have h := Nat.mod_add_div e b
        have h' := Nat.mod_lt e hb
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc (e+1)^b ≤ (b*(e/b+1))^b := Nat.pow_le_pow_left part _
        _ = b^b * (e/b+1)^b := mul_pow ..
        _ ≤ b^b * (2^(e/b))^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self : e/b < 2^(e/b)) _)
        _ = b^b * 2^(e/b*b) := by rw [pow_mul]
        _ ≤ b^b * p^e := by
          apply Nat.mul_le_mul_left
          exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self e b)).trans (Nat.pow_le_pow_left prime.two_le _)
    · rw [if_neg small, one_mul]
      calc (e+1)^b ≤ (2^e)^b := Nat.pow_le_pow_left (Nat.lt_two_pow_self : e < 2^e) _
        _ = (2^b)^e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  have mult := Finset.prod_le_prod' each
  have cnt : (S.filter (fun p => p < 2^b)).card ≤ 2^b := by
    simpa using card_le_card (show S.filter (fun p => p < 2^b) ⊆ range (2^b) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have constants : (∏ p ∈ S, if p < 2^b then b^b else 1) ≤ (b^b)^(2^b) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    exact Nat.pow_le_pow_right (by positivity) cnt
  rw [Finset.prod_pow, ← Nat.card_divisors hn, Finset.prod_mul_distrib,
    ← Nat.prod_primeFactors_pow_factorization hn] at mult
  exact mult.trans (Nat.mul_le_mul_right _ constants)

private lemma quadratic_count (reps : ∀ M : ℤ, M ≠ 0 →
  let S := {p : ℤ × ℤ | p.1^2+p.2^2 = M}
  S.Finite ∧ S.ncard ≤ 4*M.natAbs.divisors.card) (f : Polynomial ℤ) (hf : f.natDegree = 2) (n : ℕ) :
  let a := f.coeff 2
  let b := f.coeff 1
  let c := f.coeff 0
  let T := 4*a*(n:ℤ) + (2*b^2-8*a*c)
  let S := {p : ℤ × ℤ | f.eval p.1+f.eval p.2=(n:ℤ)}
  T ≠ 0 → S.Finite ∧ S.ncard ≤ 4*T.natAbs.divisors.card := by
  intro a b c T S nonzero
  have ha : a ≠ 0 := by
    change f.coeff 2 ≠ 0
    rw [← hf, f.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hf)
  have eval (x : ℤ) : f.eval x = a*x^2+b*x+c := by
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 3)]
    simp [Finset.sum_range_succ, a, b, c]
    ring
  let u (x : ℤ) := 2*a*x+b
  let F (p : ℤ × ℤ) := (u p.1,u p.2)
  let R := {p : ℤ × ℤ | p.1^2+p.2^2=T}
  have maps : Set.MapsTo F S R := by
    intro p hp
    change f.eval p.1 + f.eval p.2 = (n:ℤ) at hp
    rw [eval,eval] at hp
    change (2*a*p.1+b)^2 + (2*a*p.2+b)^2 = _
    dsimp [T]
    rw [← hp]
    ring
  have iu : Function.Injective u := by
    intro x y he
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) ha)
    dsimp [u] at he
    omega
  have inj : Function.Injective F := fun _ _ he => Prod.ext (iu (congrArg Prod.fst he)) (iu (congrArg Prod.snd he))
  obtain ⟨fin,ct⟩ := reps T nonzero
  exact ⟨(fin.subset maps.image_subset).of_finite_image inj.injOn, (Set.ncard_le_ncard_of_injOn F maps inj.injOn fin).trans ct⟩

private lemma affine_either (A B : ℤ) (hA : A ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      A*(n:ℤ)+B ≠ 0 ∧ (((A*(n:ℤ)+B).natAbs.divisors.card : ℕ) : ℝ) ≤ C * (n:ℝ)^ε := by
  by_cases pos : 0 < A
  · exact affine_divisor_bound divisor_card_pow A B pos ε hε
  · obtain ⟨C,hC,N,hN,h⟩ := affine_divisor_bound divisor_card_pow (-A) (-B) (by omega) ε hε
    refine ⟨C,hC,N,hN,fun n hn => ?_⟩
    simpa only [neg_mul, ← neg_add, neg_ne_zero, Int.natAbs_neg] using h n hn


/-- The two-square bound, with either sign of the integer target. -/
def H1 : Prop := ∀ M : ℤ, M ≠ 0 →
  let S := {p : ℤ × ℤ | p.1^2+p.2^2 = M}
  S.Finite ∧ S.ncard ≤ 4*M.natAbs.divisors.card

/-- The remaining indecomposable polynomials have degree at least four. -/
def H2 : Prop := ∀ f : Polynomial ℤ, 4 ≤ f.natDegree →
  (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n:ℤ)}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * (n:ℝ)^ε

theorem main : H1 → H2 → OMA.R_mo_232574_R1.H2 := by
  intro reps high f hf nc ind ε hε
  by_cases deg : f.natDegree = 2
  · have ha : f.coeff 2 ≠ 0 := by
      rw [← deg, f.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at deg)
    let A := 4*f.coeff 2
    let B := 2*(f.coeff 1)^2-8*f.coeff 2*f.coeff 0
    obtain ⟨C,hC,N,hN,h⟩ := affine_either A B (mul_ne_zero (by decide) ha) ε hε
    refine ⟨4*C, by positivity, N,hN, ?_⟩
    intro n hn
    obtain ⟨nz, estimate⟩ := h n hn
    obtain ⟨fin,count⟩ := quadratic_count reps f deg n nz
    refine ⟨fin, ?_⟩
    have rc : (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n:ℤ)}.ncard : ℕ) : ℝ) ≤
        4*(((A*(n:ℤ)+B).natAbs.divisors.card : ℕ) : ℝ) := by exact_mod_cast count
    linarith
  · exact high f (by omega) ind ε hε

end OMA.R_mo_232574_R1_H2_R1
