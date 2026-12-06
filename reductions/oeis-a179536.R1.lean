import OMAStatements.S_oeis_a179536
import Mathlib

-- Reduction oeis-a179536.R1 of A179536 (Z.-W. Sun, conjectures of Jul 17 2010).
-- Credit: @MK-Henry
-- Parts 4 and 5 of main are proved here completely.
-- Parts 1 and 2 are kept as H1 and part 3 as H2, verbatim.
-- Step 1 (lemma part4): part 4 follows from a divisibility for a single sum,
--   (m+1) divides e(m) = sum_(j <= m/2) (260j+107) (-324)^j C(2j,j)^2 C(2(m-2j), m-2j).
--   a(k) = sum_j (-324)^j C(2j,j)^2 C(k,2j)^2, because C(k,j) C(k-j,j) = C(k,2j) C(2j,j);
--   with col(n,m) = sum_(k<n) C(k,m)^2 and sum_(k<n) (2k-m+1) C(k,m)^2 = (m+1) C(n,m+1)^2 this gives
--   T(n) = sum_j (-324)^j C(2j,j)^2 (130 (2j+1) C(n,2j+1)^2 + (260j+107) col(n,2j)),
--   where (2j+1) C(n,2j+1)^2 is a multiple of n.
--   The columns satisfy (m+1) col(n,m) - 2(2m+3) col(n,m+1) = -C(n,m+1)^2 (2n-3m-3), again a multiple of n.
--   Abel summation turns sum_m c(m) col(n,m), with c(2j) = (260j+107) (-324)^j C(2j,j)^2 and c(odd) = 0,
--   into sum_m B(m) times these multiples of n, where (m+1) B(m) - 2(2m+1) B(m-1) = c(m).
--   In generating functions B = E / sqrt(1-4t) with (t E)' = C / sqrt(1-4t), C = sum c(m) t^m, that is
--   B(m) = sum_(l <= m) (e(l)/(l+1)) C(2(m-l), m-l), an integer once (m+1) divides e(m); the check uses
--   sum_(i+j=N) C(2i,i) C(2j,j) = 4^N (lemma conv4). The steps reverse, so the divisibility is
--   equivalent to part 4.
-- Step 2 (lemma h3_holds): the divisibility, by a rational certificate.
--   With A = y + 1/y, B = z - 324/z and the functional L(A^i B^j) = constant term, one has
--   L(A^i B^j) = cx(i) cy(j) with cx(2i) = C(2i,i), cy(2j) = C(2j,j) (-324)^j, zero for odd indices,
--   and the moments B(m) above equal L((AB)^m E) for an explicit rational function E = K/F.
--   In u = 1/A, v = 1/B the certificate is the pair of identities (lemma cert_alg) for
--   G = n1/Ft, H = n2/Ft and the moment series k/Ft, where Ft = u^7 v^7 F(1/u,1/v) has constant term 16;
--   n1, n2, k, Ft are integer polynomials (defs n1F, n2F, kF, ftF).
--   Integration by parts against xi = sum cx(i) cy(j) u^i v^j, whose coefficients satisfy
--   (i+2) cx(i+2) = 4 (i+1) cx(i) and (j+2) cy(j+2) = -1296 (j+1) cy(j) (lemmas pdeA, pdeB, ibpA, ibpB),
--   turns the identities into the recursion (m+1) beta(m) - 2(2m+1) beta(m-1) = 2 c(m) for the
--   coefficients beta(m) of u^(m+1) v^m in (k/Ft) xi (lemma star_coeff).
--   Undoing the convolution with C(2n,n) (lemma conv_back) gives 2 e(m) = (m+1) y. All of this runs in
--   ZMod o for the odd part o of m+1, where 16 is a unit, so o divides e(m) (lemma odd_part).
--   For the two-adic part, 2^t dividing m+1 divides every summand 4^j C(2(m-2j), m-2j) (lemma two_part,
--   from (n+1) | C(2n,n) and (n+1) C(2n+2,n+1) = 2 (2n+1) C(2n,n)).
-- Step 3 (theorem part5): T(p) = p (130 (-1/p) + 107) mod p^2 for primes p > 3.
--   With p = 2m+1 the decomposition of step 1 gives T(p) = 130 p (-324)^m C(2m,m)^2 + p B(p-1) mod p^2
--   (lemma T_mod), and (-324)^m C(2m,m)^2 = (-1)^m = (-1/p) mod p because C(2r,r) = (-4)^r C(m,r) mod p
--   (lemmas cb_mod, cb_sq_mod, jac_neg_one). So part 5 amounts to B(p-1) = 107 mod p (lemma part5_of).
--   Modulo p^2 the moments beta(j) of step 2 equal 2 B(j) for j < p, hence beta(p-1) = 2 B(p-1) mod p
--   (lemma beta_mod). Modulo p only the box [0,p] x [0,p-1] of (k/Ft) xi matters: there
--   xi = ((1-4u^2)(1+1296v^2))^m, and 1/Ft = Ft^(p-1)/16 because Ft^p = Ft(u^p,v^p) = 16 in the box
--   (lemmas box_mul, xi_box, ft_frob, inv_box). So 16 beta(p-1) is the coefficient c of u^p v^(p-1)
--   in k Ft^(p-1) ((1-4u^2)(1+1296v^2))^m.
--   In u and t = uv, c is the coefficient of u^(2p-1) t^(p-1) in N L^(p-1) h^m with N = G1 + D1 u,
--   L = beta~ u + t alpha~, h = (u^2 + 1296 t^2)(1 - 4u^2) (lemmas rho_coeff, bridge_main).
--   As C(p-1,j) = (-1)^j mod p, the coefficients U, V of u^(p-1), u^(2p-1) satisfy
--   beta~^p U - (t alpha~)^p V = beta~^(2p-1) M(-t alpha~/beta~) with M = N h^m (lemmas hom_coeff, hom_eval),
--   and two polynomial identities make the right side -S0^p t^(p-1) (1-4t)^m. Frobenius (contract_step)
--   turns this into beta~ U' - t alpha~ V' = -t S0 = t (beta~ G1 - t alpha~ D1) for U' = contract_p(tU),
--   V' = contract_p(tV) of degree at most 7, and a Bezout certificate x beta~ + y t alpha~ = 2^6 5^24
--   forces V' = t D1 (lemma bezout_zero). Hence c = D1(0) = 3424, beta(p-1) = 214 and B(p-1) = 107
--   for p >= 7 (lemma main_poly). The case p = 5 is a direct computation (lemma T_five).
namespace OMA.R_oeis_a179536_R1

open OMA.S_oeis_a179536 Finset

lemma chooseAcross (n m : ℕ) :
    ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) = ((n : ℤ) - m) * (n.choose m : ℤ) := by
  by_cases h : m ≤ n
  · have e : ((n.choose (m + 1) : ℤ) * ((m : ℤ) + 1)) = (n.choose m : ℤ) * ((n : ℤ) - m) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) (Nat.choose_succ_right_eq n m)
      push_cast [h] at this; exact this
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < m),
      Nat.choose_eq_zero_of_lt (by omega : n < m + 1)]

/-- Weighted column sum: `∑_{k<n} (2k - m + 1) C(k,m)^2 = (m+1) C(n,m+1)^2`. -/
lemma wtSum (n m : ℕ) :
    ∑ k ∈ range n, (2 * (k : ℤ) - m + 1) * (k.choose m : ℤ) ^ 2 =
      ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ']
    have h := chooseAcross n m
    push_cast
    linear_combination (-2 * (n.choose m : ℤ)) * h

/-- Column relation: `(m+1) col(m) - 2(2m+3) col(m+1) = -C(n,m+1)^2 (2n-3m-3)`. -/
lemma colRel (n m : ℕ) :
    ((m : ℤ) + 1) * ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 -
        2 * (2 * (m : ℤ) + 3) * ∑ k ∈ range n, (k.choose (m + 1) : ℤ) ^ 2 =
      -(n.choose (m + 1) : ℤ) ^ 2 * (2 * (n : ℤ) - 3 * m - 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, Nat.choose_succ_succ']
    have h := chooseAcross n m
    push_cast
    linear_combination ih + (-4 * (n.choose (m + 1) : ℤ) - 2 * (n.choose m : ℤ)) * h

lemma dvd_wt (n m : ℕ) : (n : ℤ) ∣ ((m : ℤ) + 1) * (n.choose (m + 1) : ℤ) ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq n m)
    push_cast at h
    refine ⟨(n.choose m : ℤ) * ((n + 1).choose (m + 1) : ℤ), ?_⟩
    push_cast
    linear_combination (-((n + 1).choose (m + 1) : ℤ)) * h

lemma dvd_rel (n m : ℕ) : (n : ℤ) ∣ -(n.choose (m + 1) : ℤ) ^ 2 * (2 * (n : ℤ) - 3 * m - 3) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun t : ℕ => (t : ℤ)) (Nat.add_one_mul_choose_eq n m)
    push_cast at h
    refine ⟨((n + 1).choose (m + 1) : ℤ) *
      (3 * (n.choose m : ℤ) - 2 * ((n + 1).choose (m + 1) : ℤ)), ?_⟩
    push_cast
    linear_combination (-3 * ((n + 1).choose (m + 1) : ℤ)) * h

lemma col_zero (n m : ℕ) (h : n ≤ m) : ∑ k ∈ range n, (k.choose m : ℤ) ^ 2 = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma sum_even (f : ℕ → ℤ) (hf : ∀ i, i % 2 = 1 → f i = 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), f i = ∑ j ∈ range (m / 2 + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [show (m + 1) / 2 = m / 2 by omega, hf (m + 1) (by omega), add_zero]
    · rw [show (m + 1) / 2 + 1 = m / 2 + 1 + 1 by omega, Finset.sum_range_succ _ (m / 2 + 1)]
      congr 2
      omega

/-- `∑_{i+j=N} C(2i,i) C(2j,j) = 4^N`. -/
lemma conv4 (N : ℕ) :
    ∑ p ∈ antidiagonal N, (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) = 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hv : ∀ k : ℕ, ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) =
        2 * (2 * (k : ℤ) + 1) * (Nat.centralBinom k : ℤ) := fun k => by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have h1 : ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) +
        ∑ p ∈ antidiagonal (N + 1), (p.2 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ((N : ℤ) + 1) * ∑ p ∈ antidiagonal (N + 1), (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) := by
      rw [← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have e : (p.1 : ℤ) + p.2 = (N : ℤ) + 1 := by exact_mod_cast hp
      linear_combination ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) * e
    have h2 : ∑ p ∈ antidiagonal (N + 1), (p.2 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      apply sum_congr rfl
      intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have h3 : ∑ p ∈ antidiagonal (N + 1), (p.1 : ℤ) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        2 * ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [Finset.Nat.sum_antidiagonal_succ, mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      apply sum_congr rfl
      intro p _
      push_cast
      linear_combination (Nat.centralBinom p.2 : ℤ) * hv p.1
    have h4 : ∑ p ∈ antidiagonal N, (2 * (p.2 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      apply sum_congr rfl
      intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have h5 : ∑ p ∈ antidiagonal N, (2 * (p.1 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) +
        ∑ p ∈ antidiagonal N, (2 * (p.2 : ℤ) + 1) * ((Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) =
        (2 * (N : ℤ) + 2) * 4 ^ N := by
      rw [← ih, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have e : (p.1 : ℤ) + p.2 = (N : ℤ) := by exact_mod_cast hp
      linear_combination (2 * (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ)) * e
    have key : ((N : ℤ) + 1) * ∑ p ∈ antidiagonal (N + 1), (Nat.centralBinom p.1 : ℤ) * (Nat.centralBinom p.2 : ℤ) =
        ((N : ℤ) + 1) * 4 ^ (N + 1) := by
      rw [pow_succ]
      linear_combination (-1 : ℤ) * h1 + h2 + 2 * h3 - 2 * h4 + 2 * h5
    exact mul_left_cancel₀ (by positivity) key

open PowerSeries in
lemma assoc4 (c : ℕ → ℤ) (N : ℕ) :
    ∑ p ∈ antidiagonal N, (∑ q ∈ antidiagonal p.1, c q.1 * (Nat.centralBinom q.2 : ℤ)) *
        (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal N, c p.1 * 4 ^ p.2 := by
  have hVV : (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)) * (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)) =
      PowerSeries.mk fun k => (4 : ℤ) ^ k := by
    ext n
    rw [coeff_mul, coeff_mk]
    simp only [coeff_mk]
    exact conv4 n
  have h := congrArg (coeff N) (mul_assoc (PowerSeries.mk c) (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ))
    (PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)))
  rw [hVV] at h
  simp only [coeff_mul, coeff_mk] at h
  exact h

lemma brec (c E : ℕ → ℤ)
    (hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ))
    (m : ℕ) :
    ((m : ℤ) + 2) * (∑ p ∈ antidiagonal (m + 1), E p.1 * (Nat.centralBinom p.2 : ℤ)) -
      2 * (2 * (m : ℤ) + 3) * (∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)) =
      c (m + 1) := by
  have hv : ∀ k : ℕ, ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * (Nat.centralBinom k : ℤ) := fun k => by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hterm : ((m : ℤ) + 2) * ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom (p.2 + 1) : ℤ) -
      2 * (2 * (m : ℤ) + 3) * ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal m, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom (p.2 + 1) : ℤ) -
        4 * ∑ p ∈ antidiagonal m, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom p.2 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have e : (m : ℤ) = p.1 + p.2 := by exact_mod_cast hp.symm
    rw [e]
    linear_combination E p.1 * hv p.2
  have hG : ∀ N : ℕ, ∑ p ∈ antidiagonal N, ((p.1 : ℤ) + 1) * E p.1 * (Nat.centralBinom p.2 : ℤ) =
      ∑ p ∈ antidiagonal N, c p.1 * 4 ^ p.2 := fun N => by
    rw [← assoc4]
    apply sum_congr rfl
    intro p _
    rw [hE]
  have hG1 := hG (m + 1)
  have hG0 := hG m
  rw [Finset.Nat.sum_antidiagonal_succ'] at hG1
  rw [Finset.Nat.sum_antidiagonal_succ'] at hG1
  rw [Finset.Nat.sum_antidiagonal_succ']
  have h4 : ∑ p ∈ antidiagonal m, c p.1 * 4 ^ (p.2 + 1) = 4 * ∑ p ∈ antidiagonal m, c p.1 * 4 ^ p.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  simp only [Nat.centralBinom_zero, Nat.cast_one, mul_one, pow_zero] at hG1 ⊢
  push_cast at hG1
  linear_combination hterm + hG1 - 4 * hG0 + h4

lemma abel (c B col : ℕ → ℤ) (h0 : B 0 = c 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = c (m + 1)) (M : ℕ) :
    ∑ m ∈ range (M + 1), c m * col m =
      ∑ m ∈ range (M + 1), B m * (((m : ℤ) + 1) * col m - 2 * (2 * (m : ℤ) + 3) * col (m + 1)) +
        2 * (2 * (M : ℤ) + 3) * B M * col (M + 1) := by
  induction M with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.cast_zero]
    rw [h0]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1), ih, ← hrec M]
    push_cast
    ring

lemma a_eq (n k : ℕ) (hk : k < n) :
    a k = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 := by
  unfold a
  rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ n by omega)]
  have hz : ∑ j ∈ Ico (k + 1) n,
      (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 * (k.choose (2 * j) : ℤ) ^ 2 = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
    simp
  rw [hz, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have key : (k.choose j) * ((k - j).choose j) = k.choose (2 * j) * Nat.centralBinom j := by
    by_cases h2 : 2 * j ≤ k
    · rw [Nat.centralBinom_eq_two_mul_choose]
      have := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
      rw [show 2 * j - j = j by omega] at this
      exact this.symm
    · rw [Nat.choose_eq_zero_of_lt (by omega : k - j < j),
        Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
      simp
  have key' : (k.choose j : ℤ) * ((k - j).choose j : ℤ) =
      (k.choose (2 * j) : ℤ) * (Nat.centralBinom j : ℤ) := by exact_mod_cast key
  calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-324) ^ j
      = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 * (-324) ^ j := by ring
    _ = _ := by rw [key']; ring

lemma part4
    (h3 : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
      (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ)) :
    ∀ n : ℕ, 1 ≤ n → T n ≡ 0 [ZMOD (n : ℤ)] := by
  intro n hn
  rw [Int.modEq_zero_iff_dvd]
  let c : ℕ → ℤ := fun i => if i % 2 = 0 then
    (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0
  have hc2 : ∀ j, c (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 := by
    intro j
    simp only [c, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
  have hcodd : ∀ i, i % 2 = 1 → c i = 0 := by
    intro i hi
    simp only [c, show ¬ (i % 2 = 0) by omega, if_false]
  let e : ℕ → ℤ := fun m => ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ)
  have he : ∀ m : ℕ, ((m : ℤ) + 1) ∣ e m := by
    intro m
    have hconv : e m = ∑ j ∈ Finset.range (m / 2 + 1),
        (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
      simp only [e]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c i * (Nat.centralBinom j : ℤ)) m]
      rw [sum_even (fun i => c i * (Nat.centralBinom (m - i) : ℤ))
        (fun i hi => by simp only [hcodd i hi, zero_mul]) m]
      apply sum_congr rfl
      intro j _
      rw [hc2, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    rw [hconv]
    exact h3 m
  let E : ℕ → ℤ := fun m => e m / ((m : ℤ) + 1)
  have hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, c q.1 * (Nat.centralBinom q.2 : ℤ) :=
    fun m => Int.mul_ediv_cancel' (he m)
  let B : ℕ → ℤ := fun m => ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)
  have hB0 : B 0 = c 0 := by
    have := hE 0
    simp only [B, Nat.cast_zero, zero_add, one_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      Nat.centralBinom_zero, Nat.cast_one, mul_one] at this ⊢
    exact this
  have hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = c (m + 1) :=
    fun m => brec c E hE m
  let col : ℕ → ℤ := fun m => ∑ k ∈ range n, (k.choose m : ℤ) ^ 2
  -- decomposition of T n
  have hT : T n = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (n.choose (2 * j + 1) : ℤ) ^ 2)) +
      ∑ j ∈ range n, c (2 * j) * col (2 * j) := by
    have step : T n = ∑ j ∈ range n, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        ∑ k ∈ range n, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 := by
      unfold T
      rw [sum_congr rfl (fun k hk => by rw [a_eq n k (mem_range.mp hk)])]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    rw [step, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hw := wtSum n (2 * j)
    push_cast at hw
    have hsplit : ∑ k ∈ range n, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 =
        130 * ∑ k ∈ range n, (2 * (k : ℤ) - 2 * j + 1) * (k.choose (2 * j) : ℤ) ^ 2 +
          (260 * (j : ℤ) + 107) * ∑ k ∈ range n, (k.choose (2 * j) : ℤ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [hsplit, hw, hc2]
    simp only [col]
    ring
  rw [hT]
  apply dvd_add
  · apply dvd_sum
    intro j _
    apply Dvd.dvd.mul_left
    apply Dvd.dvd.mul_left
    have := dvd_wt n (2 * j)
    push_cast at this
    exact this
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hev := sum_even (fun i => c i * col i) (fun i hi => by simp only [hcodd i hi, zero_mul])
      (2 * n' + 1)
    rw [show (2 * n' + 1) / 2 + 1 = n' + 1 by omega] at hev
    rw [← hev, abel c B col hB0 hrec (2 * n' + 1)]
    have hcz : col (2 * n' + 1 + 1) = 0 := col_zero (n' + 1) _ (by omega)
    rw [hcz, mul_zero, add_zero]
    apply dvd_sum
    intro m _
    apply Dvd.dvd.mul_left
    have hr := colRel (n' + 1) m
    have hd := dvd_rel (n' + 1) m
    simp only [col]
    rw [hr]
    exact hd

section cert
variable {P : Type*} [CommRing P] {Base : Type*} [CommSemiring Base] [Algebra Base P]

lemma derivative_inverse (D : Derivation Base P P) (p z : P) (h : p * z = 1) :
    D z = -(D p) * z ^ 2 := by
  have hh := congrArg D h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hh
  simp only [smul_eq_mul] at hh
  linear_combination z * hh - (D z) * h

set_option maxHeartbeats 4000000 in
/-- The rational certificate, for any pair of derivations acting like the Euler operators. -/
lemma cert_alg (D0 D1 : Derivation Base P P) (u v iF : P)
    (hu0 : D0 u = u) (hv0 : D0 v = 0) (hu1 : D1 u = 0) (hv1 : D1 v = v)
    (hF : (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) * iF = 1) :
    ∃ G H E : P, E = (1564562304 * u ^ 7 * v ^ 6 - 2074745664 * u ^ 6 * v ^ 6 - 1216881792 * u ^ 6 * v ^ 5 + 1107286848 * u ^ 5 * v ^ 5 + 367980246 * u ^ 5 * v ^ 4 + 70642287 * u ^ 4 * v ^ 4 - 53088696 * u ^ 4 * v ^ 3 - 58879872 * u ^ 3 * v ^ 3 + 4578606 * u ^ 3 * v ^ 2 + 3628152 * u ^ 2 * v ^ 2 - 83682 * u ^ 2 * v + 25344 * u * v + 3424 * u - 580) * iF ∧
      (v * (G - (1 - 4 * u ^ 2) * D0 G) + u * (H - (1 + 1296 * v ^ 2) * D1 H) =
        v * (1 - 2 * u * v) * E - 214 * u * v) ∧
      (v * (1 - 4 * u ^ 2) * G + u * (1 + 1296 * v ^ 2) * H =
        v * (1 - 4 * u * v) * E - 260 * u * v) := by
  have hnum : ∀ (D : Derivation Base P P) (n : ℕ) [n.AtLeastTwo],
      D (no_index (OfNat.ofNat n : P)) = 0 := fun D n _ => D.map_natCast n
  have dF0 : D0 (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) = (-476171136 * u ^ 7 * v ^ 7 - 204073344 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 302330880 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 90777996 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 139968 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 955152 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu0, hv0, hnum]
    ring
  have dF1 : D1 (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) = (-476171136 * u ^ 7 * v ^ 7 - 238085568 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 362797056 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 113472495 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 186624 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 1432728 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 49824 * u * v ^ 2 - 416 * u * v + 68 * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu1, hv1, hnum]
    ring
  have dN1 : D0 (-2857026816 * u ^ 6 * v ^ 7 + 2567922912 * u ^ 5 * v ^ 6 + 3306744 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 5 + 1778031 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 4 - 979776 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 3 + 56376 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v - 580) = (-17142160896 * u ^ 6 * v ^ 7 + 12839614560 * u ^ 5 * v ^ 6 + 16533720 * u ^ 5 * v ^ 5 - 3658203648 * u ^ 4 * v ^ 5 + 7112124 * u ^ 4 * v ^ 4 + 498216096 * u ^ 3 * v ^ 4 - 2939328 * u ^ 3 * v ^ 3 - 27946944 * u ^ 2 * v ^ 3 + 112752 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v) := by
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu0, hv0, hnum]
    ring
  have dN2 : D1 (13226976 * u ^ 6 * v ^ 6 + 2204496 * u ^ 5 * v ^ 6 + 7112124 * u ^ 5 * v ^ 5 - 1981422 * u ^ 4 * v ^ 5 - 3919104 * u ^ 4 * v ^ 4 + 705672 * u ^ 3 * v ^ 4 + 225504 * u ^ 3 * v ^ 3 - 128142 * u ^ 2 * v ^ 3 + 39936 * u ^ 2 * v ^ 2 + 10782 * u * v ^ 2 - 2320 * u * v - 736 * v) = (79361856 * u ^ 6 * v ^ 6 + 13226976 * u ^ 5 * v ^ 6 + 35560620 * u ^ 5 * v ^ 5 - 9907110 * u ^ 4 * v ^ 5 - 15676416 * u ^ 4 * v ^ 4 + 2822688 * u ^ 3 * v ^ 4 + 676512 * u ^ 3 * v ^ 3 - 384426 * u ^ 2 * v ^ 3 + 79872 * u ^ 2 * v ^ 2 + 21564 * u * v ^ 2 - 2320 * u * v - 736 * v) := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hu1, hv1, hnum]
    ring
  have hi0 : D0 iF = -(-476171136 * u ^ 7 * v ^ 7 - 204073344 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 302330880 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 90777996 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 139968 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 955152 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v) * iF ^ 2 := by rw [derivative_inverse D0 _ _ hF, dF0]
  have hi1 : D1 iF = -(-476171136 * u ^ 7 * v ^ 7 - 238085568 * u ^ 6 * v ^ 7 + 385471872 * u ^ 6 * v ^ 6 - 362797056 * u ^ 5 * v ^ 6 - 122100210 * u ^ 5 * v ^ 5 + 113472495 * u ^ 4 * v ^ 5 + 19178532 * u ^ 4 * v ^ 4 + 186624 * u ^ 3 * v ^ 4 - 1476954 * u ^ 3 * v ^ 3 - 1432728 * u ^ 2 * v ^ 3 + 68130 * u ^ 2 * v ^ 2 + 49824 * u * v ^ 2 - 416 * u * v + 68 * v) * iF ^ 2 := by rw [derivative_inverse D1 _ _ hF, dF1]
  refine ⟨(-2857026816 * u ^ 6 * v ^ 7 + 2567922912 * u ^ 5 * v ^ 6 + 3306744 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 5 + 1778031 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 4 - 979776 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 3 + 56376 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v - 580) * iF, (13226976 * u ^ 6 * v ^ 6 + 2204496 * u ^ 5 * v ^ 6 + 7112124 * u ^ 5 * v ^ 5 - 1981422 * u ^ 4 * v ^ 5 - 3919104 * u ^ 4 * v ^ 4 + 705672 * u ^ 3 * v ^ 4 + 225504 * u ^ 3 * v ^ 3 - 128142 * u ^ 2 * v ^ 3 + 39936 * u ^ 2 * v ^ 2 + 10782 * u * v ^ 2 - 2320 * u * v - 736 * v) * iF, (1564562304 * u ^ 7 * v ^ 6 - 2074745664 * u ^ 6 * v ^ 6 - 1216881792 * u ^ 6 * v ^ 5 + 1107286848 * u ^ 5 * v ^ 5 + 367980246 * u ^ 5 * v ^ 4 + 70642287 * u ^ 4 * v ^ 4 - 53088696 * u ^ 4 * v ^ 3 - 58879872 * u ^ 3 * v ^ 3 + 4578606 * u ^ 3 * v ^ 2 + 3628152 * u ^ 2 * v ^ 2 - 83682 * u ^ 2 * v + 25344 * u * v + 3424 * u - 580) * iF, rfl, ?_, ?_⟩
  · rw [Derivation.leibniz, Derivation.leibniz, hi0, hi1, dN1, dN2]
    simp only [smul_eq_mul]
    linear_combination (-(214 * u * v * (1 + (-68024448 * u ^ 7 * v ^ 7 - 34012224 * u ^ 6 * v ^ 7 + 64245312 * u ^ 6 * v ^ 6 - 60466176 * u ^ 5 * v ^ 6 - 24420042 * u ^ 5 * v ^ 5 + 22694499 * u ^ 4 * v ^ 5 + 4794633 * u ^ 4 * v ^ 4 + 46656 * u ^ 3 * v ^ 4 - 492318 * u ^ 3 * v ^ 3 - 477576 * u ^ 2 * v ^ 3 + 34065 * u ^ 2 * v ^ 2 + 24912 * u * v ^ 2 - 416 * u * v + 68 * v + 16) * iF) + (-65439518976 * u ^ 8 * v ^ 8 - 107002456704 * u ^ 7 * v ^ 8 + 47360132352 * u ^ 7 * v ^ 7 - 2857026816 * u ^ 6 * v ^ 8 - 41797244160 * u ^ 6 * v ^ 7 - 12690994788 * u ^ 6 * v ^ 6 + 2567922912 * u ^ 5 * v ^ 7 + 19337405886 * u ^ 5 * v ^ 6 + 1526632434 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 6 - 1070495676 * u ^ 4 * v ^ 5 - 51658884 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 5 - 35418384 * u ^ 3 * v ^ 4 - 674262 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 4 - 627120 * u ^ 2 * v ^ 3 + 79748 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 3 - 26504 * u * v ^ 2 - 3424 * u * v) * iF)) * hF
  · linear_combination (-260 * u * v) * hF

end cert

section ps
open MvPowerSeries
variable {R : Type*} [CommRing R]

-- ix m k is the exponent of u^m v^k.
variable (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
variable (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)

section idx
include hix

lemma ix_zero (m k : ℕ) : ix m k 0 = m := by simp [hix]

lemma ix_one (m k : ℕ) : ix m k 1 = k := by simp [hix]

lemma ix_eta (d : Fin 2 →₀ ℕ) : ix (d 0) (d 1) = d := by
  ext i
  fin_cases i
  · exact ix_zero ix hix _ _
  · exact ix_one ix hix _ _

lemma ix_succ_left (m k : ℕ) : ix (m + 1) k = Finsupp.single 0 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma ix_succ_right (m k : ℕ) : ix m (k + 1) = Finsupp.single 1 1 + ix m k := by
  ext i
  fin_cases i <;> simp [hix] <;> omega

lemma cu_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix (m + 1) k) ((X 0 : MvPowerSeries (Fin 2) R) * f) = coeff (ix m k) f := by
  rw [X_def, ix_succ_left ix hix, coeff_add_monomial_mul, one_mul]

lemma cv_succ (m k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix m (k + 1)) ((X 1 : MvPowerSeries (Fin 2) R) * f) = coeff (ix m k) f := by
  rw [X_def, ix_succ_right ix hix, coeff_add_monomial_mul, one_mul]

lemma cu_zero (k : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix 0 k) ((X 0 : MvPowerSeries (Fin 2) R) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 0
  simp [hix] at h0

lemma cv_zero (m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff (ix m 0) ((X 1 : MvPowerSeries (Fin 2) R) * f) = 0 := by
  rw [X_def, coeff_monomial_mul, if_neg]
  intro h
  have h0 := h 1
  simp [hix] at h0

end idx

lemma c_ofNat (d : Fin 2 →₀ ℕ) (n : ℕ) [n.AtLeastTwo] (F : MvPowerSeries (Fin 2) R) :
    coeff d ((OfNat.ofNat n : MvPowerSeries (Fin 2) R) * F) = (OfNat.ofNat n : R) * coeff d F := by
  have e : (OfNat.ofNat n : MvPowerSeries (Fin 2) R) = C (OfNat.ofNat n : R) := (map_ofNat C n).symm
  rw [e, coeff_C_mul]

lemma c2 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (2 * F) = 2 * coeff d F := c_ofNat d 2 F
lemma c4 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (4 * F) = 4 * coeff d F := c_ofNat d 4 F
lemma c214 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (214 * F) = 214 * coeff d F := c_ofNat d 214 F
lemma c260 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (260 * F) = 260 * coeff d F := c_ofNat d 260 F
lemma c1296 (d : Fin 2 →₀ ℕ) (F : MvPowerSeries (Fin 2) R) :
    coeff d (1296 * F) = 1296 * coeff d F := c_ofNat d 1296 F

lemma coeff_X_mul_pderiv (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff d ((X i : MvPowerSeries (Fin 2) R) * pderiv R i f) = (d i : R) * coeff d f := by
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · rw [coeff_pderiv, one_mul]
    have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le h
    rw [e]
    have h1 : 1 ≤ d i := by simpa using h i
    have e2n : (d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = d i := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    have e2 : (((d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : R) + 1 = (d i : R) := by
      rw [← e2n]
      push_cast
      ring
    rw [e2]
    ring
  · have h1 : d i = 0 := by
      by_contra hne
      apply h
      intro j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [h1]
    simp

-- th 0 and th 1 are the Euler operators u d/du and v d/dv.
variable (th : Fin 2 → Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R))
variable (hth : ∀ i, th i = (X i : MvPowerSeries (Fin 2) R) • pderiv R i)

section euler
include hth

lemma th_apply (i : Fin 2) (f : MvPowerSeries (Fin 2) R) :
    th i f = (X i : MvPowerSeries (Fin 2) R) * pderiv R i f := by
  rw [hth]
  rfl

lemma th_X_self (i : Fin 2) : th i (X i : MvPowerSeries (Fin 2) R) = X i := by
  rw [th_apply th hth, pderiv_X_self, mul_one]

lemma th_X_ne {i j : Fin 2} (h : j ≠ i) : th i (X j : MvPowerSeries (Fin 2) R) = 0 := by
  rw [th_apply th hth, pderiv_X_of_ne h, mul_zero]

lemma coeff_th (i : Fin 2) (d : Fin 2 →₀ ℕ) (f : MvPowerSeries (Fin 2) R) :
    coeff d (th i f) = (d i : R) * coeff d f := by
  rw [th_apply th hth]
  exact coeff_X_mul_pderiv i d f

end euler

section xi
variable (cx cy : ℕ → R) (xi : MvPowerSeries (Fin 2) R)
variable (hxi : ∀ m k, coeff (ix m k) xi = cx m * cy k)
variable (hcx1 : cx 1 = 0) (hcx : ∀ i : ℕ, ((i : R) + 2) * cx (i + 2) = 4 * ((i : R) + 1) * cx i)
variable (hcy1 : cy 1 = 0)
variable (hcy : ∀ j : ℕ, ((j : R) + 2) * cy (j + 2) = -1296 * ((j : R) + 1) * cy j)

include hix hth hxi hcx1 hcx in
lemma pdeA : th 0 xi - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 xi)) =
    4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * xi)) := by
  ext d
  rw [← ix_eta ix hix d]
  generalize d 0 = m
  generalize d 1 = k
  rw [map_sub, c4, c4]
  rcases m with _ | m
  · rw [cu_zero ix hix, cu_zero ix hix, coeff_th th hth, ix_zero ix hix]
    simp
  rcases m with _ | i
  · simp only [cu_succ ix hix, cu_zero ix hix, coeff_th th hth, ix_zero ix hix, hxi, hcx1]
    simp
  · simp only [cu_succ ix hix, coeff_th th hth, ix_zero ix hix, hxi]
    push_cast
    linear_combination cy k * hcx i

include hix hth hxi hcy1 hcy in
lemma pdeB : th 1 xi + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 xi)) =
    -(1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi))) := by
  ext d
  rw [← ix_eta ix hix d]
  generalize d 0 = m
  generalize d 1 = k
  rw [map_add, map_neg, c1296, c1296]
  rcases k with _ | k
  · rw [cv_zero ix hix, cv_zero ix hix, coeff_th th hth, ix_one ix hix]
    simp
  rcases k with _ | j
  · simp only [cv_succ ix hix, cv_zero ix hix, coeff_th th hth, ix_one ix hix, hxi, hcy1]
    simp
  · simp only [cv_succ ix hix, coeff_th th hth, ix_one ix hix, hxi]
    push_cast
    linear_combination cx m * hcy j

include hix hth hxi hcx1 hcx in
/-- Integration by parts in `u`. -/
lemma ibpA (S : MvPowerSeries (Fin 2) R) (m : ℕ) :
    coeff (ix (m + 1) m) (((C (m : R) + 1) * S -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * S)) -
      (th 0 S - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 S)))) * xi) = 0 := by
  have hL : th 0 (S * xi) = S * th 0 xi + xi * th 0 S := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  have hP := pdeA ix hix th hth cx cy xi hxi hcx1 hcx
  have key : ((C (m : R) + 1) * S -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * S)) -
      (th 0 S - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 S)))) * xi =
      C (m : R) * (S * xi) + S * xi - th 0 (S * xi) +
        4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 (S * xi))) -
        4 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * (S * xi)))) +
        4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * (S * xi))) := by
    rw [hL]
    linear_combination S * hP
  rw [key]
  rcases m with _ | j
  · simp only [map_add, map_sub, coeff_C_mul, c4, coeff_th th hth, ix_zero ix hix, cu_succ ix hix, cu_zero ix hix]
    push_cast
    ring
  · simp only [map_add, map_sub, coeff_C_mul, c4, coeff_th th hth, ix_zero ix hix, cu_succ ix hix]
    push_cast
    ring

include hix hth hxi hcy1 hcy in
/-- Integration by parts in `v`. -/
lemma ibpB (S : MvPowerSeries (Fin 2) R) (m : ℕ) :
    coeff (ix m (m + 1)) (((C (m : R) + 1) * S +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * S)) -
      (th 1 S + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 S)))) * xi) = 0 := by
  have hL : th 1 (S * xi) = S * th 1 xi + xi * th 1 S := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  have hP := pdeB ix hix th hth cx cy xi hxi hcy1 hcy
  have key : ((C (m : R) + 1) * S +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * S)) -
      (th 1 S + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 S)))) * xi =
      C (m : R) * (S * xi) + S * xi - th 1 (S * xi) -
        1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 (S * xi))) +
        1296 * (C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * (S * xi)))) -
        1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * (S * xi))) := by
    rw [hL]
    linear_combination S * hP
  rw [key]
  rcases m with _ | j
  · simp only [map_add, map_sub, coeff_C_mul, c1296, coeff_th th hth, ix_one ix hix, cv_succ ix hix, cv_zero ix hix]
    push_cast
    ring
  · simp only [map_add, map_sub, coeff_C_mul, c1296, coeff_th th hth, ix_one ix hix, cv_succ ix hix]
    push_cast
    ring

variable (G H E : MvPowerSeries (Fin 2) R)
variable (I0 : (X 1 : MvPowerSeries (Fin 2) R) * (G - (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2) * th 0 G) +
    (X 0 : MvPowerSeries (Fin 2) R) * (H - (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2) * th 1 H) =
  (X 1 : MvPowerSeries (Fin 2) R) * (1 - 2 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R)) * E -
    214 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R))
variable (I1 : (X 1 : MvPowerSeries (Fin 2) R) * (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2) * G +
    (X 0 : MvPowerSeries (Fin 2) R) * (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2) * H =
  (X 1 : MvPowerSeries (Fin 2) R) * (1 - 4 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R)) * E -
    260 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R))

include hix hth hxi hcx1 hcx hcy1 hcy I0 I1 in
/-- The coefficient form of the certificate: a recursion for the moments. -/
lemma star_coeff (m : ℕ) :
    ((m : R) + 1) * coeff (ix (m + 1) m) (E * xi) -
      (2 + 4 * (m : R)) * coeff (ix m m) ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)) -
      (214 + 260 * (m : R)) * (cx m * cy m) = 0 := by
  have hA := ibpA ix hix th hth cx cy xi hxi hcx1 hcx G m
  have hB := ibpB ix hix th hth cx cy xi hxi hcy1 hcy H m
  have hstar : (X 1 : MvPowerSeries (Fin 2) R) * (((C (m : R) + 1) * G -
      4 * C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * G)) -
      (th 0 G - 4 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * th 0 G)))) * xi) +
      (X 0 : MvPowerSeries (Fin 2) R) * (((C (m : R) + 1) * H +
      1296 * C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * H)) -
      (th 1 H + 1296 * ((X 1 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * th 1 H)))) * xi) =
      C (m : R) * ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)) + (X 1 : MvPowerSeries (Fin 2) R) * (E * xi) -
      2 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) *
        ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi)))) -
      4 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) *
        ((X 1 : MvPowerSeries (Fin 2) R) * (E * xi))))) -
      214 * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi)) -
      260 * (C (m : R) * ((X 0 : MvPowerSeries (Fin 2) R) * ((X 1 : MvPowerSeries (Fin 2) R) * xi))) := by
    linear_combination xi * I0 + C (m : R) * xi * I1
  have hc := congrArg (coeff (ix (m + 1) (m + 1))) hstar
  simp only [map_add, map_sub, cv_succ ix hix, cu_succ ix hix, coeff_C_mul, c2, c4, c214, c260, hxi] at hc
  linear_combination -hc + hA + hB

end xi
end ps

section conv
open PowerSeries
variable {R : Type*} [CommRing R]

lemma p2 (k : ℕ) (F : R⟦X⟧) : coeff k (2 * F) = 2 * coeff k F := by
  have e : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  rw [e, coeff_C_mul]

lemma p4 (k : ℕ) (F : R⟦X⟧) : coeff k (4 * F) = 4 * coeff k F := by
  have e : (4 : R⟦X⟧) = C (4 : R) := (map_ofNat C 4).symm
  rw [e, coeff_C_mul]

lemma p6 (k : ℕ) (F : R⟦X⟧) : coeff k (6 * F) = 6 * coeff k F := by
  have e : (6 : R⟦X⟧) = C (6 : R) := (map_ofNat C 6).symm
  rw [e, coeff_C_mul]

lemma coeff_X_mul_D (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * derivative R f) = (n : R) * coeff n f := by
  rcases n with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma hW_lem : (1 - 4 * X) * derivative R (PowerSeries.mk fun n => (Nat.centralBinom n : R)) =
    2 * (PowerSeries.mk fun n => (Nat.centralBinom n : R)) := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, p4, p2, coeff_derivative, coeff_mk, coeff_mk]
  rcases n with _ | k
  · rw [coeff_zero_X_mul]
    have h1 : Nat.centralBinom 1 = 2 := rfl
    simp [h1]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    have h1 := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ (k + 1))
    push_cast at h1
    push_cast
    linear_combination h1

lemma hD_lem : derivative R (1 - 4 * X : R⟦X⟧) = -4 := by
  have h4 : derivative R (4 : R⟦X⟧) = 0 := (derivative R).map_natCast 4
  rw [map_sub, (derivative R).leibniz, derivative_X, h4, derivative_one]
  simp

lemma hc_lem (β c : ℕ → R) (h0 : β 0 = c 0)
    (hrec : ∀ j : ℕ, ((j : R) + 2) * β (j + 1) - 2 * (2 * (j : R) + 3) * β j = c (j + 1)) :
    PowerSeries.mk c = (1 - 4 * X) * derivative R (X * PowerSeries.mk β) - 2 * (X * PowerSeries.mk β) := by
  have hl : derivative R (X * PowerSeries.mk β) = X * derivative R (PowerSeries.mk β) + PowerSeries.mk β := by
    rw [(derivative R).leibniz, derivative_X]
    simp only [smul_eq_mul, mul_one]
  rw [hl, show (1 - 4 * X) * (X * derivative R (PowerSeries.mk β) + PowerSeries.mk β) - 2 * (X * PowerSeries.mk β) =
    PowerSeries.mk β + X * derivative R (PowerSeries.mk β) - X * (6 * PowerSeries.mk β + 4 * (X * derivative R (PowerSeries.mk β))) by ring]
  ext n
  rcases n with _ | k
  · simp [h0]
  · rw [map_sub, map_add, coeff_X_mul_D, coeff_succ_X_mul, map_add, p6, p4, coeff_X_mul_D]
    simp only [coeff_mk]
    have := hrec k
    push_cast
    linear_combination -this

lemma key_lem (B : R⟦X⟧) :
    derivative R (X * (B * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R)))) =
      ((1 - 4 * X) * derivative R (X * B) - 2 * (X * B)) * (PowerSeries.mk fun n => (Nat.centralBinom n : R)) := by
  rw [show X * (B * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R))) =
      (X * B) * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R)) by ring,
    (derivative R).leibniz (X * B), (derivative R).leibniz (1 - 4 * X), hD_lem]
  simp only [smul_eq_mul]
  linear_combination (X * B) * (hW_lem (R := R))

/-- Undoing the convolution with `C(2n,n)`. -/
lemma conv_back (β c : ℕ → R) (h0 : β 0 = c 0)
    (hrec : ∀ j : ℕ, ((j : R) + 2) * β (j + 1) - 2 * (2 * (j : R) + 3) * β j = c (j + 1)) (l : ℕ) :
    ∃ y : R, ∑ p ∈ antidiagonal l, c p.1 * (Nat.centralBinom p.2 : R) = ((l : R) + 1) * y := by
  refine ⟨coeff l (PowerSeries.mk β * ((1 - 4 * X) * PowerSeries.mk fun n => (Nat.centralBinom n : R))), ?_⟩
  have hm := coeff_mul l (PowerSeries.mk c) (PowerSeries.mk fun n => (Nat.centralBinom n : R))
  simp only [coeff_mk] at hm
  rw [← hm, hc_lem β c h0 hrec, ← key_lem (PowerSeries.mk β), coeff_derivative, coeff_succ_X_mul]
  ring

end conv

/-- The two-adic part. -/
lemma two_part (t : ℕ) : ∀ k n : ℕ, 2 ^ t ∣ n + k + 1 → 2 ^ t ∣ 2 ^ k * Nat.centralBinom n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simpa using h.trans (Nat.succ_dvd_centralBinom n)
  | succ k ih =>
    intro n h
    have h1 := ih (n + 1) (by rwa [show n + 1 + k + 1 = n + (k + 1) + 1 by ring])
    have e : 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1) =
        2 ^ k * Nat.centralBinom (n + 1) * (n + 1) := by
      have := Nat.succ_mul_centralBinom_succ n
      calc 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1)
          = 2 ^ k * (2 * (2 * n + 1) * Nat.centralBinom n) := by ring
        _ = 2 ^ k * ((n + 1) * Nat.centralBinom (n + 1)) := by rw [this]
        _ = 2 ^ k * Nat.centralBinom (n + 1) * (n + 1) := by ring
    have h2 : 2 ^ t ∣ 2 ^ (k + 1) * Nat.centralBinom n * (2 * n + 1) := by
      rw [e]
      exact Dvd.dvd.mul_right h1 _
    have hcop : Nat.Coprime (2 ^ t) (2 * n + 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    exact hcop.dvd_of_dvd_mul_right h2

section final
open MvPowerSeries

lemma cx_one (R : Type*) [CommRing R] (cx : ℕ → R)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0) : cx 1 = 0 := by
  rw [hcxd]
  simp

lemma cy_one (R : Type*) [CommRing R] (cy : ℕ → R)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0) :
    cy 1 = 0 := by
  rw [hcyd]
  simp

lemma cb_succ (R : Type*) [CommRing R] (j : ℕ) :
    ((j : R) + 1) * (Nat.centralBinom (j + 1) : R) = 2 * (2 * (j : R) + 1) * (Nat.centralBinom j : R) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ j)
  push_cast at h
  exact h

lemma cx_rec (R : Type*) [CommRing R] (cx : ℕ → R)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0) (i : ℕ) :
    ((i : R) + 2) * cx (i + 2) = 4 * ((i : R) + 1) * cx i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcxd, show (2 * j + 2) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, if_true,
      show (2 * j + 2) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega]
    push_cast
    linear_combination 2 * cb_succ R j
  · simp only [hcxd, show (2 * j + 1 + 2) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega]
    simp

lemma cy_rec (R : Type*) [CommRing R] (cy : ℕ → R)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0)
    (i : ℕ) : ((i : R) + 2) * cy (i + 2) = -1296 * ((i : R) + 1) * cy i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcyd, show (2 * j + 2) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, if_true,
      show (2 * j + 2) / 2 = j + 1 by omega, show 2 * j / 2 = j by omega]
    push_cast
    linear_combination (-648 : R) * (-324) ^ j * cb_succ R j
  · simp only [hcyd, show (2 * j + 1 + 2) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega]
    simp

lemma cprime_eq (R : Type*) [CommRing R] (cx cy : ℕ → R) (cI : ℕ → ℤ)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) else 0)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : R) * (-324) ^ (i / 2) else 0)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (i : ℕ) : (214 + 260 * (i : R)) * (cx i * cy i) = 2 * ((cI i : ℤ) : R) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hcxd, hcyd, hcI, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
    push_cast
    ring
  · simp only [hcxd, hcyd, hcI, show (2 * j + 1) % 2 = 1 by omega]
    simp

/-- `Ft` is a unit when `16` is. -/
lemma ft_unit (R : Type*) [CommRing R] (w : Rˣ) (hw : (w : R) = 16) :
    ∃ iF : MvPowerSeries (Fin 2) R, (-68024448 * (X 0 : MvPowerSeries (Fin 2) R) ^ 7 * (X 1 : MvPowerSeries (Fin 2) R) ^ 7 - 34012224 * (X 0 : MvPowerSeries (Fin 2) R) ^ 6 * (X 1 : MvPowerSeries (Fin 2) R) ^ 7 + 64245312 * (X 0 : MvPowerSeries (Fin 2) R) ^ 6 * (X 1 : MvPowerSeries (Fin 2) R) ^ 6 - 60466176 * (X 0 : MvPowerSeries (Fin 2) R) ^ 5 * (X 1 : MvPowerSeries (Fin 2) R) ^ 6 - 24420042 * (X 0 : MvPowerSeries (Fin 2) R) ^ 5 * (X 1 : MvPowerSeries (Fin 2) R) ^ 5 + 22694499 * (X 0 : MvPowerSeries (Fin 2) R) ^ 4 * (X 1 : MvPowerSeries (Fin 2) R) ^ 5 + 4794633 * (X 0 : MvPowerSeries (Fin 2) R) ^ 4 * (X 1 : MvPowerSeries (Fin 2) R) ^ 4 + 46656 * (X 0 : MvPowerSeries (Fin 2) R) ^ 3 * (X 1 : MvPowerSeries (Fin 2) R) ^ 4 - 492318 * (X 0 : MvPowerSeries (Fin 2) R) ^ 3 * (X 1 : MvPowerSeries (Fin 2) R) ^ 3 - 477576 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2 * (X 1 : MvPowerSeries (Fin 2) R) ^ 3 + 34065 * (X 0 : MvPowerSeries (Fin 2) R) ^ 2 * (X 1 : MvPowerSeries (Fin 2) R) ^ 2 + 24912 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R) ^ 2 - 416 * (X 0 : MvPowerSeries (Fin 2) R) * (X 1 : MvPowerSeries (Fin 2) R) + 68 * (X 1 : MvPowerSeries (Fin 2) R) + 16) * iF = 1 := by
  refine ⟨invOfUnit _ w, mul_invOfUnit _ w ?_⟩
  have h16 : constantCoeff (16 : MvPowerSeries (Fin 2) R) = 16 := map_ofNat _ 16
  rw [hw]
  simp [constantCoeff_X, h16]

/-- The odd part: `o ∣ e(m)` for odd `o` dividing `m + 1`. -/
lemma odd_part (o : ℕ) (ho : Odd o) (m : ℕ) (hm : (o : ℤ) ∣ (m : ℤ) + 1) (cI : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0) :
    (o : ℤ) ∣ ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) := by
  obtain ⟨r, hr⟩ := ho
  have h0 : ((2 * r + 1 : ℕ) : ZMod o) = 0 := by
    rw [← hr]
    exact ZMod.natCast_self o
  have h2 : (2 : ZMod o) * (-(r : ZMod o)) = 1 := by
    push_cast at h0
    linear_combination -h0
  have h16 : (16 : ZMod o) * (-(r : ZMod o)) ^ 4 = 1 := by
    linear_combination ((2 : ZMod o) ^ 3 * (-(r : ZMod o)) ^ 3 + (2 : ZMod o) ^ 2 * (-(r : ZMod o)) ^ 2 +
      2 * (-(r : ZMod o)) + 1) * h2
  obtain ⟨w, hw⟩ : ∃ w : (ZMod o)ˣ, (w : ZMod o) = 16 :=
    ⟨⟨16, (-(r : ZMod o)) ^ 4, h16, by rw [mul_comm]; exact h16⟩, rfl⟩
  obtain ⟨ix, hix⟩ : ∃ ix : ℕ → ℕ → (Fin 2 →₀ ℕ),
      ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨th, hth⟩ : ∃ th : Fin 2 → Derivation (ZMod o) (MvPowerSeries (Fin 2) (ZMod o))
      (MvPowerSeries (Fin 2) (ZMod o)),
      ∀ i, th i = (X i : MvPowerSeries (Fin 2) (ZMod o)) • pderiv (ZMod o) i := ⟨_, fun _ => rfl⟩
  obtain ⟨cx, hcxd⟩ : ∃ cx : ℕ → ZMod o,
      ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod o) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨cy, hcyd⟩ : ∃ cy : ℕ → ZMod o,
      ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod o) * (-324) ^ (i / 2) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : MvPowerSeries (Fin 2) (ZMod o), ∀ m k, coeff (ix m k) xi = cx m * cy k :=
    ⟨fun d => cx (d 0) * cy (d 1), fun m k => by
      show cx (ix m k 0) * cy (ix m k 1) = _
      rw [ix_zero ix hix, ix_one ix hix]⟩
  obtain ⟨iF, hF⟩ := ft_unit (ZMod o) w hw
  obtain ⟨G, H, E, -, I0, I1⟩ := cert_alg (th 0) (th 1) (X 0 : MvPowerSeries (Fin 2) (ZMod o)) (X 1) iF
    (th_X_self th hth 0) (th_X_ne th hth (by decide)) (th_X_ne th hth (by decide)) (th_X_self th hth 1) hF
  have star := star_coeff ix hix th hth cx cy xi hxi (cx_one _ cx hcxd) (cx_rec _ cx hcxd)
    (cy_one _ cy hcyd) (cy_rec _ cy hcyd) G H E I0 I1
  obtain ⟨y, hy⟩ := conv_back
    (fun j => coeff (ix (j + 1) j) (E * xi))
    (fun i => (214 + 260 * (i : ZMod o)) * (cx i * cy i))
    (by
      have s := star 0
      rw [cv_zero ix hix] at s
      push_cast at s ⊢
      linear_combination s)
    (by
      intro j
      have s := star (j + 1)
      rw [cv_succ ix hix] at s
      push_cast at s ⊢
      linear_combination s) m
  have hm1 : ((m : ZMod o) + 1) = 0 := by
    have := (CharP.intCast_eq_zero_iff (ZMod o) o ((m : ℤ) + 1)).mpr hm
    push_cast at this
    exact this
  rw [hm1, zero_mul] at hy
  have e1 : ∑ p ∈ antidiagonal m, (214 + 260 * (p.1 : ZMod o)) * (cx p.1 * cy p.1) *
      (Nat.centralBinom p.2 : ZMod o) =
      2 * (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) := by
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [cprime_eq (ZMod o) cx cy cI hcxd hcyd hcI]
    ring
  rw [e1] at hy
  have hz : (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) = 0 := by
    linear_combination (-(r : ZMod o)) * hy -
      (((∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) : ℤ)) : ZMod o) * h2
  exact (CharP.intCast_eq_zero_iff (ZMod o) o _).mp hz

/-- H3 of the first version of this reduction, now proved. -/
lemma h3_holds : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
    (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
  intro m
  obtain ⟨t, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd (n := m + 1) (by omega)
  have hmz : (m : ℤ) + 1 = 2 ^ t * (o : ℤ) := by exact_mod_cast hmo
  obtain ⟨cI, hcI⟩ : ∃ cI : ℕ → ℤ, ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hconv : ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) =
      ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cI i * (Nat.centralBinom j : ℤ)) m]
    rw [sum_even (fun i => cI i * (Nat.centralBinom (m - i) : ℤ))
      (fun i hi => by simp only [hcI, show ¬ (i % 2 = 0) by omega, if_false, zero_mul]) m]
    apply sum_congr rfl
    intro j _
    simp only [hcI, show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  have hodd : (o : ℤ) ∣ ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j *
      ((2 * j).choose j : ℤ) ^ 2 * ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    rw [← hconv]
    exact odd_part o ho m ⟨2 ^ t, by rw [hmz]; ring⟩ cI hcI
  have htwo : (2 : ℤ) ^ t ∣ ∑ j ∈ Finset.range (m / 2 + 1), (260 * (j : ℤ) + 107) * (-324) ^ j *
      ((2 * j).choose j : ℤ) ^ 2 * ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' : 2 * j ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    have hd := two_part t (2 * j) (m - 2 * j) ⟨o, by rw [← hmo]; omega⟩
    have hd' : (2 : ℤ) ^ t ∣ (2 : ℤ) ^ (2 * j) * (Nat.centralBinom (m - 2 * j) : ℤ) := by
      exact_mod_cast hd
    rw [← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
    have e : (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (Nat.centralBinom (m - 2 * j) : ℤ) =
        ((2 : ℤ) ^ (2 * j) * (Nat.centralBinom (m - 2 * j) : ℤ)) *
          ((260 * (j : ℤ) + 107) * (-81) ^ j * (Nat.centralBinom j : ℤ) ^ 2) := by
      rw [pow_mul, show (-324 : ℤ) = 2 ^ 2 * (-81) by norm_num, mul_pow]
      ring
    rw [e]
    exact Dvd.dvd.mul_right hd' _
  have hcop : IsCoprime ((2 : ℤ) ^ t) (o : ℤ) := by
    apply IsCoprime.pow_left
    obtain ⟨r, hr⟩ := ho
    exact ⟨-(r : ℤ), 1, by rw [hr]; push_cast; ring⟩
  rw [hmz]
  exact hcop.mul_dvd htwo hodd

end final

-- Part 5.

lemma t5c_sum_single (N i0 : ℕ) (hi0 : i0 < N) (f : ℕ → ℤ) (d v : ℤ) (hv : f i0 = v)
    (hf : ∀ i, i < N → i ≠ i0 → d ∣ f i) :
    d ∣ (∑ i ∈ range N, f i) - v := by
  rw [← Finset.add_sum_erase (range N) f (mem_range.mpr hi0), hv,
    show ∀ a b : ℤ, a + b - a = b from fun a b => by ring]
  apply dvd_sum
  intro i hi
  rw [mem_erase, mem_range] at hi
  exact hf i hi.2 hi.1

lemma t5c_dvd_sq (p k : ℕ) (hpp : p.Prime) (hk0 : k ≠ 0) (hkp : k ≠ p) :
    (p : ℤ) ^ 2 ∣ (p.choose k : ℤ) ^ 2 := by
  rcases lt_or_gt_of_ne hkp with h | h
  · apply pow_dvd_pow_of_dvd
    exact_mod_cast hpp.dvd_choose_self hk0 h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

lemma t5c_hc2 (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (j : ℕ) :
    cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 := by
  rw [hcI]
  simp only [show 2 * j % 2 = 0 by omega, if_true, show 2 * j / 2 = j by omega]

lemma t5c_hcodd (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (i : ℕ) (hi : i % 2 = 1) : cI i = 0 := by
  rw [hcI]
  simp only [show ¬ (i % 2 = 0) by omega, if_false]

/-- `C(2r, r) = (-4)^r C(m, r)` modulo `p = 2m+1`. -/
lemma cb_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (r : ℕ) (hr : r ≤ m) :
    (Nat.centralBinom r : ZMod p) = (-4) ^ r * (m.choose r : ZMod p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    have h1 : ((r : ZMod p) + 1) * (Nat.centralBinom (r + 1) : ZMod p) =
        2 * (2 * (r : ZMod p) + 1) * (Nat.centralBinom r : ZMod p) := by
      have := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.succ_mul_centralBinom_succ r)
      push_cast at this
      linear_combination this
    have h2 : (m.choose (r + 1) : ZMod p) * ((r : ZMod p) + 1) =
        (m.choose r : ZMod p) * ((m : ZMod p) - r) := by
      have := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.choose_succ_right_eq m r)
      push_cast [show r ≤ m by omega] at this
      exact this
    have hpz : (2 * (m : ZMod p) + 1) = 0 := by
      have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hp]; exact ZMod.natCast_self p
      exact_mod_cast h0
    have hne : ((r : ZMod p) + 1) ≠ 0 := by
      have h' : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact_mod_cast h'
    apply mul_left_cancel₀ hne
    linear_combination h1 + 2 * (2 * (r : ZMod p) + 1) * ih' +
      (2 * (-4 : ZMod p) ^ r * (m.choose r : ZMod p)) * hpz - (-4 : ZMod p) ^ (r + 1) * h2

/-- The integer sequence `B` of the Abel summation, given the divisibility `h3`. -/
lemma B_exists (h3 : ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
      (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ))
    (cI : ℕ → ℤ) (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0) :
    ∃ B : ℕ → ℤ, B 0 = cI 0 ∧
      ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1) := by
  have hc2 : ∀ j, cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 :=
    t5c_hc2 cI hcI
  have hcodd : ∀ i, i % 2 = 1 → cI i = 0 := t5c_hcodd cI hcI
  let e : ℕ → ℤ := fun m => ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ)
  have he : ∀ m : ℕ, ((m : ℤ) + 1) ∣ e m := by
    intro m
    have hconv : e m = ∑ j ∈ Finset.range (m / 2 + 1),
        (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ) := by
      simp only [e]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cI i * (Nat.centralBinom j : ℤ)) m]
      rw [sum_even (fun i => cI i * (Nat.centralBinom (m - i) : ℤ))
        (fun i hi => by simp only [hcodd i hi, zero_mul]) m]
      apply sum_congr rfl
      intro j _
      rw [hc2, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    rw [hconv]
    exact h3 m
  let E : ℕ → ℤ := fun m => e m / ((m : ℤ) + 1)
  have hE : ∀ m : ℕ, ((m : ℤ) + 1) * E m = ∑ q ∈ antidiagonal m, cI q.1 * (Nat.centralBinom q.2 : ℤ) :=
    fun m => Int.mul_ediv_cancel' (he m)
  let B : ℕ → ℤ := fun m => ∑ p ∈ antidiagonal m, E p.1 * (Nat.centralBinom p.2 : ℤ)
  have hB0 : B 0 = cI 0 := by
    have := hE 0
    simp only [B, Nat.cast_zero, zero_add, one_mul, Finset.Nat.antidiagonal_zero, sum_singleton,
      Nat.centralBinom_zero, Nat.cast_one, mul_one] at this ⊢
    exact this
  exact ⟨B, hB0, fun m => brec cI E hE m⟩

/-- `T(p) = p (130 (-324)^m C(2m,m)^2 + B(p-1))` modulo `p^2`. -/
lemma T_mod (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1)) :
    T p ≡ p * (130 * ((-324) ^ m * (Nat.centralBinom m : ℤ) ^ 2) + B (2 * m)) [ZMOD (p : ℤ) ^ 2] := by
  have hc2 : ∀ j, cI (2 * j) = (260 * (j : ℤ) + 107) * (-324) ^ j * (Nat.centralBinom j : ℤ) ^ 2 :=
    t5c_hc2 cI hcI
  have hcodd : ∀ i, i % 2 = 1 → cI i = 0 := t5c_hcodd cI hcI
  let col : ℕ → ℤ := fun k => ∑ i ∈ range p, (i.choose k : ℤ) ^ 2
  have hT : T p = ∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (p.choose (2 * j + 1) : ℤ) ^ 2)) +
      ∑ j ∈ range p, cI (2 * j) * col (2 * j) := by
    have step : T p = ∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        ∑ k ∈ range p, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 := by
      unfold T
      rw [sum_congr rfl (fun k hk => by rw [a_eq p k (mem_range.mp hk)])]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    rw [step, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have hw := wtSum p (2 * j)
    push_cast at hw
    have hsplit : ∑ k ∈ range p, (260 * (k : ℤ) + 237) * (k.choose (2 * j) : ℤ) ^ 2 =
        130 * ∑ k ∈ range p, (2 * (k : ℤ) - 2 * j + 1) * (k.choose (2 * j) : ℤ) ^ 2 +
          (260 * (j : ℤ) + 107) * ∑ k ∈ range p, (k.choose (2 * j) : ℤ) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    rw [hsplit, hw, hc2]
    simp only [col]
    ring
  have hS2 : ∑ j ∈ range p, cI (2 * j) * col (2 * j) =
      ∑ i ∈ range (4 * m + 1 + 1), B i * (-(p.choose (i + 1) : ℤ) ^ 2 *
        (2 * (p : ℤ) - 3 * (i : ℤ) - 3)) := by
    have hev := sum_even (fun i => cI i * col i) (fun i hi => by simp only [hcodd i hi, zero_mul])
      (4 * m + 1)
    rw [show (4 * m + 1) / 2 + 1 = p by omega] at hev
    rw [← hev, abel cI B col hB0 hrec (4 * m + 1)]
    have hcz : col (4 * m + 1 + 1) = 0 := col_zero p _ (by omega)
    rw [hcz, mul_zero, add_zero]
    apply sum_congr rfl
    intro i _
    simp only [col]
    rw [colRel p i]
  rw [hT, hS2, Int.modEq_iff_dvd]
  have hpZ : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hp
  have hC1 : p.choose (2 * m + 1) = 1 := by rw [← hp]; exact Nat.choose_self p
  have d1 : (p : ℤ) ^ 2 ∣ (∑ j ∈ range p, (-324 : ℤ) ^ j * (Nat.centralBinom j : ℤ) ^ 2 *
        (130 * ((2 * (j : ℤ) + 1) * (p.choose (2 * j + 1) : ℤ) ^ 2))) -
        (-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2 * (130 * (p : ℤ)) := by
    apply t5c_sum_single p m (by omega)
    · simp only [hC1, Nat.cast_one]
      linear_combination (-130 * ((-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2)) * hpZ
    · intro j hj hjm
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left
        (t5c_dvd_sq p (2 * j + 1) hpp (by omega) (by omega)) _) _) _
  have d2 : (p : ℤ) ^ 2 ∣ (∑ i ∈ range (4 * m + 1 + 1), B i * (-(p.choose (i + 1) : ℤ) ^ 2 *
        (2 * (p : ℤ) - 3 * (i : ℤ) - 3))) - B (2 * m) * (p : ℤ) := by
    apply t5c_sum_single (4 * m + 1 + 1) (2 * m) (by omega)
    · simp only [hC1, Nat.cast_one]
      push_cast
      linear_combination (-3 * B (2 * m)) * hpZ
    · intro i hi him
      apply Dvd.dvd.mul_left
      apply Dvd.dvd.mul_right
      rw [dvd_neg]
      exact t5c_dvd_sq p (i + 1) hpp (by omega) (by omega)
  obtain ⟨k1, hk1⟩ := d1
  obtain ⟨k2, hk2⟩ := d2
  refine ⟨-(k1 + k2), ?_⟩
  linear_combination (-1 : ℤ) * hk1 - hk2

/-- `(-324)^m C(2m,m)^2 = (-1)^m` modulo `p = 2m+1 ≥ 5`. -/
lemma cb_sq_mod (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    (-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2 ≡ (-1) ^ m [ZMOD p] := by
  have := Fact.mk hpp
  have hcb := cb_mod p m hp m le_rfl
  rw [Nat.choose_self, Nat.cast_one, mul_one] at hcb
  have h72 : ¬ p ∣ 72 := by
    intro hd
    have h' : p ∣ 2 ^ 3 * 3 ^ 2 := by simpa using hd
    rcases (Nat.Prime.dvd_mul hpp).mp h' with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpp.dvd_of_dvd_pow h); omega
  have h72' : (72 : ZMod p) ≠ 0 := by
    intro h0
    apply h72
    have h1 : ((72 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    exact (CharP.cast_eq_zero_iff (ZMod p) p 72).mp h1
  have hF := ZMod.pow_card_sub_one_eq_one h72'
  rw [show p - 1 = 2 * m by omega, pow_mul] at hF
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [hcb]
  have e1 : ((-4 : ZMod p) ^ m) ^ 2 = 16 ^ m := by
    rw [← pow_mul, pow_mul']; norm_num
  have e2 : (-324 : ZMod p) ^ m * 16 ^ m = (-1) ^ m * (72 ^ 2) ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [e1, e2, hF, mul_one]

lemma jac_neg_one (p m : ℕ) (hp : p = 2 * m + 1) : jacobiSym (-1) p = (-1) ^ m := by
  rw [jacobiSym.at_neg_one ⟨m, hp⟩]
  rcases Nat.even_or_odd m with he | ho
  · rw [ZMod.χ₄_nat_one_mod_four (by obtain ⟨r, hr⟩ := he; omega), he.neg_one_pow]
  · rw [ZMod.χ₄_nat_three_mod_four (by obtain ⟨r, hr⟩ := ho; omega), ho.neg_one_pow]

/-- Part 5 for `p = 2m+1 ≥ 5`, once `B(p-1) = 107` modulo `p`. -/
lemma part5_of (p m : ℕ) (hpp : p.Prime) (hp : p = 2 * m + 1) (h5 : 5 ≤ p) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1))
    (hB : B (2 * m) ≡ 107 [ZMOD p]) :
    T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2] := by
  have h1 := T_mod p m hpp hp cI B hcI hB0 hrec
  have h2 := cb_sq_mod p m hpp hp h5
  rw [jac_neg_one p m hp]
  refine h1.trans ?_
  have h3 : 130 * ((-324 : ℤ) ^ m * (Nat.centralBinom m : ℤ) ^ 2) + B (2 * m) ≡
      130 * (-1) ^ m + 107 [ZMOD p] := (h2.mul_left 130).add hB
  have h4 := Int.ModEq.mul_left' (c := (p : ℤ)) h3
  rw [sq (p : ℤ)]
  exact h4

/-- Part 5 for `p = 5`, by direct computation. -/
lemma T_five : T 5 ≡ 5 * (130 * jacobiSym (-1) 5 + 107) [ZMOD (5 : ℤ) ^ 2] := by
  rw [jac_neg_one 5 2 rfl]
  have hT : T 5 = 4753537385 := by
    unfold T a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
  rw [hT]
  decide

/-- `C(2m, j) = (-1)^j` modulo `p = 2m+1`. -/
lemma choose_pred_mod (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (j : ℕ) (hj : j ≤ 2 * m) :
    ((2 * m).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_succ_succ (2 * m) j
    have hdvd : p ∣ (2 * m + 1).choose (j + 1) := by
      rw [← hp]
      exact (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have h0 : (((2 * m + 1).choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdvd
    rw [h1] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

section mainpoly
open Polynomial

/-- Coefficients of `(b X + c)^(2m)` when `C(2m, j) = (-1)^j`. -/
lemma Lpow_coeff {A : Type*} [CommRing A] (m : ℕ) (b c : A)
    (hch : ∀ j ≤ 2 * m, ((2 * m).choose j : A) = (-1) ^ j) (j : ℕ) :
    ((C b * X + C c) ^ (2 * m)).coeff j =
      if j ≤ 2 * m then (-1) ^ j * b ^ j * c ^ (2 * m - j) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ range (2 * m + 1),
      ((C b * X) ^ k * C c ^ (2 * m - k) * ((2 * m).choose k : A[X])).coeff j =
        if j = k then b ^ k * c ^ (2 * m - k) * ((2 * m).choose k : A) else 0 := by
    intro k _
    rw [show (C b * X) ^ k * C c ^ (2 * m - k) * ((2 * m).choose k : A[X]) =
      C (b ^ k * c ^ (2 * m - k) * ((2 * m).choose k : A)) * X ^ k by
        simp only [mul_pow, map_mul, map_pow, map_natCast]; ring]
    rw [coeff_C_mul_X_pow]
  rw [sum_congr rfl hterm, sum_ite_eq]
  split_ifs with h1 h2 h2
  · rw [hch j h2]; ring
  · simp only [mem_range] at h1; omega
  · simp only [mem_range] at h1; omega
  · rfl

/-- The two coefficients `2m` and `4m+1` of `M (b X + c)^(2m)` combine to the homogenised `M`. -/
lemma hom_coeff {A : Type*} [CommRing A] (m : ℕ) (b c : A)
    (hch : ∀ j ≤ 2 * m, ((2 * m).choose j : A) = (-1) ^ j) (M : A[X])
    (hM : M.natDegree ≤ 4 * m + 1) :
    b ^ (2 * m + 1) * (M * (C b * X + C c) ^ (2 * m)).coeff (2 * m) -
        c ^ (2 * m + 1) * (M * (C b * X + C c) ^ (2 * m)).coeff (4 * m + 1) =
      ∑ i ∈ range (4 * m + 2), M.coeff i * (-c) ^ i * b ^ (4 * m + 1 - i) := by
  have hMs : M = ∑ i ∈ range (4 * m + 2), C (M.coeff i) * X ^ i := by
    conv_lhs => rw [M.as_sum_range' (4 * m + 2) (by omega)]
    simp only [C_mul_X_pow_eq_monomial]
  have hc : ∀ n, (M * (C b * X + C c) ^ (2 * m)).coeff n =
      ∑ i ∈ range (4 * m + 2), M.coeff i *
        (if i ≤ n then ((C b * X + C c) ^ (2 * m)).coeff (n - i) else 0) := by
    intro n
    conv_lhs => rw [hMs]
    rw [sum_mul, finsetSum_coeff]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hc, hc, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [Lpow_coeff m b c hch]
  by_cases h : i ≤ 2 * m
  · rw [if_pos h, if_pos (by omega : 2 * m - i ≤ 2 * m), if_pos (by omega : i ≤ 4 * m + 1),
      if_neg (by omega : ¬ (4 * m + 1 - i ≤ 2 * m))]
    have ex1 : 2 * m - (2 * m - i) = i := by omega
    have ex2 : 4 * m + 1 - i = (2 * m + 1) + (2 * m - i) := by omega
    rw [ex1, ex2, neg_pow c i, neg_one_pow_eq_pow_mod_two (2 * m - i),
      neg_one_pow_eq_pow_mod_two i, show (2 * m - i) % 2 = i % 2 by omega]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * m + 1 + k := ⟨i - (2 * m + 1), by omega⟩
    rw [if_neg h, if_pos (by omega : 2 * m + 1 + k ≤ 4 * m + 1),
      if_pos (by omega : 4 * m + 1 - (2 * m + 1 + k) ≤ 2 * m)]
    have ex1 : 4 * m + 1 - (2 * m + 1 + k) = 2 * m - k := by omega
    have ex2 : 2 * m - (2 * m - k) = k := by omega
    rw [ex1, ex2, neg_pow c, neg_one_pow_eq_pow_mod_two (2 * m - k),
      neg_one_pow_eq_pow_mod_two (2 * m + 1 + k)]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [show (2 * m - k) % 2 = 0 by omega, show (2 * m + 1 + k) % 2 = 1 by omega]
      ring
    · rw [show (2 * m - k) % 2 = 1 by omega, show (2 * m + 1 + k) % 2 = 0 by omega]
      ring

lemma natDegree_M {A : Type*} [CommRing A] (m : ℕ) (G D t : A) :
    ((C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m).natDegree ≤
      4 * m + 1 := by
  have h1 : (C G + C D * X : A[X]).natDegree ≤ 1 := by compute_degree
  have h2 : ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2) : A[X]).natDegree ≤ 4 := by
    compute_degree
  calc _ ≤ (C G + C D * X : A[X]).natDegree +
        (((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2) : A[X]) ^ m).natDegree := natDegree_mul_le
    _ ≤ 1 + m * 4 := add_le_add h1 (natDegree_pow_le.trans (Nat.mul_le_mul_left m h2))
    _ = 4 * m + 1 := by ring

/-- The homogenised `M` at the root of `b X + c`. -/
lemma hom_eval {A : Type*} [CommRing A] [IsDomain A] (m : ℕ) (b c G D t S h0 : A) (hb : b ≠ 0)
    (id1 : b * G - c * D = -S)
    (id2 : (c ^ 2 + 1296 * t ^ 2 * b ^ 2) * (b ^ 2 - 4 * c ^ 2) = h0) :
    ∑ i ∈ range (4 * m + 2),
        ((C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m).coeff i *
          (-c) ^ i * b ^ (4 * m + 1 - i) = -S * h0 ^ m := by
  have hdeg := natDegree_M m G D t
  obtain ⟨M, hM⟩ : ∃ M : A[X],
      M = (C G + C D * X) * ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)) ^ m := ⟨_, rfl⟩
  rw [← hM] at hdeg ⊢
  have hinj : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have hb' : algebraMap A (FractionRing A) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  obtain ⟨y, hyb⟩ : ∃ y : FractionRing A,
      algebraMap A (FractionRing A) b * y = -algebraMap A (FractionRing A) c :=
    ⟨-algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) b, by field_simp⟩
  apply hinj
  have hsum : algebraMap A (FractionRing A)
      (∑ i ∈ range (4 * m + 2), M.coeff i * (-c) ^ i * b ^ (4 * m + 1 - i)) =
      algebraMap A (FractionRing A) b ^ (4 * m + 1) * M.eval₂ (algebraMap A (FractionRing A)) y := by
    rw [eval₂_eq_sum_range' (algebraMap A (FractionRing A)) (by omega : M.natDegree < 4 * m + 2),
      map_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have e : 4 * m + 1 = i + (4 * m + 1 - i) := by omega
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, ← hyb]
    conv_rhs => rw [e]
    ring
  have hN : algebraMap A (FractionRing A) b *
      (C G + C D * X).eval₂ (algebraMap A (FractionRing A)) y = algebraMap A (FractionRing A) (-S) := by
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
    rw [← id1, map_sub, map_mul, map_mul]
    linear_combination algebraMap A (FractionRing A) D * hyb
  have hH : algebraMap A (FractionRing A) b ^ 4 *
      ((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)).eval₂ (algebraMap A (FractionRing A)) y =
      algebraMap A (FractionRing A) h0 := by
    simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_sub, eval₂_one]
    rw [← id2]
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
    linear_combination (algebraMap A (FractionRing A) b * y - algebraMap A (FractionRing A) c) *
      (algebraMap A (FractionRing A) b ^ 2 -
        4 * ((algebraMap A (FractionRing A) b * y) ^ 2 + algebraMap A (FractionRing A) c ^ 2) -
        4 * (1296 * algebraMap A (FractionRing A) t ^ 2 * algebraMap A (FractionRing A) b ^ 2)) * hyb
  have hev : M.eval₂ (algebraMap A (FractionRing A)) y =
      (C G + C D * X).eval₂ (algebraMap A (FractionRing A)) y *
        (((X ^ 2 + C (1296 * t ^ 2)) * (1 - C 4 * X ^ 2)).eval₂ (algebraMap A (FractionRing A)) y) ^ m := by
    rw [hM, eval₂_mul, eval₂_pow]
  rw [hsum, hev, show algebraMap A (FractionRing A) (-S * h0 ^ m) =
      algebraMap A (FractionRing A) (-S) * algebraMap A (FractionRing A) h0 ^ m by
    rw [map_mul, map_pow], ← hN, ← hH]
  ring

/-- Applying `contract p` after multiplying by `X`. -/
lemma contract_step (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (b c S U V : (ZMod p)[X])
    (h : b ^ p * U - c ^ p * V = -(S ^ p * (X ^ (2 * m) * (1 - C 4 * X) ^ m))) :
    b * contract p (X * U) - c * contract p (X * V) = -(X * S) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcs : ∀ f g : (ZMod p)[X], contract p (f - g) = contract p f - contract p g := by
    intro f g; ext n; simp only [coeff_contract hp0, coeff_sub]
  have hcn : ∀ f : (ZMod p)[X], contract p (-f) = -contract p f := by
    intro f; ext n; simp only [coeff_contract hp0, coeff_neg]
  have hdeg : ((1 - C 4 * X) ^ m : (ZMod p)[X]).natDegree ≤ m := by
    have h1 : (1 - C 4 * X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree
    calc _ ≤ m * (1 - C 4 * X : (ZMod p)[X]).natDegree := natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m h1
      _ = m := by ring
  have hQ : contract p (X ^ p * (1 - C 4 * X) ^ m) = (X : (ZMod p)[X]) := by
    ext n
    rw [coeff_contract hp0, coeff_X_pow_mul', coeff_X]
    by_cases h0 : n = 0
    · subst h0
      rw [if_neg (show ¬ (p ≤ 0 * p) by omega), if_neg (show ¬ (1 = 0) by omega)]
    by_cases h1 : n = 1
    · subst h1
      rw [if_pos (show p ≤ 1 * p by omega), if_pos rfl, show 1 * p - p = 0 by omega,
        coeff_zero_eq_eval_zero]
      simp
    · have h2 : 2 * p ≤ n * p := Nat.mul_le_mul_right p (by omega)
      rw [if_neg (show ¬ (1 = n) by omega), if_pos (show p ≤ n * p by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hXp : (X : (ZMod p)[X]) ^ p = X * X ^ (2 * m) := by
    rw [← pow_succ']
    exact congrArg (fun k => (X : (ZMod p)[X]) ^ k) hp
  have h2 : (X * U) * expand (ZMod p) p b - (X * V) * expand (ZMod p) p c =
      -((X ^ p * (1 - C 4 * X) ^ m) * expand (ZMod p) p S) := by
    rw [ZMod.expand_card, ZMod.expand_card, ZMod.expand_card, hXp]
    linear_combination X * h
  have h3 := congrArg (contract p) h2
  rw [hcs, hcn, contract_mul_expand hp0, contract_mul_expand hp0, contract_mul_expand hp0,
    hQ] at h3
  linear_combination h3

/-- A Bezout certificate forces a low-degree solution of `b P = c Q` with `Q(0) = 0` to vanish. -/
lemma bezout_zero (p : ℕ) [Fact p.Prime] (b c x y P Q : (ZMod p)[X]) (D : ZMod p) (hD : D ≠ 0)
    (hbez : x * b + y * c = C D) (hb7 : b.natDegree = 7) (hb0 : b.coeff 0 ≠ 0)
    (hQ : Q.natDegree ≤ 7) (hQ0 : Q.coeff 0 = 0) (hPQ : b * P = c * Q) : Q = 0 := by
  have hdvd : b ∣ C D * Q := ⟨x * Q + y * P, by linear_combination (-Q) * hbez - y * hPQ⟩
  have hu : IsUnit (C D : (ZMod p)[X]) := isUnit_C.mpr hD.isUnit
  obtain ⟨r, hr⟩ := hu.dvd_mul_left.mp hdvd
  have hbne : b ≠ 0 := by
    rintro rfl
    simp at hb7
  by_contra hQne
  have hrne : r ≠ 0 := by
    rintro rfl
    apply hQne
    rw [hr, mul_zero]
  have hdeg := natDegree_mul hbne hrne
  rw [← hr, hb7] at hdeg
  have hr0 : r.natDegree = 0 := by omega
  have hc0 : Q.coeff 0 = b.coeff 0 * r.coeff 0 := by rw [hr, mul_coeff_zero]
  rw [hQ0] at hc0
  have hrc : r.coeff 0 = 0 := by
    rcases mul_eq_zero.mp hc0.symm with h | h
    · exact absurd h hb0
    · exact h
  apply hrne
  rw [eq_C_of_natDegree_eq_zero hr0, hrc, map_zero]

lemma cdeg_add {R : Type*} [CommRing R] (f g : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ d) :
    ∀ n, ((f + g).coeff n).natDegree ≤ d := by
  intro n
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hf n) (hg n))

lemma cdeg_sub {R : Type*} [CommRing R] (f g : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ d) :
    ∀ n, ((f - g).coeff n).natDegree ≤ d := by
  intro n
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hf n) (hg n))

lemma cdeg_mul {R : Type*} [CommRing R] (f g : R[X][X]) (d e : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (hg : ∀ n, (g.coeff n).natDegree ≤ e) :
    ∀ n, ((f * g).coeff n).natDegree ≤ d + e := by
  intro n
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro x _
  exact natDegree_mul_le.trans (add_le_add (hf _) (hg _))

lemma cdeg_C {R : Type*} [CommRing R] (a : R[X]) :
    ∀ n, ((C a : R[X][X]).coeff n).natDegree ≤ a.natDegree := by
  intro n
  rw [coeff_C]
  split_ifs <;> simp

lemma cdeg_X {R : Type*} [CommRing R] : ∀ n, ((X : R[X][X]).coeff n).natDegree ≤ 0 := by
  intro n
  rw [coeff_X]
  split_ifs <;> simp

lemma cdeg_one {R : Type*} [CommRing R] : ∀ n, ((1 : R[X][X]).coeff n).natDegree ≤ 0 := by
  intro n
  rw [coeff_one]
  split_ifs <;> simp

lemma cdeg_pow {R : Type*} [CommRing R] (f : R[X][X]) (d : ℕ)
    (hf : ∀ n, (f.coeff n).natDegree ≤ d) (k : ℕ) :
    ∀ n, ((f ^ k).coeff n).natDegree ≤ k * d := by
  induction k with
  | zero => intro n; rw [pow_zero, zero_mul]; exact cdeg_one n
  | succ k ih =>
    intro n
    rw [pow_succ, Nat.succ_mul]
    exact cdeg_mul _ _ _ _ ih hf n

/-- Nonvanishing of numbers built from the primes `2, 3, 5` modulo `p ≥ 7`. -/
lemma small_ne_zero (p : ℕ) [Fact p.Prime] (h7 : 7 ≤ p) (a b c : ℕ) :
    ((2 ^ a * 3 ^ b * 5 ^ c : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
  have hpr : p.Prime := Fact.out
  rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hpr).mp h with h | h
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hpr.dvd_of_dvd_pow h); omega

/-- The main lemma modulo `p`: the coefficient of `u^(2p-1) t^(p-1)`. -/
lemma main_poly (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p)
    (al be G1 D1 : (ZMod p)[X])
    (hal : al = 68 + 24912 * X - 477576 * X ^ 2 + 46656 * X ^ 3 + 22694499 * X ^ 4 -
      60466176 * X ^ 5 - 34012224 * X ^ 6)
    (hbe : be = 16 - 416 * X + 34065 * X ^ 2 - 492318 * X ^ 3 + 4794633 * X ^ 4 -
      24420042 * X ^ 5 + 64245312 * X ^ 6 - 68024448 * X ^ 7)
    (hG1 : G1 = -580 + 25344 * X + 3628152 * X ^ 2 - 58879872 * X ^ 3 + 70642287 * X ^ 4 +
      1107286848 * X ^ 5 - 2074745664 * X ^ 6)
    (hD1 : D1 = 3424 - 83682 * X + 4578606 * X ^ 2 - 53088696 * X ^ 3 + 367980246 * X ^ 4 -
      1216881792 * X ^ 5 + 1564562304 * X ^ 6) :
    (((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod p)[X][X]).coeff
        (4 * m + 1)).coeff (2 * m) = 3424 := by
  subst hp
  have hp0 : 2 * m + 1 ≠ 0 := by omega
  -- the polynomials S0 and the Bezout pair
  obtain ⟨S0, hS0⟩ : ∃ S0 : (ZMod (2 * m + 1))[X], S0 = 9280 - 413952 * X + 51858684 * X ^ 2 -
      2106059616 * X ^ 3 + 16617359628 * X ^ 4 + 257585594832 * X ^ 5 -
      15093991356381 * X ^ 6 + 265863595803660 * X ^ 7 - 2233634618190159 * X ^ 8 +
      10025674646191128 * X ^ 9 - 19544291290136448 * X ^ 10 - 20426643003515904 * X ^ 11 +
      155401015571582976 * X ^ 12 - 194347672079597568 * X ^ 13 := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ xb : (ZMod (2 * m + 1))[X], xb = 238418579101562500 +
      6532317306145219536 * X - 176622764467579475832 * X ^ 2 + 138643696147579031520 * X ^ 3 +
      7925488708029940508067 * X ^ 4 - 22041332317889397955584 * X ^ 5 -
      12305801957819567565888 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨yb, hyb⟩ : ∃ yb : (ZMod (2 * m + 1))[X], yb = -78455117530492832 -
      9174217328491267521 * X + 150600304603582774686 * X ^ 2 - 1604561279149235828745 * X ^ 3 +
      8511501080592212577354 * X ^ 4 - 22915590467905516392000 * X ^ 5 +
      24611603915639135131776 * X ^ 6 := ⟨_, rfl⟩
  have id1 : be * G1 - X * al * D1 = -S0 := by
    rw [hbe, hG1, hal, hD1, hS0]; ring
  have id2 : ((X * al) ^ 2 + 1296 * X ^ 2 * be ^ 2) * (be ^ 2 - 4 * (X * al) ^ 2) =
      X ^ 2 * (1 - C 4 * X) * S0 ^ 2 := by
    rw [hbe, hal, hS0, show (C 4 : (ZMod (2 * m + 1))[X]) = 4 from map_ofNat C 4]; ring
  have hbez : xb * be + yb * (X * al) = C 3814697265625000000 := by
    rw [hxb, hyb, hbe, hal,
      show (C 3814697265625000000 : (ZMod (2 * m + 1))[X]) = 3814697265625000000 from
        map_ofNat C _]
    ring
  -- small facts
  have h16 : (16 : ZMod (2 * m + 1)) ≠ 0 := by simpa using small_ne_zero (2 * m + 1) h7 4 0 0
  have hD : (3814697265625000000 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using small_ne_zero (2 * m + 1) h7 6 0 24
  have hbe0 : be.coeff 0 = 16 := by
    rw [hbe, coeff_zero_eq_eval_zero]; simp
  have hD10 : D1.coeff 0 = 3424 := by
    rw [hD1, coeff_zero_eq_eval_zero]; simp
  have hbne : be ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hbe0
    exact h16 hbe0.symm
  have hdbe : be.natDegree ≤ 7 := by rw [hbe]; compute_degree
  have hbe7 : be.natDegree = 7 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero hdbe
    have hc7 : be.coeff 7 = -68024448 := by
      rw [hbe]
      simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_X_pow, coeff_X]
      norm_num
    rw [hc7, neg_ne_zero]
    simpa using small_ne_zero (2 * m + 1) h7 7 12 0
  have hdG1 : G1.natDegree ≤ 6 := by rw [hG1]; compute_degree
  have hdD1 : D1.natDegree ≤ 6 := by rw [hD1]; compute_degree
  have hdal : (X * al).natDegree ≤ 7 := by rw [hal]; compute_degree
  have h1296 : (1296 * X ^ 2 : (ZMod (2 * m + 1))[X]).natDegree ≤ 2 := by compute_degree
  have hch : ∀ j ≤ 2 * m, ((2 * m).choose j : (ZMod (2 * m + 1))[X]) = (-1) ^ j := by
    intro j hj
    have := congrArg (C : ZMod (2 * m + 1) → (ZMod (2 * m + 1))[X])
      (choose_pred_mod (2 * m + 1) m rfl j hj)
    simpa using this
  -- the coefficients U0, V0
  have hreord : (C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m =
      ((C G1 + C D1 * X) * ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m) *
        (C be * X + C (X * al)) ^ (2 * m) := by ring
  obtain ⟨U0, hU0⟩ : ∃ U0, U0 = ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod (2 * m + 1))[X][X]).coeff
        (2 * m) := ⟨_, rfl⟩
  obtain ⟨V0, hV0⟩ : ∃ V0, V0 = ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod (2 * m + 1))[X][X]).coeff
        (4 * m + 1) := ⟨_, rfl⟩
  rw [← hV0]
  have E1 := hom_coeff m be (X * al) hch _ (natDegree_M m G1 D1 X)
  rw [← hreord, ← hU0, ← hV0] at E1
  have E2 := hom_eval m be (X * al) G1 D1 X S0 _ hbne id1 id2
  have E4 : be ^ (2 * m + 1) * U0 - (X * al) ^ (2 * m + 1) * V0 =
      -(S0 ^ (2 * m + 1) * (X ^ (2 * m) * (1 - C 4 * X) ^ m)) := by
    rw [E1, E2, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
  have E5 := contract_step (2 * m + 1) m rfl be (X * al) S0 U0 V0 E4
  have hPQ : be * (contract (2 * m + 1) (X * U0) - X * G1) =
      X * al * (contract (2 * m + 1) (X * V0) - X * D1) := by
    linear_combination E5 - X * id1
  -- degree of V0
  have cN : ∀ n, ((C G1 + C D1 * X : (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 6 :=
    cdeg_add _ _ 6 (fun n => (cdeg_C G1 n).trans hdG1)
      (fun n => (cdeg_mul _ _ _ _ (cdeg_C D1) cdeg_X n).trans (by omega))
  have cL : ∀ n, ((C be * X + C (X * al) : (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 7 :=
    cdeg_add _ _ 7 (fun n => (cdeg_mul _ _ _ _ (cdeg_C be) cdeg_X n).trans (by omega))
      (fun n => (cdeg_C (X * al) n).trans hdal)
  have ch : ∀ n, (((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2) :
      (ZMod (2 * m + 1))[X][X]).coeff n).natDegree ≤ 2 + 0 :=
    cdeg_mul _ _ _ _
      (cdeg_add _ _ 2 (fun n => (cdeg_pow _ _ cdeg_X 2 n).trans (by omega))
        (fun n => (cdeg_C _ n).trans h1296))
      (cdeg_sub _ _ 0 cdeg_one
        (fun n => (cdeg_mul _ _ _ _ (cdeg_C 4) (cdeg_pow _ _ cdeg_X 2) n).trans (by simp)))
  have cg := cdeg_mul _ _ _ _ (cdeg_mul _ _ _ _ cN (cdeg_pow _ _ cL (2 * m))) (cdeg_pow _ _ ch m)
  have hV0deg : V0.natDegree ≤ 16 * m + 6 := by
    rw [hV0]
    exact (cg (4 * m + 1)).trans (by ring_nf; omega)
  have hcV : (contract (2 * m + 1) (X * V0)).natDegree ≤ 7 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_contract hp0]
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (X * V0).natDegree ≤ 16 * m + 7 :=
      natDegree_mul_le.trans (by have := natDegree_X_le (R := ZMod (2 * m + 1)); omega)
    have h2 : 8 * (2 * m + 1) ≤ N * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hQdeg : (contract (2 * m + 1) (X * V0) - X * D1).natDegree ≤ 7 := by
    refine (natDegree_sub_le _ _).trans (max_le hcV ?_)
    exact natDegree_mul_le.trans (by have := natDegree_X_le (R := ZMod (2 * m + 1)); omega)
  have hQ0 : (contract (2 * m + 1) (X * V0) - X * D1).coeff 0 = 0 := by
    rw [coeff_sub, coeff_contract hp0, zero_mul, coeff_X_mul_zero, coeff_X_mul_zero, sub_zero]
  have hQ := bezout_zero (2 * m + 1) be (X * al) xb yb _ _ _ hD hbez hbe7
    (by rw [hbe0]; exact h16) hQdeg hQ0 hPQ
  have hfin : (contract (2 * m + 1) (X * V0)).coeff 1 = (X * D1).coeff 1 := by
    rw [sub_eq_zero.mp hQ]
  have hX1 : (X * D1 : (ZMod (2 * m + 1))[X]).coeff 1 = D1.coeff 0 := coeff_X_mul D1 0
  rw [coeff_contract hp0, one_mul, coeff_X_mul, hX1, hD10] at hfin
  exact hfin

end mainpoly

section bridge
open MvPowerSeries

lemma t5b_key (x y x' y' : ℕ) :
    (Finsupp.single 0 x + Finsupp.single 1 y : Fin 2 →₀ ℕ) = Finsupp.single 0 x' + Finsupp.single 1 y' ↔
      x = x' ∧ y = y' := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma t5b_rho_mono {R : Type*} [CommRing R] (n k : ℕ) (r : R) :
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C : R →+* MvPowerSeries (Fin 2) R)
        ((X 0 : MvPowerSeries (Fin 2) R) * X 1)) (X 0) (Polynomial.monomial n (Polynomial.monomial k r))
      = monomial (Finsupp.single 0 (n + k) + Finsupp.single 1 k) r := by
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  rw [show (C r : MvPowerSeries (Fin 2) R) * ((X 0 : MvPowerSeries (Fin 2) R) * X 1) ^ k * X 0 ^ n
      = C r * (X 0 ^ (n + k) * X 1 ^ k) by ring, X_pow_eq, X_pow_eq, monomial_mul_monomial,
    ← monomial_zero_eq_C_apply, monomial_mul_monomial]
  simp only [zero_add, mul_one]

/-- Coefficients of `ρ Y`, where `ρ` sends the outer variable `u` to `X 0` and the inner
variable `t` to `X 0 * X 1`, so that `ρ (u^a t^b) = X 0 ^ (a + b) * X 1 ^ b`. -/
lemma rho_coeff {R : Type*} [CommRing R] (Y : Polynomial (Polynomial R)) (a b : ℕ) :
    coeff (Finsupp.single 0 (a + b) + Finsupp.single 1 b)
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (C : R →+* MvPowerSeries (Fin 2) R)
        ((X 0 : MvPowerSeries (Fin 2) R) * X 1)) (X 0) Y) = (Y.coeff a).coeff b := by
  induction Y using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial k r =>
      rw [t5b_rho_mono, MvPowerSeries.coeff_monomial]
      have key : (Finsupp.single 0 (a + b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) =
          Finsupp.single 0 (n + k) + Finsupp.single 1 k ↔ n = a ∧ k = b := by
        rw [t5b_key]; omega
      simp only [key]
      by_cases h1 : n = a <;> by_cases h2 : k = b <;> simp [h1, h2, Polynomial.coeff_monomial]

end bridge

section box
open MvPowerSeries



/-- Coefficients in the box `[0, A] × [0, B]` of a product only see the box. -/
lemma box_mul {R : Type*} [CommRing R] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (A B : ℕ) (f f' g g' : MvPowerSeries (Fin 2) R)
    (hf : ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) f = coeff (ix a b) f')
    (hg : ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) g = coeff (ix a b) g') :
    ∀ a b, a ≤ A → b ≤ B → coeff (ix a b) (f * g) = coeff (ix a b) (f' * g') := by
  intro a b ha hb
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h0 : q.1 0 + q.2 0 = a := by
    have := congrArg (fun f => f 0) hq
    simpa [hix] using this
  have h1 : q.1 1 + q.2 1 = b := by
    have := congrArg (fun f => f 1) hq
    simpa [hix] using this
  have e1 : q.1 = ix (q.1 0) (q.1 1) := by
    rw [hix]; ext i; fin_cases i <;> simp
  have e2 : q.2 = ix (q.2 0) (q.2 1) := by
    rw [hix]; ext i; fin_cases i <;> simp
  rw [e1, e2, hf (q.1 0) (q.1 1) (by omega) (by omega), hg (q.2 0) (q.2 1) (by omega) (by omega)]

/-- `Ft^p = Ft(u^p, v^p)` is `16` in the box `[0, p] × [0, p-1]`. -/
lemma ft_frob (p : ℕ) [Fact p.Prime] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Ft : MvPowerSeries (Fin 2) (ZMod p))
    (hFt : Ft = -68024448 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16) :
    ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (Ft ^ p) = coeff (ix a b) (16 : MvPowerSeries (Fin 2) (ZMod p)) := by
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  have hinj : Function.Injective (algebraMap (ZMod p) (MvPowerSeries (Fin 2) (ZMod p))) := by
    intro x y h
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
    simpa using MvPowerSeries.C_injective h
  have : CharP (MvPowerSeries (Fin 2) (ZMod p)) p := charP_of_injective_algebraMap hinj p
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries (Fin 2) (ZMod p), Ft = 16 + X 1 * G :=
    ⟨-68024448 * X 0 ^ 7 * X 1 ^ 6 - 34012224 * X 0 ^ 6 * X 1 ^ 6 + 64245312 * X 0 ^ 6 * X 1 ^ 5
      - 60466176 * X 0 ^ 5 * X 1 ^ 5 - 24420042 * X 0 ^ 5 * X 1 ^ 4 + 22694499 * X 0 ^ 4 * X 1 ^ 4
      + 4794633 * X 0 ^ 4 * X 1 ^ 3 + 46656 * X 0 ^ 3 * X 1 ^ 3 - 492318 * X 0 ^ 3 * X 1 ^ 2
      - 477576 * X 0 ^ 2 * X 1 ^ 2 + 34065 * X 0 ^ 2 * X 1 + 24912 * X 0 * X 1 - 416 * X 0 + 68,
      by rw [hFt]; ring⟩
  intro a b ha hb
  rw [hG, ← frobenius_def (R := MvPowerSeries (Fin 2) (ZMod p)) p]
  simp only [map_add, map_mul, map_ofNat, frobenius_def]
  rw [X_pow_eq, coeff_monomial_mul, if_neg, add_zero]
  intro h
  have h1 := h 1
  rw [hix] at h1
  simp at h1
  omega

/-- In the box, the inverse of `Ft` is `Ft^(p-1) / 16`. -/
lemma inv_box (p : ℕ) [Fact p.Prime] (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Ft iF : MvPowerSeries (Fin 2) (ZMod p)) (hF : Ft * iF = 1)
    (hFp : ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (Ft ^ p) = coeff (ix a b) (16 : MvPowerSeries (Fin 2) (ZMod p)))
    (i16 : ZMod p) (h16 : 16 * i16 = 1) :
    ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) iF = coeff (ix a b) (Ft ^ (p - 1) * C i16) := by
  have hpp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hpp.one_lt.le
  have e1 : Ft ^ (p - 1) * iF ^ p = iF := by
    calc Ft ^ (p - 1) * iF ^ p = Ft ^ (p - 1) * (iF ^ (p - 1) * iF) := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
      _ = (Ft * iF) ^ (p - 1) * iF := by rw [mul_pow, mul_assoc]
      _ = iF := by rw [hF, one_pow, one_mul]
  have e2 : Ft ^ p * iF ^ p = 1 := by rw [← mul_pow, hF, one_pow]
  have e3 : C i16 * (16 : MvPowerSeries (Fin 2) (ZMod p)) = 1 := by
    rw [← map_ofNat (C : ZMod p →+* MvPowerSeries (Fin 2) (ZMod p)) 16, ← map_mul, mul_comm, h16,
      map_one]
  have sA : ∀ a b, a ≤ p → b ≤ p - 1 →
      coeff (ix a b) (16 * iF ^ p) = coeff (ix a b) (1 : MvPowerSeries (Fin 2) (ZMod p)) := by
    intro a b ha hb
    rw [← e2]
    exact box_mul ix hix p (p - 1) 16 (Ft ^ p) (iF ^ p) (iF ^ p)
      (fun a b ha hb => (hFp a b ha hb).symm) (fun _ _ _ _ => rfl) a b ha hb
  have sB : ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) (iF ^ p) = coeff (ix a b) (C i16) := by
    intro a b ha hb
    calc coeff (ix a b) (iF ^ p) = coeff (ix a b) (C i16 * (16 * iF ^ p)) := by
          rw [← mul_assoc, e3, one_mul]
      _ = coeff (ix a b) (C i16 * 1) :=
          box_mul ix hix p (p - 1) _ _ _ _ (fun _ _ _ _ => rfl) sA a b ha hb
      _ = coeff (ix a b) (C i16) := by rw [mul_one]
  intro a b ha hb
  calc coeff (ix a b) iF = coeff (ix a b) (Ft ^ (p - 1) * iF ^ p) := by rw [e1]
    _ = coeff (ix a b) (Ft ^ (p - 1) * C i16) :=
        box_mul ix hix p (p - 1) _ _ _ _ (fun _ _ _ _ => rfl) sB a b ha hb

lemma t5b_binom {R : Type*} [CommRing R] (i : Fin 2) (c : R) (m : ℕ) :
    (1 + C c * X i ^ 2 : MvPowerSeries (Fin 2) R) ^ m =
      ∑ j ∈ Finset.range (m + 1), monomial (Finsupp.single i (2 * j)) (c ^ j * (m.choose j : R)) := by
  rw [add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, X_pow_eq,
    ← map_natCast (C : R →+* MvPowerSeries (Fin 2) R) (m.choose j), ← monomial_zero_eq_C_apply,
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, monomial_mul_monomial]
  simp only [zero_add, add_zero, mul_one]

lemma t5b_coeff_mono2 {R : Type*} [CommRing R] (a b x y : ℕ) (α β : R) :
    coeff (Finsupp.single 0 a + Finsupp.single 1 b)
      (monomial (Finsupp.single 0 x) α * monomial (Finsupp.single 1 y) β : MvPowerSeries (Fin 2) R) =
      (if a = x then α else 0) * (if b = y then β else 0) := by
  rw [monomial_mul_monomial, coeff_monomial]
  simp only [t5b_key]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> simp [h1, h2]

lemma t5b_sum_even {R : Type*} [CommRing R] (m a : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.range (m + 1), (if a = 2 * j then f j else 0) =
      if a % 2 = 0 ∧ a / 2 ≤ m then f (a / 2) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (a / 2)]
    · exact if_pos (by omega)
    · intro j _ hj; exact if_neg (by omega)
    · intro hj; simp at hj; omega
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    exact if_neg (by omega)

/-- In the box, `xi` is the polynomial `((1 - 4u^2)(1 + 1296v^2))^m`. -/
lemma xi_box (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (ix : ℕ → ℕ → (Fin 2 →₀ ℕ))
    (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k) (cx cy : ℕ → ZMod p)
    (hcxd : ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) else 0)
    (hcyd : ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) * (-324) ^ (i / 2) else 0)
    (xi : MvPowerSeries (Fin 2) (ZMod p)) (hxi : ∀ m k, coeff (ix m k) xi = cx m * cy k) :
    ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) xi =
      coeff (ix a b) (((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) := by
  intro a b ha hb
  have e0 : (1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) = 1 + C (-4) * X 0 ^ 2 := by
    rw [map_neg, map_ofNat]; ring
  have e1 : (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) = 1 + C 1296 * X 1 ^ 2 := by
    rw [map_ofNat]
  rw [hxi, e0, e1, mul_pow, t5b_binom, t5b_binom, Finset.sum_mul_sum, hix, map_sum]
  simp only [map_sum, t5b_coeff_mono2]
  rw [← Finset.sum_mul_sum, t5b_sum_even, t5b_sum_even, hcxd, hcyd]
  by_cases ha2 : a % 2 = 0
  · rw [if_pos ha2, if_pos (show a % 2 = 0 ∧ a / 2 ≤ m from ⟨ha2, by omega⟩),
      cb_mod p m hp (a / 2) (by omega)]
    by_cases hb2 : b % 2 = 0
    · rw [if_pos hb2, if_pos (show b % 2 = 0 ∧ b / 2 ≤ m from ⟨hb2, by omega⟩),
        cb_mod p m hp (b / 2) (by omega)]
      have h4 : ((-4 : ZMod p)) ^ (b / 2) * (-324) ^ (b / 2) = 1296 ^ (b / 2) := by
        rw [← mul_pow]; norm_num
      rw [← h4]; ring
    · rw [if_neg hb2, if_neg (show ¬ (b % 2 = 0 ∧ b / 2 ≤ m) by tauto)]
  · rw [if_neg ha2, if_neg (show ¬ (a % 2 = 0 ∧ a / 2 ≤ m) by tauto), zero_mul, zero_mul]

end box

section bridge_sec
open Polynomial

/-- The main lemma, transported by `u ↦ u, t ↦ u v` to the coefficient of `u^p v^(p-1)`
of `k Ft^(p-1) W^m` with `W = (1 - 4u^2)(1 + 1296v^2)`. -/
lemma bridge_main (p m : ℕ) [Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p)
    (ix : ℕ → ℕ → (Fin 2 →₀ ℕ)) (hix : ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k)
    (Kb Fb : MvPowerSeries (Fin 2) (ZMod p)) (hKb : Kb = 1564562304 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 2074745664 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 1216881792 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 1107286848 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 367980246 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 70642287 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 53088696 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 58879872 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 4578606 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 3628152 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 83682 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 25344 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 3424 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) - 580) (hFb : Fb = -68024448 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16) :
    MvPowerSeries.coeff (ix (2 * m + 1) (2 * m)) (Kb * Fb ^ (2 * m) *
      ((1 - 4 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) = 3424 := by
  obtain ⟨W, hW⟩ : ∃ W : MvPowerSeries (Fin 2) (ZMod p),
      W = (1 - 4 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) := ⟨_, rfl⟩
  rw [← hW]
  obtain ⟨al, hal⟩ : ∃ al : (ZMod p)[X], al = 68 + 24912 * X - 477576 * X ^ 2 + 46656 * X ^ 3 +
      22694499 * X ^ 4 - 60466176 * X ^ 5 - 34012224 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : (ZMod p)[X], be = 16 - 416 * X + 34065 * X ^ 2 - 492318 * X ^ 3 +
      4794633 * X ^ 4 - 24420042 * X ^ 5 + 64245312 * X ^ 6 - 68024448 * X ^ 7 := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : (ZMod p)[X], G1 = -580 + 25344 * X + 3628152 * X ^ 2 -
      58879872 * X ^ 3 + 70642287 * X ^ 4 + 1107286848 * X ^ 5 - 2074745664 * X ^ 6 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D1 : (ZMod p)[X], D1 = 3424 - 83682 * X + 4578606 * X ^ 2 -
      53088696 * X ^ 3 + 367980246 * X ^ 4 - 1216881792 * X ^ 5 + 1564562304 * X ^ 6 := ⟨_, rfl⟩
  have hmain := main_poly p m hp h7 al be G1 D1 hal hbe hG1 hD1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (ZMod p)[X][X] →+* MvPowerSeries (Fin 2) (ZMod p),
      ρ = eval₂RingHom (eval₂RingHom (MvPowerSeries.C : ZMod p →+* MvPowerSeries (Fin 2) (ZMod p))
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * MvPowerSeries.X 1))
        (MvPowerSeries.X 0) := ⟨_, rfl⟩
  have hc := rho_coeff ((C G1 + C D1 * X) * (C be * X + C (X * al)) ^ (2 * m) *
      ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) ^ m : (ZMod p)[X][X]) (4 * m + 1) (2 * m)
  rw [hmain, ← hρ] at hc
  have hN : ρ (C G1 + C D1 * X) = Kb := by
    rw [hρ, hKb, hG1, hD1]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat, eval₂_neg]
    ring
  have hL : ρ (C be * X + C (X * al)) = MvPowerSeries.X 0 * Fb := by
    rw [hρ, hFb, hbe, hal]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat]
    ring
  have hH : ρ ((X ^ 2 + C (1296 * X ^ 2)) * (1 - C 4 * X ^ 2)) = MvPowerSeries.X 0 ^ 2 * W := by
    rw [hρ, hW]
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
      eval₂_ofNat, eval₂_one]
    ring
  rw [map_mul ρ, map_mul ρ, map_pow ρ, map_pow ρ, hN, hL, hH] at hc
  have e1 : Finsupp.single 0 (4 * m + 1 + 2 * m) + Finsupp.single 1 (2 * m) =
      Finsupp.single (0 : Fin 2) (4 * m) + ix (2 * m + 1) (2 * m) := by
    ext i
    fin_cases i <;> simp [hix] <;> omega
  have e2 : Kb * (MvPowerSeries.X 0 * Fb) ^ (2 * m) * (MvPowerSeries.X 0 ^ 2 * W) ^ m =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (4 * m)) (1 : ZMod p) *
        (Kb * Fb ^ (2 * m) * W ^ m) := by
    rw [← MvPowerSeries.X_pow_eq]
    ring
  rw [e1, e2, MvPowerSeries.coeff_add_monomial_mul, one_mul] at hc
  exact hc

end bridge_sec

section part5_sec
open MvPowerSeries

/-- The moment `B(p-1)` is `107` modulo `p`: compare the moments modulo `p^2` with the certificate
moments, reduce modulo `p`, cut everything down to the box `[0,p] × [0,p-1]` and use the main lemma. -/
lemma beta_mod (p m : ℕ) [hpf : Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p) (cI B : ℕ → ℤ)
    (hcI : ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0)
    (hB0 : B 0 = cI 0)
    (hrec : ∀ m : ℕ, ((m : ℤ) + 2) * B (m + 1) - 2 * (2 * (m : ℤ) + 3) * B m = cI (m + 1)) :
    ((B (2 * m) : ℤ) : ZMod p) = 107 := by
  have hpp : p.Prime := hpf.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hpp.ne_zero⟩
  -- the certificate moments modulo p^2
  have hcop16 : Nat.Coprime 16 (p ^ 2) := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)
    exact Nat.Coprime.pow 4 2 h2p
  obtain ⟨w, hw⟩ : ∃ w : (ZMod (p ^ 2))ˣ, (w : ZMod (p ^ 2)) = 16 :=
    ⟨ZMod.unitOfCoprime 16 hcop16, by rw [ZMod.coe_unitOfCoprime]; norm_num⟩
  obtain ⟨ix, hix⟩ : ∃ ix : ℕ → ℕ → (Fin 2 →₀ ℕ),
      ∀ m k, ix m k = Finsupp.single 0 m + Finsupp.single 1 k := ⟨_, fun _ _ => rfl⟩
  obtain ⟨th, hth⟩ : ∃ th : Fin 2 → Derivation (ZMod (p ^ 2)) (MvPowerSeries (Fin 2) (ZMod (p ^ 2)))
      (MvPowerSeries (Fin 2) (ZMod (p ^ 2))),
      ∀ i, th i = (X i : MvPowerSeries (Fin 2) (ZMod (p ^ 2))) • pderiv (ZMod (p ^ 2)) i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cx, hcxd⟩ : ∃ cx : ℕ → ZMod (p ^ 2),
      ∀ i, cx i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod (p ^ 2)) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cy, hcyd⟩ : ∃ cy : ℕ → ZMod (p ^ 2),
      ∀ i, cy i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod (p ^ 2)) * (-324) ^ (i / 2)
        else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : MvPowerSeries (Fin 2) (ZMod (p ^ 2)),
      ∀ m k, coeff (ix m k) xi = cx m * cy k :=
    ⟨fun d => cx (d 0) * cy (d 1), fun m k => by
      show cx (ix m k 0) * cy (ix m k 1) = _
      rw [ix_zero ix hix, ix_one ix hix]⟩
  obtain ⟨iF, hF⟩ := ft_unit (ZMod (p ^ 2)) w hw
  obtain ⟨G, H, E, hE, I0, I1⟩ := cert_alg (th 0) (th 1)
    (X 0 : MvPowerSeries (Fin 2) (ZMod (p ^ 2))) (X 1) iF
    (th_X_self th hth 0) (th_X_ne th hth (by decide)) (th_X_ne th hth (by decide))
    (th_X_self th hth 1) hF
  have star := star_coeff ix hix th hth cx cy xi hxi (cx_one _ cx hcxd) (cx_rec _ cx hcxd)
    (cy_one _ cy hcyd) (cy_rec _ cy hcyd) G H E I0 I1
  obtain ⟨bet, hbet⟩ : ∃ bet : ℕ → ZMod (p ^ 2), ∀ j, bet j = coeff (ix (j + 1) j) (E * xi) :=
    ⟨_, fun _ => rfl⟩
  -- comparison with the integer moments B
  have hD0 : bet 0 - 2 * ((B 0 : ℤ) : ZMod (p ^ 2)) = 0 := by
    have s := star 0
    rw [cv_zero ix hix, cprime_eq (ZMod (p ^ 2)) cx cy cI hcxd hcyd hcI 0, ← hbet 0] at s
    rw [hB0]
    push_cast at s ⊢
    linear_combination s
  have hDrec : ∀ j : ℕ, ((j : ZMod (p ^ 2)) + 2) *
      (bet (j + 1) - 2 * ((B (j + 1) : ℤ) : ZMod (p ^ 2))) =
      (4 * (j : ZMod (p ^ 2)) + 6) * (bet j - 2 * ((B j : ℤ) : ZMod (p ^ 2))) := by
    intro j
    have s := star (j + 1)
    rw [cv_succ ix hix, cprime_eq (ZMod (p ^ 2)) cx cy cI hcxd hcyd hcI (j + 1), ← hbet (j + 1),
      ← hbet j] at s
    have hr := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) (hrec j)
    push_cast at s hr ⊢
    linear_combination s - 2 * hr
  have hDz : ∀ j, j + 1 ≤ 2 * m → bet j - 2 * ((B j : ℤ) : ZMod (p ^ 2)) = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hD0
    | succ j ih =>
      intro hj
      have hu : IsUnit ((j : ZMod (p ^ 2)) + 2) := by
        have e : ((j + 2 : ℕ) : ZMod (p ^ 2)) = (j : ZMod (p ^ 2)) + 2 := by push_cast; ring
        rw [← e, ZMod.isUnit_iff_coprime]
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have h := hDrec j
      rw [ih (by omega), mul_zero] at h
      exact hu.mul_right_eq_zero.mp h
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  have hpD : ((p : ℕ) : ZMod (p ^ 2)) * (bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2))) = 0 := by
    have h := hDrec k
    rw [hDz k (by omega), mul_zero, ← hk] at h
    have e : ((p : ℕ) : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) + 2 := by
      rw [congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (show p = k + 2 by omega)]
      push_cast
      ring
    rw [e]
    exact h
  -- reduction modulo p
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ZMod (p ^ 2) →+* ZMod p, ψ = ZMod.castHom hdvd (ZMod p) := ⟨_, rfl⟩
  have hcast : ψ (bet (2 * m)) = 2 * ((B (2 * m) : ℤ) : ZMod p) := by
    obtain ⟨v, hv⟩ : ∃ v : ℕ, ((v : ℕ) : ZMod (p ^ 2)) =
        bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2)) := ⟨_, ZMod.natCast_zmod_val _⟩
    rw [← hv] at hpD
    have h1 : ((p * v : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact hpD
    rw [CharP.cast_eq_zero_iff (ZMod (p ^ 2)) (p ^ 2), pow_two] at h1
    have h2 : p ∣ v := Nat.dvd_of_mul_dvd_mul_left hpp.pos h1
    have h3 : ψ (bet (2 * m) - 2 * ((B (2 * m) : ℤ) : ZMod (p ^ 2))) = 0 := by
      rw [← hv, map_natCast, CharP.cast_eq_zero_iff (ZMod p) p]
      exact h2
    rw [map_sub, map_mul, map_intCast, map_ofNat] at h3
    linear_combination h3
  have hβ : ψ (bet (2 * m)) = coeff (ix (2 * m + 1) (2 * m)) (map ψ (E * xi)) := by
    rw [coeff_map, hbet]
  -- the reduced series
  obtain ⟨cxp, hcxp⟩ : ∃ cxp : ℕ → ZMod p,
      ∀ i, cxp i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨cyp, hcyp⟩ : ∃ cyp : ℕ → ZMod p,
      ∀ i, cyp i = if i % 2 = 0 then (Nat.centralBinom (i / 2) : ZMod p) * (-324) ^ (i / 2)
        else 0 := ⟨_, fun _ => rfl⟩
  have hxip : ∀ a b, coeff (ix a b) (map ψ xi) = cxp a * cyp b := by
    intro a b
    have h324 : ψ (324 : ZMod (p ^ 2)) = 324 := by
      rw [show (324 : ZMod (p ^ 2)) = ((324 : ℕ) : ZMod (p ^ 2)) by norm_num, map_natCast]
      norm_num
    rw [coeff_map, hxi, map_mul, hcxd, hcyd, hcxp, hcyp]
    split_ifs <;> simp [h324]
  obtain ⟨Kb, hKb⟩ : ∃ Kb : MvPowerSeries (Fin 2) (ZMod p), Kb = 1564562304 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 2074745664 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 1216881792 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 1107286848 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 367980246 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 70642287 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 53088696 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 58879872 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 4578606 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 3628152 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 83682 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 25344 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 3424 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) - 580 := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ Fb : MvPowerSeries (Fin 2) (ZMod p), Fb = -68024448 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 - 34012224 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 7 + 64245312 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 60466176 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 6 - 24420042 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 22694499 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 5 + 4794633 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 + 46656 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 4 - 492318 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 - 477576 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 3 + 34065 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 + 24912 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2 - 416 * (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ZMod p)) * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 68 * (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) (ZMod p)) + 16 := ⟨_, rfl⟩
  have hmapE : map ψ E = Kb * map ψ iF := by
    rw [hE, hKb]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_X]
  have hFi : Fb * map ψ iF = 1 := by
    have h := congrArg (map ψ) hF
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, map_one] at h
    rw [hFb]
    exact h
  -- the box [0,p] × [0,p-1]
  have h16 : (16 : ZMod p) ≠ 0 := by simpa using small_ne_zero p h7 4 0 0
  have hFp := ft_frob p ix hix Fb hFb
  have hiF := inv_box p ix hix Fb (map ψ iF) hFi hFp (16 : ZMod p)⁻¹ (mul_inv_cancel₀ h16)
  have hxib := xi_box p m hp ix hix cxp cyp hcxp hcyp (map ψ xi) hxip
  have hK : ∀ a b, a ≤ p → b ≤ p - 1 → coeff (ix a b) Kb = coeff (ix a b) Kb :=
    fun _ _ _ _ => rfl
  have hc := box_mul ix hix p (p - 1) _ _ _ _ (box_mul ix hix p (p - 1) _ _ _ _ hK hiF) hxib
    (2 * m + 1) (2 * m) (by omega) (by omega)
  have hmain := bridge_main p m hp h7 ix hix Kb Fb hKb hFb
  rw [show p - 1 = 2 * m by omega] at hc
  rw [show Kb * (Fb ^ (2 * m) * C (16 : ZMod p)⁻¹) *
      ((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m =
      C (16 : ZMod p)⁻¹ * (Kb * Fb ^ (2 * m) *
      ((1 - 4 * (X 0 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2) *
        (1 + 1296 * (X 1 : MvPowerSeries (Fin 2) (ZMod p)) ^ 2)) ^ m) by ring,
    coeff_C_mul, hmain] at hc
  have hfin : ψ (bet (2 * m)) = 214 := by
    rw [hβ, map_mul, hmapE, hc, show (3424 : ZMod p) = 16 * 214 by norm_num, ← mul_assoc,
      inv_mul_cancel₀ h16, one_mul]
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small_ne_zero p h7 1 0 0
  apply mul_left_cancel₀ h2
  linear_combination -hcast + hfin

/-- Part 5 of the statement. -/
theorem part5 : ∀ p : ℕ, p.Prime → 3 < p →
    T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2] := by
  intro p hpp hp3
  obtain ⟨cI, hcI⟩ : ∃ cI : ℕ → ℤ, ∀ i, cI i = if i % 2 = 0 then
      (260 * ((i / 2 : ℕ) : ℤ) + 107) * (-324) ^ (i / 2) * (Nat.centralBinom (i / 2) : ℤ) ^ 2 else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB0, hrec⟩ := B_exists h3_holds cI hcI
  by_cases h5 : p = 5
  · subst h5
    exact T_five
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two (by omega)
  have := Fact.mk hpp
  have h7 : 7 ≤ p := by omega
  have hB := beta_mod p m hm h7 cI B hcI hB0 hrec
  refine part5_of p m hpp hm (by omega) cI B hcI hB0 hrec ?_
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [hB]; norm_num)

end part5_sec

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
      ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = -1 → jacobiSym (-1) p = -1 →
      ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2])

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → jacobiSym p 13 = -jacobiSym (-1) p → S p ≡ 0 [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179536.main := by
  intro h1 h2
  exact ⟨h1.1, h1.2, h2, part4 h3_holds, part5⟩

end OMA.R_oeis_a179536_R1
