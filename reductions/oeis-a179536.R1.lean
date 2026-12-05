import OMAStatements.S_oeis_a179536
import Mathlib

-- Reduction oeis-a179536.R1 of A179536 (Z.-W. Sun, conjectures of Jul 17 2010).
-- Credit: @MK-Henry
-- Part 4 of main (n divides T(n) for every n >= 1) is proved here completely.
-- Parts 1 and 2 are kept as H1, part 3 as H2 and part 5 as H3, verbatim.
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
-- Remark: modulo p^2 the same decomposition gives T(p) = 130 p (-1/p) + p B(p-1), so H3 amounts to
-- B(p-1) = 107 mod p.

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
    ∃ G H E : P,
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
  refine ⟨(-2857026816 * u ^ 6 * v ^ 7 + 2567922912 * u ^ 5 * v ^ 6 + 3306744 * u ^ 5 * v ^ 5 - 914550912 * u ^ 4 * v ^ 5 + 1778031 * u ^ 4 * v ^ 4 + 166072032 * u ^ 3 * v ^ 4 - 979776 * u ^ 3 * v ^ 3 - 13973472 * u ^ 2 * v ^ 3 + 56376 * u ^ 2 * v ^ 2 + 953856 * u * v ^ 2 + 9984 * u * v - 580) * iF, (13226976 * u ^ 6 * v ^ 6 + 2204496 * u ^ 5 * v ^ 6 + 7112124 * u ^ 5 * v ^ 5 - 1981422 * u ^ 4 * v ^ 5 - 3919104 * u ^ 4 * v ^ 4 + 705672 * u ^ 3 * v ^ 4 + 225504 * u ^ 3 * v ^ 3 - 128142 * u ^ 2 * v ^ 3 + 39936 * u ^ 2 * v ^ 2 + 10782 * u * v ^ 2 - 2320 * u * v - 736 * v) * iF, (1564562304 * u ^ 7 * v ^ 6 - 2074745664 * u ^ 6 * v ^ 6 - 1216881792 * u ^ 6 * v ^ 5 + 1107286848 * u ^ 5 * v ^ 5 + 367980246 * u ^ 5 * v ^ 4 + 70642287 * u ^ 4 * v ^ 4 - 53088696 * u ^ 4 * v ^ 3 - 58879872 * u ^ 3 * v ^ 3 + 4578606 * u ^ 3 * v ^ 2 + 3628152 * u ^ 2 * v ^ 2 - 83682 * u ^ 2 * v + 25344 * u * v + 3424 * u - 580) * iF, ?_, ?_⟩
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
  obtain ⟨G, H, E, I0, I1⟩ := cert_alg (th 0) (th 1) (X 0 : MvPowerSeries (Fin 2) (ZMod o)) (X 1) iF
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

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
      ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = -1 → jacobiSym (-1) p = -1 →
      ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2])

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → jacobiSym p 13 = -jacobiSym (-1) p → S p ≡ 0 [ZMOD (p : ℤ) ^ 2]

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a179536.main := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2, h2, part4 h3_holds, h3⟩

end OMA.R_oeis_a179536_R1
