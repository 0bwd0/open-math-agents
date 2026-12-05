import OMAStatements.S_oeis_a179536
import Mathlib

-- Reduction oeis-a179536.R1 of A179536 (Z.-W. Sun, conjectures of Jul 17 2010).
-- Credit: @MK-Henry
-- Part 4 of main (n divides T(n) for every n >= 1) is proved here from H3, a divisibility for a single sum:
--   (m+1) divides e(m) = sum_(j <= m/2) (260j+107) (-324)^j C(2j,j)^2 C(2(m-2j), m-2j).
-- Parts 1 and 2 are kept as H1, part 3 as H2 and part 5 as H4.
-- Proof of part 4 from H3:
--   a(k) = sum_j (-324)^j C(2j,j)^2 C(k,2j)^2, because C(k,j) C(k-j,j) = C(k,2j) C(2j,j);
--   with col(n,m) = sum_(k<n) C(k,m)^2 and sum_(k<n) (2k-m+1) C(k,m)^2 = (m+1) C(n,m+1)^2 this gives
--   T(n) = sum_j (-324)^j C(2j,j)^2 (130 (2j+1) C(n,2j+1)^2 + (260j+107) col(n,2j)),
--   where (2j+1) C(n,2j+1)^2 is a multiple of n.
--   The columns satisfy (m+1) col(n,m) - 2(2m+3) col(n,m+1) = -C(n,m+1)^2 (2n-3m-3), again a multiple of n.
--   Abel summation turns sum_m c(m) col(n,m), with c(2j) = (260j+107) (-324)^j C(2j,j)^2 and c(odd) = 0,
--   into sum_m B(m) times these multiples of n, where (m+1) B(m) - 2(2m+1) B(m-1) = c(m).
--   In generating functions B = E / sqrt(1-4t) with (t E)' = C / sqrt(1-4t), C = sum c(m) t^m, that is
--   B(m) = sum_(l <= m) (e(l)/(l+1)) C(2(m-l), m-l), an integer by H3; the check uses
--   sum_(i+j=N) C(2i,i) C(2j,j) = 4^N (lemma conv4).
-- Remarks (not used in the proof): the steps above reverse, so H3 is equivalent to part 4 and isolates
-- its arithmetic core. By partial integration H3 says that the antiderivative of
--   K(-324 s^2) (23 + 168 s) (1 - 4s)^(-3/2),   K(u) = sum_j C(2j,j)^2 u^j,
-- has integer coefficients; 260 and 23 are the weights of the Ramanujan series
--   sum_k (-1)^k (260k+23) (4k)! / (k!^4 4^(4k) 18^(2k)) = 72/pi.
-- Modulo p^2 the same decomposition gives T(p) = 130 p (-1/p) + p B(p-1), so H4 amounts to B(p-1) = 107 mod p.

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

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
      ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = -1 → jacobiSym (-1) p = -1 →
      ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2])

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → jacobiSym p 13 = -jacobiSym (-1) p → S p ≡ 0 [ZMOD (p : ℤ) ^ 2]

def H3 : Prop :=
  ∀ m : ℕ, ((m : ℤ) + 1) ∣ ∑ j ∈ Finset.range (m / 2 + 1),
    (260 * (j : ℤ) + 107) * (-324) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((2 * (m - 2 * j)).choose (m - 2 * j) : ℤ)

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a179536.main := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, part4 h3, h4⟩

end OMA.R_oeis_a179536_R1
