import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-!
# Logarithmic length of affine Pierce quotient blocks

A discrete product rule turns the division equations into positive recurrences
for signed finite differences. Positivity in the finite difference triangle
forces a Fibonacci lower bound on the initial remainder.
-/

namespace OMA.PierceAffineBand

/-- Signed forward difference, with the convention `D x j = x j - x (j+1)`. -/
def diff (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => x j
  | k + 1, j => diff x k j - diff x k (j + 1)

private theorem difference_equation (x : ℕ → ℤ) (a q h : ℤ) (N : ℕ)
    (rec : ∀ i < N, (q + (i : ℤ) * h) * x i + x (i + 1) = a) :
    ∀ k j : ℕ, j + k + 1 < N →
      (q + (j : ℤ) * h) * diff x (k + 1) j + diff x (k + 1) (j + 1) =
        ((k : ℤ) + 1) * h * diff x k (j + 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have A := rec j (by omega)
    have B := rec (j + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at B
    simp only [diff, Nat.cast_zero, zero_add, one_mul]
    linear_combination A - B
  | succ k ih =>
    intro j hj
    have A := ih j (by omega)
    have B := ih (j + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at B
    simp only [Nat.cast_succ]
    change (q + (j : ℤ) * h) * (diff x (k + 1) j - diff x (k + 1) (j + 1)) +
      (diff x (k + 1) (j + 1) - diff x (k + 1) (j + 1 + 1)) =
      ((k : ℤ) + 1 + 1) * h * (diff x k (j + 1) - diff x k (j + 1 + 1))
    have C : diff x (k + 1) (j + 1) = diff x k (j + 1) - diff x k (j + 1 + 1) := rfl
    linear_combination A - B + h * C

/-- Every high-order difference of an affine quotient block is a positive
weighted combination of lower-order differences, divided by the quotient. -/
theorem positive_recurrence (x : ℕ → ℤ) (a q h : ℤ) (N : ℕ)
    (rec : ∀ i < N, (q + (i : ℤ) * h) * x i + x (i + 1) = a)
    (k j : ℕ) (inside : j + k + 1 < N) :
    (q + (j : ℤ) * h) * diff x (k + 1) j =
      (((k : ℤ) + 1) * h - 1) * diff x k (j + 1) + diff x k (j + 2) := by
  have A := difference_equation x a q h N rec k j inside
  change (q + (j : ℤ) * h) * diff x (k + 1) j +
    (diff x k (j + 1) - diff x k (j + 2)) = _ at A
  linear_combination A

/-- Positivity propagates along the finite-difference triangle while the block continues. -/
private theorem positive_differences (x : ℕ → ℤ) (a q h : ℤ) (N : ℕ)
    (hq : 0 < q) (hh : 0 < h) (pos : ∀ i < N, 0 < x i)
    (rec : ∀ i < N, (q + (i : ℤ) * h) * x i + x (i + 1) = a) :
    ∀ k j : ℕ, j + 2 * k < N → 0 < diff x k j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact pos j (by omega)
  | succ k ih =>
    intro j hj
    have lower := ih (j + 1) (by omega)
    have next := ih (j + 2) (by omega)
    have digit : 0 < q + (j : ℤ) * h := by positivity
    have coefficient : 0 ≤ ((k : ℤ) + 1) * h - 1 := by
      have hp : 0 < ((k : ℤ) + 1) * h := mul_pos (by positivity) hh
      omega
    have eqn := positive_recurrence x a q h N rec k j (by omega)
    by_contra! nonpos
    have lhs := mul_nonpos_of_nonneg_of_nonpos digit.le nonpos
    have rhs := mul_nonneg coefficient lower.le
    linarith
/-- The Pascal recurrence propagates integral positivity through a triangular
domain whose two successor steps cost one and two units. -/
theorem fibonacci_of_positive_differences (x : ℕ → ℤ) (N : ℕ)
    (pos : ∀ k j : ℕ, j + 2 * k < N → 0 < diff x k j) :
    ∀ t j k : ℕ, j + 2 * k + t < N → (Nat.fib (t + 1) : ℤ) ≤ diff x k j := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro j k inside
    rcases t with _ | _ | t
    · simpa using (show (1 : ℤ) ≤ diff x k j from by have := pos k j (by omega); omega)
    · simpa using (show (1 : ℤ) ≤ diff x k j from by have := pos k j (by omega); omega)
    · have A := ih (t + 1) (by omega) (j + 1) k (by omega)
      have B := ih t (by omega) j (k + 1) (by omega)
      have E : diff x k j = diff x (k + 1) j + diff x k (j + 1) := by simp [diff]
      rw [show t + 1 + 1 + 1 = (t + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
      linarith

/-- An arithmetic-progression block of `N` consecutive positive Pierce quotients
has starting remainder at least the `N`th Fibonacci number. -/
theorem affine_progression_fibonacci (x : ℕ → ℤ) (a q h : ℤ) (N : ℕ)
    (hq : 0 < q) (hh : 0 < h) (pos : ∀ i < N, 0 < x i)
    (rec : ∀ i < N, (q + (i : ℤ) * h) * x i + x (i + 1) = a)
    (nonempty : 0 < N) : (Nat.fib N : ℤ) ≤ x 0 := by
  have P := positive_differences x a q h N hq hh pos rec
  have B := fibonacci_of_positive_differences x N P (N - 1) 0 0 (by omega)
  simpa [show N - 1 + 1 = N by omega, diff] using B

private theorem two_pow_le_fibonacci (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have B := Nat.fib_le_fib_succ (n := 2 * m + 1)
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two, pow_succ]
    omega

/-- A block of `2k+1` positive affine quotients requires a starting remainder at
least `2^k`. In particular its length is at most `2 log₂(x₀)+2`. -/
theorem affine_progression_length (x : ℕ → ℤ) (a q h : ℤ) (N k : ℕ)
    (hq : 0 < q) (hh : 0 < h) (pos : ∀ i < N, 0 < x i)
    (rec : ∀ i < N, (q + (i : ℤ) * h) * x i + x (i + 1) = a)
    (inside : 2 * k < N) : (2 : ℤ) ^ k ≤ x 0 := by
  have F := affine_progression_fibonacci x a q h N hq hh pos rec (by omega)
  have T : 2 ^ k ≤ Nat.fib N := (two_pow_le_fibonacci k).trans (Nat.fib_mono (by omega))
  exact (show (2 : ℤ) ^ k ≤ (Nat.fib N : ℤ) by exact_mod_cast T).trans F

end OMA.PierceAffineBand

open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

theorem OMA.solution : OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1.H1 := by
  let remainder (a b i : ℕ) : ℕ := ((a % ·)^[i]) b

  let quotient (a b i : ℕ) : ℕ := a / remainder a b i
  refine ⟨4, ?_⟩
  intro a b length k hb hba hl _ _ affine
  obtain ⟨d, hd, hq⟩ := affine
  let x (i : ℕ) : ℤ := (remainder a b i : ℤ)
  have qpos : 0 < (quotient a b 0 : ℤ) := by
    exact_mod_cast (Nat.div_pos hba.le hb : 0 < a / b)
  have pos : ∀ i < length, 0 < x i := by
    intro i hi
    change 0 < (remainder a b i : ℤ)
    exact_mod_cast remainder_pos a b i (hi.trans_le hl)
  have step : ∀ i < length, ((quotient a b 0 : ℤ) + (i : ℤ) * d) * x i + x (i + 1) = a := by
    intro i hi
    have digit := congrArg (fun z : ℕ => (z : ℤ)) (hq i hi)
    simp only [Nat.cast_add, Nat.cast_mul] at digit
    rw [← digit]
    change (quotient a b i : ℤ) * (remainder a b i : ℤ) + (remainder a b (i + 1) : ℤ) =
      (a : ℤ)
    have next : remainder a b (i + 1) = a % remainder a b i := remainder_succ a b i
    rw [next]
    exact_mod_cast (show quotient a b i * remainder a b i + a % remainder a b i = a by
      simpa [quotient, Nat.mul_comm] using Nat.div_add_mod a (remainder a b i))
  have Dpos : 0 < Nat.log 2 a := Nat.log_pos (by decide) (by omega)
  by_contra! tooLong
  have enough : 2 * (Nat.log 2 a + 1) < length := by omega
  have powle := OMA.PierceAffineBand.affine_progression_length x (a : ℤ) (quotient a b 0 : ℤ)
      (d : ℤ) length (Nat.log 2 a + 1) qpos (by exact_mod_cast hd) pos step enough
  change (2 : ℤ) ^ (Nat.log 2 a + 1) ≤ (b : ℤ) at powle
  have pb : 2 ^ (Nat.log 2 a + 1) ≤ b := by exact_mod_cast powle
  have ap := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  omega
