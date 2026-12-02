import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-!
# Logarithmic length of polynomial Pierce quotient blocks

Let x[j+1] be the remainder of a divided by x[j], and let q[j] be the
quotient. For each fixed positive degree d, a contiguous block of N quotients
that agrees with a real polynomial of degree d satisfies
N ≤ C(d) (log₂(x[0]) + 1), where x[0] is the starting remainder of the block.
This applies across quotient bands.

We take finite differences in q[j] x[j] + x[j+1] = a. Lagrange interpolation
at d+1 earlier indices bounds the higher differences of the increasing
quotients in terms of the current quotient. The differentiated recurrence then
contracts the higher differences of the remainders until integrality makes
them vanish. The leading term in the discrete product rule rules out such a
long polynomial segment in the remainders. The case d = 1 gives H1.
A separate Fibonacci estimate gives an explicit constant for the affine case.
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

namespace OMA

namespace PierceSmooth

def diff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, j => f j
  | k+1, j => diff f k (j+1) - diff f k j

private theorem diff_add (f g : ℕ → ℤ) (k j : ℕ) :
    diff (f+g) k j = diff f k j + diff g k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; ring

private theorem diff_shift (f : ℕ → ℤ) (k j : ℕ) :
    diff (fun j => f (j+1)) k j = diff f k (j+1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]

private theorem diff_delta (f : ℕ → ℤ) (k j : ℕ) :
    diff (fun j => f (j+1)-f j) k j = diff f (k+1) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [diff, ih]

private theorem pascal_sum (F : ℕ → ℤ) (k : ℕ) :
    (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F r) +
      (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F (r+1)) =
      ∑ r ∈ Finset.range (k+2), ((k+1).choose r : ℤ) * F r := by
  calc
    _ = F 0 + (∑ r ∈ Finset.range k, (k.choose (r+1) : ℤ) * F (r+1)) +
        ((∑ r ∈ Finset.range k, (k.choose r : ℤ)*F (r+1)) + F (k+1)) := by
          rw [Finset.sum_range_succ' (fun r => (k.choose r : ℤ)*F r),
            Finset.sum_range_succ (fun r => (k.choose r : ℤ)*F (r+1))]
          simp; ring
    _ = F 0 + (∑ r ∈ Finset.range k, (((k+1).choose (r+1)) : ℤ)*F (r+1)) +
        F (k+1) := by
          simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
          ring
    _ = _ := by
      rw [Finset.sum_range_succ (fun r => ((k+1).choose r : ℤ)*F r),
        Finset.sum_range_succ' (fun r => ((k+1).choose r : ℤ)*F r)]
      simp; ring

/-- Discrete Leibniz rule with the shifts on the second factor. -/
theorem product_difference (f g : ℕ → ℤ) (k j : ℕ) :
    diff (f*g) k j =
      ∑ r ∈ Finset.range (k+1), (k.choose r : ℤ)*diff f r j*diff g (k-r) (j+r) := by
  induction k generalizing f g j with
  | zero => simp [diff]
  | succ k ih =>
    let F (r : ℕ) := diff f r j * diff g (k+1-r) (j+r)
    have identity : (fun i => (f*g) (i+1) - (f*g) i) =
        f*(fun i => g (i+1)-g i) + (fun i => f (i+1)-f i)*(fun i => g (i+1)) := by
      funext i; simp only [Pi.mul_apply, Pi.add_apply]; ring
    rw [← diff_delta, identity, diff_add, ih, ih]
    calc
      _ = (∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F r) +
          ∑ r ∈ Finset.range (k+1), (k.choose r : ℤ) * F (r+1) := by
            congr 1
            · apply Finset.sum_congr rfl
              intro r hr
              have lt := Finset.mem_range.mp hr
              rw [diff_delta, show k-r+1=k+1-r by omega]; dsimp [F]; ring
            · apply Finset.sum_congr rfl
              intro r hr
              rw [diff_delta, diff_shift]
              dsimp [F]; simp only [Nat.add_sub_add_right, Nat.add_assoc]; ring
      _ = _ := by
        rw [pascal_sum]
        apply Finset.sum_congr rfl
        intro r hr
        dsimp [F]; ring

private theorem diff_constant (a : ℤ) (k j : ℕ) :
    diff (fun _ => a) (k+1) j = 0 := by
  induction k generalizing j with
  | zero => simp [diff]
  | succ k ih => change diff _ (k+1) (j+1) - diff _ (k+1) j = 0; simp [ih]

private theorem diff_congr {f g : ℕ → ℤ} (k j : ℕ)
    (h : ∀ i, j ≤ i → i ≤ j+k → f i = g i) : diff f k j = diff g k j := by
  induction k generalizing j with
  | zero => exact h j le_rfl (by omega)
  | succ k ih =>
    change diff f k (j+1)-diff f k j = _
    rw [ih (j+1) (fun i h₁ h₂ => h i (by omega) (by omega)),
      ih j (fun i h₁ h₂ => h i h₁ (by omega))]
    rfl

/-- The differentiated division equations isolate the weighted sum of
quotient differences of positive order. -/
theorem orbit_difference (x q : ℕ → ℤ) (a : ℤ) (N k j : ℕ)
    (rec : ∀ i < N, q i*x i + x (i+1) = a) (inside : j+k+1 < N) :
    q j*diff x (k+1) j + diff x (k+1) (j+1) +
      (∑ r ∈ Finset.range (k+1), ((k+1).choose (r+1) : ℤ)*
        diff q (r+1) j * diff x (k-r) (j+r+1)) = 0 := by
  have h := diff_congr (f := q*x+(fun i => x (i+1))) (g := fun _ => a) (k+1) j
    (fun i _ hi => rec i (by omega))
  rw [diff_constant, diff_add, diff_shift, product_difference, Finset.sum_range_succ'] at h
  simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, diff, Nat.sub_zero,
    Nat.add_zero, Nat.add_sub_add_right, Nat.add_assoc, add_comm, add_left_comm, add_assoc] using h

/-- The local change in a quotient, with binomial weights corresponding to
differentiating the division equation to order k+1. -/
def variation (q : ℕ → ℤ) (k j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (k+1), (2 : ℤ)^(r+1)*((k+1).choose (r+1) : ℤ)*|diff q (r+1) j|

/-- On any window where quotient differences are small at the indicated orders,
the k-th remainder difference contracts geometrically. -/
theorem smooth_contraction (x q : ℕ → ℤ) (a B : ℤ) (L N K : ℕ)
    (rec : ∀ i < N, q i*x i + x (i+1) = a)
    (bound : ∀ i, L ≤ i → i < N → |x i| ≤ B)
    (smooth : ∀ k < K, ∀ j, L ≤ j → j+2*(k+1) < N → 4 + variation q k j ≤ q j) :
    ∀ k ≤ K, ∀ j, L ≤ j → j+2*k < N → (2 : ℤ)^k * |diff x k j| ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro cap j left inside
    cases k with
    | zero => simpa [diff] using bound j left (by omega)
    | succ k =>
      let w (r : ℕ) := (2 : ℤ)^(r+1)*((k+1).choose (r+1) : ℤ)*|diff q (r+1) j|
      let u (r : ℕ) := ( ((k+1).choose (r+1) : ℤ)*diff q (r+1) j*diff x (k-r) (j+r+1))
      have wt (r : ℕ) : 0 ≤ w r := by dsimp [w]; positivity
      have qs := smooth k (by omega) j left inside
      have qpos : 0 < q j := by
        have ww : 0 ≤ variation q k j := Finset.sum_nonneg (fun r _ => wt r)
        omega
      have b0 : 0 ≤ B := (abs_nonneg (x j)).trans (bound j left (by omega))
      have e := orbit_difference x q a N k j rec (by omega)
      have formula : q j * diff x (k+1) j =
          diff x k (j+1) - diff x k (j+2) - ∑ r ∈ Finset.range (k+1), u r := by
        change q j * diff x (k+1) j + (diff x k (j+2)-diff x k (j+1)) +
          (∑ r ∈ Finset.range (k+1), u r) = 0 at e
        linarith
      have triangle : q j*|diff x (k+1) j| ≤ |diff x k (j+1)| + |diff x k (j+2)| +
          ∑ r ∈ Finset.range (k+1), |u r| := by
        calc
          _ = |q j * diff x (k+1) j| := by rw [abs_mul, abs_of_pos qpos]
          _ = _ := congrArg abs formula
          _ ≤ |diff x k (j+1)-diff x k (j+2)| + |∑ r ∈ Finset.range (k+1), u r| := abs_sub _ _
          _ ≤ _ := add_le_add (abs_sub _ _) (Finset.abs_sum_le_sum_abs _ _)
      have single (r : ℕ) (h : r ∈ Finset.range (k+1)) :
          (2 : ℤ)^(k+1)*|u r| ≤ w r * B := by
        have hr := Finset.mem_range.mp h
        have smaller := ih (k-r) (by omega) (by omega) (j+r+1) (by omega) (by omega)
        apply le_trans _ (mul_le_mul_of_nonneg_left smaller (wt r))
        rw [show k+1=(r+1)+(k-r) by omega, pow_add]
        dsimp [u,w]
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact le_of_eq (by ring)
      have A := ih k (by omega) (by omega) (j+1) (by omega) (by omega)
      have B' := ih k (by omega) (by omega) (j+2) (by omega) (by omega)
      have S : (2 : ℤ)^(k+1) * (∑ r ∈ Finset.range (k+1), |u r|) ≤ variation q k j*B := by
        rw [Finset.mul_sum, variation, Finset.sum_mul]
        exact Finset.sum_le_sum single
      apply le_of_mul_le_mul_left (a := q j) _ qpos
      calc
        q j*(2^(k+1)*|diff x (k+1) j|) = 2^(k+1)*(q j*|diff x (k+1) j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left triangle (by positivity : (0:ℤ) ≤ 2^(k+1))
        _ ≤ (4+variation q k j)*B := by
          rw [mul_add, mul_add]
          rw [pow_succ] at S ⊢
          linear_combination 2*A + 2*B' + S
        _ ≤ _ := mul_le_mul_of_nonneg_right qs b0

/-- Order-k differences vanish throughout the interval [L,R]. -/
def Flat (f : ℕ → ℤ) (k L R : ℕ) : Prop :=
  ∀ i, L ≤ i → i+k ≤ R → diff f k i = 0

private theorem flat_higher {f : ℕ → ℤ} {k L R : ℕ} (zero : Flat f k L R) :
    ∀ s ≥ k, Flat f s L R := by
  intro s hsk
  induction s, hsk using Nat.le_induction with
  | base => exact zero
  | succ s _ ih =>
    intro i lo hi
    change diff f s (i+1)-diff f s i=0
    rw [ih (i+1) (by omega) (by omega), ih i lo (by omega), sub_self]

private theorem flat_step (x q : ℕ → ℤ) (a : ℤ) (d k L R : ℕ) (hd : 0 < d)
    (rec : ∀ i ≤ R, q i*x i + x (i+1) = a)
    (qflat : Flat q (d+1) 0 R) (qtop : ∀ i, i+d ≤ R → diff q d i ≠ 0)
    (xflat : Flat x (k+1) L R) : Flat x k (L+d) (R-1) := by
  intro i left right
  let j := i-d
  have ij : j+d=i := Nat.sub_add_cancel (by omega)
  have inside : j+(k+d) < R := by omega
  have chain := diff_congr (f := q*x+(fun i => x (i+1))) (g := fun _ => a) (k+d) j
    (fun t _ ht => rec t (by omega))
  have dc : diff (fun _ => a) (k+d) j = 0 := by
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k+d≠0)
    rw [he]; apply diff_constant
  have dx := flat_higher xflat (k+d) (by omega) (j+1) (by omega) (by omega)
  rw [dc, diff_add, diff_shift, dx, add_zero, product_difference] at chain
  rw [Finset.sum_eq_single d] at chain
  · have hcoef : (0 : ℤ) < (k+d).choose d := by exact_mod_cast Nat.choose_pos (by omega : d≤k+d)
    have hq := qtop j (by omega)
    rw [ij, Nat.add_sub_cancel] at chain
    exact (mul_eq_zero.mp chain).resolve_left (mul_ne_zero (ne_of_gt hcoef) hq)
  · intro r hr hne
    have hr' := Finset.mem_range.mp hr
    by_cases low : r < d
    · have h := flat_higher xflat (k+d-r) (by omega) (j+r) (by omega) (by omega)
      rw [h, mul_zero]
    · have h := flat_higher qflat r (by omega) j (by omega) (by omega)
      rw [h, mul_zero, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

/-- A positive-degree quotient polynomial and a remainder polynomial cannot satisfy
a constant division equation on this many consecutive indices. -/
theorem flat_descent (x q : ℕ → ℤ) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    ∀ K L R : ℕ, L + (d+1)*K ≤ R →
      (∀ i ≤ R, q i*x i + x (i+1) = a) → Flat q (d+1) 0 R →
      (∀ i, i+d ≤ R → diff q d i ≠ 0) → Flat x K L R →
      x (L+d*K) = 0 := by
  intro K
  induction K with
  | zero =>
    intro L R inside _ _ _ zero
    simpa [diff] using zero L (by omega) (by simpa using inside)
  | succ K ih =>
    intro L R inside rec qflat qtop xflat
    have xnext := flat_step x q a d K L R hd rec qflat qtop xflat
    have val := ih (L+d) (R-1) (by rw [Nat.mul_succ] at inside; omega)
      (fun i hi => rec i (by omega)) (fun i lo hi => qflat i lo (by omega))
      (fun i hi => qtop i (by omega)) xnext
    rw [Nat.mul_succ]
    convert val using 1; congr 1; omega

/-- A finite-degree quotient and the local weighted smoothness criterion force
an exponential lower bound on the remainder envelope. -/
theorem smooth_polynomial_exponential (x q : ℕ → ℤ) (a B : ℤ) (d L N K : ℕ) (hd : 0 < d)
    (rec : ∀ i < N, q i*x i + x (i+1) = a)
    (positive : ∀ i < N, 0 < x i) (bound : ∀ i < N, x i ≤ B)
    (qflat : Flat q (d+1) 0 (N-1)) (qtop : ∀ i, i+d < N → diff q d i ≠ 0)
    (smooth : ∀ k < K, ∀ j, L ≤ j → j+2*(k+1) < N → 4+variation q k j ≤ q j)
    (length : L + (d+2)*K < N) : (2 : ℤ)^K ≤ B := by
  by_contra! small
  let R := L + (d+1)*K
  have long : R < N := by dsimp [R]; simp only [Nat.add_mul, Nat.one_mul] at length ⊢; omega
  have zero : Flat x K L R := by
    intro j lo hi
    have lim := smooth_contraction x q a B L N K rec
      (fun i _ hin => by rw [abs_of_pos (positive i hin)]; exact bound i hin) smooth
      K le_rfl j lo (by dsimp [R] at hi; rw [Nat.add_mul] at hi length; omega)
    by_contra h
    have one : 1 ≤ |diff x K j| := by have := abs_pos.mpr h; omega
    have bottom := mul_le_mul_of_nonneg_left one (show 0 ≤ (2:ℤ)^K by positivity)
    rw [mul_one] at bottom
    omega
  have impossible := flat_descent x q a d hd K L R (by rfl)
    (fun i hi => rec i (by omega)) (fun i lo hi => qflat i lo (by omega))
    (fun i hi => qtop i (by omega)) zero
  have xp := positive (L+d*K) (by rw [Nat.add_mul] at length; omega)
  omega

end PierceSmooth

namespace PierceInterpolation

open Finset Polynomial
open scoped fwdDiff

/-- Forward difference of a monomial at zero. -/
private noncomputable def monomialDifference (m r : ℕ) : ℝ :=
  ((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => x ^ m)) 0

private noncomputable def scaleBound (P : ℝ[X]) (d : ℕ) : ℝ :=
  ∑ m ∈ range (P.natDegree+1), |P.coeff m| *
    ∑ r ∈ range (d+1), |monomialDifference m r|

private theorem scaleBound_nonneg (P : ℝ[X]) (d : ℕ) : 0 ≤ scaleBound P d := by
  unfold scaleBound
  exact sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (sum_nonneg (fun _ _ => abs_nonneg _)))

/-- Shrinking the argument of a fixed polynomial by M shrinks its r-th
forward difference at least as fast as M to the power -r. -/
private theorem scale_difference (P : ℝ[X]) (d r : ℕ) (hr : r ≤ d) (M : ℝ) (hM : 1 ≤ |M|) :
    |M| ^ r * |((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => P.eval (x/M))) 0| ≤ scaleBound P d := by
  have Mpos : 0 < |M| := by linarith
  have expan : (fun x : ℝ => P.eval (x/M)) =
      ∑ m ∈ range (P.natDegree+1), (P.coeff m / M^m) • (fun x : ℝ => x^m) := by
    funext x
    rw [P.eval_eq_sum_range' (Nat.lt_succ_self _)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro m hm; rw [div_pow]; ring
  rw [expan, fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg Mpos.le r))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro m hm
  change |M|^r * |P.coeff m / M^m * monomialDifference m r| ≤ _
  have mu : 0 ≤ |P.coeff m| := abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum
    (fun i (_ : i ∈ range (d+1)) => abs_nonneg (monomialDifference m i))
    (mem_range.mpr (by omega : r < d+1))) mu)
  by_cases le : r ≤ m
  · calc
      _ = (|M|^r/|M|^m) * (|P.coeff m| * |monomialDifference m r|) := by
        rw [abs_mul, abs_div, abs_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (pow_pos Mpos m)).mpr
        (pow_le_pow_right₀ hM le))
  · have zero : monomialDifference m r = 0 := congrFun
      (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (by omega : m < r)) 0
    simp [zero]

private noncomputable def basis (d i : ℕ) : ℝ[X] :=
  Lagrange.basis (Finset.range (d+1)) (fun t : ℕ => (t : ℝ)) i

noncomputable def discreteMarkovConstant (d : ℕ) : ℝ :=
  ∑ i ∈ range (d+1), scaleBound (basis d i) d

private theorem interpolation_formula (P : ℝ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (u M : ℝ) (hM : M ≠ 0) :
    (fun x : ℝ => P.eval (u+x)) = ∑ i ∈ range (d+1),
      (P.eval (u + M*(i:ℝ))) • (fun x : ℝ => (basis d i).eval (x/M)) := by
  let nodes := Finset.range (d+1)
  let Q := P.comp (C u + C M * X)
  have nodes_inj : Set.InjOn (fun i : ℕ => (i : ℝ)) (nodes : Set ℕ) := by
    intro i _ j _ e
    change (i : ℝ) = (j : ℝ) at e
    exact_mod_cast e
  have deg1 : (C u + C M * X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (by simpa using natDegree_C_mul_le M (X : ℝ[X]))
  have small : Q.natDegree ≤ d := by
    exact (natDegree_comp_le).trans <| (Nat.mul_le_mul_left P.natDegree deg1).trans (by simpa using hd)
  have low : Q.degree < (nodes.card : WithBot ℕ) := by
    have h := Q.degree_le_natDegree
    apply h.trans_lt
    dsimp [nodes]; rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le small
  have polynomial := Lagrange.eq_interpolate (f := Q) nodes_inj low
  rw [Lagrange.interpolate_apply] at polynomial
  funext x
  have res := congrArg (fun f : ℝ[X] => f.eval (x/M)) polynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at res
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have eq : u + M*(x/M) = u+x := by field_simp
  rw [eq] at res
  exact res

/-- Uniform finite-difference estimate from d+1 values of a degree-d
polynomial at evenly spaced real points. -/
theorem discrete_markov_signed (P : ℝ[X]) (d r : ℕ) (hd : P.natDegree ≤ d) (hr : r ≤ d)
    (u M B : ℝ) (hM : 1 ≤ |M|) (nonneg : 0 ≤ B)
    (values : ∀ i ≤ d, |P.eval (u+M*(i:ℝ))| ≤ B) :
    |M|^r * |((fwdDiff (1 : ℝ))^[r] (fun x : ℝ => P.eval (u+x))) 0| ≤
      discreteMarkovConstant d * B := by
  have Mpos : 0 < |M| := by linarith
  rw [interpolation_formula P d hd u M (abs_pos.mp Mpos), fwdDiff_iter_finsetSum]
  simp only [Finset.sum_apply, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg (by linarith) _))
  rw [Finset.mul_sum, discreteMarkovConstant, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, ← mul_assoc, mul_comm (|M|^r), mul_assoc, mul_comm (scaleBound _ _) B]
  exact mul_le_mul (values i (by have := mem_range.mp hi; omega))
    (scale_difference (basis d i) d r hr M hM) (by positivity) nonneg

end PierceInterpolation

namespace PiercePolynomialBlocks

open Finset Polynomial PierceSmooth
open scoped fwdDiff

/-- Relate integer differences on an orbit to polynomial differences over the reals. -/
private theorem diff_eval {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (k j : ℕ) (inside : j+k < N) :
    (diff q k j : ℝ) = ((fwdDiff (1 : ℝ))^[k] P.eval) j := by
  induction k generalizing j with
  | zero => exact digits j (by omega)
  | succ k ih =>
    rw [diff, Int.cast_sub, ih (j+1) (by omega), ih j (by omega)]
    simp only [Function.iterate_succ_apply', fwdDiff, Nat.cast_add, Nat.cast_one]

private theorem window_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) {k j : ℕ}
    (large : P.natDegree < k) (inside : j+k < N) : diff q k j = 0 := by
  have eq := diff_eval digits k j inside
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt large] at eq
  change (diff q k j : ℝ) = (0:ℝ) at eq
  exact_mod_cast eq

private theorem top_order {P : ℝ[X]} {q : ℕ → ℤ} {N : ℕ}
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) (hd : 0 < P.natDegree) {j : ℕ}
    (inside : j+P.natDegree < N) : diff q P.natDegree j ≠ 0 := by
  have eq := diff_eval digits P.natDegree j inside
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at eq
  have hn : P ≠ 0 := by rintro rfl; simp at hd
  have nz := (Polynomial.leadingCoeff_ne_zero.mpr hn)
  intro h
  simp only [h, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at eq
  have : (0 : ℝ) < (P.natDegree.factorial : ℕ) := by positivity
  have z : (0 : ℝ) = P.leadingCoeff*(P.natDegree.factorial : ℕ) := eq
  exact (mul_ne_zero nz this.ne') z.symm

private theorem weight_total (q : ℕ → ℤ) (d K k j M : ℕ) (A : ℤ)
    (cap : k < K) (scale : 2*K ≤ M) (Apos : 0 ≤ A)
    (small : ∀ r, r < d → r ≤ k → (M:ℤ)^(r+1)*|diff q (r+1) j| ≤ A)
    (zero : ∀ r, d ≤ r → r ≤ k → diff q (r+1) j = 0) :
    (M:ℤ)*variation q k j ≤ (d:ℤ)*(2*K)*A := by
  let w (r : ℕ) := (2 : ℤ)^(r+1)*((k+1).choose (r+1):ℤ)*|diff q (r+1) j|
  have subset : range (min (k+1) d) ⊆ range (k+1) := range_mono (min_le_left _ _)
  have restrict : ∑ r ∈ range (min (k+1) d), w r = variation q k j := by
    apply sum_subset subset
    intro r hr hout
    have a := mem_range.mp hr
    have b : ¬r < min (k+1) d := fun h => hout (mem_range.mpr h)
    simp [w,zero r (by omega) (by omega)]
  rw [← restrict, Finset.mul_sum]
  have factor (r : ℕ) (hr : r ∈ range (min (k+1) d)) :
      (M:ℤ)*w r ≤ (2*K : ℤ)*A := by
    have inRange := mem_range.mp hr
    have h₁ : ((k+1).choose (r+1) : ℤ) ≤ (K:ℤ)^(r+1) := by
      exact_mod_cast (Nat.choose_le_pow (k+1) (r+1)).trans
        (Nat.pow_le_pow_left (by omega : k+1≤K) (r+1))
    have h₂ : (2*(K:ℤ))^r ≤ (M:ℤ)^r := pow_le_pow_left₀ (by positivity) (by exact_mod_cast scale) r
    calc
      _ ≤ (M:ℤ)*((2:ℤ)^(r+1)*(K:ℤ)^(r+1)*|diff q (r+1) j|) := by
        dsimp [w]; gcongr
      _ = ((2*(K:ℤ))^r) * ((M:ℤ)*(2*K)*|diff q (r+1) j|) := by rw [← mul_pow, pow_succ]; ring
      _ ≤ ((M:ℤ)^r) * ((M:ℤ)*(2*K)*|diff q (r+1) j|) := by gcongr
      _ = (2*(K:ℤ))*((M:ℤ)^(r+1)*|diff q (r+1) j|) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (small r (by omega) (by omega)) (by positivity)
  calc
    _ ≤ ∑ _r ∈ range (min (k+1) d), (2*(K:ℤ))*A := sum_le_sum factor
    _ = ((min (k+1) d:ℕ):ℤ)*((2*K:ℤ)*A) := by simp
    _ ≤ (d:ℤ)*((2*K:ℤ)*A) := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right (k+1) d) (by positivity)
    _ = _ := by ring

/-- Use previous quotients as interpolation nodes. Monotonicity bounds every
one of their values by the quotient at the current position. -/
private theorem past_change (P : ℝ[X]) (q : ℕ → ℤ) (d j r M N : ℕ)
    (degree : P.natDegree ≤ d) (order : r ≤ d) (step : 0 < M)
    (room : M*d ≤ j) (inside : j+r < N)
    (digits : ∀ i < N, (q i : ℝ) = P.eval (i:ℝ))
    (positive : ∀ i < N, 0 ≤ q i)
    (mono : ∀ i j, i ≤ j → j < N → q i ≤ q j) :
    (M:ℤ)^r * |diff q r j| ≤ (⌈PierceInterpolation.discreteMarkovConstant d⌉₊:ℤ)*q j := by
  have ja : j < N := by omega
  have e (i : ℕ) (hi : i ≤ d) : |P.eval ((j:ℝ) + (-(M:ℝ))*(i:ℝ))| ≤ (q j:ℝ) := by
    have le : M*i ≤ j := (Nat.mul_le_mul_left M hi).trans room
    have idx : j-M*i < N := by omega
    have D := digits (j-M*i) idx
    rw [Nat.cast_sub le, Nat.cast_mul] at D
    rw [neg_mul, ← sub_eq_add_neg, ← D, abs_of_nonneg (by exact_mod_cast positive _ idx)]
    exact_mod_cast mono _ _ (Nat.sub_le ..) ja
  have h := PierceInterpolation.discrete_markov_signed P d r degree order (j:ℝ) (-(M:ℝ)) (q j:ℝ)
    (by rw [abs_neg, abs_of_nonneg (by positivity : 0≤(M:ℝ))]; exact_mod_cast step)
    (by exact_mod_cast positive j ja) e
  have commute := fwdDiff_iter_comp_add (1:ℝ) P.eval (j:ℝ) r 0
  have eq : ((fwdDiff (1:ℝ))^[r] (fun x : ℝ => P.eval ((j:ℝ)+x))) 0 = (diff q r j : ℝ) := by
    rw [diff_eval digits r j inside]
    simpa [add_comm] using commute
  rw [eq, abs_neg, abs_of_nonneg (by positivity : 0≤(M:ℝ))] at h
  have bigger := mul_le_mul_of_nonneg_right (Nat.le_ceil (PierceInterpolation.discreteMarkovConstant d))
    (show (0:ℝ) ≤ q j by exact_mod_cast positive j ja)
  exact_mod_cast h.trans bigger

/-- A whole increasing polynomial quotient block has logarithmic length.
The constant depends only on its degree. -/
theorem polynomial_block_log_length (d : ℕ) (degree_pos : 0 < d) :
    ∃ C : ℕ, ∀ (P : ℝ[X]) (q x : ℕ → ℤ) (a : ℤ) (B N : ℕ),
      P.natDegree = d →
      (∀ i < N, (q i : ℝ) = P.eval (i:ℝ)) →
      (∀ i < N, 0 ≤ q i) →
      (∀ i j, i < j → j < N → q i < q j) →
      (∀ i < N, 0 < x i ∧ x i ≤ B) →
      (∀ i < N, q i*x i + x (i+1) = a) →
      N ≤ C * (Nat.log 2 B + 1) := by
  let c := ⌈PierceInterpolation.discreteMarkovConstant d⌉₊
  let S := 16*(c+1)*(d+1)
  refine ⟨d*S+d+10, ?_⟩
  intro P q x a B N deg digits positive strict height rec
  let K := Nat.log 2 B+1
  let M := S*K
  let L := d*M+8
  have Kpos : 0 < K := Nat.zero_lt_succ _
  have Stwo : 2 ≤ S := by dsimp [S]; nlinarith
  have scale : 2*K ≤ M := Nat.mul_le_mul_right _ Stwo
  have Mpos : 0 < M := by omega
  have monotone' (i j : ℕ) (ij : i ≤ j) (jN : j < N) : q i ≤ q j := by
    rcases ij.eq_or_lt with rfl | h
    · rfl
    · exact (strict i j h jN).le
  have lower (j : ℕ) (hj : j < N) : (j:ℤ) ≤ q j := by
    induction j with
    | zero => exact positive _ hj
    | succ j ih =>
      have h := strict j (j+1) (by omega) hj
      have prev := ih (by omega)
      push_cast
      omega
  by_contra! long
  change (d*S+d+10)*K < N at long
  have room : L+(d+2)*K < N := by
    have eq : (d*S+d+10)*K = d*M+(d+2)*K+8*K := by dsimp [M]; ring
    dsimp [L]; omega
  have smooth (k : ℕ) (cap : k < K) (j : ℕ) (lo : L ≤ j) (win : j+2*(k+1)<N) :
      4+variation q k j ≤ q j := by
    have ja : j < N := by omega
    have past : M*d ≤ j := by rw [Nat.mul_comm]; dsimp [L] at lo; omega
    have large : (8:ℤ) ≤ q j := (show (8:ℤ) ≤ j by dsimp [L] at lo; exact_mod_cast (show 8≤j by omega)).trans (lower j ja)
    have controlled (r : ℕ) (hr : r < d) (rk : r ≤ k) :
        (M:ℤ)^(r+1)*|diff q (r+1) j| ≤ (c:ℤ)*q j :=
      past_change P q d j (r+1) M N deg.le (by omega) Mpos past (by omega) digits positive monotone'
    have vanish (r : ℕ) (hr : d ≤ r) (rk : r ≤ k) : diff q (r+1) j = 0 :=
      window_order digits (by omega) (by omega)
    have W := weight_total q d K k j M ((c:ℤ)*q j) cap scale
      (mul_nonneg (Int.natCast_nonneg c) (positive j ja)) controlled vanish
    have factor : 4*(K:ℤ)*c*d ≤ M := by
      dsimp [M,S]; nlinarith [mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg d),
        mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg c),
        mul_nonneg (mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg c)) (Int.natCast_nonneg d)]
    have F := mul_le_mul_of_nonneg_right factor (positive j ja)
    have twice : 2*((M:ℤ)*variation q k j) ≤ (M:ℤ)*q j := by nlinarith [W,F]
    have V : 2*variation q k j ≤ q j := by
      apply le_of_mul_le_mul_left (a := (M:ℤ)) _ (by exact_mod_cast Mpos)
      nlinarith only [twice]
    omega
  have zero := smooth_polynomial_exponential x q a (B:ℤ) d L N K degree_pos rec
    (fun i hi => (height i hi).1) (fun i hi => (height i hi).2)
    (fun i _ hi => window_order digits (by omega) (by omega))
    (fun i hi => by rw [← deg]; exact top_order digits (by omega) (by omega)) smooth room
  have low : 2^K ≤ B := by exact_mod_cast zero
  exact (Nat.lt_pow_succ_log_self (b := 2) (by decide) B).not_ge low

end PiercePolynomialBlocks

end OMA

namespace OMA.PiercePolynomialOrbit

open Polynomial
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions
open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1

/-- In Shallit's actual remainder iteration, every contiguous quotient block
described by a degree-d polynomial has length at most a degree-dependent constant
times one plus the binary logarithm of its starting remainder. -/
theorem polynomial_quotient_block_length (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, ∀ (a b u N : ℕ) (P : ℝ[X]),
      u + N ≤ pierceLength a b →
      P.natDegree = d →
      (∀ i < N, ((a / (((a % ·)^[u+i]) b) : ℕ) : ℝ) = P.eval (i:ℝ)) →
      N ≤ C * (Nat.log 2 (((a % ·)^[u]) b) + 1) := by
  obtain ⟨C, polynomial⟩ := OMA.PiercePolynomialBlocks.polynomial_block_log_length d hd
  refine ⟨C, ?_⟩
  intro a b u N P fits deg values
  let x (j : ℕ) := ((a % ·)^[u+j]) b
  let q (j : ℕ) := a / x j
  have pos (j : ℕ) (hj : j < N) : 0 < x j := remainder_pos a b (u+j) (by omega)
  have succ (j : ℕ) : x (j+1) = a % x j := by
    change ((a % ·)^[u+(j+1)]) b = a % (((a % ·)^[u+j]) b)
    rw [← Nat.add_assoc]; exact remainder_succ a b (u+j)
  have division (j : ℕ) : q j * x j + x (j+1) = a := by
    rw [succ]
    simpa [q, Nat.mul_comm] using Nat.div_add_mod a (x j)
  have bounded (j : ℕ) (hj : j < N) : x j ≤ x 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [succ]; exact (Nat.mod_lt _ (pos j (by omega))).le.trans (ih (by omega))
  have increasing (j : ℕ) (hj : j+1 < N) : q j < q (j+1) := by
    apply (Nat.le_div_iff_mul_le (pos _ hj)).2
    have dec : x (j+1) ≤ x j := by rw [succ]; exact (Nat.mod_lt _ (pos _ (by omega))).le
    calc (q j+1)*x (j+1) = q j*x (j+1) + x (j+1) := by ring
         _ ≤ q j*x j + x (j+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ dec) _
         _ = a := division j
  have all_pairs (i j : ℕ) (ij : i<j) (jN : j<N) : q i < q j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i; exact increasing j jN
      · exact (ih (by omega) (by omega)).trans (increasing j jN)
  have result := polynomial P (fun i => (q i:ℤ)) (fun i => (x i:ℤ)) a (x 0) N deg
    (fun i hi => by rw [Int.cast_natCast]; exact values i hi)
    (fun i _ => Int.natCast_nonneg _)
    (fun i j ij jN => by exact_mod_cast all_pairs i j ij jN)
    (fun i hi => ⟨by exact_mod_cast pos i hi, by exact_mod_cast bounded i hi⟩)
    (fun i _ => by exact_mod_cast division i)
  simpa [x] using result

end OMA.PiercePolynomialOrbit

open OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1
open OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions

theorem OMA.solution : OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1_H2_R1.H1 := by
  obtain ⟨C, bound⟩ := OMA.PiercePolynomialOrbit.polynomial_quotient_block_length 1 (by decide)
  refine ⟨2*C, ?_⟩
  intro a b length k hb hba fits q band affine
  obtain ⟨h, hp, digits⟩ := affine
  let P : Polynomial ℝ := Polynomial.C (h:ℝ) * Polynomial.X + Polynomial.C (q 0:ℝ)
  have degree : P.natDegree = 1 := Polynomial.natDegree_linear (by exact_mod_cast hp.ne')
  have vals (i : ℕ) (hi : i < length) :
      ((a / (((a % ·)^[0+i]) b) : ℕ) : ℝ) = P.eval (i:ℝ) := by
    simp only [Nat.zero_add, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change (q i:ℝ) = _
    rw [digits i hi]
    push_cast
    ring
  have hlen := bound a b 0 length P (by simpa using fits) degree vals
  have logle := Nat.log_mono_right (b := 2) hba.le
  have positive : 0 < Nat.log 2 a := Nat.log_pos (by decide) (by omega)
  simp only [Function.iterate_zero_apply] at hlen
  have : Nat.log 2 b + 1 ≤ 2*Nat.log 2 a := by omega
  exact hlen.trans <| (Nat.mul_le_mul_left C this).trans_eq (by ring)
