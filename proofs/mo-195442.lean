import OMAStatements.S_mo_195442

open OMA.S_mo_195442

private lemma vandermonde_sum (w b N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), w.choose k * b.choose (N - k) = (w + b).choose N := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma mass_nonneg (w b N k : ℕ) : 0 ≤ mass w b N k := by
  unfold mass
  positivity

private lemma sum_mass (w b N : ℕ) (hN : N ≤ w + b) :
    ∑ k ∈ Finset.range (N + 1), mass w b N k = 1 := by
  unfold mass
  rw [← Finset.sum_div]
  have hsum : ∑ k ∈ Finset.range (N + 1), (w.choose k : ℝ) * (b.choose (N - k) : ℝ) =
      ((w + b).choose N : ℝ) := by
    exact_mod_cast vandermonde_sum w b N
  rw [hsum]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hN))

private lemma mass_eq_zero_of_lt (a N z k : ℕ) (hz : z ≤ N) (hk : k < z) :
    mass (a * z) (N - z) N k = 0 := by
  unfold mass
  have hlt : N - z < N - k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

private lemma average_inv_succ (w b N : ℕ) (hb : b < N + 1) (hN : N ≤ w + b) :
    average w b N (fun k => 1 / ((k : ℝ) + 1)) =
      ((w + b + 1 : ℝ) / (((w : ℝ) + 1) * ((N : ℝ) + 1))) := by
  unfold average mass
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((w.choose k : ℝ) * (b.choose (N - k) : ℝ) / ((w + b).choose N : ℝ)) *
        (1 / ((k : ℝ) + 1)) =
      ((w + 1).choose (k + 1) : ℝ) * (b.choose (N - k) : ℝ) /
        (((w : ℝ) + 1) * ((w + b).choose N : ℝ)) := by
    intro k _
    have hid : ((w : ℝ) + 1) * (w.choose k : ℝ) =
        ((w + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq w k
    have hw1 : (w : ℝ) + 1 ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((w + b).choose N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hN)
    field_simp
    nlinarith [hid]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hvan : ∑ k ∈ Finset.range (N + 1), (w + 1).choose (k + 1) * b.choose (N - k) =
      (w + b + 1).choose (N + 1) := by
    have hsum := vandermonde_sum (w + 1) b (N + 1)
    rw [Finset.sum_range_succ'] at hsum
    have h0 : (w + 1).choose 0 * b.choose (N + 1 - 0) = 0 := by
      rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt hb, mul_zero]
    rw [h0, add_zero] at hsum
    have hsub : ∀ k ∈ Finset.range (N + 1),
        (w + 1).choose (k + 1) * b.choose (N + 1 - (k + 1)) =
          (w + 1).choose (k + 1) * b.choose (N - k) := by
      intro k _
      congr 2
      omega
    rw [Finset.sum_congr rfl hsub] at hsum
    rw [Nat.add_right_comm w 1 b] at hsum
    exact hsum
  have hcast : ∑ k ∈ Finset.range (N + 1), ((w + 1).choose (k + 1) : ℝ) * (b.choose (N - k) : ℝ) =
      ((w + b + 1).choose (N + 1) : ℝ) := by
    exact_mod_cast hvan
  rw [hcast]
  have hid2 : ((w + b : ℝ) + 1) * ((w + b).choose N : ℝ) =
      ((w + b + 1).choose (N + 1) : ℝ) * ((N : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (w + b) N
  have hden : ((w + b).choose N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hN)
  field_simp
  linarith [hid2]

private lemma average_inv_succ_mul (w b N : ℕ) (hb : b < N + 1) (hN : N ≤ w + b) :
    average w b N (fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((w + b + 1 : ℝ) * (w + b + 2 : ℝ)) /
        (((w : ℝ) + 1) * ((w : ℝ) + 2) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  unfold average mass
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((w.choose k : ℝ) * (b.choose (N - k) : ℝ) / ((w + b).choose N : ℝ)) *
        (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      ((w + 2).choose (k + 2) : ℝ) * (b.choose (N - k) : ℝ) /
        (((w : ℝ) + 1) * ((w : ℝ) + 2) * ((w + b).choose N : ℝ)) := by
    intro k _
    have hid1 : ((w : ℝ) + 1) * (w.choose k : ℝ) =
        ((w + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq w k
    have hid2 : ((w : ℝ) + 2) * ((w + 1).choose (k + 1) : ℝ) =
        ((w + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 2) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (w + 1) (k + 1)
    have hid : ((w : ℝ) + 1) * ((w : ℝ) + 2) * (w.choose k : ℝ) =
        ((w + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      calc
        ((w : ℝ) + 1) * ((w : ℝ) + 2) * (w.choose k : ℝ)
            = ((w : ℝ) + 2) * (((w : ℝ) + 1) * (w.choose k : ℝ)) := by ring
        _ = ((w : ℝ) + 2) * (((w + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) := by rw [hid1]
        _ = (((w : ℝ) + 2) * ((w + 1).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) := by ring
        _ = (((w + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 2)) * ((k : ℝ) + 1) := by rw [hid2]
        _ = ((w + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
    have hw1 : (w : ℝ) + 1 ≠ 0 := by positivity
    have hw2 : (w : ℝ) + 2 ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hden : ((w + b).choose N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hN)
    field_simp
    linear_combination (b.choose (N - k) : ℝ) * hid
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hvan : ∑ k ∈ Finset.range (N + 1), (w + 2).choose (k + 2) * b.choose (N - k) =
      (w + b + 2).choose (N + 2) := by
    have hsum := vandermonde_sum (w + 2) b (N + 2)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    have h0 : (w + 2).choose 0 * b.choose (N + 2 - 0) = 0 := by
      have hlt : b < N + 2 - 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    have h1 : (w + 2).choose (0 + 1) * b.choose (N + 2 - (0 + 1)) = 0 := by
      have hlt : b < N + 2 - (0 + 1) := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    rw [h0, h1, add_zero, add_zero] at hsum
    have hsub : ∀ k ∈ Finset.range (N + 1),
        (w + 2).choose (k + 1 + 1) * b.choose (N + 2 - (k + 1 + 1)) =
          (w + 2).choose (k + 2) * b.choose (N - k) := by
      intro k _
      congr 2
      omega
    rw [Finset.sum_congr rfl hsub] at hsum
    rw [Nat.add_right_comm w 2 b] at hsum
    exact hsum
  have hcast : ∑ k ∈ Finset.range (N + 1), ((w + 2).choose (k + 2) : ℝ) * (b.choose (N - k) : ℝ) =
      ((w + b + 2).choose (N + 2) : ℝ) := by
    exact_mod_cast hvan
  rw [hcast]
  have hid1 : ((w + b : ℝ) + 1) * ((w + b).choose N : ℝ) =
      ((w + b + 1).choose (N + 1) : ℝ) * ((N : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (w + b) N
  have hid2 : ((w + b : ℝ) + 2) * ((w + b + 1).choose (N + 1) : ℝ) =
      ((w + b + 2).choose (N + 2) : ℝ) * ((N : ℝ) + 2) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (w + b + 1) (N + 1)
  have hid : ((w + b : ℝ) + 1) * ((w + b : ℝ) + 2) * ((w + b).choose N : ℝ) =
      ((w + b + 2).choose (N + 2) : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
    calc
      ((w + b : ℝ) + 1) * ((w + b : ℝ) + 2) * ((w + b).choose N : ℝ)
          = ((w + b : ℝ) + 2) * (((w + b : ℝ) + 1) * ((w + b).choose N : ℝ)) := by ring
      _ = ((w + b : ℝ) + 2) * (((w + b + 1).choose (N + 1) : ℝ) * ((N : ℝ) + 1)) := by rw [hid1]
      _ = (((w + b : ℝ) + 2) * ((w + b + 1).choose (N + 1) : ℝ)) * ((N : ℝ) + 1) := by ring
      _ = (((w + b + 2).choose (N + 2) : ℝ) * ((N : ℝ) + 2)) * ((N : ℝ) + 1) := by rw [hid2]
      _ = ((w + b + 2).choose (N + 2) : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by ring
  have hden : ((w + b).choose N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hN)
  field_simp
  linarith [hid]

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc
      n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma pow_le_factorial_mul_choose (N r : ℕ) : N ^ r ≤ r.factorial * (N + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      N ^ (r + 1) = N * N ^ r := by ring
      _ ≤ (N + r + 1) * (r.factorial * (N + r).choose r) := Nat.mul_le_mul (by omega) ih
      _ = r.factorial * ((N + r + 1) * (N + r).choose r) := by ring
      _ = r.factorial * ((N + r + 1).choose (r + 1) * (r + 1)) := by rw [Nat.add_one_mul_choose_eq]
      _ = (r + 1).factorial * (N + (r + 1)).choose (r + 1) := by rw [Nat.factorial_succ]; ring

private noncomputable def F1_val (a N z : ℕ) : ℝ :=
  ((a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 1) / (((a : ℝ) * (z : ℝ) + 1) * ((N : ℝ) + 1))

private noncomputable def u_val (a N z : ℕ) : ℝ :=
  ((a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 1) * ((a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 2) /
    (((N : ℝ) + 1) * ((N : ℝ) + 2))

private noncomputable def v_val (a z : ℕ) : ℝ :=
  1 / (((a : ℝ) * (z : ℝ) + 1) * ((a : ℝ) * (z : ℝ) + 2))

private lemma large_x_F1_diff (a N x : ℕ) (ha : 1 < a) (hx : 0 < x) (hxN : x + 1 < N) :
    |(x : ℝ) * ((x : ℝ) + 1) * (F1_val a N x - F1_val a N (x + 1)) - 1 / (a : ℝ)| ≤ 2 / (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hN_x : (x : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hxN
  have hF1_eq : ∀ z : ℕ,
      F1_val a N z = 1 / ((a : ℝ) * (z : ℝ) + 1) +
        (((a : ℝ) - 1) * (z : ℝ)) / (((a : ℝ) * (z : ℝ) + 1) * ((N : ℝ) + 1)) := by
    intro z
    dsimp [F1_val]
    have hd1 : (a : ℝ) * (z : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hF1_eq x, hF1_eq (x + 1)]
  push_cast
  have hsplit : (x : ℝ) * ((x : ℝ) + 1) *
      ((1 / ((a : ℝ) * (x : ℝ) + 1) +
          ((a : ℝ) - 1) * (x : ℝ) / (((a : ℝ) * (x : ℝ) + 1) * ((N : ℝ) + 1))) -
        (1 / ((a : ℝ) * ((x : ℝ) + 1) + 1) +
          ((a : ℝ) - 1) * ((x : ℝ) + 1) / (((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1)))) -
      1 / (a : ℝ) =
    -((2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) /
        ((a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1))) -
    (((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) /
        (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1))) := by
    field_simp
    ring
  rw [hsplit]
  have hterm1 : |2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1| /
      |(a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1)| ≤ 1 / (x : ℝ) := by
    rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hxR]
    have hnum : (2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) * (x : ℝ) ≤
        4 * (a : ℝ) * (x : ℝ) ^ 2 := by
      have h1 : (a : ℝ) + 1 ≤ 2 * (a : ℝ) * (x : ℝ) := by nlinarith
      calc
        (2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) * (x : ℝ)
            = 2 * (a : ℝ) * (x : ℝ) ^ 2 + ((a : ℝ) + 1) * (x : ℝ) := by ring
        _ ≤ 2 * (a : ℝ) * (x : ℝ) ^ 2 + (2 * (a : ℝ) * (x : ℝ)) * (x : ℝ) := by
          gcongr
        _ = 4 * (a : ℝ) * (x : ℝ) ^ 2 := by ring
    have hden : (a : ℝ) ^ 3 * (x : ℝ) ^ 2 ≤
        (a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) := by
      calc
        (a : ℝ) ^ 3 * (x : ℝ) ^ 2 = (a : ℝ) * ((a : ℝ) * (x : ℝ)) * ((a : ℝ) * (x : ℝ)) := by ring
        _ ≤ (a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by linarith) (by positivity) (by positivity)
    have h4a : 4 * (a : ℝ) * (x : ℝ) ^ 2 ≤ (a : ℝ) ^ 3 * (x : ℝ) ^ 2 := by
      have ha4 : (4 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
      calc
        4 * (a : ℝ) * (x : ℝ) ^ 2 = 4 * ((a : ℝ) * (x : ℝ) ^ 2) := by ring
        _ ≤ (a : ℝ) ^ 2 * ((a : ℝ) * (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_right ha4 (by positivity)
        _ = (a : ℝ) ^ 3 * (x : ℝ) ^ 2 := by ring
    linarith
  have hterm2 : |((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1)| /
      |((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1)| ≤ 1 / (x : ℝ) := by
    have hnonneg : 0 ≤ ((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt hxR)) (by positivity)
    rw [abs_of_nonneg hnonneg, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hxR]
    have hnum : ((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) * (x : ℝ) ≤
        (a : ℝ) * (x : ℝ) ^ 2 * ((x : ℝ) + 1) := by nlinarith
    have hmid : (a : ℝ) * (x : ℝ) ^ 2 * ((x : ℝ) + 1) ≤
        (a : ℝ) ^ 2 * (x : ℝ) * ((x : ℝ) + 1) * ((x : ℝ) + 1) := by
      have hax : (a : ℝ) * (x : ℝ) ≤ (a : ℝ) ^ 2 * ((x : ℝ) + 1) := by nlinarith
      calc
        (a : ℝ) * (x : ℝ) ^ 2 * ((x : ℝ) + 1)
            = ((a : ℝ) * (x : ℝ)) * ((x : ℝ) * ((x : ℝ) + 1)) := by ring
        _ ≤ ((a : ℝ) ^ 2 * ((x : ℝ) + 1)) * ((x : ℝ) * ((x : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hax (by positivity)
        _ = (a : ℝ) ^ 2 * (x : ℝ) * ((x : ℝ) + 1) * ((x : ℝ) + 1) := by ring
    have hden : (a : ℝ) ^ 2 * (x : ℝ) * ((x : ℝ) + 1) * ((x : ℝ) + 1) ≤
        ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1) := by
      calc
        (a : ℝ) ^ 2 * (x : ℝ) * ((x : ℝ) + 1) * ((x : ℝ) + 1)
            = ((a : ℝ) * (x : ℝ)) * ((a : ℝ) * ((x : ℝ) + 1)) * ((x : ℝ) + 1) := by ring
        _ ≤ ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1) := by
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
            (by linarith) (by positivity) (by positivity)
    linarith
  calc
    |-((2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) /
          ((a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1))) -
      (((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) /
          (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1)))|
        ≤ |((2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) /
            ((a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1)))| +
          |(((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) /
            (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1)))| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (-((2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 1) /
            ((a : ℝ) * ((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1))))
          (-(((a : ℝ) - 1) * (x : ℝ) * ((x : ℝ) + 1) /
            (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 1) * ((N : ℝ) + 1))))
    _ ≤ 1 / (x : ℝ) + 1 / (x : ℝ) := by
      rw [abs_div, abs_div] at *; linarith
    _ = 2 / (x : ℝ) := by ring

private lemma large_x_uv_diff (a N x : ℕ) (ha : 1 < a) (hx : 0 < x) (hxN : x + 1 < N) :
    |(x : ℝ) * ((x : ℝ) + 1) * (u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1))| ≤
      14 / (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hN_x : (x : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hxN
  have hu_bound : ∀ z : ℕ, z ≤ N → 0 ≤ u_val a N z ∧ u_val a N z ≤ (a : ℝ) ^ 2 := by
    intro z hz
    dsimp [u_val]
    have hzR : (z : ℝ) ≤ (N : ℝ) := by exact_mod_cast hz
    have hpos1 : 0 ≤ (a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 1 := by nlinarith
    have hpos2 : 0 ≤ (a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 2 := by nlinarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h1 : (a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 1 ≤ (a : ℝ) * ((N : ℝ) + 1) := by nlinarith
    have h2 : (a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 2 ≤ (a : ℝ) * ((N : ℝ) + 2) := by nlinarith
    calc
      ((a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 1) *
          ((a : ℝ) * (z : ℝ) + ((N : ℝ) - (z : ℝ)) + 2)
          ≤ ((a : ℝ) * ((N : ℝ) + 1)) * ((a : ℝ) * ((N : ℝ) + 2)) :=
        mul_le_mul h1 h2 hpos2 (by positivity)
      _ = (a : ℝ) ^ 2 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by ring
  have hu_diff : |u_val a N x - u_val a N (x + 1)| ≤ 2 * (a : ℝ) ^ 2 / (x : ℝ) := by
    dsimp [u_val]
    push_cast
    have hnum_eq :
        ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ)) + 1) *
            ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ)) + 2) -
          ((a : ℝ) * ((x : ℝ) + 1) + ((N : ℝ) - ((x : ℝ) + 1)) + 1) *
            ((a : ℝ) * ((x : ℝ) + 1) + ((N : ℝ) - ((x : ℝ) + 1)) + 2) =
        -((a : ℝ) - 1) * (2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2) := by
      ring
    rw [← sub_div, hnum_eq, abs_div]
    have hden_pos : |((N : ℝ) + 1) * ((N : ℝ) + 2)| = ((N : ℝ) + 1) * ((N : ℝ) + 2) :=
      abs_of_pos (by positivity)
    have hneg : |-((a : ℝ) - 1) * (2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2)| =
        ((a : ℝ) - 1) * (2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2) := by
      have hpos_T : 0 ≤ 2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2 := by
        have : 0 ≤ (N : ℝ) - (x : ℝ) := by linarith
        nlinarith
      have hnonpos : -((a : ℝ) - 1) * (2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_T
      rw [abs_of_nonpos hnonpos]
      ring
    rw [hden_pos, hneg, div_le_div_iff₀ (by positivity) hxR]
    have hT : 2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2 ≤
        2 * (a : ℝ) * ((N : ℝ) + 1) := by nlinarith
    have hN2 : (x : ℝ) ≤ (N : ℝ) + 2 := by linarith
    calc
      ((a : ℝ) - 1) * (2 * ((a : ℝ) * (x : ℝ) + ((N : ℝ) - (x : ℝ))) + (a : ℝ) + 2) * (x : ℝ)
          ≤ (a : ℝ) * (2 * (a : ℝ) * ((N : ℝ) + 1)) * ((N : ℝ) + 2) := by
        refine mul_le_mul (mul_le_mul (by linarith) hT (by nlinarith) (by positivity)) hN2
          (by positivity) (by positivity)
      _ = 2 * (a : ℝ) ^ 2 * (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by ring
  have hv_bound : 0 ≤ v_val a x ∧ v_val a x ≤ 1 / ((a : ℝ) ^ 2 * (x : ℝ) ^ 2) := by
    dsimp [v_val]
    refine ⟨by positivity, ?_⟩
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hv_diff : |v_val a x - v_val a (x + 1)| ≤ 5 / ((a : ℝ) ^ 2 * (x : ℝ) ^ 3) := by
    dsimp [v_val]
    push_cast
    have hdiff_eq :
        1 / (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * (x : ℝ) + 2)) -
          1 / (((a : ℝ) * ((x : ℝ) + 1) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 2)) =
        ((a : ℝ) * (2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 3)) /
          ((((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * (x : ℝ) + 2)) *
            (((a : ℝ) * ((x : ℝ) + 1) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 2))) := by
      field_simp; ring
    rw [hdiff_eq, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (a : ℝ) * (2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 3) ≤ 5 * (a : ℝ) ^ 2 * (x : ℝ) := by
      nlinarith
    have hden : (a : ℝ) ^ 4 * (x : ℝ) ^ 4 ≤
        (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * (x : ℝ) + 2)) *
          (((a : ℝ) * ((x : ℝ) + 1) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 2)) := by
      calc
        (a : ℝ) ^ 4 * (x : ℝ) ^ 4
            = ((a : ℝ) * (x : ℝ) * ((a : ℝ) * (x : ℝ))) * ((a : ℝ) * (x : ℝ) * ((a : ℝ) * (x : ℝ))) := by ring
        _ ≤ (((a : ℝ) * (x : ℝ) + 1) * ((a : ℝ) * (x : ℝ) + 2)) *
            (((a : ℝ) * ((x : ℝ) + 1) + 1) * ((a : ℝ) * ((x : ℝ) + 1) + 2)) := by
          refine mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
            (mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity))
            (by positivity) (by positivity)
    calc
      (a : ℝ) * (2 * (a : ℝ) * (x : ℝ) + (a : ℝ) + 3) * ((a : ℝ) ^ 2 * (x : ℝ) ^ 3)
          ≤ (5 * (a : ℝ) ^ 2 * (x : ℝ)) * ((a : ℝ) ^ 2 * (x : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 5 * ((a : ℝ) ^ 4 * (x : ℝ) ^ 4) := by ring
      _ ≤ 5 * _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hdecomp : u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1) =
      (u_val a N x - u_val a N (x + 1)) * v_val a x +
        u_val a N (x + 1) * (v_val a x - v_val a (x + 1)) := by ring
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |u_val a N x - u_val a N (x + 1)| * |v_val a x| ≤ 2 / (x : ℝ) ^ 3 := by
    calc
      |u_val a N x - u_val a N (x + 1)| * |v_val a x| =
          |u_val a N x - u_val a N (x + 1)| * v_val a x := by rw [abs_of_nonneg hv_bound.1]
      _ ≤ (2 * (a : ℝ) ^ 2 / (x : ℝ)) * (1 / ((a : ℝ) ^ 2 * (x : ℝ) ^ 2)) :=
        mul_le_mul hu_diff hv_bound.2 hv_bound.1 (by positivity)
      _ = 2 / (x : ℝ) ^ 3 := by field_simp
  have h2 : |u_val a N (x + 1)| * |v_val a x - v_val a (x + 1)| ≤ 5 / (x : ℝ) ^ 3 := by
    have hu1 := hu_bound (x + 1) (by omega)
    calc
      |u_val a N (x + 1)| * |v_val a x - v_val a (x + 1)| =
          u_val a N (x + 1) * |v_val a x - v_val a (x + 1)| := by rw [abs_of_nonneg hu1.1]
      _ ≤ (a : ℝ) ^ 2 * (5 / ((a : ℝ) ^ 2 * (x : ℝ) ^ 3)) :=
        mul_le_mul hu1.2 hv_diff (abs_nonneg _) (by positivity)
      _ = 5 / (x : ℝ) ^ 3 := by field_simp
  have hsum : |u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1)| ≤ 7 / (x : ℝ) ^ 3 := by
    rw [hdecomp]
    calc
      |(u_val a N x - u_val a N (x + 1)) * v_val a x +
          u_val a N (x + 1) * (v_val a x - v_val a (x + 1))|
          ≤ |(u_val a N x - u_val a N (x + 1)) * v_val a x| +
            |u_val a N (x + 1) * (v_val a x - v_val a (x + 1))| := abs_add_le _ _
      _ = |u_val a N x - u_val a N (x + 1)| * |v_val a x| +
            |u_val a N (x + 1)| * |v_val a x - v_val a (x + 1)| := by rw [abs_mul, abs_mul]
      _ ≤ 2 / (x : ℝ) ^ 3 + 5 / (x : ℝ) ^ 3 := add_le_add h1 h2
      _ = 7 / (x : ℝ) ^ 3 := by ring
  calc
    (x : ℝ) * ((x : ℝ) + 1) * |u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1)|
        ≤ (x : ℝ) * (2 * (x : ℝ)) * (7 / (x : ℝ) ^ 3) :=
      mul_le_mul (by nlinarith) hsum (abs_nonneg _) (by positivity)
    _ = 14 / (x : ℝ) := by field_simp; ring

private lemma large_x_bound (a N x : ℕ) (ha : 1 < a) (hx : 0 < x) (hxN : x + 1 < N) :
    |(x : ℝ) * ((x : ℝ) + 1) * (reciprocalMean a N x - reciprocalMean a N (x + 1)) -
      1 / (a : ℝ)| ≤ 20 / (x : ℝ) := by
  let R2 : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hR2_err : ∀ z : ℕ, z = x ∨ z = x + 1 →
      0 ≤ reciprocalMean a N z - average (a * z) (N - z) N R2 ∧
        reciprocalMean a N z - average (a * z) (N - z) N R2 ≤ 2 / (x : ℝ) ^ 3 := by
    intro z hz
    have hz1 : 1 ≤ z := by omega
    have hzN : z ≤ N := by omega
    have hz_az : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
    have hN_le : N ≤ a * z + (N - z) := by omega
    have hsub : reciprocalMean a N z - average (a * z) (N - z) N R2 =
        ∑ k ∈ Finset.range (N + 1), mass (a * z) (N - z) N k * (1 / (k : ℝ) - R2 k) := by
      unfold reciprocalMean average
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsub]
    have hterm_nonneg : ∀ k ∈ Finset.range (N + 1),
        0 ≤ mass (a * z) (N - z) N k * (1 / (k : ℝ) - R2 k) := by
      intro k _
      by_cases hk : k < z
      · rw [mass_eq_zero_of_lt a N z k hzN hk, zero_mul]
      · have hkx : 1 ≤ k := by omega
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkx
        have hdiff : 1 / (k : ℝ) - R2 k = 2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          dsimp [R2]; field_simp; ring
        rw [hdiff]
        exact mul_nonneg (mass_nonneg _ _ _ _) (by positivity)
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        mass (a * z) (N - z) N k * (1 / (k : ℝ) - R2 k) ≤
          mass (a * z) (N - z) N k * (2 / (x : ℝ) ^ 3) := by
      intro k _
      by_cases hk : k < z
      · rw [mass_eq_zero_of_lt a N z k hzN hk, zero_mul, zero_mul]
      · have hkx : x ≤ k := by omega
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
        have hxkR : (x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkx
        have hdiff : 1 / (k : ℝ) - R2 k = 2 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          dsimp [R2]; field_simp; ring
        rw [hdiff]
        refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg _ _ _ _)
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hk1 : (x : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hk2 : (x : ℝ) ≤ (k : ℝ) + 2 := by linarith
        calc
          (x : ℝ) ^ 3 = (x : ℝ) * (x : ℝ) * (x : ℝ) := by ring
          _ ≤ (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) :=
            mul_le_mul (mul_le_mul hxkR hk1 (by positivity) (by positivity)) hk2
              (by positivity) (by positivity)
    refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
    calc
      ∑ k ∈ Finset.range (N + 1), mass (a * z) (N - z) N k * (1 / (k : ℝ) - R2 k)
          ≤ ∑ k ∈ Finset.range (N + 1), mass (a * z) (N - z) N k * (2 / (x : ℝ) ^ 3) :=
        Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Finset.range (N + 1), mass (a * z) (N - z) N k) * (2 / (x : ℝ) ^ 3) := by
        rw [← Finset.sum_mul]
      _ = 2 / (x : ℝ) ^ 3 := by rw [sum_mass _ _ _ hN_le, one_mul]
  have hR2_split : ∀ z : ℕ, z = x ∨ z = x + 1 →
      average (a * z) (N - z) N R2 = F1_val a N z + u_val a N z * v_val a z := by
    intro z hz
    have hz1 : 1 ≤ z := by omega
    have hzN : z ≤ N := by omega
    have hb : N - z < N + 1 := by omega
    have hz_az : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
    have hN_le : N ≤ a * z + (N - z) := by omega
    have hadd : average (a * z) (N - z) N R2 =
        average (a * z) (N - z) N (fun k => 1 / ((k : ℝ) + 1)) +
        average (a * z) (N - z) N (fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      unfold average
      simp only [R2, mul_add, Finset.sum_add_distrib]
    rw [hadd, average_inv_succ _ _ _ hb hN_le, average_inv_succ_mul _ _ _ hb hN_le]
    dsimp [F1_val, u_val, v_val]
    rw [Nat.cast_sub hzN]
    push_cast
    field_simp
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have herr_diff : |(x : ℝ) * ((x : ℝ) + 1) *
      ((reciprocalMean a N x - average (a * x) (N - x) N R2) -
       (reciprocalMean a N (x + 1) - average (a * (x + 1)) (N - (x + 1)) N R2))| ≤
      4 / (x : ℝ) := by
    have h0x := hR2_err x (Or.inl rfl)
    have h0x1 := hR2_err (x + 1) (Or.inr rfl)
    have habs : |(reciprocalMean a N x - average (a * x) (N - x) N R2) -
        (reciprocalMean a N (x + 1) - average (a * (x + 1)) (N - (x + 1)) N R2)| ≤
        2 / (x : ℝ) ^ 3 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      (x : ℝ) * ((x : ℝ) + 1) * _
          ≤ (x : ℝ) * ((x : ℝ) + 1) * (2 / (x : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ (x : ℝ) * (2 * (x : ℝ)) * (2 / (x : ℝ) ^ 3) := by
        have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        gcongr; linarith
      _ = 4 / (x : ℝ) := by field_simp; ring
  have hF1_diff := large_x_F1_diff a N x ha hx hxN
  have huv_diff := large_x_uv_diff a N x ha hx hxN
  have hcomb : (x : ℝ) * ((x : ℝ) + 1) * (reciprocalMean a N x - reciprocalMean a N (x + 1)) -
      1 / (a : ℝ) =
      (x : ℝ) * ((x : ℝ) + 1) *
        ((reciprocalMean a N x - average (a * x) (N - x) N R2) -
         (reciprocalMean a N (x + 1) - average (a * (x + 1)) (N - (x + 1)) N R2)) +
      ((x : ℝ) * ((x : ℝ) + 1) * (F1_val a N x - F1_val a N (x + 1)) - 1 / (a : ℝ)) +
      (x : ℝ) * ((x : ℝ) + 1) * (u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1)) := by
    rw [hR2_split x (Or.inl rfl), hR2_split (x + 1) (Or.inr rfl)]
    ring
  rw [hcomb]
  have htri1 := abs_add_le
    ((x : ℝ) * ((x : ℝ) + 1) *
      ((reciprocalMean a N x - average (a * x) (N - x) N R2) -
       (reciprocalMean a N (x + 1) - average (a * (x + 1)) (N - (x + 1)) N R2)) +
      ((x : ℝ) * ((x : ℝ) + 1) * (F1_val a N x - F1_val a N (x + 1)) - 1 / (a : ℝ)))
    ((x : ℝ) * ((x : ℝ) + 1) * (u_val a N x * v_val a x - u_val a N (x + 1) * v_val a (x + 1)))
  have htri2 := abs_add_le
    ((x : ℝ) * ((x : ℝ) + 1) *
      ((reciprocalMean a N x - average (a * x) (N - x) N R2) -
       (reciprocalMean a N (x + 1) - average (a * (x + 1)) (N - (x + 1)) N R2)))
    ((x : ℝ) * ((x : ℝ) + 1) * (F1_val a N x - F1_val a N (x + 1)) - 1 / (a : ℝ))
  have h20 : 4 / (x : ℝ) + 2 / (x : ℝ) + 14 / (x : ℝ) = 20 / (x : ℝ) := by ring
  linarith [htri1, htri2, herr_diff, hF1_diff, huv_diff, h20]

private lemma choose_le_pow_self (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [Nat.choose_zero_succ]
    | succ n =>
      have h := Nat.add_one_mul_choose_eq n k
      have hmul : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by linarith
      have hle : (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := by
        calc
          (n + 1).choose (k + 1) ≤ (k + 1) * (n + 1).choose (k + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          _ = (n + 1) * n.choose k := hmul
      calc
        (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := hle
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left _ (ih n)
        _ ≤ (n + 1) * (n + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
        _ = (n + 1) ^ (k + 1) := by ring

private lemma small_x_bound (a M N z : ℕ) (ha : 1 < a) (hz1 : 1 ≤ z) (hzM : z ≤ M)
    (hN : a * M < N) :
    |reciprocalMean a N z - 1 / ((a * z : ℕ) : ℝ)| ≤
      ((a * M : ℕ) : ℝ) * (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) := by
  have hzN : z ≤ N := by nlinarith
  have hz_az : z ≤ a * z := Nat.le_mul_of_pos_left z (by omega)
  have hN_le : N ≤ a * z + (N - z) := by omega
  have hsub : reciprocalMean a N z - 1 / ((a * z : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (N + 1),
        mass (a * z) (N - z) N k * (1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)) := by
    unfold reciprocalMean average
    have h1 : 1 / ((a * z : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (N + 1), mass (a * z) (N - z) N k * (1 / ((a * z : ℕ) : ℝ)) := by
      rw [← Finset.sum_mul, sum_mass _ _ _ hN_le, one_mul]
    conv_lhs => rhs; rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsub]
  have habs_sum :
      |∑ k ∈ Finset.range (N + 1),
          mass (a * z) (N - z) N k * (1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ))| ≤
        ∑ k ∈ Finset.range (N + 1),
          mass (a * z) (N - z) N k * |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)| := by
    calc
      |∑ k ∈ Finset.range (N + 1),
          mass (a * z) (N - z) N k * (1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ))|
          ≤ ∑ k ∈ Finset.range (N + 1),
            |mass (a * z) (N - z) N k * (1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (N + 1),
            mass (a * z) (N - z) N k * |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (mass_nonneg _ _ _ _)]
  have hterm_bound : ∀ k ∈ Finset.range (N + 1),
      mass (a * z) (N - z) N k * |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)| ≤
        if k < a * M then (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) else 0 := by
    intro k hk_range
    by_cases hkz : k < z
    · rw [mass_eq_zero_of_lt a N z k hzN hkz, zero_mul]
      split_ifs <;> positivity
    · by_cases hkaz : a * z ≤ k
      · by_cases heq : k = a * z
        · subst heq
          simp
          split_ifs <;> positivity
        · have hlt : a * z < k := by omega
          unfold mass
          rw [Nat.choose_eq_zero_of_lt hlt]
          simp
          split_ifs <;> positivity
      · have hk_lt_aM : k < a * M := by nlinarith
        rw [if_pos hk_lt_aM]
        have hk1 : 1 ≤ k := by omega
        have haz1 : 1 ≤ a * z := by nlinarith
        have hdiff_le : |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)| ≤ 1 := by
          have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hazR : (1 : ℝ) ≤ ((a * z : ℕ) : ℝ) := by exact_mod_cast haz1
          have h1 : 0 ≤ 1 / (k : ℝ) := by positivity
          have h2 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hkR (by positivity)
          have h3 : 0 ≤ 1 / ((a * z : ℕ) : ℝ) := by positivity
          have h4 : 1 / ((a * z : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hazR (by positivity)
          rw [abs_le]
          constructor <;> linarith
        have hmass_le : mass (a * z) (N - z) N k ≤
            (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) := by
          unfold mass
          have hchoose1 : (a * z).choose k ≤ 2 ^ (a * M) :=
            (choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
          have hchoose2 : (N - z).choose (N - k) ≤ N ^ (k - z) := by
            have hsymm : (N - z).choose (N - k) = (N - z).choose (k - z) := by
              have hle : N - k ≤ N - z := by omega
              have hsub' : N - z - (N - k) = k - z := by omega
              rw [← Nat.choose_symm hle, hsub']
            rw [hsymm]
            exact (choose_le_pow_self (N - z) (k - z)).trans
              (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
          have hden_ge : N ^ ((a - 1) * z) ≤
              (a * M).factorial * ((a * z + (N - z)).choose N) := by
            have hsum_eq : a * z + (N - z) = N + (a - 1) * z := by
              have : z ≤ a * z := by nlinarith
              zify [hzN, this, (by omega : 1 ≤ a)]
              ring
            rw [hsum_eq]
            have hsymm2 : (N + (a - 1) * z).choose N = (N + (a - 1) * z).choose ((a - 1) * z) := by
              have hle : N ≤ N + (a - 1) * z := Nat.le_add_right _ _
              rw [← Nat.choose_symm hle]
              congr 1
              omega
            rw [hsymm2]
            have hpow := pow_le_factorial_mul_choose N ((a - 1) * z)
            have hfac_le : (a - 1) * z ≤ a * M := Nat.mul_le_mul (Nat.sub_le a 1) hzM
            have hfac : ((a - 1) * z).factorial ≤ (a * M).factorial :=
              Nat.factorial_le hfac_le
            exact hpow.trans (Nat.mul_le_mul_right _ hfac)
          have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hdenR : (0 : ℝ) < ((a * z + (N - z)).choose N : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos hN_le)
          have hc1R : ((a * z).choose k : ℝ) ≤ (2 ^ (a * M) : ℝ) := by exact_mod_cast hchoose1
          have hc2R : ((N - z).choose (N - k) : ℝ) ≤ (N : ℝ) ^ (k - z) := by exact_mod_cast hchoose2
          have hden_geR : (N : ℝ) ^ ((a - 1) * z) ≤
              ((a * M).factorial : ℝ) * ((a * z + (N - z)).choose N : ℝ) := by exact_mod_cast hden_ge
          have hpow_le : (N : ℝ) ^ (k - z) * (N : ℝ) ≤ (N : ℝ) ^ ((a - 1) * z) := by
            have hexp : k - z + 1 ≤ (a - 1) * z := by
              have h1 : k < a * z := by omega
              have h2 : z ≤ k := by omega
              have h3 : a * z = (a - 1) * z + z := by
                zify [(by omega : 1 ≤ a)]
                ring
              omega
            calc
              (N : ℝ) ^ (k - z) * (N : ℝ) = (N : ℝ) ^ (k - z + 1) := by ring
              _ ≤ (N : ℝ) ^ ((a - 1) * z) := by
                exact_mod_cast Nat.pow_le_pow_right (by omega) hexp
          rw [div_le_div_iff₀ hdenR hNR]
          calc
            ((a * z).choose k : ℝ) * ((N - z).choose (N - k) : ℝ) * (N : ℝ)
                ≤ (2 ^ (a * M) : ℝ) * (N : ℝ) ^ (k - z) * (N : ℝ) := by
              gcongr
            _ = (2 ^ (a * M) : ℝ) * ((N : ℝ) ^ (k - z) * (N : ℝ)) := by ring
            _ ≤ (2 ^ (a * M) : ℝ) * (N : ℝ) ^ ((a - 1) * z) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ ≤ (2 ^ (a * M) : ℝ) * (((a * M).factorial : ℝ) * ((a * z + (N - z)).choose N : ℝ)) :=
              mul_le_mul_of_nonneg_left hden_geR (by positivity)
            _ = (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) * ((a * z + (N - z)).choose N : ℝ) := by ring
        calc
          mass (a * z) (N - z) N k * |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)|
              ≤ mass (a * z) (N - z) N k * 1 :=
            mul_le_mul_of_nonneg_left hdiff_le (mass_nonneg _ _ _ _)
          _ = mass (a * z) (N - z) N k := mul_one _
          _ ≤ (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) := hmass_le
  calc
    |∑ k ∈ Finset.range (N + 1),
        mass (a * z) (N - z) N k * (1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.range (N + 1),
          mass (a * z) (N - z) N k * |1 / (k : ℝ) - 1 / ((a * z : ℕ) : ℝ)| := habs_sum
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (if k < a * M then (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) else 0) :=
      Finset.sum_le_sum hterm_bound
    _ = ∑ k ∈ Finset.range (a * M),
          ((2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ)) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (N + 1)).filter (· < a * M) = Finset.range (a * M) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfilt]
    _ = ((a * M : ℕ) : ℝ) * (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ) / (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_195442.main := by
  intro a ha ε hε
  let M : ℕ := Nat.ceil (40 / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_ge : (40 : ℝ) / ε ≤ (M : ℝ) := by
    have h1 := Nat.le_ceil (40 / ε)
    have h2 : (Nat.ceil (40 / ε) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil (40 / ε))
    linarith
  let C : ℝ := ((a * M : ℕ) : ℝ) * (2 ^ (a * M) : ℝ) * ((a * M).factorial : ℝ)
  let N₀ : ℕ := Nat.ceil (4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε) + a * M + 2
  refine ⟨N₀, fun N hN x hx hxN => ?_⟩
  by_cases hxM : M ≤ x
  · have hbound := large_x_bound a N x ha hx hxN
    have h20 : 20 / (x : ℝ) < ε := by
      have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have hMx : (M : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxM
      have h40 : 40 / (M : ℝ) ≤ ε :=
        (div_le_iff₀ (by exact_mod_cast hM_pos : (0 : ℝ) < (M : ℝ))).mpr
          (by nlinarith [(div_le_iff₀ hε).mp hM_ge])
      have h20M : 20 / (x : ℝ) ≤ 20 / (M : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hMx
      have h20_40 : 20 / (M : ℝ) < 40 / (M : ℝ) := by
        rw [div_lt_div_iff_of_pos_right (by exact_mod_cast hM_pos)]
        norm_num
      linarith
    exact lt_of_le_of_lt hbound h20
  · have hx_lt_M : x < M := by omega
    have hNaM : a * M < N := by omega
    have hbx := small_x_bound a M N x ha hx (by omega) hNaM
    have hbx1 := small_x_bound a M N (x + 1) ha (by omega) (by omega) hNaM
    have h1a : (x : ℝ) * ((x : ℝ) + 1) * (1 / ((a * x : ℕ) : ℝ) - 1 / ((a * (x + 1) : ℕ) : ℝ)) =
        1 / (a : ℝ) := by
      push_cast
      have hxR : (x : ℝ) ≠ 0 := by positivity
      have haR : (a : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hdiff_eq : (x : ℝ) * ((x : ℝ) + 1) *
        (reciprocalMean a N x - reciprocalMean a N (x + 1)) - 1 / (a : ℝ) =
        (x : ℝ) * ((x : ℝ) + 1) *
          ((reciprocalMean a N x - 1 / ((a * x : ℕ) : ℝ)) -
            (reciprocalMean a N (x + 1) - 1 / ((a * (x + 1) : ℕ) : ℝ))) := by
      rw [← h1a]
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
    have habs_diff : |(reciprocalMean a N x - 1 / ((a * x : ℕ) : ℝ)) -
        (reciprocalMean a N (x + 1) - 1 / ((a * (x + 1) : ℕ) : ℝ))| ≤ 2 * C / (N : ℝ) := by
      have htri := abs_sub (reciprocalMean a N x - 1 / ((a * x : ℕ) : ℝ))
        (reciprocalMean a N (x + 1) - 1 / ((a * (x + 1) : ℕ) : ℝ))
      have hC_sum : C / (N : ℝ) + C / (N : ℝ) = 2 * C / (N : ℝ) := by ring
      dsimp [C] at *
      linarith [htri, hbx, hbx1, hC_sum]
    have hxx1 : (x : ℝ) * ((x : ℝ) + 1) ≤ (M : ℝ) * ((M : ℝ) + 1) := by
      have : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : x ≤ M)
      nlinarith
    have hN_ge : 4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε + 1 ≤ (N : ℝ) := by
      have h1 : (Nat.ceil (4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε) + 1 ≤ N)
      have h2 := Nat.le_ceil (4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε)
      linarith
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc
      (x : ℝ) * ((x : ℝ) + 1) *
          |(reciprocalMean a N x - 1 / ((a * x : ℕ) : ℝ)) -
            (reciprocalMean a N (x + 1) - 1 / ((a * (x + 1) : ℕ) : ℝ))|
          ≤ (M : ℝ) * ((M : ℝ) + 1) * (2 * C / (N : ℝ)) :=
        mul_le_mul hxx1 habs_diff (abs_nonneg _) (by positivity)
      _ = 2 * (M : ℝ) * ((M : ℝ) + 1) * C / (N : ℝ) := by ring
      _ < ε := by
        rw [div_lt_iff₀ hNR]
        have hC_nn : 0 ≤ C := by positivity
        have hM_nn : 0 ≤ (M : ℝ) * ((M : ℝ) + 1) * C := by positivity
        have hmul : 4 * (M : ℝ) * ((M : ℝ) + 1) * C ≤ ε * (N : ℝ) - ε := by
          have : 4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε ≤ (N : ℝ) - 1 := by linarith
          calc
            4 * (M : ℝ) * ((M : ℝ) + 1) * C = (4 * (M : ℝ) * ((M : ℝ) + 1) * C / ε) * ε := by
              field_simp
            _ ≤ ((N : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right this (le_of_lt hε)
            _ = ε * (N : ℝ) - ε := by ring
        linarith

