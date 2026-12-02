import OMAStatements.S_mo_308969
import Mathlib

namespace OMA.W282_308969
open OMA.S_mo_308969

lemma choose_lb (M j : ℕ) (hj : j ≤ M) :
    Real.log 2 * ((M : ℝ) - |2 * (j : ℝ) - M|) - Real.log (M + 1) ≤
      Real.log ((M.choose j : ℕ) : ℝ) := by
  set m := min j (M - j) with hm
  have h2m : 2 * m ≤ M := by omega
  have hc : (2 * m).choose m ≤ M.choose j := by
    rcases le_total j (M - j) with h | h
    · have : m = j := by omega
      rw [this]; exact Nat.choose_le_choose j (by omega)
    · have : m = M - j := by omega
      rw [this, ← Nat.choose_symm hj]; exact Nat.choose_le_choose _ (by omega)
  have h4 := Nat.four_pow_le_two_mul_add_one_mul_central_binom m
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have key : (4 : ℝ) ^ m ≤ ((M : ℝ) + 1) * (M.choose j : ℕ) := by
    have : 4 ^ m ≤ (M + 1) * M.choose j :=
      h4.trans (Nat.mul_le_mul (by omega) hc)
    exact_mod_cast this
  have hcpos : (0 : ℝ) < (M.choose j : ℕ) := by
    have := hpos.trans_le hc; exact_mod_cast this
  have habs : (M : ℝ) - |2 * (j : ℝ) - M| = 2 * m := by
    rcases le_total j (M - j) with h | h
    · have e : m = j := by omega
      have : (j : ℝ) * 2 ≤ M := by exact_mod_cast (by omega : j * 2 ≤ M)
      rw [abs_of_nonpos (by linarith), e]; ring
    · have e : m = M - j := by omega
      have : (M : ℝ) ≤ j * 2 := by exact_mod_cast (by omega : M ≤ j * 2)
      rw [abs_of_nonneg (by linarith), e, Nat.cast_sub hj]; ring
  rw [habs]
  have hl := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) hcpos.ne', Real.log_pow] at hl
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this] at hl
  linarith

lemma choose_ub (M j : ℕ) : Real.log ((M.choose j : ℕ) : ℝ) ≤ M * Real.log 2 := by
  rcases Nat.eq_zero_or_pos (M.choose j) with h | h
  · rw [h]; simp; positivity
  · have : ((M.choose j : ℕ) : ℝ) ≤ 2 ^ M := by exact_mod_cast Nat.choose_le_two_pow M j
    have := Real.log_le_log (by exact_mod_cast h) this
    rwa [Real.log_pow] at this

/-- variance identity -/
lemma var_id (n : ℕ) :
    ∑ ν ∈ Finset.range (n + 1), ((n.choose ν : ℕ) : ℝ) * ((n : ℝ) - 2 * ν) ^ 2 = (n : ℝ) * 2 ^ n := by
  have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) (bernsteinPolynomial.variance ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one, bernsteinPolynomial, nsmul_eq_mul] at h
  have e : ∀ ν ∈ Finset.range (n + 1), ((n.choose ν : ℕ) : ℝ) * ((n : ℝ) - 2 * ν) ^ 2 =
      4 * 2 ^ n * (((n : ℝ) * (1 / 2) - ν) ^ 2 *
        ((n.choose ν : ℝ) * (1 / 2) ^ ν * (1 - 1 / 2) ^ (n - ν))) := by
    intro ν hν
    have hν' : ν ≤ n := by simp at hν; omega
    have : (1 / 2 : ℝ) ^ ν * (1 - 1 / 2) ^ (n - ν) = (1 / 2) ^ n := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' hν']
    rw [mul_assoc (n.choose ν : ℝ), this]
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-((n.choose ν : ℝ) * ((n : ℝ) - 2 * ν) ^ 2)) * h2
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h]
  field_simp
  ring

noncomputable def dd (n m : ℕ) : ℝ := ((n.choose m : ℕ) : ℝ) - (shiftedChoose n m 1 : ℕ)

lemma dd_eq (n m : ℕ) (hm : m ≤ n + 1) :
    dd n m * (n + 1) = ((n + 1).choose m : ℕ) * ((n : ℝ) + 1 - 2 * m) := by
  unfold dd shiftedChoose
  rcases m with _ | r
  · simp
  · rw [if_pos (by omega), show r + 1 - 1 = r by omega]
    have h1 := Nat.choose_mul_succ_eq n (r + 1)
    have h2 := Nat.add_one_mul_choose_eq n r
    have h1' : ((n.choose (r + 1) : ℕ) : ℝ) * (n + 1) = ((n + 1).choose (r + 1) : ℕ) * ((n : ℝ) - r) := by
      have : ((n + 1 - (r + 1) : ℕ) : ℝ) = (n : ℝ) - r := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    have h2' : ((n : ℝ) + 1) * (n.choose r : ℕ) = ((n + 1).choose (r + 1) : ℕ) * ((r : ℝ) + 1) := by
      exact_mod_cast h2
    push_cast
    linear_combination h1' - h2'

lemma dd_zero (n m : ℕ) (hm : n + 2 ≤ m) : dd n m = 0 := by
  unfold dd shiftedChoose
  rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma dd_sum (n L : ℕ) :
    ∑ m ∈ Finset.range L, |dd n m| ≤ 2 ^ (n + 1) / Real.sqrt (n + 1) := by
  have hsub : ∑ m ∈ Finset.range L, |dd n m| ≤ ∑ m ∈ Finset.range (n + 2), |dd n m| := by
    calc ∑ m ∈ Finset.range L, |dd n m| ≤ ∑ m ∈ Finset.range ((n + 2) + L), |dd n m| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ m ∈ Finset.range (n + 2), |dd n m| := by
          rw [Finset.sum_range_add]
          simp [dd_zero n _ (by omega : n + 2 ≤ n + 2 + _)]
  refine hsub.trans ?_
  set T := Real.sqrt (n + 1) with hT
  have hTpos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hT2 : T * T = (n : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  have hterm : ∀ m ∈ Finset.range (n + 2), |dd n m| ≤
      ((n + 1).choose m : ℕ) * ((((n : ℝ) + 1 - 2 * m) ^ 2 / T + T) / 2) / ((n : ℝ) + 1) := by
    intro m hm
    have hm' : m ≤ n + 1 := by simp at hm; omega
    have e := dd_eq n m hm'
    have hd : dd n m = ((n + 1).choose m : ℕ) * ((n : ℝ) + 1 - 2 * m) / ((n : ℝ) + 1) := by
      rw [← e]; field_simp
    rw [hd, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1).choose m : ℕ)),
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set y := (n : ℝ) + 1 - 2 * m
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_add' _ _ _ hTpos.ne', le_div_iff₀ hTpos]
    nlinarith [sq_nonneg (|y| - T), sq_abs y]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_div]
  have hv := var_id (n + 1)
  have hs : ∑ m ∈ Finset.range (n + 2), (((n + 1).choose m : ℕ) : ℝ) = 2 ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  have : ∑ m ∈ Finset.range (n + 2), (((n + 1).choose m : ℕ) : ℝ) *
      ((((n : ℝ) + 1 - 2 * m) ^ 2 / T + T) / 2) =
      ((∑ m ∈ Finset.range (n + 2), (((n + 1).choose m : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ)) - 2 * m) ^ 2) / T
        + T * ∑ m ∈ Finset.range (n + 2), (((n + 1).choose m : ℕ) : ℝ)) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  rw [this, hv, hs]
  push_cast
  field_simp
  rw [← hT2]
  ring

lemma shift_succ (n i u : ℕ) : shiftedChoose n (i + 1) (u + 1) = shiftedChoose n i u := by
  unfold shiftedChoose
  by_cases h : u ≤ i
  · rw [if_pos (by omega), if_pos h, show i + 1 - (u + 1) = i - u by omega]
  · rw [if_neg (by omega), if_neg h]

lemma shift_zero (n u : ℕ) : shiftedChoose n 0 (u + 1) = 0 := by
  unfold shiftedChoose; rw [if_neg (by omega)]

lemma K_sum (n : ℕ) : ∀ u L : ℕ, ∑ i ∈ Finset.range L,
    |((shiftedChoose n i u : ℕ) : ℝ) - (shiftedChoose n i (u + 1) : ℕ)| ≤
      2 ^ (n + 1) / Real.sqrt (n + 1) := by
  intro u
  induction u with
  | zero =>
    intro L
    have := dd_sum n L
    convert this using 2 with i _
    unfold dd shiftedChoose
    simp
  | succ u ih =>
    intro L
    rcases L with _ | L
    · simp; positivity
    · rw [Finset.sum_range_succ']
      simp only [shift_succ, shift_zero, sub_self, abs_zero, add_zero]
      exact ih L

lemma choose_sub_le : ∀ k n r : ℕ, k ≤ r → r ≤ n → (n - k).choose (r - k) ≤ n.choose r := by
  intro k
  induction k with
  | zero => intro n r _ _; simp
  | succ k ih =>
    intro n r hk hr
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have := ih n' r' (by omega) (by omega)
    rw [show n' + 1 - (k + 1) = n' - k by omega, show r' + 1 - (k + 1) = r' - k by omega,
      Nat.choose_succ_succ]
    omega

lemma tele (n i k : ℕ) (hk : 1 ≤ k) :
    |((shiftedChoose n i 1 : ℕ) : ℝ) - (shiftedChoose n i k : ℕ)| ≤
      ∑ u ∈ Finset.range (k - 1),
        |((shiftedChoose n i (u + 1) : ℕ) : ℝ) - (shiftedChoose n i (u + 1 + 1) : ℕ)| := by
  have := Finset.sum_range_sub' (fun u => ((shiftedChoose n i (u + 1) : ℕ) : ℝ)) (k - 1)
  simp only [zero_add, Nat.sub_add_cancel hk] at this
  rw [← this]
  exact Finset.abs_sum_le_sum_abs _ _

lemma term_lb (N k i : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (hi : i ≤ N) :
    innerIndex N k i ≤ (N + 1).choose i ∧
    Real.log 2 * (((N + 1).choose i : ℕ) - (|dd N i| + 2 * ∑ u ∈ Finset.range (k - 1),
        |((shiftedChoose (N - k) i (u + 1) : ℕ) : ℝ) - (shiftedChoose (N - k) i (u + 1 + 1) : ℕ)|))
      - Real.log (((N + 1).choose i : ℕ) + 1) ≤
      Real.log ((((N + 1).choose i).choose (innerIndex N k i) : ℕ) : ℝ) := by
  have hM : (N + 1).choose i = N.choose i + shiftedChoose N i 1 := by
    unfold shiftedChoose
    rcases i with _ | r
    · simp
    · rw [if_pos (by omega), Nat.choose_succ_succ]; simp [add_comm]
  have hs : shiftedChoose (N - k) i k ≤ N.choose i := by
    unfold shiftedChoose
    split_ifs with h
    · exact choose_sub_le k N i h hi
    · exact Nat.zero_le _
  have ht : shiftedChoose (N - k) i 1 ≤ shiftedChoose N i 1 := by
    unfold shiftedChoose
    split_ifs
    · exact Nat.choose_le_choose _ (by omega)
    · exact le_rfl
  have hj : innerIndex N k i ≤ (N + 1).choose i := by
    unfold innerIndex; omega
  refine ⟨hj, ?_⟩
  refine le_trans ?_ (choose_lb _ _ hj)
  have hjr : ((innerIndex N k i : ℕ) : ℝ) = (N.choose i : ℕ) - (shiftedChoose (N - k) i k : ℕ)
      + (shiftedChoose (N - k) i 1 : ℕ) := by
    unfold innerIndex; push_cast [Nat.cast_sub hs]; ring
  have hMr : (((N + 1).choose i : ℕ) : ℝ) = (N.choose i : ℕ) + (shiftedChoose N i 1 : ℕ) := by
    rw [hM]; push_cast; ring
  have habs : |2 * ((innerIndex N k i : ℕ) : ℝ) - (((N + 1).choose i : ℕ) : ℝ)| ≤
      |dd N i| + 2 * |((shiftedChoose (N - k) i 1 : ℕ) : ℝ) - (shiftedChoose (N - k) i k : ℕ)| := by
    rw [hjr, hMr]
    unfold dd
    calc _ = |(((N.choose i : ℕ) : ℝ) - (shiftedChoose N i 1 : ℕ)) + 2 * (((shiftedChoose (N - k) i 1 : ℕ) : ℝ) - (shiftedChoose (N - k) i k : ℕ))| := by ring_nf
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
  have := tele (N - k) i k hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

lemma sumM (N : ℕ) : ∑ i ∈ Finset.range (N + 1), ((((N + 1).choose i : ℕ)) : ℝ) = 2 ^ (N + 1) - 1 := by
  have h := Nat.sum_range_choose (N + 1)
  rw [Finset.sum_range_succ, Nat.choose_self] at h
  have : ((∑ i ∈ Finset.range (N + 1), (N + 1).choose i : ℕ) : ℝ) + 1 = 2 ^ (N + 1) := by
    exact_mod_cast h
  push_cast at this
  linarith

lemma upper (N k : ℕ) : logSum N k ≤ 2 ^ (N + 1) * Real.log 2 := by
  unfold logSum
  calc _ ≤ ∑ i ∈ Finset.range (N + 1), ((((N + 1).choose i : ℕ)) : ℝ) * Real.log 2 :=
        Finset.sum_le_sum (fun i _ => choose_ub _ _)
    _ = (2 ^ (N + 1) - 1) * Real.log 2 := by rw [← Finset.sum_mul, sumM]
    _ ≤ _ := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith

lemma lower (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    Real.log 2 * (2 ^ (N + 1) - 1 - 2 ^ (N + 1) / Real.sqrt (N + 1)
      - 2 * ((k - 1 : ℕ) : ℝ) * (2 ^ (N - k + 1) / Real.sqrt ((N - k : ℕ) + 1))
      - ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ logSum N k := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logSum
  have hterm := fun i (hi : i ∈ Finset.range (N + 1)) =>
    (term_lb N k i hk hkN (by simp at hi; omega)).2
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sumM,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA := dd_sum N (N + 1)
  have hB : ∑ i ∈ Finset.range (N + 1), ∑ u ∈ Finset.range (k - 1),
      |((shiftedChoose (N - k) i (u + 1) : ℕ) : ℝ) - (shiftedChoose (N - k) i (u + 1 + 1) : ℕ)| ≤
      ((k - 1 : ℕ) : ℝ) * (2 ^ (N - k + 1) / Real.sqrt ((N - k : ℕ) + 1)) := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ u ∈ Finset.range (k - 1), 2 ^ (N - k + 1) / Real.sqrt ((N - k : ℕ) + 1) :=
          Finset.sum_le_sum (fun u _ => K_sum (N - k) (u + 1) (N + 1))
      _ = _ := by simp
  have hC : ∑ i ∈ Finset.range (N + 1), Real.log ((((N + 1).choose i : ℕ) : ℝ) + 1) ≤
      ((N : ℝ) + 1) * ((N : ℝ) + 2) * Real.log 2 := by
    calc _ ≤ ∑ i ∈ Finset.range (N + 1), ((N : ℝ) + 2) * Real.log 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : ((((N + 1).choose i : ℕ) : ℝ) + 1) ≤ 2 ^ (N + 2) := by
            have : ((N + 1).choose i : ℕ) ≤ 2 ^ (N + 1) := Nat.choose_le_two_pow _ _
            have h' : (((N + 1).choose i : ℕ) : ℝ) ≤ 2 ^ (N + 1) := by exact_mod_cast this
            have : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
            rw [pow_succ]; linarith
          have := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at this
          push_cast at this ⊢
          linarith
      _ = _ := by simp; ring
  nlinarith

end OMA.W282_308969

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_308969.main := by
  intro k hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : Tendsto (fun m : ℕ => (Real.sqrt ((m : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hs2 := hs.comp (tendsto_sub_atTop_nat k)
  have hp : Tendsto (fun N : ℕ => ((2 : ℝ) ^ (N + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat 1))
  have hq2 := (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hq1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).comp (tendsto_add_atTop_nat 1)
  have hsum := ((((hp.add (hs.comp (tendsto_add_atTop_nat 0))).add
    (hs2.const_mul (2 * ((k - 1 : ℕ) : ℝ)))).add hq2).add hq1)
  have hg := hsum.const_sub 1
  simp only [mul_zero, add_zero, sub_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with N hN
    have hL := OMA.W282_308969.lower N k hk hN
    have hD : (0 : ℝ) < 2 ^ (N + 1) * Real.log 2 := by positivity
    rw [le_div_iff₀ hD]
    have e1 : (2 : ℝ) ^ (N - k + 1) ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : 0 < Real.sqrt ((N - k : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq1 : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have e2 : 2 ^ (N - k + 1) / Real.sqrt ((N - k : ℕ) + 1) ≤
        2 ^ (N + 1) * (Real.sqrt (((N - k : ℕ) : ℝ) + 1))⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right e1 (by positivity)
    have hk0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
    have hP : (0 : ℝ) < 2 ^ (N + 1) := by positivity
    simp only [Function.comp, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    have hx : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
    rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring] at *
    have key : (1 - (((2 : ℝ) ^ (N + 1))⁻¹ + (Real.sqrt ((N : ℝ) + 1))⁻¹ +
        2 * ((k - 1 : ℕ) : ℝ) * (Real.sqrt (((N - k : ℕ) : ℝ) + 1))⁻¹ +
        ((N : ℝ) + 1) ^ 2 / 2 ^ (N + 1) + ((N : ℝ) + 1) ^ 1 / 2 ^ (N + 1))) * 2 ^ (N + 1)
        ≤ 2 ^ (N + 1) - 1 - 2 ^ (N + 1) / Real.sqrt (N + 1)
          - 2 * ((k - 1 : ℕ) : ℝ) * (2 ^ (N - k + 1) / Real.sqrt ((N - k : ℕ) + 1))
          - ((N : ℝ) + 1) * ((N : ℝ) + 2) := by
      have a1 : ((2 : ℝ) ^ (N + 1))⁻¹ * 2 ^ (N + 1) = 1 := inv_mul_cancel₀ hP.ne'
      have a2 : (Real.sqrt ((N : ℝ) + 1))⁻¹ * 2 ^ (N + 1) = 2 ^ (N + 1) / Real.sqrt (N + 1) := by
        rw [div_eq_mul_inv, mul_comm]
      have a3 : ((N : ℝ) + 1) ^ 2 / 2 ^ (N + 1) * 2 ^ (N + 1) = ((N : ℝ) + 1) ^ 2 := by
        field_simp
      have a4 : ((N : ℝ) + 1) ^ 1 / 2 ^ (N + 1) * 2 ^ (N + 1) = ((N : ℝ) + 1) := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ))]
    nlinarith
  · filter_upwards with N
    rw [div_le_one (by positivity)]
    exact OMA.W282_308969.upper N k
