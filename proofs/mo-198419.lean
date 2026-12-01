import OMAStatements.S_mo_198419
import Mathlib

namespace OMA.S_mo_198419_Proof

private noncomputable def f (n : ℕ) : ℝ :=
  Real.log (Real.log (Real.log (n : ℝ)))

private noncomputable def g (n : ℕ) : ℝ :=
  f n - f 28

private noncomputable def greedySum : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if 29 ≤ n + 1 ∧ greedySum n + 1 / ((n + 1 : ℕ) : ℝ) ≤ g (n + 1) then
      greedySum n + 1 / ((n + 1 : ℕ) : ℝ)
    else
      greedySum n

private def greedySet : Set ℕ :=
  {k | 29 ≤ k ∧ greedySum (k - 1) + 1 / (k : ℝ) ≤ g k}

private lemma sum_indicator_eq_greedySum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, greedySet.indicator (fun m => (1 : ℝ) / m) k = greedySum n := by
  induction n with
  | zero => simp [greedySum]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, greedySum]
    by_cases h : 29 ≤ n + 1 ∧ greedySum n + 1 / ((n + 1 : ℕ) : ℝ) ≤ g (n + 1)
    · have hmem : n + 1 ∈ greedySet := by simpa [greedySet] using h
      rw [if_pos h, Set.indicator_of_mem hmem]
    · have hmem : n + 1 ∉ greedySet := by simpa [greedySet] using h
      rw [if_neg h, Set.indicator_of_notMem hmem, add_zero]

private lemma greedySum_eq_zero_of_le {n : ℕ} (hn : n ≤ 28) : greedySum n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hnot : ¬ (29 ≤ n + 1 ∧ greedySum n + 1 / ((n + 1 : ℕ) : ℝ) ≤ g (n + 1)) := by
      intro h; omega
    rw [greedySum, if_neg hnot, ih (by omega)]

private lemma log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a - Real.log b ≤ (a - b) / b := by
  rw [← Real.log_div ha.ne' hb.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have hEq : a / b - 1 = (a - b) / b := by field_simp
  linarith

private lemma exp_exp_one_lt_27 : Real.exp (Real.exp 1) < 27 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he
  have h2 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (Real.exp 1) ^ 3 < 3 ^ 3 := by
    nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
  linarith

private lemma log_gt_two {m : ℕ} (hm : 28 ≤ m) : 2 < Real.log (m : ℝ) := by
  have hm27 : (27 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 27 < m)
  have hexp : Real.exp (Real.exp 1) < (m : ℝ) := lt_trans exp_exp_one_lt_27 hm27
  have hlog : Real.exp 1 < Real.log (m : ℝ) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (m : ℝ) := Real.log_lt_log (Real.exp_pos _) hexp
  linarith [Real.exp_one_gt_d9]

private lemma log_log_gt_one {m : ℕ} (hm : 28 ≤ m) : 1 < Real.log (Real.log (m : ℝ)) := by
  have hm27 : (27 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 27 < m)
  have hexp : Real.exp (Real.exp 1) < (m : ℝ) := lt_trans exp_exp_one_lt_27 hm27
  have hlog : Real.exp 1 < Real.log (m : ℝ) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (m : ℝ) := Real.log_lt_log (Real.exp_pos _) hexp
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (Real.log (m : ℝ)) := Real.log_lt_log (Real.exp_pos 1) hlog

private lemma f_le_succ {m : ℕ} (hm : 28 ≤ m) : f m ≤ f (m + 1) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hlm : 0 < Real.log (m : ℝ) := by linarith [log_gt_two hm]
  have hllm : 0 < Real.log (Real.log (m : ℝ)) := by linarith [log_log_gt_one hm]
  have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
  have h2 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_le_log hm0 h1
  have h3 : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log ((m + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hlm h2
  exact Real.log_le_log hllm h3

private lemma f_succ_sub_le {m : ℕ} (hm : 28 ≤ m) :
    f (m + 1) - f m ≤ 1 / (2 * (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm10 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlm2 : 2 < Real.log (m : ℝ) := log_gt_two hm
  have hlm0 : 0 < Real.log (m : ℝ) := by linarith
  have hlm10 : 0 < Real.log ((m + 1 : ℕ) : ℝ) := by
    linarith [log_gt_two (by omega : 28 ≤ m + 1)]
  have hllm1 : 1 < Real.log (Real.log (m : ℝ)) := log_log_gt_one hm
  have hllm0 : 0 < Real.log (Real.log (m : ℝ)) := by linarith
  have hllm10 : 0 < Real.log (Real.log ((m + 1 : ℕ) : ℝ)) := by
    linarith [log_log_gt_one (by omega : 28 ≤ m + 1)]
  have step1 : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    have h := log_sub_log_le hm10 hm0
    have hsub : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rwa [hsub] at h
  have step2 :
      Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) := by
    have h := log_sub_log_le hlm10 hlm0
    have hdiv1 :
        (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) / Real.log (m : ℝ) ≤
          (1 / (m : ℝ)) / Real.log (m : ℝ) :=
      div_le_div_of_nonneg_right step1 hlm0.le
    have hdiv2 : (1 / (m : ℝ)) / Real.log (m : ℝ) ≤ (1 / (m : ℝ)) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hlm2.le
    have heq : (1 / (m : ℝ)) / 2 = 1 / (2 * (m : ℝ)) := by ring
    linarith
  have step3 : f (m + 1) - f m ≤ 1 / (2 * (m : ℝ)) := by
    have h := log_sub_log_le hllm10 hllm0
    have hdiv1 :
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) /
            Real.log (Real.log (m : ℝ)) ≤
          (1 / (2 * (m : ℝ))) / Real.log (Real.log (m : ℝ)) :=
      div_le_div_of_nonneg_right step2 hllm0.le
    have hdiv2 :
        (1 / (2 * (m : ℝ))) / Real.log (Real.log (m : ℝ)) ≤ (1 / (2 * (m : ℝ))) / 1 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hllm1.le
    simp only [div_one] at hdiv2
    exact le_trans h (le_trans hdiv1 hdiv2)
  exact step3

private lemma greedy_invariant {n : ℕ} (hn : 28 ≤ n) :
    0 ≤ g n - greedySum n ∧ g n - greedySum n ≤ 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [greedySum_eq_zero_of_le (le_refl 28)]
    simp only [g, sub_self]
    exact ⟨le_refl 0, by positivity⟩
  | succ m hm ih =>
    have h29 : 29 ≤ m + 1 := by omega
    have hstep_nonneg : 0 ≤ g (m + 1) - g m := by
      simp only [g]; linarith [f_le_succ hm]
    have hstep_le : g (m + 1) - g m ≤ 1 / (2 * (m : ℝ)) := by
      simp only [g]; linarith [f_succ_sub_le hm]
    by_cases hcond : greedySum m + 1 / ((m + 1 : ℕ) : ℝ) ≤ g (m + 1)
    · have hgs : greedySum (m + 1) = greedySum m + 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [greedySum, if_pos ⟨h29, hcond⟩]
      rw [hgs]
      refine ⟨by linarith, ?_⟩
      have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
      have hm10 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
      have hfrac : 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) ≤ 2 / ((m + 1 : ℕ) : ℝ) := by
        have h1 : 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 3 / (2 * (m : ℝ)) := by ring
        rw [h1, div_le_div_iff₀ (by positivity) hm10]
        push_cast
        linarith
      have h2div : 2 / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by ring
      linarith [ih.2]
    · have hgs : greedySum (m + 1) = greedySum m := by
        rw [greedySum, if_neg (fun h => hcond h.2)]
      rw [hgs]
      exact ⟨by linarith [ih.1], by linarith⟩

end OMA.S_mo_198419_Proof

open OMA.S_mo_198419_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_198419.main := by
  refine ⟨greedySet, -f 28, ?_⟩
  have heq :
      (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n, greedySet.indicator (fun m => (1 : ℝ) / m) k) -
          Real.log (Real.log (Real.log n))) =
      (fun n : ℕ => -(g n - greedySum n) + -f 28) := by
    ext n
    rw [sum_indicator_eq_greedySum]
    simp only [g, f]
    ring
  rw [heq]
  have hzero : Filter.Tendsto (fun n : ℕ => -(g n - greedySum n)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ => -(1 / (n : ℝ))) (h := fun _ : ℕ => (0 : ℝ))
      ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · filter_upwards [Filter.eventually_ge_atTop 28] with n hn
      linarith [(greedy_invariant hn).2]
    · filter_upwards [Filter.eventually_ge_atTop 28] with n hn
      linarith [(greedy_invariant hn).1]
  simpa using hzero.add tendsto_const_nhds
