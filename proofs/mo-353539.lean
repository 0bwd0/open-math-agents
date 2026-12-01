import OMAStatements.S_mo_353539
import Mathlib

open Filter OMA.S_mo_353539
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_353539.main := by
  intro a ha hfrac k hk h hh hs
  let q : ℝ := (k : ℝ) ^ h
  have hq : 1 < q := Real.one_lt_rpow (by exact_mod_cast (show 1 < k by omega)) hh
  have hq0 : 0 < q := by linarith
  have hha : 0 < h ^ a := Real.rpow_pos_of_pos hh _
  let t := fun m : ℕ => gbinom a m * (-q) ^ m / h ^ a
  have htdef : (fun m : ℕ => gbinom a m * (-((k : ℝ) ^ h)) ^ m / h ^ a) = t := by rfl
  have hts : Summable t := by rw [← htdef]; exact hs
  have hS := hts.hasSum.tendsto_sum_nat
  have hshift := hS.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n : ℕ => t n) atTop (𝓝 0) := by
    have hd := hshift.sub hS
    convert hd using 1 <;> ext n <;> simp [Finset.sum_range_succ]
  have hnz (m : ℕ) : gbinom a m ≠ 0 := by
    induction m with
    | zero => norm_num [gbinom]
    | succ n ih => exact div_ne_zero (mul_ne_zero ih (sub_ne_zero.mpr (hfrac n))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((q * a + 1) / (q - 1))
  have hN' := (div_lt_iff₀ (by linarith : 0 < q - 1)).1 hN
  have hstep (n : ℕ) (hn : N ≤ n) : |t n| ≤ |t (n+1)| := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hprod := mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ q - 1)
    have hf : (n : ℝ) + 1 ≤ ((n : ℝ) - a) * q := by nlinarith
    have hna : a ≤ (n : ℝ) := by
      by_contra! hc
      have := mul_neg_of_neg_of_pos (sub_neg.mpr hc) hq0
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr : t (n+1) = t n * ((a - (n : ℝ)) * (-q) / (n+1 : ℝ)) := by
      dsimp [t, gbinom]
      rw [pow_succ]
      ring
    rw [hr, abs_mul]
    apply le_mul_of_one_le_right (abs_nonneg _)
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hq0, abs_of_nonpos (sub_nonpos.mpr hna), abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have htN : 0 < |t N| := abs_pos.mpr (div_ne_zero (mul_ne_zero (hnz N) (pow_ne_zero _ (neg_ne_zero.mpr hq0.ne'))) hha.ne')
  have hev := hdiff (Metric.ball_mem_nhds (0 : ℝ) htN)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hev
  let L := max M N
  have hsmall : |t L| < |t N| := by simpa [Metric.mem_ball, Real.dist_eq] using hM L (le_max_left _ _)
  have hb : ∀ n, N ≤ n → |t N| ≤ |t n| := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hstep n hn)
  exact (not_lt_of_ge (hb L (le_max_right _ _))) hsmall
