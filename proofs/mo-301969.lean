import OMAStatements.S_mo_301969

open OMA.S_mo_301969

namespace OMA.P_mo_301969

private lemma ordinaryHypergeometric_neg_nat (r : ℕ) (b c z : ℝ) :
    ordinaryHypergeometric (-(r : ℝ)) b c z =
      ∑ i ∈ Finset.range (r + 1), ordinaryHypergeometricCoefficient (-(r : ℝ)) b c i * z ^ i := by
  rw [ordinaryHypergeometric, FormalMultilinearSeries.sum]
  rw [tsum_eq_sum (s := Finset.range (r + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ordinaryHypergeometricSeries_apply_eq]
    rfl
  · intro i hi
    have hlt : r < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    have hzero := ordinaryHypergeometricSeries_eq_zero_of_neg_nat (𝔸 := ℝ) (-(r : ℝ)) b c
      (Or.inl (by ring)) hlt
    rw [hzero]
    rfl

end OMA.P_mo_301969

theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  intro m n k hmn hmk
  have h1 : (m : ℝ) - n = -((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn]
    ring
  have h2 : (m : ℝ) - k + 1 = -((k - (m + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmk]
    push_cast
    ring
  let A : ℕ → ℝ := ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ)
  let B : ℕ → ℝ := ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ)
  have hfun : (fun z : ℝ =>
      ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z *
      ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z) =
      fun z : ℝ => ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
        (A i * B j) * z ^ (i + j) := by
    funext z
    have hf1 : ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z =
        ∑ i ∈ Finset.range (n - m + 1), A i * z ^ i := by
      dsimp [A]
      rw [h1]
      exact OMA.P_mo_301969.ordinaryHypergeometric_neg_nat (n - m) _ _ z
    have hf2 : ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z =
        ∑ j ∈ Finset.range (k - (m + 1) + 1), B j * z ^ j := by
      dsimp [B]
      rw [h2]
      exact OMA.P_mo_301969.ordinaryHypergeometric_neg_nat (k - (m + 1)) _ _ z
    rw [hf1, hf2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hfun, intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero (i + j)), sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    · intro j _
      exact (continuous_const.mul (continuous_pow (i + j))).intervalIntegrable 0 1
  · intro i _
    exact (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_pow (i + j))).intervalIntegrable 0 1
