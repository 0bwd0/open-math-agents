import OMAStatements.S_mo_428554

namespace OMA.X_mo_428554

theorem sum_shift (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

end OMA.X_mo_428554

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.range n, x ^ k := by
    have h1 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 1 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [h1] with x hx _
    rw [geom_sum_eq hx, ← neg_div_neg_eq]; congr 1 <;> ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finset_sum
    (fun k _ => (continuous_pow k).intervalIntegrable 0 1)]
  simp only [integral_pow]
  rw [← OMA.X_mo_428554.sum_shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
