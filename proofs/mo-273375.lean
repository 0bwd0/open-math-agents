import OMAStatements.S_mo_273375
import Mathlib
open OMA.S_mo_273375 MeasureTheory Set Filter
open scoped Topology
private noncomputable def t (n : ℕ) (x : ℝ) := Real.sinc (Real.pi*x/2) ^ (2*n)
private theorem ct (n : ℕ) : Continuous (t n) := by unfold t; fun_prop
private theorem bounds (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < t n x ∧ t n x ≤ 1 := by
  have hp : 0 < Real.sinc (Real.pi*x/2) := by
    by_cases h : x = 0
    · simp [h]
    · have hxp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h)
      have hpos : 0 < Real.pi*x/2 := by positivity
      rw [Real.sinc_of_ne_zero hpos.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by nlinarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le, Real.pi_pos])) hpos
  exact ⟨pow_pos hp _, pow_le_one₀ hp.le (Real.sinc_le_one _)⟩
private theorem idiff (n k j : ℕ) : diff (fun l : ℕ => f (-(n:ℤ)*l)) k j = ∫ x in (0:ℝ)..1, t n x ^ j * (1-t n x)^k := by
  induction k generalizing j with
  | zero =>
    simp only [diff, f, pow_zero, mul_one, t, ← pow_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [← zpow_natCast]
    congr 1
    push_cast
    ring
  | succ k ih =>
    rw [diff, ih, ih, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x hx
      ring
    all_goals exact (((ct n).pow _).mul ((continuous_const.sub (ct n)).pow _)).intervalIntegrable _ _
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n hn
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hm : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ⟨hx.1.le,hx.2⟩
  have hi : Integrable (fun x => (t n x)⁻¹) μ := by
    exact ((ct n).continuousOn.inv₀ (fun x hx => (bounds n hx).1.ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have geo (x : ℝ) (hx : x ∈ Icc 0 1) : HasSum (fun k : ℕ => (1-t n x)^k) (t n x)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one (sub_nonneg.mpr (bounds n hx).2) (sub_lt_self 1 (bounds n hx).1)
  let F := fun (k : ℕ) (x : ℝ) => (1-t n x)^k
  have cF (k) : Continuous (F k) := (continuous_const.sub (ct n)).pow _
  have iF (k) : Integrable (F k) μ := (cF k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp (x : ℝ) (hx : x ∈ Icc 0 1) (k) : 0 ≤ F k x := pow_nonneg (sub_nonneg.mpr (bounds n hx).2) _
  have hs : HasSum (fun k => ∫ x, F k x ∂μ) (∫ x, (t n x)⁻¹ ∂μ) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => integral_nonneg_of_ae (hm.mono fun x hx => hp x hx k)) _).2
    simp_rw [← integral_finsetSum _ (fun k _ => iF k)]
    apply tendsto_integral_of_dominated_convergence (fun x => (t n x)⁻¹) (fun N => (continuous_finsetSum (Finset.range N) (fun k _ => cF k)).aestronglyMeasurable) hi
    · intro N
      filter_upwards [hm] with x hx
      simp only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun k _ => hp x hx k))]
      rw [← (geo x hx).tsum_eq]
      exact (geo x hx).summable.sum_le_tsum _ (fun k _ => hp x hx k)
    · filter_upwards [hm] with x hx
      exact (geo x hx).tendsto_sum_nat
  have he : f n = ∫ x, (t n x)⁻¹ ∂μ := by
    unfold f
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have ee : -2*(n:ℤ) = -((2*n:ℕ):ℤ) := by push_cast; ring
    simp only [ee, zpow_neg, zpow_natCast, t, μ]
  rw [he]
  apply hs.congr_fun
  intro k
  rw [idiff n k 0, intervalIntegral.integral_of_le (by norm_num)]
  simp [μ,F]
