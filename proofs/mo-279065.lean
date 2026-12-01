import OMAStatements.S_mo_279065
import Mathlib

open OMA.S_mo_279065 MeasureTheory Set Filter
open scoped Topology Nat

namespace OMA.P_mo_279065

private noncomputable def hypC (a : ℝ) (n : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient (-a) a (a + 1) n

private lemma hyp_eq_tsum (a x : ℝ) :
    ₂F₁ (-a) a (a + 1) x = ∑' n : ℕ, hypC a n * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n => ?_
  simp [hypC, ordinaryHypergeometricCoefficient]

private lemma ascPochhammer_mul_Gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x * Real.Gamma x = Real.Gamma (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0), mul_comm]

private lemma ascPochhammer_ratio (a : ℝ) (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (a + 1) = a / (a + n) := by
  have h1 := ascPochhammer_mul_Gamma ha n
  have h2 := ascPochhammer_mul_Gamma (by linarith : 0 < a + 1) n
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGa1 : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGan : Real.Gamma (a + n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG1 : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  have hG2 : Real.Gamma (a + 1 + n) = (a + n) * Real.Gamma (a + n) := by
    rw [show a + 1 + (n : ℝ) = (a + n) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hPa : (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a :=
    eq_div_of_mul_eq hGa h1
  have hPa1 : (ascPochhammer ℝ n).eval (a + 1) = Real.Gamma (a + 1 + n) / Real.Gamma (a + 1) :=
    eq_div_of_mul_eq hGa1 h2
  rw [hPa, hPa1, hG1, hG2]
  have han : a + (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma hypC_eq (a : ℝ) (ha : 0 < a) (n : ℕ) :
    hypC a n = (a / (a + n)) * ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ)) := by
  unfold hypC ordinaryHypergeometricCoefficient
  have hr := ascPochhammer_ratio a ha n
  have h1 : (ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval (a + 1))⁻¹ = a / (a + n) := by
    rw [← div_eq_mul_inv, hr]
  calc
    (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-a) * (ascPochhammer ℝ n).eval a *
        ((ascPochhammer ℝ n).eval (a + 1))⁻¹
      = ((ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval (a + 1))⁻¹) *
          ((ascPochhammer ℝ n).eval (-a) * (n.factorial : ℝ)⁻¹) := by ring
    _ = (a / (a + n)) * ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ)) := by
      simp only [h1, div_eq_mul_inv]

private lemma hypC_bound (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |hypC a n| ≤ C / ((n : ℝ) + 1) ^ 2 := by
  set N₀ : ℕ := Nat.floor a + 1
  have hN₀_pos : 0 < N₀ := Nat.succ_pos _
  have ha_lt : a < (N₀ : ℝ) := by
    simp only [N₀, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one a
  set M : ℝ := (N₀ : ℝ) * |(ascPochhammer ℝ N₀).eval (-a) / (N₀.factorial : ℝ)|
  have hM_nonneg : 0 ≤ M := by positivity
  have htail : ∀ k : ℕ,
      ((N₀ + k : ℕ) : ℝ) * |(ascPochhammer ℝ (N₀ + k)).eval (-a) / ((N₀ + k).factorial : ℝ)| ≤ M := by
    intro k
    induction k with
    | zero => simp [M]
    | succ k ih =>
      set m : ℕ := N₀ + k
      have hm_gt : a < (m : ℝ) := lt_of_lt_of_le ha_lt (by exact_mod_cast Nat.le_add_right N₀ k)
      have hsucc : N₀ + (k + 1) = m + 1 := by omega
      rw [hsucc, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsub_pos : (0 : ℝ) < (m : ℝ) - a := by linarith
      have hmul :
          ((m : ℝ) + 1) *
            |((ascPochhammer ℝ m).eval (-a) * (-a + (m : ℝ))) /
              (((m : ℝ) + 1) * (m.factorial : ℝ))| =
          ((m : ℝ) - a) * |(ascPochhammer ℝ m).eval (-a) / (m.factorial : ℝ)| := by
        rw [show ((ascPochhammer ℝ m).eval (-a) * (-a + (m : ℝ))) /
              (((m : ℝ) + 1) * (m.factorial : ℝ)) =
            ((-a + (m : ℝ)) / ((m : ℝ) + 1)) *
              ((ascPochhammer ℝ m).eval (-a) / (m.factorial : ℝ)) by
              rw [mul_comm ((ascPochhammer ℝ m).eval (-a)), mul_div_mul_comm],
          abs_mul, abs_div, abs_of_pos hm1_pos,
          show -a + (m : ℝ) = (m : ℝ) - a by ring, abs_of_pos hsub_pos]
        field_simp
      rw [hmul]
      calc
        ((m : ℝ) - a) * |(ascPochhammer ℝ m).eval (-a) / (m.factorial : ℝ)|
          ≤ (m : ℝ) * |(ascPochhammer ℝ m).eval (-a) / (m.factorial : ℝ)| := by
            gcongr; linarith
        _ ≤ M := ih
  set C₀ : ℝ :=
    (Finset.range N₀).sup' ⟨0, Finset.mem_range.2 hN₀_pos⟩
      (fun n => |hypC a n| * ((n : ℝ) + 1) ^ 2)
  refine ⟨max (4 * a * M) C₀, le_trans (by positivity) (le_max_left _ _), fun n => ?_⟩
  have hn1_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  by_cases hlt : n < N₀
  · have hle : |hypC a n| * ((n : ℝ) + 1) ^ 2 ≤ C₀ :=
      Finset.le_sup' (f := fun n => |hypC a n| * ((n : ℝ) + 1) ^ 2)
        (Finset.mem_range.2 hlt)
    rw [le_div_iff₀ hn1_pos]
    exact le_trans hle (le_max_right _ _)
  · push Not at hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hn_ge1 : (1 : ℝ) ≤ ((N₀ + k : ℕ) : ℝ) := by
      exact_mod_cast le_trans hN₀_pos (Nat.le_add_right N₀ k)
    have hn_pos : (0 : ℝ) < ((N₀ + k : ℕ) : ℝ) := by linarith
    have hP_le : |(ascPochhammer ℝ (N₀ + k)).eval (-a) / ((N₀ + k).factorial : ℝ)| ≤
        M / ((N₀ + k : ℕ) : ℝ) := by
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact htail k
    rw [hypC_eq a ha, abs_mul, abs_of_pos (by positivity : 0 < a / (a + ((N₀ + k : ℕ) : ℝ)))]
    have hfrac : a / (a + ((N₀ + k : ℕ) : ℝ)) ≤ a / ((N₀ + k : ℕ) : ℝ) := by
      gcongr; linarith
    calc
      a / (a + ((N₀ + k : ℕ) : ℝ)) *
          |(ascPochhammer ℝ (N₀ + k)).eval (-a) / ((N₀ + k).factorial : ℝ)|
        ≤ (a / ((N₀ + k : ℕ) : ℝ)) * (M / ((N₀ + k : ℕ) : ℝ)) := by
          gcongr
      _ = a * M / ((N₀ + k : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 4 * a * M / (((N₀ + k : ℕ) : ℝ) + 1) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : (((N₀ + k : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((N₀ + k : ℕ) : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_nonneg ha.le hM_nonneg]
      _ ≤ max (4 * a * M) C₀ / (((N₀ + k : ℕ) : ℝ) + 1) ^ 2 := by
          gcongr
          exact le_max_left _ _

private lemma real_betaIntegral (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) := by
  have hB : ProbabilityTheory.beta α β = (Complex.betaIntegral α β).re :=
    ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ
  rw [← ProbabilityTheory.beta, hB, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx2⟩ => ?_
    have h1 : (0 : ℝ) ≤ x := hx1.le
    have h2 : (0 : ℝ) ≤ 1 - x := by linarith
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) by push_cast; ring,
      show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h1, ← Complex.ofReal_cpow h2, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  · have hc := Complex.betaIntegral_convergent (u := (α : ℂ)) (v := (β : ℂ))
      (by simpa using hα) (by simpa using hβ)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hc

private lemma one_sub_rpow_eq_tsum (a t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) ^ a = ∑' n : ℕ, ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ)) * t ^ n := by
  have hps : HasFPowerSeriesOnBall (fun x : ℝ => (1 + x) ^ a) (binomialSeries ℝ a) 0 1 :=
    Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hmem : -t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg ht0]
    exact ENNReal.ofReal_lt_one.2 ht1
  have hsum := hps.hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n => ?_
  have hb := congr_fun (binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℝ) (a := a)
    (b := (1 : ℝ)) (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k])) n
  have hval := congr_fun (congr_arg DFunLike.coe hb) (fun _ : Fin n => -t)
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply] at hval
  have hfun : ((⇑(-ContinuousLinearMap.id ℝ ℝ)) ∘ fun _ : Fin n => -t) = fun _ : Fin n => t := by
    ext; simp
  rw [hfun] at hval
  rw [hval, ordinaryHypergeometricSeries_apply_eq]
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 := by
    intro h0
    have hmul := ascPochhammer_mul_Gamma (x := (1 : ℝ)) zero_lt_one n
    rw [h0, zero_mul] at hmul
    exact (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 + n)).ne' hmul.symm
  simp only [smul_eq_mul]
  field_simp

private lemma summable_hyp_of_norm_le_one (a t : ℝ) (ha : 0 < a) (ht : |t| ≤ 1) :
    Summable fun n : ℕ => hypC a n * t ^ n := by
  obtain ⟨C, hC, hbound⟩ := hypC_bound a ha
  have hu : Summable fun n : ℕ => C / ((n : ℝ) + 1) ^ 2 := by
    have h2 : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.2 one_lt_two
    have hshift : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).2 h2
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left C
  refine Summable.of_norm_bounded hu fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |hypC a n| * |t| ^ n
      ≤ |hypC a n| * 1 := by
        gcongr
        exact pow_le_one₀ (abs_nonneg t) ht
    _ = |hypC a n| := mul_one _
    _ ≤ C / ((n : ℝ) + 1) ^ 2 := hbound n

private lemma continuousOn_hyp (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => ₂F₁ (-a) a (a + 1) t) (Icc 0 1) := by
  obtain ⟨C, hC, hbound⟩ := hypC_bound a ha
  have hu : Summable fun n : ℕ => C / ((n : ℝ) + 1) ^ 2 := by
    have h2 : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.2 one_lt_two
    have hshift : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).2 h2
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left C
  have heq : (fun t : ℝ => ₂F₁ (-a) a (a + 1) t) = fun t => ∑' n : ℕ, hypC a n * t ^ n :=
    funext (hyp_eq_tsum a)
  rw [heq]
  refine continuousOn_tsum (fun n => by fun_prop) hu fun n t ht => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1]
  calc
    |hypC a n| * t ^ n
      ≤ |hypC a n| * 1 := by
        gcongr
        exact pow_le_one₀ ht.1 ht.2
    _ = |hypC a n| := mul_one _
    _ ≤ C / ((n : ℝ) + 1) ^ 2 := hbound n

private lemma hasDerivAt_hyp (a t : ℝ) (ha : 0 < a) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => ₂F₁ (-a) a (a + 1) x)
      (∑' n : ℕ, hypC a n * ((n : ℝ) * t ^ (n - 1))) t := by
  obtain ⟨C, hC, hbound⟩ := hypC_bound a ha
  set r : ℝ := (t + 1) / 2 with hr_def
  have hr0 : 0 < r := by linarith [hr_def]
  have hr1 : r < 1 := by linarith [hr_def]
  have htr : t < r := by linarith [hr_def]
  have hu : Summable fun n : ℕ => C * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    simp only [Nat.add_sub_cancel]
    exact (summable_geometric_of_lt_one hr0.le hr1).mul_left C
  have heq : (fun x : ℝ => ₂F₁ (-a) a (a + 1) x) = fun x => ∑' n : ℕ, hypC a n * x ^ n :=
    funext (hyp_eq_tsum a)
  rw [heq]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n x => hypC a n * x ^ n)
    (g' := fun n x => hypC a n * ((n : ℝ) * x ^ (n - 1))) (u := fun n => C * r ^ (n - 1))
    (t := Ioo (-r) r) (y₀ := 0) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => (hasDerivAt_pow n y).const_mul (hypC a n))
    (fun n y hy => ?_)
    ⟨by linarith, by linarith⟩
    (summable_hyp_of_norm_le_one a 0 ha (by simp))
    ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
  have hyr : |y| ≤ r := by
    rw [abs_le]
    exact ⟨hy.1.le, hy.2.le⟩
  have hn_le : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  calc
    |hypC a n| * ((n : ℝ) * |y| ^ (n - 1))
      ≤ (C / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) * r ^ (n - 1)) := by
        gcongr
        exact hbound n
    _ = C * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) * r ^ (n - 1) := by ring
    _ ≤ C * 1 * r ^ (n - 1) := by gcongr
    _ = C * r ^ (n - 1) := by ring

private lemma hasDerivAt_u (a t : ℝ) (ha : 0 < a) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => x ^ a * ₂F₁ (-a) a (a + 1) x)
      (a * t ^ (a - 1) * (1 - t) ^ a) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * t ^ (a - 1)) t := by
    simpa using (Real.hasDerivAt_rpow_const (p := a) (x := t) (Or.inl ht0.ne'))
  have h2 := hasDerivAt_hyp a t ha ht0 ht1
  refine (h1.mul h2).congr_deriv ?_
  have hsum1 : Summable fun n : ℕ => (a * t ^ (a - 1)) * (hypC a n * t ^ n) :=
    (summable_hyp_of_norm_le_one a t ha (by rw [abs_of_pos ht0]; exact ht1.le)).mul_left _
  obtain ⟨C, hC, hbound⟩ := hypC_bound a ha
  have hsum2_base : Summable fun n : ℕ => hypC a n * ((n : ℝ) * t ^ (n - 1)) := by
    have hu : Summable fun n : ℕ => C * t ^ (n - 1) := by
      rw [← summable_nat_add_iff 1]
      simp only [Nat.add_sub_cancel]
      exact (summable_geometric_of_lt_one ht0.le ht1).mul_left C
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_of_pos ht0]
    have hn_le : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      |hypC a n| * ((n : ℝ) * t ^ (n - 1))
        ≤ (C / ((n : ℝ) + 1) ^ 2) * ((n : ℝ) * t ^ (n - 1)) := by
          gcongr
          exact hbound n
      _ = C * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) * t ^ (n - 1) := by ring
      _ ≤ C * 1 * t ^ (n - 1) := by gcongr
      _ = C * t ^ (n - 1) := by ring
  have hsum2 : Summable fun n : ℕ => t ^ a * (hypC a n * ((n : ℝ) * t ^ (n - 1))) :=
    hsum2_base.mul_left _
  rw [hyp_eq_tsum a t, ← tsum_mul_left, ← tsum_mul_left, ← hsum1.tsum_add hsum2,
    one_sub_rpow_eq_tsum a t ht0.le ht1, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hta : t ^ a = t ^ (a - 1) * t := by
    rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
  have htn : (n : ℝ) * (t * t ^ (n - 1)) = (n : ℝ) * t ^ n := by
    cases n with
    | zero => simp
    | succ k => simp [pow_succ']
  have hcn : (a + (n : ℝ)) * hypC a n =
      a * ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ)) := by
    rw [hypC_eq a ha n]
    have han : a + (n : ℝ) ≠ 0 := by positivity
    field_simp
  calc
    a * t ^ (a - 1) * (hypC a n * t ^ n) + t ^ a * (hypC a n * ((n : ℝ) * t ^ (n - 1)))
      = a * t ^ (a - 1) * (hypC a n * t ^ n) +
          t ^ (a - 1) * hypC a n * ((n : ℝ) * (t * t ^ (n - 1))) := by rw [hta]; ring
    _ = a * t ^ (a - 1) * (hypC a n * t ^ n) +
          t ^ (a - 1) * hypC a n * ((n : ℝ) * t ^ n) := by rw [htn]
    _ = t ^ (a - 1) * ((a + (n : ℝ)) * hypC a n) * t ^ n := by ring
    _ = t ^ (a - 1) * (a * ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ))) * t ^ n := by
        rw [hcn]
    _ = a * t ^ (a - 1) * ((ascPochhammer ℝ n).eval (-a) / (n.factorial : ℝ) * t ^ n) := by ring

private lemma hyp_one (a : ℝ) (ha : 0 < a) :
    ₂F₁ (-a) a (a + 1) 1 = Real.Gamma (a + 1) ^ 2 / Real.Gamma (2 * a + 1) := by
  let u : ℝ → ℝ := fun x => x ^ a * ₂F₁ (-a) a (a + 1) x
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (Real.continuous_rpow_const ha.le).continuousOn.mul (continuousOn_hyp a ha)
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (a * x ^ (a - 1) * (1 - x) ^ a) x :=
    fun x hx => hasDerivAt_u a x ha hx.1 hx.2
  have hint : IntervalIntegrable (fun x : ℝ => a * x ^ (a - 1) * (1 - x) ^ a) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (a - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : ContinuousOn (fun x : ℝ => (1 - x) ^ a) (uIcc 0 1) :=
      ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id)).continuousOn
    simpa [mul_assoc] using (h1.mul_continuousOn h2).const_mul a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hu_cont hu_deriv hint
  have hu0 : u 0 = 0 := by simp [u, Real.zero_rpow ha.ne']
  have hu1 : u 1 = ₂F₁ (-a) a (a + 1) 1 := by simp [u]
  rw [hu1, hu0, sub_zero] at hftc
  rw [← hftc]
  have hbeta := real_betaIntegral a (a + 1) ha (by linarith)
  simp only [add_sub_cancel_right] at hbeta
  have hmul : ∫ x in (0 : ℝ)..1, a * x ^ (a - 1) * (1 - x) ^ a =
      a * ∫ x in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ a := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hmul, hbeta, show a + (a + 1) = 2 * a + 1 by ring]
  have hG : Real.Gamma (a + 1) = a * Real.Gamma a := Real.Gamma_add_one ha.ne'
  rw [hG]
  ring

private lemma ibp_identity (d z : ℝ) (hd : 1 ≤ d) (hz0 : 0 < z) (hz1 : z < 1) :
    let a := d / 2
    (∫ t in (0 : ℝ)..1, t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t)) +
      (∫ t in (0 : ℝ)..1, t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a) =
      (Real.Gamma (a + 1) ^ 2 / Real.Gamma (d + 1)) * ((1 / a) * ₂F₁ (-a) a (a + 1) z) := by
  intro a
  have ha : 0 < a := by simp only [a]; linarith
  let u : ℝ → ℝ := fun x => x ^ a * ₂F₁ (-a) a (a + 1) x
  let v : ℝ → ℝ := fun x => (x ^ a / a) * ₂F₁ (-a) a (a + 1) (z * x)
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    (Real.continuous_rpow_const ha.le).continuousOn.mul (continuousOn_hyp a ha)
  have hmaps : MapsTo (fun x : ℝ => z * x) (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨mul_nonneg hz0.le hx.1, by nlinarith [hx.2]⟩
  have hhypz_cont : ContinuousOn (fun x : ℝ => ₂F₁ (-a) a (a + 1) (z * x)) (Icc 0 1) :=
    (continuousOn_hyp a ha).comp (continuous_const.mul continuous_id).continuousOn hmaps
  have hv_cont : ContinuousOn v (Icc 0 1) :=
    ((Real.continuous_rpow_const ha.le).div_const a).continuousOn.mul hhypz_cont
  have hP_cont : ContinuousOn (fun x => u x * v x) (Icc 0 1) := hu_cont.mul hv_cont
  have hP_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => u x * v x)
        (x ^ (d - 1) * (1 - x) ^ a * ₂F₁ (-a) a (a + 1) (z * x) +
          x ^ (d - 1) * ₂F₁ (-a) a (a + 1) x * (1 - z * x) ^ a) x := by
    intro x hx
    have hu' : HasDerivAt u (a * x ^ (a - 1) * (1 - x) ^ a) x :=
      hasDerivAt_u a x ha hx.1 hx.2
    have hzx0 : 0 < z * x := mul_pos hz0 hx.1
    have hzx1 : z * x < 1 := by nlinarith [hx.2]
    have hmulz : HasDerivAt (fun y : ℝ => z * y) z x := by
      simpa using (hasDerivAt_id x).const_mul z
    have huz' : HasDerivAt (fun y => u (z * y))
        ((a * (z * x) ^ (a - 1) * (1 - z * x) ^ a) * z) x :=
      (hasDerivAt_u a (z * x) ha hzx0 hzx1).comp x hmulz
    have hv_eq : v =ᶠ[𝓝 x] fun y => (1 / (a * z ^ a)) * u (z * y) := by
      filter_upwards [Ioi_mem_nhds hx.1] with y (hy : 0 < y)
      simp only [v, u]
      rw [Real.mul_rpow hz0.le hy.le]
      have hza : z ^ a ≠ 0 := (Real.rpow_pos_of_pos hz0 a).ne'
      have ha' : a ≠ 0 := ha.ne'
      field_simp
    have hv' : HasDerivAt v (x ^ (a - 1) * (1 - z * x) ^ a) x := by
      have hscaled := huz'.const_mul (1 / (a * z ^ a))
      refine (hscaled.congr_of_eventuallyEq hv_eq).congr_deriv ?_
      rw [Real.mul_rpow hz0.le hx.1.le]
      have hz_pow : z ^ (a - 1) * z = z ^ a := by
        rw [show z ^ a = z ^ ((a - 1) + 1) by ring_nf, Real.rpow_add hz0, Real.rpow_one]
      have hza : z ^ a ≠ 0 := (Real.rpow_pos_of_pos hz0 a).ne'
      have ha' : a ≠ 0 := ha.ne'
      calc
        1 / (a * z ^ a) * (a * (z ^ (a - 1) * x ^ (a - 1)) * (1 - z * x) ^ a * z)
          = (1 / (a * z ^ a)) * (a * (z ^ (a - 1) * z)) * (x ^ (a - 1) * (1 - z * x) ^ a) := by
            ring
        _ = (1 / (a * z ^ a)) * (a * z ^ a) * (x ^ (a - 1) * (1 - z * x) ^ a) := by rw [hz_pow]
        _ = x ^ (a - 1) * (1 - z * x) ^ a := by field_simp
    have hprod := hu'.mul hv'
    refine hprod.congr_deriv ?_
    have hxd : x ^ (a - 1) * x ^ a = x ^ (d - 1) := by
      rw [← Real.rpow_add hx.1]
      congr 1
      simp only [a]; ring
    have ha' : a ≠ 0 := ha.ne'
    simp only [u, v]
    calc
      a * x ^ (a - 1) * (1 - x) ^ a * (x ^ a / a * ₂F₁ (-a) a (a + 1) (z * x)) +
          x ^ a * ₂F₁ (-a) a (a + 1) x * (x ^ (a - 1) * (1 - z * x) ^ a)
        = (a / a) * (x ^ (a - 1) * x ^ a) * (1 - x) ^ a * ₂F₁ (-a) a (a + 1) (z * x) +
            (x ^ (a - 1) * x ^ a) * ₂F₁ (-a) a (a + 1) x * (1 - z * x) ^ a := by ring
      _ = x ^ (d - 1) * (1 - x) ^ a * ₂F₁ (-a) a (a + 1) (z * x) +
            x ^ (d - 1) * ₂F₁ (-a) a (a + 1) x * (1 - z * x) ^ a := by
          rw [div_self ha', one_mul, hxd]
  have hf1_cont : ContinuousOn
      (fun t : ℝ => t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t)) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ (d - 1)) (Icc 0 1) :=
      (Real.continuous_rpow_const (by linarith)).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Icc 0 1) :=
      ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id)).continuousOn
    exact (h1.mul h2).mul hhypz_cont
  have hf2_cont : ContinuousOn
      (fun t : ℝ => t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ (d - 1)) (Icc 0 1) :=
      (Real.continuous_rpow_const (by linarith)).continuousOn
    have h3 : ContinuousOn (fun t : ℝ => (1 - z * t) ^ a) (Icc 0 1) :=
      ((Real.continuous_rpow_const ha.le).comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    exact (h1.mul (continuousOn_hyp a ha)).mul h3
  have hf1_int : IntervalIntegrable
      (fun t : ℝ => t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t)) volume 0 1 :=
    hf1_cont.intervalIntegrable_of_Icc (by norm_num)
  have hf2_int : IntervalIntegrable
      (fun t : ℝ => t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a) volume 0 1 :=
    hf2_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hP_cont hP_deriv (hf1_int.add hf2_int)
  rw [intervalIntegral.integral_add hf1_int hf2_int] at hftc
  rw [hftc]
  have hP0 : u 0 * v 0 = 0 := by simp [u, Real.zero_rpow ha.ne']
  have hP1 : u 1 * v 1 =
      (Real.Gamma (a + 1) ^ 2 / Real.Gamma (d + 1)) * ((1 / a) * ₂F₁ (-a) a (a + 1) z) := by
    simp only [u, v, Real.one_rpow, one_mul, mul_one, one_div]
    rw [hyp_one a ha, show 2 * a + 1 = d + 1 by simp only [a]; ring]
  rw [hP0, sub_zero, hP1]

private lemma regThree_integral (d z : ℝ) (hd : 1 ≤ d) (hz0 : 0 < z) (hz1 : z < 1) :
    let a := d / 2
    ∫ t in (0 : ℝ)..1, t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t) =
      Real.Gamma (a + 1) ^ 2 * Real.Gamma d *
        regThree (-a) a d (a + 1) (3 * d / 2 + 1) z := by
  intro a
  have ha : 0 < a := by simp only [a]; linarith
  have hd_pos : 0 < d := by linarith
  obtain ⟨C, hC, hbound⟩ := hypC_bound a ha
  let F : ℕ → ℝ → ℝ := fun n t => t ^ (d - 1) * (1 - t) ^ a * (hypC a n * (z * t) ^ n)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro n
    have hcont : ContinuousOn (F n) (Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => t ^ (d - 1)) (Icc 0 1) :=
        (Real.continuous_rpow_const (by linarith)).continuousOn
      have h2 : ContinuousOn (fun t : ℝ => (1 - t) ^ a) (Icc 0 1) :=
        ((Real.continuous_rpow_const ha.le).comp (continuous_const.sub continuous_id)).continuousOn
      have h3 : ContinuousOn (fun t : ℝ => hypC a n * (z * t) ^ n) (Icc 0 1) := by fun_prop
      exact (h1.mul h2).mul h3
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℕ => ∫ t in Ioc (0 : ℝ) 1, ‖F n t‖ := by
    have hu : Summable fun n : ℕ => C / ((n : ℝ) + 1) ^ 2 := by
      have h2 : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ :=
        Real.summable_nat_pow_inv.2 one_lt_two
      have hshift : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        (summable_nat_add_iff 1).2 h2
      simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using hshift.mul_left C
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hu
    have hle : ∀ t ∈ Ioc (0 : ℝ) 1, ‖F n t‖ ≤ C / ((n : ℝ) + 1) ^ 2 := by
      intro t ht
      have htd0 : 0 ≤ t ^ (d - 1) := Real.rpow_nonneg ht.1.le _
      have hta0 : 0 ≤ (1 - t) ^ a := Real.rpow_nonneg (by linarith [ht.2]) _
      have hzt0 : 0 ≤ (z * t) ^ n := pow_nonneg (mul_nonneg hz0.le ht.1.le) _
      have htd : t ^ (d - 1) ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
      have hta : (1 - t) ^ a ≤ 1 := Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) ha.le
      have hzt : (z * t) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg hz0.le ht.1.le) (by nlinarith [ht.2])
      rw [Real.norm_eq_abs]
      simp only [F, abs_mul, abs_pow, abs_of_nonneg htd0, abs_of_nonneg hta0,
        abs_of_nonneg (mul_nonneg hz0.le ht.1.le)]
      have hprod_nn : 0 ≤ |hypC a n| * (z * t) ^ n := mul_nonneg (abs_nonneg _) hzt0
      calc
        t ^ (d - 1) * (1 - t) ^ a * (|hypC a n| * (z * t) ^ n)
          ≤ 1 * 1 * (|hypC a n| * 1) := by gcongr
        _ = |hypC a n| := by ring
        _ ≤ C / ((n : ℝ) + 1) ^ 2 := hbound n
    calc
      ∫ t in Ioc (0 : ℝ) 1, ‖F n t‖
        ≤ ∫ _t in Ioc (0 : ℝ) 1, (C / ((n : ℝ) + 1) ^ 2) :=
          setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp)) measurableSet_Ioc hle
      _ = C / ((n : ℝ) + 1) ^ 2 := by simp
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ t : ℝ,
      t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t) = ∑' n : ℕ, F n t := by
    intro t
    rw [hyp_eq_tsum a (z * t), ← tsum_mul_left]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [hpoint]
  rw [← htsum_eq]
  unfold regThree
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hterm : ∫ t in (0 : ℝ)..1, F n t =
      hypC a n * z ^ n *
        ∫ t in (0 : ℝ)..1, t ^ ((d + (n : ℝ)) - 1) * (1 - t) ^ ((a + 1) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht_pos : 0 < t := ht.1
    simp only [F, mul_pow, add_sub_cancel_right]
    have hpow : t ^ (d - 1) * t ^ n = t ^ (d + (n : ℝ) - 1) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_add ht_pos]
      congr 1; ring
    calc
      t ^ (d - 1) * (1 - t) ^ a * (hypC a n * (z ^ n * t ^ n))
        = hypC a n * z ^ n * ((t ^ (d - 1) * t ^ n) * (1 - t) ^ a) := by ring
      _ = hypC a n * z ^ n * (t ^ (d + (n : ℝ) - 1) * (1 - t) ^ a) := by rw [hpow]
  rw [hterm, real_betaIntegral (d + (n : ℝ)) (a + 1) (by positivity) (by positivity)]
  have hGd : (ascPochhammer ℝ n).eval d * Real.Gamma d = Real.Gamma (d + (n : ℝ)) :=
    ascPochhammer_mul_Gamma hd_pos n
  have hGa1 : (ascPochhammer ℝ n).eval (a + 1) * Real.Gamma (a + 1) =
      Real.Gamma (a + 1 + (n : ℝ)) :=
    ascPochhammer_mul_Gamma (by linarith) n
  have hGa1_ne : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGa1n_ne : Real.Gamma (a + 1 + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG3_ne : Real.Gamma (3 * d / 2 + 1 + (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hsum_arg : d + (n : ℝ) + (a + 1) = 3 * d / 2 + 1 + (n : ℝ) := by simp only [a]; ring
  rw [hsum_arg, ← hGd]
  unfold hypC ordinaryHypergeometricCoefficient
  have hPa1_eq : (ascPochhammer ℝ n).eval (a + 1) =
      Real.Gamma (a + 1 + (n : ℝ)) / Real.Gamma (a + 1) :=
    eq_div_of_mul_eq hGa1_ne hGa1
  rw [hPa1_eq]
  field_simp

end OMA.P_mo_279065

theorem OMA.solution : type_of% @OMA.S_mo_279065.main := by
  intro d ε hd hε0 hε1
  dsimp only
  set a : ℝ := d / 2
  set z : ℝ := ε ^ (2 : ℕ)
  have ha : 0 < a := by simp only [a]; linarith
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by
    simp only [z]
    nlinarith
  have hd2 : (d + 2) / 2 = a + 1 := by simp only [a]; ring
  have hsubst :
      (∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) * ₂F₁ (-a) a ((d + 2) / 2) (r ^ (2 : ℕ)) *
        (1 - ε ^ (2 : ℕ) * r ^ (2 : ℕ)) ^ a) =
      (1 / 2) * ∫ t in (0 : ℝ)..1, t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a := by
    let g : ℝ → ℝ := fun t => t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1) (f := fun r : ℝ => r ^ (2 : ℕ)) (f' := fun r : ℝ => 2 * r) (g := g)
      (by fun_prop)
      (fun r _ => by simpa using hasDerivAt_pow 2 r)
      (fun r hr => by rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hr; linarith [hr.1])
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r hr
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    have hr0 : 0 < r := hr.1
    simp only [g, Function.comp_apply, hd2, z]
    have hrpow : (r ^ (2 : ℕ)) ^ (d - 1) * r = r ^ (2 * d - 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_add_one hr0.ne']
      congr 1; norm_num; ring
    calc
      r ^ (2 * d - 1) * ₂F₁ (-a) a (a + 1) (r ^ (2 : ℕ)) * (1 - ε ^ (2 : ℕ) * r ^ (2 : ℕ)) ^ a
        = ((r ^ (2 : ℕ)) ^ (d - 1) * r) * ₂F₁ (-a) a (a + 1) (r ^ (2 : ℕ)) *
            (1 - ε ^ (2 : ℕ) * r ^ (2 : ℕ)) ^ a := by rw [hrpow]
      _ = 1 / 2 * ((r ^ (2 : ℕ)) ^ (d - 1) * ₂F₁ (-a) a (a + 1) (r ^ (2 : ℕ)) *
            (1 - ε ^ (2 : ℕ) * r ^ (2 : ℕ)) ^ a * (2 * r)) := by ring
  rw [hsubst, hd2]
  have hibp :
      (∫ t in (0 : ℝ)..1, t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t)) +
        (∫ t in (0 : ℝ)..1, t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a) =
        (Real.Gamma (a + 1) ^ 2 / Real.Gamma (d + 1)) * ((1 / a) * ₂F₁ (-a) a (a + 1) z) :=
    OMA.P_mo_279065.ibp_identity d z hd hz0 hz1
  have hreg :
      ∫ t in (0 : ℝ)..1, t ^ (d - 1) * (1 - t) ^ a * ₂F₁ (-a) a (a + 1) (z * t) =
        Real.Gamma (a + 1) ^ 2 * Real.Gamma d *
          regThree (-a) a d (a + 1) (3 * d / 2 + 1) z :=
    OMA.P_mo_279065.regThree_integral d z hd hz0 hz1
  have hint2 :
      (∫ t in (0 : ℝ)..1, t ^ (d - 1) * ₂F₁ (-a) a (a + 1) t * (1 - z * t) ^ a) =
      (Real.Gamma (a + 1) ^ 2 / Real.Gamma (d + 1)) * ((1 / a) * ₂F₁ (-a) a (a + 1) z) -
        Real.Gamma (a + 1) ^ 2 * Real.Gamma d *
          regThree (-a) a d (a + 1) (3 * d / 2 + 1) z := by
    linarith
  rw [hint2]
  have hd_pos : 0 < d := by linarith
  have hGd1 : Real.Gamma (d + 1) = d * Real.Gamma d := Real.Gamma_add_one hd_pos.ne'
  have hGd1_ne : Real.Gamma (d + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGd_ne : Real.Gamma d ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hd_eq : d = 2 * a := by simp only [a]; ring
  rw [hGd1, hd_eq]
  field_simp
  ring
